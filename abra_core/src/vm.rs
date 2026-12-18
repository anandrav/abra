/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

#[cfg(feature = "ffi")]
use crate::ast::ForeignCallPolicy;
#[cfg(feature = "ffi")]
use crate::foreign_bindings::ABRA_VM_FUNCS;
#[cfg(feature = "ffi")]
use crate::foreign_bindings::AbraVmFunctions;
use crate::translate_ast_to_bytecode::{BytecodeIndex, CompiledProgram};
use core::fmt;
#[cfg(feature = "ffi")]
use libloading::Library;
use std::alloc::{Layout, alloc, dealloc};
use std::cmp::PartialEq;
use std::collections::VecDeque;
use std::error::Error;
#[cfg(feature = "ffi")]
use std::ffi::c_void;
use std::fmt::Debug;
use std::io::{self, Write};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, Sender};
use std::sync::{Arc, Mutex, mpsc};
#[cfg(feature = "ffi")]
use std::thread;
use std::{
    fmt::{Display, Formatter},
    ptr,
};

pub type AbraInt = i64;
pub type AbraFloat = f64;

const GC_PAUSE_FACTOR: usize = 2;
const GC_STEP_FACTOR: usize = 2;

unsafe impl Send for VmSharedReadonly {}
unsafe impl Sync for VmSharedReadonly {}
struct VmSharedReadonly {
    program: Vec<Instr>,
    // constants
    int_constants: Vec<AbraInt>,
    float_constants: Vec<f64>,
    static_strings: Vec<*mut StringObject>,
    // source map
    filename_table: Vec<(BytecodeIndex, u32)>,
    lineno_table: Vec<(BytecodeIndex, u32)>,
    function_name_table: Vec<(BytecodeIndex, u32)>,
    filename_arena: Vec<String>,
    function_name_arena: Vec<String>,
    // heap
    heap_size: usize,

    // FFI
    #[cfg(feature = "ffi")]
    libs: Vec<Library>,
    #[cfg(feature = "ffi")]
    foreign_functions: Vec<unsafe extern "C" fn(*mut c_void, *const AbraVmFunctions) -> ()>,
    #[cfg(feature = "ffi")]
    foreign_function_policies: Vec<ForeignCallPolicy>,
}

/*
The CLI or some other program will
   2. initialize the worker pool (pool of real OS threads which will run the green threads) (OR JUST USE RAYON)
   3. initialize the main thread and put it in the queue
   4. in a loop,
       - given there are N workers, pop up to N** threads from the queue schedule them on the worker threads for 100 steps* using RAYON perhaps and PARKING LOT
           *tweak this obviously
           ** could also allow the user to specify a specific number of threads to be run instead. Could be more than number of real cpu cores if they
               want guaranteed progress across different machines.
       - as these threads run, they will create new threads. Those are pushed to the end of the queue
       - if the thread isn't done after 100 steps, it gets pushed to the end of the queue.
       - it the thread is done after 100 steps, it is *not* pushed to the end of the queue.

   Note:
       - probably a good concurrent queue in parking lot crate. or just use channels? It's MULTI PRODUCER SINGLE CONSUMER
       - probably shoudl use RAYON for the worker pool. or parking lot?
       - the logic from #4 should be done every frame of the program so this will be a routine provided by vm.rs
   Open questions
       - best way to do readonly shared data with ZERO overhead? Even Arc<T> has overhead... Should be safe to just read something...

*/
pub struct Runtime {
    #[allow(clippy::vec_box)]
    run_queue: VecDeque<Box<VmGreenThread>>,

    new_threads: Receiver<Box<VmGreenThread>>,
    #[cfg(feature = "ffi")]
    new_threads_sender: Sender<Box<VmGreenThread>>,
    // vm_shared_readonly: Arc<VmSharedReadonly>,
    // status: RuntimeStatus,
    // err: Option<Box<VmError>>,
    finished_main_thread: Option<Box<VmGreenThread>>,
}

impl Runtime {
    pub fn new(program: CompiledProgram) -> Self {
        let mut vm_shared_readonly = VmSharedReadonly {
            program: program.instructions,

            int_constants: program.int_constants.into_iter().collect(),
            float_constants: program.float_constants.into_iter().collect(),
            static_strings: vec![],
            filename_arena: program.filename_arena.into_iter().collect(),
            function_name_arena: program.function_name_arena.into_iter().collect(),

            filename_table: program.filename_table,
            lineno_table: program.lineno_table,
            function_name_table: program.function_name_table,

            heap_size: 0,

            #[cfg(feature = "ffi")]
            libs: Vec::new(),
            #[cfg(feature = "ffi")]
            foreign_functions: Vec::new(),
            #[cfg(feature = "ffi")]
            foreign_function_policies: Vec::new(),
        };

        for s in program.static_strings {
            let s_obj = StringObject::new_static(s, &mut vm_shared_readonly);
            vm_shared_readonly.static_strings.push(s_obj);
        }

        #[cfg(feature = "ffi")]
        for lib_data in &program.ffi_libs {
            // pop libname from stack
            // load the library with a certain name and add it to the Vm's Vec of libs
            let libname = &lib_data.lib_name;
            let lib = unsafe { Library::new(libname) };
            // let Ok(lib) = lib else { vm.fail(VmErrorKind::LibLoadFailure(libname.to_string())) };
            // TODO: don't panic here, do something similar to vm.fail()
            let Ok(lib) = lib else {
                panic!("{}", VmErrorKind::LibLoadFailure(libname.to_string()))
            };
            vm_shared_readonly.libs.push(lib);

            for symbol_name in &lib_data.function_names {
                // pop foreign func name from stack
                // load symbol from the last library loaded
                let lib = vm_shared_readonly
                    .libs
                    .last()
                    .expect("no libraries have been loaded");
                let symbol /*: Result<libloading::Symbol<unsafe extern "C" fn(*mut Vm) -> ()>, _>*/ =
                    unsafe { lib.get(symbol_name.as_bytes()) };
                let Ok(symbol) = symbol else {
                    panic!("could not load symbol {}", symbol_name);
                    // TODO: don't panic? report error in a better way?
                    // vm_shared_readonly.fail(VmErrorKind::SymbolLoadFailure(symbol_name.to_string()));
                };
                vm_shared_readonly.foreign_functions.push(*symbol);
            }
            vm_shared_readonly
                .foreign_function_policies
                .extend(lib_data.function_policies.iter().copied());
        }

        let vm_shared_readonly = Arc::new(vm_shared_readonly);

        let (sender, receiver) = mpsc::channel();

        let mut main = Box::new(VmGreenThread::new(
            vm_shared_readonly.clone(),
            sender.clone(),
        ));
        main.is_main = true;

        Runtime {
            run_queue: VecDeque::from([main]),
            new_threads: receiver,
            #[cfg(feature = "ffi")]
            new_threads_sender: sender,
            // vm_shared_readonly,
            // status: RuntimeStatus::OutOfSteps,
            // err: None,
            finished_main_thread: None,
        }
    }

    // TODO: these do not belong on runtime because they are thread specific I guess? Not totally sure. Is there a "main" thread?

    pub fn main(&self) -> &VmGreenThread {
        self.try_get_main().unwrap()
    }

    fn try_get_main(&self) -> Option<&VmGreenThread> {
        self.run_queue
            .iter()
            .find(|thread| thread.is_main)
            .map(Box::as_ref)
            .or(self.finished_main_thread.as_deref())
    }

    pub fn top(&self) -> Value {
        self.main().top()
    }

    pub fn run(&mut self) -> RuntimeStatus {
        const SCHEDULER_N_STEPS: u32 = u32::MAX;
        self.run_with_granularity(SCHEDULER_N_STEPS)
    }

    pub fn run_with_granularity(&mut self, n_steps: u32) -> RuntimeStatus {
        loop {
            let status = self.run_n_steps(n_steps);
            if matches!(status.kind, RuntimeStatusKind::OutOfSteps) {
                continue;
            }

            return status;
        }
    }

    pub fn run_n_steps(&mut self, steps: u32) -> RuntimeStatus {
        let (main_thread_done, steps_consumed) = self.run_threads_round_robin(steps);
        if main_thread_done {
            return RuntimeStatus {
                kind: RuntimeStatusKind::Done(
                    self.finished_main_thread.as_ref().unwrap().return_code,
                ),
                steps_consumed,
            };
        }

        RuntimeStatus {
            kind: self.update_status_helper(),
            steps_consumed,
        }
    }

    fn update_status_helper(&self) -> RuntimeStatusKind {
        let main = self.try_get_main();
        match main {
            None => {}
            Some(main) => match main.status() {
                VmStatus::Done(code) => {
                    return RuntimeStatusKind::Done(code);
                }
                VmStatus::PendingHostFunc(_) => {
                    return RuntimeStatusKind::PendingHostFunc;
                }
                VmStatus::Error(e) => {
                    return RuntimeStatusKind::MainThreadError(e);
                }
                VmStatus::OutOfSteps => {}
            },
        }
        for thread in self.run_queue.iter() {
            if let VmStatus::PendingHostFunc(_) = thread.status() {
                return RuntimeStatusKind::PendingHostFunc;
            }
        }
        RuntimeStatusKind::OutOfSteps
    }

    fn run_threads_round_robin(&mut self, steps: u32) -> (bool, u32) {
        let mut remaining_steps = steps;
        let mut steps_run = 0;
        let mut skipped_threads = 0;

        if self.drain_new_threads() {
            return (true, steps_run);
        }

        while remaining_steps > 0 && skipped_threads < self.run_queue.len() {
            let Some(mut thread) = self.run_queue.pop_front() else {
                break;
            };

            if thread.can_run() {
                let consumed = thread.run_n_steps(remaining_steps.min(100));
                remaining_steps -= consumed;
                steps_run += consumed;
                skipped_threads = 0;
            } else {
                skipped_threads += 1;
            }

            if self.finish_thread_turn(thread) {
                return (true, steps_run);
            }

            if self.drain_new_threads() {
                return (true, steps_run);
            }
        }
        (false, steps_run)
    }

    fn finish_thread_turn(&mut self, thread: Box<VmGreenThread>) -> bool {
        if thread.is_main && thread.done {
            self.finished_main_thread = Some(thread);
            return true;
        }
        if !thread.is_main && thread.done {
            return false;
        }

        #[cfg(feature = "ffi")]
        let mut thread = thread;

        #[cfg(feature = "ffi")]
        if let Some(ffi_id) = thread.pending_ffi_call.take() {
            match thread.shared.foreign_function_policies[ffi_id as usize] {
                ForeignCallPolicy::AsyncThread => {
                    self.launch_ffi_call(thread, ffi_id);
                }
                ForeignCallPolicy::VmThread => {
                    run_ffi_call(&thread, ffi_id);
                    self.run_queue.push_back(thread);
                }
            }
            return false;
        }

        self.run_queue.push_back(thread);
        false
    }

    #[cfg(feature = "ffi")]
    fn launch_ffi_call(&self, thread: Box<VmGreenThread>, ffi_id: u32) {
        let new_threads_sender = self.new_threads_sender.clone();

        thread::spawn(move || {
            run_ffi_call(&thread, ffi_id);
            new_threads_sender.send(thread).unwrap();
        });
    }

    fn drain_new_threads(&mut self) -> bool {
        while let Ok(new_thread) = self.new_threads.try_recv() {
            if self.finish_thread_turn(new_thread) {
                return true;
            }
        }
        false
    }

    pub fn iter_threads_mut(&mut self) -> impl Iterator<Item = &mut Box<VmGreenThread>> {
        self.run_queue.iter_mut()
    }

    pub fn nbytes(&self) -> usize {
        self.run_queue.iter().map(|t| t.nbytes()).sum()
    }
}

#[cfg(feature = "ffi")]
fn run_ffi_call(thread: &VmGreenThread, ffi_id: u32) {
    unsafe {
        thread.shared.foreign_functions[ffi_id as usize](
            thread as *const VmGreenThread as *mut c_void,
            &ABRA_VM_FUNCS as *const AbraVmFunctions,
        )
    }
}

unsafe impl Send for VmGreenThread {}
unsafe impl Sync for VmGreenThread {}
pub struct VmGreenThread {
    pc: ProgramCounter,
    // stack
    stack_base: usize,
    value_stack: Vec<Value>,
    call_stack: Vec<CallFrame>,
    // heap
    heap_list: Vec<*mut ObjectHeader>,
    gray_stack: Vec<*mut ObjectHeader>,
    gc_state: GcState,
    gc_visited: bool,
    heap_size: usize,
    gc_debt: usize,
    last_gc_heap_size: usize,
    // status
    pending_host_func: Option<u16>,
    error: Option<Box<VmError>>,
    return_code: i64,
    pending_ffi_call: Option<u32>,
    done: bool,
    // string op state
    string_op_index1: usize,
    string_op_index2: usize,
    string_operand1: Value,
    string_operand2: Value,
    concat_string_builder: Vec<u8>,

    is_main: bool,
    id: u64,
    shared: Arc<VmSharedReadonly>,
    new_threads_sender: Sender<Box<VmGreenThread>>,
}

impl VmGreenThread {
    fn new(shared: Arc<VmSharedReadonly>, new_threads_sender: Sender<Box<VmGreenThread>>) -> Self {
        Self {
            pc: ProgramCounter(0),
            stack_base: 0,
            value_stack: vec![],
            call_stack: Vec::new(),
            heap_list: vec![],
            gray_stack: vec![],
            gc_state: GcState::Idle,
            gc_visited: true,
            heap_size: 0,
            gc_debt: 0,
            last_gc_heap_size: 0,

            pending_host_func: None,
            error: None,
            return_code: 0,
            pending_ffi_call: None,
            done: false,

            string_op_index1: 0,
            string_op_index2: 0,
            string_operand1: Value::from(0),
            string_operand2: Value::from(0),
            concat_string_builder: vec![],

            is_main: false,
            id: new_thread_id(),
            shared,
            new_threads_sender,
        }
    }

    pub fn id(&self) -> u64 {
        self.id
    }

    fn can_run(&self) -> bool {
        self.pending_host_func.is_none()
            && self.pending_ffi_call.is_none()
            && self.error.is_none()
            && !self.done
    }
}
fn new_thread_id() -> u64 {
    static ID_COUNTER: AtomicU64 = AtomicU64::new(0);
    ID_COUNTER.fetch_add(1, Ordering::Relaxed)
}

#[derive(Copy, Clone, Debug)]
pub struct ProgramCounter(pub u32);
impl ProgramCounter {
    pub(crate) fn new(n: usize) -> Self {
        ProgramCounter(n as u32)
    }
    pub(crate) fn get(self) -> usize {
        self.0 as usize
    }
}
impl Display for ProgramCounter {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Debug, Clone)]
pub struct RuntimeStatus {
    pub kind: RuntimeStatusKind,
    pub steps_consumed: u32,
}

#[derive(Debug, Clone)]
pub enum RuntimeStatusKind {
    Done(i64),
    PendingHostFunc,
    OutOfSteps,
    MainThreadError(Box<VmError>),
}

impl RuntimeStatus {
    pub fn is_done(&self) -> Option<i64> {
        match self.kind {
            RuntimeStatusKind::Done(code) => Some(code),
            _ => None,
        }
    }

    pub fn error(&self) -> Option<&VmError> {
        match &self.kind {
            RuntimeStatusKind::MainThreadError(e) => Some(e),
            _ => None,
        }
    }
}

#[derive(Debug)]
pub enum VmStatus {
    Done(i64),
    PendingHostFunc(u16),
    OutOfSteps,
    Error(Box<VmError>),
}

#[derive(Clone, Debug)]
pub struct VmError {
    kind: VmErrorKind,
    location: VmErrorLocation,
    trace: Vec<VmErrorLocation>,
}

#[derive(Clone, Debug)]
pub struct VmErrorLocation {
    filename: String,
    lineno: u32,
    function_name: String,
}

#[derive(Clone, Debug)]
pub enum VmErrorKind {
    // user errors
    ArrayOutOfBounds,
    Panic(String),
    IntegerOverflowUnderflow,
    DivisionByZero,

    // internal errors AKA bugs
    WrongType(ExpectedType, ValueTag),
    FfiNotEnabled,
    LibLoadFailure(String),
    SymbolLoadFailure(String),
    InternalError(String),
}

#[derive(Clone, Debug)]
pub enum ValueKind {
    Nil,
    Int,
    Float,
    Bool,
    String,
    Array,
    Enum,
    Struct,
    HeapObject,
    FunctionObject,
}

pub type ErrorLocation = (String, u32);

impl VmGreenThread {
    pub fn status(&self) -> VmStatus {
        if let Some(eff) = self.pending_host_func {
            VmStatus::PendingHostFunc(eff)
        } else if self.done {
            VmStatus::Done(self.return_code)
        } else {
            match &self.error {
                Some(err) => VmStatus::Error(err.clone()),
                _ => VmStatus::OutOfSteps,
            }
        }
    }

    pub fn top(&self) -> Value {
        match self.value_stack.last() {
            Some(v) => *v,
            None => panic!("stack is empty"),
        }
    }

    fn set_top(&mut self, val: impl Into<Value>) {
        let len = self.value_stack.len();
        self.value_stack[len - 1] = val.into();
    }

    pub fn load_offset(&self, offset: i16) -> Value {
        self.value_stack[self.stack_base.wrapping_add_signed(offset as isize)]
    }

    pub fn load_offset_or_top(&mut self, arg: u16) -> Value {
        // extract the use_top flag from the high bit
        let use_top = (arg >> 15) as usize;

        // extract the signed offset from the lower 15 bits
        let offset = ((arg << 1) as i16 >> 1) as isize;

        let top_idx = self.value_stack.len().wrapping_sub(1);
        let local_idx = self.stack_base.wrapping_add_signed(offset);

        // if use_top is 1, select the top_idx. if use_top is 0, select the local_idx
        let mask = 0usize.wrapping_sub(use_top);
        let final_index = (top_idx & mask) | (local_idx & !mask);

        let ret = self.value_stack[final_index];
        // if use_top is 1, pop from the stack
        self.value_stack.truncate(self.value_stack.len() - use_top);

        ret
    }

    pub fn store_offset_or_top(&mut self, arg: u16, val: impl Into<Value>) {
        let val = val.into();

        let use_stack = (arg >> 15) as usize;

        let offset = ((arg << 1) as i16 >> 1) as isize;

        let top_idx = self.value_stack.len();
        let local_idx = self.stack_base.wrapping_add_signed(offset);

        let mask = 0usize.wrapping_sub(use_stack);
        let final_index = (top_idx & mask) | (local_idx & !mask);

        // TODO: if both arguments were popped from stack, it would be better to modify top of stack in-place.
        // TODO: pop() pop() push() -> pop()
        // TODO: don't optimize this until later when all instructions use the new dst reg reg strategy. Then make change using bitmasks and profile
        // push value to top if use_stack = 1
        self.value_stack
            .resize(self.value_stack.len() + use_stack, val);
        // assign to stack offset (final_index is stack top if use_stack = 1)
        // this is redundant if use_stack = 1, but better than branching
        self.value_stack[final_index] = val;
    }

    pub fn store_offset(&mut self, offset: i16, v: impl Into<Value>) {
        let index = self.stack_base.wrapping_add_signed(offset as isize);
        if index >= self.value_stack.len() {
            self.fail(VmErrorKind::InternalError(format!(
                "store_offset({}): index={} >= len={}",
                offset,
                index,
                self.value_stack.len()
            )));
        }
        self.value_stack[index] = v.into();
    }

    pub fn pop(&mut self) -> Value {
        match self.value_stack.pop() {
            Some(v) => v,
            None => self.fail(VmErrorKind::InternalError("underflow".to_string())),
        }
    }

    pub fn pop_n(&mut self, n: usize) -> Vec<Value> {
        self.value_stack
            .drain(self.value_stack.len() - n..)
            .collect()
    }

    pub fn push_int(&mut self, n: AbraInt) {
        self.push(n);
    }

    pub fn push_str(&mut self, s: String) {
        let s = StringObject::new(s, self);
        let r = Value::from(s);
        self.push(r);
    }

    pub fn push_bool(&mut self, b: bool) {
        self.push(b);
    }

    pub fn push_float(&mut self, f: AbraFloat) {
        self.push(f);
    }

    pub fn construct_variant(&mut self, tag: u16) {
        let value = self.top();
        let variant = EnumObject::new(tag, value, self);
        let r = Value::from(variant);
        self.set_top(r);
    }

    pub fn construct_tuple(&mut self, n: usize) {
        self.construct_struct(n)
    }

    pub fn construct_struct(&mut self, n: usize) {
        let fields = self.pop_n(n);
        let ptr = StructObject::new(fields, self);
        self.push(ptr);
    }

    pub fn construct_array(&mut self, n: usize) {
        let fields = self.pop_n(n);
        let ptr = ArrayObject::new(fields, self);
        self.push(ptr);
    }

    pub fn deconstruct_struct(&mut self) {
        let val = self.pop();
        let s = val.get_struct(self);
        let fields = s.get_fields();
        self.value_stack.extend(fields.iter().rev());
    }

    pub fn deconstruct_array(&mut self) {
        let val = self.pop();
        let arr = val.get_array(self);
        self.value_stack.extend(arr.data.iter().rev());
    }

    pub fn deconstruct_variant(&mut self) {
        let val = self.top();
        let (val, tag) = {
            let variant = val.get_variant(self);
            (variant.val, variant.tag)
        };
        self.set_top(val);
        self.push(tag as AbraInt);
    }

    pub fn array_len(&mut self) -> usize {
        let val = self.top();
        let arr = val.get_array(self);
        arr.data.len()
    }

    pub fn increment_stack_base(&mut self, n: usize) {
        self.stack_base += n;
    }

    pub fn get_pending_host_func(&self) -> Option<u16> {
        self.pending_host_func
    }

    pub fn clear_pending_host_func(&mut self) {
        self.pending_host_func = None;
    }

    pub fn get_error(&self) -> Option<Box<VmError>> {
        self.error.clone()
    }

    fn fail(&self, kind: VmErrorKind) -> ! {
        panic!(
            "{}",
            VmError {
                kind,
                location: self.pc_to_error_location(self.pc),
                trace: self.make_stack_trace(),
            }
        )
    }

    fn make_error(&self, kind: VmErrorKind) -> VmError {
        VmError {
            kind,
            location: self.pc_to_error_location(self.pc),
            trace: self.make_stack_trace(),
        }
    }
}

// Instr is 8 bytes
const _: [(); 8] = [(); size_of::<Instr>()];
#[derive(Debug, Copy, Clone)]
pub enum Instr {
    // Stack manipulation
    Pop,
    Duplicate,
    LoadOffset(i16),
    StoreOffset(i16),
    StoreOffsetImm(i16, u16),

    // Constants
    PushNil(u16),
    PushBool(bool),
    PushInt(u32),
    PushFloat(u32),
    PushString(u32),
    PushAddr(ProgramCounter),

    // Arithmetic
    AddInt(u16, u16, u16),
    AddIntImm(u16, u16, u16),
    SubtractInt(u16, u16, u16),
    SubIntImm(u16, u16, u16),
    MulInt(u16, u16, u16),
    MulIntImm(u16, u16, u16),
    DivideInt(u16, u16, u16),
    DivideIntImm(u16, u16, u16),
    PowerInt(u16, u16, u16),
    PowerIntImm(u16, u16, u16),
    Modulo(u16, u16, u16),
    ModuloImm(u16, u16, u16),
    BitXor(u16, u16, u16),
    WrappingAdd(u16, u16, u16),
    WrappingMul(u16, u16, u16),

    AddFloat(u16, u16, u16),
    AddFloatImm(u16, u16, u16),
    SubFloat(u16, u16, u16),
    SubFloatImm(u16, u16, u16),
    MulFloat(u16, u16, u16),
    MulFloatImm(u16, u16, u16),
    DivFloat(u16, u16, u16),
    DivFloatImm(u16, u16, u16),
    PowerFloat(u16, u16, u16),
    PowerFloatImm(u16, u16, u16),
    Atan2(u16, u16, u16),

    Ceil(u16, u16),
    Floor(u16, u16),
    Round(u16, u16),
    SquareRoot(u16, u16),
    Sin(u16, u16),
    Cos(u16, u16),
    Tan(u16, u16),
    Asin(u16, u16),
    Acos(u16, u16),
    Atan(u16, u16),
    Log(u16, u16),
    Log2(u16, u16),
    Log10(u16, u16),

    // Logical
    Not(u16, u16),

    // Comparison
    LessThanInt(u16, u16, u16),
    LessThanIntImm(u16, u16, u16),
    LessThanOrEqualInt(u16, u16, u16),
    LessThanOrEqualIntImm(u16, u16, u16),
    GreaterThanInt(u16, u16, u16),
    GreaterThanIntImm(u16, u16, u16),
    GreaterThanOrEqualInt(u16, u16, u16),
    GreaterThanOrEqualIntImm(u16, u16, u16),

    LessThanFloat(u16, u16, u16),
    LessThanFloatImm(u16, u16, u16),
    LessThanOrEqualFloat(u16, u16, u16),
    LessThanOrEqualFloatImm(u16, u16, u16),
    GreaterThanFloat(u16, u16, u16),
    GreaterThanFloatImm(u16, u16, u16),
    GreaterThanOrEqualFloat(u16, u16, u16),
    GreaterThanOrEqualFloatImm(u16, u16, u16),

    EqualInt(u16, u16, u16),
    EqualIntImm(u16, u16, u16),
    EqualFloat(u16, u16, u16),
    EqualFloatImm(u16, u16, u16),
    EqualBool(u16, u16, u16),
    EqualString(u16, u16, u16),
    LessThanString(u16, u16, u16),
    LessThanOrEqualString(u16, u16, u16),
    GreaterThanString(u16, u16, u16),
    GreaterThanOrEqualString(u16, u16, u16),

    // Control Flow
    Jump(ProgramCounter),
    JumpIf(ProgramCounter),
    JumpIfFalse(ProgramCounter),
    // JumpIfLessThan(ProgramCounter), // TODO: when jumps are relative and only i16, can add this back
    Call(CallData),
    CallFuncObj(u32),
    CallForeign(u32),
    Return(u32),
    ReturnVoid,
    Stop, // used when returning from main function
    HostFunc(u16),
    PrintString,
    EprintString,
    Panic,
    Exit,
    SpawnTask(u16, ProgramCounter),

    // Data Structures
    ConstructStruct(u16),
    ConstructArray(u16),
    // TODO: it's a shame that simple enums like Red | Blue | Green aren't just represented as an int.
    // TODO: there should be two types of enums: primitive and object enums. Primitive enums are basically just ints and don't require allocations
    // TODO: pattern matching with primitive enums should also be much much faster, equivalent to a switch.
    // TODO: and equality comparison should be as cheap as int comparison
    ConstructVariant { tag: u16 },
    ConstructChannel,
    DeconstructStruct,
    DeconstructArray,
    DeconstructVariant,

    GetField(u16, u16),
    SetField(u16, u16),
    GetIndex(u16, u16),
    SetIndex(u16, u16),

    MakeClosure(u16),

    ArrayPush(u16, u16),
    ArrayPushIntImm(u16, u16),
    ArrayLength(u16, u16),
    ArrayPop(u16, u16),
    ConcatStrings(u16, u16, u16),
    StringNthByte(u16, u16, u16),
    StringCountBytes(u16, u16),
    FloatFromInt(u16, u16),
    IntFromFloat(u16, u16),
    StringFromInt(u16, u16),
    StringFromFloat(u16, u16),
    ChannelRead,
    ChannelWrite,
}

#[derive(Debug, Copy, Clone)]
pub struct CallData(u32);

impl Display for CallData {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "nargs={}, addr={}", self.get_nargs(), self.get_addr())
    }
}

// TODO: this wouldn't be necessary if jumps used i16 offsets
impl CallData {
    const NARGS_NBITS: u32 = 5;
    const NARGS_SHIFT: u32 = 32 - Self::NARGS_NBITS;
    const NARGS_MASK: u32 = 0b11111 << Self::NARGS_SHIFT;
    const ADDR_MASK: u32 = !Self::NARGS_MASK;

    pub(crate) fn new(nargs: u32, addr: u32) -> Self {
        debug_assert!(addr <= Self::ADDR_MASK);
        let repr = addr | nargs << Self::NARGS_SHIFT;
        CallData(repr)
    }

    fn get_addr(&self) -> u32 {
        self.0 & Self::ADDR_MASK
    }

    fn get_nargs(&self) -> u32 {
        self.0 >> Self::NARGS_SHIFT
    }
}

// Value is 16 bytes
// While this wastes memory, the extra space could be used down the line for
// - builtin Vec3(f32,f32,f32) type
// - small-string optimization (inline string inside Value). Especially useful for single char strings
// - vtable index
const _: [(); 16] = [(); size_of::<Value>()];
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Value(u64, ValueTag);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueTag {
    Int,
    Float,
    Bool,
    Struct,
    Array,
    Variant,
    String,
    Channel,
    Addr,
}

impl ValueTag {
    fn is_pointer(&self) -> bool {
        match self {
            ValueTag::Int | ValueTag::Float | ValueTag::Bool | ValueTag::Addr => false,
            ValueTag::Struct
            | ValueTag::Array
            | ValueTag::Variant
            | ValueTag::String
            | ValueTag::Channel => true,
        }
    }

    fn to_expected_type(self) -> ExpectedType {
        match self {
            ValueTag::Int => ExpectedType::Int,
            ValueTag::Float => ExpectedType::Float,
            ValueTag::Bool => ExpectedType::Bool,
            ValueTag::Struct => ExpectedType::Struct,
            ValueTag::Array => ExpectedType::Array,
            ValueTag::Variant => ExpectedType::Variant,
            ValueTag::String => ExpectedType::String,
            ValueTag::Channel => ExpectedType::Channel,
            ValueTag::Addr => ExpectedType::Addr,
        }
    }
}

impl Display for ValueTag {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            ValueTag::Int => write!(f, "int"),
            ValueTag::Float => write!(f, "float"),
            ValueTag::Bool => write!(f, "bool"),
            ValueTag::Struct => write!(f, "struct"),
            ValueTag::Array => write!(f, "array"),
            ValueTag::Variant => write!(f, "variant"),
            ValueTag::String => write!(f, "string"),
            ValueTag::Channel => write!(f, "channel"),
            ValueTag::Addr => write!(f, "address"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExpectedType {
    Int,
    Float,
    Bool,
    HeapObject,
    Struct,
    Array,
    Variant,
    String,
    Addr,
    Channel,
}

impl Display for ExpectedType {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            ExpectedType::Int => write!(f, "int"),
            ExpectedType::Float => write!(f, "float"),
            ExpectedType::Bool => write!(f, "bool"),
            ExpectedType::HeapObject => write!(f, "heap object"),
            ExpectedType::Struct => write!(f, "struct"),
            ExpectedType::Array => write!(f, "array"),
            ExpectedType::Variant => write!(f, "variant"),
            ExpectedType::String => write!(f, "string"),
            ExpectedType::Channel => write!(f, "channel"),
            ExpectedType::Addr => write!(f, "address"),
        }
    }
}

impl Value {
    fn check_type(&self, _vm: &VmGreenThread, tag: ValueTag) {
        if cfg!(debug_assertions) && self.1 != tag {
            _vm.fail(VmErrorKind::WrongType(tag.to_expected_type(), self.1));
        }
    }
    // TODO: basically all of these are actually unsafe functions, they should never be used directly by a user
    pub fn get_int(&self, _vm: &VmGreenThread) -> AbraInt {
        self.check_type(_vm, ValueTag::Int);
        self.0 as AbraInt
    }

    pub fn get_float(&self, _vm: &VmGreenThread) -> AbraFloat {
        self.check_type(_vm, ValueTag::Float);
        AbraFloat::from_bits(self.0)
    }

    pub fn get_bool(&self, _vm: &VmGreenThread) -> bool {
        self.check_type(_vm, ValueTag::Bool);
        self.0 != 0
    }

    unsafe fn get_object_header<'a>(&self) -> &'a mut ObjectHeader {
        debug_assert!(self.1.is_pointer());
        unsafe { &mut *(self.0 as *mut ObjectHeader) }
    }

    fn get_struct<'a>(&self, _vm: &mut VmGreenThread) -> &'a StructObject {
        self.check_type(_vm, ValueTag::Struct);
        unsafe { &*(self.0 as *const StructObject) }
    }

    unsafe fn get_struct_mut<'a>(&self, _vm: &mut VmGreenThread) -> &'a mut StructObject {
        self.check_type(_vm, ValueTag::Struct);
        unsafe { &mut *(self.0 as *mut StructObject) }
    }

    fn get_array<'a>(&self, _vm: &mut VmGreenThread) -> &'a ArrayObject
    where
        Self: Sized,
    {
        self.check_type(_vm, ValueTag::Array);
        unsafe { &*(self.0 as *const ArrayObject) }
    }

    unsafe fn get_array_mut<'a>(&self, _vm: &mut VmGreenThread) -> &'a mut ArrayObject
    where
        Self: Sized,
    {
        self.check_type(_vm, ValueTag::Array);
        unsafe { &mut *(self.0 as *mut ArrayObject) }
    }

    unsafe fn get_channel<'a>(&self, _vm: &mut VmGreenThread) -> &'a ChannelObject
    where
        Self: Sized,
    {
        self.check_type(_vm, ValueTag::Channel);
        unsafe { &*(self.0 as *const ChannelObject) }
    }

    unsafe fn get_channel_mut<'a>(&self, _vm: &mut VmGreenThread) -> &'a mut ChannelObject
    where
        Self: Sized,
    {
        self.check_type(_vm, ValueTag::Channel);
        unsafe { &mut *(self.0 as *mut ChannelObject) }
    }

    fn get_variant<'a>(&self, _vm: &VmGreenThread) -> &'a EnumObject
    where
        Self: Sized,
    {
        self.check_type(_vm, ValueTag::Variant);
        unsafe { &mut *(self.0 as *mut EnumObject) }
    }

    pub fn view_string<'a>(&self, _vm: &VmGreenThread) -> &'a str {
        self.check_type(_vm, ValueTag::String);
        let so = unsafe { &*(self.0 as *const StringObject) };
        &so.str
    }

    fn get_addr(&self, _vm: &VmGreenThread) -> ProgramCounter {
        self.check_type(_vm, ValueTag::Addr);
        ProgramCounter(self.0 as u32)
    }
}

impl Value {
    fn deep_copy(
        self,
        vm: &mut VmGreenThread,
        allocations: &mut Vec<(*mut ObjectHeader, usize)>,
    ) -> Value {
        let (copied, nbytes): (Value, usize) = match self.1 {
            ValueTag::Int | ValueTag::Float | ValueTag::Bool | ValueTag::Addr => return self,
            ValueTag::Struct => {
                let struct_obj = self.get_struct(vm);
                let mut fields = vec![];
                for field in struct_obj.get_fields() {
                    fields.push(field.deep_copy(vm, allocations));
                }
                let (obj, nbytes) = StructObject::allocate(fields);
                (obj.into(), nbytes)
            }
            ValueTag::Array => {
                let array_obj = self.get_array(vm);
                let mut elems = vec![];
                for elem in &array_obj.data {
                    elems.push(elem.deep_copy(vm, allocations));
                }
                let (arr, nbytes) = ArrayObject::allocate(elems);
                (arr.into(), nbytes)
            }
            ValueTag::Variant => {
                let variant_obj = self.get_variant(vm);
                let tag = variant_obj.tag;
                let val = variant_obj.val.deep_copy(vm, allocations);
                let (variant, nbytes) = EnumObject::allocate(tag, val);
                (variant.into(), nbytes)
            }
            ValueTag::String => {
                let content = self.view_string(vm);
                let (str, nbytes) = StringObject::allocate(content.to_string());
                (str.into(), nbytes)
            }
            ValueTag::Channel => {
                let channel_obj = unsafe { self.get_channel(vm) };
                let (chan, nbytes) = ChannelObject::allocate(channel_obj.data.clone());
                (chan.into(), nbytes)
            }
        };
        let header = unsafe { copied.get_object_header() } as *mut ObjectHeader;
        allocations.push((header, nbytes));
        copied
    }
}

impl From<bool> for Value {
    fn from(b: bool) -> Self {
        Self(b as u64, ValueTag::Bool)
    }
}

impl From<AbraInt> for Value {
    fn from(n: AbraInt) -> Self {
        Self(n as u64, ValueTag::Int)
    }
}

impl From<AbraFloat> for Value {
    fn from(n: AbraFloat) -> Self {
        Self(AbraFloat::to_bits(n), ValueTag::Float)
    }
}

impl From<ProgramCounter> for Value {
    fn from(n: ProgramCounter) -> Self {
        Self(n.0 as u64, ValueTag::Addr)
    }
}

impl From<*mut ArrayObject> for Value {
    fn from(ptr: *mut ArrayObject) -> Self {
        Self(ptr as u64, ValueTag::Array)
    }
}

impl From<*mut StructObject> for Value {
    fn from(ptr: *mut StructObject) -> Self {
        Self(ptr as u64, ValueTag::Struct)
    }
}

impl From<*mut EnumObject> for Value {
    fn from(ptr: *mut EnumObject) -> Self {
        Self(ptr as u64, ValueTag::Variant)
    }
}

impl From<*mut StringObject> for Value {
    fn from(ptr: *mut StringObject) -> Self {
        Self(ptr as u64, ValueTag::String)
    }
}

impl From<*mut ChannelObject> for Value {
    fn from(ptr: *mut ChannelObject) -> Self {
        Self(ptr as u64, ValueTag::Channel)
    }
}

#[derive(Debug)]
struct CallFrame {
    pc: ProgramCounter,
    stack_base: usize,
    nargs: u32,
}

// NEW reference types

#[derive(PartialEq, Eq, Debug)]
enum GcState {
    Idle,
    Marking,
    Sweeping { index: usize },
}

#[repr(C)]
struct ObjectHeader {
    kind: ObjectKind,
    visited: bool,
    no_gc: bool,
}

impl ObjectHeader {
    unsafe fn update_heap_records(obj: *mut ObjectHeader, nbytes: usize, vm: &mut VmGreenThread) {
        unsafe {
            (*obj).visited = match &vm.gc_state {
                GcState::Idle => false,
                GcState::Marking | GcState::Sweeping { .. } => true,
            };
        }
        vm.heap_list.push(obj);
        if vm.gc_state == GcState::Marking {
            vm.gray_stack.push(obj);
        }
        vm.heap_size += nbytes;
        vm.gc_debt += nbytes;
    }

    unsafe fn dealloc(&mut self, heap_size: &mut usize) {
        let kind = self.kind;
        match kind {
            ObjectKind::String => {
                let ptr = self as *mut Self as *mut StringObject;
                let obj = unsafe { &mut *ptr };
                *heap_size -= obj.nbytes();
                let _ = unsafe { Box::from_raw(ptr) };
            }
            ObjectKind::Enum => {
                let ptr = self as *mut Self as *mut EnumObject;
                let obj = unsafe { &mut *ptr };
                *heap_size -= obj.nbytes();
                let _ = unsafe { Box::from_raw(ptr) };
            }
            ObjectKind::Struct => {
                let obj = unsafe { &*(self as *mut Self as *mut StructObject) };
                let layout = obj.layout();
                *heap_size -= obj.nbytes();
                unsafe { dealloc(self as *mut ObjectHeader as *mut u8, layout) };
            }
            ObjectKind::Array => {
                let ptr = self as *mut Self as *mut ArrayObject;
                let obj = unsafe { &mut *ptr };
                *heap_size -= obj.nbytes();
                let _ = unsafe { Box::from_raw(ptr) };
            }
            ObjectKind::Channel => {
                let ptr = self as *mut Self as *mut ChannelObject;
                let obj = unsafe { &mut *ptr };
                *heap_size -= obj.nbytes();
                let _ = unsafe { Box::from_raw(ptr) };
            }
        }
    }

    fn nbytes(&self) -> usize {
        let kind = self.kind;
        match kind {
            ObjectKind::String => {
                let ptr = self as *const Self as *const StringObject;
                let obj = unsafe { &*ptr };
                obj.nbytes()
            }
            ObjectKind::Enum => {
                let ptr = self as *const Self as *const EnumObject;
                let obj = unsafe { &*ptr };
                obj.nbytes()
            }
            ObjectKind::Struct => {
                let obj = unsafe { &*(self as *const Self as *const StructObject) };
                obj.nbytes()
            }
            ObjectKind::Array => {
                let ptr = self as *const Self as *const ArrayObject;
                let obj = unsafe { &*ptr };
                obj.nbytes()
            }
            ObjectKind::Channel => {
                let ptr = self as *const Self as *const ChannelObject;
                let obj = unsafe { &*ptr };
                obj.nbytes()
            }
        }
    }
}

#[derive(Copy, Clone)]
#[repr(C)]
enum ObjectKind {
    Enum,
    Array,
    Struct,
    String,
    Channel,
}
#[repr(C)]
struct StructObject {
    header: ObjectHeader,
    len: usize,
    // data: [PackedValue],
}

impl StructObject {
    fn new(data: Vec<Value>, vm: &mut VmGreenThread) -> *mut StructObject {
        let (obj, nbytes) = Self::allocate(data);
        unsafe { ObjectHeader::update_heap_records(obj as *mut ObjectHeader, nbytes, vm) };
        obj
    }

    fn allocate(data: Vec<Value>) -> (*mut StructObject, usize) {
        let len = data.len();
        let layout = Self::layout_helper(len);
        let prefix_size = size_of::<StructObject>();

        unsafe {
            let raw = alloc(layout);
            if raw.is_null() {
                std::alloc::handle_alloc_error(layout);
            }

            let obj = raw as *mut StructObject;
            ptr::write(
                obj,
                StructObject {
                    header: ObjectHeader {
                        kind: ObjectKind::Struct,
                        visited: false,
                        no_gc: false,
                    },
                    len,
                },
            );

            let base = raw.add(prefix_size) as *mut Value;
            let src = data.as_ptr();

            for i in 0..len {
                ptr::write(base.add(i), ptr::read(src.add(i)));
            }

            (obj, layout.size())
        }
    }

    fn header_ptr(self: &mut StructObject) -> *mut ObjectHeader {
        self as *mut Self as *mut ObjectHeader
    }

    fn layout(&self) -> Layout {
        Self::layout_helper(self.len)
    }

    fn nbytes(&self) -> usize {
        self.layout().size()
    }

    fn layout_helper(len: usize) -> Layout {
        let prefix_size = size_of::<StructObject>();
        let value_size = size_of::<Value>();
        let align = align_of::<StructObject>().max(align_of::<Value>());

        let total_size = prefix_size + len * value_size;
        Layout::from_size_align(total_size, align).unwrap()
    }

    fn get_fields(&self) -> &[Value] {
        unsafe { std::slice::from_raw_parts(self.data_ptr(), self.len) }
    }

    fn get_fields_mut(&mut self) -> &mut [Value] {
        unsafe { std::slice::from_raw_parts_mut(self.data_ptr(), self.len) }
    }

    fn data_ptr(&self) -> *mut Value {
        unsafe {
            (self as *const StructObject as *mut u8).add(size_of::<StructObject>()) as *mut Value
        }
    }
}

#[repr(C)]
struct ArrayObject {
    header: ObjectHeader,
    data: Vec<Value>,
}

impl ArrayObject {
    fn new(data: Vec<Value>, vm: &mut VmGreenThread) -> *mut ArrayObject {
        let (arr, nbytes) = Self::allocate(data);
        unsafe { ObjectHeader::update_heap_records(arr as *mut ObjectHeader, nbytes, vm) };
        arr
    }

    fn allocate(data: Vec<Value>) -> (*mut ArrayObject, usize) {
        let header = ObjectHeader {
            kind: ObjectKind::Array,
            visited: false,
            no_gc: false,
        };
        let b = Box::new(ArrayObject { header, data });
        let arr = Box::leak(b);
        let nbytes = arr.nbytes();
        (arr, nbytes)
    }

    fn header_ptr(&mut self) -> *mut ObjectHeader {
        self as *mut Self as *mut ObjectHeader
    }

    fn nbytes(&self) -> usize {
        size_of::<Self>() + self.data.capacity() * size_of::<Value>()
    }
}

struct ChannelMessage {
    value: Value,
    allocations: Vec<(*mut ObjectHeader, usize)>,
}

impl Drop for ChannelMessage {
    fn drop(&mut self) {
        for (ptr, nbytes) in self.allocations.drain(..) {
            let mut heap_size = nbytes;
            unsafe { (*ptr).dealloc(&mut heap_size) };
        }
    }
}

#[repr(C)]
struct ChannelObject {
    header: ObjectHeader,
    // TODO: instead of Arc Mutex VecDeque there's probably something much better
    data: Arc<Mutex<VecDeque<ChannelMessage>>>,
}

impl ChannelObject {
    fn new(vm: &mut VmGreenThread) -> *mut ChannelObject {
        ChannelObject::new_with_data(vm, Arc::new(Mutex::new(VecDeque::new())))
    }

    fn new_with_data(
        vm: &mut VmGreenThread,
        data: Arc<Mutex<VecDeque<ChannelMessage>>>,
    ) -> *mut ChannelObject {
        let (chan, nbytes) = Self::allocate(data);
        unsafe { ObjectHeader::update_heap_records(chan as *mut ObjectHeader, nbytes, vm) };
        chan
    }

    fn allocate(data: Arc<Mutex<VecDeque<ChannelMessage>>>) -> (*mut ChannelObject, usize) {
        let header = ObjectHeader {
            kind: ObjectKind::Channel,
            visited: false,
            no_gc: false,
        };
        let b = Box::new(ChannelObject { header, data });
        let chan = Box::leak(b);
        let nbytes = chan.nbytes();
        (chan, nbytes)
    }

    fn read_value(&self) -> Option<ChannelMessage> {
        let mut data = self.data.lock().unwrap();
        // TODO: it would be better to put this thread to sleep instead of constantly trying and failing to read from the channel
        data.pop_front()
    }

    fn write_value(&self, message: ChannelMessage) {
        let mut data = self.data.lock().unwrap();
        data.push_back(message);
    }

    fn nbytes(&self) -> usize {
        // TODO: the actual data in the channel should be accounted for. However, it shouldn't be counted for every Vm that shares it...
        size_of::<Self>() // + self.data.capacity() * size_of::<Value>()
    }
}

#[repr(C)]
struct EnumObject {
    header: ObjectHeader,
    tag: u16,
    val: Value,
}

impl EnumObject {
    fn new(tag: u16, val: Value, vm: &mut VmGreenThread) -> *mut EnumObject {
        let (variant, nbytes) = Self::allocate(tag, val);
        unsafe { ObjectHeader::update_heap_records(variant as *mut ObjectHeader, nbytes, vm) };
        variant
    }

    fn allocate(tag: u16, val: Value) -> (*mut EnumObject, usize) {
        let header = ObjectHeader {
            kind: ObjectKind::Enum,
            visited: false,
            no_gc: false,
        };
        let b = Box::new(EnumObject { header, tag, val });
        let variant = Box::leak(b);
        let nbytes = variant.nbytes();
        (variant, nbytes)
    }

    fn nbytes(&self) -> usize {
        size_of::<Self>()
    }
}

#[repr(C)]
struct StringObject {
    header: ObjectHeader,
    str: String,
}

impl StringObject {
    fn new(str: String, vm: &mut VmGreenThread) -> *mut StringObject {
        let (str, nbytes) = Self::allocate(str);
        unsafe { ObjectHeader::update_heap_records(str as *mut ObjectHeader, nbytes, vm) };
        str
    }

    fn allocate(str: String) -> (*mut StringObject, usize) {
        let header = ObjectHeader {
            kind: ObjectKind::String,
            visited: false,
            no_gc: false,
        };
        let b = Box::new(StringObject { header, str });
        let str = Box::leak(b);
        let nbytes = str.nbytes();
        (str, nbytes)
    }

    fn new_static(str: String, vm_shared_readonly: &mut VmSharedReadonly) -> *mut StringObject {
        let header = ObjectHeader {
            kind: ObjectKind::String,
            visited: false,
            no_gc: true,
        };
        let b = Box::new(StringObject { header, str });
        let str = Box::leak(b);

        vm_shared_readonly.heap_size += str.nbytes();

        str
    }

    fn nbytes(&self) -> usize {
        size_of::<StringObject>() + self.str.capacity()
    }
}

impl VmGreenThread {
    pub fn run(&mut self) {
        self.validate();
        loop {
            if !self.step() {
                return;
            }
            self.maybe_gc();
        }
    }

    /// Runs at most `steps` instructions and returns the number executed.
    pub fn run_n_steps(&mut self, steps: u32) -> u32 {
        self.validate();
        let mut remaining_steps = steps;
        while remaining_steps > 0 {
            self.maybe_gc();
            remaining_steps -= 1;
            if !self.step() {
                break;
            }
        }
        steps - remaining_steps
    }

    fn validate(&self) {
        if self.pending_host_func.is_some() {
            panic!("must handle pending host func");
        }
        if self.error.is_some() {
            panic!("forgot to check error on vm");
        }
        if self.done {
            panic!("can't run vm. already done executing");
        }
    }

    #[inline(always)]
    fn step(&mut self) -> bool {
        let instr = self.shared.program[self.pc.get()];

        self.pc.0 += 1;
        match instr {
            Instr::PushNil(n) => {
                for _ in 0..n {
                    self.push(0);
                }
            }
            Instr::PushInt(n) => {
                self.push(self.shared.int_constants[n as usize]);
            }
            Instr::PushFloat(f) => {
                self.push(self.shared.float_constants[f as usize]);
            }
            Instr::PushBool(b) => {
                self.push(b);
            }
            Instr::PushString(idx) => {
                let s = self.shared.static_strings[idx as usize];
                self.push(s);
            }
            Instr::PushAddr(addr) => {
                self.push(addr);
            }
            Instr::Pop => {
                self.pop();
            }
            Instr::Duplicate => {
                let v = self.top();
                self.push(v);
            }
            Instr::LoadOffset(n) => {
                let v = self.load_offset(n);
                self.push(v);
            }
            Instr::StoreOffset(n) => {
                let v = self.pop();
                self.store_offset(n, v);
            }
            Instr::StoreOffsetImm(n, imm) => {
                self.store_offset(n, self.shared.int_constants[imm as usize]);
            }
            Instr::AddInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_add(b) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::AddIntImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_add(self.shared.int_constants[imm as usize]) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::SubtractInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_sub(b) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::SubIntImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_sub(self.shared.int_constants[imm as usize]) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::MulInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_mul(b) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::MulIntImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_mul(self.shared.int_constants[imm as usize]) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::DivideInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                if b == 0 {
                    self.error = Some(self.make_error(VmErrorKind::DivisionByZero).into());
                    return false;
                }
                let Some(c) = a.checked_div(b) else {
                    self.error = Some(self.make_error(VmErrorKind::DivisionByZero).into());
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::DivideIntImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_div(self.shared.int_constants[imm as usize]) else {
                    self.error = Some(self.make_error(VmErrorKind::DivisionByZero).into());
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::PowerInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_pow(b as u32) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::PowerIntImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_pow(self.shared.int_constants[imm as usize] as u32) else {
                    self.error = Some(
                        self.make_error(VmErrorKind::IntegerOverflowUnderflow)
                            .into(),
                    );
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::Modulo(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let Some(c) = a.checked_rem_euclid(b) else {
                    self.error = Some(self.make_error(VmErrorKind::DivisionByZero).into());
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::ModuloImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_int(self);
                let b = self.shared.int_constants[imm as usize];
                let Some(c) = a.checked_rem_euclid(b) else {
                    self.error = Some(self.make_error(VmErrorKind::DivisionByZero).into());
                    return false;
                };
                self.store_offset_or_top(dest, c);
            }
            Instr::BitXor(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let c = a ^ b;
                self.store_offset_or_top(dest, c);
            }
            Instr::WrappingAdd(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let c = a.wrapping_add(b);
                self.store_offset_or_top(dest, c);
            }
            Instr::WrappingMul(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                let c = a.wrapping_mul(b);
                self.store_offset_or_top(dest, c);
            }
            Instr::AddFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a + b);
            }
            Instr::AddFloatImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a + self.shared.float_constants[imm as usize]);
            }
            Instr::SubFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a - b);
            }
            Instr::SubFloatImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a - self.shared.float_constants[imm as usize]);
            }
            Instr::MulFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a * b);
            }
            Instr::MulFloatImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a * self.shared.float_constants[imm as usize]);
            }
            Instr::DivFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                if b == 0.0 {
                    self.error = Some(self.make_error(VmErrorKind::DivisionByZero).into());
                    return false;
                }
                self.store_offset_or_top(dest, a / b);
            }
            Instr::DivFloatImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a / self.shared.float_constants[imm as usize]);
            }
            Instr::PowerFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.powf(b));
            }
            Instr::PowerFloatImm(dest, reg1, imm) => {
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.powf(self.shared.float_constants[imm as usize]));
            }
            Instr::Atan2(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.atan2(b));
            }
            Instr::Ceil(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.ceil());
            }
            Instr::Floor(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.floor());
            }
            Instr::Round(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.round());
            }
            Instr::SquareRoot(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.sqrt());
            }
            Instr::Sin(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.sin());
            }
            Instr::Cos(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.cos());
            }
            Instr::Tan(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.tan());
            }
            Instr::Asin(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.asin());
            }
            Instr::Acos(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.acos());
            }
            Instr::Atan(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.atan());
            }
            Instr::Log(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.ln());
            }
            Instr::Log2(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.log2());
            }
            Instr::Log10(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_float(self);
                self.store_offset_or_top(dest, a.log10());
            }
            Instr::Not(dest, reg) => {
                let a = self.load_offset_or_top(reg).get_bool(self);
                self.store_offset_or_top(dest, !a);
            }
            Instr::LessThanInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a < b);
            }
            Instr::LessThanIntImm(dest, reg1, imm) => {
                let b = self.shared.int_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a < b);
            }
            Instr::LessThanOrEqualInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a <= b);
            }
            Instr::LessThanOrEqualIntImm(dest, reg1, imm) => {
                let b = self.shared.int_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a <= b);
            }
            Instr::GreaterThanInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a > b);
            }
            Instr::GreaterThanIntImm(dest, reg1, imm) => {
                let b = self.shared.int_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a > b);
            }
            Instr::GreaterThanOrEqualInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a >= b);
            }
            Instr::GreaterThanOrEqualIntImm(dest, reg1, imm) => {
                let b = self.shared.int_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a >= b);
            }
            Instr::LessThanFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_lt());
            }
            Instr::LessThanFloatImm(dest, reg1, imm) => {
                let b = self.shared.float_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_lt());
            }
            Instr::LessThanOrEqualFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_le());
            }
            Instr::LessThanOrEqualFloatImm(dest, reg1, imm) => {
                let b = self.shared.float_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_le());
            }
            Instr::GreaterThanFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_gt());
            }
            Instr::GreaterThanFloatImm(dest, reg1, imm) => {
                let b = self.shared.float_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_gt());
            }
            Instr::GreaterThanOrEqualFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_ge());
            }
            Instr::GreaterThanOrEqualFloatImm(dest, reg1, imm) => {
                let b = self.shared.float_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_ge());
            }
            Instr::EqualInt(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_int(self);
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a == b);
            }
            Instr::EqualIntImm(dest, reg1, imm) => {
                let b = self.shared.int_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_int(self);
                self.store_offset_or_top(dest, a == b);
            }
            Instr::EqualFloat(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_float(self);
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_eq());
            }
            Instr::EqualFloatImm(dest, reg1, imm) => {
                let b = self.shared.float_constants[imm as usize];
                let a = self.load_offset_or_top(reg1).get_float(self);
                self.store_offset_or_top(dest, a.total_cmp(&b).is_eq());
            }
            Instr::EqualBool(dest, reg1, reg2) => {
                let b = self.load_offset_or_top(reg2).get_bool(self);
                let a = self.load_offset_or_top(reg1).get_bool(self);
                self.store_offset_or_top(dest, a == b);
            }
            Instr::EqualString(dest, reg1, reg2) => {
                if self.string_op_index1 == 0 {
                    self.string_operand2 = self.load_offset_or_top(reg2);
                    self.string_operand1 = self.load_offset_or_top(reg1);
                }
                let b = self.string_operand2.view_string(self);
                let a = self.string_operand1.view_string(self);
                // if we've already looked at every character, true
                if self.string_op_index1 == a.len() && self.string_op_index1 == b.len() {
                    self.store_offset_or_top(dest, true);
                    self.string_op_index1 = 0;
                }
                // if the strings are different lengths or the ith character is different, false
                else if a.len() != b.len()
                    || a.as_bytes()[self.string_op_index1] != b.as_bytes()[self.string_op_index1]
                {
                    self.store_offset_or_top(dest, false);
                    self.string_op_index1 = 0;
                } else {
                    self.pc.0 -= 1;
                    self.string_op_index1 += 1;
                }
            }
            Instr::LessThanString(dest, reg1, reg2) => {
                if self.string_op_index1 == 0 {
                    self.string_operand2 = self.load_offset_or_top(reg2);
                    self.string_operand1 = self.load_offset_or_top(reg1);
                }
                let b = self.string_operand2.view_string(self);
                let a = self.string_operand1.view_string(self);
                let a_bytes = a.as_bytes();
                let b_bytes = b.as_bytes();
                let idx = self.string_op_index1;
                if idx == a_bytes.len() || idx == b_bytes.len() {
                    // one or both strings exhausted
                    self.store_offset_or_top(dest, a_bytes.len() < b_bytes.len());
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] < b_bytes[idx] {
                    self.store_offset_or_top(dest, true);
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] > b_bytes[idx] {
                    self.store_offset_or_top(dest, false);
                    self.string_op_index1 = 0;
                } else {
                    self.pc.0 -= 1;
                    self.string_op_index1 += 1;
                }
            }
            Instr::LessThanOrEqualString(dest, reg1, reg2) => {
                if self.string_op_index1 == 0 {
                    self.string_operand2 = self.load_offset_or_top(reg2);
                    self.string_operand1 = self.load_offset_or_top(reg1);
                }
                let b = self.string_operand2.view_string(self);
                let a = self.string_operand1.view_string(self);
                let a_bytes = a.as_bytes();
                let b_bytes = b.as_bytes();
                let idx = self.string_op_index1;
                if idx == a_bytes.len() || idx == b_bytes.len() {
                    self.store_offset_or_top(dest, a_bytes.len() <= b_bytes.len());
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] < b_bytes[idx] {
                    self.store_offset_or_top(dest, true);
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] > b_bytes[idx] {
                    self.store_offset_or_top(dest, false);
                    self.string_op_index1 = 0;
                } else {
                    self.pc.0 -= 1;
                    self.string_op_index1 += 1;
                }
            }
            Instr::GreaterThanString(dest, reg1, reg2) => {
                if self.string_op_index1 == 0 {
                    self.string_operand2 = self.load_offset_or_top(reg2);
                    self.string_operand1 = self.load_offset_or_top(reg1);
                }
                let b = self.string_operand2.view_string(self);
                let a = self.string_operand1.view_string(self);
                let a_bytes = a.as_bytes();
                let b_bytes = b.as_bytes();
                let idx = self.string_op_index1;
                if idx == a_bytes.len() || idx == b_bytes.len() {
                    self.store_offset_or_top(dest, a_bytes.len() > b_bytes.len());
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] > b_bytes[idx] {
                    self.store_offset_or_top(dest, true);
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] < b_bytes[idx] {
                    self.store_offset_or_top(dest, false);
                    self.string_op_index1 = 0;
                } else {
                    self.pc.0 -= 1;
                    self.string_op_index1 += 1;
                }
            }
            Instr::GreaterThanOrEqualString(dest, reg1, reg2) => {
                if self.string_op_index1 == 0 {
                    self.string_operand2 = self.load_offset_or_top(reg2);
                    self.string_operand1 = self.load_offset_or_top(reg1);
                }
                let b = self.string_operand2.view_string(self);
                let a = self.string_operand1.view_string(self);
                let a_bytes = a.as_bytes();
                let b_bytes = b.as_bytes();
                let idx = self.string_op_index1;
                if idx == a_bytes.len() || idx == b_bytes.len() {
                    self.store_offset_or_top(dest, a_bytes.len() >= b_bytes.len());
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] > b_bytes[idx] {
                    self.store_offset_or_top(dest, true);
                    self.string_op_index1 = 0;
                } else if a_bytes[idx] < b_bytes[idx] {
                    self.store_offset_or_top(dest, false);
                    self.string_op_index1 = 0;
                } else {
                    self.pc.0 -= 1;
                    self.string_op_index1 += 1;
                }
            }
            Instr::Jump(target) => {
                self.pc = target;
            }
            Instr::JumpIf(target) => {
                let v = self.pop_bool();
                if v {
                    self.pc = target;
                }
            }
            Instr::JumpIfFalse(target) => {
                let v = self.pop_bool();
                if !v {
                    self.pc = target;
                }
            }
            Instr::Call(call_data) => {
                let nargs = call_data.get_nargs();
                let target = call_data.get_addr();
                self.call_stack.push(CallFrame {
                    pc: self.pc,
                    stack_base: self.stack_base,
                    nargs,
                });
                self.pc = ProgramCounter(target);
                self.stack_base = self.value_stack.len();
            }
            Instr::CallFuncObj(nargs) => {
                let top = self.pop();
                let mut fields = top.get_struct(self).get_fields().iter();
                let addr = fields.next().unwrap().get_addr(self);
                self.call_stack.push(CallFrame {
                    pc: self.pc,
                    stack_base: self.stack_base,
                    nargs,
                });

                self.pc = addr;
                self.stack_base = self.value_stack.len();

                // captured values
                self.value_stack.extend(fields);
            }
            Instr::Return(nargs) => {
                let idx = self.stack_base - nargs as usize;
                let v = self.top();
                self.value_stack[idx] = v;

                let frame = self.call_stack.pop().unwrap();
                self.pc = frame.pc;
                self.value_stack
                    .truncate(self.stack_base - (frame.nargs as usize) + 1);
                self.stack_base = frame.stack_base;
            }
            Instr::ReturnVoid => {
                let frame = self.call_stack.pop().unwrap();
                self.pc = frame.pc;
                self.value_stack
                    .truncate(self.stack_base - (frame.nargs as usize));
                self.stack_base = frame.stack_base;
            }
            Instr::Stop => {
                self.done = true;
                return false;
            }
            Instr::Panic => {
                let msg = self.pop().view_string(self);
                self.error = Some(Box::new(
                    self.make_error(VmErrorKind::Panic(msg.to_string())),
                ));
                return false;
            }
            Instr::Exit => {
                let code = self.pop().get_int(self);
                self.return_code = code;
                self.done = true;
                return false;
            }
            Instr::ConstructChannel => {
                let ptr = ChannelObject::new(self);
                self.push(ptr);
            }
            Instr::SpawnTask(ncaptures, target) => {
                let mut new_thread =
                    VmGreenThread::new(self.shared.clone(), self.new_threads_sender.clone());
                new_thread.pc = target;
                let captures = self.pop_n(ncaptures as usize);
                let mut allocations = vec![];
                // TODO: must be made incremental
                for capture in captures {
                    let copied_val = capture.deep_copy(&mut new_thread, &mut allocations);
                    new_thread.push(copied_val);
                }
                for (ptr, nbytes) in allocations {
                    unsafe { ObjectHeader::update_heap_records(ptr, nbytes, &mut new_thread) };
                }
                // new_thread.stack_base += ncaptures as usize;
                self.new_threads_sender.send(new_thread.into()).unwrap();
            }
            Instr::ChannelRead => {
                let chan = self.pop(); // TODO: use registers
                let chan_obj = unsafe { chan.get_channel(self) };
                let message = chan_obj.read_value();
                match message {
                    Some(mut message) => {
                        for (ptr, nbytes) in message.allocations.drain(..) {
                            unsafe { ObjectHeader::update_heap_records(ptr, nbytes, self) };
                        }
                        self.push(message.value)
                    } // TODO: use registers
                    None => {
                        self.push(chan);
                        self.pc.0 -= 1;
                    }
                }
            }
            Instr::ChannelWrite => {
                let val = self.pop(); // TODO: use registers
                let chan = self.pop(); // TODO: use registers
                let mut allocations = vec![];
                let value = val.deep_copy(self, &mut allocations);
                let chan = unsafe { chan.get_channel_mut(self) };
                chan.write_value(ChannelMessage { value, allocations });
            }
            Instr::ConstructStruct(n) => self.construct_struct(n as usize),
            Instr::ConstructArray(n) => self.construct_array(n as usize),
            Instr::DeconstructStruct => {
                self.deconstruct_struct();
            }
            Instr::DeconstructArray => {
                self.deconstruct_array();
            }
            Instr::DeconstructVariant => {
                self.deconstruct_variant();
            }
            Instr::GetField(index, offset) => {
                let val = self.load_offset_or_top(offset);
                let s = val.get_struct(self);
                let field = s.get_fields()[index as usize];
                self.push(field);
            }
            Instr::SetField(index, offset) => {
                let val = self.load_offset_or_top(offset);
                let rvalue = self.pop();
                let s = unsafe { val.get_struct_mut(self) };

                self.write_barrier(s.header_ptr(), rvalue);
                s.get_fields_mut()[index as usize] = rvalue;
            }
            Instr::GetIndex(reg1, reg2) => {
                let idx = self.load_offset_or_top(reg2).get_int(self);
                let val = self.load_offset_or_top(reg1);
                let arr = val.get_array(self);
                if idx as usize >= arr.data.len() || idx < 0 {
                    self.error = Some(self.make_error(VmErrorKind::ArrayOutOfBounds).into());
                    return false;
                }
                let field = arr.data[idx as usize];
                self.push(field);
            }
            Instr::SetIndex(reg1, reg2) => {
                let rvalue = self.load_offset_or_top(reg2);
                let idx = self.load_offset_or_top(reg1).get_int(self);
                let val = self.pop();
                let arr = unsafe { val.get_array_mut(self) };
                if idx as usize >= arr.data.len() || idx < 0 {
                    self.error = Some(self.make_error(VmErrorKind::ArrayOutOfBounds).into());
                    return false;
                }
                self.write_barrier(arr.header_ptr(), rvalue);
                arr.data[idx as usize] = rvalue;
            }
            Instr::ConstructVariant { tag } => {
                self.construct_variant(tag);
            }
            Instr::MakeClosure(ncaptures) => {
                self.construct_struct(ncaptures as usize + 1);
            }
            Instr::ArrayPush(reg1, reg2) => {
                let rvalue = self.load_offset_or_top(reg2);
                let val = self.load_offset_or_top(reg1);
                let arr = unsafe { val.get_array_mut(self) };

                let cap1 = arr.data.capacity();
                self.write_barrier(arr.header_ptr(), rvalue);
                arr.data.push(rvalue);
                let cap2 = arr.data.capacity();
                self.heap_size += (cap2 - cap1) * size_of::<Value>();
                self.gc_debt += (cap2 - cap1) * size_of::<Value>();
            }
            Instr::ArrayPushIntImm(reg1, imm) => {
                let rvalue = self.shared.int_constants[imm as usize];
                let val = self.load_offset_or_top(reg1);
                let arr = unsafe { val.get_array_mut(self) };

                let cap1 = arr.data.capacity();
                arr.data.push(Value::from(rvalue));
                let cap2 = arr.data.capacity();
                self.heap_size += (cap2 - cap1) * size_of::<Value>();
                self.gc_debt += (cap2 - cap1) * size_of::<Value>();
            }
            Instr::ArrayLength(dest, reg) => {
                let val = self.load_offset_or_top(reg);
                let arr = val.get_array(self);
                self.store_offset_or_top(dest, arr.data.len() as AbraInt);
            }
            Instr::ArrayPop(dest, reg) => {
                let val = self.load_offset_or_top(reg);
                let arr = unsafe { val.get_array_mut(self) };
                // TODO: what if array is empty?? we're just unwrapping here...
                let lvalue = arr.data.pop().unwrap();
                self.store_offset_or_top(dest, lvalue);
            }
            Instr::ConcatStrings(dest, reg1, reg2) => {
                if self.string_op_index1 == 0 && self.string_op_index2 == 0 {
                    self.string_operand2 = self.load_offset_or_top(reg2);
                    self.string_operand1 = self.load_offset_or_top(reg1);
                    let b = self.string_operand2.view_string(self);
                    let a = self.string_operand1.view_string(self);
                    self.concat_string_builder = Vec::with_capacity(a.len() + b.len());
                }
                let b = self.string_operand2.view_string(self);
                let a = self.string_operand1.view_string(self);
                // if we've already looked at every character, true
                if self.string_op_index1 == a.len() && self.string_op_index2 == b.len() {
                    let mut builder = vec![];
                    std::mem::swap(&mut builder, &mut self.concat_string_builder);
                    let s = String::from_utf8(builder).unwrap();
                    let s = StringObject::new(s, self);
                    self.store_offset_or_top(dest, s);
                    self.string_op_index1 = 0;
                    self.string_op_index2 = 0;
                }
                // if there's a character left in string 1, write a character from it
                else if self.string_op_index1 < a.len() {
                    self.concat_string_builder
                        .push(a.as_bytes()[self.string_op_index1]);
                    self.string_op_index1 += 1;
                    self.pc.0 -= 1;
                }
                // if there's a character left in string 2, write a character from it
                else if self.string_op_index2 < b.len() {
                    self.concat_string_builder
                        .push(b.as_bytes()[self.string_op_index2]);
                    self.string_op_index2 += 1;
                    self.pc.0 -= 1;
                }
            }
            Instr::StringNthByte(dest, reg1, reg2) => {
                let n = self.load_offset_or_top(reg2).get_int(self);
                let s = self.load_offset_or_top(reg1).view_string(self);
                self.store_offset_or_top(dest, s.as_bytes()[n as usize] as AbraInt);
            }
            Instr::StringCountBytes(dest, reg) => {
                let s = self.load_offset_or_top(reg).view_string(self);
                self.store_offset_or_top(dest, s.len() as AbraInt);
            }
            Instr::FloatFromInt(dest, reg) => {
                let n = self.load_offset_or_top(reg).get_int(self);
                let f = n as f64;
                self.store_offset_or_top(dest, f);
            }
            Instr::IntFromFloat(dest, reg) => {
                let f = self.load_offset_or_top(reg).get_float(self);
                let n = f as AbraInt;
                self.store_offset_or_top(dest, n);
            }
            Instr::StringFromInt(dest, reg) => {
                let n = self.load_offset_or_top(reg).get_int(self);
                let s = n.to_string();
                let s = StringObject::new(s, self);
                self.store_offset_or_top(dest, s);
            }
            Instr::StringFromFloat(dest, reg) => {
                let f = self.load_offset_or_top(reg).get_float(self);
                let s = f.to_string();
                let s = StringObject::new(s, self);
                self.store_offset_or_top(dest, s);
            }
            Instr::HostFunc(eff) => {
                self.pending_host_func = Some(eff);
                return false;
            }
            Instr::PrintString => {
                let s = self.pop().view_string(self);
                print!("{s}");
                io::stdout().flush().unwrap();
            }
            Instr::EprintString => {
                let s = self.pop().view_string(self);
                eprint!("{s}");
                io::stderr().flush().unwrap();
            }
            Instr::CallForeign(_func_id) => {
                if cfg!(not(feature = "ffi")) {
                    self.fail(VmErrorKind::FfiNotEnabled);
                }

                self.pending_ffi_call = Some(_func_id);
                return false;
            }
        }
        true
    }

    fn pc_to_error_location(&self, pc: ProgramCounter) -> VmErrorLocation {
        let file_id = match self
            .shared
            .filename_table
            .binary_search_by_key(&(pc.0), |pair| pair.0)
        {
            Ok(idx) | Err(idx) => {
                let idx = if idx >= 1 { idx - 1 } else { idx };
                self.shared.filename_table[idx].1
            }
        };

        let lineno = match self
            .shared
            .lineno_table
            .binary_search_by_key(&(pc.0), |pair| pair.0)
        {
            Ok(idx) | Err(idx) => {
                let idx = if idx >= 1 { idx - 1 } else { idx };
                self.shared.lineno_table[idx].1
            }
        };

        let function_name_id = match self
            .shared
            .function_name_table
            .binary_search_by_key(&(pc.0), |pair| pair.0)
        {
            Ok(idx) | Err(idx) => {
                let idx = if idx >= 1 { idx - 1 } else { idx };
                self.shared.function_name_table[idx].1
            }
        };

        let filename = self.shared.filename_arena[file_id as usize].clone();
        let function_name = self.shared.function_name_arena[function_name_id as usize].clone();

        VmErrorLocation {
            filename,
            lineno,
            function_name,
        }
    }

    fn make_stack_trace(&self) -> Vec<VmErrorLocation> {
        let mut ret = vec![];
        for frame in &self.call_stack {
            ret.push(self.pc_to_error_location(frame.pc));
        }
        ret
    }

    // GARBAGE COLLECTION

    pub fn maybe_gc(&mut self) {
        match self.gc_state {
            GcState::Idle => {
                let threshold = self.last_gc_heap_size * GC_PAUSE_FACTOR;
                if self.heap_size > threshold {
                    self.start_mark_phase();
                }
            }
            GcState::Marking => {
                // process a few gray nodes
                let mut slice = GC_STEP_FACTOR * self.gc_debt;
                self.process_gray(&mut slice);
            }
            GcState::Sweeping { .. } => {
                let slice = GC_STEP_FACTOR * self.gc_debt;
                self.sweep(slice);
            }
        }
    }

    // TODO: this is not very incremental.
    fn start_mark_phase(&mut self) {
        // mark roots gray
        for v in self.value_stack.iter() {
            Self::mark(v, &mut self.gray_stack, self.gc_visited);
        }
        Self::mark(&self.string_operand1, &mut self.gray_stack, self.gc_visited);
        Self::mark(&self.string_operand2, &mut self.gray_stack, self.gc_visited);

        self.gc_state = GcState::Marking;
    }

    fn mark(v: &Value, gray_stack: &mut Vec<*mut ObjectHeader>, gc_visited: bool) {
        // if v is not a pointer
        if !v.1.is_pointer() {
            return;
        }

        let header = unsafe { v.get_object_header() };
        if header.no_gc {
            return;
        }
        if header.visited == gc_visited {
            return;
        }

        header.visited = gc_visited;
        gray_stack.push(header)
    }

    fn process_gray(&mut self, batch: &mut usize) {
        while *batch > 0
            && let Some(header_ptr) = self.gray_stack.pop()
        {
            {
                let header = unsafe { &mut *header_ptr };
                header.visited = self.gc_visited;
            }

            let kind = {
                let header = unsafe { &mut *header_ptr };
                header.kind
            };

            match kind {
                ObjectKind::String => {
                    let obj = unsafe { &*(header_ptr as *const StringObject) };
                    *batch = batch.saturating_sub(obj.nbytes());
                }
                ObjectKind::Enum => {
                    let obj = unsafe { &*(header_ptr as *const EnumObject) };
                    *batch = batch.saturating_sub(obj.nbytes());
                    Self::mark(&obj.val, &mut self.gray_stack, self.gc_visited);
                }
                ObjectKind::Struct => {
                    let obj = unsafe { &*(header_ptr as *const StructObject) };
                    *batch = batch.saturating_sub(obj.nbytes());
                    for field in obj.get_fields() {
                        Self::mark(field, &mut self.gray_stack, self.gc_visited);
                    }
                }
                ObjectKind::Array => {
                    let obj = unsafe { &*(header_ptr as *const ArrayObject) };
                    *batch = batch.saturating_sub(obj.nbytes());
                    for elem in &obj.data {
                        Self::mark(elem, &mut self.gray_stack, self.gc_visited);
                    }
                }
                ObjectKind::Channel => {
                    let obj = unsafe { &*(header_ptr as *const ChannelObject) };
                    *batch = batch.saturating_sub(obj.nbytes());
                }
            }
        }
        if self.gray_stack.is_empty() {
            self.gc_state = GcState::Sweeping { index: 0 };
        }
    }

    fn write_barrier(&mut self, parent: impl Into<*mut ObjectHeader>, child: Value) {
        if self.gc_state != GcState::Marking {
            return;
        }
        // if child is not a pointer
        if !child.1.is_pointer() {
            return;
        }

        let parent: *mut ObjectHeader = parent.into();
        let parent = unsafe { &mut *parent };
        if parent.visited == self.gc_visited {
            let header = unsafe { child.get_object_header() };
            if header.visited != self.gc_visited {
                header.visited = self.gc_visited;
                self.gray_stack.push(header);
            }
        }
    }

    fn sweep(&mut self, batch: usize) {
        if let GcState::Sweeping { index } = &mut self.gc_state {
            let mut work_done = 0;

            while work_done < batch && *index < self.heap_list.len() {
                let header_ptr = self.heap_list[*index];
                let header = unsafe { &mut *header_ptr };
                work_done += header.nbytes();

                if header.visited != self.gc_visited {
                    unsafe { header.dealloc(&mut self.heap_size) };

                    self.heap_list.swap_remove(*index);
                } else {
                    // object is alive. reset to white for next cycle
                    header.visited = !self.gc_visited;
                    *index += 1;
                }
            }

            if *index >= self.heap_list.len() {
                self.gc_state = GcState::Idle;
                self.last_gc_heap_size = self.heap_size;
            }
        }
    }

    pub fn compact(&mut self) {
        self.value_stack.shrink_to_fit();
        self.call_stack.shrink_to_fit();
    }

    pub fn nbytes(&self) -> usize {
        // TODO: should anything else be taken into account?
        self.value_stack.len() * size_of::<Value>()
            + self.call_stack.len() * size_of::<CallFrame>()
            + self.heap_size
    }
}

impl Drop for VmGreenThread {
    fn drop(&mut self) {
        for header_ptr in &self.heap_list {
            let header = unsafe { &mut **header_ptr };
            unsafe { header.dealloc(&mut self.heap_size) };
        }
    }
}

impl VmGreenThread {
    fn push(&mut self, x: impl Into<Value>) {
        self.value_stack.push(x.into());
    }

    pub fn pop_int(&mut self) -> AbraInt {
        self.pop().get_int(self)
    }

    pub fn pop_float(&mut self) -> AbraFloat {
        self.pop().get_float(self)
    }

    pub(crate) fn pop_bool(&mut self) -> bool {
        self.pop().get_bool(self)
    }
}

impl Debug for VmGreenThread {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vm")
            .field("pc", &self.pc)
            .field("stack_base", &self.stack_base)
            .field("value_stack", &format!("{:?}", self.value_stack))
            .field("call_stack", &format!("{:?}", self.call_stack))
            // .field("heap", &format!("{:?}", self.heap))
            // .field("program", &format!("{:?}", self.program))
            .finish()
    }
}

impl Error for VmError {}

impl Display for VmError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(f, "{}", self.kind)?;
        let width = std::iter::once(&self.location)
            .chain(self.trace.iter())
            .map(|loc| loc.filename.len() + /*colon*/ 1 + loc.lineno.to_string().len()) // todo count digits of lineno w/out converting to string
            .max()
            .unwrap_or(10);
        writeln!(f, "[traceback]")?;
        for location in std::iter::once(&self.location).chain(self.trace.iter().rev()) {
            let file_and_line = format!("{}:{}", location.filename, location.lineno);
            writeln!(
                f,
                "    {:width$} in `{}`",
                file_and_line, location.function_name
            )?
        }
        Ok(())
    }
}

impl Display for VmErrorKind {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            VmErrorKind::ArrayOutOfBounds => {
                write!(f, "error: indexed past the end of an array")
            }
            VmErrorKind::Panic(msg) => {
                write!(f, "panic: `{msg}`")
            }
            VmErrorKind::IntegerOverflowUnderflow => {
                write!(f, "error: integer overflow/underflow")
            }
            VmErrorKind::DivisionByZero => {
                write!(f, "error: division by zero")
            }
            VmErrorKind::WrongType(expected, actual) => {
                write!(f, "error: expected type `{expected} but got `{actual}`")
            }
            VmErrorKind::FfiNotEnabled => {
                write!(f, "ffi is not enabled")
            }
            VmErrorKind::LibLoadFailure(s) => {
                write!(f, "failed to load shared library: {s}")
            }
            VmErrorKind::SymbolLoadFailure(s) => {
                write!(f, "failed to load symbol: {s}")
            }
            VmErrorKind::InternalError(s) => {
                write!(f, "internal error: {s}")
            }
        }
    }
}
