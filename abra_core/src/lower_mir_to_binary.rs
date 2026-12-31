use crate::ast::AstNode;
use crate::intrinsic::IntrinsicOperation;
use crate::mir;
use crate::mir::{Expr, ExprKind, Function, MirContext, PatKind, Stmt, StmtKind};
use crate::parse::PrefixOp;
use crate::statics::typecheck::{Monotype, Nominal};
use cranelift::prelude::*;
use cranelift_codegen::inline::{Inline, InlineCommand};
use cranelift_codegen::ir;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::borrow::Cow;
use std::ffi::OsString;
use std::fs;
use std::io;
use std::ops::{ControlFlow, Range};
use std::path::PathBuf;
use std::process::Command;
#[cfg(feature = "ffi")]
use target_lexicon::OperatingSystem;
use target_lexicon::{Endianness, Environment, PointerWidth, Triple};
use utils::hash::{HashMap, HashSet};
use utils::tempfile::TempFile;

// General bookkeeping when lowering the entire program
pub struct LoweringContext {
    mir_context: MirContext,

    module: ObjectModule,

    intrinsic_funcs: IntrinsicFuncs,
    function_declarations: Vec<FunctionDeclaration>,
    string_literals: HashMap<String, DataId>,
    static_function_values: HashMap<FuncId, DataId>,
}

struct FunctionDeclaration {
    func_id: FuncId,
    // Types of the returned values, so callers know how much space to reserve and how to read the result.
    return_types: Vec<ir::Type>,
    // One Abra parameter can become several Cranelift parameters; these ranges group them under its name.
    parameter_ranges: Vec<Range<usize>>,
    returns_never: bool,
}

struct SmallFunctionInliner<'a> {
    functions: &'a HashMap<FuncId, &'a ir::Function>,
    remaining_instructions: usize,
}

impl Inline for SmallFunctionInliner<'_> {
    fn inline(
        &mut self,
        caller: &ir::Function,
        _inst: ir::Inst,
        _opcode: ir::Opcode,
        callee: ir::FuncRef,
        _args: &[Value],
    ) -> InlineCommand<'_> {
        let ir::ExternalName::User(name_ref) = caller.dfg.ext_funcs[callee].name else {
            return InlineCommand::KeepCall;
        };
        let name = &caller.params.user_named_funcs()[name_ref];
        if name.namespace != 0 {
            return InlineCommand::KeepCall;
        }
        let Some(&body) = self.functions.get(&FuncId::from_u32(name.index)) else {
            return InlineCommand::KeepCall;
        };
        let size = body.dfg.num_insts();
        if size > self.remaining_instructions {
            return InlineCommand::KeepCall;
        }
        self.remaining_instructions -= size;
        InlineCommand::Inline {
            callee: Cow::Borrowed(body),
            visit_callee: true,
        }
    }
}

fn is_recursive(start: FuncId, functions: &HashMap<FuncId, ir::Function>) -> bool {
    let mut pending = vec![start];
    let mut visited = HashSet::default();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(body) = functions.get(&id) else { continue };
        for (_, name) in body.params.user_named_funcs() {
            // Module namespace 0 contains functions; namespace 1 contains data.
            if name.namespace == 0 {
                let callee = FuncId::from_u32(name.index);
                if callee == start {
                    return true;
                }
                pending.push(callee);
            }
        }
    }
    false
}

enum CallTarget {
    Direct(ir::FuncRef),
    Indirect {
        signature: ir::SigRef,
        address: Value,
    },
}

struct ValueSeq<T = Vec<Value>> {
    values: T,
}

impl<T> ValueSeq<T> {
    fn new(values: T) -> Self {
        Self { values }
    }
}

impl<T> From<T> for ValueSeq<T> {
    fn from(values: T) -> Self {
        Self::new(values)
    }
}

impl ValueSeq {
    fn none() -> Self {
        Self::new(Vec::new())
    }
}

impl<T: AsRef<[Value]>> ValueSeq<T> {
    fn as_slice(&self) -> &[Value] {
        self.values.as_ref()
    }

    fn slice(&self, range: Range<usize>) -> ValueSeq<&[Value]> {
        (&self.as_slice()[range]).into()
    }

    fn len(&self) -> usize {
        self.as_slice().len()
    }

    fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    fn iter(&self) -> std::slice::Iter<'_, Value> {
        self.as_slice().iter()
    }

    fn single(&self) -> Value {
        assert_eq!(self.len(), 1, "expected a single native value component");
        self.as_slice()[0]
    }
}

impl FromIterator<Value> for ValueSeq {
    fn from_iter<T: IntoIterator<Item = Value>>(values: T) -> Self {
        Self::new(values.into_iter().collect())
    }
}

// TODO: a lot of these should really *NOT* be non-inlined calls into a C lib, that's an insane performance penalty...
struct IntrinsicFuncs {
    alloc_aggregate: FuncId,
    array_new: FuncId,
    array_data: FuncId,
    array_element: FuncId,
    array_length: FuncId,
    array_push_slot: FuncId,
    array_pop_slot: FuncId,
    exit: FuncId,
    integer_overflow: FuncId,
    print_string: FuncId,
    eprint_string: FuncId,
    panic_string: FuncId,
    concat_strings: FuncId,
    compare_strings: FuncId,
    string_from_int: FuncId,
    string_from_float: FuncId,
    string_nth_byte: FuncId, // TODO: why is this an intrinsic again?
    round: FuncId,
    sin: FuncId,
    cos: FuncId,
    tan: FuncId,
    asin: FuncId,
    acos: FuncId,
    atan: FuncId,
    atan2: FuncId,
    log: FuncId,
    log2: FuncId,
    log10: FuncId,
    divide_int: FuncId,
    divide_float: FuncId,
    power_int: FuncId,
    power_float: FuncId,
    modulo: FuncId,
}

struct LoopBlocks {
    condition_block: Block,
    exit_block: Block,
}

// Used when lowering a single function
pub struct FunctionContext<'a> {
    builder: FunctionBuilder<'a>,

    variables: HashMap<AstNode, Vec<Variable>>,
    function_refs: HashMap<FuncId, ir::FuncRef>,
    data_refs: HashMap<DataId, ir::GlobalValue>,
    loop_blocks: Vec<LoopBlocks>,
    return_area: Option<Value>,
}

impl<'a> FunctionContext<'a> {
    fn new(builder: FunctionBuilder<'a>) -> Self {
        Self {
            builder,
            variables: Default::default(),
            function_refs: Default::default(),
            data_refs: Default::default(),
            loop_blocks: Vec::new(),
            return_area: None,
        }
    }

    fn function_ref(&mut self, func_id: FuncId, module: &mut ObjectModule) -> ir::FuncRef {
        *self
            .function_refs
            .entry(func_id)
            .or_insert_with(|| module.declare_func_in_func(func_id, self.builder.func))
    }

    fn import_signature(&mut self, signature: Signature) -> ir::SigRef {
        self.builder.import_signature(signature)
    }

    fn data_ref(&mut self, data_id: DataId, module: &ObjectModule) -> ir::GlobalValue {
        *self
            .data_refs
            .entry(data_id)
            .or_insert_with(|| module.declare_data_in_func(data_id, self.builder.func))
    }

    fn emit_return(&mut self, values: &ValueSeq) {
        if let Some(pointer) = self.return_area {
            for (index, &value) in values.iter().enumerate() {
                self.builder.ins().store(
                    ir::MemFlagsData::new(),
                    value,
                    pointer,
                    // For now, each return component occupies an eight-byte slot.
                    i32::try_from(index * 8).unwrap(),
                );
            }
            self.builder.ins().return_(&[]);
        } else {
            self.builder.ins().return_(values.as_slice());
        }
    }
}

fn declare_intrinsic_funcs(module: &mut ObjectModule) -> IntrinsicFuncs {
    let pointer = module.target_config().pointer_type();
    let mut array_function = |name, params: &[ir::Type], result| {
        let mut sig = module.make_signature();
        sig.params.extend(params.iter().copied().map(AbiParam::new));
        sig.returns.push(AbiParam::new(result));
        module
            .declare_function(name, Linkage::Import, &sig)
            .unwrap()
    };
    let array_new = array_function("array_new", &[types::I64, types::I64], pointer);
    let array_data = array_function("array_data", &[pointer], pointer);
    let array_element =
        array_function("array_element", &[pointer, types::I64, types::I64], pointer);
    let array_length = array_function("array_length", &[pointer], types::I64);
    let array_push_slot = array_function("array_push_slot", &[pointer, types::I64], pointer);
    let array_pop_slot = array_function("array_pop_slot", &[pointer, types::I64], pointer);
    let alloc_aggregate = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(pointer));
        module
            .declare_function("alloc_aggregate", Linkage::Import, &sig)
            .unwrap()
    };
    let exit = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::I32));

        module
            .declare_function("exit", Linkage::Import, &sig)
            .unwrap()
    };

    let void_sig = module.make_signature();
    let integer_overflow = module
        .declare_function("integer_overflow", Linkage::Import, &void_sig)
        .unwrap();

    let mut string_sig = module.make_signature();
    string_sig.params.push(AbiParam::new(pointer));
    let print_string = module
        .declare_function("print_string", Linkage::Import, &string_sig)
        .unwrap();
    let eprint_string = module
        .declare_function("eprint_string", Linkage::Import, &string_sig)
        .unwrap();
    let panic_string = module
        .declare_function("panic_string", Linkage::Import, &string_sig)
        .unwrap();

    let concat_strings = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(pointer));
        sig.params.push(AbiParam::new(pointer));
        sig.returns.push(AbiParam::new(pointer));
        module
            .declare_function("concat_strings", Linkage::Import, &sig)
            .unwrap()
    };

    let compare_strings = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(pointer));
        sig.params.push(AbiParam::new(pointer));
        sig.returns.push(AbiParam::new(types::I32));
        module
            .declare_function("compare_strings", Linkage::Import, &sig)
            .unwrap()
    };

    let string_from_int = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(pointer));
        module
            .declare_function("string_from_int", Linkage::Import, &sig)
            .unwrap()
    };

    let string_from_float = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::F64));
        sig.returns.push(AbiParam::new(pointer));
        module
            .declare_function("string_from_float", Linkage::Import, &sig)
            .unwrap()
    };

    let string_nth_byte = {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(pointer));
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(types::I64));
        module
            .declare_function("string_nth_byte", Linkage::Import, &sig)
            .unwrap()
    };

    let mut int_sig = module.make_signature();
    int_sig.params.push(AbiParam::new(types::I64));
    int_sig.params.push(AbiParam::new(types::I64));
    int_sig.returns.push(AbiParam::new(types::I64));

    let mut float_sig = module.make_signature();
    float_sig.params.push(AbiParam::new(types::F64));
    float_sig.params.push(AbiParam::new(types::F64));
    float_sig.returns.push(AbiParam::new(types::F64));

    let mut unary_float_sig = module.make_signature();
    unary_float_sig.params.push(AbiParam::new(types::F64));
    unary_float_sig.returns.push(AbiParam::new(types::F64));

    IntrinsicFuncs {
        alloc_aggregate,
        array_new,
        array_data,
        array_element,
        array_length,
        array_push_slot,
        array_pop_slot,
        exit,
        integer_overflow,
        print_string,
        eprint_string,
        panic_string,
        concat_strings,
        compare_strings,
        string_from_int,
        string_from_float,
        string_nth_byte,
        round: module
            .declare_function("round_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        sin: module
            .declare_function("sin_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        cos: module
            .declare_function("cos_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        tan: module
            .declare_function("tan_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        asin: module
            .declare_function("asin_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        acos: module
            .declare_function("acos_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        atan: module
            .declare_function("atan_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        atan2: module
            .declare_function("atan2_float", Linkage::Import, &float_sig)
            .unwrap(),
        log: module
            .declare_function("log_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        log2: module
            .declare_function("log2_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        log10: module
            .declare_function("log10_float", Linkage::Import, &unary_float_sig)
            .unwrap(),
        divide_int: module
            .declare_function("divide_int", Linkage::Import, &int_sig)
            .unwrap(),
        divide_float: module
            .declare_function("divide_float", Linkage::Import, &float_sig)
            .unwrap(),
        power_int: module
            .declare_function("power_int", Linkage::Import, &int_sig)
            .unwrap(),
        power_float: module
            .declare_function("power_float", Linkage::Import, &float_sig)
            .unwrap(),
        modulo: module
            .declare_function("modulo", Linkage::Import, &int_sig)
            .unwrap(),
    }
}

pub(crate) fn lower(
    program: mir::Program,
    mir_context: MirContext,
    output_path: &PathBuf,
    options: &crate::NativeOptions,
) -> std::io::Result<()> {
    let target: Triple = match &options.target {
        Some(target) => target.parse().map_err(|error| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("Invalid native target '{target}': {error}"),
            )
        })?,
        None => target_lexicon::HOST,
    };
    // TODO: why only U64 pointer-width and little-endian again?
    if target.pointer_width() != Ok(PointerWidth::U64)
        || target.endianness() != Ok(Endianness::Little)
    {
        // TODO: why is std::io::Error used here? Doesnt really add anything. Could just use a String lol. Probably a custom error type enum
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!(
                "Unsupported target '{target}': only 64-bit little-endian targets are supported"
            ),
        ));
    }
    let isa = {
        let mut builder = settings::builder();

        builder.set("opt_level", "speed").unwrap();

        builder.enable("is_pic").unwrap();

        let flags = settings::Flags::new(builder);

        // TODO: why not just panic, why bubble up an error for this? If these fail, is it an error to be reported to the user or a "bug"? Need a macro for bugs?
        isa::lookup(target.clone())
            .map_err(|error| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("Unsupported native target '{target}': {error}"),
                )
            })?
            .finish(flags)
            .map_err(|error| {
                std::io::Error::other(format!(
                    "Could not configure native target '{target}': {error}"
                ))
            })?
    };

    let mut module = {
        let translation_unit_name = program.main_file_name.as_bytes();
        let libcall_names = cranelift_module::default_libcall_names();
        let builder = ObjectBuilder::new(isa.clone(), translation_unit_name, libcall_names)
            .map_err(|error| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("Unsupported native target '{target}': {error}"),
                )
            })?;
        ObjectModule::new(builder)
    };

    let intrinsic_funcs = declare_intrinsic_funcs(&mut module);
    let mut ctx = LoweringContext {
        mir_context,
        module,
        intrinsic_funcs,
        function_declarations: vec![],
        string_literals: HashMap::default(),
        static_function_values: HashMap::default(),
    };

    let abra_main = ctx.lower_program(&program);

    // main function shim
    {
        let config = ctx.module.target_config();
        let mut signature = ctx.module.make_signature();
        signature.returns.push(AbiParam::new(types::I32));
        let main = ctx
            .module
            .declare_function("main", Linkage::Export, &signature)
            .unwrap();
        // stupid Cranelift boilerplate :P
        let mut cl_func_ctx = ctx.module.make_context();
        cl_func_ctx.func.signature = signature;
        let mut cl_func_builder_ctx = FunctionBuilderContext::new();
        let mut cl_func_builder =
            FunctionBuilder::new(&mut cl_func_ctx.func, &mut cl_func_builder_ctx);
        // IR
        let entry_block = cl_func_builder.create_block();
        cl_func_builder.switch_to_block(entry_block);
        cl_func_builder.seal_block(entry_block);
        // call the abra program's main function then return 0
        let callee = ctx
            .module
            .declare_func_in_func(abra_main, cl_func_builder.func);
        cl_func_builder.ins().call(callee, &[]);
        let status = cl_func_builder.ins().iconst(types::I32, 0);
        cl_func_builder.ins().return_(&[status]);
        // finish up
        cl_func_builder.finalize(config);
        ctx.module.define_function(main, &mut cl_func_ctx).unwrap();
    }

    let object_contents = ctx.module.finish().emit().unwrap();
    let object = TempFile::new();
    fs::write(&object.path, object_contents)?;

    // The object already defines main. Link it directly against the Cargo-built
    // runtime and the system libraries required by Rust's standard library.
    let (runtime, native_libs) = get_or_build_runtime(&target)?;
    let mut linker = native_linker(&target, options);
    linker.arg(&object.path).arg(runtime);
    if target.environment == Environment::Msvc {
        let mut output = OsString::from("/OUT:");
        output.push(output_path);
        linker.arg("/NOLOGO").arg("/SUBSYSTEM:CONSOLE").arg(output);
    } else {
        linker.arg("-o").arg(output_path);
    }
    #[cfg(feature = "ffi")]
    for lib in &ctx.mir_context.ffi_libs {
        let path = fs::canonicalize(&lib.lib_name)?;
        linker.arg(&path);
        if target.operating_system != OperatingSystem::Windows {
            linker
                .arg("-Xlinker")
                .arg("-rpath")
                .arg("-Xlinker")
                .arg(path.parent().unwrap());
        }
    }
    run_command(linker.args(native_libs))?;
    Ok(())
}

fn get_or_build_runtime(target: &Triple) -> io::Result<(PathBuf, Vec<String>)> {
    let library_name = if target.environment == Environment::Msvc {
        "abra_runtime.lib"
    } else {
        "libabra_runtime.a"
    };
    if *target == target_lexicon::HOST {
        let dir = crate::install::standard_modules_dir().with_file_name("runtime");
        let runtime = dir.join(library_name);
        let flags = fs::read_to_string(dir.join("native-static-libs"))?;
        return Ok((
            runtime,
            flags.split_whitespace().map(str::to_owned).collect(),
        ));
    }
    let runtime_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../abra_runtime");
    // A separate target directory avoids contending with an invoking Cargo build.
    let target_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../target/abra-native");
    // TODO: there should be a helper and utils that makes this look way cleaner. This looks disgusting
    /*
     * https://doc.rust-lang.org/reference/linkage.html#link-staticlib
     *
     * "`--crate-type=staticlib`, `#![crate_type = "staticlib"]` - A static system
     * library will be produced. This is different from other library outputs in
     * that the compiler will never attempt to link to staticlib outputs. The
     * purpose of this output type is to create a static library containing all of
     * the local crate's code along with all upstream dependencies. This output
     * type will create `*.a` files on Linux, macOS and Windows (MinGW), and `*.lib`
     * files on Windows (MSVC). This format is recommended for use in situations
     * such as linking Rust code into an existing non-Rust application because it
     * will not have dynamic dependencies on other Rust code.
     *
     * Note that any dynamic dependencies that the static library may have (such
     * as dependencies on system libraries, or dependencies on Rust libraries that
     * are compiled as dynamic libraries) will have to be specified manually when
     * linking that static library from somewhere. The `--print=native-static-libs`
     * flag may help with this.
     *
     * Note that, because the resulting static library contains the code of all
     * the dependencies, including the standard library, and also exports all
     * public symbols of them, linking the static library into an executable or
     * shared library may need special care. In case of a shared library the list
     * of exported symbols will have to be limited via e.g. a linker or symbol
     * version script, exported symbols list (macOS), or module definition file
     * (Windows). Additionally, unused sections can be removed to remove all code
     * of dependencies that is not actually used (e.g. `--gc-sections` or
     * `-dead_strip` for macOS)."
     */
    let diagnostics = run_command(
        Command::new("cargo")
            .current_dir(runtime_dir)
            .args(["rustc", "--lib", "--release", "--color=never"])
            .args(["--target", &target.to_string()])
            .arg("--target-dir")
            .arg(&target_dir)
            .args(["--", "--print=native-static-libs"]),
    )?;
    let native_libs = diagnostics
        .lines()
        .find_map(|line| line.strip_prefix("note: native-static-libs:"))
        .ok_or_else(|| io::Error::other("rustc did not report the runtime's native libraries"))?
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    let release_dir = target_dir.join(target.to_string()).join("release");
    Ok((release_dir.join(library_name), native_libs))
}

fn native_linker(target: &Triple, options: &crate::NativeOptions) -> Command {
    if let Some(linker) = &options.linker {
        return Command::new(linker);
    }
    if target.environment != Environment::Msvc {
        return Command::new("cc");
    }
    #[cfg(windows)]
    if let Some(tool) = find_msvc_tools::find_tool(&target.to_string(), "link.exe") {
        return tool.to_command();
    }
    Command::new("link.exe")
}

// TODO: we should be using utils crate for running commands and returning/outputting errors on failure or panicking on failure.
fn run_command(command: &mut Command) -> io::Result<String> {
    let output = command.output().map_err(|error| {
        io::Error::new(
            error.kind(),
            format!("{:?}: {error}", command.get_program()),
        )
    })?;
    if !output.status.success() {
        return Err(io::Error::other(format!(
            "{:?} failed ({}): {}{}",
            command.get_program(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        )));
    }
    Ok(String::from_utf8_lossy(&output.stderr).into_owned())
}

impl LoweringContext {
    fn lower_program(&mut self, mir_program: &mir::Program) -> FuncId {
        let mut function_signatures: Vec<Signature> = vec![];
        for func in mir_program
            .funcs
            .iter()
            .chain(std::iter::once(&mir_program.main))
        {
            let return_types = self.lower_types(&func.ret_ty);
            let arg_tys: Vec<_> = func.params.iter().map(|param| param.ty.clone()).collect();
            let sig = self.make_func_signature(&arg_tys, &func.ret_ty, func.captures.is_some());
            // calculate parameter ranges
            let mut parameter_ranges = Vec::with_capacity(func.params.len());
            {
                let mut start = 0;
                // first two parameters potentially reserved for (1) return value struct and (2) closure pointer
                if return_types.len() > 1 {
                    start += 1;
                }
                if func.captures.is_some() {
                    start += 1;
                }
                for param in &func.params {
                    let end = start + self.lower_types(&param.ty).len();
                    parameter_ranges.push(start..end);
                    start = end;
                }
            }
            let func_id = self
                .module
                .declare_function(&func.fully_qualified_name, Linkage::Local, &sig)
                .unwrap(); // TODO: don't unwrap
            function_signatures.push(sig);
            self.function_declarations.push(FunctionDeclaration {
                func_id,
                return_types,
                parameter_ranges,
                returns_never: func.ret_ty == Monotype::Never,
            });
        }

        let mut functions = HashMap::default();
        for (index, (func, signature)) in mir_program
            .funcs
            .iter()
            .chain(std::iter::once(&mir_program.main))
            .zip(function_signatures)
            .enumerate()
        {
            let body = self.lower_function(func, index, signature);
            functions.insert(self.function_declarations[index].func_id, body);
        }

        // Keep original bodies so expansion is independent of compilation order.
        let inline_functions = functions
            .iter()
            .filter(|(id, body)| body.dfg.num_insts() <= 32 && !is_recursive(**id, &functions))
            .map(|(&id, body)| (id, body))
            .collect();
        let mut context = self.module.make_context();
        for declaration in &self.function_declarations {
            context.func = functions[&declaration.func_id].clone();
            context
                .inline(SmallFunctionInliner {
                    functions: &inline_functions,
                    remaining_instructions: 256,
                })
                .unwrap();
            self.module
                .define_function(declaration.func_id, &mut context)
                .unwrap();
            self.module.clear_context(&mut context);
        }

        self.function_declarations.last().unwrap().func_id
    }

    fn lower_types(&self, ty: &Monotype) -> Vec<ir::Type> {
        match ty {
            Monotype::Void | Monotype::Never => Vec::new(),
            Monotype::Int => vec![types::I64],
            Monotype::Float => vec![types::F64],
            Monotype::Bool => vec![types::I8],
            Monotype::String
            | Monotype::Function(..)
            | Monotype::Nominal(Nominal::Struct(_) | Nominal::Enum(_) | Nominal::Array, _) => {
                vec![self.module.target_config().pointer_type()]
            }
            Monotype::Tuple(elems) => elems.iter().flat_map(|ty| self.lower_types(ty)).collect(),
            _ => unimplemented!("native type: {ty:?}"),
        }
    }

    fn lower_function(
        &mut self,
        func: &Function,
        function_index: usize,
        signature: Signature,
    ) -> ir::Function {
        let config = self.module.target_config();
        let mut func_context = self.module.make_context();
        func_context.func.signature = signature;
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut func_context.func, &mut builder_context);

        let entry_block = builder.create_block();
        builder.append_block_params_for_function_params(entry_block);
        builder.switch_to_block(entry_block);

        let mut function_context = FunctionContext::new(builder);
        if function_context
            .builder
            .func
            .signature
            .uses_special_param(ir::ArgumentPurpose::StructReturn)
        {
            function_context.return_area =
                Some(function_context.builder.block_params(entry_block)[0]);
        }
        if let Some(captures) = &func.captures {
            let index = function_context.return_area.is_some() as usize;
            let pointer = function_context.builder.block_params(entry_block)[index];
            let mut offset = 8;
            for capture in captures {
                let types = self.lower_types(&capture.ty);
                let values = self.emit_load(pointer, offset, &types, &mut function_context);
                self.handle_pat_bindings(capture, &values, &mut function_context);
                offset += types.len() * 8;
            }
        }
        for (param_index, param) in func.params.iter().enumerate() {
            let range =
                self.function_declarations[function_index].parameter_ranges[param_index].clone();
            let values: ValueSeq = function_context.builder.block_params(entry_block)[range]
                .to_vec()
                .into();
            self.handle_pat_bindings(param, &values, &mut function_context);
        }
        if let ControlFlow::Continue(mut values) =
            self.lower_expr(&func.body, &mut function_context)
        {
            // TODO: this weird case is only really used for root-level main function and I don't like how ad-hoc that is
            if func.ret_ty == Monotype::Void {
                values = ValueSeq::none();
            }
            function_context.emit_return(&values);
        }

        function_context.builder.seal_block(entry_block);
        function_context.builder.finalize(config);

        func_context.func
    }

    fn check_runtime_error(
        &mut self,
        condition: Value,
        handler: FuncId,
        args: &[Value],
        func: &mut FunctionContext,
    ) {
        let error_block = func.builder.create_block();
        let continue_block = func.builder.create_block();
        func.builder.set_cold_block(error_block);
        func.builder
            .ins()
            .brif(condition, error_block, &[], continue_block, &[]);

        func.builder.switch_to_block(error_block);
        func.builder.seal_block(error_block);
        let callee = func.function_ref(handler, &mut self.module);
        func.builder.ins().call(callee, args);
        func.builder.ins().trap(ir::TrapCode::unwrap_user(1));

        func.builder.switch_to_block(continue_block);
        func.builder.seal_block(continue_block);
    }

    fn field_offset(&self, field_types: &[Monotype], field_index: usize) -> usize {
        field_types[..field_index]
            .iter()
            .map(|ty| self.lower_types(ty).len())
            .sum::<usize>()
            * 8
    }

    fn emit_load(
        &self,
        pointer: Value,
        offset: usize,
        types: &[ir::Type],
        func: &mut FunctionContext,
    ) -> ValueSeq {
        types
            .iter()
            .enumerate()
            .map(|(index, &ty)| {
                func.builder.ins().load(
                    ty,
                    ir::MemFlagsData::new(),
                    pointer,
                    i32::try_from(offset + index * 8).unwrap(),
                )
            })
            .collect()
    }

    fn emit_store(
        &self,
        pointer: Value,
        offset: usize,
        values: &ValueSeq,
        func: &mut FunctionContext,
    ) {
        for (index, &value) in values.iter().enumerate() {
            func.builder.ins().store(
                ir::MemFlagsData::new(),
                value,
                pointer,
                // Tuple fields use the same eight-byte component slots as function results.
                i32::try_from(offset + index * 8).unwrap(),
            );
        }
    }

    fn emit_load_array_element_pointer(
        &mut self,
        array: Value,
        index: Value,
        components: usize,
        func: &mut FunctionContext,
    ) -> Value {
        let components = func
            .builder
            .ins()
            .iconst(types::I64, i64::try_from(components).unwrap());
        // TODO: Emit bounds checks and address arithmetic here; call the runtime only on failure.
        let callee = func.function_ref(self.intrinsic_funcs.array_element, &mut self.module);
        let call = func.builder.ins().call(callee, &[array, index, components]);
        func.builder.inst_results(call)[0]
    }

    fn emit_load_array_element(
        &mut self,
        array: Value,
        index: Value,
        ty: &Monotype,
        func: &mut FunctionContext,
    ) -> ValueSeq {
        let types = self.lower_types(ty);
        let pointer = self.emit_load_array_element_pointer(array, index, types.len(), func);
        self.emit_load(pointer, 0, &types, func)
    }

    fn lower_expr(&mut self, expr: &Expr, func: &mut FunctionContext) -> ControlFlow<(), ValueSeq> {
        let value = match &expr.kind {
            ExprKind::Nil => None,
            ExprKind::Int(n) => Some(func.builder.ins().iconst(types::I64, *n)),
            ExprKind::Float(n) => Some(func.builder.ins().f64const(n.parse::<f64>().unwrap())),
            ExprKind::Bool(b) => Some(func.builder.ins().iconst(types::I8, i64::from(*b))),
            ExprKind::String(s) => Some(self.lower_string(s, func)),
            ExprKind::Match(value, arms) => return self.lower_match(value, arms, func),
            ExprKind::IfElse(cond, tbranch, ebranch) => {
                let cond = self.lower_expr(cond, func)?.single();
                let then_block = func.builder.create_block();
                let else_block = func.builder.create_block();
                let merge_block = func.builder.create_block();
                func.builder
                    .ins()
                    .brif(cond, then_block, &[], else_block, &[]);

                func.builder.switch_to_block(then_block);
                func.builder.seal_block(then_block);

                let then_result = self.lower_stmt(tbranch, func).map_continue(|values| {
                    if ebranch.is_some() {
                        values
                    } else {
                        ValueSeq::none()
                    }
                });
                if let ControlFlow::Continue(values) = &then_result {
                    let args: Vec<_> = values.iter().copied().map(ir::BlockArg::from).collect();
                    func.builder.ins().jump(merge_block, &args);
                }

                func.builder.switch_to_block(else_block);
                func.builder.seal_block(else_block);
                let else_result = match ebranch {
                    Some(branch) => self.lower_stmt(branch, func),
                    None => ControlFlow::Continue(ValueSeq::none()),
                };
                if let ControlFlow::Continue(values) = &else_result {
                    let args: Vec<_> = values.iter().copied().map(ir::BlockArg::from).collect();
                    func.builder.ins().jump(merge_block, &args);
                }

                let values = match (&then_result, &else_result) {
                    (ControlFlow::Continue(values), _) | (_, ControlFlow::Continue(values)) => {
                        values
                    }
                    _ => {
                        func.builder.seal_block(merge_block);
                        return ControlFlow::Break(());
                    }
                };
                let merged = values
                    .iter()
                    .map(|&value| {
                        let ty = func.builder.func.dfg.value_type(value);
                        func.builder.append_block_param(merge_block, ty)
                    })
                    .collect();
                func.builder.seal_block(merge_block);
                func.builder.switch_to_block(merge_block);
                return ControlFlow::Continue(merged);
            }
            ExprKind::Tuple(elems) => {
                let mut values = Vec::new();
                for elem in elems {
                    values.extend(self.lower_expr(elem, func)?.iter().copied());
                }
                return ControlFlow::Continue(values.into());
            }
            ExprKind::Array {
                elements: elems,
                element_ty,
            } => {
                let values_per_element = self.lower_types(element_ty).len();
                let mut values = Vec::new();
                for elem in elems {
                    values.extend(self.lower_expr(elem, func)?.iter().copied());
                }
                let len = func
                    .builder
                    .ins()
                    .iconst(types::I64, i64::try_from(elems.len()).unwrap());
                let values_per_element = func
                    .builder
                    .ins()
                    .iconst(types::I64, i64::try_from(values_per_element).unwrap());
                let callee = func.function_ref(self.intrinsic_funcs.array_new, &mut self.module);
                let call = func.builder.ins().call(callee, &[len, values_per_element]);
                let array = func.builder.inst_results(call)[0];
                let values: ValueSeq = values.into();
                if !values.is_empty() {
                    let callee =
                        func.function_ref(self.intrinsic_funcs.array_data, &mut self.module);
                    let call = func.builder.ins().call(callee, &[array]);
                    let pointer = func.builder.inst_results(call)[0];
                    self.emit_store(pointer, 0, &values, func);
                }
                Some(array)
            }
            ExprKind::IndexAccess {
                array,
                index,
                element_ty,
            } => {
                let array = self.lower_expr(array, func)?.single();
                let index = self.lower_expr(index, func)?.single();
                return ControlFlow::Continue(
                    self.emit_load_array_element(array, index, element_ty, func),
                );
            }
            ExprKind::Struct(fields) | ExprKind::EnumVariant { fields, .. } => {
                let mut values = Vec::new();
                for field in fields {
                    values.extend(self.lower_expr(field, func)?.iter().copied());
                }
                if let ExprKind::EnumVariant { tag, .. } = &expr.kind {
                    // TODO: Enums should generally be unboxed rather than heap-allocated. Watch out for recursive enums though
                    // The first eight bytes identify the variant; its payload follows.
                    let tag = func
                        .builder
                        .ins()
                        .iconst(types::I64, i64::try_from(*tag).unwrap());
                    values.insert(0, tag);
                }
                let values: ValueSeq = values.into();
                let size = func
                    .builder
                    .ins()
                    .iconst(types::I64, i64::try_from(values.len() * 8).unwrap());
                let callee =
                    func.function_ref(self.intrinsic_funcs.alloc_aggregate, &mut self.module);
                let call = func.builder.ins().call(callee, &[size]);
                let pointer = func.builder.inst_results(call)[0];
                self.emit_store(pointer, 0, &values, func);
                Some(pointer)
            }
            ExprKind::FieldAccess {
                receiver,
                field_index,
                field_types,
            } => {
                let pointer = self.lower_expr(receiver, func)?.single();
                let offset = self.field_offset(field_types, *field_index);
                let types = self.lower_types(&field_types[*field_index]);
                return ControlFlow::Continue(self.emit_load(pointer, offset, &types, func));
            }
            ExprKind::Block(stmts) => return self.lower_stmts(stmts, func),
            ExprKind::Intrinsic(op, args, result_ty) => match op {
                IntrinsicOperation::ArrayGet => {
                    let array = self.lower_expr(&args[0], func)?.single();
                    let index = self.lower_expr(&args[1], func)?.single();
                    return ControlFlow::Continue(
                        self.emit_load_array_element(array, index, result_ty, func),
                    );
                }
                IntrinsicOperation::ArraySet => {
                    let array = self.lower_expr(&args[0], func)?.single();
                    let index = self.lower_expr(&args[1], func)?.single();
                    let values = self.lower_expr(&args[2], func)?;
                    let pointer =
                        self.emit_load_array_element_pointer(array, index, values.len(), func);
                    self.emit_store(pointer, 0, &values, func);
                    None
                }
                IntrinsicOperation::ArrayPush => {
                    let array = self.lower_expr(&args[0], func)?.single();
                    let values = self.lower_expr(&args[1], func)?;
                    let components = func
                        .builder
                        .ins()
                        .iconst(types::I64, i64::try_from(values.len()).unwrap());
                    let callee =
                        func.function_ref(self.intrinsic_funcs.array_push_slot, &mut self.module);
                    let call = func.builder.ins().call(callee, &[array, components]);
                    let pointer = func.builder.inst_results(call)[0];
                    self.emit_store(pointer, 0, &values, func);
                    None
                }
                IntrinsicOperation::ArrayPop => {
                    let array = self.lower_expr(&args[0], func)?.single();
                    let types = self.lower_types(result_ty);
                    let components = func
                        .builder
                        .ins()
                        .iconst(types::I64, i64::try_from(types.len()).unwrap());
                    let callee =
                        func.function_ref(self.intrinsic_funcs.array_pop_slot, &mut self.module);
                    let call = func.builder.ins().call(callee, &[array, components]);
                    let pointer = func.builder.inst_results(call)[0];
                    return ControlFlow::Continue(self.emit_load(pointer, 0, &types, func));
                }
                IntrinsicOperation::ArrayLength => {
                    // TODO: Give the array header a stable layout and emit a direct length load.
                    let array = self.lower_expr(&args[0], func)?.single();
                    let callee =
                        func.function_ref(self.intrinsic_funcs.array_length, &mut self.module);
                    let call = func.builder.ins().call(callee, &[array]);
                    Some(func.builder.inst_results(call)[0])
                }
                IntrinsicOperation::EqualInt
                | IntrinsicOperation::LessThanInt
                | IntrinsicOperation::LessThanOrEqualInt
                | IntrinsicOperation::GreaterThanInt
                | IntrinsicOperation::GreaterThanOrEqualInt => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    let condition = match op {
                        IntrinsicOperation::EqualInt => IntCC::Equal,
                        IntrinsicOperation::LessThanInt => IntCC::SignedLessThan,
                        IntrinsicOperation::LessThanOrEqualInt => IntCC::SignedLessThanOrEqual,
                        IntrinsicOperation::GreaterThanInt => IntCC::SignedGreaterThan,
                        IntrinsicOperation::GreaterThanOrEqualInt => {
                            IntCC::SignedGreaterThanOrEqual
                        }
                        _ => unreachable!(),
                    };
                    Some(func.builder.ins().icmp(condition, left, right))
                }
                IntrinsicOperation::EqualFloat
                | IntrinsicOperation::LessThanFloat
                | IntrinsicOperation::LessThanOrEqualFloat
                | IntrinsicOperation::GreaterThanFloat
                | IntrinsicOperation::GreaterThanOrEqualFloat => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    // Match the VM's f64::total_cmp ordering, including signed zeros and NaNs.
                    let [left, right] = [left, right].map(|value| {
                        let bits =
                            func.builder
                                .ins()
                                .bitcast(types::I64, ir::MemFlagsData::new(), value);
                        let sign = func.builder.ins().sshr_imm_u(bits, 63);
                        let mask = func.builder.ins().ushr_imm_u(sign, 1);
                        func.builder.ins().bxor(bits, mask)
                    });
                    let condition = match op {
                        IntrinsicOperation::EqualFloat => IntCC::Equal,
                        IntrinsicOperation::LessThanFloat => IntCC::SignedLessThan,
                        IntrinsicOperation::LessThanOrEqualFloat => IntCC::SignedLessThanOrEqual,
                        IntrinsicOperation::GreaterThanFloat => IntCC::SignedGreaterThan,
                        IntrinsicOperation::GreaterThanOrEqualFloat => {
                            IntCC::SignedGreaterThanOrEqual
                        }
                        _ => unreachable!(),
                    };
                    Some(func.builder.ins().icmp(condition, left, right))
                }
                IntrinsicOperation::EqualString
                | IntrinsicOperation::LessThanString
                | IntrinsicOperation::LessThanOrEqualString
                | IntrinsicOperation::GreaterThanString
                | IntrinsicOperation::GreaterThanOrEqualString => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    let callee =
                        func.function_ref(self.intrinsic_funcs.compare_strings, &mut self.module);
                    let call = func.builder.ins().call(callee, &[left, right]);
                    let result = func.builder.inst_results(call)[0];
                    let condition = match op {
                        IntrinsicOperation::EqualString => IntCC::Equal,
                        IntrinsicOperation::LessThanString => IntCC::SignedLessThan,
                        IntrinsicOperation::LessThanOrEqualString => IntCC::SignedLessThanOrEqual,
                        IntrinsicOperation::GreaterThanString => IntCC::SignedGreaterThan,
                        IntrinsicOperation::GreaterThanOrEqualString => {
                            IntCC::SignedGreaterThanOrEqual
                        }
                        _ => unreachable!(),
                    };
                    Some(func.builder.ins().icmp_imm_s(condition, result, 0))
                }
                IntrinsicOperation::AddInt
                | IntrinsicOperation::SubtractInt
                | IntrinsicOperation::MultiplyInt => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    let (value, overflow) = match op {
                        IntrinsicOperation::AddInt => func.builder.ins().sadd_overflow(left, right),
                        IntrinsicOperation::SubtractInt => {
                            func.builder.ins().ssub_overflow(left, right)
                        }
                        IntrinsicOperation::MultiplyInt => {
                            func.builder.ins().smul_overflow(left, right)
                        }
                        _ => unreachable!(),
                    };
                    self.check_runtime_error(
                        overflow,
                        self.intrinsic_funcs.integer_overflow,
                        &[],
                        func,
                    );
                    Some(value)
                }
                IntrinsicOperation::BitXor
                | IntrinsicOperation::WrappingAdd
                | IntrinsicOperation::WrappingMul => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    Some(match op {
                        IntrinsicOperation::WrappingAdd => func.builder.ins().iadd(left, right),
                        IntrinsicOperation::WrappingMul => func.builder.ins().imul(left, right),
                        IntrinsicOperation::BitXor => func.builder.ins().bxor(left, right),
                        _ => unreachable!(),
                    })
                }
                IntrinsicOperation::AddFloat
                | IntrinsicOperation::SubtractFloat
                | IntrinsicOperation::MultiplyFloat => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    Some(match op {
                        IntrinsicOperation::AddFloat => func.builder.ins().fadd(left, right),
                        IntrinsicOperation::SubtractFloat => func.builder.ins().fsub(left, right),
                        IntrinsicOperation::MultiplyFloat => func.builder.ins().fmul(left, right),
                        _ => unreachable!(),
                    })
                }
                IntrinsicOperation::FloatFromInt => {
                    let value = self.lower_expr(&args[0], func)?.single();
                    Some(func.builder.ins().fcvt_from_sint(types::F64, value))
                }
                IntrinsicOperation::DivideInt | IntrinsicOperation::DivideFloat => {
                    let left = self.lower_expr(&args[0], func)?.single();
                    let right = self.lower_expr(&args[1], func)?.single();
                    let is_int = matches!(op, IntrinsicOperation::DivideInt);
                    let invalid = if is_int {
                        let zero = func.builder.ins().icmp_imm_s(IntCC::Equal, right, 0);
                        let min = func.builder.ins().icmp_imm_s(IntCC::Equal, left, i64::MIN);
                        let negative_one = func.builder.ins().icmp_imm_s(IntCC::Equal, right, -1);
                        let overflow = func.builder.ins().band(min, negative_one);
                        func.builder.ins().bor(zero, overflow)
                    } else {
                        let zero = func.builder.ins().f64const(0.0);
                        func.builder.ins().fcmp(FloatCC::Equal, right, zero)
                    };
                    // Reuse the runtime's diagnostics only on the error path.
                    let id = if is_int {
                        self.intrinsic_funcs.divide_int
                    } else {
                        self.intrinsic_funcs.divide_float
                    };
                    self.check_runtime_error(invalid, id, &[left, right], func);
                    Some(if is_int {
                        func.builder.ins().sdiv(left, right)
                    } else {
                        func.builder.ins().fdiv(left, right)
                    })
                }
                IntrinsicOperation::IntFromFloat => {
                    let value = self.lower_expr(&args[0], func)?.single();
                    Some(func.builder.ins().fcvt_to_sint_sat(types::I64, value))
                }
                IntrinsicOperation::Ceil | IntrinsicOperation::Floor | IntrinsicOperation::Sqrt => {
                    let value = self.lower_expr(&args[0], func)?.single();
                    Some(match op {
                        IntrinsicOperation::Ceil => func.builder.ins().ceil(value),
                        IntrinsicOperation::Floor => func.builder.ins().floor(value),
                        IntrinsicOperation::Sqrt => func.builder.ins().sqrt(value),
                        _ => unreachable!(),
                    })
                }
                IntrinsicOperation::StringCountBytes => {
                    let string = self.lower_expr(&args[0], func)?.single();
                    Some(
                        func.builder
                            .ins()
                            .load(types::I64, ir::MemFlagsData::new(), string, 0),
                    )
                }
                IntrinsicOperation::ConcatStrings
                | IntrinsicOperation::StringFromInt
                | IntrinsicOperation::StringFromFloat
                | IntrinsicOperation::StringNthByte
                | IntrinsicOperation::Round
                | IntrinsicOperation::Sin
                | IntrinsicOperation::Cos
                | IntrinsicOperation::Tan
                | IntrinsicOperation::Asin
                | IntrinsicOperation::Acos
                | IntrinsicOperation::Atan
                | IntrinsicOperation::Atan2
                | IntrinsicOperation::Log
                | IntrinsicOperation::Log2
                | IntrinsicOperation::Log10
                | IntrinsicOperation::PowerInt
                | IntrinsicOperation::PowerFloat
                | IntrinsicOperation::Modulo => {
                    let id = match op {
                        IntrinsicOperation::ConcatStrings => self.intrinsic_funcs.concat_strings,
                        IntrinsicOperation::StringFromInt => self.intrinsic_funcs.string_from_int,
                        IntrinsicOperation::StringFromFloat => {
                            self.intrinsic_funcs.string_from_float
                        }
                        IntrinsicOperation::StringNthByte => self.intrinsic_funcs.string_nth_byte,
                        IntrinsicOperation::Round => self.intrinsic_funcs.round,
                        IntrinsicOperation::Sin => self.intrinsic_funcs.sin,
                        IntrinsicOperation::Cos => self.intrinsic_funcs.cos,
                        IntrinsicOperation::Tan => self.intrinsic_funcs.tan,
                        IntrinsicOperation::Asin => self.intrinsic_funcs.asin,
                        IntrinsicOperation::Acos => self.intrinsic_funcs.acos,
                        IntrinsicOperation::Atan => self.intrinsic_funcs.atan,
                        IntrinsicOperation::Atan2 => self.intrinsic_funcs.atan2,
                        IntrinsicOperation::Log => self.intrinsic_funcs.log,
                        IntrinsicOperation::Log2 => self.intrinsic_funcs.log2,
                        IntrinsicOperation::Log10 => self.intrinsic_funcs.log10,
                        IntrinsicOperation::PowerInt => self.intrinsic_funcs.power_int,
                        IntrinsicOperation::PowerFloat => self.intrinsic_funcs.power_float,
                        IntrinsicOperation::Modulo => self.intrinsic_funcs.modulo,
                        _ => unreachable!(),
                    };
                    let mut values = Vec::new();
                    for arg in args {
                        values.push(self.lower_expr(arg, func)?.single());
                    }
                    let callee = func.function_ref(id, &mut self.module);
                    let call = func.builder.ins().call(callee, &values);
                    Some(func.builder.inst_results(call)[0])
                }
                IntrinsicOperation::PrintString | IntrinsicOperation::EprintString => {
                    let arg = self.lower_expr(&args[0], func)?.single();
                    let id = match op {
                        IntrinsicOperation::PrintString => self.intrinsic_funcs.print_string,
                        IntrinsicOperation::EprintString => self.intrinsic_funcs.eprint_string,
                        _ => unreachable!(),
                    };
                    let print_ref = func.function_ref(id, &mut self.module);
                    func.builder.ins().call(print_ref, &[arg]);
                    None
                }
                IntrinsicOperation::Panic => {
                    let arg = self.lower_expr(&args[0], func)?.single();
                    let panic_ref =
                        func.function_ref(self.intrinsic_funcs.panic_string, &mut self.module);
                    func.builder.ins().call(panic_ref, &[arg]);
                    func.builder.ins().trap(ir::TrapCode::unwrap_user(1));
                    return ControlFlow::Break(());
                }
                IntrinsicOperation::Exit => {
                    let arg = self.lower_expr(&args[0], func)?.single();
                    let converted_arg = func.builder.ins().ireduce(types::I32, arg);
                    let exit_ref = func.function_ref(self.intrinsic_funcs.exit, &mut self.module);
                    func.builder.ins().call(exit_ref, &[converted_arg]);
                    func.builder.ins().trap(ir::TrapCode::unwrap_user(1));
                    return ControlFlow::Break(());
                }
                _ => unimplemented!("{:#?}", expr.kind),
            },
            ExprKind::Unop(op, value) => {
                let value = self.lower_expr(value, func)?.single();
                match op {
                    PrefixOp::Minus => {
                        if func.builder.func.dfg.value_type(value) == types::F64 {
                            Some(func.builder.ins().fneg(value))
                        } else {
                            let zero = func.builder.ins().iconst(types::I64, 0);
                            let (value, overflow) = func.builder.ins().ssub_overflow(zero, value);
                            self.check_runtime_error(
                                overflow,
                                self.intrinsic_funcs.integer_overflow,
                                &[],
                                func,
                            );
                            Some(value)
                        }
                    }
                    PrefixOp::Not => Some(func.builder.ins().icmp_imm_s(IntCC::Equal, value, 0)),
                }
            }
            ExprKind::Variable => {
                let node = self.mir_context.resolution_map[&expr.id].clone();
                return ControlFlow::Continue(
                    func.variables[&node]
                        .iter()
                        .map(|&variable| func.builder.use_var(variable))
                        .collect(),
                );
            }
            ExprKind::FuncCall(func_id, args) => {
                let mut values = Vec::new();
                for arg in args {
                    values.extend(self.lower_expr(arg, func)?.iter().copied());
                }
                let declaration = &self.function_declarations[*func_id as usize];
                let callee = func.function_ref(declaration.func_id, &mut self.module);
                return self.emit_call(
                    CallTarget::Direct(callee),
                    &declaration.return_types,
                    declaration.returns_never,
                    values,
                    func,
                );
            }
            #[cfg(feature = "ffi")]
            ExprKind::ForeignCall {
                lib_id,
                symbol_id,
                args,
                signature,
            } => {
                let Monotype::Function(arg_tys, ret_ty) = signature else { unreachable!() };
                let mut values = Vec::new();
                for arg in args {
                    values.extend(self.lower_expr(arg, func)?.iter().copied());
                }
                let mut signature = self.make_func_signature(arg_tys, ret_ty, false);
                for (ty, param) in arg_tys
                    .iter()
                    .filter(|ty| **ty != Monotype::Void)
                    .zip(&mut signature.params)
                {
                    if *ty == Monotype::Bool {
                        *param = param.uext();
                    }
                }
                if **ret_ty == Monotype::Bool {
                    signature.returns[0] = signature.returns[0].uext();
                }
                let symbol = &self.mir_context.ffi_libs[*lib_id as usize].function_names
                    [*symbol_id as usize];
                let imported = self
                    .module
                    .declare_function(symbol, Linkage::Import, &signature)
                    .unwrap();
                let callee = func.function_ref(imported, &mut self.module);
                return self.emit_call(
                    CallTarget::Direct(callee),
                    &self.lower_types(ret_ty),
                    false,
                    values,
                    func,
                );
            }
            ExprKind::IndirectCall {
                callee,
                args,
                signature,
            } => {
                let mut values = Vec::new();
                for arg in args {
                    values.extend(self.lower_expr(arg, func)?.iter().copied());
                }
                let closure_value = self.lower_expr(callee, func)?.single();
                let pointer = self.module.target_config().pointer_type();
                let address =
                    func.builder
                        .ins()
                        .load(pointer, ir::MemFlagsData::new(), closure_value, 0);
                let Monotype::Function(arg_tys, result_ty) = signature else { unreachable!() };
                let signature = self.make_func_signature(arg_tys, result_ty, true);
                let signature = func.import_signature(signature);
                values.insert(0, closure_value);
                return self.emit_call(
                    CallTarget::Indirect { signature, address },
                    &self.lower_types(result_ty),
                    **result_ty == Monotype::Never,
                    values,
                    func,
                );
            }
            ExprKind::Closure { func_id, captures } => {
                let mut values = Vec::new();
                for capture in captures {
                    values.extend(
                        func.variables[capture]
                            .iter()
                            .map(|&variable| func.builder.use_var(variable)),
                    );
                }
                let target = self.function_declarations[*func_id as usize].func_id;
                let pointer_ty = self.module.target_config().pointer_type();
                if values.is_empty() {
                    let data = if let Some(data) = self.static_function_values.get(&target) {
                        *data
                    } else {
                        let mut contents = DataDescription::new();
                        // Code addresses need relocations, which zero-fill sections cannot hold.
                        contents.define(vec![0; 8].into_boxed_slice());
                        contents.set_align(8);
                        let target_ref = self.module.declare_func_in_data(target, &mut contents);
                        contents.write_function_addr(0, target_ref);
                        let data = self.module.declare_anonymous_data(false, false).unwrap();
                        self.module.define_data(data, &contents).unwrap();
                        self.static_function_values.insert(target, data);
                        data
                    };
                    let global = func.data_ref(data, &self.module);
                    Some(func.builder.ins().symbol_value(pointer_ty, global))
                } else {
                    let callee = func.function_ref(target, &mut self.module);
                    let address = func.builder.ins().func_addr(pointer_ty, callee);
                    values.insert(0, address);
                    let size = func
                        .builder
                        .ins()
                        .iconst(types::I64, i64::try_from(values.len() * 8).unwrap());
                    let alloc =
                        func.function_ref(self.intrinsic_funcs.alloc_aggregate, &mut self.module);
                    let call = func.builder.ins().call(alloc, &[size]);
                    let pointer = func.builder.inst_results(call)[0];
                    self.emit_store(pointer, 0, &values.into(), func);
                    Some(pointer)
                }
            }
            _ => unimplemented!("{:#?}", expr.kind),
        };
        ControlFlow::Continue(value.into_iter().collect())
    }

    fn make_func_signature(
        &self,
        args: &[Monotype],
        result: &Monotype,
        closure: bool,
    ) -> Signature {
        let mut signature = self.module.make_signature();
        let return_types = self.lower_types(result);
        if return_types.len() > 1 {
            signature.params.push(AbiParam::special(
                self.module.target_config().pointer_type(),
                ir::ArgumentPurpose::StructReturn,
            ));
        } else {
            signature
                .returns
                .extend(return_types.into_iter().map(AbiParam::new));
        }
        if closure {
            signature
                .params
                .push(AbiParam::new(self.module.target_config().pointer_type()));
        }
        for arg in args {
            signature
                .params
                .extend(self.lower_types(arg).into_iter().map(AbiParam::new));
        }
        signature
    }

    fn emit_call(
        &self,
        target: CallTarget,
        return_types: &[ir::Type],
        returns_never: bool,
        mut values: Vec<Value>,
        func: &mut FunctionContext,
    ) -> ControlFlow<(), ValueSeq> {
        let return_slot = if return_types.len() > 1 {
            let slot = func.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                u32::try_from(return_types.len() * 8).unwrap(),
                3,
            ));
            let pointer =
                func.builder
                    .ins()
                    .stack_addr(self.module.target_config().pointer_type(), slot, 0);
            values.insert(0, pointer);
            Some(slot)
        } else {
            None
        };
        let call = match target {
            CallTarget::Direct(callee) => func.builder.ins().call(callee, &values),
            CallTarget::Indirect { signature, address } => func
                .builder
                .ins()
                .call_indirect(signature, address, &values),
        };
        if returns_never {
            func.builder.ins().trap(ir::TrapCode::unwrap_user(1));
            return ControlFlow::Break(());
        }
        let results = if let Some(slot) = return_slot {
            return_types
                .iter()
                .enumerate()
                .map(|(index, &ty)| {
                    func.builder.ins().stack_load(
                        self.module.target_config().pointer_type(),
                        ty,
                        slot,
                        i32::try_from(index * 8).unwrap(),
                    )
                })
                .collect()
        } else {
            func.builder.inst_results(call).to_vec()
        };
        ControlFlow::Continue(results.into())
    }

    fn lower_string(&mut self, s: &str, func: &mut FunctionContext) -> Value {
        let id = if let Some(id) = self.string_literals.get(s) {
            *id
        } else {
            let mut bytes = (s.len() as u64).to_le_bytes().to_vec();
            bytes.extend_from_slice(s.as_bytes());
            let mut data = DataDescription::new();
            data.define(bytes.into_boxed_slice());
            data.set_align(8);
            let id = self.module.declare_anonymous_data(false, false).unwrap();
            self.module.define_data(id, &data).unwrap();
            self.string_literals.insert(s.to_owned(), id);
            id
        };
        let global = func.data_ref(id, &self.module);
        func.builder
            .ins()
            .symbol_value(self.module.target_config().pointer_type(), global)
    }

    fn lower_match(
        &mut self,
        value: &Expr,
        arms: &[mir::MatchArm],
        func: &mut FunctionContext,
    ) -> ControlFlow<(), ValueSeq> {
        let value = self.lower_expr(value, func)?;
        let merge_block = func.builder.create_block();
        let mut has_result = false;
        for arm in arms {
            let next_arm = func.builder.create_block();
            self.lower_pat_comparison(&arm.pat, &value, next_arm, func);
            if let ControlFlow::Continue(values) = self.lower_stmt(&arm.body, func) {
                if !has_result {
                    for &value in values.iter() {
                        let ty = func.builder.func.dfg.value_type(value);
                        func.builder.append_block_param(merge_block, ty);
                    }
                    has_result = true;
                }
                let args: Vec<_> = values.iter().copied().map(ir::BlockArg::from).collect();
                func.builder.ins().jump(merge_block, &args);
            }
            func.builder.switch_to_block(next_arm);
            func.builder.seal_block(next_arm);
        }
        // Exhaustiveness checking guarantees that every valid value matches an arm.
        func.builder.ins().trap(ir::TrapCode::unwrap_user(1));
        func.builder.seal_block(merge_block);
        if !has_result {
            return ControlFlow::Break(());
        }
        func.builder.switch_to_block(merge_block);
        ControlFlow::Continue(func.builder.block_params(merge_block).to_vec().into())
    }

    fn lower_pat_comparison(
        &mut self,
        pat: &mir::Pat,
        values: &ValueSeq<impl AsRef<[Value]>>,
        failure: Block,
        func: &mut FunctionContext,
    ) {
        let condition = match &pat.kind {
            PatKind::Wildcard | PatKind::Void => return,
            PatKind::Binding => {
                self.handle_pat_bindings(pat, values, func);
                return;
            }
            PatKind::Int(n) => func
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, values.single(), *n),
            PatKind::Bool(b) => {
                func.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, values.single(), i64::from(*b))
            }
            PatKind::Float(n) => {
                let literal = func.builder.ins().f64const(n.parse::<f64>().unwrap());
                func.builder
                    .ins()
                    .fcmp(FloatCC::Equal, values.single(), literal)
            }
            PatKind::Str(s) => {
                let literal = self.lower_string(s, func);
                let callee =
                    func.function_ref(self.intrinsic_funcs.compare_strings, &mut self.module);
                let call = func.builder.ins().call(callee, &[values.single(), literal]);
                let result = func.builder.inst_results(call)[0];
                func.builder.ins().icmp_imm_s(IntCC::Equal, result, 0)
            }
            PatKind::Tuple(fields) => {
                let mut offset = 0;
                for field in fields {
                    let end = offset + self.lower_types(&field.ty).len();
                    self.lower_pat_comparison(field, &values.slice(offset..end), failure, func);
                    offset = end;
                }
                return;
            }
            PatKind::Struct(fields) | PatKind::Variant { fields, .. } => {
                let pointer = values.single();
                let mut offset = if let PatKind::Variant { tag, .. } = &pat.kind {
                    let value =
                        func.builder
                            .ins()
                            .load(types::I64, ir::MemFlagsData::new(), pointer, 0);
                    let matches = func.builder.ins().icmp_imm_s(
                        IntCC::Equal,
                        value,
                        i64::try_from(*tag).unwrap(),
                    );
                    self.branch_pattern(matches, failure, func);
                    8
                } else {
                    0
                };
                for field in fields {
                    let types = self.lower_types(&field.ty);
                    let values = self.emit_load(pointer, offset, &types, func);
                    self.lower_pat_comparison(field, &values, failure, func);
                    offset += types.len() * 8;
                }
                return;
            }
            PatKind::Or(left, right) => {
                let right_block = func.builder.create_block();
                let success_block = func.builder.create_block();
                self.lower_pat_comparison(left, values, right_block, func);
                func.builder.ins().jump(success_block, &[]);
                func.builder.switch_to_block(right_block);
                func.builder.seal_block(right_block);
                self.lower_pat_comparison(right, values, failure, func);
                func.builder.ins().jump(success_block, &[]);
                func.builder.switch_to_block(success_block);
                func.builder.seal_block(success_block);
                return;
            }
        };
        self.branch_pattern(condition, failure, func);
    }

    fn branch_pattern(&self, condition: Value, failure: Block, func: &mut FunctionContext) {
        let success = func.builder.create_block();
        func.builder
            .ins()
            .brif(condition, success, &[], failure, &[]);
        func.builder.switch_to_block(success);
        func.builder.seal_block(success);
    }

    fn lower_stmts(
        &mut self,
        statements: &[Stmt],
        func: &mut FunctionContext,
    ) -> ControlFlow<(), ValueSeq> {
        let mut value = ValueSeq::none();
        for stmt in statements {
            value = self.lower_stmt(stmt, func)?;
        }
        ControlFlow::Continue(value)
    }

    fn handle_pat_bindings(
        &mut self,
        pat: &mir::Pat,
        values: &ValueSeq<impl AsRef<[Value]>>,
        func: &mut FunctionContext,
    ) {
        match &pat.kind {
            PatKind::Binding => {
                let node = self.mir_context.resolution_map[&pat.id].clone();
                // Alternatives bind the same variable along different control-flow paths.
                let variables = func.variables.entry(node).or_insert_with(|| {
                    values
                        .iter()
                        .map(|&value| {
                            let ty = func.builder.func.dfg.value_type(value);
                            func.builder.declare_var(ty)
                        })
                        .collect()
                });
                for (&variable, &value) in variables.iter().zip(values.iter()) {
                    func.builder.def_var(variable, value);
                }
            }
            PatKind::Tuple(pats) => {
                let mut offset = 0;
                for pat in pats {
                    let end = offset + self.lower_types(&pat.ty).len();
                    self.handle_pat_bindings(pat, &values.slice(offset..end), func);
                    offset = end;
                }
            }
            PatKind::Struct(pats) => {
                let pointer = values.single();
                let mut offset = 0;
                for pat in pats {
                    let types = self.lower_types(&pat.ty);
                    let fields = self.emit_load(pointer, offset, &types, func);
                    self.handle_pat_bindings(pat, &fields, func);
                    offset += types.len() * 8;
                }
            }
            PatKind::Wildcard | PatKind::Void => {}
            _ => unimplemented!("{:#?}", pat.kind),
        }
    }

    fn lower_stmt(&mut self, stmt: &Stmt, func: &mut FunctionContext) -> ControlFlow<(), ValueSeq> {
        let value = match &stmt.kind {
            StmtKind::Expr(e) => return self.lower_expr(e, func),
            StmtKind::Let(pat, expr) => {
                let value = self.lower_expr(expr, func)?;
                self.handle_pat_bindings(pat, &value, func);
                Vec::new()
            }
            StmtKind::Assign(lhs, rhs) => match &lhs.kind {
                ExprKind::Variable => {
                    let value = self.lower_expr(rhs, func)?;
                    let node = self.mir_context.resolution_map[&lhs.id].clone();
                    for (&variable, &value) in func.variables[&node].iter().zip(value.iter()) {
                        func.builder.def_var(variable, value);
                    }
                    Vec::new()
                }
                ExprKind::FieldAccess {
                    receiver,
                    field_index,
                    field_types,
                } => {
                    let values = self.lower_expr(rhs, func)?;
                    let pointer = self.lower_expr(receiver, func)?.single();
                    let offset = self.field_offset(field_types, *field_index);
                    self.emit_store(pointer, offset, &values, func);
                    Vec::new()
                }
                ExprKind::IndexAccess { array, index, .. } => {
                    let array = self.lower_expr(array, func)?.single();
                    let index = self.lower_expr(index, func)?.single();
                    let values = self.lower_expr(rhs, func)?;
                    let pointer =
                        self.emit_load_array_element_pointer(array, index, values.len(), func);
                    self.emit_store(pointer, 0, &values, func);
                    Vec::new()
                }
                _ => unimplemented!("{:#?}", lhs.kind),
            },
            StmtKind::Return(expr) => {
                let value = match expr {
                    Some(expr) => self.lower_expr(expr, func)?,
                    None => ValueSeq::none(),
                };
                func.emit_return(&value);
                return ControlFlow::Break(());
            }
            StmtKind::Break => {
                let exit_block = func.loop_blocks.last().unwrap().exit_block;
                func.builder.ins().jump(exit_block, &[]);
                return ControlFlow::Break(());
            }
            StmtKind::Continue => {
                let condition_block = func.loop_blocks.last().unwrap().condition_block;
                func.builder.ins().jump(condition_block, &[]);
                return ControlFlow::Break(());
            }
            StmtKind::WhileLoop(cond, statements) => {
                let condition_block = func.builder.create_block();
                let body_block = func.builder.create_block();
                let exit_block = func.builder.create_block();
                func.builder.ins().jump(condition_block, &[]);

                func.builder.switch_to_block(condition_block);
                let cond = match self.lower_expr(cond, func) {
                    ControlFlow::Continue(value) => value.single(),
                    ControlFlow::Break(()) => {
                        func.builder.seal_block(condition_block);
                        return ControlFlow::Break(());
                    }
                };
                func.builder
                    .ins()
                    .brif(cond, body_block, &[], exit_block, &[]);

                func.builder.switch_to_block(body_block);
                func.builder.seal_block(body_block);
                func.loop_blocks.push(LoopBlocks {
                    condition_block,
                    exit_block,
                });
                let body_result = self.lower_stmts(statements, func);
                func.loop_blocks.pop();
                if body_result.is_continue() {
                    func.builder.ins().jump(condition_block, &[]);
                }
                // The loop back edge must exist before sealing the condition block.
                func.builder.seal_block(condition_block);

                func.builder.switch_to_block(exit_block);
                func.builder.seal_block(exit_block);
                Vec::new()
            }
            StmtKind::ForLoop {
                pat,
                iterator_init,
                next_func,
                body,
            } => {
                let iterator = self.lower_expr(iterator_init, func)?;
                let condition_block = func.builder.create_block();
                let body_block = func.builder.create_block();
                let exit_block = func.builder.create_block();
                func.builder.ins().jump(condition_block, &[]);

                func.builder.switch_to_block(condition_block);
                let next_func = self.function_declarations[*next_func as usize].func_id;
                let callee = func.function_ref(next_func, &mut self.module);
                let call = func.builder.ins().call(callee, iterator.as_slice());
                let option = func.builder.inst_results(call)[0];
                // option.some has tag 0, followed by its payload in eight-byte slots.
                let tag = func
                    .builder
                    .ins()
                    .load(types::I64, ir::MemFlagsData::new(), option, 0);
                let is_some = func.builder.ins().icmp_imm_s(IntCC::Equal, tag, 0);
                func.builder
                    .ins()
                    .brif(is_some, body_block, &[], exit_block, &[]);

                func.builder.switch_to_block(body_block);
                func.builder.seal_block(body_block);
                let types = self.lower_types(&pat.ty);
                let values = self.emit_load(option, 8, &types, func);
                self.handle_pat_bindings(pat, &values, func);
                func.loop_blocks.push(LoopBlocks {
                    condition_block,
                    exit_block,
                });
                let body_result = self.lower_stmts(body, func);
                func.loop_blocks.pop();
                if body_result.is_continue() {
                    func.builder.ins().jump(condition_block, &[]);
                }
                func.builder.seal_block(condition_block);

                func.builder.switch_to_block(exit_block);
                func.builder.seal_block(exit_block);
                Vec::new()
            }
        };
        ControlFlow::Continue(value.into())
    }
}
