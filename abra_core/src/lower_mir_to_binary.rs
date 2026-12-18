use crate::ast::AstNode;
use crate::intrinsic::IntrinsicOperation;
use crate::mir;
use crate::mir::{Expr, ExprKind, Function, MirContext, PatKind, Stmt, StmtKind};
use crate::parse::PrefixOp;
use crate::statics::typecheck::Monotype;
use cranelift::codegen::ir;
use cranelift::prelude::*;
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::fs;
use std::ops::ControlFlow;
use std::path::PathBuf;
use std::process::Command;
use utils::hash::HashMap;
use utils::tempfile::TempFile;

// General bookkeeping when lowering the entire program
pub struct LoweringContext {
    mir_context: MirContext,

    module: ObjectModule,

    intrinsic_funcs: IntrinsicFuncs,
    function_declarations: Vec<FuncId>,
    string_literals: HashMap<String, DataId>,
}

struct IntrinsicFuncs {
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

// Used when lowering a single function
pub struct FunctionContext<'a> {
    builder: FunctionBuilder<'a>,

    variables: HashMap<AstNode, Option<Variable>>,
    function_refs: HashMap<FuncId, ir::FuncRef>,
    data_refs: HashMap<DataId, ir::GlobalValue>,
    loop_blocks: Vec<(Block, Block)>,
}

impl<'a> FunctionContext<'a> {
    fn new(builder: FunctionBuilder<'a>) -> Self {
        Self {
            builder,
            variables: Default::default(),
            function_refs: Default::default(),
            data_refs: Default::default(),
            loop_blocks: Vec::new(),
        }
    }

    fn function_ref(&mut self, func_id: FuncId, module: &mut ObjectModule) -> ir::FuncRef {
        *self
            .function_refs
            .entry(func_id)
            .or_insert_with(|| module.declare_func_in_func(func_id, self.builder.func))
    }

    fn data_ref(&mut self, data_id: DataId, module: &ObjectModule) -> ir::GlobalValue {
        *self
            .data_refs
            .entry(data_id)
            .or_insert_with(|| module.declare_data_in_func(data_id, self.builder.func))
    }
}

fn declare_intrinsic_funcs(module: &mut ObjectModule) -> IntrinsicFuncs {
    let pointer = module.target_config().pointer_type();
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
    release: bool,
) -> std::io::Result<()> {
    let isa = {
        let mut builder = settings::builder();

        builder
            .set("opt_level", if release { "speed" } else { "none" })
            .unwrap();

        builder.enable("is_pic").unwrap();

        let flags = settings::Flags::new(builder);

        isa::lookup(target_lexicon::HOST)
            .unwrap()
            .finish(flags)
            .unwrap()
    };

    let mut module = {
        let translation_unit_name = b"output_a_binary"; // TODO: use a name derived from the program's mainfile name
        let libcall_names = cranelift_module::default_libcall_names();
        let builder =
            ObjectBuilder::new(isa.clone(), translation_unit_name, libcall_names).unwrap();
        ObjectModule::new(builder)
    };

    let intrinsic_funcs = declare_intrinsic_funcs(&mut module);
    let mut ctx = LoweringContext {
        mir_context,
        module,
        intrinsic_funcs,
        function_declarations: vec![],
        string_literals: HashMap::default(),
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
        let mut cranelift_function_context = ctx.module.make_context();
        cranelift_function_context.func.signature = signature;
        let mut cranelift_function_builder_context = FunctionBuilderContext::new();
        let mut cranelift_function_builder = FunctionBuilder::new(
            &mut cranelift_function_context.func,
            &mut cranelift_function_builder_context,
        );
        let block = cranelift_function_builder.create_block();
        cranelift_function_builder.switch_to_block(block);
        cranelift_function_builder.seal_block(block);
        let callee = ctx
            .module
            .declare_func_in_func(abra_main, cranelift_function_builder.func);
        cranelift_function_builder.ins().call(callee, &[]);
        let status = cranelift_function_builder.ins().iconst(types::I32, 0);
        cranelift_function_builder.ins().return_(&[status]);
        cranelift_function_builder.finalize(config);
        ctx.module
            .define_function(main, &mut cranelift_function_context)
            .unwrap();
    }

    let object_contents = ctx.module.finish().emit().unwrap();
    let object = TempFile::new();
    fs::write(&object.path, object_contents)?;

    let runtime_dir = tempfile::tempdir()?;
    let runtime_source = runtime_dir.path().join("abra_runtime.rs");
    // Cranelift supplies main; rustc links the runtime and its Rust dependencies.
    fs::write(
        &runtime_source,
        concat!(
            "#![no_main]\n",
            include_str!("../../abra_runtime/src/lib.rs")
        ),
    )?;
    let output = Command::new("rustc")
        .arg("--edition=2024")
        .arg("-C")
        .arg(if release {
            "opt-level=3"
        } else {
            "opt-level=0"
        })
        .arg("-C")
        .arg("panic=abort")
        .arg("-C")
        .arg(format!("link-arg={}", object.path.display()))
        .arg(&runtime_source)
        .arg("-o")
        .arg(output_path)
        .output()
        .map_err(|error| {
            std::io::Error::new(error.kind(), format!("Could not run rustc: {error}"))
        })?;
    if !output.status.success() {
        return Err(std::io::Error::other(format!(
            "native linker failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim(),
        )));
    }
    Ok(())
}

impl LoweringContext {
    fn lower_program(&mut self, mir_program: &mir::Program) -> FuncId {
        let mut function_signatures: Vec<Signature> = vec![];
        for func in mir_program
            .funcs
            .iter()
            .chain(std::iter::once(&mir_program.main))
        {
            let mut sig = self.module.make_signature();
            for param in func
                .params
                .iter()
                .filter(|param| param.ty != Monotype::Void)
            {
                sig.params.push(AbiParam::new(self.lower_type(&param.ty)));
            }
            match &func.ret_ty {
                Monotype::Void => {}
                ty => sig.returns.push(AbiParam::new(self.lower_type(ty))),
            }
            function_signatures.push(sig);
            let func_id = self
                .module
                .declare_function(
                    &func.fully_qualified_name,
                    Linkage::Local,
                    function_signatures.last().unwrap(),
                )
                .unwrap(); // TODO: don't unwrap
            self.function_declarations.push(func_id);
        }

        for (index, func) in mir_program
            .funcs
            .iter()
            .chain(std::iter::once(&mir_program.main))
            .enumerate()
        {
            let mut context = self.module.make_context();
            context.func.signature = function_signatures[index].clone();

            self.lower_function(func, &mut context.func);

            let declaration = self.function_declarations[index];
            self.module
                .define_function(declaration, &mut context)
                .unwrap(); // TODO: don't unwrap
        }

        *self.function_declarations.last().unwrap()
    }

    fn lower_type(&self, ty: &Monotype) -> ir::Type {
        match ty {
            Monotype::Int => types::I64,
            Monotype::Float => types::F64,
            Monotype::Bool => types::I8,
            Monotype::String => self.module.target_config().pointer_type(),
            _ => unimplemented!("native type: {ty:?}"),
        }
    }

    fn lower_function(&mut self, func: &Function, ir: &mut ir::Function) {
        let config = self.module.target_config();
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(ir, &mut builder_context);

        let block = builder.create_block();
        builder.append_block_params_for_function_params(block);
        builder.switch_to_block(block);

        let mut function_context = FunctionContext::new(builder);
        let mut param_index = 0;
        for param in &func.params {
            let value = if param.ty == Monotype::Void {
                None
            } else {
                let value = function_context.builder.block_params(block)[param_index];
                param_index += 1;
                Some(value)
            };
            self.bind_variable(&param.pat, value, &mut function_context);
        }
        if let ControlFlow::Continue(value) = self.lower_expr(&func.body, &mut function_context) {
            let return_value = match func.ret_ty {
                Monotype::Void => None,
                _ => Some(value.unwrap()),
            };
            function_context
                .builder
                .ins()
                .return_(return_value.as_slice());
        }

        function_context.builder.seal_block(block);
        function_context.builder.finalize(config);
    }

    fn check_integer_overflow(&mut self, overflow: Value, func: &mut FunctionContext) {
        let overflow_block = func.builder.create_block();
        let continue_block = func.builder.create_block();
        func.builder.set_cold_block(overflow_block);
        func.builder
            .ins()
            .brif(overflow, overflow_block, &[], continue_block, &[]);

        func.builder.switch_to_block(overflow_block);
        func.builder.seal_block(overflow_block);
        let callee = func.function_ref(self.intrinsic_funcs.integer_overflow, &mut self.module);
        func.builder.ins().call(callee, &[]);
        func.builder.ins().trap(ir::TrapCode::unwrap_user(1));

        func.builder.switch_to_block(continue_block);
        func.builder.seal_block(continue_block);
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        func: &mut FunctionContext,
    ) -> ControlFlow<(), Option<Value>> {
        let value = match &expr.kind {
            ExprKind::Nil => None,
            ExprKind::Int(n) => Some(func.builder.ins().iconst(types::I64, *n)),
            ExprKind::Float(n) => Some(func.builder.ins().f64const(n.parse::<f64>().unwrap())),
            ExprKind::Bool(b) => Some(func.builder.ins().iconst(types::I8, i64::from(*b))),
            ExprKind::String(s) => {
                let id = if let Some(id) = self.string_literals.get(s) {
                    *id
                } else {
                    let mut bytes = (s.len() as u64).to_ne_bytes().to_vec();
                    bytes.extend_from_slice(s.as_bytes());
                    let mut data = DataDescription::new();
                    data.define(bytes.into_boxed_slice());
                    data.set_align(8);
                    let id = self.module.declare_anonymous_data(false, false).unwrap();
                    self.module.define_data(id, &data).unwrap();
                    self.string_literals.insert(s.clone(), id);
                    id
                };
                let global = func.data_ref(id, &self.module);
                Some(
                    func.builder
                        .ins()
                        .symbol_value(self.module.target_config().pointer_type(), global),
                )
            }
            ExprKind::IfElse(cond, tbranch, ebranch) => {
                let cond = self.lower_expr(cond, func)?.unwrap();
                let then_block = func.builder.create_block();
                let else_block = func.builder.create_block();
                let merge_block = func.builder.create_block();
                func.builder
                    .ins()
                    .brif(cond, then_block, &[], else_block, &[]);

                func.builder.switch_to_block(then_block);
                func.builder.seal_block(then_block);

                let then_result = self.lower_stmt(tbranch, func);
                let then_value = if ebranch.is_some() {
                    then_result.continue_value().flatten()
                } else {
                    None
                };
                if then_result.is_continue() {
                    let then_arg = then_value.map(ir::BlockArg::from);
                    func.builder.ins().jump(merge_block, then_arg.as_slice());
                }

                func.builder.switch_to_block(else_block);
                func.builder.seal_block(else_block);
                let else_result = match ebranch {
                    Some(branch) => self.lower_stmt(branch, func),
                    None => ControlFlow::Continue(None),
                };
                let else_value = else_result.continue_value().flatten();
                if else_result.is_continue() {
                    let else_arg = else_value.map(ir::BlockArg::from);
                    func.builder.ins().jump(merge_block, else_arg.as_slice());
                }

                let value = then_value.or(else_value).map(|value| {
                    let ty = func.builder.func.dfg.value_type(value);
                    func.builder.append_block_param(merge_block, ty)
                });
                func.builder.seal_block(merge_block);
                if then_result.is_break() && else_result.is_break() {
                    return ControlFlow::Break(());
                }
                func.builder.switch_to_block(merge_block);
                value
            }
            ExprKind::Block(stmts) => return self.lower_stmts(stmts, func),
            ExprKind::Intrinsic(op, args) => match op {
                IntrinsicOperation::EqualInt
                | IntrinsicOperation::LessThanInt
                | IntrinsicOperation::LessThanOrEqualInt
                | IntrinsicOperation::GreaterThanInt
                | IntrinsicOperation::GreaterThanOrEqualInt => {
                    let left = self.lower_expr(&args[0], func)?.unwrap();
                    let right = self.lower_expr(&args[1], func)?.unwrap();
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
                    let left = self.lower_expr(&args[0], func)?.unwrap();
                    let right = self.lower_expr(&args[1], func)?.unwrap();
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
                    let left = self.lower_expr(&args[0], func)?.unwrap();
                    let right = self.lower_expr(&args[1], func)?.unwrap();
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
                    let left = self.lower_expr(&args[0], func)?.unwrap();
                    let right = self.lower_expr(&args[1], func)?.unwrap();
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
                    self.check_integer_overflow(overflow, func);
                    Some(value)
                }
                IntrinsicOperation::BitXor
                | IntrinsicOperation::WrappingAdd
                | IntrinsicOperation::WrappingMul => {
                    let left = self.lower_expr(&args[0], func)?.unwrap();
                    let right = self.lower_expr(&args[1], func)?.unwrap();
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
                    let left = self.lower_expr(&args[0], func)?.unwrap();
                    let right = self.lower_expr(&args[1], func)?.unwrap();
                    Some(match op {
                        IntrinsicOperation::AddFloat => func.builder.ins().fadd(left, right),
                        IntrinsicOperation::SubtractFloat => func.builder.ins().fsub(left, right),
                        IntrinsicOperation::MultiplyFloat => func.builder.ins().fmul(left, right),
                        _ => unreachable!(),
                    })
                }
                IntrinsicOperation::FloatFromInt => {
                    let value = self.lower_expr(&args[0], func)?.unwrap();
                    Some(func.builder.ins().fcvt_from_sint(types::F64, value))
                }
                IntrinsicOperation::IntFromFloat => {
                    let value = self.lower_expr(&args[0], func)?.unwrap();
                    Some(func.builder.ins().fcvt_to_sint_sat(types::I64, value))
                }
                IntrinsicOperation::Ceil | IntrinsicOperation::Floor | IntrinsicOperation::Sqrt => {
                    let value = self.lower_expr(&args[0], func)?.unwrap();
                    Some(match op {
                        IntrinsicOperation::Ceil => func.builder.ins().ceil(value),
                        IntrinsicOperation::Floor => func.builder.ins().floor(value),
                        IntrinsicOperation::Sqrt => func.builder.ins().sqrt(value),
                        _ => unreachable!(),
                    })
                }
                IntrinsicOperation::StringCountBytes => {
                    let string = self.lower_expr(&args[0], func)?.unwrap();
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
                | IntrinsicOperation::DivideInt
                | IntrinsicOperation::DivideFloat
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
                        IntrinsicOperation::DivideInt => self.intrinsic_funcs.divide_int,
                        IntrinsicOperation::DivideFloat => self.intrinsic_funcs.divide_float,
                        IntrinsicOperation::PowerInt => self.intrinsic_funcs.power_int,
                        IntrinsicOperation::PowerFloat => self.intrinsic_funcs.power_float,
                        IntrinsicOperation::Modulo => self.intrinsic_funcs.modulo,
                        _ => unreachable!(),
                    };
                    let mut values = Vec::new();
                    for arg in args {
                        values.push(self.lower_expr(arg, func)?.unwrap());
                    }
                    let callee = func.function_ref(id, &mut self.module);
                    let call = func.builder.ins().call(callee, &values);
                    Some(func.builder.inst_results(call)[0])
                }
                IntrinsicOperation::PrintString | IntrinsicOperation::EprintString => {
                    let arg = self.lower_expr(&args[0], func)?.unwrap();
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
                    let arg = self.lower_expr(&args[0], func)?.unwrap();
                    let panic_ref =
                        func.function_ref(self.intrinsic_funcs.panic_string, &mut self.module);
                    func.builder.ins().call(panic_ref, &[arg]);
                    func.builder.ins().trap(ir::TrapCode::unwrap_user(1));
                    return ControlFlow::Break(());
                }
                IntrinsicOperation::Exit => {
                    let arg = self.lower_expr(&args[0], func)?.unwrap();
                    let converted_arg = func.builder.ins().ireduce(types::I32, arg);
                    let exit_ref = func.function_ref(self.intrinsic_funcs.exit, &mut self.module);
                    func.builder.ins().call(exit_ref, &[converted_arg]);
                    func.builder.ins().trap(ir::TrapCode::unwrap_user(1));
                    return ControlFlow::Break(());
                }
                _ => unimplemented!("{:#?}", expr.kind),
            },
            ExprKind::Unop(op, value) => {
                let value = self.lower_expr(value, func)?.unwrap();
                match op {
                    PrefixOp::Minus => {
                        if func.builder.func.dfg.value_type(value) == types::F64 {
                            Some(func.builder.ins().fneg(value))
                        } else {
                            let zero = func.builder.ins().iconst(types::I64, 0);
                            let (value, overflow) = func.builder.ins().ssub_overflow(zero, value);
                            self.check_integer_overflow(overflow, func);
                            Some(value)
                        }
                    }
                    PrefixOp::Not => Some(func.builder.ins().icmp_imm_s(IntCC::Equal, value, 0)),
                }
            }
            ExprKind::Variable(_) => {
                let node = self.mir_context.resolution_map[&expr.id].clone();
                func.variables[&node].map(|variable| func.builder.use_var(variable))
            }
            ExprKind::FuncCall(func_id, args) => {
                let mut values = Vec::new();
                for arg in args {
                    if let Some(value) = self.lower_expr(arg, func)? {
                        values.push(value);
                    }
                }
                let callee = func.function_ref(
                    self.function_declarations[*func_id as usize],
                    &mut self.module,
                );
                let call = func.builder.ins().call(callee, &values);
                func.builder.inst_results(call).first().copied()
            }
            _ => unimplemented!("{:#?}", expr.kind),
        };
        ControlFlow::Continue(value)
    }

    fn lower_stmts(
        &mut self,
        statements: &[Stmt],
        func: &mut FunctionContext,
    ) -> ControlFlow<(), Option<Value>> {
        let mut value = None;
        for stmt in statements {
            value = self.lower_stmt(stmt, func)?;
        }
        ControlFlow::Continue(value)
    }

    fn bind_variable(&mut self, pat: &mir::Pat, value: Option<Value>, func: &mut FunctionContext) {
        match &pat.kind {
            PatKind::Binding(_) => {
                let node = self.mir_context.resolution_map[&pat.id].clone();
                let variable = value.map(|value| {
                    let ty = func.builder.func.dfg.value_type(value);
                    let variable = func.builder.declare_var(ty);
                    func.builder.def_var(variable, value);
                    variable
                });
                func.variables.insert(node, variable);
            }
            PatKind::Wildcard => {}
            _ => unimplemented!("{:#?}", pat.kind),
        }
    }

    fn lower_stmt(
        &mut self,
        stmt: &Stmt,
        func: &mut FunctionContext,
    ) -> ControlFlow<(), Option<Value>> {
        let value = match &stmt.kind {
            StmtKind::Expr(e) => return self.lower_expr(e, func),
            StmtKind::Let(pat, expr) => {
                let value = self.lower_expr(expr, func)?;
                self.bind_variable(pat, value, func);
                None
            }
            StmtKind::Assign(lhs, rhs) => match &lhs.kind {
                ExprKind::Variable(_) => {
                    let value = self.lower_expr(rhs, func)?;
                    let node = self.mir_context.resolution_map[&lhs.id].clone();
                    if let Some(variable) = func.variables[&node] {
                        func.builder.def_var(variable, value.unwrap());
                    }
                    None
                }
                _ => unimplemented!("{:#?}", lhs.kind),
            },
            StmtKind::Return(expr) => {
                let value = match expr {
                    Some(expr) => self.lower_expr(expr, func)?,
                    None => None,
                };
                func.builder.ins().return_(value.as_slice());
                return ControlFlow::Break(());
            }
            StmtKind::Break => {
                let (_, exit_block) = func.loop_blocks.last().unwrap();
                func.builder.ins().jump(*exit_block, &[]);
                return ControlFlow::Break(());
            }
            StmtKind::Continue => {
                let (condition_block, _) = func.loop_blocks.last().unwrap();
                func.builder.ins().jump(*condition_block, &[]);
                return ControlFlow::Break(());
            }
            StmtKind::WhileLoop(cond, statements) => {
                let condition_block = func.builder.create_block();
                let body_block = func.builder.create_block();
                let exit_block = func.builder.create_block();
                func.builder.ins().jump(condition_block, &[]);

                func.builder.switch_to_block(condition_block);
                let cond = match self.lower_expr(cond, func) {
                    ControlFlow::Continue(value) => value.unwrap(),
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
                func.loop_blocks.push((condition_block, exit_block));
                let body_result = self.lower_stmts(statements, func);
                func.loop_blocks.pop();
                if body_result.is_continue() {
                    func.builder.ins().jump(condition_block, &[]);
                }
                // The loop back edge must exist before sealing the condition block.
                func.builder.seal_block(condition_block);

                func.builder.switch_to_block(exit_block);
                func.builder.seal_block(exit_block);
                None
            }
        };
        ControlFlow::Continue(value)
    }
}
