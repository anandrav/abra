use crate::ast::{AssignOperator, AstNode, BinaryOperator, Expr, ExprKind, FileAst, FuncDecl, FuncDef, InterfaceDef, ItemKind, Location, NodeId, Pat, PatKind, PatStructFields, PatVariantData, Stmt, StmtKind};
use crate::intrinsic::IntrinsicOperation;
use crate::mir;
use crate::mir::MirContext;
use crate::parse::PrefixOp;
use crate::statics::typecheck::{Monotype, Nominal, SolvedType};
use crate::statics::{Declaration, FuncResolutionKind, PolytypeDeclaration, StaticsContext, Type};
use crate::translate_helpers::*;
use crate::variable_analysis::analyze_function;
use std::mem::take;
use std::path::PathBuf;
use std::rc::Rc;
use utils::id_set::IdSet;
use crate::assembly::Instr;
// TODO: weird to import from bytecode translation stuff, so clean up by putting in a common file later?

pub(crate) struct Translator {
    statics: StaticsContext,
    file_asts: Vec<Rc<FileAst>>,
}

#[derive(Default)]
pub(crate) struct TranslatorState {
    func_ids: IdSet<FuncDesc>, // associate each function description with a unique id

    func_queue: Vec<FuncDesc>,

    mir_context: MirContext, // building this to be used by later stage of compiler
    in_function: bool,
}

#[derive(Debug, Clone, PartialOrd, Ord, PartialEq, Eq, Hash)]
struct FuncDesc {
    kind: FuncKind,
    overloaded_signature: Option<Type>,
}

#[derive(Debug, Clone, PartialOrd, Ord, PartialEq, Eq, Hash)]
enum FuncKind {
    NamedFunc(Rc<FuncDef>),
    Lambda {
        expr: Rc<Expr>,
        captures: Vec<Capture>,
    },
    FunctionValue(AstNode),
    ForeignFunctionWrapper { func_decl: Rc<FuncDecl>, libname: PathBuf, symbol: String },
}

#[derive(Debug, Clone, PartialOrd, Ord, PartialEq, Eq, Hash)]
struct Capture {
    node: AstNode,
    ty: Type,
}

impl FuncDesc {
    fn unqualified_name(&self) -> String {
        match &self.kind {
            FuncKind::NamedFunc(f) => f.name.v.clone(),
            FuncKind::Lambda { .. } => "lambda".to_owned(),
            FuncKind::FunctionValue(_) => "function_value".to_owned(),
        }
    }

    fn fully_qualified_name(&self, ctx: &StaticsContext) -> String {
        match &self.kind {
            FuncKind::NamedFunc(f) => ctx.fully_qualified_names[&f.name.id].clone(),
            FuncKind::Lambda { expr, .. } => format!("lambda_{}", expr.id),
            FuncKind::FunctionValue(source) => format!("function_value_{}", source.id()),
        }
    }
}

impl Translator {
    pub(crate) fn new(statics: StaticsContext, file_asts: Vec<Rc<FileAst>>) -> Self {
        Self { statics, file_asts }
    }

    pub(crate) fn translate(&self) -> (mir::Program, MirContext) {
        let st = &mut TranslatorState::default();
        let mono = MonomorphEnv::empty();
        let mut funcs = vec![];

        // main function
        let main = if let Some(main_ast) = self.file_asts.first() {
            let mut stmts = vec![];
            for item in main_ast.items.iter() {
                match &*item.kind {
                    ItemKind::FuncDecl(_)
                    | ItemKind::FuncDef(_)
                    | ItemKind::TypeDef(_)
                    | ItemKind::InterfaceDef(_)
                    | ItemKind::InterfaceImpl(_)
                    | ItemKind::Extension(_)
                    | ItemKind::Import(_, _) => {}
                    ItemKind::Stmt(stmt) => stmts.push(self.translate_stmt(stmt, st, &mono)),
                }
            }
            let body = mir::Expr {
                kind: mir::ExprKind::Block(stmts),
                span: main_ast.loc.clone(),
                id: NodeId::new(),
            };
            mir::Function {
                params: vec![],
                captures: None,
                body,
                ret_ty: Monotype::Void,
                fully_qualified_name: "abra_main".to_string(),
            }
        } else {
            unreachable!("program has no main file")
        };

        st.in_function = true;
        while !st.func_queue.is_empty() {
            // Generate mir for function bodies
            for desc in take(&mut st.func_queue) {
                let func_mir = self.translate_func(&desc, st);

                let id = st.func_ids.get_id(&desc);
                assert_eq!(id as usize, funcs.len());
                funcs.push(func_mir);
            }
        }

        let mir_context = take(&mut st.mir_context);
        (mir::Program { main, funcs }, mir_context)
    }

    fn get_ty(&self, mono: &MonomorphEnv, node: AstNode) -> Option<Type> {
        self.statics.solution_of_node(node).map(|t| t.subst(mono))
    }

    fn forward_name_resolution(&self, ast_id: NodeId, mir_id: NodeId, st: &mut TranslatorState) {
        if let Some(Declaration::Var(node)) = self.statics.resolution_map.get(&ast_id) {
            st.mir_context.resolution_map.insert(mir_id, node.clone());
        } else {
            panic!("no resolution")
        }
    }

    fn translate_func(&self, desc: &FuncDesc, st: &mut TranslatorState) -> mir::Function {
        let fully_qualified_name = format!(
            "{}__{}",
            desc.fully_qualified_name(&self.statics),
            st.func_ids.get_id(desc)
        );
        if let FuncKind::FunctionValue(source) = &desc.kind {
            let signature = desc.overloaded_signature.as_ref().unwrap();
            let Type::Function(arg_tys, ret_ty) = signature else { unreachable!() };
            let mut params = Vec::new();
            let mut args = Vec::new();
            for ty in arg_tys {
                let ty = ty.monotype().unwrap();
                let (pat, value) = temporary_binding("argument", ty.clone(), source.location(), st);
                params.push(mir::Parameter { pat, ty });
                args.push(value);
            }
            return mir::Function {
                params,
                captures: Some(Vec::new()),
                body: mir::Expr {
                    kind: self.translate_func_call(
                        &self.statics.resolution_map[&source.id()],
                        args,
                        signature.clone(),
                        st,
                    ),
                    span: source.location().clone(),
                    id: NodeId::new(),
                },
                ret_ty: ret_ty.monotype().unwrap(),
                fully_qualified_name,
            };
        }
        if let FuncKind::ForeignFunctionWrapper {func_decl, libname, symbol } = &desc.kind {
            // TODO: what do I do here? Need to generate stub or something? Need to call into the library?
        }
        let mono = MonomorphEnv::empty();
        let (args, body, source, captures) = match &desc.kind {
            FuncKind::NamedFunc(def) => (&def.args, &def.body, def.name.node(), None),
            FuncKind::Lambda { expr, captures } => {
                let ExprKind::AnonymousFunction(args, _, body) = &*expr.kind else {
                    unreachable!()
                };
                for capture in captures {
                    mono.update(
                        &self.statics.solution_of_node(capture.node.clone()).unwrap(),
                        &capture.ty,
                    );
                }
                (args, body, expr.node(), Some(captures))
            }
            FuncKind::FunctionValue(_) => unreachable!(),
            FuncKind::ForeignFunctionWrapper {..} => unreachable!(),
        };
        let signature = self.statics.solution_of_node(source).unwrap();
        if let Some(overloaded_signature) = &desc.overloaded_signature {
            mono.update(&signature, overloaded_signature);
        }
        let SolvedType::Function(arg_tys, ret_ty) = signature else { unreachable!() };
        let params = args
            .iter()
            .zip(arg_tys)
            .map(|(arg, ty)| {
                parameter(
                    &arg.name.v,
                    arg.name.node(),
                    ty.subst(&mono).monotype().unwrap(),
                    st,
                )
            })
            .collect();
        let captures = captures.map(|captures| {
            captures
                .iter()
                .map(|capture| {
                    parameter(
                        "capture",
                        capture.node.clone(),
                        capture.ty.monotype().unwrap(),
                        st,
                    )
                })
                .collect()
        });
        mir::Function {
            params,
            captures,
            body: self.translate_expr(body, st, &mono),
            ret_ty: ret_ty.subst(&mono).monotype().unwrap(),
            fully_qualified_name,
        }
    }

    fn translate_stmt(
        &self,
        stmt: &Rc<Stmt>,
        st: &mut TranslatorState,
        mono: &MonomorphEnv,
    ) -> mir::Stmt {
        let kind = match &*stmt.kind {
            StmtKind::Let(_, pat, expr) => {
                let pat = self.translate_pat(&pat.0, st, mono);
                let expr = self.translate_expr(expr, st, mono);
                mir::StmtKind::Let(pat, expr.into())
            }
            StmtKind::Assign(lhs, AssignOperator::Equal, rhs) => mir::StmtKind::Assign(
                self.translate_expr(lhs, st, mono).into(),
                self.translate_expr(rhs, st, mono).into(),
            ),
            StmtKind::Assign(lhs, op, rhs) => {
                let declaration = match op {
                    AssignOperator::PlusEq => self
                        .statics
                        .root_namespace
                        .get_declaration("prelude.Num.add"),
                    AssignOperator::MinusEq => self
                        .statics
                        .root_namespace
                        .get_declaration("prelude.Num.subtract"),
                    AssignOperator::StarEq => self
                        .statics
                        .root_namespace
                        .get_declaration("prelude.Num.multiply"),
                    AssignOperator::SlashEq => self
                        .statics
                        .root_namespace
                        .get_declaration("prelude.Num.divide"),
                    AssignOperator::ModEq => Declaration::Intrinsic(IntrinsicOperation::Modulo),
                    AssignOperator::Equal => unreachable!(),
                };
                let ty = self.get_ty(mono, lhs.node()).unwrap();
                let kind = self.translate_func_call(
                    &declaration,
                    vec![
                        self.translate_expr(lhs, st, mono),
                        self.translate_expr(rhs, st, mono),
                    ],
                    Type::Function(vec![ty.clone(), ty.clone()], ty.into()),
                    st,
                );
                let value = mir::Expr {
                    kind,
                    span: stmt.loc.clone(),
                    id: NodeId::new(),
                };
                mir::StmtKind::Assign(self.translate_expr(lhs, st, mono).into(), value.into())
            }
            StmtKind::Expr(expr) => mir::StmtKind::Expr(self.translate_expr(expr, st, mono).into()),
            StmtKind::Continue => mir::StmtKind::Continue,
            StmtKind::Break => mir::StmtKind::Break,
            StmtKind::Return(expr) => mir::StmtKind::Return(if st.in_function {
                expr.as_ref()
                    .map(|expr| self.translate_expr(expr, st, mono).into())
            } else {
                None
            }),

            StmtKind::WhileLoop(cond, statements) => mir::StmtKind::WhileLoop(
                self.translate_expr(cond, st, mono).into(),
                statements
                    .iter()
                    .map(|stmt| self.translate_stmt(stmt, st, mono))
                    .collect(),
            ),
            StmtKind::ForLoop(pat, iterable, statements) => {
                let iterable = self.translate_expr(iterable, st, mono);
                let make_iterator = self.translate_func_call(
                    &self
                        .statics
                        .root_namespace
                        .get_declaration("prelude.Iterable.make_iterator"),
                    vec![iterable],
                    self.statics.for_loop_make_iterator_types[&stmt.id].subst(mono),
                    st,
                );
                let next_func = self.interface_method_id(
                    &self.statics.get_iface_decl("prelude.Iterator"),
                    0,
                    self.statics.for_loop_next_types[&stmt.id].subst(mono),
                    st,
                );
                mir::StmtKind::ForLoop {
                    pat: self.translate_pat(pat, st, mono),
                    iterator_init: Box::new(mir::Expr {
                        kind: make_iterator,
                        span: stmt.loc.clone(),
                        id: NodeId::new(),
                    }),
                    next_func,
                    body: statements
                        .iter()
                        .map(|stmt| self.translate_stmt(stmt, st, mono))
                        .collect(),
                }
            }
        };

        mir::Stmt {
            kind,
            span: stmt.loc.clone(),
        }
    }

    fn translate_expr(
        &self,
        expr: &Rc<Expr>,
        st: &mut TranslatorState,
        mono: &MonomorphEnv,
    ) -> mir::Expr {
        let id = NodeId::new();

        let kind = match &*expr.kind {
            ExprKind::Variable(_s) => match &self.statics.resolution_map[&expr.id] {
                Declaration::Var(_) => {
                    self.forward_name_resolution(expr.id, id, st);
                    mir::ExprKind::Variable
                }
                Declaration::EnumVariant { variant, .. }
                    if !matches!(self.get_ty(mono, expr.node()), Some(Type::Function(..))) =>
                {
                    mir::ExprKind::EnumVariant {
                        tag: *variant,
                        fields: Vec::new(),
                    }
                }
                _ => self.function_value(expr.node(), self.get_ty(mono, expr.node()).unwrap(), st),
            },
            ExprKind::Nil => mir::ExprKind::Nil,
            ExprKind::Int(n) => mir::ExprKind::Int(*n),
            ExprKind::Float(f) => mir::ExprKind::Float(f.clone()),
            ExprKind::Bool(b) => mir::ExprKind::Bool(*b),
            ExprKind::Str(s) => mir::ExprKind::String(s.clone()),
            ExprKind::Array(elements) => {
                let Type::Nominal(Nominal::Array, args) = self.get_ty(mono, expr.node()).unwrap()
                else {
                    unreachable!()
                };
                mir::ExprKind::Array {
                    elements: elements
                        .iter()
                        .map(|element| self.translate_expr(element, st, mono))
                        .collect(),
                    element_ty: args[0].monotype().unwrap(),
                }
            }
            ExprKind::AnonymousFunction(args, _, body) => {
                let captures = analyze_function(args, body, &self.statics).captures;
                let func_id = queue_function(
                    FuncDesc {
                        kind: FuncKind::Lambda {
                            expr: expr.clone(),
                            captures: captures
                                .iter()
                                .map(|node| Capture {
                                    ty: self.get_ty(mono, node.clone()).unwrap(),
                                    node: node.clone(),
                                })
                                .collect(),
                        },
                        overloaded_signature: Some(self.get_ty(mono, expr.node()).unwrap()),
                    },
                    st,
                );
                mir::ExprKind::Closure { func_id, captures }
            }
            ExprKind::IfElse(cond, tbranch, ebranch) => mir::ExprKind::IfElse(
                self.translate_expr(cond, st, mono).into(),
                self.translate_stmt(tbranch, st, mono).into(),
                ebranch
                    .as_ref()
                    .map(|branch| self.translate_stmt(branch, st, mono).into()),
            ),
            ExprKind::Match(value, arms) => mir::ExprKind::Match(
                self.translate_expr(value, st, mono).into(),
                arms.iter()
                    .map(|arm| mir::MatchArm {
                        pat: self.translate_pat(&arm.pat, st, mono),
                        body: self.translate_stmt(&arm.stmt, st, mono),
                    })
                    .collect(),
            ),
            ExprKind::Block(stmts) => mir::ExprKind::Block(
                stmts
                    .iter()
                    .map(|s| self.translate_stmt(s, st, mono))
                    .collect(),
            ),
            ExprKind::BinOp(left, op, right) => match op {
                BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Pow
                | BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::LessThan
                | BinaryOperator::LessThanOrEqual
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterThanOrEqual
                | BinaryOperator::Format => {
                    let function_name = match op {
                        BinaryOperator::Add => "prelude.Num.add",
                        BinaryOperator::Subtract => "prelude.Num.subtract",
                        BinaryOperator::Multiply => "prelude.Num.multiply",
                        BinaryOperator::Divide => "prelude.Num.divide",
                        BinaryOperator::Pow => "prelude.Num.power",
                        BinaryOperator::Equal | BinaryOperator::NotEqual => "prelude.Equal.equal",
                        BinaryOperator::LessThan => "prelude.Ord.less_than",
                        BinaryOperator::LessThanOrEqual => "prelude.Ord.less_than_or_equal",
                        BinaryOperator::GreaterThan => "prelude.Ord.greater_than",
                        BinaryOperator::GreaterThanOrEqual => "prelude.Ord.greater_than_or_equal",
                        BinaryOperator::Format => "prelude.format_append",
                        _ => unreachable!(),
                    };
                    let declaration = self.statics.root_namespace.get_declaration(function_name);
                    let signature = Type::Function(
                        vec![
                            self.get_ty(mono, left.node()).unwrap(),
                            self.get_ty(mono, right.node()).unwrap(),
                        ],
                        self.get_ty(mono, expr.node()).unwrap().into(),
                    );
                    let call = self.translate_func_call(
                        &declaration,
                        vec![
                            self.translate_expr(left, st, mono),
                            self.translate_expr(right, st, mono),
                        ],
                        signature,
                        st,
                    );
                    if *op == BinaryOperator::NotEqual {
                        mir::ExprKind::Unop(
                            PrefixOp::Not,
                            mir::Expr {
                                kind: call,
                                span: expr.loc.clone(),
                                id: NodeId::new(),
                            }
                            .into(),
                        )
                    } else {
                        call
                    }
                }
                BinaryOperator::Mod => mir::ExprKind::Intrinsic(
                    IntrinsicOperation::Modulo,
                    vec![
                        self.translate_expr(left, st, mono),
                        self.translate_expr(right, st, mono),
                    ],
                    Monotype::Int,
                ),
                BinaryOperator::And | BinaryOperator::Or => {
                    let left = self.translate_expr(left, st, mono);
                    let right = mir::Stmt {
                        kind: mir::StmtKind::Expr(self.translate_expr(right, st, mono).into()),
                        span: right.loc.clone(),
                    };
                    let short_circuit = mir::Stmt {
                        kind: mir::StmtKind::Expr(
                            mir::Expr {
                                kind: mir::ExprKind::Bool(*op == BinaryOperator::Or),
                                span: expr.loc.clone(),
                                id: NodeId::new(),
                            }
                            .into(),
                        ),
                        span: expr.loc.clone(),
                    };
                    let (then_branch, else_branch) = match op {
                        BinaryOperator::And => (right, short_circuit),
                        BinaryOperator::Or => (short_circuit, right),
                        _ => unreachable!(),
                    };
                    mir::ExprKind::IfElse(left.into(), then_branch.into(), Some(else_branch.into()))
                }
            },
            ExprKind::Unop(op, right) => {
                mir::ExprKind::Unop(op.clone(), self.translate_expr(right, st, mono).into())
            }
            ExprKind::FuncCall(func, args) => {
                let direct = match &*func.kind {
                    ExprKind::Variable(_) => {
                        let decl = &self.statics.resolution_map[&func.id];
                        if matches!(decl, Declaration::Var(_)) {
                            None
                        } else {
                            Some((decl, func.node(), None))
                        }
                    }
                    ExprKind::MemberAccess(receiver, name) => {
                        let receiver = if self.get_ty(mono, receiver.node()).is_some() {
                            Some(receiver)
                        } else {
                            None
                        };
                        let decl = &self.statics.resolution_map[&name.id];
                        if matches!(decl, Declaration::StructField { .. }) {
                            None
                        } else {
                            Some((decl, name.node(), receiver))
                        }
                    }
                    ExprKind::MemberAccessLeadingDot(name) => {
                        Some((&self.statics.resolution_map[&name.id], name.node(), None))
                    }
                    _ => None,
                };
                let mut translated_args = Vec::new();
                if let Some((_, _, Some(receiver))) = &direct {
                    translated_args.push(self.translate_expr(receiver, st, mono));
                }
                for arg in self.statics.reordered_args(&expr.id, args) {
                    translated_args.push(self.translate_expr(&arg, st, mono));
                }
                if let Some((decl, func_node, _)) = direct {
                    let signature = self.get_ty(mono, func_node).unwrap();
                    self.translate_func_call(decl, translated_args, signature, st)
                } else {
                    mir::ExprKind::IndirectCall {
                        callee: self.translate_expr(func, st, mono).into(),
                        args: translated_args,
                        signature: self.get_ty(mono, func.node()).unwrap().monotype().unwrap(),
                    }
                }
            }
            ExprKind::Tuple(elems) => mir::ExprKind::Tuple(
                elems
                    .iter()
                    .map(|elem| self.translate_expr(elem, st, mono))
                    .collect(),
            ),
            ExprKind::MemberAccess(receiver, name) => {
                match &self.statics.resolution_map[&name.id] {
                    Declaration::EnumVariant { variant, .. }
                        if !matches!(self.get_ty(mono, expr.node()), Some(Type::Function(..))) =>
                    {
                        mir::ExprKind::EnumVariant {
                            tag: *variant,
                            fields: Vec::new(),
                        }
                    }
                    Declaration::StructField { field, .. } => {
                        let receiver_ty = self.get_ty(mono, receiver.node()).unwrap();
                        mir::ExprKind::FieldAccess {
                            receiver: self.translate_expr(receiver, st, mono).into(),
                            field_index: *field,
                            field_types: self.struct_field_types(&receiver_ty),
                        }
                    }
                    _ => self.function_value(
                        name.node(),
                        self.get_ty(mono, expr.node()).unwrap(),
                        st,
                    ),
                }
            }
            ExprKind::MemberAccessLeadingDot(name) => {
                let Declaration::EnumVariant { variant, .. } =
                    &self.statics.resolution_map[&name.id]
                else {
                    unreachable!()
                };
                mir::ExprKind::EnumVariant {
                    tag: *variant,
                    fields: Vec::new(),
                }
            }
            ExprKind::IndexAccess(array, index) => {
                let ty = self.get_ty(mono, array.node()).unwrap();
                let Type::Nominal(Nominal::Array, args) = ty else {
                    unimplemented!("native indexing for {ty:?}")
                };
                mir::ExprKind::IndexAccess {
                    array: self.translate_expr(array, st, mono).into(),
                    index: self.translate_expr(index, st, mono).into(),
                    element_ty: args[0].monotype().unwrap(),
                }
            }
            ExprKind::Unwrap(inner) => {
                let signature = Type::Function(
                    vec![self.get_ty(mono, inner.node()).unwrap()],
                    self.get_ty(mono, expr.node()).unwrap().into(),
                );
                let id = self.interface_method_id(
                    &self.statics.get_iface_decl("prelude.Unwrap"),
                    0,
                    signature,
                    st,
                );
                mir::ExprKind::FuncCall(id, vec![self.translate_expr(inner, st, mono)])
            }
            ExprKind::Try(inner) => {
                let iface = self.statics.get_iface_decl("prelude.Try");
                let branch_signature =
                    self.statics.tried_expr_fn_branch_types[&inner.id].subst(mono);
                let residual_signature =
                    self.statics.tried_expr_fn_from_residual_types[&inner.id].subst(mono);
                let Type::Function(_, branch_ty) = &branch_signature else { unreachable!() };
                let Type::Nominal(_, args) = &**branch_ty else { unreachable!() };
                let branch_ty = branch_ty.monotype().unwrap();
                let (residual_pat, residual) =
                    temporary_binding("try_residual", args[0].monotype().unwrap(), &expr.loc, st);
                let (output_pat, output) =
                    temporary_binding("try_output", args[1].monotype().unwrap(), &expr.loc, st);
                let branch_id = self.interface_method_id(&iface, 0, branch_signature, st);
                let residual_id = self.interface_method_id(&iface, 1, residual_signature, st);
                let branch = mir::Expr {
                    kind: mir::ExprKind::FuncCall(
                        branch_id,
                        vec![self.translate_expr(inner, st, mono)],
                    ),
                    span: expr.loc.clone(),
                    id: NodeId::new(),
                };
                let failure = mir::StmtKind::Return(Some(Box::new(mir::Expr {
                    kind: mir::ExprKind::FuncCall(residual_id, vec![residual]),
                    span: expr.loc.clone(),
                    id: NodeId::new(),
                })));
                let success = mir::StmtKind::Expr(output.into());
                let arms = [(0, residual_pat, failure), (1, output_pat, success)]
                    .into_iter()
                    .map(|(tag, pat, kind)| mir::MatchArm {
                        pat: mir::Pat {
                            kind: mir::PatKind::Variant {
                                tag,
                                fields: vec![pat],
                            },
                            ty: branch_ty.clone(),
                            span: expr.loc.clone(),
                            id: NodeId::new(),
                        },
                        body: mir::Stmt {
                            kind,
                            span: expr.loc.clone(),
                        },
                    })
                    .collect();
                mir::ExprKind::Match(branch.into(), arms)
            }
            ExprKind::TaskBlock(_) => unimplemented!(),
        };

        mir::Expr {
            kind,
            span: expr.loc.clone(),
            id,
        }
    }

    fn translate_func_call(
        &self,
        decl: &Declaration,
        args: Vec<mir::Expr>,
        signature: Type,
        st: &mut TranslatorState,
    ) -> mir::ExprKind {
        match decl {
            Declaration::Struct(_) => mir::ExprKind::Struct(args),
            Declaration::EnumVariant { variant, .. } => mir::ExprKind::EnumVariant {
                tag: *variant,
                fields: args,
            },
            Declaration::FreeFunction(FuncResolutionKind::Ordinary(f))
            | Declaration::MemberFunction(f) => {
                let id = self.function_id(f, signature, st);
                mir::ExprKind::FuncCall(id, args)
            }
            Declaration::FreeFunction(FuncResolutionKind::_Foreign{decl, libname, symbol}) => {
                let desc = FuncDesc {
                    kind: FuncKind::ForeignFunctionWrapper {
                        func_decl: decl.clone(),
                        libname: libname.clone(),
                        symbol: symbol.clone(),
                    },
                    overloaded_signature: None,
                };

                let id = queue_function(desc, st);
                mir::ExprKind::FuncCall(id, args)
            }
            Declaration::InterfaceMethod {
                iface,
                method_index,
            } => {
                let id = self.interface_method_id(iface, *method_index, signature, st);
                mir::ExprKind::FuncCall(id, args)
            }
            Declaration::Intrinsic(op) => {
                let Type::Function(_, result) = signature else { unreachable!() };
                mir::ExprKind::Intrinsic(*op, args, result.monotype().unwrap())
            }
            _ => unimplemented!("{:#?}", &decl),
        }
    }

    fn interface_method_id(
        &self,
        iface: &Rc<InterfaceDef>,
        method_index: usize,
        signature: Type,
        st: &mut TranslatorState,
    ) -> u32 {
        let method_signature = self
            .statics
            .solution_of_node(iface.methods[method_index].name.node())
            .unwrap();
        let interface_types = MonomorphEnv::empty();
        interface_types.update(&method_signature, &signature);
        let impl_ty = interface_types
            .lookup(&PolytypeDeclaration::InterfaceSelf(iface.clone()))
            .unwrap();
        let implementation = self
            .statics
            .get_iface_impl_for_type(&impl_ty.key(), iface)
            .unwrap();
        self.function_id(&implementation.methods[method_index], signature, st)
    }

    fn struct_field_types(&self, ty: &Type) -> Vec<Monotype> {
        let Type::Nominal(Nominal::Struct(def), args) = ty else {
            unreachable!("expected struct type: {ty:?}")
        };
        let mono = MonomorphEnv::empty();
        for (param, arg) in def.ty_args.iter().zip(args) {
            let Declaration::Polytype(decl) = &self.statics.resolution_map[&param.name.id] else {
                unreachable!()
            };
            mono.extend(decl.clone(), arg.clone());
        }
        def.fields
            .iter()
            .map(|field| {
                field
                    .ty
                    .to_solved_type(&self.statics)
                    .unwrap()
                    .subst(&mono)
                    .monotype()
                    .unwrap()
            })
            .collect()
    }

    fn function_id(&self, f: &Rc<FuncDef>, signature: Type, st: &mut TranslatorState) -> u32 {
        let func_ty = self.statics.solution_of_node(f.name.node()).unwrap();
        let overload_ty = if !func_ty.is_overloaded() {
            None
        } else {
            Some(signature)
        };

        let desc = FuncDesc {
            kind: FuncKind::NamedFunc(f.clone()),
            overloaded_signature: overload_ty,
        };
        queue_function(desc, st)
    }

    fn function_value(
        &self,
        source: AstNode,
        signature: Type,
        st: &mut TranslatorState,
    ) -> mir::ExprKind {
        let func_id = queue_function(
            FuncDesc {
                kind: FuncKind::FunctionValue(source),
                overloaded_signature: Some(signature),
            },
            st,
        );
        mir::ExprKind::Closure {
            func_id,
            captures: Vec::new(),
        }
    }

    fn translate_pat(
        &self,
        pat: &Rc<Pat>,
        st: &mut TranslatorState,
        mono: &MonomorphEnv,
    ) -> mir::Pat {
        let id = NodeId::new();

        let kind = match &*pat.kind {
            PatKind::Wildcard => mir::PatKind::Wildcard,
            PatKind::Binding(_) => {
                self.forward_name_resolution(pat.id, id, st);
                mir::PatKind::Binding
            }
            PatKind::Variant(_, name, data) => {
                let Declaration::EnumVariant { e, variant } =
                    &self.statics.resolution_map[&name.id]
                else {
                    unreachable!()
                };
                let fields = match data {
                    None => Vec::new(),
                    Some(PatVariantData::Positional(inner)) => {
                        if e.variants[*variant].fields.len() == 1 {
                            vec![inner.clone()]
                        } else {
                            let PatKind::Tuple(fields) = &*inner.kind else { unreachable!() };
                            fields.clone()
                        }
                    }
                    Some(PatVariantData::Named(fields)) => e.variants[*variant]
                        .fields
                        .iter()
                        .map(|field| {
                            fields
                                .iter()
                                .find(|(name, _)| {
                                    Some(&name.v) == field.name.as_ref().map(|n| &n.v)
                                })
                                .unwrap()
                                .1
                                .clone()
                        })
                        .collect(),
                };
                mir::PatKind::Variant {
                    tag: *variant,
                    fields: fields
                        .iter()
                        .map(|field| self.translate_pat(field, st, mono))
                        .collect(),
                }
            }
            PatKind::Void => mir::PatKind::Void,
            PatKind::Int(n) => mir::PatKind::Int(*n),
            PatKind::Float(f) => mir::PatKind::Float(f.clone()),
            PatKind::Bool(b) => mir::PatKind::Bool(*b),
            PatKind::Str(s) => mir::PatKind::Str(s.clone()),
            PatKind::Tuple(elems) => mir::PatKind::Tuple(
                elems
                    .iter()
                    .map(|p| self.translate_pat(p, st, mono))
                    .collect(),
            ),
            PatKind::Struct(name, fields) => {
                let fields = match fields {
                    PatStructFields::Positional(fields) => fields.clone(),
                    PatStructFields::Named(fields) => {
                        let Declaration::Struct(def) = &self.statics.resolution_map[&name.id]
                        else {
                            unreachable!()
                        };
                        def.fields
                            .iter()
                            .map(|field| {
                                fields
                                    .iter()
                                    .find(|(name, _)| name.v == field.name.v)
                                    .unwrap()
                                    .1
                                    .clone()
                            })
                            .collect()
                    }
                };
                mir::PatKind::Struct(
                    fields
                        .iter()
                        .map(|field| self.translate_pat(field, st, mono))
                        .collect(),
                )
            }
            PatKind::Or(left, right) => mir::PatKind::Or(
                self.translate_pat(left, st, mono).into(),
                self.translate_pat(right, st, mono).into(),
            ),
        };

        mir::Pat {
            kind,
            ty: self.get_ty(mono, pat.node()).unwrap().monotype().unwrap(),
            span: pat.loc.clone(),
            id,
        }
    }
}

fn queue_function(desc: FuncDesc, st: &mut TranslatorState) -> u32 {
    if let Some(id) = st.func_ids.try_get_id(&desc) {
        return id;
    }
    let id = st.func_ids.insert(desc.clone());
    st.func_queue.push(desc);
    id
}

fn parameter(_name: &str, node: AstNode, ty: Monotype, st: &mut TranslatorState) -> mir::Parameter {
    let id = NodeId::new();
    let span = node.location().clone();
    st.mir_context.resolution_map.insert(id, node);
    mir::Parameter {
        pat: mir::Pat {
            kind: mir::PatKind::Binding,
            ty: ty.clone(),
            span,
            id,
        },
        ty,
    }
}

fn temporary_binding(
    name: &str,
    ty: Monotype,
    span: &Location,
    st: &mut TranslatorState,
) -> (mir::Pat, mir::Expr) {
    // MIR variable lookup still uses AST nodes as binding identities.
    let source = Rc::new(Pat {
        kind: PatKind::Binding(name.to_owned()).into(),
        loc: span.clone(),
        id: NodeId::new(),
    });
    let pat_id = NodeId::new();
    let expr_id = NodeId::new();
    st.mir_context.resolution_map.insert(pat_id, source.node());
    st.mir_context.resolution_map.insert(expr_id, source.node());
    (
        mir::Pat {
            kind: mir::PatKind::Binding,
            ty,
            span: span.clone(),
            id: pat_id,
        },
        mir::Expr {
            kind: mir::ExprKind::Variable,
            span: span.clone(),
            id: expr_id,
        },
    )
}
