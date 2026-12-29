/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */
use crate::ast::{AstNode, Location, NodeId};
use crate::intrinsic::IntrinsicOperation;
use crate::parse::PrefixOp;
use crate::statics::typecheck::Monotype;
#[cfg(feature = "ffi")]
use crate::translate_ast_to_bytecode::FfiLib;
use crate::vm::AbraInt;
use utils::hash::HashMap;

pub(crate) struct Program {
    pub(crate) main: Function,
    // Function IDs are indices into this vector.
    pub(crate) funcs: Vec<Function>,
}

#[derive(Default)]
pub(crate) struct MirContext {
    pub(crate) resolution_map: HashMap<NodeId, AstNode>,
    #[cfg(feature = "ffi")]
    pub(crate) ffi_libs: Vec<FfiLib>,
}

impl MirContext {
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

pub(crate) struct Function {
    pub(crate) params: Vec<Parameter>,
    // Closure entries receive their object before the explicit arguments.
    pub(crate) captures: Option<Vec<Parameter>>,
    pub(crate) body: Expr,
    pub(crate) ret_ty: Monotype,
    pub(crate) fully_qualified_name: String,
}

pub(crate) struct Parameter {
    pub(crate) pat: Pat,
    pub(crate) ty: Monotype,
}

#[derive(Debug)]
pub(crate) struct Expr {
    pub(crate) kind: ExprKind,
    pub(crate) span: Location,
    pub(crate) id: NodeId,
}

#[derive(Debug)]
pub(crate) enum ExprKind {
    Nil,
    Variable,
    Int(i64),
    Float(String),
    Bool(bool),
    String(String),
    Array {
        elements: Vec<Expr>,
        element_ty: Monotype,
    },
    Block(Vec<Stmt>),
    IfElse(Box<Expr>, Box<Stmt>, Option<Box<Stmt>>),
    Match(Box<Expr>, Vec<MatchArm>),
    Unop(PrefixOp, Box<Expr>),
    FuncCall(u32 /*function id */, Vec<Expr>),
    #[cfg(feature = "ffi")]
    ForeignCall {
        lib_id: u32,
        symbol_id: u32,
        args: Vec<Expr>,
        signature: Monotype,
    },
    Closure {
        func_id: u32,
        captures: Vec<AstNode>,
    },
    IndirectCall {
        callee: Box<Expr>,
        args: Vec<Expr>,
        signature: Monotype,
    },
    Intrinsic(IntrinsicOperation, Vec<Expr>, Monotype),
    Tuple(Vec<Expr>),
    Struct(Vec<Expr>),
    EnumVariant {
        tag: usize,
        fields: Vec<Expr>,
    },
    FieldAccess {
        receiver: Box<Expr>,
        field_index: usize,
        field_types: Vec<Monotype>,
    },
    // MemberAccessLeadingDot
    IndexAccess {
        array: Box<Expr>,
        index: Box<Expr>,
        element_ty: Monotype,
    },
    // TaskBlock
}

/*
    AnonymousFunction(Vec<ArgMaybeAnnotated>, Option<Rc<Type>>, Rc<Expr>),
    IfElse(Rc<Expr>, Rc<Stmt>, Option<Rc<Stmt>>),
    Match(Rc<Expr>, Vec<Rc<MatchArm>>),
    Block(Vec<Rc<Stmt>>),
    BinOp(Rc<Expr>, BinaryOperator, Rc<Expr>),
    Unop(PrefixOp, Rc<Expr>),
    FuncCall(Rc<Expr>, Vec<FuncCallArg>),
    Tuple(Vec<Rc<Expr>>),
    MemberAccess(Rc<Expr>, Rc<Identifier>),
    MemberAccessLeadingDot(Rc<Identifier>),
    IndexAccess(Rc<Expr>, Rc<Expr>),
    Unwrap(Rc<Expr>),
    Try(Rc<Expr>),
    TaskBlock(Rc<Expr>),
*/
#[derive(Debug)]
pub(crate) struct Stmt {
    pub(crate) kind: StmtKind,
    pub(crate) span: Location,
}

#[derive(Debug)]
pub(crate) struct MatchArm {
    pub(crate) pat: Pat,
    pub(crate) body: Stmt,
}

#[derive(Debug)]
pub(crate) enum StmtKind {
    Let(Pat, Box<Expr>),
    Assign(Box<Expr>, Box<Expr>),
    Expr(Box<Expr>),
    Continue,
    Break,
    Return(Option<Box<Expr>>),
    WhileLoop(Box<Expr>, Vec<Stmt>),
    ForLoop {
        pat: Pat,
        iterator_init: Box<Expr>,
        next_func: u32,
        body: Vec<Stmt>,
    },
}

#[derive(Debug)]
pub(crate) struct Pat {
    pub(crate) kind: PatKind,
    pub(crate) ty: Monotype,
    pub(crate) span: Location,
    pub(crate) id: NodeId,
}

#[derive(Debug)]
pub(crate) enum PatKind {
    Wildcard,
    Binding,
    Variant { tag: usize, fields: Vec<Pat> },
    Void,
    Int(AbraInt),
    Float(String),
    Bool(bool),
    Str(String),
    Tuple(Vec<Pat>),
    Struct(Vec<Pat>),
    Or(Box<Pat>, Box<Pat>),
}

/*
    Wildcard,
    Binding(String),
    Variant(Vec<Rc<Identifier>>, Rc<Identifier>, Option<PatVariantData>),
    Void,
    Int(AbraInt),
    Float(String),
    Bool(bool),
    Str(String),
    Tuple(Vec<Rc<Pat>>),
    // struct patterns match every field, either all positionally or all by name,
    // e.g. Point(a, b) or Point(x = a, y = b)
    Struct(Rc<Identifier>, PatStructFields),
    Or(Rc<Pat>, Rc<Pat>),
*/
