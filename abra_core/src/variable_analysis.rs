use crate::ast::{
    ArgMaybeAnnotated, AstNode, Expr, ExprKind, NodeId, Pat, PatKind, PatStructFields,
    PatVariantData, Stmt, StmtKind,
};
use crate::statics::{Declaration, StaticsContext};
use std::collections::BTreeMap;
use std::rc::Rc;
use utils::hash::HashSet;

pub(crate) struct FunctionVariables {
    pub(crate) captures: Vec<AstNode>,
    pub(crate) locals: Vec<AstNode>,
}

// Results are ordered by declaration ID so closure construction and entry agree on layout.
pub(crate) fn analyze_function(
    args: &[ArgMaybeAnnotated],
    body: &Rc<Expr>,
    statics: &StaticsContext,
) -> FunctionVariables {
    let mut references = BTreeMap::new();
    let mut locals = BTreeMap::new();
    collect_expr(body, statics, &mut references, &mut locals);
    let args: HashSet<_> = args.iter().map(|arg| arg.name.id).collect();
    let captures = references
        .into_values()
        .filter(|node| !locals.contains_key(&node.id()) && !args.contains(&node.id()))
        .collect();
    FunctionVariables {
        captures,
        locals: locals.into_values().collect(),
    }
}

pub(crate) fn locals_in_statements(
    statements: &[Rc<Stmt>],
    statics: &StaticsContext,
) -> Vec<AstNode> {
    let mut references = BTreeMap::new();
    let mut locals = BTreeMap::new();
    for stmt in statements {
        collect_stmt(stmt, statics, &mut references, &mut locals);
    }
    locals.into_values().collect()
}

fn collect_expr(
    expr: &Rc<Expr>,
    statics: &StaticsContext,
    references: &mut BTreeMap<NodeId, AstNode>,
    locals: &mut BTreeMap<NodeId, AstNode>,
) {
    match &*expr.kind {
        ExprKind::Variable(_) => {
            if let Some(Declaration::Var(node)) = statics.resolution_map.get(&expr.id) {
                references.insert(node.id(), node.clone());
            }
        }
        ExprKind::AnonymousFunction(args, _, body) => {
            // Propagate captures without allocating the nested function's locals in this frame.
            for node in analyze_function(args, body, statics).captures {
                references.insert(node.id(), node);
            }
        }
        ExprKind::TaskBlock(body) => {
            for node in analyze_function(&[], body, statics).captures {
                references.insert(node.id(), node);
            }
        }
        ExprKind::Array(values) | ExprKind::Tuple(values) => {
            for value in values {
                collect_expr(value, statics, references, locals);
            }
        }
        ExprKind::Block(statements) => {
            for stmt in statements {
                collect_stmt(stmt, statics, references, locals);
            }
        }
        ExprKind::IfElse(cond, then_branch, else_branch) => {
            collect_expr(cond, statics, references, locals);
            collect_stmt(then_branch, statics, references, locals);
            if let Some(branch) = else_branch {
                collect_stmt(branch, statics, references, locals);
            }
        }
        ExprKind::Match(value, arms) => {
            collect_expr(value, statics, references, locals);
            for arm in arms {
                collect_pattern(&arm.pat, locals);
                collect_stmt(&arm.stmt, statics, references, locals);
            }
        }
        ExprKind::BinOp(left, _, right) | ExprKind::IndexAccess(left, right) => {
            collect_expr(left, statics, references, locals);
            collect_expr(right, statics, references, locals);
        }
        ExprKind::Unop(_, value)
        | ExprKind::MemberAccess(value, _)
        | ExprKind::Unwrap(value)
        | ExprKind::Try(value) => {
            collect_expr(value, statics, references, locals);
        }
        ExprKind::FuncCall(callee, args) => {
            collect_expr(callee, statics, references, locals);
            for arg in args {
                collect_expr(&arg.val, statics, references, locals);
            }
        }
        ExprKind::Nil
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::MemberAccessLeadingDot(_) => {}
    }
}

fn collect_stmt(
    stmt: &Rc<Stmt>,
    statics: &StaticsContext,
    references: &mut BTreeMap<NodeId, AstNode>,
    locals: &mut BTreeMap<NodeId, AstNode>,
) {
    match &*stmt.kind {
        StmtKind::Let(_, (pat, _), value) => {
            collect_pattern(pat, locals);
            collect_expr(value, statics, references, locals);
        }
        StmtKind::Assign(lhs, _, rhs) => {
            collect_expr(lhs, statics, references, locals);
            collect_expr(rhs, statics, references, locals);
        }
        StmtKind::Expr(value) | StmtKind::Return(Some(value)) => {
            collect_expr(value, statics, references, locals);
        }
        StmtKind::WhileLoop(cond, body) => {
            collect_expr(cond, statics, references, locals);
            for stmt in body {
                collect_stmt(stmt, statics, references, locals);
            }
        }
        StmtKind::ForLoop(pat, value, body) => {
            collect_pattern(pat, locals);
            collect_expr(value, statics, references, locals);
            for stmt in body {
                collect_stmt(stmt, statics, references, locals);
            }
        }
        StmtKind::Continue | StmtKind::Break | StmtKind::Return(None) => {}
    }
}

fn collect_pattern(pat: &Rc<Pat>, locals: &mut BTreeMap<NodeId, AstNode>) {
    match &*pat.kind {
        PatKind::Binding(_) => {
            locals.insert(pat.id, pat.node());
        }
        PatKind::Tuple(fields) | PatKind::Struct(_, PatStructFields::Positional(fields)) => {
            for field in fields {
                collect_pattern(field, locals);
            }
        }
        PatKind::Struct(_, PatStructFields::Named(fields))
        | PatKind::Variant(_, _, Some(PatVariantData::Named(fields))) => {
            for (_, field) in fields {
                collect_pattern(field, locals);
            }
        }
        PatKind::Variant(_, _, Some(PatVariantData::Positional(value))) => {
            collect_pattern(value, locals)
        }
        PatKind::Or(left, _) => {
            // Name resolution makes alternatives share the left-hand bindings.
            collect_pattern(left, locals);
        }
        PatKind::Wildcard
        | PatKind::Variant(_, _, None)
        | PatKind::Void
        | PatKind::Int(_)
        | PatKind::Float(_)
        | PatKind::Bool(_)
        | PatKind::Str(_) => {}
    }
}
