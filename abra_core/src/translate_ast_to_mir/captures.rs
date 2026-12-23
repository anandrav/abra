use crate::ast::{
    AstNode, Expr, ExprKind, NodeId, Pat, PatKind, PatStructFields, PatVariantData, Stmt, StmtKind,
};
use crate::statics::{Declaration, StaticsContext};
use std::collections::BTreeMap;
use std::rc::Rc;
use utils::hash::HashSet;

pub(super) fn free_variables(lambda: &Rc<Expr>, statics: &StaticsContext) -> Vec<AstNode> {
    let mut references = BTreeMap::new();
    let mut locals = HashSet::default();
    collect_expr(lambda, statics, &mut references, &mut locals);
    references
        .into_values()
        .filter(|node| !locals.contains(&node.id()))
        .collect()
}

fn collect_expr(
    expr: &Rc<Expr>,
    statics: &StaticsContext,
    references: &mut BTreeMap<NodeId, AstNode>,
    locals: &mut HashSet<NodeId>,
) {
    match &*expr.kind {
        ExprKind::Variable(_) => {
            if let Some(Declaration::Var(node)) = statics.resolution_map.get(&expr.id) {
                references.insert(node.id(), node.clone());
            }
        }
        ExprKind::AnonymousFunction(args, _, body) => {
            // Nested lambdas can need values that their enclosing lambda must also capture.
            locals.extend(args.iter().map(|arg| arg.name.id));
            collect_expr(body, statics, references, locals);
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
        | ExprKind::Try(value)
        | ExprKind::TaskBlock(value) => {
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
    locals: &mut HashSet<NodeId>,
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

fn collect_pattern(pat: &Rc<Pat>, locals: &mut HashSet<NodeId>) {
    match &*pat.kind {
        PatKind::Binding(_) => {
            locals.insert(pat.id);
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
        PatKind::Or(left, right) => {
            collect_pattern(left, locals);
            collect_pattern(right, locals);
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
