/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

use crate::ast::{
    AstNode, EnumDef, EnumVariant, Expr, FileAst, FileDatabase, FileId, FuncCallArg, FuncDecl,
    FuncDef, Identifier, InterfaceDef, InterfaceImpl, InterfaceOutputType, Location, NodeId,
    Polytype, StructDef, Type as AstType,
};
use crate::intrinsic::{BuiltinType, IntrinsicOperation};
use crate::{ErrorSummary, FileProvider};
use resolve::{resolve, scan_declarations};
use std::fmt::{self, Display, Formatter};
use std::ops::Range;
use std::path::PathBuf;
use std::rc::Rc;
use typecheck::{ConstraintReason, PotentialType, SolvedType, TypeKey, TypeVar, solve_types};
use utils::hash::{HashMap, HashSet};
use utils::id_set::IdSet;
mod error;
mod pat_exhaustiveness;
mod resolve;
pub(crate) mod typecheck;
use codespan_reporting::diagnostic::Diagnostic;
use codespan_reporting::term;
use pat_exhaustiveness::{DeconstructedPat, check_pattern_exhaustiveness_and_usefulness};
pub(crate) use typecheck::Prov as TypeProv;
pub(crate) use typecheck::SolvedType as Type;

pub(crate) struct StaticsContext {
    pub(crate) file_db: FileDatabase,
    pub(crate) file_provider: Box<dyn FileProvider>,

    pub(crate) root_namespace: Namespace,
    // The full set of names in scope at file level — own decls, prelude, imports
    // (glob, As, inclusion, exclusion). Built by resolve_imports_file. Keyed by
    // the file's package_name_str. Used by the LSP for completion lookups.
    pub(crate) file_namespaces: HashMap<String, Rc<Namespace>>,
    // This maps any identifier in the program to the declaration it resolves to.
    pub(crate) resolution_map: HashMap<NodeId, Declaration>,

    // This maps some identifiers to their fully qualified name (FQN).
    // Currently it's only used for functions and types so translate_bytecode can mangle the function names
    // FQNs of types are needed to determine the FQN of a member function
    pub(crate) fully_qualified_names: HashMap<NodeId, String>,

    // This maps from some interface to its namespace. Used to resolve output types, which are
    // declared in the Interface's body, elsewhere in the body such as a function signature, in an
    // order-independent manner.
    pub(crate) interface_namespaces: HashMap<Rc<InterfaceDef>, Rc<Namespace>>,

    // This maps from some function definition to its namespace. used to resolve argument names
    // for function calls with named arguments.
    pub(crate) func_arg_details: HashMap<FuncArgDetailsKey, FuncArgDetails>,
    pub(crate) function_call_arg_order: HashMap<NodeId, Vec<Rc<Expr>>>,

    pub(crate) try_operator_constraints: Vec<(TypeVar, AstNode, TypeKey, TypeVar)>,

    // BOOKKEEPING

    // most recent loops while traversing AST
    pub(crate) loop_stack: Vec<Option<NodeId>>,
    // most recent function return type while traversing AST
    pub(crate) func_ret_stack: Vec<TypeProv>,

    // map from interface name to list of its implementations
    pub(crate) interface_impls: HashMap<Rc<InterfaceDef>, Vec<Rc<InterfaceImpl>>>,
    // has interface impl already been type analyzed
    pub(crate) interface_impl_analyzed: HashSet<Rc<InterfaceImpl>>,
    // has interface decl already been type analyzed
    pub(crate) interface_def_analyzed: HashSet<Rc<InterfaceDef>>,
    // map from (type declaration, member function name) -> function declaration
    pub(crate) member_functions: HashMap<(TypeKey, String), (Declaration, AstNode)>,

    // map from NodeId to whether that pattern represents a mutable variable
    pub(crate) pat_is_mutable: HashMap<NodeId, bool>,

    // for loop function types. used by translator when desugaring for loop to calls
    // of Iterable.make_iterator() and Iterator.next(), which requires knowing the concrete
    // types of the methods
    // This bookkeeping is necessary because we do not de-sugar to an intermediate representation at the moment
    pub(crate) for_loop_make_iterator_types: HashMap<NodeId, SolvedType>,
    pub(crate) for_loop_next_types: HashMap<NodeId, SolvedType>,
    pub(crate) tried_expr_fn_branch_types: HashMap<NodeId, SolvedType>,
    pub(crate) tried_expr_fn_from_residual_types: HashMap<NodeId, SolvedType>,
    pub(crate) index_get_types: HashMap<NodeId, TypeVar>,
    pub(crate) index_set_types: HashMap<NodeId, TypeVar>,

    // dylibs (for bytecode translation)
    pub(crate) dylibs: IdSet<PathBuf>,
    pub(crate) dylib_to_funcs: HashMap<u32, IdSet<String>>,
    #[cfg(feature = "ffi")]
    pub(crate) dylib_func_policies: Vec<Vec<crate::ast::ForeignCallPolicy>>,
    // host functions
    pub(crate) host_funcs: IdSet<Rc<FuncDecl>>,

    // TYPE CHECKING

    // unification variables (skolems) which must be solved
    pub(crate) unifvars: HashMap<TypeProv, TypeVar>,

    // ERRORS
    pub(crate) errors: Vec<Error>,
}

impl StaticsContext {
    pub(crate) fn new(file_provider: Box<dyn FileProvider>) -> Self {
        Self {
            file_db: FileDatabase::new(),
            file_provider,

            root_namespace: Default::default(),
            file_namespaces: Default::default(),
            resolution_map: Default::default(),
            fully_qualified_names: Default::default(),
            interface_namespaces: Default::default(),
            func_arg_details: Default::default(),
            function_call_arg_order: Default::default(),

            try_operator_constraints: Default::default(),

            loop_stack: Default::default(),
            func_ret_stack: Default::default(),

            interface_impls: Default::default(),
            interface_impl_analyzed: Default::default(),
            interface_def_analyzed: Default::default(),
            member_functions: Default::default(),

            pat_is_mutable: Default::default(),

            for_loop_make_iterator_types: Default::default(),
            for_loop_next_types: Default::default(),
            tried_expr_fn_branch_types: Default::default(),
            tried_expr_fn_from_residual_types: Default::default(),
            index_get_types: Default::default(),
            index_set_types: Default::default(),

            // int_constants: Default::default(),
            // float_constants: Default::default(),
            // string_constants: Default::default(),
            dylibs: Default::default(),
            dylib_to_funcs: Default::default(),
            #[cfg(feature = "ffi")]
            dylib_func_policies: Default::default(),
            host_funcs: IdSet::new(),

            unifvars: Default::default(),
            errors: Default::default(),
        }
    }

    pub(crate) fn solution_of_node(&self, node: AstNode) -> Option<SolvedType> {
        let prov = TypeProv::Node(node);
        match self.unifvars.get(&prov) {
            Some(unifvar) => unifvar.solution(),
            None => None,
        }
    }

    pub(crate) fn reordered_args(&self, expr_id: &NodeId, args: &[FuncCallArg]) -> Vec<Rc<Expr>> {
        match self.function_call_arg_order.get(expr_id) {
            Some(args) => args.clone(),
            None => args.iter().map(|arg| arg.val.clone()).collect(),
        }
    }

    pub(crate) fn get_iface_impl_for_type(
        &self,
        ty: &TypeKey,
        iface: &Rc<InterfaceDef>,
    ) -> Option<Rc<InterfaceImpl>> {
        // TODO: cache this using hashmap
        let impl_list = self.interface_impls[iface].clone();
        impl_list
            .into_iter()
            .find(|imp| ty.fits_impl_ty(&imp.typ.to_solved_type(self).unwrap()))
    }

    pub(crate) fn get_free_function_decl(&self, name: &str) -> Rc<FuncDef> {
        let Declaration::FreeFunction(FuncResolutionKind::Ordinary(func_decl)) =
            self.root_namespace.get_declaration(name)
        else {
            panic!()
        };
        func_decl.clone()
    }

    pub(crate) fn get_iface_decl(&self, name: &str) -> Rc<InterfaceDef> {
        let Declaration::InterfaceDef(iface_def) = self.root_namespace.get_declaration(name) else {
            panic!()
        };
        iface_def.clone()
    }

    pub(crate) fn get_iface_method_decl(
        &self,
        name: &str,
    ) -> (
        /*iface */ Rc<InterfaceDef>,
        /* method index */ usize,
    ) {
        // TODO: just make a struct for this return type
        let Declaration::InterfaceMethod {
            iface,
            method_index: method,
        } = self.root_namespace.get_declaration(name)
        else {
            panic!()
        };
        (iface, method)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Namespace {
    pub(crate) declarations: HashMap<String, Declaration>,
    pub(crate) namespaces: HashMap<String, Rc<Namespace>>,
}

impl Namespace {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn try_get_declaration(&self, path: &str) -> Option<Declaration> {
        let segments: Vec<_> = path.split('.').collect();
        let mut current_namespace: &Namespace = self;
        for segment in &segments[0..segments.len() - 1] {
            {
                let ns = current_namespace.namespaces.get(*segment)?;
                current_namespace = ns;
            }
        }

        current_namespace
            .declarations
            .get(*segments.last()?)
            .cloned()
    }

    pub fn get_declaration(&self, path: &str) -> Declaration {
        self.try_get_declaration(path).unwrap()
    }
}

impl Display for Namespace {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        // indent for each level
        fn fmt_tree(tree: &Namespace, f: &mut Formatter, indent: usize) -> fmt::Result {
            for ident in tree.declarations.keys() {
                writeln!(f, "{:indent$}{}", "", ident)?;
            }
            for (ident, subtree) in &tree.namespaces {
                writeln!(f, "{:indent$}{}", "", ident)?;
                fmt_tree(subtree, f, indent + 2)?;
            }
            Ok(())
        }
        fmt_tree(self, f, 0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Declaration {
    FreeFunction(FuncResolutionKind),
    MemberFunction(Rc<FuncDef>),
    InterfaceDef(Rc<InterfaceDef>),
    InterfaceMethod {
        iface: Rc<InterfaceDef>,
        method_index: usize,
    },
    InterfaceOutputType {
        iface: Rc<InterfaceDef>,
        ty: Rc<InterfaceOutputType>,
    },
    Enum(Rc<EnumDef>),
    // alternatively, add helper functions to check if it's a data type and to extract the NodeId from the particular declaration
    Struct(Rc<StructDef>),
    BuiltinType(BuiltinType), // TODO: why isn't Array part of BuiltinType
    EnumVariant {
        e: Rc<EnumDef>,
        variant: usize,
    },
    StructField {
        s: Rc<StructDef>,
        field: usize,
    },
    Intrinsic(IntrinsicOperation),
    Var(AstNode),
    Polytype(PolytypeDeclaration),
    Namespace(Rc<Namespace>, AstNode),
}

// impl std::hash::Hash for Declaration {
//     fn hash<H: Hasher>(&self, state: &mut H) {
//         let id = match self {
//             Declaration::FreeFunction(FuncResolutionKind::Host(f)) => f.name.id,
//             Declaration::FreeFunction(FuncResolutionKind::Ordinary(f)) => f.name.id,
//             Declaration::FreeFunction(FuncResolutionKind::_Foreign { decl, .. }) => decl.name.id,
//             Declaration::MemberFunction(f) => f.name.id,
//             Declaration::InterfaceDef(iface_def) => iface_def.name.id,
//             Declaration::InterfaceMethod { iface, method_index } => iface.methods[*method_index].name.id,
//             Declaration::InterfaceOutputType { iface, ty, } => ty.id,
//             Declaration::Enum(enum_def) => enum_def.id,
//             Declaration::Struct(struct_def) => struct_def.id,
//             Declaration::EnumVariant { e, variant } => e.variants[*variant].id,
//             Declaration::Var(node) => node.id(),
//             Declaration::Polytype(polyty_decl) => {
//                 match polyty_decl {
//                     PolytypeDeclaration::Ordinary(polyty) => polyty.name.id,
//                     PolytypeDeclaration::ArrayArg => unimplemented!(),
//                     PolytypeDeclaration::IntrinsicOperation(intrinsic, string) => unimplemented!(),
//                     PolytypeDeclaration::InterfaceSelf(_) => unimplemented!(),
//                 }
//             }
//             Declaration::Namespace(_, _) => {}
//
//             Declaration::BuiltinType(builtin_type) => unimplemented!(), // TODO: this should be implemented... somehow...
//             Declaration::Intrinsic(intrinsic) => unimplemented!(), // TODO: this should be implemented... somehow...
//         };
//         id.hash(state);
//     }
// }

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum FuncResolutionKind {
    Ordinary(Rc<FuncDef>),
    Host(Rc<FuncDecl>),
    _Foreign {
        decl: Rc<FuncDecl>,
        libname: PathBuf,
        symbol: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum PolytypeDeclaration {
    InterfaceSelf(Rc<InterfaceDef>),                // `Self`
    Ordinary(Rc<Polytype>),                         // `T` in `struct Car<T>` in source code
    ArrayArg,   // `T` in `struct array<T> = ` if that was actually in the source
    ChannelArg, // `T` in `struct channel<T> = ` if that was actually in the source
    IntrinsicOperation(IntrinsicOperation, String), // `T` in `fn array_push(arr: array<T>) -> void` if that was actually in the source
}

impl Display for PolytypeDeclaration {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            PolytypeDeclaration::InterfaceSelf(_) => {
                write!(f, "Self from iface")
            }
            PolytypeDeclaration::Ordinary(polyty) => {
                write!(f, "{}[{}]", polyty.name.v, polyty.name.id)
            }
            PolytypeDeclaration::ArrayArg => {
                write!(f, "T from array<T>")
            }
            PolytypeDeclaration::ChannelArg => {
                write!(f, "T from channel<T>")
            }
            PolytypeDeclaration::IntrinsicOperation(_, _) => {
                write!(f, "intrinsic's poly")
            }
        }
    }
}

// TODO: this is weird
// AstType is used because TypeVar has internal mutability and can't be stored in a hashmap
// SolvedType is used so that Display knows how to display the argument.
type InterfaceArguments = Vec<(Rc<InterfaceOutputType>, Rc<AstType>, SolvedType)>;

impl Declaration {
    pub fn into_type_key(self) -> Option<TypeKey> {
        match self {
            Declaration::FreeFunction(..)
            | Declaration::InterfaceDef(_)
            | Declaration::InterfaceMethod { .. }
            | Declaration::MemberFunction { .. }
            | Declaration::Intrinsic(_)
            | Declaration::Var(_)
            | Declaration::Polytype(_)
            | Declaration::EnumVariant { .. }
            | Declaration::StructField { .. }
            | Declaration::Namespace(_, _) => None,
            Declaration::InterfaceOutputType { iface: _, ty } => Some(TypeKey::InterfaceOutput(ty)),
            Declaration::Enum(enum_def) => Some(TypeKey::TyApp(Nominal::Enum(enum_def))),
            Declaration::Struct(struct_def) => Some(TypeKey::TyApp(Nominal::Struct(struct_def))),
            Declaration::BuiltinType(builtin_type) => Some(builtin_type.to_type_key()),
        }
    }
}

#[derive(Clone)] // TODO: don't clone this thing
pub(crate) struct FuncArgDetails {
    symbol_table: SymbolTable,
    arg_indices: IdSet<String>,
    required_args: HashSet<String>,
    default_args: HashMap<usize, Rc<Expr>>,
    nargs: usize,
}

#[derive(PartialEq, Eq, Hash)]
pub(crate) enum FuncArgDetailsKey {
    FuncDef(Rc<FuncDef>),
    FuncDecl(Rc<FuncDecl>),
    Struct(Rc<StructDef>),
    EnumVariant(Rc<EnumVariant>),
}

pub(crate) type ArgEntry = (Rc<Identifier>, Option<Rc<Expr>>);

impl FuncArgDetailsKey {
    /// Yields one (name, default_val) pair per parameter or struct field, in
    /// declaration order. Cloning the `Rc`s here is cheap.
    pub(crate) fn iter_args(&self) -> Box<dyn Iterator<Item = ArgEntry> + '_> {
        match self {
            FuncArgDetailsKey::FuncDef(f) => Box::new(
                f.args
                    .iter()
                    .map(|a| (a.name.clone(), a.default_val.clone())),
            ),
            FuncArgDetailsKey::FuncDecl(f) => Box::new(
                f.args
                    .iter()
                    .map(|a| (a.name.clone(), a.default_val.clone())),
            ),
            FuncArgDetailsKey::Struct(s) => Box::new(
                s.fields
                    .iter()
                    .map(|f| (f.name.clone(), f.default_val.clone())),
            ),
            FuncArgDetailsKey::EnumVariant(v) => Box::new(
                v.fields
                    .iter()
                    .map(|f| (f.name.as_ref().unwrap().clone(), f.default_val.clone())),
            ),
        }
    }
}

impl TryFrom<&Declaration> for FuncArgDetailsKey {
    type Error = ();

    fn try_from(value: &Declaration) -> Result<Self, Self::Error> {
        match value {
            Declaration::FreeFunction(kind) => match kind {
                FuncResolutionKind::Ordinary(f) => Ok(FuncArgDetailsKey::FuncDef(f.clone())),
                FuncResolutionKind::Host(decl) | FuncResolutionKind::_Foreign { decl, .. } => {
                    Ok(FuncArgDetailsKey::FuncDecl(decl.clone()))
                }
            },
            Declaration::MemberFunction(f) => Ok(FuncArgDetailsKey::FuncDef(f.clone())),
            Declaration::Struct(s) => Ok(FuncArgDetailsKey::Struct(s.clone())),

            Declaration::EnumVariant { e, variant } => {
                Ok(FuncArgDetailsKey::EnumVariant(e.variants[*variant].clone()))
            }

            Declaration::InterfaceDef(_)
            | Declaration::InterfaceMethod { .. }
            | Declaration::InterfaceOutputType { .. }
            | Declaration::BuiltinType(_)
            | Declaration::Intrinsic(_)
            | Declaration::Enum(_)
            | Declaration::Var(_)
            | Declaration::Polytype(_)
            | Declaration::StructField { .. }
            | Declaration::Namespace(_, _) => Err(()),
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) enum Error {
    Generic(String),
    GenericWithNode {
        msg: String,
        node: AstNode,
    },
    // parsing phase
    UnrecognizedToken(FileId, usize),
    UnexpectedToken(String, String, Location),
    ProblematicToken(String, Location),
    UnrecognizedEscapeSequence(FileId, Span),
    EmptyParentheses(Location),
    // resolution phase
    UnresolvedIdentifier {
        node: AstNode,
    },
    #[cfg(feature = "ffi")]
    ForeignModuleLibrary {
        node: AstNode,
        msg: String,
    },
    UnresolvedMemberFunction {
        receiver_node: AstNode,
        memfn_node: AstNode,
        ty: PotentialType,
    },
    NameClash {
        name: String,
        original: Declaration,
        new: Declaration,
    },
    MemberFuncNameClash {
        name: String,
        ty: TypeKey,
        original: AstNode,
        new: AstNode,
    },
    // typechecking phase
    UnconstrainedUnifvar {
        node: AstNode,
    },
    PartiallyUnsolvedType {
        node: AstNode,
        tyvar: TypeVar,
    },
    ConflictingUnifvar {
        types: HashMap<TypeKey, PotentialType>,
    },
    TypeConflict {
        ty1: PotentialType,
        ty2: PotentialType,
        constraint_reason: ConstraintReason,
    },
    MemberAccessNeedsAnnotation {
        node: AstNode,
    },
    UnwrapNeedsAnnotation {
        node: AstNode,
    },
    TryNeedsAnnotation {
        node: AstNode,
    },
    MemberAccessNeedsStruct {
        node: AstNode,
    },
    MustExtendType {
        node: AstNode,
    },
    UnqualifiedEnumNeedsAnnotation {
        node: AstNode,
    },
    InterfaceNotImplemented {
        ty: SolvedType,
        iface: Rc<InterfaceDef>,
        node: AstNode,
    },
    InterfaceImplTypeNotGeneric {
        node: AstNode,
    },
    InterfaceImplMissingMethod {
        iface: Rc<InterfaceDef>,
        ty: SolvedType,
        iface_impl_node: AstNode,
        missing_method_index: usize,
    },
    InterfaceMethodMustContainSelfInSignature {
        node: AstNode,
    },
    // break and continue
    NotInLoop {
        node: AstNode,
    },
    // pattern matching exhaustiveness check
    NonexhaustiveMatch {
        node: AstNode,
        missing: Vec<DeconstructedPat>,
    },
    RedundantArms {
        node: AstNode,
        redundant_arms: Vec<AstNode>,
    },
    CantSolveOutputTypeForInterfaceImpl {
        node: AstNode,
        output_type_name: String,
        interface_name: String,
        impl_ty: Rc<AstType>,
    },
    TriedExpressionAndRetTypeMustMatch {
        node: AstNode,
        ret_ty_key: TypeKey,
        tried_expr_key: TypeKey,
    },
    #[cfg(not(feature = "ffi"))]
    FfiNotEnabled(AstNode),
}

// main function that performs typechecking (as well as name resolution beforehand)
pub(crate) fn analyze(
    ctx: &mut StaticsContext,
    file_asts: &Vec<Rc<FileAst>>,
) -> Result<(), ErrorSummary> {
    // scan declarations across all files
    scan_declarations(ctx, file_asts);

    // resolve all imports and identifiers
    resolve(ctx, file_asts);

    // typechecking
    solve_types(ctx, file_asts);

    // pattern exhaustiveness and usefulness checking
    check_pattern_exhaustiveness_and_usefulness(ctx, file_asts);
    check_errors(ctx)?;

    Ok(())
}

pub(crate) fn check_errors(ctx: &StaticsContext) -> Result<(), ErrorSummary> {
    if ctx.errors.is_empty() {
        return Ok(());
    }

    // TODO: don't clone files and errors
    Err(ErrorSummary {
        msg: "".to_string(),
        more: Some((ctx.file_db.clone(), ctx.errors.clone())),
    })
}

use crate::parse::Span;
use crate::statics::resolve::SymbolTable;
use crate::statics::typecheck::Nominal;
use codespan_reporting::diagnostic::Label as CsLabel;
use utils::dlog;

impl AstNode {
    fn get_file_and_range(&self) -> (FileId, Range<usize>) {
        let loc = self.location();
        (loc.file_id, loc.range())
    }
}

pub(crate) fn _print_node(ctx: &StaticsContext, node: AstNode) {
    if cfg!(debug_assertions) {
        let (file, range) = node.get_file_and_range();

        let diagnostic = Diagnostic::note().with_labels(vec![CsLabel::secondary(file, range)]);

        let config = codespan_reporting::term::Config::default();

        let s = term::emit_into_string(&config, &ctx.file_db, &diagnostic).unwrap();
        dlog!("{}", s);
    }
}
