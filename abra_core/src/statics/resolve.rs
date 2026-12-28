/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

use super::{
    ArgEntry, Declaration, Error, FuncArgDetails, FuncArgDetailsKey, FuncResolutionKind, Namespace,
    PolytypeDeclaration, StaticsContext,
};
use crate::ast::{
    ArgMaybeAnnotated, AstNode, Expr, ExprKind, FileAst, FuncCallArg, FuncDef, Identifier,
    ImportKind, InterfaceDef, Item, ItemKind, NodeId, Pat, PatKind, PatStructFields,
    PatVariantData, Polytype, Stmt, StmtKind, Type, TypeDefKind, TypeKind,
};
#[cfg(feature = "ffi")]
use crate::foreign_bindings::make_foreign_func_name;
use crate::intrinsic::{BuiltinType, IntrinsicOperation};
use crate::statics::typecheck::{Nominal, TypeKey};
use std::cell::RefCell;
#[cfg(feature = "ffi")]
use std::path::{Path, PathBuf};
use std::rc::Rc;
use utils::hash::{HashMap, HashSet};
use utils::id_set::IdSet;
use utils::swrite;

pub(crate) fn scan_declarations(ctx: &mut StaticsContext, file_asts: &Vec<Rc<FileAst>>) {
    for file in file_asts {
        let name = file.package_name_str.clone();
        let namespace = gather_declarations_file(ctx, file);
        ctx.root_namespace.namespaces.insert(name, namespace.into());
    }
}

#[cfg(feature = "ffi")]
fn native_module_library_path(
    file_ast: &FileAst,
    package_name: &str,
    profile: &str,
) -> Result<PathBuf, String> {
    let filename = format!(
        "{}abra_module_{}{}",
        std::env::consts::DLL_PREFIX,
        package_name,
        std::env::consts::DLL_SUFFIX
    );
    let candidates = native_module_library_candidates(file_ast, package_name, &filename, profile);
    candidates
        .iter()
        .find(|path| path.is_file())
        .cloned()
        .ok_or_else(|| {
            let searched = candidates
                .iter()
                .map(|path| format!("\n  - {}", path.display()))
                .collect::<String>();
            format!(
                "Could not locate dynamic library for foreign module `{}`. Searched:{}",
                package_name, searched
            )
        })
}

#[cfg(feature = "ffi")]
fn native_module_library_candidates(
    file_ast: &FileAst,
    package_name: &str,
    filename: &str,
    profile: &str,
) -> Vec<PathBuf> {
    let mut candidates = Vec::new();

    for dir in native_module_dirs(file_ast, package_name) {
        push_unique(&mut candidates, dir.join(filename));
        push_unique(&mut candidates, dir.join("lib").join(filename));
        push_unique(&mut candidates, dir.join("build").join(filename));
        push_unique(
            &mut candidates,
            dir.join("target").join(profile).join(filename),
        );
        push_unique(
            &mut candidates,
            dir.join("rust_project")
                .join("target")
                .join(profile)
                .join(filename),
        );
    }

    let mut path = file_ast.absolute_path.clone();
    while path.pop() {
        if path.join("target").is_dir() && path.join("Cargo.toml").is_file() {
            push_unique(
                &mut candidates,
                path.join("target").join(profile).join(filename),
            );
            break;
        }
    }

    candidates
}

#[cfg(feature = "ffi")]
fn native_module_dirs(file_ast: &FileAst, package_name: &str) -> Vec<PathBuf> {
    let package_component_count = file_ast.package_name.components().count().max(1);
    let mut search_root = file_ast.absolute_path.clone();
    search_root.pop();
    for _ in 1..package_component_count {
        search_root.pop();
    }

    let mut dirs = Vec::new();
    push_unique(&mut dirs, search_root.join(package_name));
    if let Some(parent) = file_ast.absolute_path.parent() {
        push_unique(&mut dirs, parent);
    }
    push_unique(&mut dirs, search_root);
    dirs
}

#[cfg(feature = "ffi")]
fn push_unique(paths: &mut Vec<PathBuf>, path: impl AsRef<Path>) {
    let path = path.as_ref().to_path_buf();
    if !paths.iter().any(|existing| existing == &path) {
        paths.push(path);
    }
}

fn gather_declarations_file(ctx: &mut StaticsContext, file: &Rc<FileAst>) -> Namespace {
    let mut namespace = Namespace::default();

    let qualifiers = vec![file.package_name_str.clone()];
    for item in file.items.iter() {
        gather_declarations_item(ctx, &mut namespace, qualifiers.clone(), file, item);
    }

    namespace
}

fn fullname(qualifiers: &[String], unqualified_name: &str) -> String {
    let mut fullname = String::new();
    for qualifier in qualifiers {
        fullname.push_str(qualifier);
        fullname.push('.');
    }
    fullname.push_str(unqualified_name);
    fullname
}

fn gather_declarations_item(
    ctx: &mut StaticsContext,
    namespace: &mut Namespace,
    mut qualifiers: Vec<String>,
    _file_ast: &Rc<FileAst>,
    item: &Rc<Item>,
) {
    match &*item.kind {
        ItemKind::Stmt(..) => {}
        ItemKind::InterfaceDef(iface) => {
            namespace.add_declaration(
                ctx,
                iface.name.v.clone(),
                Declaration::InterfaceDef(iface.clone()),
            );
            let mut iface_namespace = Namespace::new();

            qualifiers.push(iface.name.v.clone());
            for (i, p) in iface.methods.iter().enumerate() {
                let method_name = p.name.v.clone();
                let method = i;
                let fully_qualified_name = fullname(&qualifiers, &method_name);

                ctx.fully_qualified_names
                    .insert(p.name.id, fully_qualified_name);

                iface_namespace.add_declaration(
                    ctx,
                    method_name,
                    Declaration::InterfaceMethod {
                        iface: iface.clone(),
                        method_index: method,
                    },
                );
            }
            for output_type in iface.output_types.iter() {
                let name = output_type.name.v.clone();
                iface_namespace.add_declaration(
                    ctx,
                    name,
                    Declaration::InterfaceOutputType {
                        iface: iface.clone(),
                        ty: output_type.clone(),
                    },
                );
            }

            let iface_namespace = Rc::new(iface_namespace);
            namespace.add_namespace(iface.name.v.clone(), iface_namespace.clone());
            ctx.interface_namespaces
                .insert(iface.clone(), iface_namespace);
        }
        ItemKind::InterfaceImpl(_) => {}
        ItemKind::Extension(ext) => {
            // defer gathering declarations of member functions until declarations are gathered for type definitions
            // (the type being extended must be resolved before proceeding)

            // only update function arg info
            for f in &ext.methods {
                // skip `self` from nargs only if the method actually has one
                let has_self = f.args.first().is_some_and(|a| a.name.v == "self");
                update_function_arg_info(ctx, FuncArgDetailsKey::FuncDef(f.clone()), has_self);
            }
        }
        ItemKind::TypeDef(typdefkind) => match typdefkind {
            // TypeDefKind::Alias(_ident, _) => {
            //     // At this stage, since we're just gathering declarations,
            //     // actually resolving the alias to the final result will have to be done later.
            // }
            TypeDefKind::Enum(e) => {
                namespace.add_declaration(ctx, e.name.v.clone(), Declaration::Enum(e.clone()));

                let mut enum_namespace = Namespace::new();
                for (i, v) in e.variants.iter().enumerate() {
                    let variant_name = v.ctor.v.clone();
                    let variant = i;

                    enum_namespace.add_declaration(
                        ctx,
                        variant_name,
                        Declaration::EnumVariant {
                            e: e.clone(),
                            variant,
                        },
                    );

                    let all_fields_are_named = v.fields.iter().all(|f| f.name.is_some());
                    let at_least_one_field_is_named = v.fields.iter().any(|f| f.name.is_some());
                    if !all_fields_are_named && at_least_one_field_is_named {
                        ctx.errors.push(Error::GenericWithNode {
                            msg: "variant fields must be either all named or all unnamed"
                                .to_string(),
                            node: v.node(),
                        });
                    }

                    if all_fields_are_named {
                        update_function_arg_info(
                            ctx,
                            FuncArgDetailsKey::EnumVariant(v.clone()),
                            false,
                        );
                    }
                }

                namespace.add_namespace(e.name.v.clone(), enum_namespace.into());

                let fully_qualified_name = fullname(&qualifiers, &e.name.v);
                ctx.fully_qualified_names
                    .insert(e.name.id, fully_qualified_name);
            }
            TypeDefKind::Struct(s) => {
                let struct_name = s.name.v.clone();
                namespace.add_declaration(ctx, struct_name.clone(), Declaration::Struct(s.clone()));

                let fully_qualified_name = fullname(&qualifiers, &struct_name);
                ctx.fully_qualified_names
                    .insert(s.name.id, fully_qualified_name);

                update_function_arg_info(ctx, FuncArgDetailsKey::Struct(s.clone()), false);
            }
        },
        ItemKind::FuncDef(f) => {
            let func_name = f.name.v.clone();
            let fully_qualified_name = fullname(&qualifiers, &func_name);
            ctx.fully_qualified_names
                .insert(f.name.id, fully_qualified_name);

            namespace.add_declaration(
                ctx,
                func_name,
                Declaration::FreeFunction(FuncResolutionKind::Ordinary(f.clone())),
            );

            update_function_arg_info(ctx, FuncArgDetailsKey::FuncDef(f.clone()), false);
        }
        ItemKind::FuncDecl(func_decl) => {
            let foreign = func_decl.is_foreign();
            let host = func_decl.is_host();
            if foreign && host {
                ctx.errors.push(Error::GenericWithNode {
                    msg: "function declaration cannot be #host and #foreign".to_string(),
                    node: item.node(),
                });
                return;
            }
            if host {
                let func_name = func_decl.name.v.clone();
                let fully_qualified_name = fullname(&qualifiers, &func_name);

                ctx.fully_qualified_names
                    .insert(func_decl.name.id, fully_qualified_name);

                namespace.add_declaration(
                    ctx,
                    func_name.clone(),
                    Declaration::FreeFunction(FuncResolutionKind::Host(func_decl.clone())),
                );

                ctx.host_funcs.insert(func_decl.clone());
            }
            if foreign {
                #[cfg(feature = "ffi")]
                {
                    let func_name = func_decl.name.v.clone();

                    let package_name = _file_ast
                        .package_name
                        .iter()
                        .next()
                        .unwrap()
                        .to_str()
                        .unwrap()
                        .trim_end_matches(".abra");

                    #[cfg(debug_assertions)]
                    let profile = "debug";
                    #[cfg(not(debug_assertions))]
                    let profile = "release";

                    let libname = match native_module_library_path(_file_ast, package_name, profile)
                    {
                        Ok(libname) => libname,
                        Err(msg) => {
                            ctx.errors.push(Error::ForeignModuleLibrary {
                                node: item.node(),
                                msg,
                            });
                            PathBuf::from("LIBNAME_COULD_NOT_BE_LOADED")
                        }
                    };

                    // TODO: code duplication
                    // TODO: kinda sloppy and unnecessary
                    let elems: Vec<_> = _file_ast
                        .package_name
                        .iter()
                        .map(|c| c.to_str().unwrap())
                        .collect();
                    let symbol = make_foreign_func_name(&func_decl.name.v, &elems);

                    // add symbol to statics ctx
                    if libname.exists() {
                        let lib_id = ctx.dylibs.insert(libname.clone());
                        let func_id = ctx
                            .dylib_to_funcs
                            .entry(lib_id)
                            .or_default()
                            .insert(symbol.clone()) as usize;
                        ctx.dylib_func_policies.resize(
                            ctx.dylib_func_policies.len().max(lib_id as usize + 1),
                            Vec::new(),
                        );
                        let policies = &mut ctx.dylib_func_policies[lib_id as usize];
                        policies.resize(
                            policies.len().max(func_id + 1),
                            crate::ast::ForeignCallPolicy::AsyncThread,
                        );
                        policies[func_id] = func_decl.foreign_call_policy();
                    }

                    namespace.add_declaration(
                        ctx,
                        func_name,
                        Declaration::FreeFunction(FuncResolutionKind::_Foreign {
                            decl: func_decl.clone(),
                            libname,
                            symbol,
                        }),
                    );
                }
                #[cfg(not(feature = "ffi"))]
                {
                    ctx.errors.push(Error::FfiNotEnabled(item.node()));
                }
            }

            update_function_arg_info(ctx, FuncArgDetailsKey::FuncDecl(func_decl.clone()), false);
        }
        ItemKind::Import(..) => {}
    }
}

fn update_function_arg_info(
    ctx: &mut StaticsContext,
    key: FuncArgDetailsKey,
    skip_self_argument: bool,
) {
    let mut arg_indices = IdSet::new();
    let symbol_table = SymbolTable::empty();
    let mut required_args: HashSet<String> = HashSet::default();
    let mut default_args: HashMap<usize, Rc<Expr>> = HashMap::default();
    let entries: Vec<ArgEntry> = if skip_self_argument {
        key.iter_args().skip(1).collect()
    } else {
        key.iter_args().collect()
    };
    for (i, (name, default_val)) in entries.into_iter().enumerate() {
        symbol_table.extend_declaration(name.v.clone(), Declaration::Var(name.node()));
        arg_indices.insert(name.v.clone());
        match default_val {
            Some(default_arg) => {
                default_args.insert(i, default_arg);
            }
            None => {
                required_args.insert(name.v.clone());
            }
        }
    }
    let nargs = required_args.len() + default_args.len();
    let func_arg_info = FuncArgDetails {
        symbol_table,
        arg_indices,
        required_args,
        default_args,
        nargs,
    };
    ctx.func_arg_details.insert(key, func_arg_info);
}

// Map identifiers to (1) declarations and (2) namespaces
// and supports nested scopes
#[derive(Clone, Debug)]
pub(crate) struct SymbolTable {
    base: Rc<RefCell<SymbolTableBase>>,
}

#[derive(Default, Debug, Clone)]
struct SymbolTableBase {
    declarations: HashMap<String, Declaration>,
    namespaces: HashMap<String, Rc<Namespace>>,
    enclosing: Option<Rc<RefCell<SymbolTableBase>>>,
}

impl SymbolTableBase {
    fn lookup_declaration(&self, id: &str) -> Option<Declaration> {
        match self.declarations.get(id) {
            Some(item) => Some(item.clone()),
            None => match &self.enclosing {
                Some(enclosing) => enclosing.borrow().lookup_declaration(id),
                None => None,
            },
        }
    }

    fn lookup_namespace(&self, id: &str) -> Option<Rc<Namespace>> {
        match self.namespaces.get(id) {
            Some(ns) => Some(ns.clone()),
            None => match &self.enclosing {
                Some(enclosing) => enclosing.borrow().lookup_namespace(id),
                None => None,
            },
        }
    }

    fn extend_declaration(&mut self, id: String, decl: Declaration) {
        self.declarations.insert(id, decl);
    }

    fn extend_namespace(&mut self, id: String, ns: Rc<Namespace>) {
        self.namespaces.insert(id, ns);
    }
}

impl SymbolTable {
    pub(crate) fn empty() -> Self {
        Self {
            base: Rc::new(RefCell::new(SymbolTableBase::default())),
        }
    }

    pub(crate) fn from_namespace(namespace: Namespace) -> Self {
        let ret = Self::empty();
        for (name, namespace) in namespace.namespaces {
            ret.extend_namespace(name, namespace);
        }
        for (name, declaration) in namespace.declarations {
            ret.extend_declaration(name, declaration);
        }
        ret
    }

    pub(crate) fn new_scope(&self) -> Self {
        Self {
            base: Rc::new(RefCell::new(SymbolTableBase {
                enclosing: Some(self.base.clone()),
                ..Default::default()
            })),
        }
    }

    pub(crate) fn lookup_declaration(&self, id: &str) -> Option<Declaration> {
        self.base.borrow().lookup_declaration(id)
    }

    pub(crate) fn lookup_namespace(&self, id: &str) -> Option<Rc<Namespace>> {
        self.base.borrow().lookup_namespace(id)
    }

    pub(crate) fn extend_declaration(&self, id: String, decl: Declaration) {
        self.base.borrow_mut().extend_declaration(id, decl);
    }

    pub(crate) fn extend_namespace(&self, id: String, ns: Rc<Namespace>) {
        self.base.borrow_mut().extend_namespace(id, ns);
    }
}

pub(crate) fn resolve(ctx: &mut StaticsContext, file_asts: &[Rc<FileAst>]) {
    let mut symbol_tables = vec![];
    for (i, file) in file_asts.iter().enumerate() {
        let symbol_table = resolve_imports_file(ctx, file);
        symbol_tables.push(symbol_table);

        for item in file.items.iter() {
            resolve_names_item_decl(ctx, &symbol_tables[i], item);
        }
    }
    for (i, file) in file_asts.iter().enumerate() {
        for item in file.items.iter() {
            resolve_names_function_bodies(ctx, &symbol_tables[i], item);
        }
        for item in file.items.iter() {
            resolve_names_toplevel_stmt(ctx, &symbol_tables[i], item);
        }
    }

    // sort host funcs by name
    let mut vec: Vec<_> = ctx.host_funcs.iter().cloned().collect();
    vec.sort_by(|a, b| a.name.v.cmp(&b.name.v));
    ctx.host_funcs.clear();
    for item in vec {
        ctx.host_funcs.insert(item);
    }
}

fn resolve_imports_file(ctx: &mut StaticsContext, file: &Rc<FileAst>) -> SymbolTable {
    // Create a namespace containing all symbols available to this file
    // That includes
    // 1. symbols defined in this file
    // 2. symbols made available via import statements
    // 3. symbols that are always globally available to any file
    let mut effective_namespace = Namespace::new();

    // builtin array and channel type
    effective_namespace.declarations.insert(
        "array".to_string(),
        Declaration::BuiltinType(BuiltinType::Array),
    );
    effective_namespace.declarations.insert(
        "channel".to_string(),
        Declaration::BuiltinType(BuiltinType::Channel),
    );
    // intrinsic operations
    for intrinsic in IntrinsicOperation::enumerate().iter() {
        effective_namespace
            .declarations
            .insert(intrinsic.name(), Declaration::Intrinsic(*intrinsic));
    }
    // always include the prelude (unless this file is the prelude)
    if file.package_name.to_str().unwrap() != "prelude" {
        effective_namespace.add_other(
            ctx,
            &ctx.root_namespace
                .namespaces
                .get("prelude")
                .cloned()
                .unwrap(),
        );
    }

    // add declarations from this file to the effective namespace
    effective_namespace.add_other(
        ctx,
        &ctx.root_namespace
            .namespaces
            .get(&file.package_name_str)
            .cloned()
            .unwrap(),
    );

    for item in file.items.iter() {
        if let ItemKind::Import(path, import_kind) = &*item.kind {
            let Some(import_src) = ctx.root_namespace.namespaces.get(&path.v).cloned() else {
                ctx.errors
                    .push(Error::UnresolvedIdentifier { node: item.node() });
                continue;
            };
            let import_list = import_kind.clone();
            match import_list {
                ImportKind::Glob => {
                    effective_namespace.add_other(ctx, &import_src);
                }
                ImportKind::Inclusion(list) => {
                    let pred = Box::new(move |s: &String| list.iter().any(|ident| ident.v == *s));
                    effective_namespace.add_other_pred(ctx, &import_src, pred);
                }
                ImportKind::Exclusion(list) => {
                    let pred = Box::new(move |s: &String| !list.iter().any(|ident| ident.v == *s));
                    effective_namespace.add_other_pred(ctx, &import_src, pred);
                }
                ImportKind::As(alias) => {
                    let mut alias_ns = Namespace::new();
                    alias_ns.add_other(ctx, &import_src);
                    let alias_ns = Rc::new(alias_ns);

                    effective_namespace.add_namespace(alias.v.clone(), alias_ns.clone());
                    effective_namespace.add_declaration(
                        ctx,
                        alias.v.clone(),
                        Declaration::Namespace(alias_ns, alias.node()),
                    );
                }
            };
        }
    }

    // Cache the effective namespace so the LSP can look up names — including
    // glob/inclusion/exclusion-imported ones — for completion.
    ctx.file_namespaces.insert(
        file.package_name_str.clone(),
        Rc::new(effective_namespace.clone()),
    );

    SymbolTable::from_namespace(effective_namespace)
}

impl Namespace {
    // add children from another namespace to this namespace
    pub fn add_other(&mut self, ctx: &mut StaticsContext, other: &Self) {
        self.add_other_pred(ctx, other, Box::new(|_| true));
    }

    // add children from another namespace to this namespace, under a condition
    pub fn add_other_pred(
        &mut self,
        ctx: &mut StaticsContext,
        other: &Self,
        pred: Box<dyn Fn(&String) -> bool>,
    ) {
        // child declarations
        for (name, decl) in other.declarations.iter() {
            if pred(name) {
                self.add_declaration(ctx, name.clone(), decl.clone());
            }
        }
        // child namespaces
        for (name, namespace) in other.namespaces.iter() {
            if pred(name) {
                self.add_namespace(name.clone(), namespace.clone());
            }
        }
    }

    pub fn add_declaration(&mut self, ctx: &mut StaticsContext, name: String, decl: Declaration) {
        use std::collections::hash_map::*;
        match self.declarations.entry(name.clone()) {
            Entry::Occupied(occ) => {
                ctx.errors.push(Error::NameClash {
                    name,
                    original: occ.get().clone(),
                    new: decl,
                });
            }
            Entry::Vacant(vac) => {
                vac.insert(decl);
            }
        }
    }

    pub fn add_namespace(&mut self, name: String, namespace: Rc<Namespace>) {
        use std::collections::hash_map::*;
        match self.namespaces.entry(name.clone()) {
            Entry::Occupied(mut occ) => {
                // ASSUMPTION: this will never happen
                // A namespace is only inserted
                // 1. for structs and enums
                //     - in this case, their declarations will conflict with each other already, so it's
                //       OK if we overwrite the namespace of one with the other. The conflict between the
                //       declarations will be detected in .add_declaration()
                // TODO: NOT TRUE: files can come from two different directories, the directory of the mainfile and the directory modules/. Maybe others!
                // 2. for files but ONLY into the root namespace
                //     - a conflict cannot happen because two files/directories cannot be named the same thing
                occ.insert(namespace.clone());
                // panic!("duplicate key in namespaces: {}", name);
            }
            Entry::Vacant(vac) => {
                vac.insert(namespace.clone());
            }
        }
    }
}

fn resolve_names_item_decl(ctx: &mut StaticsContext, symbol_table: &SymbolTable, stmt: &Rc<Item>) {
    match &*stmt.kind {
        ItemKind::FuncDef(f) => {
            let symbol_table = symbol_table.new_scope();
            resolve_names_func_helper_decl_only(ctx, &symbol_table, &f.args, &f.ret_type);
        }
        ItemKind::FuncDecl(f) => {
            let symbol_table = symbol_table.new_scope();
            for arg in &f.args {
                resolve_names_fn_arg(&symbol_table, &arg.name);
                if let Some(annot) = &arg.ty {
                    resolve_names_typ(ctx, &symbol_table, annot, true);
                }
            }

            resolve_names_typ(ctx, &symbol_table, &f.ret_type, true);
        }
        ItemKind::InterfaceDef(iface_def) => {
            let ns = &ctx.interface_namespaces[iface_def];
            for (name, decl) in ns.declarations.iter() {
                symbol_table.extend_declaration(name.clone(), decl.clone());
            }
            symbol_table.extend_declaration(
                "Self".to_string(),
                Declaration::Polytype(PolytypeDeclaration::InterfaceSelf(iface_def.clone())),
            );
            for f in &iface_def.methods {
                let symbol_table = symbol_table.new_scope();
                for arg in &f.args {
                    resolve_names_fn_arg(&symbol_table, &arg.name);
                    if let Some(annot) = &arg.ty {
                        resolve_names_typ(ctx, &symbol_table, annot, true);
                    }
                }

                resolve_names_typ(ctx, &symbol_table, &f.ret_type, true);
            }
            for output_type in &iface_def.output_types {
                for iface in output_type.interfaces.iter() {
                    resolve_identifier(ctx, symbol_table, &iface.name);
                    if let Some(Declaration::InterfaceDef(iface_def)) =
                        ctx.resolution_map.get(&iface.name.id).cloned()
                    {
                        resolve_iface_arguments(ctx, symbol_table, &iface.arguments, &iface_def);
                    }
                }
            }
        }
        ItemKind::InterfaceImpl(iface_impl) => {
            let symbol_table = symbol_table.new_scope();
            resolve_identifier(ctx, &symbol_table, &iface_impl.iface);
            resolve_names_typ(ctx, &symbol_table, &iface_impl.typ, true);
            for f in &iface_impl.methods {
                resolve_names_func_helper(ctx, &symbol_table, &f.args, &f.body, &f.ret_type);
            }

            // In this pass, we also gather the declarations of member functions
            // We don't gather declarations of member functions in the same pass as gathering type definitions, because
            // the former depends on the latter
            let Some(Declaration::InterfaceDef(iface_def)) =
                ctx.resolution_map.get(&iface_impl.iface.id).cloned()
            else {
                ctx.errors.push(Error::GenericWithNode {
                    msg: "Must implement an interface".to_string(),
                    node: iface_impl.iface.node(),
                });
                return;
            };
            let mut method_set = HashMap::default();
            for (index, method) in iface_def.methods.iter().enumerate() {
                method_set.insert(method.name.v.clone(), index);
            }
            if let Some(decl) = ctx.resolution_map.get(&iface_impl.typ.id).cloned() {
                match decl.into_type_key() {
                    Some(type_key) => {
                        for f in iface_impl.methods.iter() {
                            method_set.remove(&f.name.v);
                            if let Some((original_m, _)) = iface_def
                                .methods
                                .iter()
                                .enumerate()
                                .find(|(_, method)| method.name.v == f.name.v)
                            {
                                let method_decl = Declaration::InterfaceMethod {
                                    iface: iface_def.clone(),
                                    method_index: original_m,
                                };
                                try_add_member_function(
                                    ctx,
                                    type_key.clone(),
                                    f,
                                    method_decl,
                                    f.name.node(),
                                );
                                if let Some(fully_qualified_name) = ctx
                                    .fully_qualified_names
                                    .get(&iface_def.methods[original_m].name.id)
                                {
                                    ctx.fully_qualified_names
                                        .insert(f.name.id, fully_qualified_name.clone());
                                }
                            } else {
                                // TODO: need better error message like "this method `blah` is not in the interface being implemented, `Foo`"
                                ctx.errors.push(Error::UnresolvedIdentifier {
                                    node: f.name.node(),
                                });
                            }
                        }

                        for (_, method_index) in method_set {
                            ctx.errors.push(Error::InterfaceImplMissingMethod {
                                iface: iface_def.clone(),
                                ty: iface_impl.typ.to_solved_type(ctx).unwrap(),
                                iface_impl_node: iface_impl.typ.node(),
                                missing_method_index: method_index,
                            });
                        }
                    }
                    _ => ctx.errors.push(Error::MustExtendType {
                        node: iface_impl.typ.node(),
                    }),
                }
            }
        }
        ItemKind::Extension(ext) => {
            let symbol_table = symbol_table.new_scope();
            resolve_names_typ(ctx, &symbol_table, &ext.typ, true);

            // In this pass, we gather the declarations of member functions
            // We don't gather declarations of member functions in the same pass as gathering type definitions, because
            // the former depends on the latter
            if let Some(decl) = ctx.resolution_map.get(&ext.typ.id).cloned() {
                match decl.into_type_key() {
                    Some(type_key) => {
                        for f in &ext.methods {
                            let method_decl = Declaration::MemberFunction(f.clone());
                            try_add_member_function(
                                ctx,
                                type_key.clone(),
                                f,
                                method_decl,
                                f.name.node(),
                            );
                        }
                    }
                    _ => ctx.errors.push(Error::MustExtendType {
                        node: ext.typ.node(),
                    }),
                }
            }
        }
        ItemKind::Import(..) => {}
        ItemKind::TypeDef(tydef) => match tydef {
            TypeDefKind::Enum(enum_def) => {
                let symbol_table = symbol_table.new_scope();
                for ty_arg in &enum_def.ty_args {
                    resolve_names_polytyp(ctx, &symbol_table, ty_arg, true);
                }
                for variant in &enum_def.variants {
                    for field in &variant.fields {
                        resolve_names_typ(ctx, &symbol_table, &field.ty, false);
                    }
                }
            }
            TypeDefKind::Struct(struct_def) => {
                let symbol_table = symbol_table.new_scope();
                for ty_arg in &struct_def.ty_args {
                    resolve_names_polytyp(ctx, &symbol_table, ty_arg, true);
                }
                for field in &struct_def.fields {
                    resolve_names_typ(ctx, &symbol_table, &field.ty, false);
                    if let Some(default_val) = &field.default_val {
                        resolve_names_expr(ctx, &symbol_table, default_val);
                    }
                }
            }
        },
        ItemKind::Stmt(..) => {}
    }
}

fn try_add_member_function(
    ctx: &mut StaticsContext,
    ty_key: TypeKey,
    f: &Rc<FuncDef>,
    method_decl: Declaration,
    ast_node: AstNode,
) {
    match ctx
        .member_functions
        .entry((ty_key.clone(), f.name.v.clone()))
    {
        std::collections::hash_map::Entry::Occupied(occupied_entry) => {
            ctx.errors.push(Error::MemberFuncNameClash {
                name: f.name.v.clone(),
                ty: ty_key,
                original: occupied_entry.get().1.clone(),
                new: ast_node,
            })
        }
        std::collections::hash_map::Entry::Vacant(vacant_entry) => {
            vacant_entry.insert((method_decl, ast_node));
        }
    }
}

fn resolve_names_function_bodies(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    stmt: &Rc<Item>,
) {
    match &*stmt.kind {
        ItemKind::FuncDef(f) => {
            let symbol_table = symbol_table.new_scope();
            resolve_names_func_helper(ctx, &symbol_table, &f.args, &f.body, &f.ret_type);
        }
        ItemKind::FuncDecl { .. }
        | ItemKind::InterfaceDef(..)
        | ItemKind::InterfaceImpl(..)
        | ItemKind::Import(..)
        | ItemKind::TypeDef(..) => {}
        ItemKind::Extension(ext) => {
            let symbol_table = symbol_table.new_scope();
            resolve_names_typ(ctx, &symbol_table, &ext.typ, true);

            let fqn_type = fqn_of_type(ctx, &ext.typ);
            for f in &ext.methods {
                if let Some(fqn_type) = &fqn_type {
                    let fully_qualified_name = format!("{}.{}", fqn_type, f.name.v.clone());
                    ctx.fully_qualified_names
                        .insert(f.name.id, fully_qualified_name);
                }

                resolve_names_func_helper(ctx, &symbol_table, &f.args, &f.body, &f.ret_type);
            }
        }
        ItemKind::Stmt(_) => {}
    }
}

fn resolve_names_toplevel_stmt(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    stmt: &Rc<Item>,
) {
    match &*stmt.kind {
        ItemKind::FuncDef(_) => {}
        ItemKind::FuncDecl { .. }
        | ItemKind::InterfaceDef(..)
        | ItemKind::InterfaceImpl(..)
        | ItemKind::Import(..)
        | ItemKind::TypeDef(..) => {}
        ItemKind::Extension(_) => {}
        ItemKind::Stmt(stmt) => {
            resolve_names_stmt(ctx, symbol_table, stmt);
        }
    }
}

fn resolve_names_stmt(ctx: &mut StaticsContext, symbol_table: &SymbolTable, stmt: &Rc<Stmt>) {
    match &*stmt.kind {
        StmtKind::Expr(expr) => {
            resolve_names_expr(ctx, symbol_table, expr);
        }
        StmtKind::Let(is_mutable, (pat, ty), expr) => {
            resolve_names_expr(ctx, symbol_table, expr);

            resolve_names_pat(ctx, symbol_table, pat, true);
            record_pat_mutability(ctx, pat, *is_mutable);
            if let Some(ty_annot) = &ty {
                resolve_names_typ(ctx, symbol_table, ty_annot, false);
            }
        }
        StmtKind::Assign(lhs, _, rhs) => {
            resolve_names_expr(ctx, symbol_table, lhs);
            resolve_names_expr(ctx, symbol_table, rhs);
        }
        StmtKind::Continue | StmtKind::Break => {}
        StmtKind::Return(expr) => {
            if let Some(expr) = expr {
                resolve_names_expr(ctx, symbol_table, expr);
            }
        }
        StmtKind::WhileLoop(cond, statements) => {
            resolve_names_expr(ctx, symbol_table, cond);
            let symbol_table = symbol_table.new_scope();
            for statement in statements.iter() {
                resolve_names_stmt(ctx, &symbol_table, statement);
            }
        }
        StmtKind::ForLoop(pat, iterable, statements) => {
            resolve_names_expr(ctx, symbol_table, iterable);
            resolve_names_pat(ctx, symbol_table, pat, true);
            let symbol_table = symbol_table.new_scope();
            for statement in statements.iter() {
                resolve_names_stmt(ctx, &symbol_table, statement);
            }
        }
    }
}

fn resolve_identifier(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    ident: &Rc<Identifier>,
) {
    resolve_symbol(ctx, symbol_table, &ident.v, ident.node())
}

fn resolve_symbol(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    symbol: &str,
    node: AstNode,
) {
    if let Some(decl) = symbol_table.lookup_declaration(symbol) {
        ctx.resolution_map.insert(node.id(), decl.clone());
    } else {
        ctx.errors.push(Error::UnresolvedIdentifier { node });
    }
}

fn resolve_names_expr(ctx: &mut StaticsContext, symbol_table: &SymbolTable, expr: &Rc<Expr>) {
    match &*expr.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Nil
        | ExprKind::Bool(_)
        | ExprKind::Str(_) => {}
        ExprKind::Array(exprs) => {
            for expr in exprs {
                resolve_names_expr(ctx, symbol_table, expr);
            }
        }
        ExprKind::Variable(symbol) => {
            resolve_symbol(ctx, symbol_table, symbol, expr.node());
        }
        ExprKind::BinOp(left, _, right) => {
            resolve_names_expr(ctx, symbol_table, left);
            resolve_names_expr(ctx, symbol_table, right);
        }
        ExprKind::Unop(_, right) => {
            resolve_names_expr(ctx, symbol_table, right);
        }
        ExprKind::Block(statements) => {
            let symbol_table = symbol_table.new_scope();
            for statement in statements.iter() {
                resolve_names_stmt(ctx, &symbol_table, statement);
            }
        }
        ExprKind::TaskBlock(block) => {
            resolve_names_expr(ctx, symbol_table, block);
        }
        ExprKind::IfElse(cond, stmt1, expr2) => {
            resolve_names_expr(ctx, symbol_table, cond);
            resolve_names_stmt(ctx, symbol_table, stmt1);
            if let Some(stmt2) = expr2 {
                resolve_names_stmt(ctx, symbol_table, stmt2);
            }
        }
        ExprKind::Match(scrut, arms) => {
            resolve_names_expr(ctx, symbol_table, scrut);
            for arm in arms {
                let symbol_table = symbol_table.new_scope();
                resolve_names_pat(ctx, &symbol_table, &arm.pat, true);
                resolve_names_stmt(ctx, &symbol_table, &arm.stmt);
            }
        }
        ExprKind::AnonymousFunction(args, out_ty, body) => {
            let symbol_table = symbol_table.new_scope();
            resolve_names_func_helper(ctx, &symbol_table, args, body, out_ty);
        }
        ExprKind::Tuple(exprs) => {
            for expr in exprs {
                resolve_names_expr(ctx, symbol_table, expr);
            }
        }
        ExprKind::FuncCall(func, args) => {
            resolve_names_expr(ctx, symbol_table, func);

            for arg in args {
                resolve_names_expr(ctx, symbol_table, &arg.val);
            }
        }
        ExprKind::MemberAccess(accessed_expr, field) => {
            resolve_names_expr(ctx, symbol_table, accessed_expr);
            let decl = resolve_names_member_helper(ctx, accessed_expr, field);
            if let Some(decl) = decl {
                ctx.resolution_map.insert(expr.id, decl);
            }
        }
        ExprKind::MemberAccessLeadingDot(_ident) => {
            // do nothing
            //
            // requires further context from typechecker to resolve field
            //
            // for instance, if type of this Var is determined to be some struct, we can
            // attempt to resolve the field of this member access to one of the fields in the
            // struct's definition
        }
        ExprKind::IndexAccess(accessed, index) => {
            resolve_names_expr(ctx, symbol_table, accessed);
            resolve_names_expr(ctx, symbol_table, index);
        }
        ExprKind::Unwrap(expr) => {
            resolve_names_expr(ctx, symbol_table, expr);
        }
        ExprKind::Try(expr) => {
            resolve_names_expr(ctx, symbol_table, expr);
        }
    }
}

pub(crate) fn calculate_func_call_order(
    ctx: &mut StaticsContext,
    func_node: AstNode,
    args: &[FuncCallArg],
    funcap_node: AstNode,
) {
    let decl = ctx.resolution_map.get(&func_node.id());
    let key = decl.and_then(|decl| FuncArgDetailsKey::try_from(decl).ok());
    let func_arg_details = key.and_then(|key| ctx.func_arg_details.get(&key).cloned());

    if args.iter().any(|a| a.name.is_some()) && func_arg_details.is_none() {
        ctx.errors.push(Error::GenericWithNode {
            msg: "Can't use named arguments because can't determine original function definition"
                .to_string(),
            node: funcap_node,
        });
        return;
    };
    if let Some(func_arg_info) = &func_arg_details {
        let mut named_encountered = false;
        let mut seen_named_args = HashSet::default();
        let mut missing_arg_names: HashSet<String> = func_arg_info.required_args.clone();
        // TODO: still need to account for: can't put unnamed args after the first named arg.
        for (i, arg) in args.iter().enumerate() {
            if let Some(name) = &arg.name {
                named_encountered = true;
                resolve_identifier(ctx, &func_arg_info.symbol_table, name);
                if seen_named_args.contains(&name.v) {
                    ctx.errors.push(Error::GenericWithNode {
                        msg: "Can't specify a named argument more than once".to_string(),
                        node: name.node(),
                    });
                }
                seen_named_args.insert(name.v.clone());
                missing_arg_names.remove(&name.v);
            } else {
                if named_encountered {
                    ctx.errors.push(Error::GenericWithNode {
                        msg: "Can't use unnamed argument after named arguments, only before"
                            .to_string(),
                        node: arg.val.node(),
                    });
                } else if i < func_arg_info.arg_indices.len() {
                    let name = &func_arg_info.arg_indices[i as u32];
                    seen_named_args.insert(name.clone());
                    missing_arg_names.remove(name);
                }
            }
        }
        if !missing_arg_names.is_empty() {
            let mut msg = String::new();
            if missing_arg_names.len() > 1 {
                swrite!(&mut msg, "Missing arguments: ");
            } else {
                swrite!(&mut msg, "Missing argument: ");
            }
            for (i, missing_arg_name) in missing_arg_names.iter().enumerate() {
                if i != 0 {
                    swrite!(&mut msg, ", ");
                }
                swrite!(&mut msg, "{missing_arg_name}");
            }
            ctx.errors.push(Error::GenericWithNode {
                msg,
                node: funcap_node,
            });
            return;
        }
        ctx.function_call_arg_order.insert(
            funcap_node.id(),
            calculate_named_arg_order(func_arg_info, args),
        );
    }
}

fn calculate_named_arg_order(
    func_arg_info: &FuncArgDetails,
    args: &[FuncCallArg],
) -> Vec<Rc<Expr>> {
    let mut reordered_args: Vec<Option<Rc<Expr>>> = vec![None; func_arg_info.nargs];
    for (i, arg) in args.iter().enumerate() {
        let index = if let Some(name) = &arg.name {
            func_arg_info.arg_indices.get_id(&name.v) as usize
        } else {
            i
        };
        if index < reordered_args.len() {
            reordered_args[index] = Some(arg.val.clone());
        }
    }
    for (i, default_val) in &func_arg_info.default_args {
        if reordered_args[*i].is_none() {
            reordered_args[*i] = Some(default_val.clone());
        }
    }
    let reordered_args: Vec<_> = reordered_args.iter().flatten().cloned().collect();
    reordered_args
}

fn resolve_names_member_helper(
    ctx: &mut StaticsContext,
    expr: &Rc<Expr>,
    field: &Rc<Identifier>,
) -> Option<Declaration> {
    if let Some(decl) = ctx.resolution_map.get(&expr.id).cloned() {
        match decl {
            Declaration::FreeFunction { .. }
            | Declaration::InterfaceMethod { .. }
            | Declaration::MemberFunction { .. }
            | Declaration::InterfaceOutputType { .. }
            | Declaration::EnumVariant { .. }
            | Declaration::StructField { .. }
            | Declaration::Polytype(_)
            | Declaration::Intrinsic(_) => {
                ctx.errors
                    .push(Error::UnresolvedIdentifier { node: field.node() });
            }
            Declaration::BuiltinType(builtin_type) => {
                let type_key = match builtin_type {
                    BuiltinType::Int => TypeKey::Int,
                    BuiltinType::Bool => TypeKey::Bool,
                    BuiltinType::Float => TypeKey::Float,
                    BuiltinType::Void => TypeKey::Void,
                    BuiltinType::String => TypeKey::String,
                    BuiltinType::Tuple(arity) => TypeKey::Tuple(arity),
                    BuiltinType::Array => TypeKey::TyApp(Nominal::Array),
                    BuiltinType::Channel => TypeKey::TyApp(Nominal::Channel),
                };
                if let Some((decl, _)) = ctx.member_functions.get(&(type_key, field.v.clone())) {
                    ctx.resolution_map.insert(field.id, decl.clone());
                    return Some(decl.clone());
                } else {
                    ctx.errors
                        .push(Error::UnresolvedIdentifier { node: field.node() });
                }
            }
            Declaration::Namespace(ns, _) => match ns.declarations.get(&field.v) {
                Some(decl) => {
                    ctx.resolution_map.insert(field.id, decl.clone());
                    return Some(decl.clone());
                }
                None => {
                    ctx.errors
                        .push(Error::UnresolvedIdentifier { node: field.node() });
                }
            },
            Declaration::InterfaceDef(iface_def) => {
                for (idx, method) in iface_def.methods.iter().enumerate() {
                    if method.name.v == field.v {
                        let decl = Declaration::InterfaceMethod {
                            iface: iface_def.clone(),
                            method_index: idx,
                        };
                        ctx.resolution_map.insert(field.id, decl.clone());
                        return Some(decl.clone());
                    }
                }
                ctx.errors
                    .push(Error::UnresolvedIdentifier { node: field.node() });
            }
            Declaration::Struct(struct_def) => {
                if let Some((decl, _)) = ctx
                    .member_functions
                    .get(&(TypeKey::TyApp(Nominal::Struct(struct_def)), field.v.clone()))
                {
                    ctx.resolution_map.insert(field.id, decl.clone());
                    return Some(decl.clone());
                } else {
                    ctx.errors
                        .push(Error::UnresolvedIdentifier { node: field.node() });
                }
            }
            Declaration::Enum(enum_def) => {
                if let Some((decl, _)) = ctx.member_functions.get(&(
                    TypeKey::TyApp(Nominal::Enum(enum_def.clone())),
                    field.v.clone(),
                )) {
                    ctx.resolution_map.insert(field.id, decl.clone());
                    return Some(decl.clone());
                } else {
                    for (idx, variant) in enum_def.variants.iter().enumerate() {
                        if variant.ctor.v == field.v {
                            let enum_def = enum_def.clone();
                            let decl = Declaration::EnumVariant {
                                e: enum_def,
                                variant: idx,
                            };
                            ctx.resolution_map.insert(field.id, decl.clone());
                            return Some(decl.clone());
                        }
                    }
                }
                ctx.errors
                    .push(Error::UnresolvedIdentifier { node: field.node() });
            }
            Declaration::Var(_) => {
                // do nothing
                //
                // requires further context from typechecker to resolve field
                //
                // for instance, if type of this Var is determined to be some struct, we can
                // attempt to resolve the field of this member access to one of the fields in the
                // struct's definition
            }
        }
    }
    None
}

fn resolve_names_func_helper_decl_only(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    args: &[ArgMaybeAnnotated],
    ret_type: &Option<Rc<Type>>,
) {
    for arg in args {
        resolve_names_fn_arg(symbol_table, &arg.name);
        if let Some(ty_annot) = &arg.ty {
            resolve_names_typ(ctx, symbol_table, ty_annot, true);
        }
    }

    if let Some(ty_annot) = ret_type {
        resolve_names_typ(ctx, symbol_table, ty_annot, true);
    }
}

fn resolve_names_func_helper(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    args: &[ArgMaybeAnnotated],
    body: &Rc<Expr>,
    ret_type: &Option<Rc<Type>>,
) {
    for arg in args {
        resolve_names_fn_arg(symbol_table, &arg.name);
        if let Some(ty_annot) = &arg.ty {
            resolve_names_typ(ctx, symbol_table, ty_annot, true);
        }
    }

    resolve_names_expr(ctx, symbol_table, body);

    if let Some(ty_annot) = ret_type {
        resolve_names_typ(ctx, symbol_table, ty_annot, true);
    }
}

fn resolve_names_fn_arg(symbol_table: &SymbolTable, arg: &Rc<Identifier>) {
    symbol_table.extend_declaration(arg.v.clone(), Declaration::Var(arg.node()));
}

fn resolve_names_pat(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    pat: &Rc<Pat>,
    pat_can_extend_symbol_table: bool,
) {
    match &*pat.kind {
        PatKind::Int(_) | PatKind::Float(_) | PatKind::Wildcard => (),
        PatKind::Void | PatKind::Bool(_) | PatKind::Str(_) => {}
        PatKind::Binding(identifier) => {
            if pat_can_extend_symbol_table {
                symbol_table.extend_declaration(identifier.clone(), Declaration::Var(pat.node()));
            }
            resolve_symbol(ctx, symbol_table, identifier, pat.node());
        }
        PatKind::Variant(prefixes, tag, data) => {
            if !prefixes.is_empty() {
                let mut final_namespace: Option<Rc<Namespace>> =
                    symbol_table.lookup_namespace(&prefixes[0].v);
                for prefix in &prefixes[1..] {
                    if let Some(ns) = final_namespace {
                        final_namespace = ns.namespaces.get(&prefix.v).cloned();
                    }
                }
                let mut found = false;
                if let Some(enum_namespace) = final_namespace
                    && let Some(decl @ Declaration::EnumVariant { .. }) =
                        enum_namespace.declarations.get(&tag.v).cloned()
                {
                    found = true;
                    ctx.resolution_map.insert(tag.id, decl);
                }
                if !found {
                    ctx.errors
                        .push(Error::UnresolvedIdentifier { node: tag.node() });
                }
            } else {
                // since there is no prefix to the variant, prefix must be inferred by typechecker
                // for instance,
                // let c: Color = .Red
                //                ^^^^
            }

            match data {
                Some(PatVariantData::Positional(data)) => {
                    resolve_names_pat(ctx, symbol_table, data, pat_can_extend_symbol_table);
                }
                Some(PatVariantData::Named(fields)) => {
                    for (_, pat) in fields {
                        resolve_names_pat(ctx, symbol_table, pat, pat_can_extend_symbol_table);
                    }
                }
                None => {}
            }
        }
        PatKind::Tuple(pats) => {
            for pat in pats {
                resolve_names_pat(ctx, symbol_table, pat, pat_can_extend_symbol_table);
            }
        }
        PatKind::Struct(name, fields) => {
            match symbol_table.lookup_declaration(&name.v) {
                Some(Declaration::Struct(struct_def)) => {
                    ctx.resolution_map
                        .insert(name.id, Declaration::Struct(struct_def.clone()));

                    match fields {
                        PatStructFields::Named(fields) => {
                            let mut seen: HashSet<String> = HashSet::default();
                            for (field_name, _) in fields {
                                match struct_def
                                    .fields
                                    .iter()
                                    .position(|f| f.name.v == field_name.v)
                                {
                                    Some(idx) => {
                                        ctx.resolution_map.insert(
                                            field_name.id,
                                            Declaration::StructField {
                                                s: struct_def.clone(),
                                                field: idx,
                                            },
                                        );
                                        if !seen.insert(field_name.v.clone()) {
                                            ctx.errors.push(Error::GenericWithNode {
                                                msg: format!(
                                                    "Duplicate field `{}` in struct pattern",
                                                    field_name.v
                                                ),
                                                node: field_name.node(),
                                            });
                                        }
                                    }
                                    None => {
                                        ctx.errors.push(Error::GenericWithNode {
                                            msg: format!(
                                                "Struct `{}` has no field named `{}`",
                                                name.v, field_name.v
                                            ),
                                            node: field_name.node(),
                                        });
                                    }
                                }
                            }

                            let missing: Vec<String> = struct_def
                                .fields
                                .iter()
                                .filter(|f| !fields.iter().any(|(n, _)| n.v == f.name.v))
                                .map(|f| format!("`{}`", f.name.v))
                                .collect();
                            if !missing.is_empty() {
                                ctx.errors.push(Error::GenericWithNode {
                                    msg: format!(
                                        "Struct pattern for `{}` is missing field(s) {}. Every field must be matched; use `_` to ignore a field's value",
                                        name.v,
                                        missing.join(", ")
                                    ),
                                    node: pat.node(),
                                });
                            }
                        }
                        PatStructFields::Positional(pats) => {
                            if pats.len() != struct_def.fields.len() {
                                ctx.errors.push(Error::GenericWithNode {
                                    msg: format!(
                                        "Struct pattern for `{}` has {} field(s), but `{}` has {}",
                                        name.v,
                                        pats.len(),
                                        name.v,
                                        struct_def.fields.len()
                                    ),
                                    node: pat.node(),
                                });
                            }
                        }
                    }
                }
                Some(_) => {
                    ctx.errors.push(Error::GenericWithNode {
                        msg: format!("`{}` is not a struct", name.v),
                        node: name.node(),
                    });
                }
                None => {
                    ctx.errors
                        .push(Error::UnresolvedIdentifier { node: name.node() });
                }
            }
            for subpat in fields.subpats() {
                resolve_names_pat(ctx, symbol_table, subpat, pat_can_extend_symbol_table);
            }
        }
        PatKind::Or(left, right) => {
            // resolve names. Only the pattern on the left of the OR can extend with new symbols
            resolve_names_pat(ctx, symbol_table, left, pat_can_extend_symbol_table);
            resolve_names_pat(ctx, symbol_table, right, false);

            // ensure that patterns on the right of the OR introduce all bindings introduced
            // by the pattern on the left of the OR
            let mut required_bindings = HashSet::default();
            gather_required_bindings(left, &mut required_bindings);

            let mut or_pattern_subtrees = vec![];
            gather_or_pattern_subtrees(right, &mut or_pattern_subtrees);

            for subtree in or_pattern_subtrees {
                let mut required_bindings = required_bindings.clone();
                record_bindings_introduced(&subtree, &mut required_bindings);

                if !required_bindings.is_empty() {
                    ctx.errors.push(Error::GenericWithNode {
                        msg: "This pattern does not introduce all required variables".to_string(),
                        node: subtree.node(),
                    });
                }
            }
        }
    }
}

fn record_bindings_introduced(pat: &Rc<Pat>, required_bindings: &mut HashSet<String>) {
    match &*pat.kind {
        PatKind::Int(_) | PatKind::Float(_) | PatKind::Wildcard => (),
        PatKind::Void | PatKind::Bool(_) | PatKind::Str(_) => {}
        PatKind::Binding(identifier) => {
            required_bindings.remove(identifier);
        }
        PatKind::Variant(_, _, data) => match data {
            Some(PatVariantData::Positional(data)) => {
                record_bindings_introduced(data, required_bindings);
            }
            Some(PatVariantData::Named(fields)) => {
                for (_, pat) in fields {
                    record_bindings_introduced(pat, required_bindings);
                }
            }
            None => {}
        },
        PatKind::Tuple(pats) => {
            for pat in pats {
                record_bindings_introduced(pat, required_bindings);
            }
        }
        PatKind::Struct(_, fields) => {
            for pat in fields.subpats() {
                record_bindings_introduced(pat, required_bindings);
            }
        }
        PatKind::Or(left, right) => {
            record_bindings_introduced(left, required_bindings);
            record_bindings_introduced(right, required_bindings);
        }
    }
}

fn gather_required_bindings(pat: &Rc<Pat>, required_bindings: &mut HashSet<String>) {
    match &*pat.kind {
        PatKind::Int(_)
        | PatKind::Float(_)
        | PatKind::Wildcard
        | PatKind::Void
        | PatKind::Bool(_)
        | PatKind::Str(_) => {}
        PatKind::Binding(identifier) => {
            required_bindings.insert(identifier.clone());
        }
        PatKind::Variant(_, _, data) => match data {
            Some(PatVariantData::Positional(data)) => {
                gather_required_bindings(data, required_bindings);
            }
            Some(PatVariantData::Named(fields)) => {
                for (_, pat) in fields {
                    gather_required_bindings(pat, required_bindings);
                }
            }
            None => {}
        },
        PatKind::Tuple(pats) => {
            for pat in pats {
                gather_required_bindings(pat, required_bindings);
            }
        }
        PatKind::Struct(_, fields) => {
            for pat in fields.subpats() {
                gather_required_bindings(pat, required_bindings);
            }
        }
        PatKind::Or(left, right) => {
            gather_required_bindings(left, required_bindings);
            gather_required_bindings(right, required_bindings);
        }
    }
}

fn gather_or_pattern_subtrees(pat: &Rc<Pat>, subtrees: &mut Vec<Rc<Pat>>) {
    match &*pat.kind {
        PatKind::Or(left, right) => {
            subtrees.push(left.clone());
            gather_or_pattern_subtrees(right, subtrees);
        }
        _ => {
            subtrees.push(pat.clone());
        }
    }
}

fn record_pat_mutability(ctx: &mut StaticsContext, pat: &Rc<Pat>, is_mutable: bool) {
    match &*pat.kind {
        PatKind::Int(_) | PatKind::Float(_) | PatKind::Wildcard => (),
        PatKind::Void | PatKind::Bool(_) | PatKind::Str(_) => {}
        PatKind::Binding(_) => {
            ctx.pat_is_mutable.insert(pat.id, is_mutable);
        }
        PatKind::Variant(_, _, data) => match data {
            Some(PatVariantData::Positional(data)) => record_pat_mutability(ctx, data, is_mutable),
            Some(PatVariantData::Named(fields)) => {
                for (_, pat) in fields {
                    record_pat_mutability(ctx, pat, is_mutable)
                }
            }
            None => {}
        },
        PatKind::Tuple(elems) => {
            for elem in elems {
                record_pat_mutability(ctx, elem, is_mutable)
            }
        }
        PatKind::Struct(_, fields) => {
            for pat in fields.subpats() {
                record_pat_mutability(ctx, pat, is_mutable)
            }
        }
        PatKind::Or(left, right) => {
            record_pat_mutability(ctx, left, is_mutable);
            record_pat_mutability(ctx, right, is_mutable)
        }
    }
}

fn resolve_names_typ(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    typ: &Rc<Type>,
    introduce_poly: bool, // TODO: is this actually needed. I hate passing bool flags like this
) {
    match &*typ.kind {
        TypeKind::Bool => {
            ctx.resolution_map
                .insert(typ.id, Declaration::BuiltinType(BuiltinType::Bool));
        }
        TypeKind::Void => {
            ctx.resolution_map
                .insert(typ.id, Declaration::BuiltinType(BuiltinType::Void));
        }
        TypeKind::Int => {
            ctx.resolution_map
                .insert(typ.id, Declaration::BuiltinType(BuiltinType::Int));
        }
        TypeKind::Float => {
            ctx.resolution_map
                .insert(typ.id, Declaration::BuiltinType(BuiltinType::Float));
        }
        TypeKind::Str => {
            ctx.resolution_map
                .insert(typ.id, Declaration::BuiltinType(BuiltinType::String));
        }
        TypeKind::Poly(polyty) => {
            resolve_names_polytyp(ctx, symbol_table, polyty, introduce_poly);
        }
        TypeKind::Wildcard => {
            // noop
        }
        TypeKind::NamedWithParams {
            package,
            name,
            params: args,
        } => {
            // the Type node and the Identifier node should both resolve to the same thing
            // TODO: if the identifier resolves to a variable that should be an error...
            // TODO: because the variable is not a type, and converting to a TypeVar later will fail
            // TODO: for instance let result: result<int, string> = .ok(2), the second `result` will resolve to the first `result`
            if let Some(package) = package {
                resolve_identifier(ctx, symbol_table, package);
                if let Some(Declaration::Namespace(ns, _)) = ctx.resolution_map.get(&package.id) {
                    if let Some(decl) = ns.try_get_declaration(&name.v) {
                        ctx.resolution_map.insert(name.id, decl.clone());
                        ctx.resolution_map.insert(typ.id, decl.clone());
                    } else {
                        ctx.errors
                            .push(Error::UnresolvedIdentifier { node: name.node() });
                    }
                } else {
                    ctx.errors.push(Error::GenericWithNode {
                        msg: "Must be a namespace".to_string(),
                        node: package.node(),
                    });
                }
            } else {
                resolve_identifier(ctx, symbol_table, name);
            }
            if let Some(decl) = ctx.resolution_map.get(&name.id) {
                ctx.resolution_map.insert(typ.id, decl.clone());
            }

            for arg in args {
                resolve_names_typ(ctx, symbol_table, arg, introduce_poly);
            }
        }
        TypeKind::Function(args, out) => {
            for arg in args {
                resolve_names_typ(ctx, symbol_table, arg, introduce_poly);
            }
            resolve_names_typ(ctx, symbol_table, out, introduce_poly);
        }
        TypeKind::Tuple(elems) => {
            ctx.resolution_map.insert(
                typ.id,
                Declaration::BuiltinType(BuiltinType::Tuple(elems.len() as u8)),
            );

            for elem in elems {
                resolve_names_typ(ctx, symbol_table, elem, introduce_poly);
            }
        }
    }
}

fn resolve_names_polytyp(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    polyty: &Rc<Polytype>,
    introduce_poly: bool,
) {
    // Try to resolve the polymorphic type
    if let Some(decl @ Declaration::Polytype(_)) = &symbol_table.lookup_declaration(&polyty.name.v)
    {
        ctx.resolution_map.insert(polyty.name.id, decl.clone());
    }
    // If it hasn't been declared already, then this is a declaration
    else if introduce_poly {
        let decl = Declaration::Polytype(PolytypeDeclaration::Ordinary(polyty.clone()));
        symbol_table.extend_declaration(polyty.name.v.clone(), decl.clone());
        // it resolves to itself
        ctx.resolution_map.insert(polyty.name.id, decl);
    } else {
        ctx.errors.push(Error::UnresolvedIdentifier {
            node: polyty.name.node(),
        });
    }

    // TODO: code duplication
    for iface in &polyty.interfaces {
        resolve_identifier(ctx, symbol_table, &iface.name);
        if let Some(Declaration::InterfaceDef(iface_def)) =
            ctx.resolution_map.get(&iface.name.id).cloned()
        {
            resolve_iface_arguments(ctx, symbol_table, &iface.arguments, &iface_def);
        }
    }
}

fn resolve_iface_arguments(
    ctx: &mut StaticsContext,
    symbol_table: &SymbolTable,
    arguments: &[(Rc<Identifier>, Rc<Type>)],
    iface_def: &Rc<InterfaceDef>,
) {
    for (arg_name, arg_val) in arguments {
        resolve_names_typ(ctx, symbol_table, arg_val, false);

        let iface_symbol_table = SymbolTable::empty();
        let ns = &ctx.interface_namespaces[iface_def];
        for (name, decl) in ns.declarations.iter() {
            iface_symbol_table.extend_declaration(name.clone(), decl.clone());
        }
        resolve_identifier(ctx, &iface_symbol_table, arg_name);
    }
}

fn fqn_of_type(ctx: &mut StaticsContext, ty: &Rc<Type>) -> Option<String> {
    let fqn = match &*ty.kind {
        TypeKind::NamedWithParams { name: ident, .. } => match fqn_of_id(ctx, ident.id) {
            None => {
                ctx.errors.push(Error::MustExtendType { node: ty.node() });
                return None;
            }
            Some(s) => s,
        },
        TypeKind::Poly(_) => {
            ctx.errors.push(Error::GenericWithNode {
                msg: "Cannot extend polymorphic type".to_string(),
                node: ty.node(),
            });
            return None;
        }
        TypeKind::Void => "void".to_string(),
        TypeKind::Int => "int".to_string(),
        TypeKind::Float => "float".to_string(),
        TypeKind::Bool => "bool".to_string(),
        TypeKind::Str => "string".to_string(),
        TypeKind::Wildcard => return None,
        TypeKind::Function(_, _) => {
            ctx.errors.push(Error::GenericWithNode {
                msg: "Cannot extend function type".to_string(),
                node: ty.node(),
            });
            return None;
        }
        TypeKind::Tuple(elems) => {
            let mut builder = "(".to_string();
            for elem in elems {
                {
                    let s = fqn_of_type(ctx, elem)?;
                    builder.push_str(&s);
                }
            }
            builder.push(')');
            builder
        }
    };
    Some(fqn)
}

fn fqn_of_id(ctx: &StaticsContext, lookup_id: NodeId) -> Option<String> {
    let decl = ctx.resolution_map.get(&lookup_id)?;
    match decl {
        Declaration::FreeFunction { .. } => None,
        Declaration::InterfaceDef(_) => None,
        Declaration::InterfaceMethod { .. } => None,
        Declaration::MemberFunction { .. } => None,
        Declaration::InterfaceOutputType { .. } => None,
        Declaration::Enum(e) => ctx.fully_qualified_names.get(&e.name.id).cloned(),
        Declaration::Struct(s) => ctx.fully_qualified_names.get(&s.name.id).cloned(),
        Declaration::EnumVariant { .. } => None,
        Declaration::StructField { .. } => None,
        Declaration::BuiltinType(builtin_type) => Some(builtin_type.name().to_string()),
        Declaration::Polytype(_) => None,
        Declaration::Intrinsic(_) => None,
        Declaration::Var(_) => None,
        Declaration::Namespace(_, _) => None,
    }
}
