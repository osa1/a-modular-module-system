use crate::core_syntax::{self, ValType};
use crate::ident::{self, Ident, Name, Tbl, add as tbl_add, empty_tbl, find as tbl_find};
use crate::mod_syntax::{self, ModType, Signature, Specification, TypeDecl};
use crate::path::Path;
use crate::subst::{self, Subst};

// --- Environment (Section 2.6) ---

#[derive(Clone, Debug)]
pub enum Binding {
    Value(ValType),
    Type(TypeDecl),
    Module(ModType),
}

#[derive(Clone, Debug)]
pub struct Env(pub Tbl<Binding>);

pub fn empty() -> Env {
    Env(empty_tbl())
}

pub fn add_value(id: &Ident, vty: ValType, env: &Env) -> Env {
    Env(tbl_add(id, Binding::Value(vty), &env.0))
}

pub fn add_type(id: &Ident, decl: TypeDecl, env: &Env) -> Env {
    Env(tbl_add(id, Binding::Type(decl), &env.0))
}

pub fn add_module(id: &Ident, mty: ModType, env: &Env) -> Env {
    Env(tbl_add(id, Binding::Module(mty), &env.0))
}

pub fn add_spec(item: &Specification, env: &Env) -> Env {
    match item {
        Specification::ValueSig(id, vty) => add_value(id, vty.clone(), env),
        Specification::TypeSig(id, decl) => add_type(id, decl.clone(), env),
        Specification::ModuleSig(id, mty) => add_module(id, mty.clone(), env),
    }
}

pub fn add_signature(sig: &Signature, env: &Env) -> Env {
    sig.iter()
        .fold(env.clone(), |acc, spec| add_spec(spec, &acc))
}

// --- Path lookup (pages 10-11) ---

fn find(path: &Path, env: &Env) -> Binding {
    match path {
        Path::Pident(id) => tbl_find(id, &env.0),
        Path::Pdot(root, field) => match find_module_path(root, env) {
            ModType::Signature(sg) => find_field(root, field, &subst::identity(), &sg),
            _ => panic!("structure expected in dot access"),
        },
    }
}

fn try_find(path: &Path, env: &Env) -> Option<Binding> {
    match path {
        Path::Pident(id) => ident::try_find(id, &env.0),
        Path::Pdot(root, field) => match try_find(root, env) {
            Some(Binding::Module(ModType::Signature(sg))) => {
                try_find_field(root, field, &subst::identity(), &sg)
            }
            _ => None,
        },
    }
}

fn try_find_field(
    root: &Path,
    field: &Name,
    sub: &Subst,
    sig: &[Specification],
) -> Option<Binding> {
    match sig {
        [] => None,
        [item, rem @ ..] => match item {
            Specification::ValueSig(id, vty) => {
                if ident::name(id) == field {
                    Some(Binding::Value(core_syntax::subst_valtype(vty, sub)))
                } else {
                    try_find_field(root, field, sub, rem)
                }
            }
            Specification::TypeSig(id, decl) => {
                if ident::name(id) == field {
                    Some(Binding::Type(mod_syntax::subst_typedecl(decl, sub)))
                } else {
                    try_find_field(
                        root,
                        field,
                        &subst::add(
                            id,
                            Path::Pdot(Box::new(root.clone()), ident::name(id).clone()),
                            sub,
                        ),
                        rem,
                    )
                }
            }
            Specification::ModuleSig(id, mty) => {
                if ident::name(id) == field {
                    Some(Binding::Module(mod_syntax::subst_modtype(mty, sub)))
                } else {
                    try_find_field(
                        root,
                        field,
                        &subst::add(
                            id,
                            Path::Pdot(Box::new(root.clone()), ident::name(id).clone()),
                            sub,
                        ),
                        rem,
                    )
                }
            }
        },
    }
}

fn find_field(root: &Path, field: &Name, sub: &Subst, sig: &[Specification]) -> Binding {
    match sig {
        [] => panic!("no such field in structure"),
        [item, rem @ ..] => match item {
            Specification::ValueSig(id, vty) => {
                if ident::name(id) == field {
                    Binding::Value(core_syntax::subst_valtype(vty, sub))
                } else {
                    find_field(root, field, sub, rem)
                }
            }
            Specification::TypeSig(id, decl) => {
                if ident::name(id) == field {
                    Binding::Type(mod_syntax::subst_typedecl(decl, sub))
                } else {
                    find_field(
                        root,
                        field,
                        &subst::add(
                            id,
                            Path::Pdot(Box::new(root.clone()), ident::name(id).clone()),
                            sub,
                        ),
                        rem,
                    )
                }
            }
            Specification::ModuleSig(id, mty) => {
                if ident::name(id) == field {
                    Binding::Module(mod_syntax::subst_modtype(mty, sub))
                } else {
                    find_field(
                        root,
                        field,
                        &subst::add(
                            id,
                            Path::Pdot(Box::new(root.clone()), ident::name(id).clone()),
                            sub,
                        ),
                        rem,
                    )
                }
            }
        },
    }
}

pub fn find_value(path: &Path, env: &Env) -> ValType {
    match find(path, env) {
        Binding::Value(vty) => vty,
        _ => panic!("value field expected"),
    }
}

pub fn find_type(path: &Path, env: &Env) -> TypeDecl {
    match find(path, env) {
        Binding::Type(decl) => decl,
        _ => panic!("type field expected"),
    }
}

pub fn try_find_type(path: &Path, env: &Env) -> Option<TypeDecl> {
    match try_find(path, env)? {
        Binding::Type(decl) => Some(decl),
        _ => None,
    }
}

pub fn find_module(path: &Path, env: &Env) -> ModType {
    match find(path, env) {
        Binding::Module(mty) => mty,
        _ => panic!("module field expected"),
    }
}

fn find_module_path(path: &Path, env: &Env) -> ModType {
    find_module(path, env)
}
