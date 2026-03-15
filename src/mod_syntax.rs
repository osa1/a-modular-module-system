use crate::core_syntax::{self, DefType, Kind, Term, ValType};
use crate::ident::Ident;
use crate::path::Path;
use crate::subst::{self, Subst};

// --- Module syntax (Section 2.5) ---

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub kind: Kind,
    pub manifest: Option<DefType>,
}

#[derive(Clone, Debug)]
pub enum ModType {
    Signature(Signature),
    FunctorType(Ident, Box<ModType>, Box<ModType>),
}

pub type Signature = Vec<Specification>;

#[derive(Clone, Debug)]
pub enum Specification {
    ValueSig(Ident, ValType),
    TypeSig(Ident, TypeDecl),
    ModuleSig(Ident, ModType),
}

#[derive(Clone, Debug)]
pub enum ModTerm {
    /// `X` or `X.Y.Z`
    Longident(Path),

    /// `struct ... end`
    Structure(Structure),

    /// `functor (X : mty) mod`
    Functor(Ident, ModType, Box<ModTerm>),

    /// `mod1(mod2)`
    Apply(Box<ModTerm>, Box<ModTerm>),

    /// `(mod : mty)`
    Constraint(Box<ModTerm>, ModType),
}

pub type Structure = Vec<Definition>;

#[derive(Clone, Debug)]
pub enum Definition {
    ValueStr(Ident, Term),
    TypeStr(Ident, Kind, DefType),
    ModuleStr(Ident, ModTerm),
}

// --- Substitution on module types (from Mod_syntax functor, Section 2.5) ---

pub fn subst_typedecl(decl: &TypeDecl, sub: &Subst) -> TypeDecl {
    TypeDecl {
        kind: core_syntax::subst_kind(&decl.kind, sub),
        manifest: decl
            .manifest
            .as_ref()
            .map(|dty| core_syntax::subst_deftype(dty, sub)),
    }
}

pub fn subst_modtype(mty: &ModType, sub: &Subst) -> ModType {
    match mty {
        ModType::Signature(sg) => {
            ModType::Signature(sg.iter().map(|item| subst_sig_item(item, sub)).collect())
        }
        ModType::FunctorType(id, mty1, mty2) => ModType::FunctorType(
            id.clone(),
            Box::new(subst_modtype(mty1, sub)),
            Box::new(subst_modtype(mty2, sub)),
        ),
    }
}

fn subst_sig_item(spec: &Specification, sub: &Subst) -> Specification {
    match spec {
        Specification::ValueSig(id, vty) => {
            Specification::ValueSig(id.clone(), core_syntax::subst_valtype(vty, sub))
        }
        Specification::TypeSig(id, decl) => {
            Specification::TypeSig(id.clone(), subst_typedecl(decl, sub))
        }
        Specification::ModuleSig(id, mty) => {
            Specification::ModuleSig(id.clone(), subst_modtype(mty, sub))
        }
    }
}
