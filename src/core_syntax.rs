use std::cell::RefCell;
use std::rc::Rc;

use crate::ident::Ident;
use crate::path::Path;
use crate::subst::{self, Subst};

// --- Mini-ML core syntax (Section 3.2) ---

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum Term {
    Constant(i64),
    Longident(Path),
    Function(Ident, Box<Term>),
    Apply(Box<Term>, Box<Term>),
    Let(Ident, Box<Term>, Box<Term>),
}

#[derive(Clone, Debug)]
pub enum SimpleType {
    Var(TypeVariable),
    Typeconstr(Path, Vec<SimpleType>),
}

#[derive(Clone, Debug)]
pub struct TypeVariable(pub Rc<RefCell<TypeVariableInner>>);

#[derive(Clone, Debug)]
pub struct TypeVariableInner {
    pub repres: Option<SimpleType>,
    pub level: i32,
}

impl TypeVariable {
    pub fn new(level: i32) -> Self {
        TypeVariable(Rc::new(RefCell::new(TypeVariableInner {
            repres: None,
            level,
        })))
    }

    pub fn ptr_eq(&self, other: &TypeVariable) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

#[derive(Clone, Debug)]
pub struct ValType {
    pub quantif: Vec<TypeVariable>,
    pub body: SimpleType,
}

#[derive(Clone, Debug)]
pub struct DefType {
    pub params: Vec<TypeVariable>,
    pub defbody: SimpleType,
}

#[derive(Clone, Debug)]
pub struct Kind {
    pub arity: i32,
}

// --- Substitution on core types ---

fn subst_simpletype(ty: &SimpleType, sub: &Subst) -> SimpleType {
    match ty {
        SimpleType::Var(_) => ty.clone(),
        SimpleType::Typeconstr(path, args) => SimpleType::Typeconstr(
            subst::path(path, sub),
            args.iter().map(|a| subst_simpletype(a, sub)).collect(),
        ),
    }
}

pub fn subst_valtype(vty: &ValType, sub: &Subst) -> ValType {
    ValType {
        quantif: vty.quantif.clone(),
        body: subst_simpletype(&vty.body, sub),
    }
}

pub fn subst_deftype(dty: &DefType, sub: &Subst) -> DefType {
    DefType {
        params: dty.params.clone(),
        defbody: subst_simpletype(&dty.defbody, sub),
    }
}

pub fn subst_kind(kind: &Kind, _sub: &Subst) -> Kind {
    kind.clone()
}
