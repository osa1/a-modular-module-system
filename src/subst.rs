use crate::ident::{self, Ident, Tbl, add as tbl_add, empty_tbl};
use crate::path::Path;

pub type Subst = Tbl<Path>;

pub fn identity() -> Subst {
    empty_tbl()
}

pub fn add(id: &Ident, p: Path, sub: &Subst) -> Subst {
    tbl_add(id, p, sub)
}

pub fn path(p: &Path, sub: &Subst) -> Path {
    match p {
        Path::Pident(id) => match ident::try_find(id, sub) {
            Some(p) => p,
            None => p.clone(),
        },
        Path::Pdot(root, field) => Path::Pdot(Box::new(path(root, sub)), field.clone()),
    }
}
