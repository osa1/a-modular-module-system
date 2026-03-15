use crate::ident::{self, Ident, Name};

#[derive(Clone, Debug)]
pub enum Path {
    Pident(Ident),
    Pdot(Box<Path>, Name),
}

pub fn path_equal(p1: &Path, p2: &Path) -> bool {
    match (p1, p2) {
        (Path::Pident(id1), Path::Pident(id2)) => ident::equal(id1, id2),
        (Path::Pdot(r1, f1), Path::Pdot(r2, f2)) => path_equal(r1, r2) && f1 == f2,
        _ => false,
    }
}
