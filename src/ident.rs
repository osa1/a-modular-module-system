use im_rc::HashMap;
use smol_str::SmolStr;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Name(pub SmolStr);

impl Name {
    pub fn new(s: &str) -> Self {
        Name(SmolStr::new(s))
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Clone, Debug)]
pub struct Ident {
    pub name: Name,
    pub stamp: u64,
}

pub fn create(name: &str, stamp: &mut u64) -> Ident {
    *stamp += 1;
    Ident {
        name: Name::new(name),
        stamp: *stamp,
    }
}

pub fn name(id: &Ident) -> &Name {
    &id.name
}

pub fn equal(id1: &Ident, id2: &Ident) -> bool {
    id1.stamp == id2.stamp
}

#[derive(Clone, Debug)]
pub struct Tbl<V>(pub HashMap<u64, V>);

pub fn empty_tbl<V>() -> Tbl<V> {
    Tbl(HashMap::new())
}

pub fn add<V: Clone>(id: &Ident, data: V, tbl: &Tbl<V>) -> Tbl<V> {
    Tbl(tbl.0.update(id.stamp, data))
}

pub fn find<V: Clone>(id: &Ident, tbl: &Tbl<V>) -> V {
    tbl.0.get(&id.stamp).cloned().expect("Not_found")
}

pub fn try_find<V: Clone>(id: &Ident, tbl: &Tbl<V>) -> Option<V> {
    tbl.0.get(&id.stamp).cloned()
}
