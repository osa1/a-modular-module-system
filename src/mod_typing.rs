use crate::core_typing::{self, Builtins};
use crate::env::{self, Env};
use crate::ident::{self, Ident, Name};
use crate::mod_syntax::*;
use crate::path::Path;
use crate::subst::{self, Subst};

// --- Strengthening (Section 2.10) ---

fn strengthen_modtype(path: &Path, mty: &ModType) -> ModType {
    match mty {
        ModType::Signature(sg) => {
            ModType::Signature(sg.iter().map(|spec| strengthen_spec(path, spec)).collect())
        }
        ModType::FunctorType(_id, _arg, _res) => {
            // TODO: I don't understand why we're not strengthening the resulting module here?
            mty.clone()
        }
    }
}

/*
If we have a signature with an abstract type

    p : sig type t ... end

We want to preserve the identity of `t` as we rebind a module with signature `p`. E.g.

    module m = p

Here `m.t` and `p.t` should be the same type.

The correct signature for `m` is

    m : sig type t = p.t ... end

This can be done syntactically, so this function does exactly that: all abstract types in a module
specification (`spec`) are replaced by corresponding manifest types in given `path`.
*/
fn strengthen_spec(path: &Path, spec: &Specification) -> Specification {
    match spec {
        Specification::ValueSig(_, _) => spec.clone(),
        Specification::TypeSig(id, decl) => {
            let manifest = match &decl.manifest {
                None => Some(core_typing::deftype_of_path(
                    &Path::Pdot(Box::new(path.clone()), ident::name(id).clone()),
                    &decl.kind,
                )),
                Some(ty) => Some(ty.clone()),
            };
            Specification::TypeSig(
                id.clone(),
                TypeDecl {
                    kind: decl.kind.clone(),
                    manifest,
                },
            )
        }
        Specification::ModuleSig(id, mty) => Specification::ModuleSig(
            id.clone(),
            strengthen_modtype(
                &Path::Pdot(Box::new(path.clone()), ident::name(id).clone()),
                mty,
            ),
        ),
    }
}

// --- Matching between module types (Section 2.9) ---

/*
Matches `mty1` against `mty2`, i.e. `mty1` is given, `mty2` is expected.

This isn't a purely syntactic comparison, this allows `mty1` to have:

- Extra components: `mty1` can have more specifications than `mty2`. Those are ignored.
  Test: `match_extra_components`.

- More precise type value types: `mty1` can have `f : 'a -> 'a` when `mty2` has `f : int -> int`.
  This happens in `valtype_match`.
  Test: `match_more_general_value_type`.

- More precise type specifications: `mty1` make an abstract type in `mty2` concrete.
  Test: `match_manifest_against_abstract`.

- Functor contravariance on arguments: rules above applied in reverse order to arguments.
  Test: `functor_contravariant_args`.

- Functor covariance on results: rules above apply to functor results.
  Test: `functor_covariant_results`.
*/
fn modtype_match(env: &Env, mty1: &ModType, mty2: &ModType, builtins: &Builtins, stamp: &mut u64) {
    match (mty1, mty2) {
        (ModType::Signature(sig1), ModType::Signature(sig2)) => {
            let (paired_components, subst) = pair_signature_components(sig1, sig2);
            let ext_env = env::add_signature(sig1, env);
            for (spec1, spec2) in &paired_components {
                specification_match(&ext_env, &subst, spec1, spec2, builtins, stamp);
            }
        }
        (ModType::FunctorType(param1, arg1, res1), ModType::FunctorType(param2, arg2, res2)) => {
            let sub = subst::add(param1, Path::Pident(param2.clone()), &subst::identity());
            let res1_sub = subst_modtype(res1, &sub);
            modtype_match(env, arg2, arg1, builtins, stamp);
            modtype_match(
                &env::add_module(param2, (**arg2).clone(), env),
                &res1_sub,
                res2,
                builtins,
                stamp,
            );
        }
        _ => panic!("module type mismatch"),
    }
}

/*
For each component in `sig2`, find the matching component in `sig1`.

All components in `sig2` should have a matching component in `sig1`, but `sig2` may have more
components.

A "matching" component is simply the same name in `sig1` defining the same kind of component (value,
signature, module). The definitions of matching components are not compared here, just found.
*/
fn pair_signature_components(
    sig1: &Signature,
    sig2: &Signature,
) -> (Vec<(Specification, Specification)>, Subst) {
    let mut pairs = Vec::new();
    let mut sub = subst::identity();

    for item2 in sig2 {
        let (id1, id2, item1) = find_matching_component(sig1, item2);
        pairs.push((item1, item2.clone()));
        sub = subst::add(&id2, Path::Pident(id1.clone()), &sub);
    }

    (pairs, sub)
}

fn find_matching_component(
    sig1: &[Specification],
    item2: &Specification,
) -> (Ident, Ident, Specification) {
    for item1 in sig1 {
        match (item1, item2) {
            (Specification::ValueSig(id1, _), Specification::ValueSig(id2, _))
                if ident::name(id1) == ident::name(id2) =>
            {
                return (id1.clone(), id2.clone(), item1.clone());
            }
            (Specification::TypeSig(id1, _), Specification::TypeSig(id2, _))
                if ident::name(id1) == ident::name(id2) =>
            {
                return (id1.clone(), id2.clone(), item1.clone());
            }
            (Specification::ModuleSig(id1, _), Specification::ModuleSig(id2, _))
                if ident::name(id1) == ident::name(id2) =>
            {
                return (id1.clone(), id2.clone(), item1.clone());
            }
            _ => continue,
        }
    }
    panic!("unmatched signature component");
}

fn specification_match(
    env: &Env,
    sub: &Subst,
    spec1: &Specification,
    spec2: &Specification,
    builtins: &Builtins,
    stamp: &mut u64,
) {
    match (spec1, spec2) {
        (Specification::ValueSig(_, vty1), Specification::ValueSig(_, vty2)) => {
            let vty2_sub = crate::core_syntax::subst_valtype(vty2, sub);
            if !core_typing::valtype_match(env, vty1, &vty2_sub) {
                panic!("value components do not match");
            }
        }
        (Specification::TypeSig(id, decl1), Specification::TypeSig(_, decl2)) => {
            let decl2_sub = subst_typedecl(decl2, sub);
            if !typedecl_match(env, id, decl1, &decl2_sub, builtins, stamp) {
                panic!("type components do not match");
            }
        }
        (Specification::ModuleSig(_, mty1), Specification::ModuleSig(_, mty2)) => {
            let mty2_sub = subst_modtype(mty2, sub);
            modtype_match(env, mty1, &mty2_sub, builtins, stamp);
        }
        _ => panic!("specification kind mismatch"),
    }
}

fn typedecl_match(
    env: &Env,
    id: &Ident,
    decl1: &TypeDecl,
    decl2: &TypeDecl,
    _builtins: &Builtins,
    _stamp: &mut u64,
) -> bool {
    core_typing::kind_match(env, &decl1.kind, &decl2.kind)
        && match (&decl1.manifest, &decl2.manifest) {
            (_, None) => true,
            (Some(typ1), Some(typ2)) => core_typing::deftype_equiv(env, &decl2.kind, typ1, typ2),
            (None, Some(typ2)) => core_typing::deftype_equiv(
                env,
                &decl2.kind,
                &core_typing::deftype_of_path(&Path::Pident(id.clone()), &decl1.kind),
                typ2,
            ),
        }
}

// --- Module type-checking (Section 2.8) ---

fn check_modtype(env: &Env, mty: &ModType, builtins: &Builtins) {
    match mty {
        ModType::Signature(sg) => check_signature(env, vec![], sg, builtins),
        ModType::FunctorType(param, arg, res) => {
            check_modtype(env, arg, builtins);
            check_modtype(&env::add_module(param, (**arg).clone(), env), res, builtins);
        }
    }
}

fn check_signature(env: &Env, mut seen: Vec<Name>, sig: &[Specification], builtins: &Builtins) {
    let mut env = env.clone();
    for spec in sig {
        match spec {
            Specification::ValueSig(id, vty) => {
                if seen.contains(ident::name(id)) {
                    panic!("repeated value name");
                }
                core_typing::check_valtype(&env, vty, builtins);
                seen.push(ident::name(id).clone());
            }
            Specification::TypeSig(id, decl) => {
                if seen.contains(ident::name(id)) {
                    panic!("repeated type name");
                }
                core_typing::check_kind(&env, &decl.kind);
                if let Some(ref dty) = decl.manifest {
                    let inferred_kind = core_typing::kind_deftype(&env, dty, builtins);
                    if !core_typing::kind_match(&env, &inferred_kind, &decl.kind) {
                        panic!("kind mismatch in manifest type specification");
                    }
                }
                env = env::add_type(id, decl.clone(), &env);
                seen.push(ident::name(id).clone());
            }
            Specification::ModuleSig(id, mty) => {
                if seen.contains(ident::name(id)) {
                    panic!("repeated module name");
                }
                check_modtype(&env, mty, builtins);
                env = env::add_module(id, mty.clone(), &env);
                seen.push(ident::name(id).clone());
            }
        }
    }
}

pub fn type_module(env: &Env, modl: &ModTerm, builtins: &Builtins, stamp: &mut u64) -> ModType {
    match modl {
        ModTerm::Longident(path) => strengthen_modtype(path, &env::find_module(path, env)),
        ModTerm::Structure(str) => {
            ModType::Signature(type_structure(env, vec![], str, builtins, stamp))
        }
        ModTerm::Functor(param, mty, body) => {
            check_modtype(env, mty, builtins);
            let body_ty = type_module(
                &env::add_module(param, mty.clone(), env),
                body,
                builtins,
                stamp,
            );
            ModType::FunctorType(param.clone(), Box::new(mty.clone()), Box::new(body_ty))
        }
        ModTerm::Apply(funct, arg) => match arg.as_ref() {
            ModTerm::Longident(path) => {
                let funct_ty = type_module(env, funct, builtins, stamp);
                match funct_ty {
                    ModType::FunctorType(param, mty_param, mty_res) => {
                        let mty_arg = type_module(env, arg, builtins, stamp);
                        modtype_match(env, &mty_arg, &mty_param, builtins, stamp);
                        subst_modtype(
                            &mty_res,
                            &subst::add(&param, path.clone(), &subst::identity()),
                        )
                    }
                    _ => panic!("application of a non-functor"),
                }
            }
            _ => panic!("application of a functor to a non-path"),
        },
        ModTerm::Constraint(modl, mty) => {
            // Infer `modl` type, match against `mty`.
            check_modtype(env, mty, builtins);
            let actual_mty = type_module(env, modl, builtins, stamp);
            modtype_match(env, &actual_mty, mty, builtins, stamp);
            mty.clone()
        }
    }
}

// Infers type of a structure.
fn type_structure(
    env: &Env,
    mut seen: Vec<Name>,
    defs: &[Definition],
    builtins: &Builtins,
    stamp: &mut u64,
) -> Signature {
    let mut sig = Vec::new();
    let mut current_env = env.clone();

    for defn in defs {
        let (spec, name) = type_definition(&current_env, defn, &seen, builtins, stamp);
        current_env = env::add_spec(&spec, &current_env);
        sig.push(spec);
        seen.push(name);
    }

    sig
}

fn type_definition(
    env: &Env,
    defn: &Definition,
    seen: &[Name],
    builtins: &Builtins,
    stamp: &mut u64,
) -> (Specification, Name) {
    match defn {
        Definition::ValueStr(id, term) => {
            if seen.contains(ident::name(id)) {
                panic!("repeated value name");
            }
            let ty = core_typing::type_term_top(env, term, builtins);
            (
                Specification::ValueSig(id.clone(), ty),
                ident::name(id).clone(),
            )
        }
        Definition::TypeStr(id, kind, dty) => {
            if seen.contains(ident::name(id)) {
                panic!("repeated type name");
            }
            core_typing::check_kind(env, kind);
            let inferred_kind = core_typing::kind_deftype(env, dty, builtins);
            if !core_typing::kind_match(env, &inferred_kind, kind) {
                panic!("kind mismatch in type definition");
            }
            (
                Specification::TypeSig(
                    id.clone(),
                    TypeDecl {
                        kind: kind.clone(),
                        manifest: Some(dty.clone()),
                    },
                ),
                ident::name(id).clone(),
            )
        }
        Definition::ModuleStr(id, modl) => {
            if seen.contains(ident::name(id)) {
                panic!("repeated module name");
            }
            let mty = type_module(env, modl, builtins, stamp);
            (
                Specification::ModuleSig(id.clone(), mty),
                ident::name(id).clone(),
            )
        }
    }
}
