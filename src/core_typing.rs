use crate::core_syntax::*;
use crate::env::{self, Env};
use crate::ident::{self, Ident};
use crate::path::{self, Path};

// --- Type variable helpers ---

fn repr(ty: &SimpleType) -> SimpleType {
    match ty {
        SimpleType::Var(tv) => {
            let inner = tv.0.borrow();
            match &inner.repres {
                Some(ty2) => {
                    let r = repr(ty2);
                    drop(inner);
                    tv.0.borrow_mut().repres = Some(r.clone());
                    r
                }
                None => ty.clone(),
            }
        }
        _ => ty.clone(),
    }
}

fn var_level(tv: &TypeVariable) -> i32 {
    tv.0.borrow().level
}

fn set_level(tv: &TypeVariable, level: i32) {
    tv.0.borrow_mut().level = level;
}

fn set_repres(tv: &TypeVariable, ty: SimpleType) {
    tv.0.borrow_mut().repres = Some(ty);
}

fn clear_repres(tv: &TypeVariable) {
    tv.0.borrow_mut().repres = None;
}

// --- Occur check ---

fn occur_check(tv: &TypeVariable, ty: &SimpleType) {
    let ty = repr(ty);
    match &ty {
        SimpleType::Var(tv2) => {
            if tv.ptr_eq(tv2) {
                panic!("type error: recursive type");
            }
            if var_level(tv2) > var_level(tv) {
                set_level(tv2, var_level(tv));
            }
        }
        SimpleType::Typeconstr(_, args) => {
            for arg in args {
                occur_check(tv, arg);
            }
        }
    }
}

// --- Manifest type expansion ---

fn expand_manifest(env: &Env, path: &Path, args: &[SimpleType]) -> Option<SimpleType> {
    let decl = env::try_find_type(path, env)?;
    match decl.manifest {
        Some(def) => {
            assert_eq!(
                def.params.len(),
                args.len(),
                "arity mismatch in type expansion"
            );
            // Substitute params -> args in defbody
            // Set each param's repres to the corresponding arg, copy body, then clear
            for (param, arg) in def.params.iter().zip(args.iter()) {
                set_repres(param, arg.clone());
            }
            let result = copy_type(&def.defbody);
            for param in &def.params {
                clear_repres(param);
            }
            Some(result)
        }
        None => None,
    }
}

/// Deep-copies a SimpleType, following repres links on variables.
fn copy_type(ty: &SimpleType) -> SimpleType {
    match &repr(ty) {
        SimpleType::Var(tv) => SimpleType::Var(tv.clone()),
        SimpleType::Typeconstr(path, args) => {
            SimpleType::Typeconstr(path.clone(), args.iter().map(|a| copy_type(a)).collect())
        }
    }
}

// --- Unification ---

#[derive(Debug)]
pub struct UnifyError(pub String);

fn unify(t1: &SimpleType, t2: &SimpleType, env: &Env) -> Result<(), UnifyError> {
    let t1 = repr(t1);
    let t2 = repr(t2);
    match (&t1, &t2) {
        (SimpleType::Var(tv1), SimpleType::Var(tv2)) if tv1.ptr_eq(tv2) => Ok(()),
        (SimpleType::Var(tv), _) => {
            occur_check(tv, &t2);
            set_repres(tv, t2);
            Ok(())
        }
        (_, SimpleType::Var(tv)) => {
            occur_check(tv, &t1);
            set_repres(tv, t1);
            Ok(())
        }
        (SimpleType::Typeconstr(p1, args1), SimpleType::Typeconstr(p2, args2)) => {
            if path::path_equal(p1, p2) && args1.len() == args2.len() {
                for (a1, a2) in args1.iter().zip(args2.iter()) {
                    unify(a1, a2, env)?;
                }
                Ok(())
            } else {
                // Try manifest type expansion
                if let Some(expanded) = expand_manifest(env, p1, args1) {
                    return unify(&expanded, &t2, env);
                }
                if let Some(expanded) = expand_manifest(env, p2, args2) {
                    return unify(&t1, &expanded, env);
                }
                Err(UnifyError("type mismatch".to_string()))
            }
        }
    }
}

fn unify_or_panic(t1: &SimpleType, t2: &SimpleType, env: &Env) {
    if let Err(e) = unify(t1, t2, env) {
        panic!("type error: {}", e.0);
    }
}

// --- Generalization and instantiation ---

fn generalize(level: i32, ty: &SimpleType) -> ValType {
    let mut quantif = Vec::new();
    collect_vars(level, ty, &mut quantif);
    ValType {
        quantif,
        body: ty.clone(),
    }
}

fn collect_vars(level: i32, ty: &SimpleType, vars: &mut Vec<TypeVariable>) {
    let ty = repr(ty);
    match &ty {
        SimpleType::Var(tv) => {
            if var_level(tv) > level {
                // Check not already collected (by identity)
                if !vars.iter().any(|v| v.ptr_eq(tv)) {
                    vars.push(tv.clone());
                }
            }
        }
        SimpleType::Typeconstr(_, args) => {
            for arg in args {
                collect_vars(level, arg, vars);
            }
        }
    }
}

fn instantiate(vty: &ValType, level: i32) -> SimpleType {
    if vty.quantif.is_empty() {
        return vty.body.clone();
    }
    // Save old repres, set each quantified var to a fresh variable
    let saved: Vec<Option<SimpleType>> = vty
        .quantif
        .iter()
        .map(|tv| {
            let old = tv.0.borrow().repres.clone();
            set_repres(tv, SimpleType::Var(TypeVariable::new(level)));
            old
        })
        .collect();
    let result = copy_type(&vty.body);
    // Restore old repres
    for (tv, old) in vty.quantif.iter().zip(saved.into_iter()) {
        tv.0.borrow_mut().repres = old;
    }
    result
}

fn trivial_scheme(ty: SimpleType) -> ValType {
    ValType {
        quantif: vec![],
        body: ty,
    }
}

// --- Built-in types ---

pub struct Builtins {
    pub int_id: Ident,
    pub arrow_id: Ident,
    pub bool_id: Ident,
}

pub fn create_builtins(stamp: &mut u64) -> Builtins {
    Builtins {
        int_id: ident::create("int", stamp),
        arrow_id: ident::create("->", stamp),
        bool_id: ident::create("bool", stamp),
    }
}

fn int_type(builtins: &Builtins) -> SimpleType {
    SimpleType::Typeconstr(Path::Pident(builtins.int_id.clone()), vec![])
}

#[allow(dead_code)]
fn bool_type(builtins: &Builtins) -> SimpleType {
    SimpleType::Typeconstr(Path::Pident(builtins.bool_id.clone()), vec![])
}

#[allow(dead_code)]
fn arrow_type(builtins: &Builtins, t1: SimpleType, t2: SimpleType) -> SimpleType {
    SimpleType::Typeconstr(Path::Pident(builtins.arrow_id.clone()), vec![t1, t2])
}

#[allow(dead_code)]
fn is_arrow<'a>(
    builtins: &Builtins,
    ty: &'a SimpleType,
) -> Option<(&'a SimpleType, &'a SimpleType)> {
    match ty {
        SimpleType::Typeconstr(Path::Pident(id), args)
            if ident::equal(id, &builtins.arrow_id) && args.len() == 2 =>
        {
            Some((&args[0], &args[1]))
        }
        _ => None,
    }
}

// --- Core typing (Section 2.7 + 3.2) ---

pub fn type_term(env: &Env, term: &Term, builtins: &Builtins, level: i32) -> SimpleType {
    match term {
        Term::Constant(_) => int_type(builtins),
        Term::Longident(path) => {
            let vty = env::find_value(path, env);
            instantiate(&vty, level)
        }
        Term::Function(param, body) => {
            let param_ty = SimpleType::Var(TypeVariable::new(level));
            let env2 = env::add_value(param, trivial_scheme(param_ty.clone()), env);
            let body_ty = type_term(&env2, body, builtins, level);
            arrow_type(builtins, param_ty, body_ty)
        }
        Term::Apply(func, arg) => {
            let func_ty = type_term(env, func, builtins, level);
            let arg_ty = type_term(env, arg, builtins, level);
            let result_ty = SimpleType::Var(TypeVariable::new(level));
            unify_or_panic(
                &func_ty,
                &arrow_type(builtins, arg_ty, result_ty.clone()),
                env,
            );
            repr(&result_ty)
        }
        Term::Let(id, rhs, body) => {
            let rhs_ty = type_term(env, rhs, builtins, level + 1);
            let scheme = generalize(level, &rhs_ty);
            let env2 = env::add_value(id, scheme, env);
            type_term(&env2, body, builtins, level)
        }
    }
}

pub fn type_term_top(env: &Env, term: &Term, builtins: &Builtins) -> ValType {
    let ty = type_term(env, term, builtins, 0);
    generalize(-1, &ty)
}

// --- CORE_TYPING interface functions ---

pub fn kind_deftype(env: &Env, dty: &DefType, builtins: &Builtins) -> Kind {
    check_simpletype(env, &dty.defbody, builtins);
    Kind {
        arity: dty.params.len() as i32,
    }
}

fn check_simpletype(env: &Env, ty: &SimpleType, builtins: &Builtins) {
    let ty = repr(ty);
    match &ty {
        SimpleType::Var(_) => {}
        SimpleType::Typeconstr(path, args) => {
            // Check the type constructor exists and has correct arity
            let _decl = env::find_type(path, env);
            for arg in args {
                check_simpletype(env, arg, builtins);
            }
        }
    }
}

pub fn check_valtype(env: &Env, vty: &ValType, builtins: &Builtins) {
    check_simpletype(env, &vty.body, builtins);
}

pub fn check_kind(_env: &Env, _kind: &Kind) {
    // For Mini-ML, kind is just arity -- nothing to check
}

pub fn valtype_match(env: &Env, vty1: &ValType, vty2: &ValType) -> bool {
    // Subsumption: vty1 is at least as general as vty2.
    //
    // Replace vty2's quantified vars with Skolem constants (rigid type constructors
    // that can't unify with anything else), instantiate vty1 with fresh flexible
    // vars, then unify. If unification succeeds, vty1 can produce any instance
    // that vty2 can.

    // Skolemize vty2: replace each quantified var with a unique rigid Typeconstr
    let mut skolem_stamp = u64::MAX / 2;
    let saved2: Vec<Option<SimpleType>> = vty2
        .quantif
        .iter()
        .map(|tv| {
            let skolem_id = ident::create("$skolem", &mut skolem_stamp);
            let skolem_type = SimpleType::Typeconstr(Path::Pident(skolem_id), vec![]);
            let old = tv.0.borrow().repres.clone();
            set_repres(tv, skolem_type);
            old
        })
        .collect();
    let body2 = copy_type(&vty2.body);
    for (tv, old) in vty2.quantif.iter().zip(saved2.into_iter()) {
        tv.0.borrow_mut().repres = old;
    }

    // Instantiate vty1 with fresh flexible vars
    let body1 = instantiate(vty1, 0);

    unify(&body1, &body2, env).is_ok()
}

pub fn deftype_equiv(env: &Env, kind: &Kind, dty1: &DefType, dty2: &DefType) -> bool {
    // Create fresh type variables, substitute into both bodies, unify
    let arity = kind.arity as usize;
    let fresh_vars: Vec<SimpleType> = (0..arity)
        .map(|_| SimpleType::Var(TypeVariable::new(0)))
        .collect();

    // Substitute params -> fresh vars in dty1
    for (p, v) in dty1.params.iter().zip(fresh_vars.iter()) {
        set_repres(p, v.clone());
    }
    let body1 = copy_type(&dty1.defbody);
    for p in &dty1.params {
        clear_repres(p);
    }

    // Substitute params -> fresh vars in dty2
    for (p, v) in dty2.params.iter().zip(fresh_vars.iter()) {
        set_repres(p, v.clone());
    }
    let body2 = copy_type(&dty2.defbody);
    for p in &dty2.params {
        clear_repres(p);
    }

    unify(&body1, &body2, env).is_ok()
}

pub fn kind_match(_env: &Env, k1: &Kind, k2: &Kind) -> bool {
    k1.arity == k2.arity
}

pub fn deftype_of_path(path: &Path, kind: &Kind) -> DefType {
    let params: Vec<TypeVariable> = (0..kind.arity).map(|_| TypeVariable::new(0)).collect();
    let args: Vec<SimpleType> = params
        .iter()
        .map(|tv| SimpleType::Var(tv.clone()))
        .collect();
    DefType {
        params,
        defbody: SimpleType::Typeconstr(path.clone(), args),
    }
}
