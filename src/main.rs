mod core_syntax;
mod core_typing;
mod env;
mod ident;
mod mod_syntax;
mod mod_typing;
mod path;
mod subst;

use core_syntax::*;
use ident::Ident;
use mod_syntax::*;
use path::Path;

/// Set up the initial environment with built-in types (int, bool, ->).
fn initial_env(stamp: &mut u64, builtins: &core_typing::Builtins) -> env::Env {
    let e = env::empty();
    let e = env::add_type(
        &builtins.int_id,
        TypeDecl {
            kind: Kind { arity: 0 },
            manifest: None,
        },
        &e,
    );
    let e = env::add_type(
        &builtins.bool_id,
        TypeDecl {
            kind: Kind { arity: 0 },
            manifest: None,
        },
        &e,
    );
    let e = env::add_type(
        &builtins.arrow_id,
        TypeDecl {
            kind: Kind { arity: 2 },
            manifest: None,
        },
        &e,
    );
    e
}

fn main() {
    let mut stamp: u64 = 0;
    let builtins = core_typing::create_builtins(&mut stamp);
    let env = initial_env(&mut stamp, &builtins);

    // Test 1: Type-check a simple module
    // module M = struct
    //   type t :: 0 = int
    //   let x = 42
    // end
    let t_id = ident::create("t", &mut stamp);
    let x_id = ident::create("x", &mut stamp);

    let m_def = ModTerm::Structure(vec![
        Definition::TypeStr(
            t_id.clone(),
            Kind { arity: 0 },
            DefType {
                params: vec![],
                defbody: SimpleType::Typeconstr(Path::Pident(builtins.int_id.clone()), vec![]),
            },
        ),
        Definition::ValueStr(x_id.clone(), Term::Constant(42)),
    ]);

    let m_id = ident::create("M", &mut stamp);
    let m_ty = mod_typing::type_module(&env, &m_def, &builtins, &mut stamp);
    println!("Module M typed successfully.");
    println!("M : {:#?}", m_ty);

    // Test 2: Functor
    // module F = functor(X: sig type t :: 0 end) struct
    //   let f = fun y -> y
    // end
    let x_mod_id = ident::create("X", &mut stamp);
    let t_sig_id = ident::create("t", &mut stamp);
    let f_id = ident::create("f", &mut stamp);
    let y_id = ident::create("y", &mut stamp);

    let f_def = ModTerm::Functor(
        x_mod_id.clone(),
        ModType::Signature(vec![Specification::TypeSig(
            t_sig_id.clone(),
            TypeDecl {
                kind: Kind { arity: 0 },
                manifest: None,
            },
        )]),
        Box::new(ModTerm::Structure(vec![Definition::ValueStr(
            f_id.clone(),
            Term::Function(
                y_id.clone(),
                Box::new(Term::Longident(Path::Pident(y_id.clone()))),
            ),
        )])),
    );

    let f_ty = mod_typing::type_module(&env, &f_def, &builtins, &mut stamp);
    println!("\nFunctor F typed successfully.");
    println!("F : {:#?}", f_ty);

    // Test 3: Functor application
    // module FM = F(M)
    let f_mod_id = ident::create("F", &mut stamp);
    let env2 = env::add_module(&m_id, m_ty, &env);
    let env3 = env::add_module(&f_mod_id, f_ty, &env2);

    let fm_def = ModTerm::Apply(
        Box::new(ModTerm::Longident(Path::Pident(f_mod_id.clone()))),
        Box::new(ModTerm::Longident(Path::Pident(m_id.clone()))),
    );

    let fm_ty = mod_typing::type_module(&env3, &fm_def, &builtins, &mut stamp);
    println!("\nModule F(M) typed successfully.");
    println!("F(M) : {:#?}", fm_ty);

    println!("\nAll tests passed!");
}
