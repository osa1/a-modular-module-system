mod core_syntax;
mod core_typing;
mod env;
mod ident;
mod mod_syntax;
mod mod_typing;
mod path;
mod subst;

use core_syntax::*;
use mod_syntax::*;
use path::Path;

/// Set up the initial environment with built-in types (int, bool, ->).
fn initial_env(_stamp: &mut u64, builtins: &core_typing::Builtins) -> env::Env {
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
    println!("Run `cargo test` to exercise the module system.");
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TestCtx {
        stamp: u64,
        builtins: core_typing::Builtins,
        env: env::Env,
    }

    impl TestCtx {
        fn new() -> Self {
            let mut stamp = 0u64;
            let builtins = core_typing::create_builtins(&mut stamp);
            let env = initial_env(&mut stamp, &builtins);
            TestCtx {
                stamp,
                builtins,
                env,
            }
        }

        fn id(&mut self, name: &str) -> ident::Ident {
            ident::create(name, &mut self.stamp)
        }

        fn int_ty(&self) -> SimpleType {
            SimpleType::Typeconstr(Path::Pident(self.builtins.int_id.clone()), vec![])
        }

        fn bool_ty(&self) -> SimpleType {
            SimpleType::Typeconstr(Path::Pident(self.builtins.bool_id.clone()), vec![])
        }

        fn arrow_ty(&self, t1: SimpleType, t2: SimpleType) -> SimpleType {
            SimpleType::Typeconstr(Path::Pident(self.builtins.arrow_id.clone()), vec![t1, t2])
        }

        fn mono_scheme(&self, ty: SimpleType) -> ValType {
            ValType {
                quantif: vec![],
                body: ty,
            }
        }

        /// Makes a polymorphic scheme `forall a. body(a)` where `body` is given
        /// a fresh type variable to use.
        fn poly_scheme(&self, f: impl FnOnce(SimpleType) -> SimpleType) -> ValType {
            let tv = TypeVariable::new(i32::MAX);
            let a = SimpleType::Var(tv.clone());
            ValType {
                quantif: vec![tv],
                body: f(a),
            }
        }

        fn type_module(&mut self, modl: &ModTerm) -> ModType {
            mod_typing::type_module(&self.env, modl, &self.builtins, &mut self.stamp)
        }

        fn type_module_in(&mut self, env: &env::Env, modl: &ModTerm) -> ModType {
            mod_typing::type_module(env, modl, &self.builtins, &mut self.stamp)
        }
    }

    // -----------------------------------------------------------------------
    // Basic tests
    // -----------------------------------------------------------------------

    #[test]
    fn simple_structure() {
        // module M = struct type t = int; let x = 42 end
        let mut ctx = TestCtx::new();
        let t_id = ctx.id("t");
        let x_id = ctx.id("x");

        let m = ModTerm::Structure(vec![
            Definition::TypeStr(
                t_id,
                Kind { arity: 0 },
                DefType {
                    params: vec![],
                    defbody: ctx.int_ty(),
                },
            ),
            Definition::ValueStr(x_id, Term::Constant(42)),
        ]);
        let mty = ctx.type_module(&m);
        match &mty {
            ModType::Signature(sig) => assert_eq!(sig.len(), 2),
            _ => panic!("expected Signature"),
        }
    }

    #[test]
    fn functor_and_application() {
        // module F = functor(X: sig type t end) struct let f = fun y -> y end
        // module M = struct type t = int end
        // module FM = F(M)
        let mut ctx = TestCtx::new();

        let x_mod = ctx.id("X");
        let t_sig = ctx.id("t");
        let f_val = ctx.id("f");
        let y_id = ctx.id("y");

        let functor = ModTerm::Functor(
            x_mod,
            ModType::Signature(vec![Specification::TypeSig(
                t_sig,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )]),
            Box::new(ModTerm::Structure(vec![Definition::ValueStr(
                f_val,
                Term::Function(y_id.clone(), Box::new(Term::Longident(Path::Pident(y_id)))),
            )])),
        );
        let f_ty = ctx.type_module(&functor);

        let t_id2 = ctx.id("t");
        let module_m = ModTerm::Structure(vec![Definition::TypeStr(
            t_id2,
            Kind { arity: 0 },
            DefType {
                params: vec![],
                defbody: ctx.int_ty(),
            },
        )]);
        let m_ty = ctx.type_module(&module_m);

        let f_id = ctx.id("F");
        let m_id = ctx.id("M");
        let env2 = env::add_module(&f_id, f_ty, &ctx.env);
        let env2 = env::add_module(&m_id, m_ty, &env2);

        let apply = ModTerm::Apply(
            Box::new(ModTerm::Longident(Path::Pident(f_id))),
            Box::new(ModTerm::Longident(Path::Pident(m_id))),
        );
        let _fm_ty = ctx.type_module_in(&env2, &apply);
    }

    // -----------------------------------------------------------------------
    // Test 1: Extra components (narrowing)
    // sig1 has more components than sig2 requires
    // -----------------------------------------------------------------------

    #[test]
    fn match_extra_components() {
        // module M = struct type t = int; let x = 42; let y = 0 end
        // Constrain to: sig type t; let x : int end  (drops y)
        let mut ctx = TestCtx::new();

        let t_id = ctx.id("t");
        let x_id = ctx.id("x");
        let y_id = ctx.id("y");

        let m = ModTerm::Structure(vec![
            Definition::TypeStr(
                t_id.clone(),
                Kind { arity: 0 },
                DefType {
                    params: vec![],
                    defbody: ctx.int_ty(),
                },
            ),
            Definition::ValueStr(x_id.clone(), Term::Constant(42)),
            Definition::ValueStr(y_id, Term::Constant(0)),
        ]);

        // Constrain to a signature that only mentions t and x
        let t_sig = ctx.id("t");
        let x_sig = ctx.id("x");
        let narrow_sig = ModType::Signature(vec![
            Specification::TypeSig(
                t_sig,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            ),
            Specification::ValueSig(x_sig, ctx.mono_scheme(ctx.int_ty())),
        ]);

        let constrained = ModTerm::Constraint(Box::new(m), narrow_sig.clone());
        let result_ty = ctx.type_module(&constrained);

        // The result should be the narrow signature (no y)
        match &result_ty {
            ModType::Signature(sig) => assert_eq!(sig.len(), 2),
            _ => panic!("expected Signature"),
        }
    }

    #[test]
    #[should_panic(expected = "unmatched signature component")]
    fn match_missing_component_fails() {
        // Module has {x} but signature requires {x, y} -> should fail
        let mut ctx = TestCtx::new();

        let x_id = ctx.id("x");
        let m = ModTerm::Structure(vec![Definition::ValueStr(x_id, Term::Constant(42))]);

        let x_sig = ctx.id("x");
        let y_sig = ctx.id("y");
        let sig = ModType::Signature(vec![
            Specification::ValueSig(x_sig, ctx.mono_scheme(ctx.int_ty())),
            Specification::ValueSig(y_sig, ctx.mono_scheme(ctx.int_ty())),
        ]);

        let constrained = ModTerm::Constraint(Box::new(m), sig);
        ctx.type_module(&constrained);
    }

    // -----------------------------------------------------------------------
    // Test 2: More general value types (subsumption)
    // sig1 has val f : 'a -> 'a, sig2 expects val f : int -> int
    // -----------------------------------------------------------------------

    #[test]
    fn match_more_general_value_type() {
        // module M = struct let f = fun x -> x end   (f : 'a -> 'a)
        // Constrain to: sig val f : int -> int end
        let mut ctx = TestCtx::new();

        let f_id = ctx.id("f");
        let x_id = ctx.id("x");
        let m = ModTerm::Structure(vec![Definition::ValueStr(
            f_id,
            Term::Function(x_id.clone(), Box::new(Term::Longident(Path::Pident(x_id)))),
        )]);

        let f_sig = ctx.id("f");
        let int = ctx.int_ty();
        let sig = ModType::Signature(vec![Specification::ValueSig(
            f_sig,
            ctx.mono_scheme(ctx.arrow_ty(int.clone(), int)),
        )]);

        let constrained = ModTerm::Constraint(Box::new(m), sig);
        let _ty = ctx.type_module(&constrained);
    }

    #[test]
    #[should_panic(expected = "value components do not match")]
    fn match_mono_against_poly_fails() {
        // Module provides f : int -> int (monomorphic)
        // Signature requires f : 'a -> 'a (polymorphic)
        // This should FAIL: int -> int is NOT at least as general as 'a -> 'a
        // (The bug: our old valtype_match instantiated both sides, so
        //  int -> int would unify with 'a -> 'a by setting 'a = int)
        let mut ctx = TestCtx::new();

        let f_id = ctx.id("f");
        let x_id = ctx.id("x");
        // fun x -> x + 1  would give int -> int, but we don't have +
        // Instead: constrain identity to int -> int, then match against 'a -> 'a
        let m_inner = ModTerm::Structure(vec![Definition::ValueStr(
            f_id,
            Term::Function(x_id.clone(), Box::new(Term::Longident(Path::Pident(x_id)))),
        )]);

        // First constrain to sig val f : int -> int end to get monomorphic f
        let f_sig1 = ctx.id("f");
        let int = ctx.int_ty();
        let mono_sig = ModType::Signature(vec![Specification::ValueSig(
            f_sig1,
            ctx.mono_scheme(ctx.arrow_ty(int.clone(), int)),
        )]);
        let m = ModTerm::Constraint(Box::new(m_inner), mono_sig);

        // Now try to match against sig val f : 'a -> 'a end
        let f_sig2 = ctx.id("f");
        let poly_sig = ModType::Signature(vec![Specification::ValueSig(
            f_sig2,
            ctx.poly_scheme(|a| ctx.arrow_ty(a.clone(), a)),
        )]);

        let constrained = ModTerm::Constraint(Box::new(m), poly_sig);
        ctx.type_module(&constrained);
    }

    #[test]
    #[should_panic(expected = "value components do not match")]
    fn match_less_general_value_type_fails() {
        // module M = struct let f = 42 end   (f : int)
        // Constrain to: sig val f : int -> int end  -> should fail
        let mut ctx = TestCtx::new();

        let f_id = ctx.id("f");
        let m = ModTerm::Structure(vec![Definition::ValueStr(f_id, Term::Constant(42))]);

        let f_sig = ctx.id("f");
        let int = ctx.int_ty();
        let sig = ModType::Signature(vec![Specification::ValueSig(
            f_sig,
            ctx.mono_scheme(ctx.arrow_ty(int.clone(), int)),
        )]);

        let constrained = ModTerm::Constraint(Box::new(m), sig);
        ctx.type_module(&constrained);
    }

    // -----------------------------------------------------------------------
    // Test 3: More precise type specifications (manifest vs abstract)
    // sig1 has type t = int (manifest), sig2 has type t (abstract)
    // -----------------------------------------------------------------------

    #[test]
    fn match_manifest_against_abstract() {
        // module M = struct type t = int end
        // Constrain to: sig type t end   (abstract, no manifest)
        let mut ctx = TestCtx::new();

        let t_id = ctx.id("t");
        let m = ModTerm::Structure(vec![Definition::TypeStr(
            t_id,
            Kind { arity: 0 },
            DefType {
                params: vec![],
                defbody: ctx.int_ty(),
            },
        )]);

        let t_sig = ctx.id("t");
        let sig = ModType::Signature(vec![Specification::TypeSig(
            t_sig,
            TypeDecl {
                kind: Kind { arity: 0 },
                manifest: None,
            },
        )]);

        let constrained = ModTerm::Constraint(Box::new(m), sig.clone());
        let result_ty = ctx.type_module(&constrained);

        // The result type should be abstract (the constraint's sig)
        match &result_ty {
            ModType::Signature(sigs) => match &sigs[0] {
                Specification::TypeSig(_, decl) => assert!(decl.manifest.is_none()),
                _ => panic!("expected TypeSig"),
            },
            _ => panic!("expected Signature"),
        }
    }

    #[test]
    fn match_manifest_against_same_manifest() {
        // module M = struct type t = int end
        // Constrain to: sig type t = int end  (same manifest)
        let mut ctx = TestCtx::new();

        let t_id = ctx.id("t");
        let m = ModTerm::Structure(vec![Definition::TypeStr(
            t_id,
            Kind { arity: 0 },
            DefType {
                params: vec![],
                defbody: ctx.int_ty(),
            },
        )]);

        let t_sig = ctx.id("t");
        let sig = ModType::Signature(vec![Specification::TypeSig(
            t_sig,
            TypeDecl {
                kind: Kind { arity: 0 },
                manifest: Some(DefType {
                    params: vec![],
                    defbody: ctx.int_ty(),
                }),
            },
        )]);

        let constrained = ModTerm::Constraint(Box::new(m), sig);
        let _ty = ctx.type_module(&constrained);
    }

    #[test]
    #[should_panic(expected = "type components do not match")]
    fn match_manifest_mismatch_fails() {
        // module M = struct type t = int end
        // Constrain to: sig type t = bool end  -> should fail
        let mut ctx = TestCtx::new();

        let t_id = ctx.id("t");
        let m = ModTerm::Structure(vec![Definition::TypeStr(
            t_id,
            Kind { arity: 0 },
            DefType {
                params: vec![],
                defbody: ctx.int_ty(),
            },
        )]);

        let t_sig = ctx.id("t");
        let sig = ModType::Signature(vec![Specification::TypeSig(
            t_sig,
            TypeDecl {
                kind: Kind { arity: 0 },
                manifest: Some(DefType {
                    params: vec![],
                    defbody: ctx.bool_ty(),
                }),
            },
        )]);

        let constrained = ModTerm::Constraint(Box::new(m), sig);
        ctx.type_module(&constrained);
    }

    // -----------------------------------------------------------------------
    // Test 4: Functor contravariance on arguments
    // Provided functor accepts MORE (less restrictive param) than required
    // -----------------------------------------------------------------------

    #[test]
    fn functor_contravariant_args() {
        // F1 = functor(X: sig type t end) struct ... end
        //   F1 accepts any module with a type t
        // We match F1 against a functor type that expects
        //   functor(X: sig type t; val x : int end) sig ... end
        //   which requires MORE from its argument
        // This should succeed: F1 is less restrictive (accepts more)
        let mut ctx = TestCtx::new();

        // F1: functor(X: sig type t end) struct let v = 1 end
        let x_param = ctx.id("X");
        let t_sig = ctx.id("t");
        let v_id = ctx.id("v");

        let f1 = ModTerm::Functor(
            x_param,
            ModType::Signature(vec![Specification::TypeSig(
                t_sig,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )]),
            Box::new(ModTerm::Structure(vec![Definition::ValueStr(
                v_id,
                Term::Constant(1),
            )])),
        );

        // Expected type: functor(X: sig type t; val x : int end) sig val v : int end
        let x_sig = ctx.id("X");
        let t_sig2 = ctx.id("t");
        let x_val_sig = ctx.id("x");
        let v_sig = ctx.id("v");
        let expected_ty = ModType::FunctorType(
            x_sig,
            Box::new(ModType::Signature(vec![
                Specification::TypeSig(
                    t_sig2,
                    TypeDecl {
                        kind: Kind { arity: 0 },
                        manifest: None,
                    },
                ),
                Specification::ValueSig(x_val_sig, ctx.mono_scheme(ctx.int_ty())),
            ])),
            Box::new(ModType::Signature(vec![Specification::ValueSig(
                v_sig,
                ctx.mono_scheme(ctx.int_ty()),
            )])),
        );

        let constrained = ModTerm::Constraint(Box::new(f1), expected_ty);
        let _ty = ctx.type_module(&constrained);
    }

    #[test]
    #[should_panic(expected = "unmatched signature component")]
    fn functor_covariant_args_fails() {
        // F1 = functor(X: sig type t; val x : int end) struct let v = 1 end
        //   F1 requires type t AND val x
        // Match against functor(X: sig type t end) sig ... end
        //   which only provides type t -- F1 needs more
        // This should fail: F1 is MORE restrictive
        let mut ctx = TestCtx::new();

        let x_param = ctx.id("X");
        let t_sig = ctx.id("t");
        let x_val = ctx.id("x");
        let v_id = ctx.id("v");

        let f1 = ModTerm::Functor(
            x_param,
            ModType::Signature(vec![
                Specification::TypeSig(
                    t_sig,
                    TypeDecl {
                        kind: Kind { arity: 0 },
                        manifest: None,
                    },
                ),
                Specification::ValueSig(x_val, ctx.mono_scheme(ctx.int_ty())),
            ]),
            Box::new(ModTerm::Structure(vec![Definition::ValueStr(
                v_id,
                Term::Constant(1),
            )])),
        );

        let x_sig = ctx.id("X");
        let t_sig2 = ctx.id("t");
        let v_sig = ctx.id("v");
        let expected_ty = ModType::FunctorType(
            x_sig,
            Box::new(ModType::Signature(vec![Specification::TypeSig(
                t_sig2,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )])),
            Box::new(ModType::Signature(vec![Specification::ValueSig(
                v_sig,
                ctx.mono_scheme(ctx.int_ty()),
            )])),
        );

        let constrained = ModTerm::Constraint(Box::new(f1), expected_ty);
        ctx.type_module(&constrained);
    }

    // -----------------------------------------------------------------------
    // Test 5: Functor covariance on results
    // Provided functor returns MORE (extra components) than required
    // -----------------------------------------------------------------------

    #[test]
    fn functor_covariant_results() {
        // F = functor(X: sig type t end) struct let v = 1; let w = 2 end
        //   F returns {v, w}
        // Match against functor(X: sig type t end) sig val v : int end
        //   which only requires {v} in the result
        // Should succeed
        let mut ctx = TestCtx::new();

        let x_param = ctx.id("X");
        let t_sig = ctx.id("t");
        let v_id = ctx.id("v");
        let w_id = ctx.id("w");

        let f = ModTerm::Functor(
            x_param,
            ModType::Signature(vec![Specification::TypeSig(
                t_sig,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )]),
            Box::new(ModTerm::Structure(vec![
                Definition::ValueStr(v_id, Term::Constant(1)),
                Definition::ValueStr(w_id, Term::Constant(2)),
            ])),
        );

        let x_sig = ctx.id("X");
        let t_sig2 = ctx.id("t");
        let v_sig = ctx.id("v");
        let expected_ty = ModType::FunctorType(
            x_sig,
            Box::new(ModType::Signature(vec![Specification::TypeSig(
                t_sig2,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )])),
            Box::new(ModType::Signature(vec![Specification::ValueSig(
                v_sig,
                ctx.mono_scheme(ctx.int_ty()),
            )])),
        );

        let constrained = ModTerm::Constraint(Box::new(f), expected_ty);
        let _ty = ctx.type_module(&constrained);
    }

    #[test]
    #[should_panic(expected = "unmatched signature component")]
    fn functor_result_missing_component_fails() {
        // F = functor(X: sig type t end) struct let v = 1 end
        // Match against functor(X: ...) sig val v : int; val w : int end
        //   requires {v, w} but F only returns {v}
        // Should fail
        let mut ctx = TestCtx::new();

        let x_param = ctx.id("X");
        let t_sig = ctx.id("t");
        let v_id = ctx.id("v");

        let f = ModTerm::Functor(
            x_param,
            ModType::Signature(vec![Specification::TypeSig(
                t_sig,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )]),
            Box::new(ModTerm::Structure(vec![Definition::ValueStr(
                v_id,
                Term::Constant(1),
            )])),
        );

        let x_sig = ctx.id("X");
        let t_sig2 = ctx.id("t");
        let v_sig = ctx.id("v");
        let w_sig = ctx.id("w");
        let expected_ty = ModType::FunctorType(
            x_sig,
            Box::new(ModType::Signature(vec![Specification::TypeSig(
                t_sig2,
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            )])),
            Box::new(ModType::Signature(vec![
                Specification::ValueSig(v_sig, ctx.mono_scheme(ctx.int_ty())),
                Specification::ValueSig(w_sig, ctx.mono_scheme(ctx.int_ty())),
            ])),
        );

        let constrained = ModTerm::Constraint(Box::new(f), expected_ty);
        ctx.type_module(&constrained);
    }

    // -----------------------------------------------------------------------
    // Test: Module constraint (sealing / type abstraction)
    // -----------------------------------------------------------------------

    #[test]
    fn constraint_hides_manifest() {
        // module M = (struct type t = int; let x = 42 end : sig type t; val x : t end)
        // After constraint, t is abstract -- M.t ≠ int externally
        let mut ctx = TestCtx::new();

        let t_id = ctx.id("t");
        let x_id = ctx.id("x");

        // The structure has t = int and x : int
        let structure = ModTerm::Structure(vec![
            Definition::TypeStr(
                t_id,
                Kind { arity: 0 },
                DefType {
                    params: vec![],
                    defbody: ctx.int_ty(),
                },
            ),
            Definition::ValueStr(x_id, Term::Constant(42)),
        ]);

        // The constraining signature has abstract t, and val x : t
        let t_sig = ctx.id("t");
        let x_sig = ctx.id("x");
        let sig = ModType::Signature(vec![
            Specification::TypeSig(
                t_sig.clone(),
                TypeDecl {
                    kind: Kind { arity: 0 },
                    manifest: None,
                },
            ),
            Specification::ValueSig(
                x_sig,
                ValType {
                    quantif: vec![],
                    body: SimpleType::Typeconstr(Path::Pident(t_sig), vec![]),
                },
            ),
        ]);

        let constrained = ModTerm::Constraint(Box::new(structure), sig);
        let result = ctx.type_module(&constrained);

        // Result should have abstract type t
        match &result {
            ModType::Signature(sigs) => {
                assert_eq!(sigs.len(), 2);
                match &sigs[0] {
                    Specification::TypeSig(_, decl) => assert!(decl.manifest.is_none()),
                    _ => panic!("expected TypeSig"),
                }
            }
            _ => panic!("expected Signature"),
        }
    }

    // -----------------------------------------------------------------------
    // Test: Strengthening preserves type identity
    // -----------------------------------------------------------------------

    #[test]
    fn strengthening_preserves_type_identity() {
        // module M = struct type t = int end
        // module N = M
        // N.t should be equal to M.t (strengthening makes it manifest = M.t)
        let mut ctx = TestCtx::new();

        let t_id = ctx.id("t");
        let m_struct = ModTerm::Structure(vec![Definition::TypeStr(
            t_id,
            Kind { arity: 0 },
            DefType {
                params: vec![],
                defbody: ctx.int_ty(),
            },
        )]);
        let m_ty = ctx.type_module(&m_struct);

        let m_id = ctx.id("M");
        let env2 = env::add_module(&m_id, m_ty, &ctx.env);

        // module N = M  (just a reference to M)
        let n_def = ModTerm::Longident(Path::Pident(m_id));
        let n_ty = ctx.type_module_in(&env2, &n_def);

        // N's type should be strengthened: type t = M.t (which is manifest to int)
        match &n_ty {
            ModType::Signature(sig) => match &sig[0] {
                Specification::TypeSig(_, decl) => {
                    assert!(
                        decl.manifest.is_some(),
                        "strengthening should make type manifest"
                    );
                }
                _ => panic!("expected TypeSig"),
            },
            _ => panic!("expected Signature"),
        }
    }

    // -----------------------------------------------------------------------
    // Test: Let polymorphism in core language
    // -----------------------------------------------------------------------

    #[test]
    fn let_polymorphism() {
        // module M = struct
        //   let apply = fun f -> fun x -> f x
        // end
        // apply should have type ('a -> 'b) -> 'a -> 'b
        let mut ctx = TestCtx::new();

        let apply_id = ctx.id("apply");
        let f_id = ctx.id("f");
        let x_id = ctx.id("x");

        let m = ModTerm::Structure(vec![Definition::ValueStr(
            apply_id,
            Term::Function(
                f_id.clone(),
                Box::new(Term::Function(
                    x_id.clone(),
                    Box::new(Term::Apply(
                        Box::new(Term::Longident(Path::Pident(f_id))),
                        Box::new(Term::Longident(Path::Pident(x_id))),
                    )),
                )),
            ),
        )]);

        let mty = ctx.type_module(&m);
        match &mty {
            ModType::Signature(sig) => match &sig[0] {
                Specification::ValueSig(_, vty) => {
                    // Should be polymorphic with 2 quantified variables
                    assert_eq!(vty.quantif.len(), 2);
                }
                _ => panic!("expected ValueSig"),
            },
            _ => panic!("expected Signature"),
        }
    }

    // -----------------------------------------------------------------------
    // Test: Nested modules
    // -----------------------------------------------------------------------

    #[test]
    fn nested_modules() {
        // module Outer = struct
        //   module Inner = struct
        //     type t = int
        //     let x = 1
        //   end
        // end
        let mut ctx = TestCtx::new();

        let inner_id = ctx.id("Inner");
        let t_id = ctx.id("t");
        let x_id = ctx.id("x");

        let inner = ModTerm::Structure(vec![
            Definition::TypeStr(
                t_id,
                Kind { arity: 0 },
                DefType {
                    params: vec![],
                    defbody: ctx.int_ty(),
                },
            ),
            Definition::ValueStr(x_id, Term::Constant(1)),
        ]);

        let outer = ModTerm::Structure(vec![Definition::ModuleStr(inner_id, inner)]);
        let outer_ty = ctx.type_module(&outer);

        match &outer_ty {
            ModType::Signature(sig) => {
                assert_eq!(sig.len(), 1);
                match &sig[0] {
                    Specification::ModuleSig(_, inner_mty) => match inner_mty {
                        ModType::Signature(inner_sig) => assert_eq!(inner_sig.len(), 2),
                        _ => panic!("expected inner Signature"),
                    },
                    _ => panic!("expected ModuleSig"),
                }
            }
            _ => panic!("expected Signature"),
        }
    }
}
