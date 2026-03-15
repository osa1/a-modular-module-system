This repo implements a simplified version of the paper ["A modular module
system"][1], in Rust.

The initial implementation is done by an AI, based on the paper. It's then
fixed, tested, updated with my assistance. I also documented some of the code
based on my understanding of the paper and experimentation.

The main simplification is that we don't have traits for the module and core
languages in the paper. The paper defines signatures for these languages, and
then provides one implementation for the module language and two
implementations for the core languages (a mini ML and mini C). Instead we
implement the module language directly, and only implement mini ML. We also
don't implement parsing so the core language type checking is not used. I'm
mainly interested in the module system so that's where we focus.

The directory `ocaml_examples` contains OCaml code that demonstrates module
matching: when constraining a module (`(m1 : mty)`, `ModTerm.Constraint` in the
AST) or applying a functor to a module (`m2(m1)`, `ModTerm.Apply` in the AST),
`m1` is matched structurally, allowing some form of subtyping. For each kind of
thing this allows, we have an OCaml test in this directory, and some tests in
the Rust implementation (in `main.rs`)

I discovered it a bit too late, but there's also a reference implementation in
OCaml [here][2], and a git repo with the same code [here][3].

[1]: https://caml.inria.fr/pub/papers/xleroy-modular_modules-jfp.pdf
[2]: https://xavierleroy.org/publi/modular-modules-appendix/
[3]: https://github.com/namin/modmod
