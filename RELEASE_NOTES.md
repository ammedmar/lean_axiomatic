# Release notes

A release is a pair of tags with the same name: one in this repository and one
in the paper's repository, <https://github.com/ammedmar/axiomatic>. The tag
here certifies the statements of the paper at the tag there. Tags are never
moved; a later version of the paper or of the formalization gets a new pair
of tags.

## formalized-r2

Release date: 12 December 2026.

### What is certified

The paper *An axiomatic characterization of Steenrod's cup-i products* at
commit `db9a07fcf1459bfac8c646c2ab9fad2478523e40` of
<https://github.com/ammedmar/axiomatic> (tag `formalized-r2` there), dated
December 12, 2026. It differs from the commit certified by `formalized-r1`
only in its date and in the subsection "Formalization" of the outline: the tag
named there is `formalized-r2`; a sentence says that being simplicial is
formalized as the property of preserving normalized cochains and that the
independence of the axioms relies on computations checked by compiled
evaluation (`native_decide`); and the blueprint is described as relating the
statements of the paper, except those of `s:others`, to their formal
counterparts. No mathematical statement of the paper changed.

No definition, statement or proof of the library changed; only comments and
docstrings in `LeanAxiomatic/` did. What is formalized is as described for
`formalized-r1` below; what is not formalized is listed more completely in
"What is not certified" in `README.md`.

### Why a second release

In `formalized-r1` the trust policy recognized the axioms recorded by
`native_decide` by their names. A hand-written axiom with a name of the same
shape, placed in `LeanAxiomatic/Examples/NonIrreducible.lean`, was therefore
accepted for the two results on the independence of the axioms. No such axiom
was present in `formalized-r1`, and the check of the main theorem was not
affected (it allows no axiom besides the three standard ones), but the policy
did not exclude one, so the check for the independence results was weaker than
the release notes said.

### Changes

- **Trust policy.** An axiom is now accepted for what it says, not for its
  name. `TrustPolicy.lean` lists the six results proved by `native_decide`;
  for each it checks that the recorded axiom states `e = true` for a closed
  Boolean expression `e` and evaluates `e` again
  (`verify_native_decide`, defined in `TrustPolicy/Commands.lean`).
- **Scope of the policy.** In `formalized-r1` the policy checked 19 named
  results. It now checks every declaration of every module of `LeanAxiomatic`
  (`assert_library_axioms`): only the three standard axioms, except in
  `Examples/NonIrreducible.lean` and `Examples/Main.lean`, where the six
  axioms above are also allowed. The 19 named lines are kept.
- **Compiled code.** `native_decide` trusts that compiled code agrees with the
  definitions. The policy rejects the known ways of breaking this in the
  library (`unsafe`, `partial`, `opaque`, `implemented_by`, `extern`, `init`,
  `csimp`) and requires that the library import only itself and Mathlib
  (`assert_library_imports`). The list is not claimed to be complete.
- **Two checks outside Lean's elaborator**, in CI on every push: a replay of
  the library in Lean's kernel by a separate program (`leanchecker`), and a
  scan of the library's sources (`scripts/check_sources.py`) for programs that
  run during elaboration and the other constructs the policy excludes. The
  README states what the three checks establish together and what they assume
  ("What the trust policy guarantees").
- **Tests of the policy.** `TrustPolicy/Tests.lean` declares forged axioms and
  compiler overrides and checks that the policy rejects them.
- **Count of the computations.** `native_decide` is used six times, not four
  as the notes of `formalized-r1` and a source comment said. The independence
  of the axioms depends on four of the six.
- **Ledger.** The four definitions that express the main statements are
  labelled "statement" instead of "stated", which the ledger defines as
  "proof is `sorry`". No result was or is unproved.
- **Disclosure of modelling choices.** The README and the blueprint now say
  that a Lean cochain is a function on the simplices of all dimensions (the
  product over degrees, not the direct sum) and that the statements quantify
  over (semi-)simplicial sets in Lean's lowest universe; neither affects the
  theorems about constructions. The README list of what is not certified is
  completed (chain complexes of `st:chains_functor_equivalence`, cup-i
  coproducts, the Koszul and Hopf algebra description, the Remark of
  `s:statement`, the three results of `s:others`).
- **Stale text.** Docstrings in `MainBridge.lean` described the axioms as a
  deviation from the paper; the paper states them on the standard simplices,
  as Lean does. Two phrases attributed to the paper are replaced by the
  paper's words. References to `sec/preliminaries.tex`, which is not part of
  the compiled paper, are replaced by references to the paper's sections.
  The blueprint note on the ComCH computations names all six lemmas.
- **Paper version.** `README.md`, `CITATION.cff` and `LEDGER.md` name the new
  commit of the paper, and `blueprint/src/content.tex` is regenerated from it.
- **Site.** The home page describes the release and names the tag and commit
  it was built from; the title page of the blueprint pdf names the release
  instead of the day of compilation.
- **CI.** Only the run for a release tag holds the permissions to deploy to
  GitHub Pages; all other runs have read access only.

### Checks

As for `formalized-r1`, with the corrected statement: the independence of the
axioms depends, besides the three standard axioms, on four of the six axioms
recorded by `native_decide` in `LeanAxiomatic/Examples/NonIrreducible.lean`,
and the two lemmas for the displayed chains, on which nothing depends, use the
remaining two. Every declaration outside `Examples/NonIrreducible.lean` and
`Examples/Main.lean`, `main_theorem` and `main_theorem_bridge` among them,
depends only on the three standard axioms; the declarations of those two
modules depend in addition only on the six `native_decide` axioms.

## formalized-r1

Release date: 11 December 2026.

### What is certified

The paper *An axiomatic characterization of Steenrod's cup-i products* at
commit `1ffa2135439019adbe939bf5196d1d4685598ddf` of
<https://github.com/ammedmar/axiomatic> (tag `formalized-r1` there).

### Versions

Lean 4 and Mathlib, both at version v4.34.1 (`lean-toolchain`,
`lakefile.toml`, `lake-manifest.json`). Every dependency is pinned.

### Formalized

- **The main theorem** (`ss:main_theorem`): there is up to isomorphism only
  one non-zero, irreducible and free semi-simplicial cup-i construction, and
  it is simplicial. It is stated in the paper's language (`MainTheoremBridge`
  in `LeanAxiomatic/MainBridge.lean`, proved as `main_theorem_bridge`) and in
  coefficient form (`MainTheorem` in `LeanAxiomatic/Main.lean`, proved as
  `main_theorem`), together with the results of Sections 3 to 7 on which the
  proof depends.
- **The independence of the axioms** (`s:examples`): `IndependenceOfAxioms`
  in `LeanAxiomatic/Independence.lean`, proved as `independence_of_axioms`.
- **The complex `W`** of Section 2.1, its automorphisms, and the equivalence
  of the definitions used in the statement with the paper's definitions in
  terms of `W` (`LeanAxiomatic/W.lean`, `LeanAxiomatic/Bridge/WStructure.lean`).
- `t:irreducible_implies_simplicial` and both directions of
  `l:simplicial_from_semisimplicial`.

`LEDGER.md` lists every result of the paper with its Lean declaration and
status. The blueprint relates each statement of the paper to its formal
counterpart.

### Not formalized

- The comparison with other constructions (`s:others` and the section on
  operads): Steenrod's and Real's formulas and the recursive description.
- The tensor product `W ⊗_{F[Σ₂]} A^{⊗2}` as a chain complex; the chain maps
  out of it are formalized in curried form.
- The chain complexes of `st:chains_functor_equivalence`; the bijection on
  simplices and the face relation behind it are formalized.
- The identification of simplicial constructions with a subclass of the
  semi-simplicial ones; "simplicial" is formalized as the property that the
  products preserve normalized cochains.

See "What is not certified" in `README.md`.

### Checks

- The build has no `sorry` and no warnings (`lake build --wfail`), and the
  linters pass (`lake lint`).
- The main theorem, in both forms, depends only on Lean's three standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`). This is enforced by
  `TrustPolicy.lean` at every build.
- The independence of the axioms depends in addition on the axioms recorded
  by `native_decide` for four finite computations in
  `LeanAxiomatic/Examples/NonIrreducible.lean`, which reproduce the ComCH
  computations of the paper. Nothing in the main theorem depends on them.
  (Correction, made after the release: that file contains six `native_decide`
  computations. The independence of the axioms depends on four of them;
  nothing depends on the other two, which check the two chains displayed in
  the paper.)

### Differences from the paper's proofs

Lean certifies the statements; the formal proofs follow the paper's but need
not coincide with them. Two differences of organization:

- `st:transposing` (Lemma 8.4). The paper checks the defining identity of the
  modified construction in five cases. The formal proof writes the modified
  construction as `Δ + dg` and uses `d(dg) = 0`
  (`LeanAxiomatic/Examples/NonIrreducible.lean`).
- The defining identity of the canonical construction, which the paper cites
  from an earlier article, is proved directly (blueprint, "Notes on the
  formalization").
