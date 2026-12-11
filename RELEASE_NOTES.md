# Release notes

A release is a pair of tags with the same name: one in this repository and one
in the paper's repository, <https://github.com/ammedmar/axiomatic>. The tag
here certifies the statements of the paper at the tag there. Tags are never
moved; a later version of the paper gets a new pair of tags.

## formalized-r1

Release date: set on the day of the release.

### What is certified

The paper *An axiomatic characterization of Steenrod's cup-i products* at
commit `49fe1d3dcfab343192402a0a7cfd76c053f8e467` of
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
