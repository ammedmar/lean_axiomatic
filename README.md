# lean_axiomatic

A Lean 4 / mathlib project for the axiomatic characterization of cup-i products.

The first file is `LeanAxiomatic/W.lean`. It defines the chain complex W over
F₂, using the basis e, T e in every nonnegative degree, and proves that its
boundary squares to zero.

Open this folder in VSCodium and open `LeanAxiomatic/W.lean`. The Lean 4
extension is required. Use **Lean 4: Toggle Infoview** from the Command Palette
to see the proof state, then place the cursor on each line of `boundary_sq`.

To check the project from a terminal in this folder:

```sh
lake build
```

Lean and mathlib are both pinned to version 4.34.1 (see `lean-toolchain` and `lakefile.toml`).

Dependencies (mathlib and its own dependencies) are not stored in this
project. They live in the shared folder `../.lean-packages`, set by
`packagesDir` in `lakefile.toml`, and are used by every Lean project in
the parent `lean/` folder. All those projects must therefore use the same
mathlib version, and should be upgraded together. A project that needs a
different version should be given its own `packagesDir`.

-

## Paper version

The formalization follows the revised manuscript *An axiomatic characterization
of Steenrod's cup-i products* of 14 November 2026, a copy of which is in `paper/`
(not version controlled here). This revision states irreducibility and freeness
on the standard semi-simplices, proves `l:dual_axioms` (2) without extra
hypotheses, and corrects `sec/examples.tex` accordingly. It supersedes commit
`d35c41b` ("Sent to PEMS", tag `arXiv6`) of the paper's repository, which the
formalization followed until 12 November 2026. References to sections, lemmas,
and equations in this project are to the revised version. Record the paper's
commit here once the revision is committed, and update this paragraph whenever
a later version is adopted.

## Proof policy

- Every completed theorem is checked with `#print axioms`; it may depend only
  on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `native_decide` is not used, with one exception. It evaluates a decidable
  statement with compiled code instead of Lean's kernel, and records each such
  evaluation as an extra axiom (named `…._native.native_decide.ax_…`).
  Exception: the finite computations of the independence of the axioms
  (`sec/examples.tex`, the ComCH computation of `Δ̃_0[3]` and `Δ̃_0[4]`), in
  `LeanAxiomatic/Examples/NonIrreducible.lean` only. These are the four lemmas
  marked **proved (native_decide)** in `LEDGER.md`, together with the results
  depending on them, including `independence_of_axioms`. `native_decide` must
  never enter the dependencies of `main_theorem` or `main_theorem_bridge`,
  which depend only on the three standard axioms.
- `sorry` is allowed during development only for statements listed as open in
  the progress ledger. Before a milestone is declared complete, the build
  must pass with no warnings.

Parts of this project were developed with the assistance of Claude and ChatGPT.
