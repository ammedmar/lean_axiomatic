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

## Blueprint

`blueprint/` is a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
for this formalization, in the style of the
[PFR blueprint](https://teorth.github.io/pfr/blueprint/): the paper's text,
labels and numbering, with every result linked to its Lean declarations and a
dependency graph coloured by formalization status.

- `blueprint/src/content.tex` is generated from `paper/sec/*.tex` by
  `blueprint/tools/build_content.py` (run from this folder:
  `python3 blueprint/tools/build_content.py paper/sec blueprint/src/content.tex`).
  Its header lists every change made to the paper's text. Edit the script, not
  `content.tex`, so that the blueprint can be regenerated when the paper changes.
- `blueprint/src/formalization.tex` is the last chapter, "Notes on the
  formalization": the coefficient form of the main theorem, the modelling
  choices D1–D6 of the bridge, and the proof of the canonical identity.
- `blueprint/src/macros/` holds the paper's macros (`common.tex`), with the few
  that plasTeX cannot read in `print.tex` and their web versions in `web.tex`.
- Nodes added by the blueprint (the paper's definitions, the classification of
  Section 7, the independence of Section 8, the formalization notes) are
  numbered by letters (Definition 2.A) so that the paper's numbers are unchanged.
  Equation labels containing `_` are written with `-` (plasTeX cannot read them).

Building (needs `pip install leanblueprint`, Graphviz and a TeX distribution):

```sh
leanblueprint pdf          # blueprint/print/print.pdf
leanblueprint web          # blueprint/web/index.html
leanblueprint checkdecls   # every \lean{...} name exists (needs lake build)
leanblueprint serve        # http://localhost:8000
```

`python3 blueprint/tools/deps.py .` (after `lake build`) compares the `\uses`
of the blueprint with the references between Lean declarations, read from the
`.ilean` files, and checks the `\lean` names without loading Lean.

`docgen/` is a separate Lake project for the API documentation, with doc-gen4
pinned to `v4.34.1`, so that doc-gen4 is not a dependency of the formalization.
It is not initialised: `lake update` there clones doc-gen4 and four small
packages into `../.lean-packages`; then `lake build LeanAxiomatic:docs`.

The GitHub workflow `.github/workflows/blueprint.yml` and the home page
`home_page/` build and deploy the blueprint, its pdf and the API documentation
to GitHub Pages. They do nothing until the repository is pushed and Pages is
enabled (Settings → Pages → Source: GitHub Actions).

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
