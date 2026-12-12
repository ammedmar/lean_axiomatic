# lean_axiomatic

A Lean 4 / Mathlib formalization of the main theorem of *An axiomatic
characterization of Steenrod's cup-i products*: there is up to isomorphism only
one non-zero, irreducible and free semi-simplicial cup-i construction, and it
is simplicial.

To check the project from a terminal in this folder:

```sh
lake build
```

Lean and Mathlib are both pinned to version 4.34.1 (see `lean-toolchain`,
`lakefile.toml` and `lake-manifest.json`). How the project is built, checked
and published is described in
[Building, checking and publishing](#building-checking-and-publishing).

## What is certified

The project has two layers. To trust a result, read its statement file against
the paper; the proofs are checked by Lean.

**Layer 1: the main theorem.** Depends only on Lean's three standard axioms.

| Result | Statement (read this) | Proof |
| --- | --- | --- |
| Main theorem in the paper's language (`ss:main_theorem`): cup-i product structures on the cochains of semi-simplicial sets, natural in the semi-simplicial set | `MainTheoremBridge` in `LeanAxiomatic/MainBridge.lean`, with the definitions of `Bridge/SemiSimplicial.lean`, `Bridge/Faces.lean` and `Bridge/Cochains.lean` | `main_theorem_bridge` in `Bridge/Main.lean` |
| The same in coefficients (`ss:axioms_revisited`): families `Δ_i[n]` in `P(Δⁿ)^{⊗2}` | `MainTheorem` in `LeanAxiomatic/Main.lean` | `main_theorem` in `MainTheorem.lean` |

The first row is the certificate; it does not depend on the definitions of the
second. The second row is the form in which the theorem is proved, and the
bridge (`LeanAxiomatic/Bridge/`) proves that the two formulations correspond
bijectively.

**Layer 2: the independence of the axioms** (`s:examples`). Statement:
`LeanAxiomatic/Independence.lean`; proof: `LeanAxiomatic/Examples/`. The
finite computations in `Examples/NonIrreducible.lean` are evaluated with
`native_decide`, that is by Lean's compiler and not by its kernel (see
[Proof policy](#proof-policy)). Nothing in layer 1 depends on layer 2.

**Peripheral.** `LeanAxiomatic/IrreducibleSimplicial.lean` proves
`t:irreducible_implies_simplicial` in coefficient form (every irreducible
construction is simplicial), from the three standard axioms. As in the paper,
the proof of the main theorem does not use it. `LeanAxiomatic/Supplements.lean` restates it in the paper's
language and completes `l:simplicial_from_semisimplicial` with its converse
direction (a simplicial construction satisfies the codegeneracy criterion).

**The complex `W`** (§2.1 of the paper). `LeanAxiomatic/W.lean` defines `W`,
proves that it is a resolution of `F₂` and that its automorphism group is
`∏_ℕ Σ₂` (`W.autEquiv`). `LeanAxiomatic/Bridge/WStructure.lean` proves that the
definitions used in `MainBridge.lean` are the unpacking of the paper's: chain
maps `W ⊗_{F[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` correspond bijectively to the products
`∪_i` with their defining identity (`wStructureEquiv`), and two constructions
are isomorphic if and only if an automorphism of `W` carries one to the other
(`CupIConstruction.isIsomorphic_iff_exists_aut`). `MainBridge.lean` does not
depend on these files. Standard axioms only.

`LeanAxiomatic/Sanity.lean` checks small cases of the definitions against
formulas one knows by hand (for example `Δᶜⁿ_0[n]` is the Alexander–Whitney
diagonal for `n ≤ 2`).

### What is not certified

- **The tensor product `W ⊗_{F[Σ₂]} A^{⊗2}` as a complex.** The complex `W`,
  its automorphisms, and the equivalence between the paper's chain maps
  `W ⊗_{F[Σ₂]} A^{⊗2} → A` and the unpacked products `∪_i` are certified (see
  "The complex `W`" above), with the chain map in curried form: a family of
  maps from `W_i` to the bilinear maps on `A`, balanced for `T`, preserving
  degrees and commuting with the differentials. The tensor product of
  complexes itself is not constructed.
- **Simplicial constructions as a subclass.** The theorem is about
  semi-simplicial constructions. "Simplicial" is the property that the
  products preserve normalized cochains on every simplicial set
  (`CupIConstruction.IsSimplicial`); the sentence of the paper identifying
  simplicial constructions with such semi-simplicial ones is not formalized.
- **The chain complexes of `st:chains_functor_equivalence`.** The bijection on
  simplices and the face relation behind it are certified; the isomorphism of
  functors to chain complexes is not stated.
- **The cup-i coproducts of `s:reformulation`.** The passage from products on
  cochains to the chains `Δ_i[n]` is certified directly
  (`Bridge/Correspondence.lean`); the cup-i coproduct structures and the
  hom-tensor adjunction through which the paper describes it are not
  formalized.
- **The Koszul and Hopf algebra description of `P(Δⁿ)`** in `s:irreducible`.
  The results of that section are certified in terms of partition chains and
  the augmented boundary; the Koszul complex and the Hopf algebra structure
  in which the paper phrases them are not formalized, and "largest
  subcomplex" in `st:augmented_partition_subcomplex` is certified as the
  characterization of the irreducible chains with irreducible boundary.
- **The Remark of `s:statement`** (irreducibility and freeness fail on a
  general `X`). Its example is described in a docstring of `MainBridge.lean`
  and is not a Lean statement.
- **The comparison with other constructions**: Steenrod's original formulas
  and the operadic descriptions (`s:others`, the last section of the paper). Their
  three results (`t:steenrod cup-i`, the theorem on the Alexander–Whitney and
  Eilenberg–Zilber formulas, and the lemma of the section on operads) have no
  Lean counterpart.
- **Universes and the size of the cochains.** The statements quantify over
  semi-simplicial and simplicial sets whose simplices form sets in Lean's
  lowest universe (`SemiSSet.{0}`, `SSet.{0}`), which contains every `Δⁿ`. A
  cochain is a function on the simplices of all dimensions, so `Cochain X` is
  the product over all degrees, not the paper's direct sum. A natural
  construction is determined by its values on the `Δⁿ`, so neither choice
  affects the theorems about constructions.
- **The paper's proofs as written.** Lean certifies the statements, by proofs
  that follow the paper's but need not coincide with them line by line.

`LEDGER.md` lists every result of the paper with its Lean declaration and
status, including what is deferred.

## Blueprint

`blueprint/` is a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
for this formalization, in the style of the
[PFR blueprint](https://teorth.github.io/pfr/blueprint/): the paper's text,
labels and numbering, with every formalized result linked to its Lean
declarations and a dependency graph coloured by formalization status. The
results of `s:others` are shown without a Lean
counterpart.

- `blueprint/src/content.tex` is generated from the paper's `sec/*.tex` by
  `blueprint/tools/build_content.py`. The script takes the path of a git
  checkout of the paper's repository at the commit given under
  [Paper version](#paper-version); the paper is not kept inside this
  repository. For example, with the paper cloned next to this folder:

  ```sh
  git clone https://github.com/ammedmar/axiomatic ../axiomatic   # once
  git -C ../axiomatic checkout db9a07f
  python3 blueprint/tools/build_content.py ../axiomatic blueprint/src/content.tex
  ```

  The header of `content.tex` records the paper's commit and lists every
  change made to the paper's text. Edit the script, not `content.tex`, so that
  the blueprint can be regenerated when the paper changes.
- `blueprint/src/bibliography.tex` is the paper's bibliography, generated with
  BibTeX (style `alpha`) from the paper's `aux/*.bib`.
- `blueprint/src/formalization.tex` is the last chapter, "Notes on the
  formalization": the coefficient form of the main theorem, the modelling
  choices D1–D6 of the bridge, the proof of the canonical identity, and the
  comparison of the unpacked definitions with those in terms of `W`.
- `blueprint/src/macros/` holds the paper's macros (`common.tex`), with the few
  that plasTeX cannot read in `print.tex` and their web versions in `web.tex`.
- Nodes added by the blueprint (the paper's definitions, the classification of
  Section 7, the independence of Section 8, the formalization notes) are
  numbered by letters (Definition 2.A) so that the paper's numbers are unchanged.
  Equation labels containing `_` are written with `-` (plasTeX cannot read them).

Building (needs leanblueprint, Graphviz and a TeX distribution; see
[Building, checking and publishing](#building-checking-and-publishing)):

```sh
leanblueprint pdf          # blueprint/print/print.pdf
leanblueprint web          # blueprint/web/index.html
leanblueprint checkdecls   # every \lean{...} name exists (needs lake build)
leanblueprint serve        # http://localhost:8000
```

`python3 blueprint/tools/deps.py .` (after `lake build`) compares the `\uses`
of the blueprint with the references between Lean declarations, read from the
`.ilean` files, and checks the `\lean` names without loading Lean.

`docgen/` is a separate Lake project for building the API documentation
locally, with doc-gen4 pinned to `v4.34.1` (`docgen/lake-manifest.json`), so
that doc-gen4 is not a dependency of the formalization. From `docgen/`:

```sh
lake build LeanAxiomatic:docs TrustPolicy:docs   # .lake/build/doc/index.html
python3 -m http.server -d .lake/build/doc        # then open http://localhost:8000
```

The first build also documents Mathlib and is long; later builds only redo this
project. On GitHub the documentation is built by the workflow, which does not
use this folder.

## Paper version

The formalization follows the paper *An axiomatic characterization of
Steenrod's cup-i products* at commit

    db9a07fcf1459bfac8c646c2ab9fad2478523e40

of its repository <https://github.com/ammedmar/axiomatic>. The blueprint
(`blueprint/src/content.tex`) is generated from that commit, and references to
sections, lemmas and equations in this project are to it.

This version of the paper states irreducibility and freeness on the standard
semi-simplices, proves `l:dual_axioms` (2) without extra hypotheses, and
corrects `sec/examples.tex` accordingly. It supersedes commit `d35c41b`
("Sent to PEMS", July 2026) of the paper's repository, which the formalization
followed until 12 November 2026, when commit `27e5945` of this repository
restated irreducibility and freeness on the standard semi-simplices. It
differs from the commit `1ffa213` certified by `formalized-r1` only in the
paper's date and in the subsection
"Formalization" of its outline, which now names the tag `formalized-r2`, says
that "simplicial" is formalized as a property and that the independence of
the axioms relies on `native_decide`, and excepts `s:others` from the
statements that have formal counterparts.

Releases are pairs of tags with the same name, one in each repository: the tag
`formalized-r2` of this repository certifies the statements of the paper at
the tag `formalized-r2` of the paper's repository, and likewise for the
earlier pair `formalized-r1` (see `RELEASE_NOTES.md`). Tags are never moved; a
later release gets a new pair of tags, also when only one of the two
repositories changes in substance.
Update this section, `CITATION.cff` and `RELEASE_NOTES.md` whenever a later
version of the paper is adopted.

Licence: Apache-2.0 (`LICENSE`). To cite the formalization, see `CITATION.cff`.

## Proof policy

- Every completed theorem is checked with `#print axioms`; it may depend only
  on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- This is checked by the machine for every declaration of the library, not
  only for the main results: `TrustPolicy.lean` states the policy as commands,
  and `lake build` (and `lake test`) fails if any declaration of any module of
  `LeanAxiomatic` depends on an axiom the policy does not allow for it. The
  main results are, in addition, listed there one by one.
- `native_decide` is not used, with one exception. It evaluates a decidable
  statement with compiled code instead of Lean's kernel, and records each such
  evaluation as an extra axiom (named `…._native.native_decide.ax_…`).
  Exception: the finite computations of the independence of the axioms
  (`sec/examples.tex`, the ComCH computation of `Δ̃_0[3]` and `Δ̃_0[4]`), in
  `LeanAxiomatic/Examples/NonIrreducible.lean` only. There are six such
  computations: four lemmas on which `independence_of_axioms` depends
  (`transposedCanonical_zero_three_apply`,
  `isFree_transposedCanonical_zero_three`,
  `isFree_transposedCanonical_zero_four`,
  `codegeneracyPush_transposedCanonical`), and two lemmas on which nothing
  depends, checking the two chains printed in the paper
  (`transposedCanonical_zero_three_eq`, `transposedCanonical_zero_four_eq`).
  They and the results depending on them are marked
  **proved (native_decide)** in `LEDGER.md`. `native_decide` must never enter
  the dependencies of `main_theorem` or `main_theorem_bridge`, which depend
  only on the three standard axioms.
- An axiom is never accepted because of its name. Lean does not record who
  added an axiom, and anyone can write `axiom` with a name of the shape
  `native_decide` uses. For each of the six computations the trust policy
  therefore checks that the recorded axiom states `e = true` for a closed
  Boolean expression `e`, and evaluates `e` again. Any other axiom in a
  declaration of the library fails the trust policy.
- The library contains no program that runs during elaboration (no `macro`,
  `elab`, `syntax`, `run_cmd`, `initialize`), sets no option besides
  `linter.style.native` and `quotPrecheck`, uses none of `unsafe`, `partial`,
  `opaque`, `implemented_by`, `extern`, `init`, `csimp`, and imports only
  itself and Mathlib. What these rules are for, and how each is checked, is in
  [What the trust policy guarantees](#what-the-trust-policy-guarantees).
- `sorry` is allowed during development only for statements listed as open in
  the progress ledger. Before a milestone is declared complete, the build
  must pass with no warnings.

## Building, checking and publishing

### Checks

All checks below run in GitHub CI on every push (see [GitHub](#github)); the
commands are for building locally with Mathlib installed.

| Command | What it checks |
| --- | --- |
| `lake build` | Every proof, and the trust policy (`TrustPolicy.lean`). `lake build --wfail` also fails on warnings. |
| `lake test` | The trust policy alone. |
| `lake lint` | The Batteries/Mathlib environment linters (documentation, `simp` lemmas, unused arguments, …). |
| `lake env leanchecker LeanAxiomatic` | Every declaration of the library, replayed in Lean's kernel by a separate program. |
| `python3 scripts/check_sources.py` | The library's sources contain no construct the trust policy excludes. |
| `lake exe checkdecls blueprint/lean_decls` | Every Lean name cited in the blueprint exists (after `leanblueprint web`). |

### What the trust policy guarantees

Three checks run on every push. They are independent programs, and each covers
what the others cannot.

| Check | Runs in | What it establishes |
| --- | --- | --- |
| `TrustPolicy.lean` (`lake build`, `lake test`) | Lean's elaborator, after the library | The axioms of every declaration of the library, and the six `native_decide` evaluations, repeated |
| `lake env leanchecker LeanAxiomatic` | A separate program shipped with Lean | Every declaration in the library's compiled files is accepted by Lean's kernel |
| `python3 scripts/check_sources.py` | Python, on the text of the sources | The library's files contain none of the constructs listed below |

**`TrustPolicy.lean`** (commands defined in `TrustPolicy/Commands.lean`):

1. `verify_native_decide in M: l₁ … l₆` lists the six results proved by
   `native_decide`, checks the form of the axiom each one records, and repeats
   the evaluation.
2. `assert_library_axioms LeanAxiomatic plus native_decide in M₁ M₂` checks
   every declaration of the library: outside the two modules named, only the
   three standard axioms; inside them, in addition, only the six axioms
   accepted in part 1. It also rejects the known ways of making compiled code
   differ from the definitions: `unsafe`, `partial` and `opaque` declarations
   and the attributes `implemented_by`, `extern`, `init` and `csimp`. Its
   message, with the numbers of declarations, modules and evaluations, is
   fixed in the file by `#guard_msgs`, so these numbers must be updated when
   the library gains or loses a declaration. `assert_library_imports
   LeanAxiomatic only Mathlib` checks that the library imports only itself and
   Mathlib.
3. `assert_axioms T` (only the three standard axioms) and
   `assert_axioms T plus native_decide in M` (in addition, the axioms accepted
   in part 1), one line per main result. Add a line for a new final result; to
   tighten the policy, delete the `plus …` clause (the build says when a
   clause is no longer needed).

`TrustPolicy/Tests.lean` checks the policy itself: it declares forged axioms
(among them one with the name of a `native_decide` record), compiler overrides
by `implemented_by` and by `init`, and an attempt to mark an axiom as accepted
by hand, and checks that the commands reject them.

**Limits of `TrustPolicy.lean`, and what covers them.** The policy is a Lean
program run by the process that elaborates the library. Two things are beyond
it.

- *A library file that runs its own program during elaboration* could
  redefine the policy's commands, or add a declaration without the kernel
  checking it. The source scan excludes such programs from the library: it
  fails on `macro`, `elab`, `syntax`, `run_cmd`, `initialize`, `attribute`,
  `#eval`, any use of Lean's metaprogramming library, any option other than
  `linter.style.native` and `quotPrecheck`, any import outside the library and
  Mathlib, and on `axiom`, `sorry` and the compiler overrides above. The kernel
  replay, which does not go through the elaborator, rejects a declaration that
  the kernel was made to skip.
- *Agreement of compiled code with the definitions.* `native_decide` trusts
  that the compiler evaluates the statement as defined. The lists of overrides
  in the policy and in the source scan contain the mechanisms known to the
  author; they are not claimed to be complete. This matters only for the six
  computations: nothing else in the library uses compiled evaluation.

**What the three checks establish together.** For the sources at a given
commit, under the assumptions below:

- every declaration of `LeanAxiomatic` is accepted by Lean's kernel;
- `main_theorem`, `main_theorem_bridge` and every other declaration outside
  `Examples/NonIrreducible.lean` and `Examples/Main.lean` depend only on
  `propext`, `Classical.choice` and `Quot.sound`. For these results compiled
  evaluation plays no role;
- the declarations of those two modules depend, in addition, only on six
  axioms, each stating `e = true` for a closed Boolean expression `e` that
  Lean's compiler evaluates to `true`.

**Assumptions.** Lean's kernel is correct. Lean's compiler evaluates the six
expressions correctly. The compiled files of Lean and Mathlib, as downloaded
at the pinned versions, are what their sources produce (Mathlib is loaded, not
replayed). The files under `TrustPolicy/`, `scripts/` and `.github/` are as
published: they are short and are meant to be read. The checks are designed to
catch mistakes and to make the claims above reproducible; they are not a
defence against someone who can also change those files. They say nothing
about whether the Lean statements express the paper's statements; that
comparison is for a reader (see [What is certified](#what-is-certified)).

**To repeat the checks without relying on this repository's policy files**,
after `lake build`:

```sh
lake env leanchecker LeanAxiomatic        # kernel replay of the library
echo 'import LeanAxiomatic
#print axioms LeanAxiomatic.main_theorem_bridge
#print axioms LeanAxiomatic.main_theorem
#print axioms LeanAxiomatic.independence_of_axioms' > /tmp/axioms.lean
lake env lean /tmp/axioms.lean
```

The first two reports list `propext`, `Classical.choice`, `Quot.sound`; the
third lists these and four axioms `…_native.native_decide.ax_1_1`.

### Dependencies

Every dependency is pinned: Lean by `lean-toolchain`; Mathlib, its own
dependencies and `checkdecls` by the commit hashes in `lake-manifest.json`; the
GitHub actions by commit hashes in `.github/workflows/build.yml`. Never run a bare
`lake update`: it would move these pins.

Lake keeps dependencies in `.lake/packages` inside the project. On the author's
Mac that folder is a symbolic link to `../.lean-packages`, shared by all Lean
projects in the parent folder `lean/`, so that the 7 GB of Mathlib exist once.
After cloning this repository there, create the link before the first build:

```sh
mkdir -p .lake && ln -s ../../.lean-packages .lake/packages
```

Without the link everything still works: the first `lake exe cache get` or
`lake build` then downloads a private copy of Mathlib into `.lake/packages`.
Anyone else cloning the repository should simply run `lake exe cache get`
followed by `lake build`.

Because the copy is shared, all projects in `lean/` must pin the same Mathlib
and are upgraded together. To upgrade to a Mathlib release `vX`, with no Lean
editor open:

1. In every project, write `leanprover/lean4:vX` in `lean-toolchain` and
   `rev = "vX"` for Mathlib in `lakefile.toml` (here also in
   `docgen/lean-toolchain` and `docgen/lakefile.toml`).
2. In one project, run `lake update mathlib`. This moves the shared copy to the
   new version, rewrites that project's `lake-manifest.json` and downloads
   Mathlib's compiled files (if it does not, run `lake exe cache get`).
3. In each other project, run `lake update mathlib` as well; it finds the shared
   copy already at the new version and only rewrites the manifest.
4. Run `lake build` in every project, fix what the new version breaks, and
   commit `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` together.

### Blueprint tools on the Mac

Only needed to build the blueprint locally: CI builds it on every push and
keeps the web pages and the pdf as the run artifact `blueprint` for 14 days.

```sh
brew install graphviz
python3 -m venv .venv && source .venv/bin/activate   # tested with Python 3.12
CFLAGS="-I$(brew --prefix graphviz)/include" LDFLAGS="-L$(brew --prefix graphviz)/lib" pip install pygraphviz
pip install leanblueprint
```

Afterwards `source .venv/bin/activate` makes `leanblueprint` available in a
terminal. `.venv/` is not version controlled.

### GitHub

The workflow `.github/workflows/ci.yml` runs on every push; its steps are in
`.github/workflows/build.yml`. It does, once each: the check that
`LeanAxiomatic.lean` imports every file, the scan of the sources,
`lake build --wfail` (with Mathlib's compiled files downloaded, not built),
`lake test`, `lake lint`, the kernel replay, the blueprint (pdf and web),
`checkdecls` and the
home page `home_page/`. The API documentation is not built there until
publication, because it covers Mathlib and is long; until then, build it
locally in `docgen/`.

The site <https://ammedmar.github.io/lean_axiomatic> is published from release
tags only, so that it always shows a released version: the run of the workflow
for a tag named `formalized-r…` also builds the API documentation (long) and
deploys the home page, the blueprint, its pdf and the API documentation. Runs
for branches, `main` included, publish nothing and run with read access to
the repository only; the permissions needed to deploy are given to the run
for a release tag alone. The home page and the title page of the blueprint pdf
name the tag and the commit they were built from. Two settings are needed,
once:

1. Settings → Pages → Source: **GitHub Actions** (the repository must be
   public, or on a plan with Pages for private repositories). While Pages is
   disabled the workflow publishes nothing and still succeeds.
2. Settings → Environments → `github-pages` → Deployment branches and tags:
   add the tag rule `formalized-r*`. By default GitHub lets only the default
   branch deploy to Pages and rejects a deployment from a tag.

If these settings are made after the tag was pushed, publish by running the
tag's run again: Actions → the run of CI for the tag → "Re-run all
jobs". (A run started by hand with "Run workflow" checks everything but does
not deploy: the deployment step acts only on runs started by a push.)

Parts of this project were developed with the assistance of Claude and ChatGPT.
