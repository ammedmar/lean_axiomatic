/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.MainBridge

/-!
# Independence of the axioms: trusted statement

This file states the result of `sec/examples.tex` (`s:examples`) of
*An axiomatic characterization of Steenrod's cup-i products*: the three axioms of
the main theorem, non-zero, irreducible and free, are independent. It depends only
on `LeanAxiomatic/MainBridge.lean`, whose definitions of semi-simplicial cup-i
constructions, of the axioms, of simpliciality and of isomorphism it uses
unchanged. It contains no definition other than the two statements.

* `IndependenceOfAxioms`: for each axiom there is a simplicial cup-i construction
  satisfying the other two axioms and not that one.
* `UniquenessFailsWithoutEachAxiom`, the corollary: when any one axiom is dropped,
  the uniqueness up to isomorphism of the main theorem fails, even among simplicial
  constructions.

Both are proved in `LeanAxiomatic/Examples/Main.lean`
(`LeanAxiomatic.independence_of_axioms`,
`LeanAxiomatic.uniqueness_fails_without_each_axiom`). The examples are those of the
paper: the zero construction, `(1 + T)Δᶜⁿ` (`ss:non_free`), and the construction
`Δ̃` of `st:transposing` for the canonical construction with `i₀ = 1`, `n₀ = 3`.
-/

namespace LeanAxiomatic

/-- **Independence of the axioms** (`s:examples`): for each of the three axioms of the
main theorem there is a semi-simplicial cup-i construction which is simplicial,
satisfies the other two axioms, and does not satisfy that one. In the order of the
three conjuncts, the axiom that fails is non-zero, irreducible, free. -/
def IndependenceOfAxioms : Prop :=
  (∃ C : CupIConstruction,
      C.IsSimplicial ∧ ¬ C.IsNonzero ∧ C.IsIrreducible ∧ C.IsFree) ∧
    (∃ C : CupIConstruction,
      C.IsSimplicial ∧ C.IsNonzero ∧ ¬ C.IsIrreducible ∧ C.IsFree) ∧
    ∃ C : CupIConstruction,
      C.IsSimplicial ∧ C.IsNonzero ∧ C.IsIrreducible ∧ ¬ C.IsFree

/-- **No axiom can be removed from the main theorem** (`s:examples`: "Therefore, the …
axiom cannot be removed from our main theorem"): for each of the three axioms there are
two simplicial cup-i constructions satisfying the other two axioms which are not
isomorphic. In the order of the three conjuncts, the axiom dropped is non-zero,
irreducible, free.

This follows from `MainTheoremBridge` and `IndependenceOfAxioms`: take for `C` the
construction of the main theorem, which satisfies all three axioms, and for `C'` the
example not satisfying the dropped axiom; they are not isomorphic because an
isomorphism of cup-i constructions preserves each of the three axioms. -/
def UniquenessFailsWithoutEachAxiom : Prop :=
  (∃ C C' : CupIConstruction, C.IsSimplicial ∧ C'.IsSimplicial ∧
      C.IsIrreducible ∧ C.IsFree ∧ C'.IsIrreducible ∧ C'.IsFree ∧ ¬ C.IsIsomorphic C') ∧
    (∃ C C' : CupIConstruction, C.IsSimplicial ∧ C'.IsSimplicial ∧
      C.IsNonzero ∧ C.IsFree ∧ C'.IsNonzero ∧ C'.IsFree ∧ ¬ C.IsIsomorphic C') ∧
    ∃ C C' : CupIConstruction, C.IsSimplicial ∧ C'.IsSimplicial ∧
      C.IsNonzero ∧ C.IsIrreducible ∧ C'.IsNonzero ∧ C'.IsIrreducible ∧ ¬ C.IsIsomorphic C'

end LeanAxiomatic
