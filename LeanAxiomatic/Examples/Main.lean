/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Independence
import LeanAxiomatic.Bridge.Main
import LeanAxiomatic.Examples.Zero
import LeanAxiomatic.Examples.NonFree
import LeanAxiomatic.Examples.NonIrreducible

/-!
# Proof of the independence of the axioms (`sec/examples.tex`)

Assembles the three examples in coefficient form (`LeanAxiomatic/Examples/`) and the
correspondence between constructions and coefficient families (`LeanAxiomatic/Bridge/`)
into the statements `IndependenceOfAxioms` and `UniquenessFailsWithoutEachAxiom` of
`LeanAxiomatic/Independence.lean`. The second also uses `main_theorem_bridge` and the
fact that an isomorphism of cup-i constructions preserves each of the three axioms.
-/

namespace LeanAxiomatic

/-! ### Isomorphisms preserve the axioms -/

/-- `s:examples`: "an isomorphism of cup-i constructions preserves the property of
being zero". -/
theorem CupIConstruction.IsIsomorphic.isNonzero {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsNonzero) : C'.IsNonzero := by
  obtain ⟨ε, hε⟩ := h
  obtain ⟨X, i, α, β, hne⟩ := hC
  -- a non-zero product `α ∪_i β` of `C` is `α ∪_i β` or `β ∪_i α` for `C'`
  by_cases hi : ε i = true
  · refine ⟨X, i, β, α, ?_⟩
    rw [hε, ite_eq_left hi]
    exact hne
  · refine ⟨X, i, α, β, ?_⟩
    rw [hε, ite_eq_right hi]
    exact hne

/-- `s:examples`: "an isomorphism of cup-i constructions preserves irreducibility",
the condition being symmetric in the two faces `y₁`, `y₂`. -/
theorem CupIConstruction.IsIsomorphic.isIrreducible {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsIrreducible) : C'.IsIrreducible := by
  obtain ⟨ε, hε⟩ := h
  intro n m y hy m₁ y₁ m₂ y₂ h₁ h₂ i
  rw [hε]
  split_ifs
  · exact hC n y hy y₂ y₁ h₂ h₁ i
  · exact hC n y hy y₁ y₂ h₁ h₂ i

/-- `ss:non_free`: an isomorphism of cup-i constructions "preserves freeness", the
condition being symmetric in the two simplices `x`, `x'`. -/
theorem CupIConstruction.IsIsomorphic.isFree {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsFree) : C'.IsFree := by
  obtain ⟨ε, hε⟩ := h
  intro n i m x m' x' hm heq
  simp only [hε] at heq ⊢
  split_ifs at heq ⊢
  · exact hC n i x' x hm.symm heq
  · exact hC n i x x' hm heq

/-! ### From coefficient families to constructions -/

variable {Δ : Family} (hΔ : IsCupIConstruction Δ)

/-- The construction with coefficients `Δ` is non-zero exactly when `Δ` is. -/
lemma isNonzero_ofFamily_iff : (ofFamily Δ hΔ).IsNonzero ↔ IsNonzero Δ := by
  rw [isNonzero_iff, toFamily_ofFamily]

/-- The construction with coefficients `Δ` is irreducible exactly when `Δ` is
(`l:dual_axioms` (1)). -/
lemma isIrreducible_ofFamily_iff : (ofFamily Δ hΔ).IsIrreducible ↔ IsIrreducible Δ := by
  rw [isIrreducible_iff, toFamily_ofFamily]

/-- The construction with coefficients `Δ` is free exactly when `Δ` is
(`l:dual_axioms` (2)). -/
lemma isFree_ofFamily_iff : (ofFamily Δ hΔ).IsFree ↔ IsFree Δ := by
  rw [isFree_iff, toFamily_ofFamily]

/-- The construction with coefficients `Δ` is simplicial if `Δ` satisfies the
codegeneracy criterion (`l:simplicial_from_semisimplicial`). -/
lemma isSimplicial_ofFamily (hs : IsSimplicial Δ) : (ofFamily Δ hΔ).IsSimplicial := by
  refine isSimplicial_of_isSimplicial_toFamily _ ?_
  rw [toFamily_ofFamily]
  exact hs

/-! ### The statements -/

/-- **Independence of the axioms** (`s:examples`): see `IndependenceOfAxioms`. The
examples are the constructions with coefficients the zero family,
`transposedCanonical` and `symmetrized canonical`. -/
theorem independence_of_axioms : IndependenceOfAxioms := by
  have hsym := isCupIConstruction_symmetrized isCupIConstruction_canonical
  refine ⟨⟨ofFamily 0 isCupIConstruction_zero, ?_, ?_, ?_, ?_⟩,
    ⟨ofFamily transposedCanonical isCupIConstruction_transposedCanonical, ?_, ?_, ?_, ?_⟩,
    ⟨ofFamily (symmetrized canonical) hsym, ?_, ?_, ?_, ?_⟩⟩
  -- removing non-zero: the zero construction
  · exact isSimplicial_ofFamily _ isSimplicial_zero
  · rw [isNonzero_ofFamily_iff]
    exact not_isNonzero_zero
  · rw [isIrreducible_ofFamily_iff]
    exact isIrreducible_zero
  · rw [isFree_ofFamily_iff]
    exact isFree_zero
  -- removing irreducible: the construction of `st:transposing`
  · exact isSimplicial_ofFamily _ isSimplicial_transposedCanonical
  · rw [isNonzero_ofFamily_iff]
    exact isNonzero_transposedCanonical
  · rw [isIrreducible_ofFamily_iff]
    exact not_isIrreducible_transposedCanonical
  · rw [isFree_ofFamily_iff]
    exact isFree_transposedCanonical
  -- removing free: `(1 + T)Δᶜⁿ`
  · exact isSimplicial_ofFamily _ (isSimplicial_symmetrized isSimplicial_canonical)
  · rw [isNonzero_ofFamily_iff]
    exact isNonzero_symmetrized_canonical
  · rw [isIrreducible_ofFamily_iff]
    exact isIrreducible_symmetrized isIrreducible_canonical
  · rw [isFree_ofFamily_iff]
    exact not_isFree_symmetrized_canonical

/-- **No axiom can be removed from the main theorem** (`s:examples`): see
`UniquenessFailsWithoutEachAxiom`. In each case `C` is the construction of the main
theorem and `C'` the example of `independence_of_axioms`; an isomorphism from `C` to `C'`
would transport the dropped axiom from `C` to `C'`. -/
theorem uniqueness_fails_without_each_axiom : UniquenessFailsWithoutEachAxiom := by
  obtain ⟨⟨K, hKnz, hKirr, hKfree, hKs⟩, -, -⟩ := main_theorem_bridge
  obtain ⟨⟨C₁, hs₁, hnz₁, hirr₁, hfree₁⟩, ⟨C₂, hs₂, hnz₂, hirr₂, hfree₂⟩,
    ⟨C₃, hs₃, hnz₃, hirr₃, hfree₃⟩⟩ := independence_of_axioms
  exact ⟨⟨K, C₁, hKs, hs₁, hKirr, hKfree, hirr₁, hfree₁, fun h => hnz₁ (h.isNonzero hKnz)⟩,
    ⟨K, C₂, hKs, hs₂, hKnz, hKfree, hnz₂, hfree₂, fun h => hirr₂ (h.isIrreducible hKirr)⟩,
    ⟨K, C₃, hKs, hs₃, hKnz, hKirr, hnz₃, hirr₃, fun h => hfree₃ (h.isFree hKfree)⟩⟩

end LeanAxiomatic
