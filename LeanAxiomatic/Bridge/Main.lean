/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Bridge.Axioms
import LeanAxiomatic.Bridge.Simplicial
import LeanAxiomatic.MainTheorem

/-!
# Proof of the main theorem in the paper's formulation

Assembles `main_theorem` (coefficient form, `LeanAxiomatic/MainTheorem.lean`) and
the correspondence between constructions and coefficient families
(`LeanAxiomatic/Bridge/`) into the statement `MainTheoremBridge` of
`LeanAxiomatic/MainBridge.lean`. The existence witness is `ofFamily canonical`.
-/

namespace LeanAxiomatic

/-- **Main theorem** (`ss:main_theorem`), in the paper's formulation: see
`MainTheoremBridge`. -/
theorem main_theorem_bridge : MainTheoremBridge := by
  obtain ⟨⟨hΔ, hnz, hirr, hfree, hsimp⟩, huniq⟩ := main_theorem
  refine ⟨⟨ofFamily canonical hΔ, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  -- existence: the construction with coefficients `Δ_i[n]`, through the translations of the axioms
  · rw [isNonzero_iff, toFamily_ofFamily]
    exact hnz
  · rw [isIrreducible_iff, toFamily_ofFamily]
    exact hirr
  · rw [isFree_iff, toFamily_ofFamily]
    exact hfree
  · refine isSimplicial_of_isSimplicial_toFamily _ ?_
    rw [toFamily_ofFamily]
    exact hsimp
  -- uniqueness: the coefficient families of two such constructions are twists of `Δ_i[n]`
  · intro C C' hnzC hirrC hfreeC hnzC' hirrC' hfreeC'
    obtain ⟨ε, hε⟩ := huniq _ (isCupIConstruction_toFamily C) ((isNonzero_iff C).mp hnzC)
      ((isIrreducible_iff C).mp hirrC) ((isFree_iff C).mp hfreeC)
    obtain ⟨ε', hε'⟩ := huniq _ (isCupIConstruction_toFamily C') ((isNonzero_iff C').mp hnzC')
      ((isIrreducible_iff C').mp hirrC') ((isFree_iff C').mp hfreeC')
    rw [isIsomorphic_iff]
    refine ⟨fun i => xor (ε i) (ε' i), fun i n => ?_⟩
    rw [hε', hε]
    beta_reduce
    cases ε i <;> cases ε' i <;> simp [transpose_transpose]
  -- simpliciality is preserved by isomorphism
  · exact fun _ _ h hC => h.isSimplicial hC

end LeanAxiomatic
