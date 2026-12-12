/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Existence
import LeanAxiomatic.Examples.Operations

/-!
# Removing free (`sec/examples.tex`, `ss:non_free`)

The construction `(1 + T)Δ = {Δ_i[n] + TΔ_i[n]}` obtained from a cup-i construction
`Δ`, in the coefficient form of `LeanAxiomatic/Main.lean`. It is a cup-i
construction, simplicial and irreducible when `Δ` is. For the canonical construction
it is non-zero and not free.
-/

namespace LeanAxiomatic

/-- The family `(1 + T)Δ = {Δ_i[n] + TΔ_i[n]}` (`ss:non_free`). -/
def symmetrized (Δ : Family) : Family :=
  fun i n => symmetrize (Δ i n)

variable {Δ : Family}

/-- A summand `V ⊗ W` of `(1 + T)Δ_i[n]` is a summand of `Δ_i[n]`, or `W ⊗ V` is. -/
lemma of_symmetrized_ne_zero {i n : ℕ} {V W : DeletedVertices n}
    (h : symmetrized Δ i n (V, W) ≠ 0) : Δ i n (V, W) ≠ 0 ∨ Δ i n (W, V) ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  apply h
  change Δ i n (V, W) + Δ i n (W, V) = 0
  rw [hcon.1, hcon.2, add_zero]

/-- `ss:non_free`: `(1 + T)Δ` is a cup-i construction, since
`∂(1 + T)Δ_i + (1 + T)Δ_i∂ = (1 + T)(1 + T)Δ_{i-1}`, which is the right side of the
identity for `(1 + T)Δ` (and is zero). -/
theorem isCupIConstruction_symmetrized (hΔ : IsCupIConstruction Δ) :
    IsCupIConstruction (symmetrized Δ) where
  graded := by
    intro i n V W h
    rcases of_symmetrized_ne_zero h with h' | h'
    · exact hΔ.graded i n V W h'
    · have := hΔ.graded i n W V h'
      omega
  identity := by
    intro i n
    -- `1 + T` commutes with the maps induced by the cofaces
    have hB : (symmetrized Δ).onBoundary i n = symmetrize (Δ.onBoundary i n) := by
      cases n with
      | zero => rfl
      | succ n => exact faceSum_symmetrize _
    have hP : (symmetrized Δ).prev i n = symmetrize (Δ.prev i n) := by
      cases i <;> rfl
    -- and with the boundary
    rw [hB, hP, ← hΔ.identity, symmetrize_add]
    exact congrArg (· + _) (tensorBoundary_symmetrize _)

/-- `P(σ_j)^{⊗2}` is additive. -/
lemma codegeneracyPush_add {n : ℕ} (j : Fin (n + 1)) (ζ η : TensorChain (n + 1)) :
    codegeneracyPush j (ζ + η) = codegeneracyPush j ζ + codegeneracyPush j η := by
  funext q
  simp only [codegeneracyPush, pushforward_add, Pi.add_apply]

/-- `P(σ_j)^{⊗2}` commutes with `T`, since it acts on both factors in the same way. -/
lemma codegeneracyPush_transpose {n : ℕ} (j : Fin (n + 1)) (ζ : TensorChain (n + 1)) :
    codegeneracyPush j (transpose ζ) = transpose (codegeneracyPush j ζ) := by
  funext q
  simp only [codegeneracyPush, pushforward, transpose]
  -- reindex the sum by `p ↦ (p.2, p.1)`, which exchanges the two fibre conditions
  refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) (fun p _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply, Prod.swap,
    Prod.ext_iff, and_comm]

/-- `ss:non_free`: simpliciality is preserved by `1 + T`. -/
theorem isSimplicial_symmetrized (hΔ : IsSimplicial Δ) : IsSimplicial (symmetrized Δ) := by
  intro i n j
  rw [symmetrized, symmetrize, codegeneracyPush_add, codegeneracyPush_transpose, hΔ i n j]
  rfl

/-- `ss:non_free`: `(1 + T)Δ` is irreducible if `Δ` is, since transposition preserves
the irreducibility of basis elements. -/
theorem isIrreducible_symmetrized (hΔ : IsIrreducible Δ) :
    IsIrreducible (symmetrized Δ) := by
  intro i n V W h
  rcases of_symmetrized_ne_zero h with h' | h'
  · exact hΔ i n V W h'
  · exact (hΔ i n W V h').symm

/-- Both `{1} ⊗ ∅` and `∅ ⊗ {1}` are summands of `(1 + T)Δᶜⁿ_0[1]`, since `{1} ⊗ ∅` is a
summand of `Δᶜⁿ_0[1]` and `∅ ⊗ {1}` is not (`ss:canonical_special_cases`). -/
lemma symmetrized_canonical_zero_one :
    symmetrized canonical 0 1 ({1}, ∅) = 1 ∧ symmetrized canonical 0 1 (∅, {1}) = 1 := by
  obtain ⟨h₀, h₁⟩ := canonical_sub_diag_apply 0 (1 : Fin 2)
  have h₀' : canonical 0 1 (∅, {1}) = 0 := h₀
  have h₁' : canonical 0 1 ({1}, ∅) = 1 := h₁
  constructor
  · change canonical 0 1 ({1}, ∅) + canonical 0 1 (∅, {1}) = 1
    rw [h₀', h₁', add_zero]
  · change canonical 0 1 (∅, {1}) + canonical 0 1 ({1}, ∅) = 1
    rw [h₀', h₁', zero_add]

/-- `ss:non_free`: `(1 + T)Δᶜⁿ` is non-zero; for example `{1} ⊗ ∅` is a summand of
`(1 + T)Δᶜⁿ_0[1]`. -/
theorem isNonzero_symmetrized_canonical : IsNonzero (symmetrized canonical) := by
  refine ⟨0, 1, fun h => ?_⟩
  have h' := congrFun h ({1}, ∅)
  rw [symmetrized_canonical_zero_one.1, Pi.zero_apply] at h'
  exact one_ne_zero h'

/-- `ss:non_free`: `(1 + T)Δᶜⁿ` is not free; both `{1} ⊗ ∅` and `∅ ⊗ {1}` are summands
of `(1 + T)Δᶜⁿ_0[1]`. -/
theorem not_isFree_symmetrized_canonical : ¬ IsFree (symmetrized canonical) := by
  intro h
  have h' := h 0 1 (by omega) {1} ∅ (by rw [symmetrized_canonical_zero_one.1]; exact one_ne_zero)
  rw [symmetrized_canonical_zero_one.2] at h'
  exact one_ne_zero h'

end LeanAxiomatic
