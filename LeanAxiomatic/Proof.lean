/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Existence
import LeanAxiomatic.Freeness
import LeanAxiomatic.Irreducible

/-!
# Main proof (`sec/proof.tex`)

Let `Δ` be a non-zero, irreducible and free cup-i construction. We show that
for every `i` there is `ε_i ∈ {0, 1}` with `Δ_i[n] = T^{ε_i} Δᶜⁿ_i[n]` for every
`n`, in three stages: `i ≥ n` (`ss:i_geq_n`), `i = n - 1`
(`ss:i_equals_n_minus_1`) and `i ≤ n - 2` (`ss:proof`).

To avoid natural-number subtraction, statements about `Δ_{n-1}[n]` are made
about `Δ_n[n+1]`, and statements about `Δ_i[n]` with `n - i ≥ 2` are made
about `Δ_i[n+1]` with `i + 1 ≤ n`.
-/

namespace LeanAxiomatic

variable {Δ : Family}

/-! ### Preliminaries

Facts about the cup-i identity, the deviation from a twisted canonical
element, and the elements `Δᶜⁿ_{n-1}[n]`, used in several stages. -/

/-- `Δ_i[n]` is an irreducible chain for an irreducible construction. -/
lemma IsIrreducible.chain (hirr : IsIrreducible Δ) (i n : ℕ) : IsIrreducibleChain (Δ i n) :=
  hirr i n

/-- `Δ_{i-1}[n]` is irreducible for an irreducible construction. -/
lemma IsIrreducible.prev (hirr : IsIrreducible Δ) (i n : ℕ) : IsIrreducibleChain (Δ.prev i n) := by
  cases i
  · exact IsIrreducibleChain.zero
  · exact hirr.chain _ n

/-- A summand `V ⊗ W` of `Δ_i[n]` has degree at least `n`, that is `|V| + |W| ≤ n`. -/
lemma IsCupIConstruction.card_add_card_le (hΔ : IsCupIConstruction Δ) {i n : ℕ}
    {V W : DeletedVertices n} (h : Δ i n (V, W) ≠ 0) : V.card + W.card ≤ n := by
  have := hΔ.graded i n V W h
  omega

/-- The cup-i identity, solved for `∂ Δ_i[n]`: `∂ Δ_i[n] = (1 + T) Δ_{i-1}[n] + Δ_i ∂[n]`. -/
lemma IsCupIConstruction.tensorBoundary_eq (hΔ : IsCupIConstruction Δ) (i n : ℕ) :
    tensorBoundary (Δ i n) = symmetrize (Δ.prev i n) + Δ.onBoundary i n := by
  rw [← hΔ.identity i n]
  exact (TensorChain.add_add_cancel _ _).symm

/-- In `ss:i_equals_n_minus_1` and `ss:proof`: if `Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then the
boundary of the deviation `δ = Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]` is
`(1 + T) Δ_{i-1}[n+1] + (1 + T) Δᶜⁿ_{i-1}[n+1]`: the terms `Δ_i ∂[n+1]` and
`T^ε Δᶜⁿ_i ∂[n+1]` agree, since `T` commutes with the maps induced by cofaces. -/
lemma tensorBoundary_deviation (hΔ : IsCupIConstruction Δ) {i n : ℕ} {ε : Bool}
    (h : Δ i n = twist ε (canonical i n)) :
    tensorBoundary (Δ i (n + 1) + twist ε (canonical i (n + 1))) =
      symmetrize (Δ.prev i (n + 1)) + symmetrize (Family.prev canonical i (n + 1)) := by
  -- the two cup-i identities at `(i, n+1)`
  have hΔ' := hΔ.tensorBoundary_eq i (n + 1)
  have hcan := isCupIConstruction_canonical.tensorBoundary_eq i (n + 1)
  -- `Δ_i ∂[n+1] = T^ε Δᶜⁿ_i ∂[n+1]`
  have hob : Δ.onBoundary i (n + 1) = twist ε (Family.onBoundary canonical i (n + 1)) :=
    Family.onBoundary_succ_of_eq_twist h
  rw [tensorBoundary_add, tensorBoundary_twist, hΔ', hcan, twist_add, twist_symmetrize, hob,
    add_add_add_comm, TensorChain.add_self, add_zero]

/-- `(1 + T) Δᶜⁿ_{n-1}[n] = ∑_u ζ_{u}` (stated for `n + 1`): each summand
`{u} ⊗ ∅` or `∅ ⊗ {u}` of `Δᶜⁿ_{n-1}[n]` symmetrizes to `ζ_{u}`. -/
lemma symmetrize_canonical_sub_diag (n : ℕ) :
    symmetrize (canonical n (n + 1)) = ∑ u : Fin (n + 2), partitionChain {u} := by
  rw [canonical_sub_diag, symmetrize, transpose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [partitionChain_singleton]
  split_ifs <;> simp [transpose_tensor, add_comm]

/-- `∂(∅ ⊗ ∅) = ∑_u {u} ⊗ ∅ + ∅ ⊗ {u} = (1 + T) Δᶜⁿ_{n-1}[n]` in `P(Δⁿ)^{⊗2}`
(stated for `n + 1`), as computed in `ss:i_geq_n` and `ss:i_equals_n_minus_1`. -/
lemma tensorBoundary_tensor_empty_empty (n : ℕ) :
    tensorBoundary (tensor ∅ ∅ : TensorChain (n + 1)) = symmetrize (canonical n (n + 1)) := by
  rw [symmetrize_canonical_sub_diag, tensorBoundary_tensor, boundaryOfBasis]
  -- `∂∅ = ∑_u {u}`
  have hbd : subsetBoundary (∅ : DeletedVertices (n + 1)) =
      Finset.univ.image (fun u => ({u} : DeletedVertices (n + 1))) := by
    simp [subsetBoundary]
  rw [hbd, Finset.sum_image Finset.singleton_injective.injOn,
    Finset.sum_image Finset.singleton_injective.injOn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun u _ => (partitionChain_singleton u).symm)

/-- The coefficient of `{u} ⊗ {u}` in `∂ζ` is `⟨ζ; ∅ ⊗ {u}⟩ + ⟨ζ; {u} ⊗ ∅⟩`. -/
lemma tensorBoundary_apply_singleton_self {n : ℕ} (ζ : TensorChain (n + 1)) (u : Fin (n + 2)) :
    tensorBoundary ζ ({u}, {u}) = ζ (∅, {u}) + ζ ({u}, ∅) := by
  rw [tensorBoundary_apply]
  simp [Finset.card_singleton]

/-! ### Stage 1: `i ≥ n` (`ss:i_geq_n`) -/

/-- `ss:i_geq_n`: for `i > n`, `Δ_i[n] = 0`, since `P(Δⁿ)^{⊗2}` vanishes in
degree `n + i > 2n`. -/
lemma eq_zero_of_lt (hΔ : IsCupIConstruction Δ) {i n : ℕ} (h : n < i) : Δ i n = 0 := by
  funext ⟨V, W⟩
  by_contra hne
  -- a summand would have `|V| + |W| + i = n < i`
  have := hΔ.graded i n V W hne
  omega

/-- `ss:i_geq_n`: the only basis element of degree `2n` is `∅ ⊗ ∅`, so
`Δ_n[n]` is `0` or `∅ ⊗ ∅`. -/
lemma diag_eq_zero_or (hΔ : IsCupIConstruction Δ) (n : ℕ) :
    Δ n n = 0 ∨ Δ n n = tensor ∅ ∅ := by
  -- every summand of `Δ_n[n]` is `∅ ⊗ ∅`
  have hsupp : ∀ V W, Δ n n (V, W) ≠ 0 → V = ∅ ∧ W = ∅ := by
    intro V W h
    have := hΔ.graded n n V W h
    exact ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  by_cases h : Δ n n (∅, ∅) = 0
  · left
    funext ⟨V, W⟩
    by_contra hne
    obtain ⟨rfl, rfl⟩ := hsupp V W hne
    exact hne h
  · right
    funext ⟨V, W⟩
    rw [tensor_apply]
    split_ifs with hVW
    · rw [Prod.mk.injEq] at hVW
      rw [hVW.1, hVW.2]
      exact Fin.eq_one_of_ne_zero _ h
    · by_contra hne
      obtain ⟨rfl, rfl⟩ := hsupp V W hne
      exact hVW rfl

/-- `ss:i_geq_n`, first case: `Δ_n[n] = ∅ ⊗ ∅` and `Δ_{n+1}[n+1] = 0` is
impossible (`(1 + T) Δ_{n-1}[n+1]` would be `∑_u {u} ⊗ {u}`). -/
lemma diag_succ_ne_zero (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ) (n : ℕ)
    (h : Δ n n = tensor ∅ ∅) : Δ (n + 1) (n + 1) ≠ 0 := by
  intro h0
  -- `(1 + T) Δ_n[n+1] = ∂ Δ_{n+1}[n+1] + Δ_{n+1} ∂[n+1] = 0`, since `Δ_{n+1}[n] = 0`
  have hsymm : symmetrize (Δ n (n + 1)) = 0 := by
    have hid := hΔ.identity (n + 1) (n + 1)
    rw [Family.prev, Family.onBoundary, h0, tensorBoundary_zero,
      eq_zero_of_lt hΔ (Nat.lt_add_one n), faceSum_zero, add_zero] at hid
    exact hid.symm
  -- so `Δ_n[n+1] = 0` by `c:free_zero`
  have hzero : Δ n (n + 1) = 0 :=
    eq_zero_of_symmetrize_eq_zero (hfree.isFreeChain (Nat.ne_of_lt (Nat.lt_add_one n))) hsymm
  -- then `(1 + T) Δ_{n-1}[n+1] = ∂ Δ_n[n+1] + Δ_n ∂[n+1] = ∑_j P(δ_j)^{⊗2} (∅ ⊗ ∅) = ∑_u {u} ⊗ {u}`
  have hid := hΔ.identity n (n + 1)
  rw [Family.onBoundary, hzero, tensorBoundary_zero, zero_add, h] at hid
  -- whose coefficient at `{0} ⊗ {0}` is `1`, while symmetric elements have coefficient `0`
  -- in the image of `1 + T`
  have hc := congrFun hid ({0}, {0})
  rw [symmetrize_apply_self, faceSum, Finset.sum_apply] at hc
  simp only [cofacePush_tensor, coface_empty, tensor_apply, Prod.mk.injEq, Finset.singleton_inj,
    and_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
  exact one_ne_zero hc

/-- If `Δ_n[n] = ∅ ⊗ ∅` then `(1 + T) Δ_{n-1}[n] = ∂ Δ_n[n] + Δ_n ∂[n] = ∂(∅ ⊗ ∅) =
(1 + T) Δᶜⁿ_{n-1}[n]`, using `Δ_n[n-1] = 0` (stated for `n + 1`; `ss:i_geq_n`
and `ss:i_equals_n_minus_1`). -/
lemma symmetrize_sub_diag_of_diag (hΔ : IsCupIConstruction Δ) (n : ℕ)
    (h : Δ (n + 1) (n + 1) = tensor ∅ ∅) :
    symmetrize (Δ n (n + 1)) = symmetrize (canonical n (n + 1)) := by
  have hid := hΔ.identity (n + 1) (n + 1)
  rwa [Family.prev, Family.onBoundary, h, eq_zero_of_lt hΔ (Nat.lt_add_one n), faceSum_zero,
    add_zero, tensorBoundary_tensor_empty_empty, eq_comm] at hid

/-- `ss:i_equals_n_minus_1`, the rewriting of `eq:triangle_n-1_n`: if
`Δ_n[n+1] = ∑_{U ∈ P^{n+1}_1} U^ξ ⊗ U^ξ̄`, then `Δ_n[n+1] + Δᶜⁿ_n[n+1]` is the sum of
the partition chains `ζ_{u}` over the `u` with `ξ{u} = 1`. -/
lemma sub_diag_add_canonical (n : ℕ) (ξ : DeletedVertices (n + 1) → Bool) :
    (∑ U ∈ Finset.powersetCard 1 Finset.univ,
        twist (ξ U) (tensor (parityPart U 0) (parityPart U 1))) + canonical n (n + 1) =
      ∑ u ∈ Finset.univ.filter (fun u => ξ {u} = true), partitionChain {u} := by
  rw [canonical_sub_diag, Finset.powersetCard_one, Finset.sum_map, ← Finset.sum_add_distrib,
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  -- the summand of `Δᶜⁿ_n[n+1]` on `{u}` is `{u}^0 ⊗ {u}^1`; adding `T^ξ` of it gives `ζ_{u}`
  -- if `ξ{u} = 1` and `0` otherwise
  simp only [Function.Embedding.coeFn_mk, parityPart_singleton, partitionChain_singleton]
  rcases Nat.mod_two_eq_zero_or_one u.val with h | h
  · -- `u` even: the summand is `∅ ⊗ {u}`
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    cases ξ {u}
    · rw [twist_false, ite_eq_right Bool.false_ne_true, TensorChain.add_self]
    · rw [twist_true, transpose_tensor, ite_eq_left rfl]
  · -- `u` odd: the summand is `{u} ⊗ ∅`
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
    cases ξ {u}
    · rw [twist_false, ite_eq_right Bool.false_ne_true, TensorChain.add_self]
    · rw [twist_true, transpose_tensor, ite_eq_left rfl]
      exact add_comm _ _

/-- `ss:i_geq_n`, second case: `Δ_n[n] = 0` and `Δ_{n+1}[n+1] = ∅ ⊗ ∅` is
impossible (`{u} ⊗ {u}` would occur exactly once in `∂ Δ_n[n+1]`). -/
lemma diag_ne_zero_of_succ (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ) (n : ℕ)
    (h : Δ (n + 1) (n + 1) = tensor ∅ ∅) : Δ n n ≠ 0 := by
  intro h0
  -- `(1 + T) Δ_n[n+1] = (1 + T) Δᶜⁿ_n[n+1]`, so by `c:free_xi`, `Δ_n[n+1] = ∑ U^ξ ⊗ U^ξ̄`
  obtain ⟨ξ, hξ⟩ := exists_eq_sum_twist_parityPart
    (hfree.isFreeChain (Nat.ne_of_lt (Nat.lt_add_one n))) (Nat.lt_add_one n)
    (symmetrize_sub_diag_of_diag hΔ n h)
  rw [Nat.add_sub_cancel_left] at hξ
  -- that is, `Δ_n[n+1] = Δᶜⁿ_n[n+1] + ∑_{ξ{u} = 1} ζ_{u}`
  have hΔn : Δ n (n + 1) = canonical n (n + 1) +
      ∑ u ∈ Finset.univ.filter (fun u => ξ {u} = true), partitionChain {u} := by
    have hsum := sub_diag_add_canonical n ξ
    rw [← hξ] at hsum
    rw [← hsum, add_comm (Δ n (n + 1)) (canonical n (n + 1)), ← add_assoc, TensorChain.add_self,
      zero_add]
  -- `(1 + T) Δ_{n-1}[n+1] = ∂ Δ_n[n+1]`, since `Δ_n ∂[n+1] = 0`
  have hid := hΔ.identity n (n + 1)
  rw [Family.onBoundary, h0, faceSum_zero, add_zero] at hid
  -- the coefficient of `{0} ⊗ {0}` is `0` on the right and `1` on the left: it is
  -- `⟨Δ_n[n+1]; ∅ ⊗ {0}⟩ + ⟨Δ_n[n+1]; {0} ⊗ ∅⟩`, to which `Δᶜⁿ_n[n+1]` contributes `1`
  -- and each `ζ_{u}` contributes `0`
  have hc := congrFun hid ({0}, {0})
  rw [symmetrize_apply_self, tensorBoundary_apply_singleton_self, hΔn, Pi.add_apply, Pi.add_apply,
    (canonical_sub_diag_apply n 0).1, (canonical_sub_diag_apply n 0).2, Finset.sum_apply,
    Finset.sum_apply] at hc
  simp only [partitionChain_apply, Finset.empty_union, Finset.union_empty,
    Finset.disjoint_empty_left, Finset.disjoint_empty_right, true_and, Fin.val_zero, Nat.zero_mod,
    ite_true, zero_ne_one, ite_false] at hc
  rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hc
  exact one_ne_zero hc

/-- `ss:i_geq_n`, the zero case: if `Δ_n[n] = 0` for every `n`, then `Δ` is the
zero construction (induction on `n - i`, using `c:free_zero`). -/
lemma eq_zero_of_diag_eq_zero (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ)
    (h : ∀ n, Δ n n = 0) (i n : ℕ) : Δ i n = 0 := by
  -- induction on `k ≥ n - i`
  suffices key : ∀ k i n, n ≤ i + k → Δ i n = 0 from key n i n (Nat.le_add_left n i)
  intro k
  induction k with
  | zero =>
    intro i n hn
    have hn' : n ≤ i := by simpa using hn
    rcases Nat.lt_or_eq_of_le hn' with hlt | rfl
    · exact eq_zero_of_lt hΔ hlt
    · exact h n
  | succ k ih =>
    intro i n hn
    rcases Nat.lt_or_ge n (i + k + 1) with hlt | hge
    · exact ih i n (Nat.le_of_lt_succ hlt)
    · -- `n = i + k + 1`; write `n = m + 1`
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i + k, by omega⟩
      -- `(1 + T) Δ_i[m+1] = ∂ Δ_{i+1}[m+1] + Δ_{i+1} ∂[m+1] = 0` by the induction hypothesis
      have hid := hΔ.identity (i + 1) (m + 1)
      rw [Family.prev, Family.onBoundary, ih (i + 1) (m + 1) (by omega), ih (i + 1) m (by omega),
        tensorBoundary_zero, faceSum_zero, add_zero] at hid
      -- so `Δ_i[m+1] = 0` by `c:free_zero`
      exact eq_zero_of_symmetrize_eq_zero (hfree.isFreeChain (by omega)) hid.symm

/-- `ss:i_geq_n`: `Δ_n[n]` and `Δ_{n+1}[n+1]` are both zero or both `∅ ⊗ ∅`. -/
lemma diag_eq_zero_iff_succ (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ) (n : ℕ) :
    Δ n n = 0 ↔ Δ (n + 1) (n + 1) = 0 := by
  constructor
  · intro h
    rcases diag_eq_zero_or hΔ (n + 1) with h' | h'
    · exact h'
    · exact absurd h (diag_ne_zero_of_succ hΔ hfree n h')
  · intro h
    rcases diag_eq_zero_or hΔ n with h' | h'
    · exact h'
    · exact absurd h (diag_succ_ne_zero hΔ hfree n h')

/-- `ss:i_geq_n`: `Δ_n[n] = ∅ ⊗ ∅ = Δᶜⁿ_n[n]` for every `n`. -/
theorem diag_eq_canonical (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hfree : IsFree Δ)
    (n : ℕ) : Δ n n = canonical n n := by
  rw [canonical_self]
  rcases diag_eq_zero_or hΔ n with h | h
  · -- if `Δ_n[n] = 0` then `Δ_m[m] = 0` for all `m`, and `Δ` is the zero construction
    exfalso
    have hall : ∀ m, Δ m m = 0 ↔ Δ 0 0 = 0 := by
      intro m
      induction m with
      | zero => exact Iff.rfl
      | succ m ih => rw [← diag_eq_zero_iff_succ hΔ hfree m, ih]
    have h0 : ∀ m, Δ m m = 0 := fun m => (hall m).mpr ((hall n).mp h)
    obtain ⟨i, m, hne⟩ := hnz
    exact hne (eq_zero_of_diag_eq_zero hΔ hfree h0 i m)
  · exact h

/-- `ss:i_geq_n`: `Δ_i[n] = Δᶜⁿ_i[n]` for `i ≥ n`. -/
theorem eq_canonical_of_le (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hfree : IsFree Δ)
    {i n : ℕ} (h : n ≤ i) : Δ i n = canonical i n := by
  rcases Nat.lt_or_eq_of_le h with hlt | rfl
  · rw [eq_zero_of_lt hΔ hlt, canonical_eq_zero_of_lt hlt]
  · exact diag_eq_canonical hΔ hnz hfree n

/-! ### The deviation from a twisted canonical element

The following two lemmas are the common core of stages 2 and 3: if `Δ` agrees
with `T^ε Δᶜⁿ` at `(i, n)`, then the deviation
`δ = Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]` is an irreducible chain in the kernel of
`π_red ∘ ∂`, hence a sum of partition chains. -/

/-- In `ss:i_equals_n_minus_1` and `ss:proof` (equation `eq:main proof a`): if
`Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then `π_red ∂(Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]) = 0`. -/
lemma reduciblePart_tensorBoundary_deviation (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ)
    {i n : ℕ} {ε : Bool} (h : Δ i n = twist ε (canonical i n)) :
    reduciblePart (tensorBoundary (Δ i (n + 1) + twist ε (canonical i (n + 1)))) = 0 := by
  -- `∂δ = (1 + T) Δ_{i-1}[n+1] + (1 + T) Δᶜⁿ_{i-1}[n+1]`, and both terms are irreducible
  rw [tensorBoundary_deviation hΔ h, reduciblePart_add,
    (reduciblePart_eq_zero_iff _).mpr (hirr.prev i (n + 1)).symmetrize,
    (reduciblePart_eq_zero_iff _).mpr (isIrreducible_canonical.prev i (n + 1)).symmetrize, add_zero]

/-- In `ss:i_equals_n_minus_1` and `ss:proof`: if `Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then
`Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]` is a sum of partition chains (by
`st:augmented_partition_subcomplex`, its degree being at least `n + 1`). -/
lemma exists_deviation_eq_sum_partitionChain (hΔ : IsCupIConstruction Δ)
    (hirr : IsIrreducible Δ) {i n : ℕ} {ε : Bool} (h : Δ i n = twist ε (canonical i n)) :
    ∃ S : Finset (DeletedVertices (n + 1)),
      Δ i (n + 1) + twist ε (canonical i (n + 1)) = ∑ U ∈ S, partitionChain U := by
  apply exists_eq_sum_partitionChain
  · -- the deviation is irreducible
    exact (hirr.chain i (n + 1)).add ((isIrreducible_canonical.chain i (n + 1)).twist ε)
  · -- and has degree at least `n + 1`, since both `Δ_i[n+1]` and `Δᶜⁿ_i[n+1]` do
    intro V W hVW
    by_cases hΔ' : Δ i (n + 1) (V, W) = 0
    · rw [Pi.add_apply, hΔ', zero_add] at hVW
      cases ε
      · exact isCupIConstruction_canonical.card_add_card_le hVW
      · rw [add_comm]
        exact isCupIConstruction_canonical.card_add_card_le hVW
    · exact hΔ.card_add_card_le hΔ'
  · exact reduciblePart_tensorBoundary_deviation hΔ hirr h

/-! ### Stage 2: `i = n - 1` (`ss:i_equals_n_minus_1`), stated for `Δ_n[n+1]` -/

/-- `ss:i_equals_n_minus_1`: `(1 + T) Δ_n[n+1] = (1 + T) Δᶜⁿ_n[n+1]`, from stage 1. -/
lemma symmetrize_sub_diag (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hfree : IsFree Δ)
    (n : ℕ) : symmetrize (Δ n (n + 1)) = symmetrize (canonical n (n + 1)) :=
  symmetrize_sub_diag_of_diag hΔ n ((diag_eq_canonical hΔ hnz hfree (n + 1)).trans
    (canonical_self (n + 1)))

/-- The coefficients of `∑_{u ∈ S} ζ_{u}` at `∅ ⊗ {w}` and `{w} ⊗ ∅` are both `[w ∈ S]`. -/
lemma sum_partitionChain_singleton_apply {n : ℕ} (S : Finset (Fin (n + 1))) (w : Fin (n + 1)) :
    (∑ u ∈ S, partitionChain {u}) (∅, {w}) = (if w ∈ S then 1 else 0) ∧
      (∑ u ∈ S, partitionChain {u}) ({w}, ∅) = (if w ∈ S then 1 else 0) := by
  simp [Finset.sum_apply, partitionChain_apply, Finset.singleton_inj]

/-- `ss:i_equals_n_minus_1`, last paragraph: if `∂ ∑_{u ∈ S} ζ_{u} = 0` then
`S` is empty or everything, i.e. `ξ` is constant. -/
lemma eq_empty_or_eq_univ_of_tensorBoundary_eq_zero {n : ℕ} (S : Finset (Fin (n + 1)))
    (h : tensorBoundary (∑ u ∈ S, partitionChain {u}) = 0) : S = ∅ ∨ S = Finset.univ := by
  by_contra hS
  obtain ⟨h₁, h₂⟩ := not_or.mp hS
  -- otherwise there are `u ∈ S` and `ū ∉ S`
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h₁
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra hall
    push Not at hall
    exact h₂ (Finset.eq_univ_iff_forall.mpr hall)
  -- in particular `n ≥ 1`, since `u ≠ ū`
  have hn : 1 ≤ n := by
    by_contra hn
    have hu' := u.isLt
    have hv' := v.isLt
    exact hv (Fin.ext (by omega : u.val = v.val) ▸ hu)
  -- the partition chain `ζ_{u, ū}` survives in `∂ ∑_{u ∈ S} ζ_{u}`: the coefficient of
  -- `{u} ⊗ {ū}` is `[ū ∈ S] + [u ∈ S] = 1`
  have hc := congrFun h ({u}, {v})
  rw [tensorBoundary_apply, Pi.zero_apply, Finset.card_singleton, Finset.card_singleton,
    ite_eq_left hn, ite_eq_left hn,
    Finset.sum_singleton, Finset.sum_singleton, Finset.erase_singleton, Finset.erase_singleton,
    (sum_partitionChain_singleton_apply S v).1, (sum_partitionChain_singleton_apply S u).2,
    ite_eq_left hu, ite_eq_right hv, zero_add] at hc
  exact one_ne_zero hc

/-- `ss:i_equals_n_minus_1`, equation `eq:bd_triangle`, for `n = 1` (`δ = 0`). -/
lemma tensorBoundary_sub_diag_deviation_zero (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hfree : IsFree Δ) : tensorBoundary (Δ 0 1 + canonical 0 1) = 0 := by
  -- `Δ_0[0] = Δᶜⁿ_0[0]`, so `∂(Δ_0[1] + Δᶜⁿ_0[1]) = (1 + T) Δ_{-1}[1] + (1 + T) Δᶜⁿ_{-1}[1] = 0`
  have h := tensorBoundary_deviation hΔ (ε := false) (i := 0) (n := 0)
    (diag_eq_canonical hΔ hnz hfree 0)
  rw [twist_false] at h
  rw [h, Family.prev, Family.prev, symmetrize_zero, add_zero]

/-- `ss:i_equals_n_minus_1`, equation `eq:bd_triangle`, for `n ≥ 2`, assuming the
induction hypothesis `Δ_{n-2}[n-1] = T^ε Δᶜⁿ_{n-2}[n-1]`. -/
lemma tensorBoundary_sub_diag_deviation_succ (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) {m : ℕ} {ε : Bool}
    (ih : Δ m (m + 1) = twist ε (canonical m (m + 1))) :
    tensorBoundary (Δ (m + 1) (m + 2) + canonical (m + 1) (m + 2)) = 0 := by
  -- `∂(Δ_{n-1}[n] + Δᶜⁿ_{n-1}[n]) = (1 + T) Δ_{n-2}[n] + (1 + T) Δᶜⁿ_{n-2}[n] = (1 + T) δ`, where
  -- `δ = Δ_{n-2}[n] + T^ε Δᶜⁿ_{n-2}[n]`, using `Δ_{n-1}[n-1] = Δᶜⁿ_{n-1}[n-1]`
  have h := tensorBoundary_deviation hΔ (ε := false) (i := m + 1) (n := m + 1)
    (diag_eq_canonical hΔ hnz hfree (m + 1))
  rw [twist_false] at h
  rw [h, Family.prev, Family.prev, ← symmetrize_twist ε (canonical m (m + 2)), ← symmetrize_add]
  -- `δ` is a sum of partition chains, which are fixed by `T`, so `(1 + T) δ = 0`
  obtain ⟨S, hS⟩ := exists_deviation_eq_sum_partitionChain hΔ hirr ih
  rw [hS]
  exact symmetrize_sum_partitionChain S

/-- `ss:i_equals_n_minus_1`, the conclusion: `eq:bd_triangle` forces `ξ ≡ 0` or `ξ ≡ 1`,
that is `Δ_n[n+1] = Δᶜⁿ_n[n+1]` or `Δ_n[n+1] = T Δᶜⁿ_n[n+1]`. -/
lemma sub_diag_of_tensorBoundary_eq_zero (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hfree : IsFree Δ) (n : ℕ) (hbd : tensorBoundary (Δ n (n + 1) + canonical n (n + 1)) = 0) :
    ∃ ε : Bool, Δ n (n + 1) = twist ε (canonical n (n + 1)) := by
  -- by `c:free_xi`, `Δ_n[n+1] = ∑_{U ∈ P^{n+1}_1} U^ξ ⊗ U^ξ̄` (`eq:triangle_n-1_n`)
  obtain ⟨ξ, hξ⟩ := exists_eq_sum_twist_parityPart
    (hfree.isFreeChain (Nat.ne_of_lt (Nat.lt_add_one n))) (Nat.lt_add_one n)
    (symmetrize_sub_diag hΔ hnz hfree n)
  rw [Nat.add_sub_cancel_left] at hξ
  -- so `Δ_n[n+1] + Δᶜⁿ_n[n+1] = ∑_{ξ{u} = 1} ζ_{u}`
  have hsum : Δ n (n + 1) + canonical n (n + 1) =
      ∑ u ∈ Finset.univ.filter (fun u => ξ {u} = true), partitionChain {u} := by
    rw [hξ]
    exact sub_diag_add_canonical n ξ
  -- and `∂` of this sum vanishes, so `ξ` is constant
  rw [hsum] at hbd
  rcases eq_empty_or_eq_univ_of_tensorBoundary_eq_zero _ hbd with hS | hS
  · -- `ξ ≡ 0`: `Δ_n[n+1] = Δᶜⁿ_n[n+1]`
    refine ⟨false, ?_⟩
    rw [hS, Finset.sum_empty] at hsum
    rw [twist_false]
    exact TensorChain.add_eq_zero_iff.mp hsum
  · -- `ξ ≡ 1`: `Δ_n[n+1] + Δᶜⁿ_n[n+1] = ∑_u ζ_{u} = (1 + T) Δᶜⁿ_n[n+1]`, so
    -- `Δ_n[n+1] = T Δᶜⁿ_n[n+1]`
    refine ⟨true, ?_⟩
    rw [hS, ← symmetrize_canonical_sub_diag, symmetrize, add_comm (Δ n (n + 1))] at hsum
    rw [twist_true]
    exact add_left_cancel hsum

/-- `ss:i_equals_n_minus_1`: `Δ_n[n+1] = T^ε Δᶜⁿ_n[n+1]` for some `ε`. -/
theorem sub_diag (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hirr : IsIrreducible Δ)
    (hfree : IsFree Δ) (n : ℕ) : ∃ ε : Bool, Δ n (n + 1) = twist ε (canonical n (n + 1)) := by
  induction n with
  | zero =>
    exact sub_diag_of_tensorBoundary_eq_zero hΔ hnz hfree 0
      (tensorBoundary_sub_diag_deviation_zero hΔ hnz hfree)
  | succ m ih =>
    obtain ⟨ε, hε⟩ := ih
    exact sub_diag_of_tensorBoundary_eq_zero hΔ hnz hfree (m + 1)
      (tensorBoundary_sub_diag_deviation_succ hΔ hnz hirr hfree hε)

/-! ### Stage 3: `i ≤ n - 2` (`ss:proof`) -/

/-- The twist `ε_i` of `ss:proof`, read off from `Δ_i[i+1]`: `false` (that is,
`0`) if `Δ_i[i+1] = Δᶜⁿ_i[i+1]`, and `true` otherwise. -/
def epsilon (Δ : Family) (i : ℕ) : Bool :=
  decide (Δ i (i + 1) ≠ canonical i (i + 1))

/-- `ss:proof`: `Δ_i[i+1] = T^{ε_i} Δᶜⁿ_i[i+1]`. -/
lemma sub_diag_eq_twist_epsilon (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) (i : ℕ) :
    Δ i (i + 1) = twist (epsilon Δ i) (canonical i (i + 1)) := by
  unfold epsilon
  by_cases h : Δ i (i + 1) = canonical i (i + 1)
  · rw [decide_eq_false (not_not.mpr h), twist_false, h]
  · rw [decide_eq_true h, twist_true]
    -- by `ss:i_equals_n_minus_1`, `Δ_i[i+1]` is `Δᶜⁿ_i[i+1]` or `T Δᶜⁿ_i[i+1]`, and not the former
    obtain ⟨ε, hε⟩ := sub_diag hΔ hnz hirr hfree i
    cases ε
    · exact absurd hε h
    · exact hε

/-- `ss:proof`: if `Δ_{i+1} = T^ε Δᶜⁿ_{i+1}` at `[n]` and `[n+1]`, then
`(1 + T) Δ_i[n+1] = (1 + T) Δᶜⁿ_i[n+1]`. -/
lemma symmetrize_eq_of_succ (hΔ : IsCupIConstruction Δ) {i n : ℕ} {ε : Bool}
    (h₀ : Δ (i + 1) n = twist ε (canonical (i + 1) n))
    (h₁ : Δ (i + 1) (n + 1) = twist ε (canonical (i + 1) (n + 1))) :
    symmetrize (Δ i (n + 1)) = symmetrize (canonical i (n + 1)) := by
  -- `(1 + T) Δ_i[n+1] = ∂ Δ_{i+1}[n+1] + Δ_{i+1} ∂[n+1]`, which is
  -- `T^ε (∂ Δᶜⁿ_{i+1}[n+1] + Δᶜⁿ_{i+1} ∂[n+1]) = T^ε (1 + T) Δᶜⁿ_i[n+1]`
  have hid := hΔ.identity (i + 1) (n + 1)
  have hcan := canonical_identity (i + 1) (n + 1)
  rw [Family.prev] at hid hcan
  rw [← hid, h₁, tensorBoundary_twist, Family.onBoundary_succ_of_eq_twist h₀, ← twist_add, hcan,
    twist_symmetrize]

/-- The coefficient of `V ⊗ W` in `∑_{U ∈ s} U^ξ ⊗ U^ξ̄`, when `V ∪ W ∈ s`: only the
summand `U = V ∪ W` can contribute, and it does so exactly when `V ⊗ W` is its
chosen element `T^{ξ(U)} (U^0 ⊗ U^1)`. -/
lemma sum_twist_tensor_parityPart_apply {n : ℕ} (s : Finset (DeletedVertices n))
    (ξ : DeletedVertices n → Bool) (V W : DeletedVertices n) (hs : V ∪ W ∈ s) :
    (∑ U ∈ s, twist (ξ U) (tensor (parityPart U 0) (parityPart U 1))) (V, W) =
      if (V, W) = (if ξ (V ∪ W) then (paritySplit (V ∪ W)).swap else paritySplit (V ∪ W))
      then 1 else 0 := by
  -- the summand of `U` is the basis element `T^{ξ(U)} (U^0 ⊗ U^1)`, whose factors have union `U`
  have hterm : ∀ U, twist (ξ U) (tensor (parityPart U 0) (parityPart U 1)) (V, W) =
      if (V, W) = (if ξ U then (paritySplit U).swap else paritySplit U) then 1 else 0 := by
    intro U
    change twist (ξ U) (tensor (paritySplit U).1 (paritySplit U).2) (V, W) = _
    rw [twist_tensor, tensor_apply]
  have hunion : ∀ U, (if ξ U then (paritySplit U).swap else paritySplit U).1 ∪
      (if ξ U then (paritySplit U).swap else paritySplit U).2 = U := by
    intro U
    split_ifs
    · exact (Finset.union_comm _ _).trans (parityPart_zero_union_one U)
    · exact parityPart_zero_union_one U
  rw [Finset.sum_apply]
  simp only [hterm]
  refine Finset.sum_eq_single_of_mem (V ∪ W) hs (fun U _ hU => ?_)
  rw [ite_eq_right]
  intro hVW
  -- `V ⊗ W` cannot be the chosen element of `U ≠ V ∪ W`
  apply hU
  rw [← hunion U, ← hVW]

/-- A set `U` with at least two elements has a partition `(V, W)` different from a given
partition `p` and from its transpose `T p`. -/
lemma exists_partition_ne {n : ℕ} (U : DeletedVertices n) (hU : 2 ≤ U.card)
    (p : DeletedVertices n × DeletedVertices n) (hp : p.1 ∪ p.2 = U) :
    ∃ V W, V ∪ W = U ∧ Disjoint V W ∧ (V, W) ≠ p ∧ (V, W) ≠ p.swap := by
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  by_cases h : p.1 = ∅ ∨ p.2 = ∅
  · -- one factor of `p` is empty and the other is `U`; use `{u} ⊗ U∖u`
    refine ⟨{u}, U.erase u, Finset.insert_erase hu, Finset.disjoint_singleton_left.mpr
      (Finset.notMem_erase u U), ?_, ?_⟩
    · intro heq
      rw [Prod.ext_iff] at heq
      -- `{u} = p.1` is neither `∅` nor `U`
      rcases h with h | h
      · exact Finset.singleton_ne_empty u (heq.1.trans h)
      · rw [h, Finset.union_empty] at hp
        have := congrArg Finset.card (heq.1.trans hp)
        rw [Finset.card_singleton] at this
        omega
    · intro heq
      rw [Prod.ext_iff] at heq
      -- `{u} = p.2` is neither `∅` nor `U`
      rcases h with h | h
      · rw [h, Finset.empty_union] at hp
        have := congrArg Finset.card (heq.1.trans hp)
        rw [Finset.card_singleton] at this
        omega
      · exact Finset.singleton_ne_empty u (heq.1.trans h)
  · -- both factors of `p` are non-empty; use `∅ ⊗ U`
    push Not at h
    refine ⟨∅, U, Finset.empty_union U, Finset.disjoint_empty_left U, ?_, ?_⟩
    · intro heq
      exact h.1.ne_empty (congrArg Prod.fst heq).symm
    · intro heq
      exact h.2.ne_empty (congrArg Prod.fst heq).symm

/-- `ss:proof`, the counting step: if `n - i ≥ 2` and
`∑_U U^ξ ⊗ U^ξ̄ + T^ε Δᶜⁿ_i[n]` is a sum of partition chains, then `ξ ≡ ε`
(a partition chain has `2^{n-i} > 2` summands, while the left side has at
most two summands with a given union). -/
lemma choice_eq_of_eq_sum_partitionChain {i n : ℕ} (hk : i + 2 ≤ n)
    (ξ : DeletedVertices n → Bool) (ε : Bool) (S : Finset (DeletedVertices n))
    (h : (∑ U ∈ Finset.powersetCard (n - i) Finset.univ,
        twist (ξ U) (tensor (parityPart U 0) (parityPart U 1))) + twist ε (canonical i n) =
      ∑ U ∈ S, partitionChain U) :
    ∀ U ∈ Finset.powersetCard (n - i) Finset.univ, ξ U = ε := by
  intro U₀ hU₀
  by_contra hne
  have hcard : U₀.card = n - i := (Finset.mem_powersetCard.mp hU₀).2
  -- write `p = U₀^0 ⊗ U₀^1`; the chosen elements of `U₀` for `ξ` and for `ε` are `p` and `T p`
  set p := paritySplit U₀ with hp
  have hpU : p.1 ∪ p.2 = U₀ := parityPart_zero_union_one U₀
  have hpdisj : Disjoint p.1 p.2 := disjoint_parityPart_zero_one U₀
  have hpswap : p.swap ≠ p := paritySplit_swap_ne (Finset.card_pos.mp (by omega))
  -- `T^ε Δᶜⁿ_i[n] = ∑_U T^ε (U^0 ⊗ U^1)`
  have hcan : twist ε (canonical i n) = ∑ U ∈ Finset.powersetCard (n - i) Finset.univ,
      twist ((fun _ => ε) U) (tensor (parityPart U 0) (parityPart U 1)) := by
    rw [canonical, ite_eq_left (by omega), twist_sum]
  -- the coefficient of `δ` at a partition `(V, W)` of `U₀`
  have hδ : ∀ V W, V ∪ W = U₀ → Disjoint V W →
      ((if (V, W) = (if ξ U₀ then p.swap else p) then 1 else 0) +
        if (V, W) = (if ε then p.swap else p) then 1 else 0) =
          if U₀ ∈ S then (1 : ZMod 2) else 0 := by
    intro V W hVW hd
    have hc := congrFun h (V, W)
    rw [Pi.add_apply, hcan, sum_twist_tensor_parityPart_apply _ _ _ _ (hVW ▸ hU₀),
      sum_twist_tensor_parityPart_apply _ _ _ _ (hVW ▸ hU₀), sum_partitionChain_apply, hVW] at hc
    simpa [hd] using hc
  -- at `p` itself, `δ` has coefficient `1`, so `U₀ ∈ S`
  have hS : U₀ ∈ S := by
    have h1 := hδ p.1 p.2 hpU hpdisj
    rw [Prod.mk.eta] at h1
    -- exactly one of the two chosen elements is `p`, the other being `T p ≠ p`
    have hone : ((if p = (if ξ U₀ then p.swap else p) then 1 else 0) +
        if p = (if ε then p.swap else p) then 1 else 0) = (1 : ZMod 2) := by
      cases hξ : ξ U₀ <;> cases hε : ε
      · exact absurd rfl (hξ ▸ hε ▸ hne)
      · simp [Ne.symm hpswap]
      · simp [Ne.symm hpswap]
      · exact absurd rfl (hξ ▸ hε ▸ hne)
    rw [hone] at h1
    by_contra hS
    rw [ite_eq_right hS] at h1
    exact one_ne_zero h1
  -- so every partition of `U₀` has coefficient `1` in `δ`; but a partition other than
  -- `p`, `T p` has coefficient `0`
  obtain ⟨V, W, hVW, hd, hVp, hVp'⟩ := exists_partition_ne U₀ (by omega) p hpU
  have h0 := hδ V W hVW hd
  rw [ite_eq_left hS] at h0
  have hz : ∀ b : Bool, (if (V, W) = (if b then p.swap else p) then (1 : ZMod 2) else 0) = 0 := by
    intro b
    cases b
    · exact ite_eq_right hVp
    · exact ite_eq_right hVp'
  rw [hz, hz, add_zero] at h0
  exact zero_ne_one h0

/-- `ss:proof`, the induction step: for `n + 1 - i ≥ 2`, if
`Δ_{i+1}[n] = T^{ε'} Δᶜⁿ_{i+1}[n]`, `Δ_{i+1}[n+1] = T^{ε'} Δᶜⁿ_{i+1}[n+1]` and
`Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then `Δ_i[n+1] = T^ε Δᶜⁿ_i[n+1]`. -/
lemma eq_twist_succ (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ) (hfree : IsFree Δ)
    {i n : ℕ} {ε ε' : Bool} (hk : i + 1 ≤ n)
    (h₀ : Δ (i + 1) n = twist ε' (canonical (i + 1) n))
    (h₁ : Δ (i + 1) (n + 1) = twist ε' (canonical (i + 1) (n + 1)))
    (h : Δ i n = twist ε (canonical i n)) :
    Δ i (n + 1) = twist ε (canonical i (n + 1)) := by
  -- `(1 + T) Δ_i[n+1] = (1 + T) Δᶜⁿ_i[n+1]`, so by `c:free_xi`, `Δ_i[n+1] = ∑ U^ξ ⊗ U^ξ̄`
  obtain ⟨ξ, hξ⟩ := exists_eq_sum_twist_parityPart (hfree.isFreeChain (by omega)) (by omega)
    (symmetrize_eq_of_succ hΔ h₀ h₁)
  -- the deviation `δ = Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]` is a sum of partition chains
  obtain ⟨S, hS⟩ := exists_deviation_eq_sum_partitionChain hΔ hirr h
  rw [hξ] at hS
  -- so `ξ ≡ ε` by the counting step, and `Δ_i[n+1] = ∑ T^ε (U^0 ⊗ U^1) = T^ε Δᶜⁿ_i[n+1]`
  have hξε := choice_eq_of_eq_sum_partitionChain (by omega) ξ ε S hS
  rw [hξ, Finset.sum_congr rfl (fun U hU => by rw [hξε U hU]), ← twist_sum, canonical,
    ite_eq_left (by omega)]

/-- For `n ≤ i`, `Δᶜⁿ_i[n]` is `0` or `∅ ⊗ ∅`, hence fixed by `T`. -/
lemma twist_canonical_of_le (ε : Bool) {i n : ℕ} (h : n ≤ i) :
    twist ε (canonical i n) = canonical i n := by
  cases ε
  · rfl
  · rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · rw [canonical_eq_zero_of_lt hlt, twist_true, transpose_zero]
    · rw [canonical_self, twist_true, transpose_tensor]

/-- `ss:proof`: `Δ_i[n] = T^{ε_i} Δᶜⁿ_i[n]` for all `i, n` (induction on `n - i`). -/
theorem eq_twist_epsilon (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) (i n : ℕ) :
    Δ i n = twist (epsilon Δ i) (canonical i n) := by
  -- induction on `k ≥ n - i`
  suffices key : ∀ k i n, n ≤ i + k → Δ i n = twist (epsilon Δ i) (canonical i n) from
    key n i n (Nat.le_add_left n i)
  intro k
  induction k with
  | zero =>
    -- `k = 0`: `Δ_i[n] = Δᶜⁿ_i[n]` by `ss:i_geq_n`, and these elements are fixed by `T`
    intro i n hn
    have hn' : n ≤ i := by simpa using hn
    rw [eq_canonical_of_le hΔ hnz hfree hn', twist_canonical_of_le _ hn']
  | succ k ih =>
    intro i n hn
    rcases Nat.lt_or_ge n (i + k + 1) with hlt | hge
    · exact ih i n (Nat.le_of_lt_succ hlt)
    · -- `n = i + k + 1`
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i + k, by omega⟩
      cases k with
      | zero =>
        -- `k = 1`: the choice of `ε_i` (`ss:i_equals_n_minus_1`)
        obtain rfl : m = i := by omega
        exact sub_diag_eq_twist_epsilon hΔ hnz hirr hfree _
      | succ k =>
        -- `k ≥ 2`: the induction step, from `Δ_{i+1}[m]`, `Δ_{i+1}[m+1]` and `Δ_i[m]`
        exact eq_twist_succ hΔ hirr hfree (by omega) (ih (i + 1) m (by omega))
          (ih (i + 1) (m + 1) (by omega)) (ih i m (by omega))

/-- The classification half of the main theorem, in coefficient form: a
non-zero, irreducible and free cup-i construction is a twist of the canonical
one, with a twist depending on `i` only. -/
theorem classification (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) :
    ∃ ε : ℕ → Bool, ∀ i n, Δ i n = twist (ε i) (canonical i n) :=
  ⟨epsilon Δ, eq_twist_epsilon hΔ hnz hirr hfree⟩

end LeanAxiomatic
