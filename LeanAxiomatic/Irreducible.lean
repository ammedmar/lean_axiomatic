/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Chains
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Irreducibility (`sec/irreducible.tex`)

Partition chains, the augmented boundary, and theorem
`st:augmented_partition_subcomplex`: an irreducible chain whose augmented
boundary has no reducible part is a sum of partition chains. We work with
coefficients throughout; the Koszul and Hopf algebra language of the paper is
not formalized.

The augmented complex `P̂(Δⁿ)` has the same basis as `P(Δⁿ)` together with the
full subset in degree `-1`. Since `TensorChain n` already allows the full
subset, both complexes share the ambient space `TensorChain n`; they differ
only in the boundary.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### Irreducible chains and the reducible projection -/

/-- A chain is irreducible if every summand `V ⊗ W` has `V ∩ W = ∅`. -/
def IsIrreducibleChain (ζ : TensorChain n) : Prop :=
  ∀ V W, ζ (V, W) ≠ 0 → Disjoint V W

/-- The projection `π_red` onto the span of the reducible basis elements
(those `V ⊗ W` with `V ∩ W ≠ ∅`). -/
def reduciblePart (ζ : TensorChain n) : TensorChain n :=
  fun p => if Disjoint p.1 p.2 then 0 else ζ p

/-- `π_red ζ = 0` exactly when `ζ` is irreducible. -/
lemma reduciblePart_eq_zero_iff (ζ : TensorChain n) :
    reduciblePart ζ = 0 ↔ IsIrreducibleChain ζ := by
  constructor
  · intro h V W hne
    by_contra hVW
    -- the coefficient of the reducible `V ⊗ W` in `π_red ζ = 0` is `⟨ζ; V ⊗ W⟩`
    have h' := congrFun h (V, W)
    simp only [reduciblePart, hVW, ite_false, Pi.zero_apply] at h'
    exact hne h'
  · intro h
    funext ⟨V, W⟩
    simp only [reduciblePart, Pi.zero_apply]
    split_ifs with hVW
    · rfl
    · by_contra hne
      exact hVW (h V W hne)

/-- `π_red` is additive. -/
lemma reduciblePart_add (ζ η : TensorChain n) :
    reduciblePart (ζ + η) = reduciblePart ζ + reduciblePart η := by
  funext p
  simp only [reduciblePart, Pi.add_apply]
  split_ifs <;> simp

/-- The zero chain is irreducible. -/
lemma IsIrreducibleChain.zero : IsIrreducibleChain (0 : TensorChain n) :=
  fun _ _ h => absurd rfl h

/-- Sums of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.add {ζ η : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (hη : IsIrreducibleChain η) : IsIrreducibleChain (ζ + η) := by
  intro V W h
  by_cases hζ' : ζ (V, W) = 0
  · rw [Pi.add_apply, hζ', zero_add] at h
    exact hη V W h
  · exact hζ V W hζ'

/-- Finite sums of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.sum {ι : Type*} {s : Finset ι} {f : ι → TensorChain n}
    (hf : ∀ k ∈ s, IsIrreducibleChain (f k)) : IsIrreducibleChain (∑ k ∈ s, f k) := by
  intro V W h
  rw [Finset.sum_apply] at h
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hf k hk V W hne

/-- Twists of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.twist {ζ : TensorChain n} (ε : Bool) (hζ : IsIrreducibleChain ζ) :
    IsIrreducibleChain (twist ε ζ) := by
  cases ε
  · exact hζ
  · intro V W h
    exact (hζ W V h).symm

/-- Symmetrizations of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.symmetrize {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ) :
    IsIrreducibleChain (symmetrize ζ) :=
  hζ.add (hζ.twist true)

/-! ### Partition chains -/

/-- The partition chain `ζ_U = ∑ V ⊗ W` over all `V ⊔ W = U`. -/
def partitionChain (U : DeletedVertices n) : TensorChain n :=
  ∑ V ∈ U.powerset, tensor V (U \ V)

/-- The coefficient of `V ⊗ W` in `ζ_U` is `1` exactly when `V ∩ W = ∅` and
`V ∪ W = U`. In particular, partition chains of distinct sets share no basis
elements. -/
lemma partitionChain_apply (U V W : DeletedVertices n) :
    partitionChain U (V, W) = if Disjoint V W ∧ V ∪ W = U then 1 else 0 := by
  -- by definition, the coefficient is `[V ⊆ U] [W = U ∖ V]`
  have h : partitionChain U (V, W) = if V ⊆ U ∧ W = U \ V then 1 else 0 := by
    simp only [partitionChain, Finset.sum_apply, tensor_apply, Prod.mk.injEq, ite_and,
      Finset.sum_ite_eq, Finset.mem_powerset]
  rw [h]
  -- and `V ⊆ U`, `W = U ∖ V` is the same as `V ∩ W = ∅`, `V ∪ W = U`
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨hVU, rfl⟩
    exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hVU⟩
  · rintro ⟨hVW, rfl⟩
    exact ⟨Finset.subset_union_left, (Finset.union_sdiff_cancel_left hVW).symm⟩

/-- The coefficient of `V ⊗ W` in a sum of partition chains `∑_{U ∈ S} ζ_U` is `1`
exactly when `V ∩ W = ∅` and `V ∪ W ∈ S`. -/
lemma sum_partitionChain_apply (S : Finset (DeletedVertices n)) (V W : DeletedVertices n) :
    (∑ U ∈ S, partitionChain U) (V, W) = if Disjoint V W ∧ V ∪ W ∈ S then 1 else 0 := by
  simp only [Finset.sum_apply, partitionChain_apply, ite_and]
  split_ifs <;> simp_all

/-- The partition chain of a singleton: `ζ_{u} = {u} ⊗ ∅ + ∅ ⊗ {u}`. -/
lemma partitionChain_singleton (u : Fin (n + 1)) :
    partitionChain {u} = tensor {u} ∅ + tensor ∅ {u} := by
  -- the subsets of `{u}` are `∅` and `{u}`
  have hpow : ({u} : DeletedVertices n).powerset = {∅, {u}} := by
    rw [← Finset.insert_empty, Finset.powerset_insert, Finset.powerset_empty]
    rfl
  rw [partitionChain, hpow, Finset.sum_pair (Finset.empty_ne_singleton u)]
  simp [add_comm]

/-- Partition chains are fixed by `T`. -/
lemma transpose_partitionChain (U : DeletedVertices n) :
    transpose (partitionChain U) = partitionChain U := by
  funext ⟨V, W⟩
  change partitionChain U (W, V) = partitionChain U (V, W)
  rw [partitionChain_apply, partitionChain_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.symm, (Finset.union_comm V W).trans h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.symm, (Finset.union_comm W V).trans h₂⟩

/-- Sums of partition chains are in the kernel of `1 + T`. -/
lemma symmetrize_sum_partitionChain (S : Finset (DeletedVertices n)) :
    symmetrize (∑ U ∈ S, partitionChain U) = 0 := by
  apply symmetrize_eq_zero_of_transpose_eq
  rw [transpose_sum]
  exact Finset.sum_congr rfl (fun U _ => transpose_partitionChain U)

/-- Partition chains are irreducible. -/
lemma isIrreducibleChain_partitionChain (U : DeletedVertices n) :
    IsIrreducibleChain (partitionChain U) := by
  intro V W h
  rw [partitionChain_apply] at h
  by_contra hVW
  exact h (ite_eq_right (fun h' => hVW h'.1))

/-! ### The augmented boundary -/

/-- The boundary of a basis element `U` of the augmented complex `P̂(Δⁿ)`, as the
set of its summands: `∂U = ∑_{ū ∉ U} ū.U`, now also in degree `0`. -/
def augmentedSubsetBoundary (U : DeletedVertices n) : Finset (DeletedVertices n) :=
  (Finset.univ \ U).image (fun u => insert u U)

/-- The boundary of `P̂(Δⁿ)^{⊗2}`, the linear extension of
`V ⊗ W ↦ ∂V ⊗ W + V ⊗ ∂W`. -/
def augmentedBoundary (ζ : TensorChain n) : TensorChain n :=
  ∑ p, ζ p • (∑ V' ∈ augmentedSubsetBoundary p.1, tensor V' p.2 +
    ∑ W' ∈ augmentedSubsetBoundary p.2, tensor p.1 W')

/-- `X` is a summand of `∂̂U` exactly when `U = X ∖ x` for some `x ∈ X`. -/
lemma mem_augmentedSubsetBoundary {U X : DeletedVertices n} :
    X ∈ augmentedSubsetBoundary U ↔ ∃ x ∈ X, X.erase x = U := by
  simp only [augmentedSubsetBoundary, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, Finset.mem_insert_self u U, Finset.erase_insert hu⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Finset.notMem_erase x X, Finset.insert_erase hx⟩

/-- The `U` with `X ∈ ∂̂U` are the `X ∖ x` for `x ∈ X`. -/
lemma filter_mem_augmentedSubsetBoundary (X : DeletedVertices n) :
    Finset.univ.filter (fun U => X ∈ augmentedSubsetBoundary U) = X.image X.erase := by
  ext U
  simp [mem_augmentedSubsetBoundary, eq_comm]

/-- The coefficient of `X ⊗ Y` in `∂̂ζ` is
`∑_{x ∈ X} ⟨ζ; X∖x ⊗ Y⟩ + ∑_{y ∈ Y} ⟨ζ; X ⊗ Y∖y⟩`. -/
lemma augmentedBoundary_apply (ζ : TensorChain n) (X Y : DeletedVertices n) :
    augmentedBoundary ζ (X, Y) =
      ∑ x ∈ X, ζ (X.erase x, Y) + ∑ y ∈ Y, ζ (X, Y.erase y) := by
  simp only [augmentedBoundary, smul_add, Finset.sum_add_distrib, Pi.add_apply,
    sum_smul_sum_tensor_left_apply, sum_smul_sum_tensor_right_apply,
    filter_mem_augmentedSubsetBoundary, Finset.sum_image (Finset.erase_injOn _)]

/-- The augmented boundary is additive. -/
lemma augmentedBoundary_add (ζ η : TensorChain n) :
    augmentedBoundary (ζ + η) = augmentedBoundary ζ + augmentedBoundary η := by
  simp only [augmentedBoundary, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The augmented boundary of zero is zero. -/
lemma augmentedBoundary_zero : augmentedBoundary (0 : TensorChain n) = 0 := by
  simp [augmentedBoundary]

/-- The augmented boundary commutes with finite sums. -/
lemma augmentedBoundary_sum {ι : Type*} (s : Finset ι) (f : ι → TensorChain n) :
    augmentedBoundary (∑ k ∈ s, f k) = ∑ k ∈ s, augmentedBoundary (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [augmentedBoundary_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, augmentedBoundary_add, ih]

/-- Equation `eq:reducible_augmented_boundary`, at a basis element `X ⊗ Y` with
`X ∩ Y = {k}`: for irreducible `ζ`, its coefficient in `∂ζ` is
`⟨ζ; X∖k ⊗ Y⟩ + ⟨ζ; X ⊗ Y∖k⟩`. -/
lemma augmentedBoundary_apply_of_inter_eq_singleton {ζ : TensorChain n}
    (hζ : IsIrreducibleChain ζ) (X Y : DeletedVertices n) (k : Fin (n + 1))
    (hk : X ∩ Y = {k}) :
    augmentedBoundary ζ (X, Y) = ζ (X.erase k, Y) + ζ (X, Y.erase k) := by
  have hkXY : k ∈ X ∧ k ∈ Y := Finset.mem_inter.mp (hk ▸ Finset.mem_singleton_self k)
  rw [augmentedBoundary_apply]
  -- for `x ≠ k`, the factors `X ∖ x` and `Y` still share `k`, so `⟨ζ; X∖x ⊗ Y⟩ = 0`
  have h₁ : ∑ x ∈ X, ζ (X.erase x, Y) = ζ (X.erase k, Y) := by
    refine Finset.sum_eq_single_of_mem k hkXY.1 (fun x _ hxk => ?_)
    by_contra hne
    exact Finset.disjoint_left.mp (hζ _ _ hne) (Finset.mem_erase.mpr ⟨hxk.symm, hkXY.1⟩) hkXY.2
  -- and likewise for `y ≠ k`
  have h₂ : ∑ y ∈ Y, ζ (X, Y.erase y) = ζ (X, Y.erase k) := by
    refine Finset.sum_eq_single_of_mem k hkXY.2 (fun y _ hyk => ?_)
    by_contra hne
    exact Finset.disjoint_left.mp (hζ _ _ hne) hkXY.1 (Finset.mem_erase.mpr ⟨hyk.symm, hkXY.2⟩)
  rw [h₁, h₂]

/-- Equation `eq:reducible_augmented_boundary`: for irreducible `ζ`, the
coefficient of `∂ζ` at `X ⊗ Y` vanishes if `X ∩ Y` has at least two elements. -/
lemma augmentedBoundary_apply_of_one_lt_card_inter {ζ : TensorChain n}
    (hζ : IsIrreducibleChain ζ) (X Y : DeletedVertices n) (h : 1 < (X ∩ Y).card) :
    augmentedBoundary ζ (X, Y) = 0 := by
  rw [augmentedBoundary_apply]
  -- removing one element from `X` leaves an element of `X ∩ Y`, so `⟨ζ; X∖x ⊗ Y⟩ = 0`
  have h₁ : ∀ x ∈ X, ζ (X.erase x, Y) = 0 := by
    intro x _
    by_contra hne
    obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_ne h x
    rw [Finset.mem_inter] at hk
    exact Finset.disjoint_left.mp (hζ _ _ hne) (Finset.mem_erase.mpr ⟨hkx, hk.1⟩) hk.2
  -- and likewise for `Y`
  have h₂ : ∀ y ∈ Y, ζ (X, Y.erase y) = 0 := by
    intro y _
    by_contra hne
    obtain ⟨k, hk, hky⟩ := Finset.exists_mem_ne h y
    rw [Finset.mem_inter] at hk
    exact Finset.disjoint_left.mp (hζ _ _ hne) hk.1 (Finset.mem_erase.mpr ⟨hky, hk.2⟩)
  rw [Finset.sum_eq_zero h₁, Finset.sum_eq_zero h₂, add_zero]

/-- The reducible part of the augmented boundary of a partition chain vanishes:
at `X ⊗ Y` with `X ∩ Y = {k}`, the two contributions `X∖k ⊗ Y` and `X ⊗ Y∖k`
are partitions of the same set `X ∪ Y`, so they cancel. -/
lemma augmentedBoundary_partitionChain_apply_of_not_disjoint (U X Y : DeletedVertices n)
    (hXY : ¬ Disjoint X Y) : augmentedBoundary (partitionChain U) (X, Y) = 0 := by
  have hirr := isIrreducibleChain_partitionChain U
  -- `X ∩ Y` is non-empty, so it is a singleton `{k}` or has at least two elements
  rcases Nat.lt_or_ge 1 (X ∩ Y).card with h | h
  · exact augmentedBoundary_apply_of_one_lt_card_inter hirr X Y h
  · have hpos : 0 < (X ∩ Y).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hXY)
    have hcard : (X ∩ Y).card = 1 := by omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
    have hkXY : k ∈ X ∧ k ∈ Y := Finset.mem_inter.mp (hk ▸ Finset.mem_singleton_self k)
    rw [augmentedBoundary_apply_of_inter_eq_singleton hirr X Y k hk, partitionChain_apply,
      partitionChain_apply]
    -- both `X∖k ⊗ Y` and `X ⊗ Y∖k` are partitions of `X ∪ Y`
    have hd₁ : Disjoint (X.erase k) Y := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.erase_inter, hk, Finset.erase_singleton]
    have hd₂ : Disjoint X (Y.erase k) := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_erase, hk, Finset.erase_singleton]
    rw [Finset.erase_union_of_mem hkXY.2, Finset.union_erase_of_mem hkXY.1, if_pos' hd₁,
      if_pos' hd₂]
    exact CharTwo.add_self_eq_zero _
where
  /-- Drop a true conjunct in the condition of an `if`. -/
  if_pos' {P Q : Prop} [Decidable P] [Decidable Q] (hP : P) :
      (if P ∧ Q then (1 : ZMod 2) else 0) = if Q then 1 else 0 := by
    simp [hP]

/-- `c:boundary_partition_chain`, equation `eq:boundary_partition_chain`:
`∂ζ_U = ∑_{ū ∉ U} ζ_{ū.U}` in the augmented complex. -/
lemma augmentedBoundary_partitionChain (U : DeletedVertices n) :
    augmentedBoundary (partitionChain U) =
      ∑ u ∈ Finset.univ \ U, partitionChain (insert u U) := by
  funext ⟨X, Y⟩
  rw [Finset.sum_apply]
  simp only [partitionChain_apply]
  by_cases hXY : Disjoint X Y
  · -- at an irreducible `X ⊗ Y`, both sides count the `u ∉ U` with `X ∪ Y = u.U`
    rw [augmentedBoundary_apply]
    simp only [partitionChain_apply, hXY, true_and]
    -- the summands on the left are `[(X ∪ Y) ∖ x = U]` for `x ∈ X` and for `x ∈ Y`
    have hleft : ∀ x ∈ X, (if Disjoint (X.erase x) Y ∧ X.erase x ∪ Y = U then (1 : ZMod 2) else 0)
        = if (X ∪ Y).erase x = U then 1 else 0 := by
      intro x hx
      have hxY : x ∉ Y := Finset.disjoint_left.mp hXY hx
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxY]
      simp [Finset.disjoint_of_subset_left (Finset.erase_subset x X) hXY]
    have hright : ∀ y ∈ Y, (if Disjoint X (Y.erase y) ∧ X ∪ Y.erase y = U then (1 : ZMod 2) else 0)
        = if (X ∪ Y).erase y = U then 1 else 0 := by
      intro y hy
      have hyX : y ∉ X := Finset.disjoint_right.mp hXY hy
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hyX]
      simp [Finset.disjoint_of_subset_right (Finset.erase_subset y Y) hXY]
    rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright, ← Finset.sum_union hXY,
      Finset.sum_boole, Finset.sum_boole]
    -- `u ∈ X ∪ Y` with `(X ∪ Y) ∖ u = U` is the same as `u ∉ U` with `X ∪ Y = u.U`
    congr 2
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, rfl⟩
      exact ⟨Finset.notMem_erase u _, (Finset.insert_erase hu).symm⟩
    · rintro ⟨hu, hS⟩
      rw [hS]
      exact ⟨Finset.mem_insert_self u U, Finset.erase_insert hu⟩
  · -- at a reducible `X ⊗ Y`, both sides vanish
    simp only [hXY, false_and, ite_false, Finset.sum_const_zero]
    exact augmentedBoundary_partitionChain_apply_of_not_disjoint U X Y hXY

/-- The ordinary and augmented boundaries agree on chains all of whose summands
have factors of positive degree. -/
lemma tensorBoundary_eq_augmentedBoundary {ζ : TensorChain n}
    (h : ∀ V W, ζ (V, W) ≠ 0 → V.card < n ∧ W.card < n) :
    tensorBoundary ζ = augmentedBoundary ζ := by
  unfold tensorBoundary augmentedBoundary boundaryOfBasis
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hp : ζ p = 0
  · rw [hp, zero_smul, zero_smul]
  · obtain ⟨hV, hW⟩ := h p.1 p.2 hp
    simp only [subsetBoundary, hV, hW, ite_true]
    rfl

/-- `eq:boundary_partition_chain` in the ordinary complex, for `|U| < n`; then
no summand of `ζ_U` has a factor of degree `0`, so both boundaries agree. -/
lemma tensorBoundary_partitionChain_of_card_lt (U : DeletedVertices n) (h : U.card < n) :
    tensorBoundary (partitionChain U) = ∑ u ∈ Finset.univ \ U, partitionChain (insert u U) := by
  rw [← augmentedBoundary_partitionChain]
  apply tensorBoundary_eq_augmentedBoundary
  intro V W hVW
  rw [partitionChain_apply] at hVW
  -- a summand `V ⊗ W` of `ζ_U` has `V, W ⊆ U`, hence `|V|, |W| ≤ |U| < n`
  have hU : V ∪ W = U := by
    by_contra hne
    exact hVW (ite_eq_right (fun h' => hne h'.2))
  constructor
  · exact lt_of_le_of_lt (Finset.card_le_card (hU ▸ Finset.subset_union_left)) h
  · exact lt_of_le_of_lt (Finset.card_le_card (hU ▸ Finset.subset_union_right)) h

/-! ### The largest irreducible subcomplex -/

/-- In the proof of `st:augmented_partition_subcomplex`: if `π_red(∂ζ) = 0` then
the coefficients of `ζ` are invariant under basic moves, the transfer of a
single element `k` from the first factor to the second. -/
lemma apply_eq_apply_of_basic_move {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (h : reduciblePart (augmentedBoundary ζ) = 0) (V W : DeletedVertices n)
    (hVW : Disjoint V W) (k : Fin (n + 1)) (hk : k ∈ V) :
    ζ (V, W) = ζ (V.erase k, insert k W) := by
  have hkW : k ∉ W := Finset.disjoint_left.mp hVW hk
  -- the reducible basis element `V ⊗ k.W` has `V ∩ k.W = {k}`
  have hinter : V ∩ insert k W = {k} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, rfl | hv'⟩
      · rfl
      · exact absurd hv (Finset.disjoint_right.mp hVW hv')
    · rintro rfl
      exact ⟨hk, Or.inl rfl⟩
  -- its coefficient in `∂ζ` is `⟨ζ; V∖k ⊗ k.W⟩ + ⟨ζ; V ⊗ W⟩`, and it vanishes
  have hcoef := augmentedBoundary_apply_of_inter_eq_singleton hζ V (insert k W) k hinter
  rw [Finset.erase_insert hkW] at hcoef
  have hzero : augmentedBoundary ζ (V, insert k W) = 0 := by
    have h' := congrFun h (V, insert k W)
    have hnd : ¬ Disjoint V (insert k W) := fun hd =>
      Finset.disjoint_left.mp hd hk (Finset.mem_insert_self k W)
    simpa [reduciblePart, hnd] using h'
  rw [hzero] at hcoef
  -- in `F₂`, `a + b = 0` means `a = b`
  exact (CharTwo.add_eq_zero.mp hcoef.symm).symm

/-- In the proof of `st:augmented_partition_subcomplex`: basic moves connect any
two partitions of the same set, so the coefficients of `ζ` are constant on the
partitions of each `U`. -/
lemma apply_eq_apply_of_union_eq {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (h : reduciblePart (augmentedBoundary ζ) = 0) (V W V' W' : DeletedVertices n)
    (hVW : Disjoint V W) (hVW' : Disjoint V' W') (hU : V ∪ W = V' ∪ W') :
    ζ (V, W) = ζ (V', W') := by
  -- moving the elements of `V` one at a time: `⟨ζ; V ⊗ W⟩ = ⟨ζ; ∅ ⊗ V ∪ W⟩`
  have key : ∀ V W : DeletedVertices n, Disjoint V W → ζ (V, W) = ζ (∅, V ∪ W) := by
    intro V
    induction V using Finset.induction_on with
    | empty =>
      intro W _
      rw [Finset.empty_union]
    | insert a V ha ih =>
      intro W hVW
      -- the basic move of `a`, then the induction hypothesis for `V ⊗ a.W`
      rw [apply_eq_apply_of_basic_move hζ h _ _ hVW a (Finset.mem_insert_self a V),
        Finset.erase_insert ha]
      have hdisj : Disjoint V (insert a W) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨ha, Finset.disjoint_of_subset_left (Finset.subset_insert a V) hVW⟩
      rw [ih (insert a W) hdisj, Finset.union_insert, Finset.insert_union]
  rw [key V W hVW, key V' W' hVW', hU]

/-- `st:augmented_partition_subcomplex`: partition chains span the largest
subcomplex of the irreducible subspace of `P̂(Δⁿ)^{⊗2}`. In the form used: an
irreducible chain `ζ` satisfies `π_red(∂ζ) = 0` if and only if it is a sum of
partition chains. -/
theorem reduciblePart_augmentedBoundary_eq_zero_iff {ζ : TensorChain n}
    (hζ : IsIrreducibleChain ζ) :
    reduciblePart (augmentedBoundary ζ) = 0 ↔
      ∃ S : Finset (DeletedVertices n), ζ = ∑ U ∈ S, partitionChain U := by
  constructor
  · intro h
    -- `S` is the set of unions `V ∪ W` of the summands `V ⊗ W` of `ζ`
    refine ⟨(Finset.univ.filter (fun p : DeletedVertices n × DeletedVertices n => ζ p ≠ 0)).image
      (fun p => p.1 ∪ p.2), ?_⟩
    funext ⟨V, W⟩
    rw [Finset.sum_apply]
    simp only [partitionChain_apply]
    by_cases hVW : Disjoint V W
    · simp only [hVW, true_and, Finset.sum_ite_eq, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ]
      split_ifs with hex
      · -- some summand `V' ⊗ W'` of `ζ` is a partition of `V ∪ W`, and `ζ` is constant on
        -- these partitions
        obtain ⟨⟨V', W'⟩, hne, hU⟩ := hex
        rw [apply_eq_apply_of_union_eq hζ h V W V' W' hVW (hζ V' W' hne) hU.symm]
        exact Fin.eq_one_of_ne_zero _ hne
      · -- no summand of `ζ` is a partition of `V ∪ W`, in particular not `V ⊗ W`
        push Not at hex
        by_contra hne
        exact hex (V, W) hne rfl
    · -- a reducible `V ⊗ W` has coefficient `0` on both sides
      simp only [hVW, false_and, ite_false, Finset.sum_const_zero]
      by_contra hne
      exact hVW (hζ V W hne)
  · rintro ⟨S, rfl⟩
    -- the boundary of a sum of partition chains is a sum of partition chains, hence irreducible
    rw [reduciblePart_eq_zero_iff, augmentedBoundary_sum]
    refine IsIrreducibleChain.sum (fun U _ => ?_)
    rw [augmentedBoundary_partitionChain]
    exact IsIrreducibleChain.sum (fun u _ => isIrreducibleChain_partitionChain _)

/-- After `st:augmented_partition_subcomplex`: for a chain of degree at least `n`
(that is, `|V| + |W| ≤ n` on its support), the ordinary and augmented boundaries
have the same reducible part. (The paper assumes the chain irreducible; this is
not needed.) -/
lemma reduciblePart_tensorBoundary_eq {ζ : TensorChain n}
    (hdeg : ∀ V W, ζ (V, W) ≠ 0 → V.card + W.card ≤ n) :
    reduciblePart (tensorBoundary ζ) = reduciblePart (augmentedBoundary ζ) := by
  funext ⟨X, Y⟩
  simp only [reduciblePart]
  split_ifs with hXY
  · rfl
  rw [tensorBoundary_apply, augmentedBoundary_apply]
  -- the boundaries differ only in terms with the full set as a factor; if `X` is the full
  -- set, a summand `X∖x ⊗ Y` of `ζ` would force `Y = ∅` by the degree assumption, but
  -- `X ∩ Y ≠ ∅`
  have hX : ¬ X.card ≤ n → ∑ x ∈ X, ζ (X.erase x, Y) = 0 := by
    intro hX
    refine Finset.sum_eq_zero (fun x hx => ?_)
    by_contra hne
    have hcard := hdeg _ _ hne
    rw [Finset.card_erase_of_mem hx] at hcard
    have hle := Finset.card_le_univ X
    rw [Fintype.card_fin] at hle
    have hY : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hXY (hY ▸ Finset.disjoint_empty_right X)
  have hY : ¬ Y.card ≤ n → ∑ y ∈ Y, ζ (X, Y.erase y) = 0 := by
    intro hY
    refine Finset.sum_eq_zero (fun y hy => ?_)
    by_contra hne
    have hcard := hdeg _ _ hne
    rw [Finset.card_erase_of_mem hy] at hcard
    have hle := Finset.card_le_univ Y
    rw [Fintype.card_fin] at hle
    have hX : X = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hXY (hX ▸ Finset.disjoint_empty_left Y)
  by_cases h₁ : X.card ≤ n <;> by_cases h₂ : Y.card ≤ n
  · rw [ite_eq_left h₁, ite_eq_left h₂]
  · rw [ite_eq_left h₁, ite_eq_right h₂, hY h₂]
  · rw [ite_eq_right h₁, ite_eq_left h₂, hX h₁]
  · rw [ite_eq_right h₁, ite_eq_right h₂, hX h₁, hY h₂]

/-- After `st:augmented_partition_subcomplex`: an irreducible chain of degree at
least `n` whose ordinary boundary has no reducible part is a sum of partition
chains. -/
theorem exists_eq_sum_partitionChain {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (hdeg : ∀ V W, ζ (V, W) ≠ 0 → V.card + W.card ≤ n)
    (h : reduciblePart (tensorBoundary ζ) = 0) :
    ∃ S : Finset (DeletedVertices n), ζ = ∑ U ∈ S, partitionChain U := by
  rw [reduciblePart_tensorBoundary_eq hdeg] at h
  exact (reduciblePart_augmentedBoundary_eq_zero_iff hζ).mp h

end LeanAxiomatic
