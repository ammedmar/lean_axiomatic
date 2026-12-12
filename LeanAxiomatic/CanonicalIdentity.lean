/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Canonical
import LeanAxiomatic.Irreducible

/-!
# The defining identity of the canonical construction

The paper does not prove that the canonical elements satisfy the cup-i
identity: `sec/existence.tex` imports it from Theorem 10 of
*New formulas for cup-i products and fast computation of Steenrod squares*
(`medina2025fast_sq`). We give a direct proof by comparing coefficients at
every basis element `X ⊗ Y`, in three cases.

* `|X ∩ Y| ≥ 2`: all three terms of the identity vanish.
* `X ∩ Y = {k}`: the coefficient of `∂ Δᶜⁿ_i[n]` is
  `⟨Δᶜⁿ_i[n]; X∖k ⊗ Y⟩ + ⟨Δᶜⁿ_i[n]; X ⊗ Y∖k⟩`, that of `Δᶜⁿ_i ∂[n]` is
  `⟨Δᶜⁿ_i[n-1]; σ_k(X∖k) ⊗ σ_k(Y∖k)⟩`, and these agree because the coface
  `δ_k` preserves the index function (`indexParity_coface`); the right side
  vanishes.
* `X ∩ Y = ∅`: with `U = X ∪ Y`, the coefficient of `∂ Δᶜⁿ_i[n]` counts the
  `u ∈ U` whose removal splits `U ∖ u` as `(X∖u, Y∖u)`. Removing `u` flips the
  index of the elements above `u` (`indexParity_erase`), so these `u` are the
  "cut points" between the elements of `U` on which `X` agrees with `U^0` and
  those on which it disagrees. There are two cut points, or none, unless
  `X = U^0` or `X = U^1`, in which case there is one (`card_filter_cut`);
  this matches the coefficient of `(1 + T) Δᶜⁿ_{i-1}[n]`.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### Cofaces and their inverses -/

/-- The inverse of `P(δ_j)` on the subsets containing `j`: the set of `v` with
`δ_j(v) ∈ X` (the paper's `σ_j(X ∖ j)`). -/
def cofaceInv (j : Fin (n + 2)) (X : DeletedVertices (n + 1)) : DeletedVertices n :=
  Finset.univ.filter (fun v => j.succAbove v ∈ X)

lemma mem_cofaceInv {j : Fin (n + 2)} {X : DeletedVertices (n + 1)} {v : Fin (n + 1)} :
    v ∈ cofaceInv j X ↔ j.succAbove v ∈ X := by
  simp [cofaceInv]

lemma mem_coface {j : Fin (n + 2)} {U : DeletedVertices n} {x : Fin (n + 2)} :
    x ∈ coface j U ↔ x = j ∨ ∃ u ∈ U, j.succAbove u = x := by
  simp [coface]

lemma mem_coface_self (j : Fin (n + 2)) (U : DeletedVertices n) : j ∈ coface j U :=
  Finset.mem_insert_self _ _

lemma succAbove_mem_coface {j : Fin (n + 2)} {U : DeletedVertices n} {u : Fin (n + 1)} :
    j.succAbove u ∈ coface j U ↔ u ∈ U := by
  simp [coface, Fin.succAbove_ne]

/-- `σ_j` undoes `P(δ_j)`. -/
lemma cofaceInv_coface (j : Fin (n + 2)) (V : DeletedVertices n) :
    cofaceInv j (coface j V) = V := by
  ext v
  rw [mem_cofaceInv, succAbove_mem_coface]

/-- `P(δ_j)` undoes `σ_j` on the subsets containing `j`. -/
lemma coface_cofaceInv (j : Fin (n + 2)) {X : DeletedVertices (n + 1)} (hX : j ∈ X) :
    coface j (cofaceInv j X) = X := by
  ext x
  rw [mem_coface]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact hX
    · exact mem_cofaceInv.mp hu
  · intro hx
    by_cases hxj : x = j
    · exact Or.inl hxj
    · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact Or.inr ⟨u, mem_cofaceInv.mpr hx, rfl⟩

/-- The coefficient of `X ⊗ Y` in `P(δ_j)^{⊗2} ζ`: `⟨ζ; σ_j(X∖j) ⊗ σ_j(Y∖j)⟩` if
`j ∈ X ∩ Y`, and `0` otherwise. -/
lemma cofacePush_apply (j : Fin (n + 2)) (ζ : TensorChain n) (X Y : DeletedVertices (n + 1)) :
    cofacePush j ζ (X, Y) =
      if j ∈ X ∧ j ∈ Y then ζ (cofaceInv j X, cofaceInv j Y) else 0 := by
  simp only [cofacePush, pushforward]
  split_ifs with h
  · -- the fibre over `X ⊗ Y` is the single pair `(σ_j(X∖j), σ_j(Y∖j))`
    rw [Finset.sum_eq_single_of_mem (cofaceInv j X, cofaceInv j Y)]
    · simp [coface_cofaceInv j h.1, coface_cofaceInv j h.2]
    · intro p hp hne
      exfalso
      apply hne
      rw [Finset.mem_filter, Prod.mk.injEq] at hp
      rw [← hp.2.1, ← hp.2.2, cofaceInv_coface, cofaceInv_coface]
  · -- the fibre is empty, since `j ∈ P(δ_j)(V)` for every `V`
    refine Finset.sum_eq_zero (fun p hp => ?_)
    exfalso
    rw [Finset.mem_filter, Prod.mk.injEq] at hp
    exact h ⟨hp.2.1 ▸ mem_coface_self j p.1, hp.2.2 ▸ mem_coface_self j p.2⟩

/-- The coefficient of `X ⊗ Y` in `∑_j P(δ_j)^{⊗2} ζ`:
`∑_{k ∈ X ∩ Y} ⟨ζ; σ_k(X∖k) ⊗ σ_k(Y∖k)⟩`. -/
lemma faceSum_apply (ζ : TensorChain n) (X Y : DeletedVertices (n + 1)) :
    faceSum ζ (X, Y) = ∑ k ∈ X ∩ Y, ζ (cofaceInv k X, cofaceInv k Y) := by
  simp only [faceSum, Finset.sum_apply, cofacePush_apply, ← Finset.mem_inter]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `P(δ_k)(V) ∪ P(δ_k)(W)` with `k` removed from the first: `P(δ_k)(V ∪ W)`. -/
lemma image_succAbove_union_coface (k : Fin (n + 2)) (V W : DeletedVertices n) :
    V.image k.succAbove ∪ coface k W = coface k (V ∪ W) := by
  rw [coface, coface, Finset.image_union, Finset.union_insert]

/-- `P(δ_k)(V) ∪ P(δ_k)(W)` with `k` removed from the second: `P(δ_k)(V ∪ W)`. -/
lemma coface_union_image (k : Fin (n + 2)) (V W : DeletedVertices n) :
    coface k V ∪ W.image k.succAbove = coface k (V ∪ W) := by
  rw [coface, coface, Finset.image_union, Finset.insert_union]

/-- `k` is not in the image of `δ_k`. -/
lemma notMem_image_succAbove (k : Fin (n + 2)) (U : DeletedVertices n) :
    k ∉ U.image k.succAbove := by
  simp [Fin.succAbove_ne]

/-- `|P(δ_k)(U)| = |U| + 1`. -/
lemma card_coface (k : Fin (n + 2)) (U : DeletedVertices n) :
    (coface k U).card = U.card + 1 := by
  rw [coface, Finset.card_insert_of_notMem (notMem_image_succAbove k U),
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]

/-- `P(δ_k)(U) ∖ k = δ_k(U)`. -/
lemma erase_coface (k : Fin (n + 2)) (U : DeletedVertices n) :
    (coface k U).erase k = U.image k.succAbove := by
  rw [coface, Finset.erase_insert (notMem_image_succAbove k U)]

/-! ### Parity under cofaces

The coface `δ_k` preserves the index function: `ind_{P(δ_k)(U)}(δ_k(u)) = ind_U(u)`.
Indeed `δ_k(u) = u` for `u < k` and `δ_k(u) = u + 1` for `u ≥ k`, and in the
second case the position also increases by one, because of `k`. -/

/-- `δ_k(u) = u` for `u < k` and `δ_k(u) = u + 1` for `u ≥ k`, on values. -/
lemma val_succAbove (k : Fin (n + 2)) (u : Fin (n + 1)) :
    (k.succAbove u).val = if u.val < k.val then u.val else u.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rwa [Fin.lt_def, Fin.val_castSucc])]
    exact Fin.val_castSucc u
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.val_castSucc]; omega)]
    exact Fin.val_succ u

/-- The elements of `P(δ_k)(U)` below `δ_k(u)` are the images of the elements of `U`
below `u`, together with `k` when `k < δ_k(u)`. -/
lemma filter_lt_coface (k : Fin (n + 2)) (U : DeletedVertices n) (u : Fin (n + 1)) :
    (coface k U).filter (· < k.succAbove u) =
      (if k < k.succAbove u then {k} else ∅) ∪ (U.filter (· < u)).image k.succAbove := by
  ext x
  simp only [Finset.mem_filter, mem_coface, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨rfl | ⟨v, hv, rfl⟩, hlt⟩
    · left
      simp [hlt]
    · right
      exact ⟨v, ⟨hv, Fin.succAbove_lt_succAbove_iff.mp hlt⟩, rfl⟩
  · rintro (h | ⟨v, ⟨hv, hlt⟩, rfl⟩)
    · split_ifs at h with hk
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨Or.inl rfl, hk⟩
      · exact absurd h (Finset.notMem_empty _)
    · exact ⟨Or.inr ⟨v, hv, rfl⟩, Fin.succAbove_lt_succAbove_iff.mpr hlt⟩

/-- The position of `δ_k(u)` in `P(δ_k)(U)` is that of `u` in `U`, plus one if `u ≥ k`. -/
lemma position_coface (k : Fin (n + 2)) (U : DeletedVertices n) (u : Fin (n + 1)) :
    position (coface k U) (k.succAbove u) =
      position U u + if u.val < k.val then 0 else 1 := by
  have hdisj : Disjoint (if k < k.succAbove u then {k} else ∅)
      ((U.filter (· < u)).image k.succAbove) := by
    split_ifs
    · exact Finset.disjoint_singleton_left.mpr (notMem_image_succAbove k _)
    · exact Finset.disjoint_empty_left _
  rw [position, position, filter_lt_coface, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  by_cases h : u.val < k.val
  · have hk : ¬ k < k.succAbove u := by
      rw [Fin.lt_def, val_succAbove, ite_eq_left h]
      omega
    rw [ite_eq_right hk, ite_eq_left h, Finset.card_empty]
    omega
  · have hk : k < k.succAbove u := by
      rw [Fin.lt_def, val_succAbove, ite_eq_right h]
      omega
    rw [ite_eq_left hk, ite_eq_right h, Finset.card_singleton]
    omega

/-- `ind_{P(δ_k)(U)}(δ_k(u)) = ind_U(u)`. -/
lemma indexParity_coface (k : Fin (n + 2)) (U : DeletedVertices n) (u : Fin (n + 1)) :
    indexParity (coface k U) (k.succAbove u) = indexParity U u := by
  rw [indexParity, indexParity, position_coface, val_succAbove]
  split_ifs <;> omega

/-- `(P(δ_k)(U))^ε = δ_k(U^ε)`, together with `k` if `k` has index `ε`. -/
lemma parityPart_coface (k : Fin (n + 2)) (U : DeletedVertices n) (ε : ℕ) :
    parityPart (coface k U) ε =
      (if indexParity (coface k U) k = ε then {k} else ∅) ∪
        (parityPart U ε).image k.succAbove := by
  ext x
  simp only [mem_parityPart, mem_coface, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨rfl | ⟨u, hu, rfl⟩, hind⟩
    · left
      simp [hind]
    · right
      exact ⟨u, ⟨hu, by rwa [indexParity_coface] at hind⟩, rfl⟩
  · rintro (h | ⟨u, ⟨hu, hind⟩, rfl⟩)
    · split_ifs at h with hk
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨Or.inl rfl, hk⟩
      · exact absurd h (Finset.notMem_empty _)
    · exact ⟨Or.inr ⟨u, hu, rfl⟩, by rwa [indexParity_coface]⟩

/-- `(P(δ_k)(U))^ε = δ_k(A)` exactly when `k` does not have index `ε` and `U^ε = A`. -/
lemma parityPart_coface_eq_image_iff (k : Fin (n + 2)) (U A : DeletedVertices n) (ε : ℕ) :
    parityPart (coface k U) ε = A.image k.succAbove ↔
      indexParity (coface k U) k ≠ ε ∧ parityPart U ε = A := by
  rw [parityPart_coface]
  constructor
  · intro h
    have hk : indexParity (coface k U) k ≠ ε := by
      intro hε
      rw [ite_eq_left hε] at h
      exact notMem_image_succAbove k A (h ▸ Finset.mem_union_left _ (Finset.mem_singleton_self k))
    rw [ite_eq_right hk, Finset.empty_union] at h
    exact ⟨hk, Finset.image_injective Fin.succAbove_right_injective h⟩
  · rintro ⟨hk, rfl⟩
    rw [ite_eq_right hk, Finset.empty_union]

/-- `(P(δ_k)(U))^ε = P(δ_k)(A)` exactly when `k` has index `ε` and `U^ε = A`. -/
lemma parityPart_coface_eq_coface_iff (k : Fin (n + 2)) (U A : DeletedVertices n) (ε : ℕ) :
    parityPart (coface k U) ε = coface k A ↔
      indexParity (coface k U) k = ε ∧ parityPart U ε = A := by
  rw [parityPart_coface]
  change _ = insert k (A.image k.succAbove) ↔ _
  constructor
  · intro h
    have hk : indexParity (coface k U) k = ε := by
      by_contra hε
      rw [ite_eq_right hε, Finset.empty_union] at h
      exact notMem_image_succAbove k _ (h ▸ Finset.mem_insert_self k _)
    rw [ite_eq_left hk, ← Finset.insert_eq] at h
    -- remove `k` from both sides
    have h' := congrArg (fun s => Finset.erase s k) h
    simp only [Finset.erase_insert (notMem_image_succAbove k _)] at h'
    exact ⟨hk, Finset.image_injective Fin.succAbove_right_injective h'⟩
  · rintro ⟨hk, rfl⟩
    rw [ite_eq_left hk, ← Finset.insert_eq]

/-- The reducible identity, in the form used for `X ∩ Y = {k}`: for a basis element
`V ⊗ W` of `P(Δⁿ)^{⊗2}` and `X = P(δ_k)(V)`, `Y = P(δ_k)(W)`,
`⟨Δᶜⁿ_i[n+1]; X∖k ⊗ Y⟩ + ⟨Δᶜⁿ_i[n+1]; X ⊗ Y∖k⟩ = ⟨Δᶜⁿ_i[n]; V ⊗ W⟩`. With
`U = V ∪ W`, the summand of `Δᶜⁿ_i[n+1]` on `P(δ_k)(U)` is `δ_k(U^0) ⊗ P(δ_k)(U^1)`
or `P(δ_k)(U^0) ⊗ δ_k(U^1)` according to the index of `k`, since `δ_k`
preserves indices. -/
lemma canonical_coface_apply (i : ℕ) (k : Fin (n + 2)) (V W : DeletedVertices n) :
    canonical i (n + 1) ((coface k V).erase k, coface k W) +
      canonical i (n + 1) (coface k V, (coface k W).erase k) = canonical i n (V, W) := by
  rw [erase_coface, erase_coface, canonical_apply, canonical_apply, canonical_apply,
    image_succAbove_union_coface, coface_union_image, card_coface]
  simp only [parityPart_coface_eq_image_iff, parityPart_coface_eq_coface_iff]
  -- according to the index of `k`, exactly one of the two summands can be non-zero
  rcases indexParity_eq_zero_or_one (coface k (V ∪ W)) k with h | h <;>
    simp only [h, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, not_true_eq_false,
      true_and, false_and, and_false, ite_false, zero_add, add_zero] <;>
    exact if_congr ⟨fun ⟨hc, h₀, h₁⟩ => ⟨by omega, h₀, h₁⟩,
      fun ⟨hc, h₀, h₁⟩ => ⟨by omega, h₀, h₁⟩⟩ rfl rfl

/-! ### Cut points

A combinatorial counting lemma, used for the irreducible part of the identity. -/

section CutPoints

variable {α : Type*} [LinearOrder α] (U : Finset α) (P : α → Prop) [DecidablePred P]

/-- `u` is a cut point of `U` for `P` if `P` holds on the elements of `U` below `u` and
fails on the elements of `U` above `u`. -/
def IsCut (u : α) : Prop :=
  ∀ v ∈ U, v ≠ u → ((v < u → P v) ∧ (u < v → ¬ P v))

instance : DecidablePred (IsCut U P) := fun _ => by
  unfold IsCut
  infer_instance

/-- The number of cut points, in `F₂`, is `[P fails on U] + [P holds on U]`: there is
one cut point if `P` holds everywhere (the maximum) or nowhere (the minimum) on a
non-empty `U`; otherwise there are two (the largest element satisfying `P` and the
smallest not satisfying it) or none, according to whether the elements satisfying `P`
all lie below those not satisfying it. -/
lemma card_filter_isCut :
    ((U.filter (IsCut U P)).card : ZMod 2) =
      (if U.filter P = ∅ then 1 else 0) + (if U.filter (fun v => ¬ P v) = ∅ then 1 else 0) := by
  have hU : ∀ v ∈ U, v ∈ U.filter P ∨ v ∈ U.filter (fun v => ¬ P v) := by
    intro v hv
    by_cases h : P v
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hv, h⟩)
  by_cases hA : U.filter P = ∅ <;> by_cases hD : U.filter (fun v => ¬ P v) = ∅
  · -- `U` is empty
    have hUe : U = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      rcases hU v hv with h | h
      · exact Finset.notMem_empty v (hA ▸ h)
      · exact Finset.notMem_empty v (hD ▸ h)
    rw [ite_eq_left hA, ite_eq_left hD, hUe, Finset.filter_empty, Finset.card_empty]
    decide
  · -- `P` fails everywhere on the non-empty `U`: the only cut point is the minimum
    have hDne : (U.filter (fun v => ¬ P v)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    have hUne : U.Nonempty := hDne.mono (Finset.filter_subset _ _)
    have hnotP : ∀ v ∈ U, ¬ P v := fun v hv h =>
      Finset.notMem_empty v (hA ▸ Finset.mem_filter.mpr ⟨hv, h⟩)
    have hmin : ∀ v ∈ U, U.min' hUne ≤ v := fun v hv => Finset.min'_le U v hv
    have hcut : U.filter (IsCut U P) = {U.min' hUne} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, IsCut]
      constructor
      · rintro ⟨hu, h⟩
        refine le_antisymm ?_ (hmin u hu)
        by_contra hlt
        push Not at hlt
        exact hnotP _ (Finset.min'_mem U hUne) ((h _ (Finset.min'_mem U hUne) (ne_of_lt hlt)).1 hlt)
      · rintro rfl
        exact ⟨Finset.min'_mem U hUne, fun v hv _ =>
          ⟨fun hlt => absurd hlt (not_lt.mpr (hmin v hv)), fun _ => hnotP v hv⟩⟩
    rw [hcut, Finset.card_singleton, ite_eq_left hA, ite_eq_right hD]
    decide
  · -- `P` holds everywhere on the non-empty `U`: the only cut point is the maximum
    have hAne : (U.filter P).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hUne : U.Nonempty := hAne.mono (Finset.filter_subset _ _)
    have hP : ∀ v ∈ U, P v := fun v hv => by
      by_contra h
      exact Finset.notMem_empty v (hD ▸ Finset.mem_filter.mpr ⟨hv, h⟩)
    have hmax : ∀ v ∈ U, v ≤ U.max' hUne := fun v hv => Finset.le_max' U v hv
    have hcut : U.filter (IsCut U P) = {U.max' hUne} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, IsCut]
      constructor
      · rintro ⟨hu, h⟩
        refine le_antisymm (hmax u hu) ?_
        by_contra hlt
        push Not at hlt
        exact (h _ (Finset.max'_mem U hUne) (ne_of_gt hlt)).2 hlt (hP _ (Finset.max'_mem U hUne))
      · rintro rfl
        exact ⟨Finset.max'_mem U hUne, fun v hv _ =>
          ⟨fun _ => hP v hv, fun hlt => absurd hlt (not_lt.mpr (hmax v hv))⟩⟩
    rw [hcut, Finset.card_singleton, ite_eq_right hA, ite_eq_left hD]
    decide
  · -- both the elements satisfying `P` and those not satisfying it exist
    have hAne : (U.filter P).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hDne : (U.filter (fun v => ¬ P v)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    have haU : (U.filter P).max' hAne ∈ U ∧ P ((U.filter P).max' hAne) :=
      Finset.mem_filter.mp (Finset.max'_mem _ hAne)
    have hdU : (U.filter (fun v => ¬ P v)).min' hDne ∈ U ∧
        ¬ P ((U.filter (fun v => ¬ P v)).min' hDne) :=
      Finset.mem_filter.mp (Finset.min'_mem _ hDne)
    have hmax : ∀ v ∈ U, P v → v ≤ (U.filter P).max' hAne := fun v hv hPv =>
      Finset.le_max' _ v (Finset.mem_filter.mpr ⟨hv, hPv⟩)
    have hmin : ∀ v ∈ U, ¬ P v → (U.filter (fun v => ¬ P v)).min' hDne ≤ v := fun v hv hPv =>
      Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv, hPv⟩)
    have had : (U.filter P).max' hAne ≠ (U.filter (fun v => ¬ P v)).min' hDne :=
      fun h => hdU.2 (h ▸ haU.2)
    rw [ite_eq_right hA, ite_eq_right hD, add_zero]
    rcases lt_or_gt_of_ne had with hlt | hlt
    · -- the largest element satisfying `P` lies below the smallest not satisfying it:
      -- these two are the cut points
      have hcut : U.filter (IsCut U P) =
          {(U.filter P).max' hAne, (U.filter (fun v => ¬ P v)).min' hDne} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, IsCut]
        constructor
        · rintro ⟨hu, h⟩
          by_cases hPu : P u
          · left
            refine le_antisymm (hmax u hu hPu) ?_
            by_contra hlt'
            push Not at hlt'
            exact (h _ haU.1 (ne_of_gt hlt')).2 hlt' haU.2
          · right
            refine le_antisymm ?_ (hmin u hu hPu)
            by_contra hlt'
            push Not at hlt'
            exact hdU.2 ((h _ hdU.1 (ne_of_lt hlt')).1 hlt')
        · rintro (rfl | rfl)
          · refine ⟨haU.1, fun v hv _ => ⟨fun hlt' => ?_, fun hlt' hPv => ?_⟩⟩
            · by_contra hPv
              exact absurd (lt_of_le_of_lt (hmin v hv hPv) hlt') (not_lt.mpr hlt.le)
            · exact absurd (hmax v hv hPv) (not_le.mpr hlt')
          · refine ⟨hdU.1, fun v hv _ => ⟨fun hlt' => ?_, fun hlt' hPv => ?_⟩⟩
            · by_contra hPv
              exact absurd (hmin v hv hPv) (not_le.mpr hlt')
            · exact lt_irrefl _ ((lt_of_lt_of_le hlt' (hmax v hv hPv)).trans hlt)
      rw [hcut, Finset.card_pair had]
      decide
    · -- otherwise there is no cut point
      have hcut : U.filter (IsCut U P) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
        rw [Finset.mem_filter] at hu
        obtain ⟨hu, h⟩ := hu
        by_cases hPu : P u
        · -- `u` satisfies `P`: the smallest element not satisfying `P` is below `u`, or `u`
          -- is below the largest element satisfying `P`
          rcases lt_or_gt_of_ne (fun h' : (U.filter (fun v => ¬ P v)).min' hDne = u =>
              hdU.2 (h' ▸ hPu)) with hdu | hdu
          · exact hdU.2 ((h _ hdU.1 (ne_of_lt hdu)).1 hdu)
          · have hau : u < (U.filter P).max' hAne := lt_trans hdu hlt
            exact (h _ haU.1 (ne_of_gt hau)).2 hau haU.2
        · -- `u` does not satisfy `P`: either the smallest such element is below `u`, or it
          -- is `u`, which lies below the largest element satisfying `P`
          rcases lt_or_eq_of_le (hmin u hu hPu) with hdu | hdu
          · exact hdU.2 ((h _ hdU.1 (ne_of_lt hdu)).1 hdu)
          · have hau : u < (U.filter P).max' hAne := hdu ▸ hlt
            exact (h _ haU.1 (ne_of_gt hau)).2 hau haU.2
      rw [hcut, Finset.card_empty]
      decide

end CutPoints

/-! ### Parity under removal of an element

Removing `u` from `U` preserves the index of the elements below `u` and flips the
index of the elements above `u`. -/

/-- The position of `v` in `U ∖ u` is its position in `U`, minus one if `u < v`. -/
lemma position_erase (U : DeletedVertices n) {u v : Fin (n + 1)} (hu : u ∈ U) :
    position (U.erase u) v + (if u < v then 1 else 0) = position U v := by
  rw [position, position, Finset.filter_erase]
  split_ifs with h
  · have hmem : u ∈ U.filter (· < v) := Finset.mem_filter.mpr ⟨hu, h⟩
    rw [Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  · have hnot : u ∉ U.filter (· < v) := fun h' => h (Finset.mem_filter.mp h').2
    rw [Finset.erase_eq_of_notMem hnot, add_zero]

/-- `ind_{U∖u}(v) = ind_U(v)` for `v < u`, and the opposite parity for `v > u`. -/
lemma indexParity_erase (U : DeletedVertices n) {u v : Fin (n + 1)} (hu : u ∈ U) :
    indexParity (U.erase u) v =
      if u < v then (indexParity U v + 1) % 2 else indexParity U v := by
  have h := position_erase U hu (v := v)
  rw [indexParity, indexParity]
  split_ifs at h ⊢ <;> omega

/-- For a partition `U = X ⊔ Y` and `u ∈ U`: `U ∖ u` splits as `(X∖u, Y∖u)` exactly when
`u` is a cut point for the agreement of `X` with `U^0`, that is, `X` agrees with `U^0`
below `u` and with `U^1` above `u`. -/
lemma parityPart_erase_eq_iff {X Y : DeletedVertices n} (hXY : Disjoint X Y) {u : Fin (n + 1)}
    (hu : u ∈ X ∪ Y) :
    (parityPart ((X ∪ Y).erase u) 0 = X.erase u ∧
        parityPart ((X ∪ Y).erase u) 1 = Y.erase u) ↔
      IsCut (X ∪ Y) (fun v => v ∈ X ↔ indexParity (X ∪ Y) v = 0) u := by
  -- the second component is determined by the first, as both pairs partition `U ∖ u`
  have hY : Y.erase u = (X ∪ Y).erase u \ X.erase u := by
    rw [Finset.erase_union_distrib,
      Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_left (Finset.erase_subset u X)
        (Finset.disjoint_of_subset_right (Finset.erase_subset u Y) hXY))]
  have key : parityPart ((X ∪ Y).erase u) 0 = X.erase u →
      parityPart ((X ∪ Y).erase u) 1 = Y.erase u := by
    intro h
    rw [parityPart_one_eq_sdiff, h, hY]
  rw [and_iff_left_of_imp key, parityPart_zero_eq_iff,
    and_iff_right (Finset.erase_subset_erase u Finset.subset_union_left)]
  -- compare the index in `U ∖ u` with the index in `U`
  constructor
  · intro h v hv hvu
    have h' := h v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    rw [Finset.mem_erase, and_iff_right hvu, indexParity_erase _ hu] at h'
    constructor
    · intro hlt
      rwa [ite_eq_right (not_lt.mpr hlt.le)] at h'
    · intro hlt
      rw [ite_eq_left hlt] at h'
      rcases indexParity_eq_zero_or_one (X ∪ Y) v with h0 | h1 <;> simp_all
  · intro h v hv
    rw [Finset.mem_erase] at hv
    have h' := h v hv.2 hv.1
    rw [Finset.mem_erase, and_iff_right hv.1, indexParity_erase _ hu]
    rcases lt_or_gt_of_ne hv.1 with hlt | hlt
    · rw [ite_eq_right (not_lt.mpr hlt.le)]
      exact h'.1 hlt
    · rw [ite_eq_left hlt]
      have := h'.2 hlt
      rcases indexParity_eq_zero_or_one (X ∪ Y) v with h0 | h1 <;> simp_all

/-! ### The irreducible identity -/

/-- For a partition `U = X ⊔ Y` and `u ∈ U`, the coefficient of `X∖u ⊗ Y∖u` in
`Δᶜⁿ_i[n]` is `1` exactly when `|U| + i = n + 1` and `u` is a cut point. -/
lemma canonical_erase_apply (i : ℕ) {X Y : DeletedVertices n} (hXY : Disjoint X Y)
    {u : Fin (n + 1)} (hu : u ∈ X ∪ Y) :
    canonical i n (X.erase u, Y.erase u) =
      if (X ∪ Y).card + i = n + 1 ∧
          IsCut (X ∪ Y) (fun v => v ∈ X ↔ indexParity (X ∪ Y) v = 0) u then 1 else 0 := by
  rw [canonical_apply, ← Finset.erase_union_distrib]
  refine if_congr ?_ rfl rfl
  rw [Finset.card_erase_of_mem hu, parityPart_erase_eq_iff hXY hu]
  have := Finset.card_pos.mpr ⟨u, hu⟩
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by omega, h₂⟩

/-- `X` disagrees with `U^0` nowhere on `U = X ⊔ Y` exactly when `(U^0, U^1) = (X, Y)`. -/
lemma filter_not_agree_eq_empty_iff {X Y : DeletedVertices n} (hXY : Disjoint X Y) :
    (X ∪ Y).filter (fun v => ¬ (v ∈ X ↔ indexParity (X ∪ Y) v = 0)) = ∅ ↔
      parityPart (X ∪ Y) 0 = X ∧ parityPart (X ∪ Y) 1 = Y := by
  have hY : Y = (X ∪ Y) \ X := (Finset.union_sdiff_cancel_left hXY).symm
  constructor
  · intro h
    have h0 : parityPart (X ∪ Y) 0 = X := by
      rw [parityPart_zero_eq_iff]
      refine ⟨Finset.subset_union_left, fun v hv => ?_⟩
      by_contra hne
      exact Finset.notMem_empty v (h ▸ Finset.mem_filter.mpr ⟨hv, hne⟩)
    exact ⟨h0, by rw [parityPart_one_eq_sdiff, h0, ← hY]⟩
  · rintro ⟨h0, -⟩
    rw [parityPart_zero_eq_iff] at h0
    exact Finset.filter_eq_empty_iff.mpr fun v hv hne => hne (h0.2 v hv)

/-- `X` agrees with `U^0` nowhere on `U = X ⊔ Y` exactly when `(U^0, U^1) = (Y, X)`. -/
lemma filter_agree_eq_empty_iff {X Y : DeletedVertices n} (hXY : Disjoint X Y) :
    (X ∪ Y).filter (fun v => v ∈ X ↔ indexParity (X ∪ Y) v = 0) = ∅ ↔
      parityPart (X ∪ Y) 0 = Y ∧ parityPart (X ∪ Y) 1 = X := by
  have hY : Y = (X ∪ Y) \ X := (Finset.union_sdiff_cancel_left hXY).symm
  -- disagreeing with `U^0` means agreeing with `U^1`
  have hflip : ∀ v ∈ X ∪ Y, ¬ (v ∈ X ↔ indexParity (X ∪ Y) v = 0) ↔
      (v ∈ X ↔ indexParity (X ∪ Y) v = 1) := by
    intro v _
    rcases indexParity_eq_zero_or_one (X ∪ Y) v with h0 | h1
    · simp [h0]
    · simp [h1]
  constructor
  · intro h
    have h1 : parityPart (X ∪ Y) 1 = X := by
      rw [parityPart_one_eq_iff]
      refine ⟨Finset.subset_union_left, fun v hv => (hflip v hv).mp fun hagree => ?_⟩
      exact Finset.notMem_empty v (h ▸ Finset.mem_filter.mpr ⟨hv, hagree⟩)
    refine ⟨?_, h1⟩
    -- `U^0 = U ∖ U^1 = U ∖ X = Y`
    have hdisj := disjoint_parityPart_zero_one (X ∪ Y)
    have hun := parityPart_zero_union_one (X ∪ Y)
    rw [h1] at hdisj hun
    have h0 : parityPart (X ∪ Y) 0 = (parityPart (X ∪ Y) 0 ∪ X) \ X :=
      (Finset.union_sdiff_cancel_right hdisj).symm
    rw [h0, hun]
    exact hY.symm
  · rintro ⟨-, h1⟩
    rw [parityPart_one_eq_iff] at h1
    exact Finset.filter_eq_empty_iff.mpr fun v hv hagree => (hflip v hv).mpr (h1.2 v hv) hagree

/-- The irreducible identity: at a basis element `X ⊗ Y` with `X ∩ Y = ∅`,
`⟨∂ Δᶜⁿ_i[n]; X ⊗ Y⟩ = ⟨(1 + T) Δᶜⁿ_{i-1}[n]; X ⊗ Y⟩`. With `U = X ∪ Y`, the left side
counts the cut points of `U` for the agreement of `X` with `U^0`, when
`|U| + i = n + 1` and neither factor is the full set; the right side is
`[(U^0, U^1) = (X, Y)] + [(U^0, U^1) = (Y, X)]` when `|U| + i = n + 1` and `i ≥ 1`. The
two agree by `card_filter_isCut`; when `i = 0` the set `U` is the full set, whose
split is `(∅, U)`, and both sides vanish. -/
lemma tensorBoundary_canonical_apply_of_disjoint (i n : ℕ) {X Y : DeletedVertices n}
    (hXY : Disjoint X Y) :
    tensorBoundary (canonical i n) (X, Y) = symmetrize (Family.prev canonical i n) (X, Y) := by
  have hcard := Finset.card_union_of_disjoint hXY
  -- when neither factor is the full set, the left side is the number of cut points
  have hsum : X.card ≤ n → Y.card ≤ n → tensorBoundary (canonical i n) (X, Y) =
      if (X ∪ Y).card + i = n + 1 then
        (((X ∪ Y).filter (IsCut (X ∪ Y) (fun v => v ∈ X ↔ indexParity (X ∪ Y) v = 0))).card :
          ZMod 2)
      else 0 := by
    intro hX hY
    rw [tensorBoundary_apply, ite_eq_left hX, ite_eq_left hY]
    have h₁ : ∀ x ∈ X, canonical i n (X.erase x, Y) = canonical i n (X.erase x, Y.erase x) :=
      fun x hx => by rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hXY hx)]
    have h₂ : ∀ y ∈ Y, canonical i n (X, Y.erase y) = canonical i n (X.erase y, Y.erase y) :=
      fun y hy => by rw [Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hXY hy)]
    rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, ← Finset.sum_union hXY,
      Finset.sum_congr rfl (fun u hu => canonical_erase_apply i hXY hu)]
    split_ifs with hdeg
    · simp only [hdeg, true_and]
      rw [Finset.sum_boole]
    · simp [hdeg]
  by_cases hdeg : (X ∪ Y).card + i = n + 1
  · cases i with
    | zero =>
      -- `U` is the full set and the right side vanishes
      rw [Family.prev, symmetrize_zero, Pi.zero_apply]
      have hU : X ∪ Y = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      by_cases hX : X.card ≤ n <;> by_cases hY : Y.card ≤ n
      · -- neither factor is the full set: `X` is neither `U^0 = ∅` nor `U^1 = U`
        rw [hsum hX hY, ite_eq_left hdeg, card_filter_isCut,
          ite_eq_right (fun h => ?_), ite_eq_right (fun h => ?_), add_zero]
        · rw [filter_not_agree_eq_empty_iff hXY, hU, parityPart_univ_zero] at h
          have hX0 : X.card = 0 := by rw [← h.1, Finset.card_empty]
          omega
        · rw [filter_agree_eq_empty_iff hXY, hU, parityPart_univ_zero] at h
          have hY0 : Y.card = 0 := by rw [← h.1, Finset.card_empty]
          omega
      · -- `Y` is the full set and `X = ∅`: both sums vanish
        rw [tensorBoundary_apply, ite_eq_left hX, ite_eq_right hY, add_zero]
        have hXe : X = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hXe, Finset.sum_empty]
      · -- `X` is the full set and `Y = ∅`
        rw [tensorBoundary_apply, ite_eq_right hX, ite_eq_left hY, zero_add]
        have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hYe, Finset.sum_empty]
      · exfalso
        omega
    | succ i =>
      -- `|U| = n - i ≤ n`, so neither factor is the full set
      have hd : (X ∪ Y).card + i = n := by omega
      rw [hsum (by omega) (by omega), ite_eq_left hdeg, card_filter_isCut, Family.prev,
        symmetrize, Pi.add_apply, transpose, canonical_apply, canonical_apply,
        Finset.union_comm Y X]
      simp only [hd, true_and]
      -- `[X disagrees nowhere] = [(U^0, U^1) = (X, Y)]` and
      -- `[X agrees nowhere] = [(U^0, U^1) = (Y, X)]`
      rw [add_comm, if_congr (filter_not_agree_eq_empty_iff hXY) (rfl : (1 : ZMod 2) = 1)
        (rfl : (0 : ZMod 2) = 0), if_congr (filter_agree_eq_empty_iff hXY) (rfl : (1 : ZMod 2) = 1)
        (rfl : (0 : ZMod 2) = 0)]
  · -- the degrees do not match: both sides vanish
    have hzero : ∀ u ∈ X ∪ Y, canonical i n (X.erase u, Y.erase u) = 0 := fun u hu => by
      rw [canonical_erase_apply i hXY hu, ite_eq_right (fun h => hdeg h.1)]
    have hleft : tensorBoundary (canonical i n) (X, Y) = 0 := by
      rw [tensorBoundary_apply]
      have h₁ : ∀ x ∈ X, canonical i n (X.erase x, Y) = 0 := fun x hx => by
        rw [← Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hXY hx)]
        exact hzero x (Finset.mem_union_left Y hx)
      have h₂ : ∀ y ∈ Y, canonical i n (X, Y.erase y) = 0 := fun y hy => by
        rw [← Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hXY hy)]
        exact hzero y (Finset.mem_union_right X hy)
      rw [Finset.sum_eq_zero h₁, Finset.sum_eq_zero h₂]
      simp
    rw [hleft]
    -- the right side: `Δᶜⁿ_{i-1}[n]` has no summand with union `U` either
    cases i with
    | zero => simp [Family.prev, symmetrize_zero]
    | succ i =>
      have hd : (X ∪ Y).card + i ≠ n := by omega
      have hd' : (Y ∪ X).card + i ≠ n := by rw [Finset.union_comm]; exact hd
      rw [Family.prev, symmetrize, Pi.add_apply, transpose, canonical_apply, canonical_apply,
        ite_eq_right (fun h => hd h.1), ite_eq_right (fun h => hd' h.1), add_zero]

/-! ### Assembly -/

/-- The canonical elements are irreducible chains (also `isIrreducible_canonical` in
`Existence.lean`, which imports this file). -/
lemma isIrreducibleChain_canonical (i n : ℕ) : IsIrreducibleChain (canonical i n) := by
  intro V W h
  obtain ⟨-, h₀, h₁⟩ := of_canonical_ne_zero h
  have hdisj := disjoint_parityPart_zero_one (V ∪ W)
  rwa [h₀, h₁] at hdisj

/-- `Δᶜⁿ_i ∂[n]` has no irreducible summands: the basis elements in the image of
`P(δ_k)^{⊗2}` contain `k` in both factors. -/
lemma onBoundary_canonical_apply_of_disjoint (i n : ℕ) {X Y : DeletedVertices n}
    (hXY : Disjoint X Y) : Family.onBoundary canonical i n (X, Y) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Family.onBoundary, faceSum_apply, Finset.disjoint_iff_inter_eq_empty.mp hXY,
      Finset.sum_empty]

/-- `(1 + T) Δᶜⁿ_{i-1}[n]` is irreducible. -/
lemma symmetrize_prev_canonical_apply_of_not_disjoint (i n : ℕ) {X Y : DeletedVertices n}
    (hXY : ¬ Disjoint X Y) : symmetrize (Family.prev canonical i n) (X, Y) = 0 := by
  have h : ∀ V W : DeletedVertices n, Family.prev canonical i n (V, W) ≠ 0 → Disjoint V W := by
    cases i with
    | zero => exact fun _ _ h => absurd rfl h
    | succ i => exact isIrreducibleChain_canonical i n
  rw [symmetrize, Pi.add_apply, transpose]
  by_cases h₁ : Family.prev canonical i n (X, Y) = 0
  · rw [h₁, zero_add]
    by_contra hne
    exact hXY (h Y X hne).symm
  · exact absurd (h X Y h₁) hXY

/-- At a reducible basis element, `∂ Δᶜⁿ_i[n]` and `Δᶜⁿ_i ∂[n]` have the same
coefficient: for `X ∩ Y = {k}` both are `⟨Δᶜⁿ_i[n-1]; σ_k(X∖k) ⊗ σ_k(Y∖k)⟩`
(`canonical_coface_apply`), and for `|X ∩ Y| ≥ 2` both vanish. -/
lemma tensorBoundary_canonical_apply_of_not_disjoint (i n : ℕ) {X Y : DeletedVertices n}
    (hXY : ¬ Disjoint X Y) :
    tensorBoundary (canonical i n) (X, Y) = Family.onBoundary canonical i n (X, Y) := by
  cases n with
  | zero =>
    -- in `P(Δ⁰)^{⊗2}` both factors are the full set, so both sides vanish
    obtain ⟨k, hkX, hkY⟩ := Finset.not_disjoint_iff.mp hXY
    have hX : ¬ X.card ≤ 0 := by
      have := Finset.card_pos.mpr ⟨k, hkX⟩
      omega
    have hY : ¬ Y.card ≤ 0 := by
      have := Finset.card_pos.mpr ⟨k, hkY⟩
      omega
    rw [tensorBoundary_apply, ite_eq_right hX, ite_eq_right hY, add_zero]
    rfl
  | succ n =>
    -- the ordinary and augmented boundaries agree at reducible basis elements
    have haug : tensorBoundary (canonical i (n + 1)) (X, Y) =
        augmentedBoundary (canonical i (n + 1)) (X, Y) := by
      have h := congrFun (reduciblePart_tensorBoundary_eq
        (fun V W hVW => by have := canonical_graded i (n + 1) V W hVW; omega)) (X, Y)
      simpa [reduciblePart, hXY] using h
    rw [haug, Family.onBoundary, faceSum_apply]
    rcases Nat.lt_or_ge 1 (X ∩ Y).card with h₂ | h₁
    · -- `|X ∩ Y| ≥ 2`: both sides vanish, since `σ_j(X∖j)` and `σ_j(Y∖j)` still intersect
      rw [augmentedBoundary_apply_of_one_lt_card_inter (isIrreducibleChain_canonical i (n + 1))
        X Y h₂]
      symm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne h₂ j
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hkj
      rw [Finset.mem_inter] at hk
      by_contra hne
      exact Finset.disjoint_left.mp (isIrreducibleChain_canonical i n _ _ hne)
        (mem_cofaceInv.mpr hk.1) (mem_cofaceInv.mpr hk.2)
    · -- `X ∩ Y = {k}`
      have hpos : 0 < (X ∩ Y).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hXY)
      have hcard : (X ∩ Y).card = 1 := by omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
      have hkXY : k ∈ X ∧ k ∈ Y := Finset.mem_inter.mp (hk ▸ Finset.mem_singleton_self k)
      rw [augmentedBoundary_apply_of_inter_eq_singleton (isIrreducibleChain_canonical i (n + 1))
        X Y k hk, hk, Finset.sum_singleton]
      -- write `X = P(δ_k)(V)` and `Y = P(δ_k)(W)`
      have hX := coface_cofaceInv k hkXY.1
      have hY := coface_cofaceInv k hkXY.2
      conv_lhs => rw [← hX, ← hY]
      exact canonical_coface_apply i k _ _

/-- The canonical elements satisfy `∂ Δᶜⁿ_i[n] + Δᶜⁿ_i ∂[n] = (1 + T) Δᶜⁿ_{i-1}[n]`
for all `i, n` (`medina2025fast_sq`, Theorem 10, cited in `sec/existence.tex`). -/
theorem canonical_identity (i n : ℕ) :
    tensorBoundary (canonical i n) + Family.onBoundary canonical i n =
      symmetrize (Family.prev canonical i n) := by
  funext ⟨X, Y⟩
  rw [Pi.add_apply]
  by_cases hXY : Disjoint X Y
  · -- irreducible `X ⊗ Y`: the coface term vanishes
    rw [tensorBoundary_canonical_apply_of_disjoint i n hXY,
      onBoundary_canonical_apply_of_disjoint i n hXY, add_zero]
  · -- reducible `X ⊗ Y`: the right side vanishes, and the two terms on the left agree
    rw [tensorBoundary_canonical_apply_of_not_disjoint i n hXY,
      symmetrize_prev_canonical_apply_of_not_disjoint i n hXY]
    exact CharTwo.add_self_eq_zero _

end LeanAxiomatic
