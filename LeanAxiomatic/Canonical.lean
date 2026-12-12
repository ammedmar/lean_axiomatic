/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Chains
import Mathlib.Order.Interval.Finset.Fin

/-!
# Basic properties of the canonical construction

Elementary facts about the parity split `U = U^0 ⊔ U^1` and the canonical
elements `Δᶜⁿ_i[n]` (`sec/existence.tex`), including the special cases of
subsection `ss:canonical_special_cases`.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-- `u ∈ U^ε` exactly when `u ∈ U` and `ind_U(u) = ε`. -/
lemma mem_parityPart {U : DeletedVertices n} {u : Fin (n + 1)} {ε : ℕ} :
    u ∈ parityPart U ε ↔ u ∈ U ∧ indexParity U u = ε :=
  Finset.mem_filter

/-- `ind_U(u)` is `0` or `1`. -/
lemma indexParity_eq_zero_or_one (U : DeletedVertices n) (u : Fin (n + 1)) :
    indexParity U u = 0 ∨ indexParity U u = 1 :=
  Nat.mod_two_eq_zero_or_one _

/-- `U^0` and `U^1` together make up `U`. -/
lemma parityPart_zero_union_one (U : DeletedVertices n) :
    parityPart U 0 ∪ parityPart U 1 = U := by
  ext u
  -- `ind_U(u)` is a remainder modulo `2`, so it is `0` or `1`
  have hmod : indexParity U u = 0 ∨ indexParity U u = 1 := Nat.mod_two_eq_zero_or_one _
  simp only [parityPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  · intro hu
    rcases hmod with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩

/-- `U^0` and `U^1` are disjoint. -/
lemma disjoint_parityPart_zero_one (U : DeletedVertices n) :
    Disjoint (parityPart U 0) (parityPart U 1) := by
  rw [Finset.disjoint_left]
  intro u h₀ h₁
  simp only [parityPart, Finset.mem_filter] at h₀ h₁
  -- `ind_U(u)` cannot be both `0` and `1`
  exact absurd (h₀.2.symm.trans h₁.2) zero_ne_one

/-- `U^1` is the complement of `U^0` in `U`. -/
lemma parityPart_one_eq_sdiff (U : DeletedVertices n) :
    parityPart U 1 = U \ parityPart U 0 := by
  have h := Finset.union_sdiff_cancel_left (disjoint_parityPart_zero_one U)
  rw [parityPart_zero_union_one] at h
  exact h.symm

/-- `U^0 = X` exactly when `X ⊆ U` and the elements of `X` are those of index `0`. -/
lemma parityPart_zero_eq_iff {U X : DeletedVertices n} :
    parityPart U 0 = X ↔ X ⊆ U ∧ ∀ v ∈ U, v ∈ X ↔ indexParity U v = 0 := by
  constructor
  · rintro rfl
    exact ⟨Finset.filter_subset _ _, fun v hv => by simp [mem_parityPart, hv]⟩
  · rintro ⟨hXU, h⟩
    ext v
    rw [mem_parityPart]
    constructor
    · rintro ⟨hv, hind⟩
      exact (h v hv).mpr hind
    · intro hv
      exact ⟨hXU hv, (h v (hXU hv)).mp hv⟩

/-- `U^1 = X` exactly when `X ⊆ U` and the elements of `X` are those of index `1`. -/
lemma parityPart_one_eq_iff {U X : DeletedVertices n} :
    parityPart U 1 = X ↔ X ⊆ U ∧ ∀ v ∈ U, v ∈ X ↔ indexParity U v = 1 := by
  constructor
  · rintro rfl
    exact ⟨Finset.filter_subset _ _, fun v hv => by simp [mem_parityPart, hv]⟩
  · rintro ⟨hXU, h⟩
    ext v
    rw [mem_parityPart]
    constructor
    · rintro ⟨hv, hind⟩
      exact (h v hv).mpr hind
    · intro hv
      exact ⟨hXU hv, (h v (hXU hv)).mp hv⟩

/-- In the full set `{0, …, n}`, `u` has position `u + 1`. -/
lemma position_univ (u : Fin (n + 1)) : position Finset.univ u = 1 + u.val := by
  have h : Finset.univ.filter (· < u) = Finset.Iio u := by
    ext v
    simp
  rw [position, h, Fin.card_Iio]

/-- In the full set every index is `1`: `ind(u) = u + (u + 1)` is odd. -/
lemma indexParity_univ (u : Fin (n + 1)) : indexParity Finset.univ u = 1 := by
  rw [indexParity, position_univ]
  omega

/-- The full set has `U^0 = ∅` and `U^1 = U`. -/
lemma parityPart_univ_zero : parityPart (Finset.univ : DeletedVertices n) 0 = ∅ := by
  ext u
  simp [mem_parityPart, indexParity_univ]

/-- The parity split `U ↦ (U^0, U^1)`, which parameterizes the summands
`U^0 ⊗ U^1` of the canonical elements. -/
def paritySplit (U : DeletedVertices n) : DeletedVertices n × DeletedVertices n :=
  (parityPart U 0, parityPart U 1)

/-- The parity split is injective, since `U = U^0 ∪ U^1` ("they are parameterized
by `U = U^0 ∪ U^1`", `sec/freeness.tex`). -/
lemma paritySplit_injective : Function.Injective (paritySplit (n := n)) := by
  intro U U' h
  simp only [paritySplit, Prod.mk.injEq] at h
  rw [← parityPart_zero_union_one U, ← parityPart_zero_union_one U', h.1, h.2]

/-- The basis elements `U^0 ⊗ U^1` with `U ≠ ∅` satisfy the hypotheses of
`l:freeness` (`sec/freeness.tex`, paragraph before `c:free_zero`): none is
symmetric, since `U^0 = U^1` forces `U = ∅`, and no two of them are related by
transposition, since `(U^1, U^0) = (U'^0, U'^1)` forces `U = U'`. -/
lemma paritySplit_swap_ne {U U' : DeletedVertices n} (hU : U.Nonempty) :
    (paritySplit U).swap ≠ paritySplit U' := by
  intro h
  simp only [paritySplit, Prod.swap_prod_mk, Prod.mk.injEq] at h
  -- `U = U^0 ∪ U^1 = U'^1 ∪ U'^0 = U'`
  have hUU' : U = U' := by
    rw [← parityPart_zero_union_one U, ← parityPart_zero_union_one U', h.1, h.2,
      Finset.union_comm]
  subst hUU'
  -- so `U^0 = U^1`, and these are disjoint, hence empty; then `U = ∅`
  have h0 : parityPart U 0 = ∅ := by
    have hdisj := disjoint_parityPart_zero_one U
    rw [← h.2] at hdisj
    exact (Finset.disjoint_self_iff_empty _).mp hdisj
  have hempty : U = ∅ := by
    rw [← parityPart_zero_union_one U, ← h.2, h0, Finset.union_empty]
  exact hU.ne_empty hempty

/-- The coefficient of `V ⊗ W` in `Δᶜⁿ_i[n]` is `1` exactly when `U = V ∪ W` has
`n - i` elements and `V = U^0`, `W = U^1`. -/
lemma canonical_apply (i : ℕ) (V W : DeletedVertices n) :
    canonical i n (V, W) =
      if (V ∪ W).card + i = n ∧ parityPart (V ∪ W) 0 = V ∧ parityPart (V ∪ W) 1 = W
      then 1 else 0 := by
  -- for `i ≤ n`, the coefficient is `1` exactly when `V ⊗ W` is one of the `U^0 ⊗ U^1`
  have hsum : (∑ U ∈ Finset.powersetCard (n - i) Finset.univ,
      tensor (parityPart U 0) (parityPart U 1)) (V, W) =
        if (V, W) ∈ (Finset.powersetCard (n - i) (Finset.univ : Finset (Fin (n + 1)))).image
          paritySplit then 1 else 0 := by
    rw [← sum_tensor_apply, Finset.sum_image paritySplit_injective.injOn]
    rfl
  -- and `V ⊗ W = U^0 ⊗ U^1` forces `U = V ∪ W`
  have hmem : (V, W) ∈ (Finset.powersetCard (n - i) (Finset.univ : Finset (Fin (n + 1)))).image
      paritySplit ↔
        (V ∪ W).card = n - i ∧ parityPart (V ∪ W) 0 = V ∧ parityPart (V ∪ W) 1 = W := by
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      paritySplit, Prod.mk.injEq]
    constructor
    · rintro ⟨U, hU, h₀, h₁⟩
      obtain rfl : V ∪ W = U := by rw [← h₀, ← h₁, parityPart_zero_union_one]
      exact ⟨hU, h₀, h₁⟩
    · rintro ⟨hcard, h₀, h₁⟩
      exact ⟨V ∪ W, hcard, h₀, h₁⟩
  unfold canonical
  split_ifs with hi h h
  · exact (hsum.trans (ite_eq_left (hmem.mpr ⟨by omega, h.2.1, h.2.2⟩)))
  · refine hsum.trans (ite_eq_right fun hm => ?_)
    obtain ⟨hcard, h₀, h₁⟩ := hmem.mp hm
    exact h ⟨by omega, h₀, h₁⟩
  · -- `i > n` is incompatible with `|V ∪ W| + i = n`
    exact absurd h.1 (by omega)
  · rfl

/-- `Δᶜⁿ_i[n] = 0` for `i > n`. -/
lemma canonical_eq_zero_of_lt {i : ℕ} (h : n < i) : canonical i n = 0 := by
  rw [canonical, ite_eq_right (not_le.mpr h)]

/-- `Δᶜⁿ_n[n] = ∅ ⊗ ∅` (`ss:canonical_special_cases`). -/
lemma canonical_self (n : ℕ) : canonical n n = tensor ∅ ∅ := by
  -- the only `U ∈ P^n_0` is `∅`, and `∅^0 = ∅^1 = ∅`
  rw [canonical, ite_eq_left le_rfl, Nat.sub_self, Finset.powersetCard_zero,
    Finset.sum_singleton]
  simp [parityPart]

/-- `{u}^ε` is `{u}` if `ind_{u}(u) = u + 1` has parity `ε`, and `∅` otherwise. -/
lemma parityPart_singleton (u : Fin (n + 1)) (ε : ℕ) :
    parityPart {u} ε = if (u.val + 1) % 2 = ε then {u} else ∅ := by
  -- `u` has position `1` in `{u}`, so `ind_{u}(u) = u + 1`
  simp [parityPart, indexParity, position, Finset.filter_singleton]

/-- `Δᶜⁿ_{n-1}[n] = ∑_{u odd} {u} ⊗ ∅ + ∑_{u even} ∅ ⊗ {u}`
(`ss:canonical_special_cases`), stated for `n + 1` in place of `n`. -/
lemma canonical_sub_diag (n : ℕ) :
    canonical n (n + 1) =
      ∑ u : Fin (n + 2), if u.val % 2 = 1 then tensor {u} ∅ else tensor ∅ {u} := by
  -- the sets `U ∈ P^{n+1}_1` are the singletons `{u}`
  rw [canonical, ite_eq_left (Nat.le_succ n), Nat.add_sub_cancel_left, Finset.powersetCard_one,
    Finset.sum_map]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  -- `{u}^0 ⊗ {u}^1` is `{u} ⊗ ∅` for `u` odd and `∅ ⊗ {u}` for `u` even
  simp only [Function.Embedding.coeFn_mk, parityPart_singleton]
  rcases Nat.mod_two_eq_zero_or_one u.val with h | h <;> simp [h, Nat.add_mod]

/-- The coefficients of `Δᶜⁿ_{n-1}[n]` at `∅ ⊗ {u}` and `{u} ⊗ ∅`: the first is `1`
for `u` even, the second for `u` odd. -/
lemma canonical_sub_diag_apply (n : ℕ) (u : Fin (n + 2)) :
    canonical n (n + 1) (∅, {u}) = (if u.val % 2 = 0 then 1 else 0) ∧
      canonical n (n + 1) ({u}, ∅) = (if u.val % 2 = 1 then 1 else 0) := by
  simp only [canonical_apply, Finset.empty_union, Finset.union_empty, Finset.card_singleton,
    parityPart_singleton]
  rcases Nat.mod_two_eq_zero_or_one u.val with h | h <;> simp [h, Nat.add_mod, add_comm]

/-! ### `Δᶜⁿ_0` is the Alexander–Whitney diagonal

The sets `U ∈ P^n_n` are the complements `{k}ᶜ` of single vertices, and the parity
split of `{k}ᶜ` separates the vertices after `k` from those before it. -/

/-- The subsets of `{0, …, n}` with `n` elements are the complements of singletons. -/
lemma powersetCard_eq_image_compl_singleton (n : ℕ) :
    Finset.powersetCard n (Finset.univ : Finset (Fin (n + 1))) =
      Finset.univ.image (fun k => ({k}ᶜ : Finset (Fin (n + 1)))) := by
  ext U
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_univ]
  constructor
  · intro hU
    -- the complement of `U` has one element `k`, so `U = {k}ᶜ`
    have hcompl : Uᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hU]
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
    exact ⟨k, by rw [← hk, compl_compl]⟩
  · rintro ⟨k, rfl⟩
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega

/-- In `{k}ᶜ`, a vertex `u < k` has position `u + 1` and a vertex `u > k` has
position `u`, since `k` is missing among the vertices before it. -/
lemma position_compl_singleton (k u : Fin (n + 1)) :
    position {k}ᶜ u = if k < u then u.val else 1 + u.val := by
  split_ifs with hk
  · -- the elements of `{k}ᶜ` before `u` are those of `{0, …, u - 1}` other than `k`
    have hfilter : ({k}ᶜ : Finset (Fin (n + 1))).filter (· < u) = (Finset.Iio u).erase k := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_Iio]
    have hpos : 0 < u.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hk)
    rw [position, hfilter, Finset.card_erase_of_mem (Finset.mem_Iio.mpr hk), Fin.card_Iio]
    omega
  · -- `k` is not before `u`, so these are all of `{0, …, u - 1}`
    have hfilter : ({k}ᶜ : Finset (Fin (n + 1))).filter (· < u) = Finset.Iio u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Finset.mem_Iio,
        and_iff_right_iff_imp]
      rintro hv rfl
      exact hk hv
    rw [position, hfilter, Fin.card_Iio]

/-- In `{k}ᶜ`, the index of `u` is `1` for `u < k` and `0` for `u > k`. -/
lemma indexParity_compl_singleton (k u : Fin (n + 1)) :
    indexParity {k}ᶜ u = if k < u then 0 else 1 := by
  rw [indexParity, position_compl_singleton]
  -- `u + u` is even and `u + (u + 1)` is odd
  split_ifs <;> omega

/-- `({k}ᶜ)^0 = {k + 1, …, n}`. -/
lemma parityPart_compl_singleton_zero (k : Fin (n + 1)) :
    parityPart {k}ᶜ 0 = Finset.Ioi k := by
  ext u
  rw [mem_parityPart, indexParity_compl_singleton, Finset.mem_compl, Finset.mem_singleton,
    Finset.mem_Ioi]
  constructor
  · rintro ⟨-, h⟩
    by_contra hk
    rw [ite_eq_right hk] at h
    exact one_ne_zero h
  · intro hk
    exact ⟨hk.ne', ite_eq_left hk⟩

/-- `({k}ᶜ)^1 = {0, …, k - 1}`. -/
lemma parityPart_compl_singleton_one (k : Fin (n + 1)) :
    parityPart {k}ᶜ 1 = Finset.Iio k := by
  ext u
  rw [mem_parityPart, indexParity_compl_singleton, Finset.mem_compl, Finset.mem_singleton,
    Finset.mem_Iio]
  constructor
  · rintro ⟨hne, h⟩
    -- the index is `1`, so `u` is not after `k`; and `u ≠ k`
    have hk : ¬ k < u := fun hk => zero_ne_one ((ite_eq_left hk).symm.trans h)
    exact lt_of_le_of_ne (not_lt.mp hk) hne
  · intro hk
    exact ⟨hk.ne, ite_eq_right hk.not_gt⟩

/-- `Δᶜⁿ_0[n]` is the Alexander–Whitney diagonal
`∑_{k=0}^{n} [0, …, k] ⊗ [k, …, n]`, for every `n`. In deleted vertices, the front
face `[0, …, k]` is `{k + 1, …, n}` and the back face `[k, …, n]` is `{0, …, k - 1}`.

The paper uses this fact (`sec/introduction.tex`: "Steenrod's `∪_0` product agrees
with the Alexander–Whitney product") without stating it as a numbered result; it
complements the two cases of `ss:canonical_special_cases`. -/
theorem canonical_zero (n : ℕ) :
    canonical 0 n = ∑ k : Fin (n + 1), tensor (Finset.Ioi k) (Finset.Iio k) := by
  -- the sets `U ∈ P^n_n` are the complements `{k}ᶜ`, and `k ↦ {k}ᶜ` is injective
  have hinj : Function.Injective (fun k : Fin (n + 1) => ({k}ᶜ : Finset (Fin (n + 1)))) :=
    compl_injective.comp Finset.singleton_injective
  rw [canonical, ite_eq_left (Nat.zero_le n), Nat.sub_zero, powersetCard_eq_image_compl_singleton,
    Finset.sum_image hinj.injOn]
  -- `({k}ᶜ)^0 ⊗ ({k}ᶜ)^1 = {k + 1, …, n} ⊗ {0, …, k - 1}`
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [parityPart_compl_singleton_zero, parityPart_compl_singleton_one]

/-- A summand `V ⊗ W` of `Δᶜⁿ_i[n]` is `U^0 ⊗ U^1` for `U = V ∪ W ∈ P^n_{n-i}`. -/
lemma of_canonical_ne_zero {i : ℕ} {V W : DeletedVertices n} (h : canonical i n (V, W) ≠ 0) :
    (V ∪ W).card + i = n ∧ parityPart (V ∪ W) 0 = V ∧ parityPart (V ∪ W) 1 = W := by
  rw [canonical_apply] at h
  by_contra h'
  exact h (ite_eq_right h')

/-- The canonical construction is graded: `Δᶜⁿ_i[n]` has degree `n + i`. -/
lemma canonical_graded (i n : ℕ) (V W : DeletedVertices n) (h : canonical i n (V, W) ≠ 0) :
    V.card + W.card + i = n := by
  obtain ⟨hcard, h₀, h₁⟩ := of_canonical_ne_zero h
  -- `V = U^0` and `W = U^1` are disjoint, so `|V| + |W| = |V ∪ W|`
  have hdisj := disjoint_parityPart_zero_one (V ∪ W)
  rw [h₀, h₁] at hdisj
  rw [← Finset.card_union_of_disjoint hdisj, hcard]

end LeanAxiomatic
