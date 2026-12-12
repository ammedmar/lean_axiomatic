/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.CanonicalIdentity
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Chain-level identities used by the examples (`sec/examples.tex`)

The proof of `st:transposing` manipulates the operators `∂`, `Δ ↦ Δ∂` and `1 + T` on
arbitrary chains, and uses without comment that

* `∂ ∘ ∂ = 0` on `P(Δⁿ)^{⊗2}` (`tensorBoundary_tensorBoundary`);
* the maps `P(δ_j)^{⊗2}` are chain maps (`tensorBoundary_cofacePush`,
  `tensorBoundary_faceSum`);
* `∂[n+2]` has boundary zero, that is `∑_k ∑_j P(δ_k)^{⊗2} P(δ_j)^{⊗2} = 0`, by the
  cosimplicial identity `δ_k δ_j = δ_{j+1} δ_k` for `k ≤ j` (`faceSum_faceSum`);
* `∂` and the maps `P(δ_j)^{⊗2}` commute with `1 + T`, and `(1 + T)(1 + T) = 0`.

The proof of the main theorem only needed the coefficients of `∂ζ` and of
`P(δ_j)^{⊗2} ζ`, so these identities are proved here.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### Linear extension from basis elements -/

/-- Every chain is the sum of its summands: `ζ = ∑_{V ⊗ W} ⟨ζ; V ⊗ W⟩ V ⊗ W`. -/
lemma TensorChain.sum_smul_tensor (ζ : TensorChain n) : ∑ p, ζ p • tensor p.1 p.2 = ζ := by
  funext q
  simp [tensor, Finset.sum_apply, Pi.single_apply]

/-- The boundary commutes with scalars. -/
lemma tensorBoundary_smul (a : ZMod 2) (ζ : TensorChain n) :
    tensorBoundary (a • ζ) = a • tensorBoundary ζ := by
  simp only [tensorBoundary, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `P(δ_j)^{⊗2}` commutes with scalars. -/
lemma cofacePush_smul (j : Fin (n + 2)) (a : ZMod 2) (ζ : TensorChain n) :
    cofacePush j (a • ζ) = a • cofacePush j ζ := by
  funext q
  simp only [cofacePush, pushforward, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- `P(δ_j)^{⊗2}` commutes with finite sums. -/
lemma cofacePush_sum {ι : Type*} (j : Fin (n + 2)) (s : Finset ι) (f : ι → TensorChain n) :
    cofacePush j (∑ k ∈ s, f k) = ∑ k ∈ s, cofacePush j (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cofacePush_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, cofacePush_add, ih]

/-- `P(δ_j)^{⊗2} ζ = ∑_{V ⊗ W} ⟨ζ; V ⊗ W⟩ P(δ_j)(V) ⊗ P(δ_j)(W)`. -/
lemma cofacePush_eq_sum (j : Fin (n + 2)) (ζ : TensorChain n) :
    cofacePush j ζ = ∑ p, ζ p • tensor (coface j p.1) (coface j p.2) := by
  calc cofacePush j ζ = cofacePush j (∑ p, ζ p • tensor p.1 p.2) := by
        rw [TensorChain.sum_smul_tensor]
    _ = ∑ p, ζ p • tensor (coface j p.1) (coface j p.2) := by
        simp only [cofacePush_sum, cofacePush_smul, cofacePush_tensor]

/-! ### `∂ ∘ ∂ = 0` -/

/-- In `F₂`, the sum of a symmetric function over the ordered pairs of distinct
elements of a finite set vanishes: the pairs `(a, b)` and `(b, a)` cancel. -/
lemma sum_sum_erase_eq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ZMod 2)
    (hf : ∀ a b, f a b = f b a) : ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    -- the pairs containing the new element `c` are the `(c, b)` and the `(a, c)`
    have hstep : ∀ a ∈ s, ∑ b ∈ (insert c s).erase a, f a b = f a c + ∑ b ∈ s.erase a, f a b := by
      intro a ha
      have hca : c ≠ a := fun h => hc (h ▸ ha)
      rw [Finset.erase_insert_of_ne hca,
        Finset.sum_insert (fun h => hc (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_insert hc, Finset.erase_insert hc, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib, ih, add_zero]
    simp only [hf c]
    exact CharTwo.add_self_eq_zero _

/-- `∂ ∘ ∂ = 0` on `P(Δⁿ)^{⊗2}`. The coefficient of `X ⊗ Y` in `∂∂ζ` collects the
coefficients of `ζ` at `X∖{x, x'} ⊗ Y`, at `X ⊗ Y∖{y, y'}` (each twice, once for each
order of removal) and at `X∖x ⊗ Y∖y` (twice, once from each factor). -/
theorem tensorBoundary_tensorBoundary (ζ : TensorChain n) :
    tensorBoundary (tensorBoundary ζ) = 0 := by
  funext ⟨X, Y⟩
  -- a set with one element removed has at most `n` elements
  have hcard : ∀ (Z : DeletedVertices n) (z : Fin (n + 1)), z ∈ Z → (Z.erase z).card ≤ n := by
    intro Z z hz
    have := Finset.card_le_univ Z
    rw [Fintype.card_fin] at this
    rw [Finset.card_erase_of_mem hz]
    omega
  -- removing two elements from the same factor, in both orders
  have hXX : ∑ x ∈ X, ∑ x' ∈ X.erase x, ζ ((X.erase x).erase x', Y) = 0 :=
    sum_sum_erase_eq_zero X _ (fun a b => by rw [Finset.erase_right_comm])
  have hYY : ∑ y ∈ Y, ∑ y' ∈ Y.erase y, ζ (X, (Y.erase y).erase y') = 0 :=
    sum_sum_erase_eq_zero Y _ (fun a b => by rw [Finset.erase_right_comm])
  -- the coefficients of `∂ζ` that occur
  have hL : ∀ x ∈ X, tensorBoundary ζ (X.erase x, Y) =
      ∑ x' ∈ X.erase x, ζ ((X.erase x).erase x', Y) +
        (if Y.card ≤ n then ∑ y ∈ Y, ζ (X.erase x, Y.erase y) else 0) := by
    intro x hx
    rw [tensorBoundary_apply, ite_eq_left (hcard X x hx)]
  have hR : ∀ y ∈ Y, tensorBoundary ζ (X, Y.erase y) =
      (if X.card ≤ n then ∑ x ∈ X, ζ (X.erase x, Y.erase y) else 0) +
        ∑ y' ∈ Y.erase y, ζ (X, (Y.erase y).erase y') := by
    intro y hy
    rw [tensorBoundary_apply, ite_eq_left (hcard Y y hy)]
  rw [tensorBoundary_apply, Finset.sum_congr rfl hL, Finset.sum_congr rfl hR,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hXX, hYY, Pi.zero_apply]
  -- the mixed terms occur twice
  by_cases hX : X.card ≤ n <;> by_cases hY : Y.card ≤ n <;>
    simp only [hX, hY, ite_true, ite_false, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_comm]
  exact CharTwo.add_self_eq_zero _

/-! ### Cofaces are chain maps -/

/-- `P(δ_j)` is injective on basis elements. -/
lemma coface_injective (j : Fin (n + 2)) : Function.Injective (coface (n := n) j) :=
  Function.LeftInverse.injective (cofaceInv_coface j)

/-- `P(δ_j)(U ∪ {u}) = P(δ_j)(U) ∪ {δ_j(u)}`. -/
lemma coface_insert (j : Fin (n + 2)) (u : Fin (n + 1)) (U : DeletedVertices n) :
    coface j (insert u U) = insert (j.succAbove u) (coface j U) := by
  rw [coface, coface, Finset.image_insert, Finset.insert_comm]

/-- `P(δ_j)(U) = δ_j(U) ∪ {j}`, with `δ_j(U)` written as a set. -/
lemma coface_insert_self (j : Fin (n + 2)) (U : DeletedVertices n) :
    coface j U = insert j (U.image j.succAbove) :=
  rfl

/-- `P(δ_j)` commutes with the boundary of basis elements: the summands of
`∂ P(δ_j)(U)` are the `P(δ_j)(U')` for `U'` a summand of `∂U`. -/
lemma subsetBoundary_coface (j : Fin (n + 2)) (U : DeletedVertices n) :
    subsetBoundary (coface j U) = (subsetBoundary U).image (coface j) := by
  unfold subsetBoundary
  rw [card_coface]
  by_cases h : U.card < n
  · rw [ite_eq_left (by omega), ite_eq_left h]
    ext X
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · -- a vertex not in `P(δ_j)(U)` is `δ_j(u)` for some `u ∉ U`
      rintro ⟨x, hx, rfl⟩
      have hxj : x ≠ j := fun h => hx (h ▸ mem_coface_self j U)
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨insert u U, ⟨u, fun hu => hx (succAbove_mem_coface.mpr hu), rfl⟩,
        coface_insert j u U⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨j.succAbove u, fun h => hu (succAbove_mem_coface.mp h), (coface_insert j u U).symm⟩
  · rw [ite_eq_right (by omega), ite_eq_right h, Finset.image_empty]

/-- `P(δ_j)^{⊗2} ∂(V ⊗ W) = ∂(P(δ_j)(V) ⊗ P(δ_j)(W))`. -/
lemma cofacePush_boundaryOfBasis (j : Fin (n + 2)) (V W : DeletedVertices n) :
    cofacePush j (boundaryOfBasis V W) = boundaryOfBasis (coface j V) (coface j W) := by
  simp only [boundaryOfBasis, cofacePush_add, cofacePush_sum, cofacePush_tensor,
    subsetBoundary_coface, Finset.sum_image (coface_injective j).injOn]

/-- `P(δ_j)^{⊗2}` is a chain map: `∂ P(δ_j)^{⊗2} = P(δ_j)^{⊗2} ∂`. -/
theorem tensorBoundary_cofacePush (j : Fin (n + 2)) (ζ : TensorChain n) :
    tensorBoundary (cofacePush j ζ) = cofacePush j (tensorBoundary ζ) := by
  -- both sides are `∑_{V ⊗ W} ⟨ζ; V ⊗ W⟩ ∂(P(δ_j)(V) ⊗ P(δ_j)(W))`
  rw [cofacePush_eq_sum, tensorBoundary_sum, tensorBoundary, cofacePush_sum]
  simp only [tensorBoundary_smul, tensorBoundary_tensor, cofacePush_smul,
    cofacePush_boundaryOfBasis]

/-- `∂(ζ∂) = (∂ζ)∂`: the sum of the maps induced by the cofaces is a chain map. -/
theorem tensorBoundary_faceSum (ζ : TensorChain n) :
    tensorBoundary (faceSum ζ) = faceSum (tensorBoundary ζ) := by
  simp only [faceSum, tensorBoundary_sum, tensorBoundary_cofacePush]

/-! ### The boundary of the boundary of a simplex -/

/-- The cosimplicial identity `δ_k δ_j = δ_{j+1} δ_k` for `k ≤ j`, on vertices. Here
`j.predAbove k` is `k`, as an element of `{0, …, n + 1}`. -/
lemma succAbove_succAbove_of_le (k : Fin (n + 3)) (j : Fin (n + 2)) (h : k ≤ j.castSucc)
    (u : Fin (n + 1)) :
    k.succAbove (j.succAbove u) = j.succ.succAbove ((j.predAbove k).succAbove u) := by
  rw [← Fin.succAbove_succAbove_succAbove_predAbove, Fin.succAbove_of_le_castSucc k j h]

/-- The cosimplicial identity `P(δ_k) P(δ_j) = P(δ_{j+1}) P(δ_k)` for `k ≤ j`, on basis
elements. -/
lemma coface_coface (k : Fin (n + 3)) (j : Fin (n + 2)) (h : k ≤ j.castSucc)
    (U : DeletedVertices n) :
    coface k (coface j U) = coface j.succ (coface (j.predAbove k) U) := by
  -- `δ_k(j) = j + 1` and `δ_{j+1}(k) = k`
  have h₁ : k.succAbove j = j.succ := Fin.succAbove_of_le_castSucc k j h
  have h₂ : j.succ.succAbove (j.predAbove k) = k := by
    rw [← h₁, Fin.succAbove_succAbove_predAbove]
  rw [coface_insert_self j, coface_insert_self (j.predAbove k), coface_insert, coface_insert,
    h₁, h₂, coface_insert_self k, coface_insert_self j.succ, Finset.image_image,
    Finset.image_image, Finset.insert_comm]
  congr 2
  exact Finset.image_congr (fun u _ => succAbove_succAbove_of_le k j h u)

/-- `P(δ_k)^{⊗2} P(δ_j)^{⊗2} = P(δ_{j+1})^{⊗2} P(δ_k)^{⊗2}` for `k ≤ j`. -/
lemma cofacePush_cofacePush (k : Fin (n + 3)) (j : Fin (n + 2)) (h : k ≤ j.castSucc)
    (ζ : TensorChain n) :
    cofacePush k (cofacePush j ζ) = cofacePush j.succ (cofacePush (j.predAbove k) ζ) := by
  rw [cofacePush_eq_sum j, cofacePush_eq_sum (j.predAbove k), cofacePush_sum, cofacePush_sum]
  simp only [cofacePush_smul, cofacePush_tensor, coface_coface k j h]

/-- A double sum over `k ∈ {0, …, m + 1}` and `j ∈ {0, …, m}` vanishes in characteristic
two if the terms of `(k, j)` and `(j + 1, k)` agree for `k ≤ j`: these pairs exchange the
pairs with `k ≤ j` and those with `k > j`. -/
lemma sum_sum_eq_zero_of_cosimplicial {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin (m + 2) → Fin (m + 1) → M) (hM : ∀ x : M, x + x = 0)
    (hf : ∀ k j, k ≤ j.castSucc → f k j = f j.succ (j.predAbove k)) :
    ∑ k, ∑ j, f k j = 0 := by
  rw [← Finset.sum_product' (f := f), Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not _
      (fun p : Fin (m + 2) × Fin (m + 1) => p.1 ≤ p.2.castSucc)]
  -- the pairs with `k > j` are the `(j + 1, k)` for `k ≤ j`, with the same terms
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 1) => ¬ p.1 ≤ p.2.castSucc),
      f p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 1) => p.1 ≤ p.2.castSucc),
          f p.1 p.2 := by
    symm
    refine Finset.sum_nbij' (fun p => (p.2.succ, p.2.predAbove p.1))
      (fun p => (p.2.castSucc, p.2.predAbove p.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [Fin.predAbove_of_le_castSucc j k hp, Fin.castSucc_castPred]
      exact not_le.mpr (lt_of_le_of_lt hp (Fin.castSucc_lt_succ))
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
      rw [Fin.predAbove_of_castSucc_lt j k hp, Fin.le_def, Fin.val_castSucc, Fin.val_castSucc,
        Fin.val_pred]
      have := Fin.lt_def.mp hp
      rw [Fin.val_castSucc] at this
      omega
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hk : j.predAbove k = k.castPred (fun h => by simp [h, Fin.le_def] at hp; omega) :=
        Fin.predAbove_of_le_castSucc j k hp
      simp only [hk, Fin.castSucc_castPred, Prod.mk.injEq, true_and]
      rw [Fin.predAbove_of_castSucc_lt _ _ (by
        rw [Fin.castSucc_castPred]; exact lt_of_le_of_lt hp Fin.castSucc_lt_succ), Fin.pred_succ]
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
      have hk : j.predAbove k = k.pred (fun h => by simp [h] at hp) :=
        Fin.predAbove_of_castSucc_lt j k hp
      simp only [hk, Fin.succ_pred, Prod.mk.injEq, true_and]
      exact Fin.predAbove_castSucc_of_le _ _ (by
        rw [Fin.le_def, Fin.val_pred]
        have := Fin.lt_def.mp hp
        rw [Fin.val_castSucc] at this
        omega)
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hf k j hp
  rw [hswap]
  exact hM _

/-- `ζ∂∂ = 0`: the boundary of the boundary of a simplex vanishes. -/
theorem faceSum_faceSum (ζ : TensorChain n) : faceSum (faceSum ζ) = 0 := by
  simp only [faceSum, cofacePush_sum]
  exact sum_sum_eq_zero_of_cosimplicial _ TensorChain.add_self
    (fun k j h => cofacePush_cofacePush k j h ζ)

/-! ### Symmetrization -/

/-- `∂` commutes with `1 + T`. -/
lemma tensorBoundary_symmetrize (ζ : TensorChain n) :
    tensorBoundary (symmetrize ζ) = symmetrize (tensorBoundary ζ) := by
  rw [symmetrize, symmetrize, tensorBoundary_add, tensorBoundary_transpose]

/-- The maps induced by the cofaces commute with `1 + T`. -/
lemma faceSum_symmetrize (ζ : TensorChain n) :
    faceSum (symmetrize ζ) = symmetrize (faceSum ζ) := by
  rw [symmetrize, symmetrize, faceSum_add]
  exact congrArg _ (faceSum_twist true ζ)

/-- `(1 + T)(1 + T) = 0`. -/
lemma symmetrize_symmetrize (ζ : TensorChain n) : symmetrize (symmetrize ζ) = 0 :=
  symmetrize_eq_zero_of_transpose_eq (transpose_symmetrize ζ)

/-- `Tζ = ζ + (1 + T)ζ`. -/
lemma transpose_eq_add_symmetrize (ζ : TensorChain n) : transpose ζ = ζ + symmetrize ζ := by
  rw [symmetrize, ← add_assoc, TensorChain.add_self, zero_add]

/-- `x + y + (x + z) = y + z` in `P(Δⁿ)^{⊗2}`. -/
lemma TensorChain.add_add_add_cancel (x y z : TensorChain n) : x + y + (x + z) = y + z := by
  rw [add_add_add_comm, TensorChain.add_self, zero_add]

/-! ### Degrees

The boundary lowers the degree by one, so it adds one deleted vertex; a coface adds one
deleted vertex to each factor. -/

/-- A summand `X ⊗ Y` of `∂ζ` comes from a summand `V ⊗ W` of `ζ` with one deleted
vertex less. -/
lemma exists_of_tensorBoundary_ne_zero {ζ : TensorChain n} {X Y : DeletedVertices n}
    (h : tensorBoundary ζ (X, Y) ≠ 0) :
    ∃ V W, ζ (V, W) ≠ 0 ∧ V.card + W.card + 1 = X.card + Y.card := by
  rw [tensorBoundary_apply] at h
  by_cases hX : (if X.card ≤ n then ∑ x ∈ X, ζ (X.erase x, Y) else 0) = 0
  · -- the summand is `X ⊗ Y∖y`
    rw [hX, zero_add] at h
    split_ifs at h
    · obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      refine ⟨X, Y.erase y, hne, ?_⟩
      rw [Finset.card_erase_of_mem hy]
      have := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    · exact absurd rfl h
  · -- the summand is `X∖x ⊗ Y`
    split_ifs at hX
    · obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
      refine ⟨X.erase x, Y, hne, ?_⟩
      rw [Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    · exact absurd rfl hX

/-- A summand `X ⊗ Y` of `ζ∂` comes from a summand `V ⊗ W` of `ζ` with one deleted
vertex less in each factor. -/
lemma exists_of_faceSum_ne_zero {ζ : TensorChain n} {X Y : DeletedVertices (n + 1)}
    (h : faceSum ζ (X, Y) ≠ 0) :
    ∃ V W, ζ (V, W) ≠ 0 ∧ V.card + 1 = X.card ∧ W.card + 1 = Y.card := by
  rw [faceSum_apply] at h
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_inter] at hk
  refine ⟨cofaceInv k X, cofaceInv k Y, hne, ?_, ?_⟩
  · rw [← card_coface k, coface_cofaceInv k hk.1]
  · rw [← card_coface k, coface_cofaceInv k hk.2]

end LeanAxiomatic
