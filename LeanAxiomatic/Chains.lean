/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Main
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two

/-!
# Basic properties of chains in `P(Δⁿ)^{⊗2}`

Elementary facts about the operations of `LeanAxiomatic/Main.lean`
(transposition, symmetrization, boundary, cofaces) used throughout the proof.
In the paper these are used without comment.

Every operation is either defined pointwise (`transpose`, `twist`,
`symmetrize`) or as the linear extension `∑ p, ζ p • f p` of its value on
basis elements (`tensorBoundary`, `pushforward`), so most proofs reduce to a
computation of coefficients.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### Characteristic two -/

/-- `ζ + ζ = 0` in `P(Δⁿ)^{⊗2}`, as the coefficients are in `F₂`. -/
lemma TensorChain.add_self (ζ : TensorChain n) : ζ + ζ = 0 := by
  funext p
  exact CharTwo.add_self_eq_zero _

/-- `ζ + η + η = ζ` in `P(Δⁿ)^{⊗2}`. -/
lemma TensorChain.add_add_cancel (ζ η : TensorChain n) : ζ + η + η = ζ := by
  rw [add_assoc, TensorChain.add_self, add_zero]

/-- `ζ + η = 0` exactly when `ζ = η` in `P(Δⁿ)^{⊗2}`. -/
lemma TensorChain.add_eq_zero_iff {ζ η : TensorChain n} : ζ + η = 0 ↔ ζ = η := by
  constructor
  · intro h
    rw [← TensorChain.add_add_cancel ζ η, h, zero_add]
  · rintro rfl
    exact TensorChain.add_self ζ

/-! ### Basis elements and transposition -/

/-- The coefficient of `V' ⊗ W'` in the basis element `V ⊗ W`. -/
lemma tensor_apply (V W V' W' : DeletedVertices n) :
    tensor V W (V', W') = if (V', W') = (V, W) then 1 else 0 :=
  Pi.single_apply _ _ _

/-- `T` is an involution. -/
lemma transpose_transpose (ζ : TensorChain n) : transpose (transpose ζ) = ζ :=
  rfl

/-- `T` is additive. -/
lemma transpose_add (ζ η : TensorChain n) :
    transpose (ζ + η) = transpose ζ + transpose η :=
  rfl

/-- `T 0 = 0`. -/
lemma transpose_zero : transpose (0 : TensorChain n) = 0 :=
  rfl

/-- `T` commutes with scalars. -/
lemma transpose_smul (a : ZMod 2) (ζ : TensorChain n) :
    transpose (a • ζ) = a • transpose ζ :=
  rfl

/-- `T` commutes with finite sums. -/
lemma transpose_sum {ι : Type*} (s : Finset ι) (f : ι → TensorChain n) :
    transpose (∑ k ∈ s, f k) = ∑ k ∈ s, transpose (f k) := by
  funext p
  simp only [transpose, Finset.sum_apply]

/-- `T (V ⊗ W) = W ⊗ V`. -/
lemma transpose_tensor (V W : DeletedVertices n) :
    transpose (tensor V W) = tensor W V := by
  funext p
  -- `(p.2, p.1) = (V, W)` if and only if `(p.1, p.2) = (W, V)`
  simp only [transpose, tensor, Pi.single_apply, Prod.ext_iff, and_comm]

/-- The coefficient of `p` in `∑_{b ∈ Λ} b` is `1` if `p ∈ Λ` and `0` otherwise. -/
lemma sum_tensor_apply (Λ : Finset (DeletedVertices n × DeletedVertices n))
    (p : DeletedVertices n × DeletedVertices n) :
    (∑ b ∈ Λ, tensor b.1 b.2) p = if p ∈ Λ then 1 else 0 := by
  simp [tensor, Finset.sum_apply, Pi.single_apply]

/-- `T^0 ζ = ζ`. -/
@[simp] lemma twist_false (ζ : TensorChain n) : twist false ζ = ζ :=
  rfl

/-- `T^1 ζ = T ζ`. -/
@[simp] lemma twist_true (ζ : TensorChain n) : twist true ζ = transpose ζ :=
  rfl

/-- `T^ε` is additive. -/
lemma twist_add (ε : Bool) (ζ η : TensorChain n) :
    twist ε (ζ + η) = twist ε ζ + twist ε η := by
  cases ε <;> simp [twist, transpose_add]

/-- `T^ε 0 = 0`. -/
lemma twist_zero (ε : Bool) : twist ε (0 : TensorChain n) = 0 := by
  cases ε <;> rfl

/-- `T^ε` commutes with finite sums. -/
lemma twist_sum {ι : Type*} (s : Finset ι) (ε : Bool) (f : ι → TensorChain n) :
    twist ε (∑ k ∈ s, f k) = ∑ k ∈ s, twist ε (f k) := by
  cases ε <;> simp [twist, transpose_sum]

/-! ### Symmetrization -/

/-- `(1 + T) ζ` is fixed by `T`. -/
lemma transpose_symmetrize (ζ : TensorChain n) :
    transpose (symmetrize ζ) = symmetrize ζ := by
  -- `T (ζ + T ζ) = T ζ + ζ`
  simp only [symmetrize, transpose_add, transpose_transpose, add_comm]

/-- `T^ε (1 + T) ζ = (1 + T) ζ`. -/
lemma twist_symmetrize (ε : Bool) (ζ : TensorChain n) :
    twist ε (symmetrize ζ) = symmetrize ζ := by
  cases ε
  · rfl
  · exact transpose_symmetrize ζ

/-- `(1 + T) T^ε ζ = (1 + T) ζ`. -/
lemma symmetrize_twist (ε : Bool) (ζ : TensorChain n) :
    symmetrize (twist ε ζ) = symmetrize ζ := by
  cases ε
  · rfl
  · -- `(1 + T) T ζ = T ζ + T T ζ = T ζ + ζ`
    change transpose ζ + transpose (transpose ζ) = ζ + transpose ζ
    rw [transpose_transpose, add_comm]

/-- `(1 + T) 0 = 0`. -/
lemma symmetrize_zero : symmetrize (0 : TensorChain n) = 0 :=
  rfl

/-- A chain fixed by `T` is killed by `1 + T`, since `ζ + ζ = 0` in `F₂`. -/
lemma symmetrize_eq_zero_of_transpose_eq {ζ : TensorChain n} (h : transpose ζ = ζ) :
    symmetrize ζ = 0 := by
  funext p
  simp only [symmetrize, Pi.add_apply, h, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- `(1 + T)` is additive. -/
lemma symmetrize_add (ζ η : TensorChain n) :
    symmetrize (ζ + η) = symmetrize ζ + symmetrize η := by
  simp only [symmetrize, transpose_add]
  exact add_add_add_comm _ _ _ _

/-- Every symmetric basis element `V ⊗ V` has coefficient `0` in an element of
the image of `(1 + T)` (used without mention in `s:proof`). -/
lemma symmetrize_apply_self (ζ : TensorChain n) (V : DeletedVertices n) :
    symmetrize ζ (V, V) = 0 :=
  -- the coefficient is `⟨ζ; V ⊗ V⟩ + ⟨ζ; V ⊗ V⟩ = 0` in `F₂`
  CharTwo.add_self_eq_zero _

/-! ### Boundary -/

/-- The boundary is additive. -/
lemma tensorBoundary_add (ζ η : TensorChain n) :
    tensorBoundary (ζ + η) = tensorBoundary ζ + tensorBoundary η := by
  simp only [tensorBoundary, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The boundary of zero is zero. -/
lemma tensorBoundary_zero : tensorBoundary (0 : TensorChain n) = 0 := by
  simp [tensorBoundary]

/-- The boundary commutes with finite sums. -/
lemma tensorBoundary_sum {ι : Type*} (s : Finset ι) (f : ι → TensorChain n) :
    tensorBoundary (∑ k ∈ s, f k) = ∑ k ∈ s, tensorBoundary (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorBoundary_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, tensorBoundary_add, ih]

/-- The boundary of a basis element. -/
lemma tensorBoundary_tensor (V W : DeletedVertices n) :
    tensorBoundary (tensor V W) = boundaryOfBasis V W := by
  -- only the summand `p = (V, W)` has a non-zero coefficient
  simp [tensorBoundary, tensor, Pi.single_apply]

/-- `T ∂(V ⊗ W) = ∂(W ⊗ V)`. -/
lemma transpose_boundaryOfBasis (V W : DeletedVertices n) :
    transpose (boundaryOfBasis V W) = boundaryOfBasis W V := by
  simp only [boundaryOfBasis, transpose_add, transpose_sum, transpose_tensor, add_comm]

/-- The boundary commutes with `T`. -/
lemma tensorBoundary_transpose (ζ : TensorChain n) :
    tensorBoundary (transpose ζ) = transpose (tensorBoundary ζ) := by
  -- the right side is `∑ p, ζ p • ∂(p.2 ⊗ p.1)`
  have hrhs : transpose (tensorBoundary ζ) = ∑ p, ζ p • boundaryOfBasis p.2 p.1 := by
    simp only [tensorBoundary, transpose_sum, transpose_smul, transpose_boundaryOfBasis]
  -- the left side is the same sum, reindexed by `p ↦ (p.2, p.1)`
  rw [hrhs, tensorBoundary]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => rfl)

/-- The boundary commutes with `T^ε`. -/
lemma tensorBoundary_twist (ε : Bool) (ζ : TensorChain n) :
    tensorBoundary (twist ε ζ) = twist ε (tensorBoundary ζ) := by
  cases ε <;> simp [twist, tensorBoundary_transpose]

/-! ### Coefficients of the boundary

The coefficient of `X ⊗ Y` in `∂ζ` collects the coefficients of `ζ` at the
basis elements `X∖x ⊗ Y` (`x ∈ X`) and `X ⊗ Y∖y` (`y ∈ Y`), since
`X ∈ ∂(X∖x)` and `Y ∈ ∂(Y∖y)`. -/

/-- `X` is a summand of `∂U` exactly when `U` has positive degree and `U = X ∖ x`
for some `x ∈ X`. -/
lemma mem_subsetBoundary {U X : DeletedVertices n} :
    X ∈ subsetBoundary U ↔ U.card < n ∧ ∃ x ∈ X, X.erase x = U := by
  unfold subsetBoundary
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, h]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_insert_self u U, Finset.erase_insert hu⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, Finset.notMem_erase x X, Finset.insert_erase hx⟩
  · simp [h]

/-- The `U` with `X ∈ ∂U` are the `X ∖ x` for `x ∈ X`, provided `X` is not the
full set (in which case `X ∖ x` has degree `0` and `∂(X ∖ x) = 0`). -/
lemma filter_mem_subsetBoundary (X : DeletedVertices n) :
    Finset.univ.filter (fun U => X ∈ subsetBoundary U) =
      if X.card ≤ n then X.image X.erase else ∅ := by
  ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subsetBoundary]
  split_ifs with hX
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨-, x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x, hx, rfl⟩
      -- `|X ∖ x| = |X| - 1 < n`
      rw [Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
  · simp only [Finset.notMem_empty, iff_false, not_and, not_exists]
    rintro hU x hx rfl
    -- `|X ∖ x| < n` would give `|X| ≤ n`
    rw [Finset.card_erase_of_mem hx] at hU
    omega

/-- The coefficient of `X ⊗ Y` in the linear extension of
`V ⊗ W ↦ ∑_{V' ∈ β V} V' ⊗ W`, for any `β`: the sum of `⟨ζ; V ⊗ Y⟩` over the
`V` with `X ∈ β V`. -/
lemma sum_smul_sum_tensor_left_apply (β : DeletedVertices n → Finset (DeletedVertices n))
    (ζ : TensorChain n) (X Y : DeletedVertices n) :
    (∑ p, ζ p • ∑ V' ∈ β p.1, tensor V' p.2) (X, Y) =
      ∑ V ∈ Finset.univ.filter (fun V => X ∈ β V), ζ (V, Y) := by
  -- the coefficient of `X ⊗ Y` in `∑_{V' ∈ β V} V' ⊗ W` is `[Y = W] [X ∈ β V]`
  have hcoef : ∀ V W : DeletedVertices n,
      (∑ V' ∈ β V, tensor V' W) (X, Y) = if Y = W ∧ X ∈ β V then 1 else 0 := by
    intro V W
    simp only [Finset.sum_apply, tensor_apply, Prod.mk.injEq, ite_and, Finset.sum_ite_eq]
    split_ifs <;> rfl
  simp only [Finset.sum_apply, Pi.smul_apply, hcoef, smul_eq_mul, mul_ite, mul_one, mul_zero]
  -- summing over `(V, W)`, only `W = Y` contributes
  rw [Fintype.sum_prod_type]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_filter]

/-- The coefficient of `X ⊗ Y` in the linear extension of
`V ⊗ W ↦ ∑_{W' ∈ β W} V ⊗ W'`, for any `β`: the sum of `⟨ζ; X ⊗ W⟩` over the
`W` with `Y ∈ β W`. -/
lemma sum_smul_sum_tensor_right_apply (β : DeletedVertices n → Finset (DeletedVertices n))
    (ζ : TensorChain n) (X Y : DeletedVertices n) :
    (∑ p, ζ p • ∑ W' ∈ β p.2, tensor p.1 W') (X, Y) =
      ∑ W ∈ Finset.univ.filter (fun W => Y ∈ β W), ζ (X, W) := by
  -- the coefficient of `X ⊗ Y` in `∑_{W' ∈ β W} V ⊗ W'` is `[X = V] [Y ∈ β W]`
  have hcoef : ∀ V W : DeletedVertices n,
      (∑ W' ∈ β W, tensor V W') (X, Y) = if X = V ∧ Y ∈ β W then 1 else 0 := by
    intro V W
    by_cases hXV : X = V
    · subst hXV
      simp [Finset.sum_apply, tensor_apply]
    · simp [Finset.sum_apply, tensor_apply, hXV]
  simp only [Finset.sum_apply, Pi.smul_apply, hcoef, smul_eq_mul, mul_ite, mul_one, mul_zero]
  -- summing over `(V, W)`, only `V = X` contributes
  rw [Fintype.sum_prod_type_right]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_filter]

/-- The coefficient of `X ⊗ Y` in `∂ζ` is
`∑_{x ∈ X} ⟨ζ; X∖x ⊗ Y⟩ + ∑_{y ∈ Y} ⟨ζ; X ⊗ Y∖y⟩`, except that the first sum is
absent when `X` is the full set (then `X ∖ x` has degree `0`), and likewise the
second. -/
lemma tensorBoundary_apply (ζ : TensorChain n) (X Y : DeletedVertices n) :
    tensorBoundary ζ (X, Y) =
      (if X.card ≤ n then ∑ x ∈ X, ζ (X.erase x, Y) else 0) +
        (if Y.card ≤ n then ∑ y ∈ Y, ζ (X, Y.erase y) else 0) := by
  simp only [tensorBoundary, boundaryOfBasis, smul_add, Finset.sum_add_distrib, Pi.add_apply,
    sum_smul_sum_tensor_left_apply, sum_smul_sum_tensor_right_apply, filter_mem_subsetBoundary]
  split_ifs <;> simp [Finset.sum_image (Finset.erase_injOn _)]

/-! ### Cofaces -/

/-- The linear map induced by a function on basis sets is additive. -/
lemma pushforward_add {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (ζ η : α → ZMod 2) : pushforward f (ζ + η) = pushforward f ζ + pushforward f η := by
  funext b
  simp only [pushforward, Pi.add_apply, Finset.sum_add_distrib]

/-- The linear map induced by a function on basis sets kills `0`. -/
lemma pushforward_zero {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    pushforward f (0 : α → ZMod 2) = 0 := by
  funext b
  simp [pushforward]

/-- The linear map induced by `f` sends the basis element `a` to the basis
element `f a`. -/
lemma pushforward_single {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] (f : α → β)
    (a : α) : pushforward f (Pi.single a 1) = Pi.single (f a) 1 := by
  funext b
  simp only [pushforward, Pi.single_apply]
  -- only `a` itself contributes, and it does so exactly when `f a = b`
  rw [Finset.sum_ite_eq' (Finset.univ.filter fun a' => f a' = b) a (fun _ => (1 : ZMod 2))]
  simp [eq_comm]

/-- `P(δ_j)^{⊗2}` kills `0`. -/
lemma cofacePush_zero (j : Fin (n + 2)) : cofacePush j (0 : TensorChain n) = 0 :=
  pushforward_zero _

/-- `P(δ_j)^{⊗2} (V ⊗ W) = P(δ_j)(V) ⊗ P(δ_j)(W)`. -/
lemma cofacePush_tensor (j : Fin (n + 2)) (V W : DeletedVertices n) :
    cofacePush j (tensor V W) = tensor (coface j V) (coface j W) :=
  pushforward_single _ (V, W)

/-- `P(δ_j)^{⊗2}` is additive. -/
lemma cofacePush_add (j : Fin (n + 2)) (ζ η : TensorChain n) :
    cofacePush j (ζ + η) = cofacePush j ζ + cofacePush j η :=
  pushforward_add _ ζ η

/-- `∑_j P(δ_j)^{⊗2}` is additive. -/
lemma faceSum_add (ζ η : TensorChain n) : faceSum (ζ + η) = faceSum ζ + faceSum η := by
  simp only [faceSum, cofacePush_add, Finset.sum_add_distrib]

/-- `∑_j P(δ_j)^{⊗2}` kills `0`. -/
lemma faceSum_zero : faceSum (0 : TensorChain n) = 0 := by
  simp [faceSum, cofacePush_zero]

/-- `P(δ_j)(∅) = {j}`. -/
lemma coface_empty (j : Fin (n + 2)) : coface j ∅ = {j} := by
  simp [coface]

/-- `P(δ_j)^{⊗2}` commutes with `T`, since it acts on both factors in the same way. -/
lemma cofacePush_transpose (j : Fin (n + 2)) (ζ : TensorChain n) :
    cofacePush j (transpose ζ) = transpose (cofacePush j ζ) := by
  funext q
  simp only [cofacePush, pushforward, transpose]
  -- reindex the sum by `p ↦ (p.2, p.1)`, which exchanges the two fibre conditions
  refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) (fun p _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply, Prod.swap,
    Prod.ext_iff, and_comm]

/-- The maps induced by cofaces commute with `T` (used in `ss:i_equals_n_minus_1`
and `ss:proof`: "`T` commutes with the maps induced by coface maps"). -/
lemma faceSum_twist (ε : Bool) (ζ : TensorChain n) :
    faceSum (twist ε ζ) = twist ε (faceSum ζ) := by
  cases ε
  · rfl
  · simp only [twist, ite_true, faceSum, cofacePush_transpose, transpose_sum]

/-! ### Families -/

/-- If two families agree at `(i, n)` up to a common twist, so do their values on
`∂[n+1]`. -/
lemma Family.onBoundary_succ_of_eq_twist {Δ Δ' : Family} {i n : ℕ} {ε : Bool}
    (h : Δ i n = twist ε (Δ' i n)) :
    Δ.onBoundary i (n + 1) = twist ε (Δ'.onBoundary i (n + 1)) := by
  simp only [Family.onBoundary, h, faceSum_twist]

end LeanAxiomatic
