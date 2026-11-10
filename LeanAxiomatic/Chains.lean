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

/-- `(1 + T) T^ε ζ = (1 + T) ζ`. -/
lemma symmetrize_twist (ε : Bool) (ζ : TensorChain n) :
    symmetrize (twist ε ζ) = symmetrize ζ := by
  cases ε
  · rfl
  · -- `(1 + T) T ζ = T ζ + T T ζ = T ζ + ζ`
    show transpose ζ + transpose (transpose ζ) = ζ + transpose ζ
    rw [transpose_transpose, add_comm]

/-- `(1 + T) 0 = 0`. -/
lemma symmetrize_zero : symmetrize (0 : TensorChain n) = 0 :=
  rfl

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

/-! ### Cofaces -/

/-- The linear map induced by a function on basis sets is additive. -/
lemma pushforward_add {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (ζ η : α → ZMod 2) : pushforward f (ζ + η) = pushforward f ζ + pushforward f η := by
  funext b
  simp only [pushforward, Pi.add_apply, Finset.sum_add_distrib]

/-- `P(δ_j)^{⊗2}` is additive. -/
lemma cofacePush_add (j : Fin (n + 2)) (ζ η : TensorChain n) :
    cofacePush j (ζ + η) = cofacePush j ζ + cofacePush j η :=
  pushforward_add _ ζ η

/-- `∑_j P(δ_j)^{⊗2}` is additive. -/
lemma faceSum_add (ζ η : TensorChain n) : faceSum (ζ + η) = faceSum ζ + faceSum η := by
  simp only [faceSum, cofacePush_add, Finset.sum_add_distrib]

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
