import LeanAxiomatic.Main

/-!
# Basic properties of chains in `P(Δⁿ)^{⊗2}`

Elementary facts about the operations of `LeanAxiomatic/Main.lean`
(transposition, symmetrization, boundary, cofaces) used throughout the proof.
In the paper these are used without comment.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### Basis elements and transposition -/

/-- The coefficient of `V' ⊗ W'` in the basis element `V ⊗ W`. -/
lemma tensor_apply (V W V' W' : DeletedVertices n) :
    tensor V W (V', W') = if (V', W') = (V, W) then 1 else 0 := by
  sorry

/-- `T` is an involution. -/
lemma transpose_transpose (ζ : TensorChain n) : transpose (transpose ζ) = ζ := by
  sorry

/-- `T` is additive. -/
lemma transpose_add (ζ η : TensorChain n) :
    transpose (ζ + η) = transpose ζ + transpose η := by
  sorry

/-- `T (V ⊗ W) = W ⊗ V`. -/
lemma transpose_tensor (V W : DeletedVertices n) :
    transpose (tensor V W) = tensor W V := by
  sorry

/-- `T^ε` is additive. -/
lemma twist_add (ε : Bool) (ζ η : TensorChain n) :
    twist ε (ζ + η) = twist ε ζ + twist ε η := by
  sorry

/-- `T^ε` commutes with finite sums. -/
lemma twist_sum {ι : Type*} (s : Finset ι) (ε : Bool) (f : ι → TensorChain n) :
    twist ε (∑ k ∈ s, f k) = ∑ k ∈ s, twist ε (f k) := by
  sorry

/-! ### Symmetrization -/

/-- `(1 + T) ζ` is fixed by `T`. -/
lemma transpose_symmetrize (ζ : TensorChain n) :
    transpose (symmetrize ζ) = symmetrize ζ := by
  sorry

/-- `(1 + T) T^ε ζ = (1 + T) ζ`. -/
lemma symmetrize_twist (ε : Bool) (ζ : TensorChain n) :
    symmetrize (twist ε ζ) = symmetrize ζ := by
  sorry

/-- `(1 + T)` is additive. -/
lemma symmetrize_add (ζ η : TensorChain n) :
    symmetrize (ζ + η) = symmetrize ζ + symmetrize η := by
  sorry

/-- Every symmetric basis element `V ⊗ V` has coefficient `0` in an element of
the image of `(1 + T)` (used without mention in `s:proof`). -/
lemma symmetrize_apply_self (ζ : TensorChain n) (V : DeletedVertices n) :
    symmetrize ζ (V, V) = 0 := by
  sorry

/-! ### Boundary -/

/-- The boundary is additive. -/
lemma tensorBoundary_add (ζ η : TensorChain n) :
    tensorBoundary (ζ + η) = tensorBoundary ζ + tensorBoundary η := by
  sorry

/-- The boundary of zero is zero. -/
lemma tensorBoundary_zero : tensorBoundary (0 : TensorChain n) = 0 := by
  sorry

/-- The boundary commutes with finite sums. -/
lemma tensorBoundary_sum {ι : Type*} (s : Finset ι) (f : ι → TensorChain n) :
    tensorBoundary (∑ k ∈ s, f k) = ∑ k ∈ s, tensorBoundary (f k) := by
  sorry

/-- The boundary of a basis element. -/
lemma tensorBoundary_tensor (V W : DeletedVertices n) :
    tensorBoundary (tensor V W) = boundaryOfBasis V W := by
  sorry

/-- The boundary commutes with `T`. -/
lemma tensorBoundary_transpose (ζ : TensorChain n) :
    tensorBoundary (transpose ζ) = transpose (tensorBoundary ζ) := by
  sorry

/-- The boundary commutes with `T^ε`. -/
lemma tensorBoundary_twist (ε : Bool) (ζ : TensorChain n) :
    tensorBoundary (twist ε ζ) = twist ε (tensorBoundary ζ) := by
  sorry

/-! ### Cofaces -/

/-- `∑_j P(δ_j)^{⊗2}` is additive. -/
lemma faceSum_add (ζ η : TensorChain n) : faceSum (ζ + η) = faceSum ζ + faceSum η := by
  sorry

/-- The maps induced by cofaces commute with `T` (used in `ss:i_equals_n_minus_1`
and `ss:proof`: "`T` commutes with the maps induced by coface maps"). -/
lemma faceSum_twist (ε : Bool) (ζ : TensorChain n) :
    faceSum (twist ε ζ) = twist ε (faceSum ζ) := by
  sorry

/-! ### Families -/

/-- If two families agree at `(i, n)` up to a common twist, so do their values on
`∂[n+1]`. -/
lemma Family.onBoundary_succ_of_eq_twist {Δ Δ' : Family} {i n : ℕ} {ε : Bool}
    (h : Δ i n = twist ε (Δ' i n)) :
    Δ.onBoundary i (n + 1) = twist ε (Δ'.onBoundary i (n + 1)) := by
  sorry

end LeanAxiomatic
