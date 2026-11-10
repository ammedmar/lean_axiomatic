import LeanAxiomatic.Chains

/-!
# Basic properties of the canonical construction

Elementary facts about the parity split `U = U^0 ⊔ U^1` and the canonical
elements `Δᶜⁿ_i[n]` (`sec/existence.tex`), including the special cases of
subsection `ss:canonical_special_cases`.
-/

namespace LeanAxiomatic

variable {n : ℕ}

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

/-- The coefficient of `V ⊗ W` in `Δᶜⁿ_i[n]` is `1` exactly when `U = V ∪ W` has
`n - i` elements and `V = U^0`, `W = U^1`. -/
lemma canonical_apply (i : ℕ) (V W : DeletedVertices n) :
    canonical i n (V, W) =
      if (V ∪ W).card + i = n ∧ parityPart (V ∪ W) 0 = V ∧ parityPart (V ∪ W) 1 = W
      then 1 else 0 := by
  sorry

/-- `Δᶜⁿ_i[n] = 0` for `i > n`. -/
lemma canonical_eq_zero_of_lt {i : ℕ} (h : n < i) : canonical i n = 0 := by
  sorry

/-- `Δᶜⁿ_n[n] = ∅ ⊗ ∅` (`ss:canonical_special_cases`). -/
lemma canonical_self (n : ℕ) : canonical n n = tensor ∅ ∅ := by
  sorry

/-- `Δᶜⁿ_{n-1}[n] = ∑_{u odd} {u} ⊗ ∅ + ∑_{u even} ∅ ⊗ {u}`
(`ss:canonical_special_cases`), stated for `n + 1` in place of `n`. -/
lemma canonical_sub_diag (n : ℕ) :
    canonical n (n + 1) =
      ∑ u : Fin (n + 2), if u.val % 2 = 1 then tensor {u} ∅ else tensor ∅ {u} := by
  sorry

/-- The canonical construction is graded: `Δᶜⁿ_i[n]` has degree `n + i`. -/
lemma canonical_graded (i n : ℕ) (V W : DeletedVertices n) (h : canonical i n (V, W) ≠ 0) :
    V.card + W.card + i = n := by
  sorry

end LeanAxiomatic
