import LeanAxiomatic.CanonicalIdentity

/-!
# Existence (`sec/existence.tex`)

Theorem `t:existence`: the canonical construction is a simplicial, non-zero,
irreducible and free cup-i construction.
-/

namespace LeanAxiomatic

/-- The canonical elements form a cup-i construction (`sec/existence.tex`, via
`medina2025fast_sq`, Theorem 10). -/
theorem isCupIConstruction_canonical : IsCupIConstruction canonical where
  graded := canonical_graded
  identity := canonical_identity

/-- `t:existence`: the canonical construction is non-zero. -/
theorem isNonzero_canonical : IsNonzero canonical := by
  sorry

/-- `t:existence`: the canonical construction is irreducible. -/
theorem isIrreducible_canonical : IsIrreducible canonical := by
  sorry

/-- `t:existence`: the canonical construction is free. -/
theorem isFree_canonical : IsFree canonical := by
  sorry

/-- In the proof of `t:existence`: if `j, j + 1 ∈ U` then `ind_U(j) = ind_U(j + 1)`. -/
lemma indexParity_succ {n : ℕ} (U : DeletedVertices (n + 1)) (j : Fin (n + 1))
    (h₀ : j.castSucc ∈ U) (h₁ : j.succ ∈ U) :
    indexParity U j.castSucc = indexParity U j.succ := by
  sorry

/-- In the proof of `t:existence`: `P(σ_j)` sends a basis element containing
neither `j` nor `j + 1` to zero. -/
lemma codegeneracy_eq_none {n : ℕ} (j : Fin (n + 1)) (U : DeletedVertices (n + 1))
    (h₀ : j.castSucc ∉ U) (h₁ : j.succ ∉ U) : codegeneracy j U = none := by
  sorry

/-- `t:existence`: the canonical construction is simplicial, i.e. satisfies the
codegeneracy criterion `l:simplicial_from_semisimplicial`. -/
theorem isSimplicial_canonical : IsSimplicial canonical := by
  sorry

end LeanAxiomatic
