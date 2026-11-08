import LeanAxiomatic.Canonical

/-!
# The defining identity of the canonical construction

The paper does not prove that the canonical elements satisfy the cup-i
identity: `sec/existence.tex` imports it from Theorem 10 of
*New formulas for cup-i products and fast computation of Steenrod squares*
(`medina2025fast_sq`). A Lean proof needs its own decomposition (face
boundaries, coface reindexing, parity cancellation); see milestone 3 of
`FORMALIZATION_PLAN.md`. The supporting lemmas will be stated when that proof
is planned, from the source of the cited paper.
-/

namespace LeanAxiomatic

/-- The canonical elements satisfy `∂ Δᶜⁿ_i[n] + Δᶜⁿ_i ∂[n] = (1 + T) Δᶜⁿ_{i-1}[n]`
for all `i, n` (`medina2025fast_sq`, Theorem 10, cited in `sec/existence.tex`). -/
theorem canonical_identity (i n : ℕ) :
    tensorBoundary (canonical i n) + Family.onBoundary canonical i n =
      symmetrize (Family.prev canonical i n) := by
  sorry

end LeanAxiomatic
