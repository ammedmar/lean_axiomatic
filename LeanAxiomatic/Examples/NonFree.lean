import LeanAxiomatic.Existence

/-!
# Removing free (`sec/examples.tex`, `ss:non_free`)

The construction `(1 + T)Δ = {Δ_i[n] + TΔ_i[n]}` obtained from a cup-i construction
`Δ`, in the coefficient form of `LeanAxiomatic/Main.lean`. It is a cup-i
construction, simplicial and irreducible when `Δ` is. For the canonical construction
it is non-zero and not free.
-/

namespace LeanAxiomatic

/-- The family `(1 + T)Δ = {Δ_i[n] + TΔ_i[n]}` (`ss:non_free`). -/
def symmetrized (Δ : Family) : Family :=
  fun i n => symmetrize (Δ i n)

variable {Δ : Family}

/-- `ss:non_free`: `(1 + T)Δ` is a cup-i construction, since
`∂(1 + T)Δ_i + (1 + T)Δ_i∂ = (1 + T)(1 + T)Δ_{i-1} = 0 = (1 + T)(1 + T)Δ_{i-2}`. -/
theorem isCupIConstruction_symmetrized (hΔ : IsCupIConstruction Δ) :
    IsCupIConstruction (symmetrized Δ) := by
  sorry

/-- `ss:non_free`: simpliciality is preserved by `1 + T`. -/
theorem isSimplicial_symmetrized (hΔ : IsSimplicial Δ) : IsSimplicial (symmetrized Δ) := by
  sorry

/-- `ss:non_free`: `(1 + T)Δ` is irreducible if `Δ` is, since transposition preserves
the irreducibility of basis elements. -/
theorem isIrreducible_symmetrized (hΔ : IsIrreducible Δ) :
    IsIrreducible (symmetrized Δ) := by
  sorry

/-- `ss:non_free`: `(1 + T)Δᶜⁿ` is non-zero; for example `{1} ⊗ ∅` is a summand of
`(1 + T)Δᶜⁿ_0[1]`. -/
theorem isNonzero_symmetrized_canonical : IsNonzero (symmetrized canonical) := by
  sorry

/-- `ss:non_free`: `(1 + T)Δᶜⁿ` is not free; both `{1} ⊗ ∅` and `∅ ⊗ {1}` are summands
of `(1 + T)Δᶜⁿ_0[1]`. -/
theorem not_isFree_symmetrized_canonical : ¬ IsFree (symmetrized canonical) := by
  sorry

end LeanAxiomatic
