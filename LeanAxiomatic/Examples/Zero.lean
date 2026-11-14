import LeanAxiomatic.Chains

/-!
# Removing non-zero (`sec/examples.tex`, first subsection)

The zero cup-i construction, in the coefficient form of `LeanAxiomatic/Main.lean`:
the family `Δ_i[n] = 0`. It is a simplicial cup-i construction which satisfies the
irreducibility and freeness axioms vacuously, and it is not non-zero.
-/

namespace LeanAxiomatic

/-- The zero family is a cup-i construction. -/
theorem isCupIConstruction_zero : IsCupIConstruction (0 : Family) := by
  sorry

/-- The zero construction is not non-zero. -/
theorem not_isNonzero_zero : ¬ IsNonzero (0 : Family) := by
  sorry

/-- `s:examples`: the zero construction is irreducible, vacuously. -/
theorem isIrreducible_zero : IsIrreducible (0 : Family) := by
  sorry

/-- `s:examples`: the zero construction is free, vacuously. -/
theorem isFree_zero : IsFree (0 : Family) := by
  sorry

/-- The zero construction is simplicial. -/
theorem isSimplicial_zero : IsSimplicial (0 : Family) := by
  sorry

end LeanAxiomatic
