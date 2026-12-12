/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Chains

/-!
# Removing non-zero (`sec/examples.tex`, first subsection)

The zero cup-i construction, in the coefficient form of `LeanAxiomatic/Main.lean`:
the family `Δ_i[n] = 0`. It is a simplicial cup-i construction which satisfies the
irreducibility and freeness axioms vacuously, and it is not non-zero.
-/

namespace LeanAxiomatic

/-- The zero family is a cup-i construction. -/
theorem isCupIConstruction_zero : IsCupIConstruction (0 : Family) where
  graded := fun _ _ _ _ h => absurd rfl h
  identity := by
    intro i n
    -- all three terms of the identity are zero
    have hB : (0 : Family).onBoundary i n = 0 := by
      cases n with
      | zero => rfl
      | succ n => exact faceSum_zero
    have hP : (0 : Family).prev i n = 0 := by
      cases i <;> rfl
    rw [hB, hP, symmetrize_zero, add_zero]
    exact tensorBoundary_zero

/-- The zero construction is not non-zero. -/
theorem not_isNonzero_zero : ¬ IsNonzero (0 : Family) := by
  rintro ⟨i, n, h⟩
  exact h rfl

/-- `s:examples`: the zero construction is irreducible, vacuously. -/
theorem isIrreducible_zero : IsIrreducible (0 : Family) :=
  fun _ _ _ _ h => absurd rfl h

/-- `s:examples`: the zero construction is free, vacuously. -/
theorem isFree_zero : IsFree (0 : Family) :=
  fun _ _ _ _ _ h => absurd rfl h

/-- The zero construction is simplicial. -/
theorem isSimplicial_zero : IsSimplicial (0 : Family) := by
  intro i n j
  funext q
  simp [codegeneracyPush, pushforward]

end LeanAxiomatic
