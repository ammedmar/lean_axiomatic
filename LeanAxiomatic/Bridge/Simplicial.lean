import LeanAxiomatic.Bridge.Correspondence

/-!
# The codegeneracy criterion for simpliciality (`l:simplicial_from_semisimplicial`)

A semi-simplicial cup-i construction is simplicial (preserves the normalized
cochains of every simplicial set) exactly when `P(σ_j)^{⊗2} Δ_i[n] = 0` for all
`i, n` and every codegeneracy `σ_j : [n] → [n-1]`, which is `IsSimplicial` of
`LeanAxiomatic/Main.lean` for its coefficient family.
-/

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-- For a simplicial set `X` and `y` an `n`-simplex, the faces of the degenerate simplex
`s_j y` are degenerate or are faces of `y`, according to whether the deleted vertices `U`
contain neither or at least one of `j`, `j + 1`; this is the simplicial identity behind
`eq:codegeneracies`. -/
theorem deletedFace_σ (X : SSet.{0}) {n : ℕ} (y : X _⦋n⦌) (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (hU : U ≠ Finset.univ) :
    (j.castSucc ∉ U ∧ j.succ ∉ U ∧
        deletedFace (X := X.toSemiSSet) (X.σ j y) U hU ∈ X.degenerate _) ∨
      ((j.castSucc ∈ U ∨ j.succ ∈ U) ∧ ∀ (U' : Finset (Fin (n + 1)))
        (hU' : U' ≠ Finset.univ), codegeneracy j U = some U' →
          ∃ h : n - U'.card = n + 1 - U.card,
            h ▸ deletedFace (X := X.toSemiSSet) y U' hU' =
              deletedFace (X := X.toSemiSSet) (X.σ j y) U hU) := by
  sorry

/-- `l:simplicial_from_semisimplicial`: a construction is simplicial if and only if its
coefficient family satisfies the codegeneracy criterion. For the direction used in the
main theorem, `(α ∪_i β)(s_j y)` is expanded by the formula of `ofFamily`; the terms in
which a factor is evaluated on a degenerate simplex vanish for normalized `α, β`, and
the remaining terms are indexed by the summands of `P(σ_j)^{⊗2} Δ_i[n+1] = 0`, so they
cancel in pairs. -/
theorem isSimplicial_iff (C : CupIConstruction) :
    C.IsSimplicial ↔ IsSimplicial (toFamily C) := by
  sorry

end LeanAxiomatic
