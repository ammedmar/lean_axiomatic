import LeanAxiomatic.Bridge.SemiSimplicial

/-!
# Faces indexed by deleted vertices

The paper indexes the faces of an `n`-simplex `x` by the set `U ⊆ {0, …, n}` of
*deleted* vertices: `d_U x` is the face spanned by the remaining vertices
`{0, …, n} ∖ U`, of dimension `n - |U|` (`sec/preliminaries.tex`; this is also the
indexing of the basis of `P(Δⁿ)` in `LeanAxiomatic/Main.lean`). This file expresses
the faces of `Bridge/SemiSimplicial.lean`, which are indexed by the retained
vertices, in these terms, and defines the face relations used by the axioms
of `s:statement`.

The full set `U = {0, …, n}` is excluded: it would delete every vertex.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace SemiSSet

variable {X : SemiSSet.{u}}

/-- `|{0, …, n} ∖ U| = (n - |U|) + 1` for `U ≠ {0, …, n}`. -/
lemma card_univ_sdiff_eq {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) :
    (Finset.univ \ U).card = n - U.card + 1 := by
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hU)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.card_univ_sdiff, Fintype.card_fin]
  omega

/-- The face `d_U x` of an `n`-simplex `x`: the vertices in `U` are deleted. It has
dimension `n - |U|`. -/
def deletedFace {n : ℕ} (x : X _⦋n⦌ₛ) (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) :
    X _⦋n - U.card⦌ₛ :=
  X.face (Finset.univ \ U) (card_univ_sdiff_eq U hU) x

/-- `d_∅ x = x`. -/
lemma deletedFace_empty {n : ℕ} (x : X _⦋n⦌ₛ) :
    deletedFace x ∅ Finset.univ_nonempty.ne_empty.symm = x := by
  sorry

/-- `d_{j} x = d_j x`: deleting the single vertex `j` is the face map `d_j`. -/
lemma deletedFace_singleton {n : ℕ} (x : X _⦋n + 1⦌ₛ) (j : Fin (n + 2)) :
    deletedFace x {j} (by simp) = X.δ j x := by
  sorry

/-- Maps of semi-simplicial sets commute with `d_U`. -/
lemma deletedFace_naturality {Y : SemiSSet.{u}} (f : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌ₛ)
    (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) :
    deletedFace (f.app _ x) U hU = f.app _ (deletedFace x U hU) := by
  sorry

/-- `y` is a face of `x` (`sec/preliminaries.tex`): `y = d_U x` for some `U`,
possibly empty, so that `x` is a face of itself. -/
def IsFace {m n : ℕ} (y : X _⦋m⦌ₛ) (x : X _⦋n⦌ₛ) : Prop :=
  ∃ (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) (h : n - U.card = m),
    h ▸ deletedFace x U hU = y

/-- `y` is a proper face of `x`: `y = d_U x` for some non-empty `U`, so that
`y ≠ x` (it has smaller dimension). -/
def IsProperFace {m n : ℕ} (y : X _⦋m⦌ₛ) (x : X _⦋n⦌ₛ) : Prop :=
  ∃ (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) (h : n - U.card = m),
    U.Nonempty ∧ h ▸ deletedFace x U hU = y

/-- Every simplex is a face of itself. -/
lemma IsFace.refl {n : ℕ} (x : X _⦋n⦌ₛ) : IsFace x x :=
  ⟨∅, Finset.univ_nonempty.ne_empty.symm, by simp, by simpa using deletedFace_empty x⟩

/-- A proper face has strictly smaller dimension. -/
lemma IsProperFace.lt {m n : ℕ} {y : X _⦋m⦌ₛ} {x : X _⦋n⦌ₛ} (h : IsProperFace y x) : m < n := by
  sorry

/-! ### The standard semi-simplices

An `m`-simplex of `Δₛ[n]` is a face `d_U [n]` of the top simplex, for a unique
`U ∈ P^n_{n-m}` (`st:chains_functor_equivalence`, on simplices). -/

/-- The face `d_U [n]` of the top simplex of `Δₛ[n]`. -/
def stdSimplex.deletedFace (n : ℕ) (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) :
    Δₛ[n] _⦋n - U.card⦌ₛ :=
  SemiSSet.deletedFace (stdSimplex.top n) U hU

/-- Distinct `U` give distinct faces of `[n]`. -/
lemma stdSimplex.deletedFace_injective (n : ℕ) {U U' : Finset (Fin (n + 1))}
    (hU : U ≠ Finset.univ) (hU' : U' ≠ Finset.univ) (hcard : n - U.card = n - U'.card)
    (h : hcard ▸ stdSimplex.deletedFace n U hU = stdSimplex.deletedFace n U' hU') : U = U' := by
  sorry

/-- Every `m`-simplex of `Δₛ[n]` is a face `d_U [n]`. -/
lemma stdSimplex.exists_eq_deletedFace {m n : ℕ} (x : Δₛ[n] _⦋m⦌ₛ) :
    ∃ (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) (h : n - U.card = m),
      h ▸ stdSimplex.deletedFace n U hU = x := by
  sorry

end SemiSSet
