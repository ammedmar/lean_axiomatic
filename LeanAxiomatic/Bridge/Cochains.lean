import LeanAxiomatic.Bridge.Faces
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Normalized cochains of semi-simplicial sets

The normalized cochains `C^∨(X)` of a semi-simplicial set `X`, with `F₂`
coefficients (`sec/preliminaries.tex`; for semi-simplicial sets every simplex is
non-degenerate, so normalization is vacuous). The paper grades `C^∨(X)`
homologically in non-positive degrees. Here a cochain is a function on the
simplices of all dimensions at once (`Cochain X`, an infinite product), and
having a degree is a property (`HasDegree`). This lets the defining identity of
a cup-i product structure be stated literally, without arithmetic on degrees.
The spaces that matter for the comparison with `LeanAxiomatic/Main.lean` are
the cochains of the standard semi-simplices `Δₛ[n]`, which are finite
dimensional: `Δₛ[n]` has finitely many simplices in each dimension and none in
dimension `> n`, so its cochains are spanned by the indicator cochains of its
simplices (`FORMALIZATION_PLAN.md`, D2).

For a simplicial set `X`, the normalized cochains are the cochains of the
underlying semi-simplicial set vanishing on degenerate simplices
(`VanishesOnDegenerate`).
-/

universe u

open CategoryTheory Opposite Simplicial

namespace SemiSSet

variable (X : SemiSSet.{u})

/-- The cochains of `X` with `F₂` coefficients, all degrees together: the component in
degree `n` is a function on the `n`-simplices. -/
abbrev Cochain : Type u := (n : ℕ) → (X _⦋n⦌ₛ → ZMod 2)

variable {X}

/-- A cochain has degree `p` if it vanishes on simplices of every other dimension. -/
def Cochain.HasDegree (α : Cochain X) (p : ℕ) : Prop :=
  ∀ n, n ≠ p → α n = 0

/-- The coboundary `(δα)(x) = ∑_j α(d_j x)`, the dual of the boundary `∂ = ∑_j d_j`
of normalized chains (`sec/preliminaries.tex`). -/
def coboundary : Cochain X →ₗ[ZMod 2] Cochain X where
  toFun α
    | 0 => 0
    | n + 1 => fun x => ∑ j : Fin (n + 2), α n (X.δ j x)
  map_add' α β := by
    funext n
    cases n with
    | zero => simp
    | succ n => funext x; simp [Finset.sum_add_distrib]
  map_smul' c α := by
    funext n
    cases n with
    | zero => simp
    | succ n => funext x; simp [Finset.mul_sum]

@[simp]
lemma coboundary_apply_zero (α : Cochain X) : coboundary α 0 = 0 :=
  rfl

@[simp]
lemma coboundary_apply_succ (α : Cochain X) (n : ℕ) (x : X _⦋n + 1⦌ₛ) :
    coboundary α (n + 1) x = ∑ j : Fin (n + 2), α n (X.δ j x) :=
  rfl

/-- `δ ∘ δ = 0`. -/
lemma coboundary_coboundary (α : Cochain X) : coboundary (coboundary α) = 0 := by
  sorry

/-- The coboundary raises the degree by one. -/
lemma Cochain.HasDegree.coboundary {α : Cochain X} {p : ℕ} (h : α.HasDegree p) :
    (SemiSSet.coboundary α).HasDegree (p + 1) := by
  sorry

/-- The pullback `f^∗ α = α ∘ f` of cochains along a map `f : X ⟶ Y`. -/
def pullback {Y : SemiSSet.{u}} (f : X ⟶ Y) : Cochain Y →ₗ[ZMod 2] Cochain X where
  toFun α n x := α n (f.app _ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma pullback_apply {Y : SemiSSet.{u}} (f : X ⟶ Y) (α : Cochain Y) (n : ℕ) (x : X _⦋n⦌ₛ) :
    pullback f α n x = α n (f.app _ x) :=
  rfl

/-- Pullback commutes with the coboundary: `C^∨` is a functor. -/
lemma pullback_coboundary {Y : SemiSSet.{u}} (f : X ⟶ Y) (α : Cochain Y) :
    pullback f (coboundary α) = coboundary (pullback f α) := by
  sorry

open Classical in
/-- The indicator cochain `x^∗` of an `n`-simplex `x`: `1` on `x`, `0` elsewhere. The
paper denotes it by `x` as well. -/
noncomputable def indicator {n : ℕ} (x : X _⦋n⦌ₛ) : Cochain X :=
  Pi.single (M := fun n => X _⦋n⦌ₛ → ZMod 2) n (Pi.single x 1)

/-- `x^∗` has degree `n`. -/
lemma indicator_hasDegree {n : ℕ} (x : X _⦋n⦌ₛ) : (indicator x).HasDegree n := by
  sorry

open Classical in
/-- `x^∗(y) = 1` if `y = x` and `0` otherwise, for `y` of the same dimension. -/
lemma indicator_apply {n : ℕ} (x y : X _⦋n⦌ₛ) :
    indicator x n y = if y = x then 1 else 0 := by
  sorry

/-- A cochain on a semi-simplicial set with finitely many simplices in each dimension
and none above some dimension is a finite sum of indicator cochains; in particular this
holds for `Δₛ[n]`. -/
lemma eq_sum_indicator_of_finite (α : Cochain X) [∀ n, Fintype (X _⦋n⦌ₛ)] (d : ℕ)
    (hd : ∀ n, d < n → IsEmpty (X _⦋n⦌ₛ)) :
    α = ∑ n ∈ Finset.range (d + 1), ∑ x : X _⦋n⦌ₛ, α n x • indicator x := by
  sorry

end SemiSSet

namespace SSet

/-- A cochain of (the underlying semi-simplicial set of) a simplicial set `X` is
normalized if it vanishes on the degenerate simplices. The normalized cochains are
the dual of the normalized chains of `sec/preliminaries.tex`. -/
def VanishesOnDegenerate (X : SSet.{u}) (α : SemiSSet.Cochain X.toSemiSSet) : Prop :=
  ∀ (n : ℕ) (x : X _⦋n⦌), x ∈ X.degenerate n → α n x = 0

end SSet
