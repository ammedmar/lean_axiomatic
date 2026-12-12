/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Bridge.Faces
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Normalized cochains of semi-simplicial sets

The normalized cochains `C^∨(X)` of a semi-simplicial set `X`, with `F₂`
coefficients (`s:statement`; for semi-simplicial sets every simplex is
non-degenerate, so normalization is vacuous). The paper grades `C^∨(X)`
homologically in non-positive degrees. Here a cochain is a function on the
simplices of all dimensions at once (`Cochain X`, the product over all degrees,
which is larger than the paper's direct sum: a cochain here may be non-zero in
infinitely many degrees), and having a degree is a property (`HasDegree`). A
natural construction is determined by its values on cochains with a degree on the
standard semi-simplices (`CupIConstruction.ext_of_eq_on_stdSimplex`), so the
statements about constructions are not affected by this choice. This lets the defining identity of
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
of normalized chains (`s:statement`, `ss:naturality`). -/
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
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => funext x; simp
    | succ n =>
      funext x
      simp only [coboundary_apply_succ, Pi.zero_apply]
      -- `∑_j ∑_i α(d_i d_j x) = 0`: the terms with `i < j` and those with `i ≥ j` cancel in
      -- pairs by the identity `d_i d_{j+1} = d_j d_i` for `i ≤ j`
      rw [← Fintype.sum_prod_type']
      -- the pairing `(j, i) ↦ (i, j - 1)` for `i < j` and `(j, i) ↦ (i + 1, j)` for `i ≥ j`
      have hne0 : ∀ p : Fin (n + 3) × Fin (n + 2), p.2.castSucc < p.1 → p.1 ≠ 0 := fun p h =>
        Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) h)
      have hnelast : ∀ p : Fin (n + 3) × Fin (n + 2), ¬ p.2.castSucc < p.1 → p.1 ≠ Fin.last _ :=
        fun p h => ne_of_lt (lt_of_le_of_lt (not_lt.mp h) (Fin.castSucc_lt_last _))
      refine Finset.sum_involution
        (fun p _ => if h : p.2.castSucc < p.1 then (p.2.castSucc, p.1.pred (hne0 p h))
          else (p.2.succ, p.1.castPred (hnelast p h)))
        (fun p _ => ?_) (fun p _ _ => ?_) (fun p _ => Finset.mem_univ _) (fun p _ => ?_)
      · -- the two paired terms are equal, so their sum vanishes in `F₂`
        obtain ⟨j, i⟩ := p
        dsimp only
        split_ifs with h
        · -- `i < j`: `d_i d_j = d_{j-1} d_i`
          have hij : i ≤ j.pred (hne0 (j, i) h) :=
            (Fin.le_pred_iff _).mpr (Fin.castSucc_lt_iff_succ_le.mp h)
          have hc := congrArg (fun g => g x) (X.δ_comp_δ hij)
          change X.δ i (X.δ (j.pred (hne0 (j, i) h)).succ x) =
            X.δ (j.pred (hne0 (j, i) h)) (X.δ i.castSucc x) at hc
          rw [Fin.succ_pred] at hc
          rw [hc]
          exact CharTwo.add_self_eq_zero _
        · -- `i ≥ j`: `d_j d_{i+1} = d_i d_j`
          have hji : j.castPred (hnelast (j, i) h) ≤ i :=
            (Fin.castPred_le_iff _).mpr (not_lt.mp h)
          have hc := congrArg (fun g => g x) (X.δ_comp_δ hji)
          change X.δ (j.castPred (hnelast (j, i) h)) (X.δ i.succ x) =
            X.δ i (X.δ (j.castPred (hnelast (j, i) h)).castSucc x) at hc
          rw [Fin.castSucc_castPred] at hc
          rw [← hc]
          exact CharTwo.add_self_eq_zero _
      · -- the pairing has no fixed point
        obtain ⟨j, i⟩ := p
        dsimp only
        split_ifs with h <;> intro heq <;> rw [Prod.mk.injEq] at heq <;>
          obtain ⟨heq₁, -⟩ := heq
        · rw [heq₁] at h
          exact lt_irrefl _ h
        · rw [← heq₁] at h
          exact h Fin.castSucc_lt_succ
      · -- the pairing is an involution
        obtain ⟨j, i⟩ := p
        dsimp only
        split_ifs with h h' h'
        · -- impossible: `i ≤ j - 1 < i`
          have h'' : (j.pred (hne0 (j, i) h)).castSucc < i.castSucc := h'
          exact absurd (Fin.castSucc_lt_castSucc_iff.mp h'')
            (not_lt.mpr ((Fin.le_pred_iff _).mpr (Fin.castSucc_lt_iff_succ_le.mp h)))
        · exact Prod.ext (Fin.succ_pred j (hne0 (j, i) h)) (Fin.castPred_castSucc (hnelast _ h'))
        · exact Prod.ext (Fin.castSucc_castPred j (hnelast (j, i) h))
            (Fin.pred_succ i (h := hne0 _ h'))
        · -- impossible: `j ≤ i < i + 1`
          have h'' : (j.castPred (hnelast (j, i) h)).castSucc < i.succ :=
            Fin.castSucc_lt_succ_iff.mpr ((Fin.castPred_le_iff _).mpr (not_lt.mp h))
          exact absurd h'' h'

/-- The coboundary raises the degree by one. -/
lemma Cochain.HasDegree.coboundary {α : Cochain X} {p : ℕ} (h : α.HasDegree p) :
    (SemiSSet.coboundary α).HasDegree (p + 1) := by
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    funext x
    simp [h n (fun hnp => hn (by omega))]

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
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    funext x
    simp only [pullback_apply, coboundary_apply_succ]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    -- `f (d_j x) = d_j (f x)`
    exact congrArg (α n) (congrArg (fun g => g x) (SemiSimplicialObject.δ_naturality f j)).symm

open Classical in
/-- The indicator cochain `x^∗` of an `n`-simplex `x`: `1` on `x`, `0` elsewhere. The
paper denotes it by `x` as well. -/
noncomputable def indicator {n : ℕ} (x : X _⦋n⦌ₛ) : Cochain X :=
  Pi.single (M := fun n => X _⦋n⦌ₛ → ZMod 2) n (Pi.single x 1)

/-- `x^∗` has degree `n`. -/
lemma indicator_hasDegree {n : ℕ} (x : X _⦋n⦌ₛ) : (indicator x).HasDegree n :=
  fun _ hm => Pi.single_eq_of_ne hm _

open Classical in
/-- `x^∗(y) = 1` if `y = x` and `0` otherwise, for `y` of the same dimension. -/
lemma indicator_apply {n : ℕ} (x y : X _⦋n⦌ₛ) :
    indicator x n y = if y = x then 1 else 0 := by
  simp [indicator, Pi.single_apply]

/-- A cochain on a semi-simplicial set with finitely many simplices in each dimension
and none above some dimension is a finite sum of indicator cochains; in particular this
holds for `Δₛ[n]`. -/
lemma eq_sum_indicator_of_finite (α : Cochain X) [∀ n, Fintype (X _⦋n⦌ₛ)] (d : ℕ)
    (hd : ∀ n, d < n → IsEmpty (X _⦋n⦌ₛ)) :
    α = ∑ n ∈ Finset.range (d + 1), ∑ x : X _⦋n⦌ₛ, α n x • indicator x := by
  funext m y
  simp only [Finset.sum_apply]
  by_cases hm : m ≤ d
  · -- only the summands of degree `m` contribute, and among them only `y^∗`
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
    · simp only [Pi.smul_apply, indicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y)
        (fun x _ hxy => ite_eq_right (Ne.symm hxy)), ite_eq_left rfl]
    · intro n _ hnm
      simp [indicator_hasDegree _ _ hnm.symm]
  · -- there are no `m`-simplices
    exact ((hd m (by omega)).false y).elim

end SemiSSet

namespace SSet

/-- A cochain of (the underlying semi-simplicial set of) a simplicial set `X` is
normalized if it vanishes on the degenerate simplices. The normalized cochains are
the dual of the normalized chains of `ss:naturality`. -/
def VanishesOnDegenerate (X : SSet.{u}) (α : SemiSSet.Cochain X.toSemiSSet) : Prop :=
  ∀ (n : ℕ) (x : X _⦋n⦌), x ∈ X.degenerate n → α n x = 0

end SSet
