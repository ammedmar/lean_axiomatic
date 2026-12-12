/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Bridge.Cochains

/-!
# The main theorem in the paper's formulation: trusted statement

This file states the main theorem of
*An axiomatic characterization of Steenrod's cup-i products* in the language of
`sec/statement.tex`: cup-i product structures on the normalized cochains of
semi-simplicial sets, natural in the semi-simplicial set. It depends only on
Mathlib and on the definitions of semi-simplicial sets
(`LeanAxiomatic/Bridge/SemiSimplicial.lean`, `Faces.lean`) and of their cochains
(`LeanAxiomatic/Bridge/Cochains.lean`); in particular it does not depend on the
coefficient formulation of `LeanAxiomatic/Main.lean`. The design decisions
D1–D6 behind the definitions are recorded in `FORMALIZATION_PLAN.md`
(deliverable 3).

The statement is the proposition `MainTheoremBridge`, proved as
`LeanAxiomatic.main_theorem_bridge` in `LeanAxiomatic/Bridge/Main.lean` from the
coefficient form `main_theorem`.

## Conventions

* Coefficients are `F₂ = ZMod 2`. Cochains (`SemiSSet.Cochain X`) are functions
  on the simplices of all dimensions; "`α` has degree `p`" (`Cochain.HasDegree`)
  means that `α` vanishes on simplices of dimension `≠ p`. The paper grades
  cochains homologically in non-positive degrees; the cochain of degree `p` here
  is the paper's cochain of degree `-p`.
* A simplex `x` is identified with its indicator cochain `x^∗ = indicator x`.
* `y` is a face of `x` if `y = d_U x` for some set `U` of deleted vertices,
  possibly empty (`SemiSSet.IsFace`); it is a proper face if `U ≠ ∅`
  (`SemiSSet.IsProperFace`), so that `x` is not a proper face of itself.
-/

universe u

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-! ### Cup-i product structures -/

/-- `∪_{i-1}`, with the paper's convention `∪_{-1} = 0`. -/
def cupPrev {X : SemiSSet.{0}} (cup : ℕ → Cochain X →ₗ[ZMod 2] Cochain X →ₗ[ZMod 2] Cochain X) :
    ℕ → Cochain X →ₗ[ZMod 2] Cochain X →ₗ[ZMod 2] Cochain X
  | 0 => 0
  | i + 1 => cup i

/-- A cup-i product structure on the cochains `C^∨(X)` of a semi-simplicial set `X`
(`s:statement`): bilinear products `α ∪_i β`, one for each `i ∈ ℕ`, such that `∪_i`
has degree `i` and the defining identity

`α ∪_{i-1} β + β ∪_{i-1} α = ∂(α ∪_i β) + (∂α) ∪_i β + α ∪_i (∂β)`

holds, with `∪_{-1} = 0`. This is the paper's chain map
`W ⊗_{F[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` unpacked into its components, as in the
paragraph "Unpacking this structure" of `s:statement`. -/
structure CupIStructure (X : SemiSSet.{0}) where
  /-- The products `α ∪_i β`, bilinear over `F₂`. -/
  cup : ℕ → Cochain X →ₗ[ZMod 2] Cochain X →ₗ[ZMod 2] Cochain X
  /-- `∪_i` has degree `i`: for `α` of degree `p` and `β` of degree `q`, `α ∪_i β`
  vanishes outside degree `p + q - i` (and vanishes entirely if `i > p + q`). -/
  degree : ∀ (i p q : ℕ) (α β : Cochain X), α.HasDegree p → β.HasDegree q →
    ∀ n, cup i α β n ≠ 0 → n + i = p + q
  /-- The defining identity. -/
  identity : ∀ (i : ℕ) (α β : Cochain X),
    cupPrev cup i α β + cupPrev cup i β α =
      coboundary (cup i α β) + cup i (coboundary α) β + cup i α (coboundary β)

/-- A semi-simplicial cup-i construction (`s:statement`): a cup-i product structure on
`C^∨(X)` for every semi-simplicial set `X`, natural with respect to semi-simplicial
maps: `f^∗(α ∪_i β) = f^∗α ∪_i f^∗β`. -/
structure CupIConstruction where
  /-- The cup-i product structure on the cochains of `X`. -/
  toStructure : ∀ X : SemiSSet.{0}, CupIStructure X
  /-- Naturality. -/
  natural : ∀ {X Y : SemiSSet.{0}} (f : X ⟶ Y) (i : ℕ) (α β : Cochain Y),
    pullback f ((toStructure Y).cup i α β) =
      (toStructure X).cup i (pullback f α) (pullback f β)

namespace CupIConstruction

/-- The product `α ∪_i β` of the construction `C` on the cochains of `X`. -/
abbrev cup (C : CupIConstruction) (X : SemiSSet.{0}) :
    ℕ → Cochain X →ₗ[ZMod 2] Cochain X →ₗ[ZMod 2] Cochain X :=
  (C.toStructure X).cup

/-! ### Axioms (`s:statement`) -/

/-- Non-zero: `C` is not the zero construction, which assigns the zero map to every
semi-simplicial set. -/
def IsNonzero (C : CupIConstruction) : Prop :=
  ∃ (X : SemiSSet.{0}) (i : ℕ) (α β : Cochain X), C.cup X i α β ≠ 0

/-- Irreducible (`s:statement`), stated on the standard semi-simplices: for every `n` and
`i`, every proper face `y` of the top simplex `[n]` of `Δₛ[n]`, and all faces `y₁`, `y₂` of
`y` (possibly equal to `y`), `(y₁^∗ ∪_i y₂^∗)([n]) = 0`.

This is the paper's condition: the paper also states it on the top simplex `[n]` of `Δⁿ`.
By naturality a construction is determined by its values on the `Δₛ[n]`, but the condition
does not extend to a simplex `x` of an arbitrary semi-simplicial set `X`, where distinct
faces of a simplex may coincide (the Remark after the axioms in `s:statement`): on the
semi-simplicial set with one `2`-simplex `x` all of whose edges are a single edge `e`, the
canonical construction has `(e^∗ ∪_0 e^∗)(x) = e^∗(d_2 x) e^∗(d_0 x) = 1`
(`FORMALIZATION_PLAN.md`, D6). -/
def IsIrreducible (C : CupIConstruction) : Prop :=
  ∀ (n : ℕ) {m : ℕ} (y : Δₛ[n] _⦋m⦌ₛ), IsProperFace y (stdSimplex.top n) →
    ∀ {m₁ : ℕ} (y₁ : Δₛ[n] _⦋m₁⦌ₛ) {m₂ : ℕ} (y₂ : Δₛ[n] _⦋m₂⦌ₛ), IsFace y₁ y → IsFace y₂ y →
      ∀ i, C.cup Δₛ[n] i (indicator y₁) (indicator y₂) n (stdSimplex.top n) = 0

/-- Free (`s:statement`), stated on the standard semi-simplices: for simplices `x`, `x'` of
`Δₛ[n]` with `|x| ≠ i` or `|x'| ≠ i`, `x^∗ ∪_i x'^∗ = x'^∗ ∪_i x^∗` (as cochains of `Δₛ[n]`)
implies `x^∗ ∪_i x'^∗ = 0`. This is the paper's condition. As for irreducibility, it does
not extend from the `Δₛ[n]` to arbitrary semi-simplicial sets (the same example gives
`e^∗ ∪_0 e^∗ = e^∗ ∪_0 e^∗ ≠ 0` with `|e| = 1 ≠ 0`). -/
def IsFree (C : CupIConstruction) : Prop :=
  ∀ (n i : ℕ) {m : ℕ} (x : Δₛ[n] _⦋m⦌ₛ) {m' : ℕ} (x' : Δₛ[n] _⦋m'⦌ₛ),
    (m ≠ i ∨ m' ≠ i) →
      C.cup Δₛ[n] i (indicator x) (indicator x') = C.cup Δₛ[n] i (indicator x') (indicator x) →
        C.cup Δₛ[n] i (indicator x) (indicator x') = 0

/-- Simplicial: for every simplicial set `X`, the products of `C` on the cochains of
the underlying semi-simplicial set preserve the normalized cochains, those vanishing on
degenerate simplices. The restriction of `C` to normalized cochains is then a cup-i
product structure on `C^∨(X)` for every simplicial set `X`, natural with respect to
simplicial maps (which are in particular semi-simplicial maps), as in the paper's
definition of a simplicial cup-i construction (`FORMALIZATION_PLAN.md`, D4). -/
def IsSimplicial (C : CupIConstruction) : Prop :=
  ∀ (X : SSet.{0}) (i : ℕ) (α β : Cochain X.toSemiSSet),
    X.VanishesOnDegenerate α → X.VanishesOnDegenerate β →
      X.VanishesOnDegenerate (C.cup X.toSemiSSet i α β)

/-- Isomorphism of cup-i constructions (`s:statement`): an automorphism of `W`, that
is a choice `ε : ℕ → {0, 1}` of `e_i ↦ T^{ε_i} e_i` for each `i`, carrying `C` to `C'`.
Since `T` acts on `C^∨(X)^{⊗2}` by transposition, this says that `∪'_i` is `∪_i` with
its two arguments exchanged when `ε_i = 1`, and `∪_i` itself when `ε_i = 0`. -/
def IsIsomorphic (C C' : CupIConstruction) : Prop :=
  ∃ ε : ℕ → Bool, ∀ (X : SemiSSet.{0}) (i : ℕ) (α β : Cochain X),
    C'.cup X i α β = if ε i then C.cup X i β α else C.cup X i α β

end CupIConstruction

/-! ### The main theorem -/

/-- **Main theorem** (`ss:main_theorem`), in the paper's formulation: there is up to
isomorphism only one non-zero, irreducible and free semi-simplicial cup-i
construction, and it is simplicial. That is:

* there is a non-zero, irreducible, free and simplicial semi-simplicial cup-i
  construction;
* any two non-zero, irreducible and free semi-simplicial cup-i constructions are
  isomorphic;
* simpliciality is preserved by isomorphism, so that the unique isomorphism class
  consists of simplicial constructions. -/
def MainTheoremBridge : Prop :=
  (∃ C : CupIConstruction, C.IsNonzero ∧ C.IsIrreducible ∧ C.IsFree ∧ C.IsSimplicial) ∧
    (∀ C C' : CupIConstruction, C.IsNonzero → C.IsIrreducible → C.IsFree →
      C'.IsNonzero → C'.IsIrreducible → C'.IsFree → C.IsIsomorphic C') ∧
    ∀ C C' : CupIConstruction, C.IsIsomorphic C' → C.IsSimplicial → C'.IsSimplicial

end LeanAxiomatic
