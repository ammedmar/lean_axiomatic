/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic

/-!
# The main theorem: trusted statement

This file contains only the definitions needed to state the main theorem of
*An axiomatic characterization of Steenrod's cup-i products*
(`sec/statement.tex`, subsection `ss:main_theorem`), and the statement itself.

We work in the coordinates of `sec/reformulation.tex` (subsection
`ss:axioms_revisited`). A semi-simplicial cup-i construction `Δ` is
determined by the elements `Δ_i[n]` of `P(Δⁿ)^{⊗2}`, where a basis element of
`P(Δⁿ)` is a subset `U ⊆ {0, …, n}` standing for the face `d_U[n]` (the
vertices in `U` are deleted). We record each `Δ_i[n]` by its coefficients
`⟨Δ_i[n]; V ⊗ W⟩ ∈ F₂`.

This is version 1 of the certificate (deliverable 1 of
`FORMALIZATION_PLAN.md`): the theorem is about such coefficient families.
The bridge to natural constructions on normalized cochains (`sec/reformulation.tex`,
lemmas `st:chains_functor_equivalence`, `l:dual_axioms`,
`l:simplicial_from_semisimplicial`) is a later deliverable.

The statement is the proposition `MainTheorem`; it is proved as
`LeanAxiomatic.main_theorem` in `LeanAxiomatic/MainTheorem.lean`. (A theorem
cannot be stated here and proved from lemmas in files that import these
definitions, since Lean forbids cyclic imports.)
-/

namespace LeanAxiomatic

/-! ### Chains in `P(Δⁿ)^{⊗2}` -/

/-- A subset `U ⊆ {0, …, n}`, the set of deleted vertices of the face `d_U[n]`
of the standard `n`-simplex. It has degree `n - |U|`. The full set (degree
`-1`) is allowed here, but never occurs in the support of the families
considered below, because of the grading condition. -/
abbrev DeletedVertices (n : ℕ) := Finset (Fin (n + 1))

/-- A chain of `P(Δⁿ)^{⊗2}` with `F₂` coefficients, given by its coefficient
`⟨ζ; V ⊗ W⟩ = ζ (V, W)` at every basis element `V ⊗ W`. -/
abbrev TensorChain (n : ℕ) := DeletedVertices n × DeletedVertices n → ZMod 2

variable {n : ℕ}

/-- The basis element `V ⊗ W` of `P(Δⁿ)^{⊗2}`. -/
def tensor (V W : DeletedVertices n) : TensorChain n :=
  Pi.single (V, W) 1

/-- The transposition `T`, sending `V ⊗ W` to `W ⊗ V`. -/
def transpose (ζ : TensorChain n) : TensorChain n :=
  fun p => ζ (p.2, p.1)

/-- The symmetrization `(1 + T) ζ`. -/
def symmetrize (ζ : TensorChain n) : TensorChain n :=
  ζ + transpose ζ

/-- `T^ε ζ`, where `ε = true` stands for `1` and `ε = false` for `0`. -/
def twist (ε : Bool) (ζ : TensorChain n) : TensorChain n :=
  if ε then transpose ζ else ζ

/-! ### The boundary of `P(Δⁿ)^{⊗2}` -/

/-- The boundary of a basis element `U` of `P(Δⁿ)`, as the set of its
summands: `∂U = ∑_{ū ∉ U} ū.U` if `U` has positive degree `n - |U| > 0`,
and `∂U = 0` in degree `0`. -/
def subsetBoundary (U : DeletedVertices n) : Finset (DeletedVertices n) :=
  if U.card < n then (Finset.univ \ U).image (fun u => insert u U) else ∅

/-- The boundary of a basis element: `∂(V ⊗ W) = ∂V ⊗ W + V ⊗ ∂W`. -/
def boundaryOfBasis (V W : DeletedVertices n) : TensorChain n :=
  ∑ V' ∈ subsetBoundary V, tensor V' W + ∑ W' ∈ subsetBoundary W, tensor V W'

/-- The boundary of `P(Δⁿ)^{⊗2}`, the linear extension of `boundaryOfBasis`:
`∂ζ = ∑_{V ⊗ W} ⟨ζ; V ⊗ W⟩ ∂(V ⊗ W)`. -/
def tensorBoundary (ζ : TensorChain n) : TensorChain n :=
  ∑ p, ζ p • boundaryOfBasis p.1 p.2

/-! ### Cofaces -/

/-- The linear map induced by a function `f` between basis sets: the
coefficient of `b` in the image of `ζ` is the sum of the coefficients of `ζ`
at all `a` with `f a = b`. -/
def pushforward {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (ζ : α → ZMod 2) : β → ZMod 2 :=
  fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), ζ a

/-- The map `P(δ_j)` on basis elements, for the coface `δ_j : [n] → [n+1]`
(`j ∈ {0, …, n+1}`): `U ↦ δ_j(U) ∪ {j}`. Here `Fin.succAbove j` is `δ_j`,
that is `k ↦ k` for `k < j` and `k ↦ k + 1` for `k ≥ j`. -/
def coface (j : Fin (n + 2)) (U : DeletedVertices n) : DeletedVertices (n + 1) :=
  insert j (U.image (Fin.succAbove j))

/-- `P(δ_j)^{⊗2}`, the map induced by the coface `δ_j` on `P(Δⁿ)^{⊗2}`. -/
def cofacePush (j : Fin (n + 2)) (ζ : TensorChain n) : TensorChain (n + 1) :=
  pushforward (fun p => (coface j p.1, coface j p.2)) ζ

/-- `∑_{j=0}^{n+1} P(δ_j)^{⊗2} ζ`. For `ζ = Δ_i[n]` this is `Δ_i(∂[n+1])`,
by naturality of `Δ_i`. -/
def faceSum (ζ : TensorChain n) : TensorChain (n + 1) :=
  ∑ j : Fin (n + 2), cofacePush j ζ

/-! ### Cup-i constructions in coefficients -/

/-- A family of chains `Δ_i[n] ∈ P(Δⁿ)^{⊗2}`, indexed by `i, n ∈ ℕ`. -/
abbrev Family := (i n : ℕ) → TensorChain n

/-- `Δ_{i-1}[n]`, with the paper's convention `Δ_{-1} = 0`. -/
def Family.prev (Δ : Family) : (i n : ℕ) → TensorChain n
  | 0, _ => 0
  | i + 1, n => Δ i n

/-- `Δ_i(∂[n])`: zero for `n = 0`, and `∑_j P(δ_j)^{⊗2} Δ_i[n-1]` otherwise. -/
def Family.onBoundary (Δ : Family) (i : ℕ) : (n : ℕ) → TensorChain n
  | 0 => 0
  | n + 1 => faceSum (Δ i n)

/-- The coefficient form of a semi-simplicial cup-i construction
(`sec/reformulation.tex`, subsections `ss:naturality` and
`ss:axioms_revisited`). -/
structure IsCupIConstruction (Δ : Family) : Prop where
  /-- `Δ_i[n]` is homogeneous of degree `n + i`: a basis element `V ⊗ W` has
  degree `(n - |V|) + (n - |W|)`, so this says `|V| + |W| + i = n`. -/
  graded : ∀ i n V W, Δ i n (V, W) ≠ 0 → V.card + W.card + i = n
  /-- The defining identity `∂ Δ_i[n] + Δ_i ∂[n] = (1 + T) Δ_{i-1}[n]`. -/
  identity : ∀ i n, tensorBoundary (Δ i n) + Δ.onBoundary i n = symmetrize (Δ.prev i n)

/-- Non-zero: `Δ` is not the zero construction. -/
def IsNonzero (Δ : Family) : Prop :=
  ∃ i n, Δ i n ≠ 0

/-- Irreducible, in the form of `l:dual_axioms` (1): every summand `V ⊗ W`
of every `Δ_i[n]` has `V ∩ W = ∅`. -/
def IsIrreducible (Δ : Family) : Prop :=
  ∀ i n V W, Δ i n (V, W) ≠ 0 → Disjoint V W

/-- Free, in the form of `l:dual_axioms` (2): for `i ≠ n`, if `V ⊗ W` is a
summand of `Δ_i[n]` then `W ⊗ V` is not. -/
def IsFree (Δ : Family) : Prop :=
  ∀ i n, i ≠ n → ∀ V W, Δ i n (V, W) ≠ 0 → Δ i n (W, V) = 0

/-! ### The canonical construction (`sec/existence.tex`) -/

/-- The one-based position `j` of `u` in `U = {u_1 < ⋯ < u_r}`, that is
`1 + |{v ∈ U | v < u}|`. -/
def position (U : DeletedVertices n) (u : Fin (n + 1)) : ℕ :=
  1 + (U.filter (· < u)).card

/-- The index function `ind_U(u_j) = u_j + j mod 2`, as a natural number in
`{0, 1}`. -/
def indexParity (U : DeletedVertices n) (u : Fin (n + 1)) : ℕ :=
  (u.val + position U u) % 2

/-- `U^ε = ind_U⁻¹(ε)`, for `ε ∈ {0, 1}`. -/
def parityPart (U : DeletedVertices n) (ε : ℕ) : DeletedVertices n :=
  U.filter (fun u => indexParity U u = ε)

/-- The canonical construction: `Δᶜⁿ_i[n] = ∑_{U ∈ P^n_{n-i}} U^0 ⊗ U^1` for
`i ≤ n`, and `0` for `i > n`. -/
def canonical (i n : ℕ) : TensorChain n :=
  if i ≤ n then
    ∑ U ∈ Finset.powersetCard (n - i) Finset.univ, tensor (parityPart U 0) (parityPart U 1)
  else 0

/-! ### Simpliciality -/

/-- The map `P(σ_j)` on basis elements, for the codegeneracy
`σ_j : [n+1] → [n]` (`j ∈ {0, …, n}`), as in `eq:codegeneracies`; `none`
stands for `0`. Here `Fin.predAbove j` is `σ_j`, that is `k ↦ k` for `k ≤ j`
and `k ↦ k - 1` for `k > j`. -/
def codegeneracy (j : Fin (n + 1)) (U : DeletedVertices (n + 1)) :
    Option (DeletedVertices n) :=
  if j.succ ∈ U then some ((U.erase j.succ).image (Fin.predAbove j))
  else if j.castSucc ∈ U then some ((U.erase j.castSucc).image (Fin.predAbove j))
  else none

/-- `P(σ_j)^{⊗2}`, the map induced by the codegeneracy `σ_j` on tensor
chains: `V ⊗ W ↦ P(σ_j)(V) ⊗ P(σ_j)(W)`, which is `0` if either factor is. -/
def codegeneracyPush (j : Fin (n + 1)) (ζ : TensorChain (n + 1)) : TensorChain n :=
  fun q => pushforward (fun p => (codegeneracy j p.1, codegeneracy j p.2)) ζ
    (some q.1, some q.2)

/-- The criterion `l:simplicial_from_semisimplicial` for a semi-simplicial
cup-i construction to be simplicial: `P(σ_j)^{⊗2} Δ_i[n] = 0` for all
`i, n` and every codegeneracy `σ_j : [n] → [n-1]`. -/
def IsSimplicial (Δ : Family) : Prop :=
  ∀ i n (j : Fin (n + 1)), codegeneracyPush j (Δ i (n + 1)) = 0

/-! ### The main theorem -/

/-- **Main theorem** (`ss:main_theorem`), in coefficient form. There is up to
isomorphism only one non-zero, irreducible and free semi-simplicial cup-i
construction, and it is simplicial:

* the canonical construction is a non-zero, irreducible, free and simplicial
  cup-i construction (`t:existence`);
* every non-zero, irreducible and free cup-i construction `Δ` is isomorphic to
  it: there is `ε : ℕ → {0, 1}`, independent of `n`, with
  `Δ_i[n] = T^{ε i} Δᶜⁿ_i[n]` for all `i, n`. Such an `ε` is the automorphism
  `e_i ↦ T^{ε i} e_i` of `W`. -/
def MainTheorem : Prop :=
  (IsCupIConstruction canonical ∧ IsNonzero canonical ∧ IsIrreducible canonical ∧
      IsFree canonical ∧ IsSimplicial canonical) ∧
    ∀ Δ : Family, IsCupIConstruction Δ → IsNonzero Δ → IsIrreducible Δ → IsFree Δ →
      ∃ ε : ℕ → Bool, ∀ i n, Δ i n = twist (ε i) (canonical i n)

end LeanAxiomatic
