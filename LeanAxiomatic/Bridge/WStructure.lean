import LeanAxiomatic.MainBridge
import LeanAxiomatic.W

/-!
# Cup-i product structures as chain maps out of `W`

The second and third paragraphs of the subsection "Cup-i products" of `s:statement`
(`sec/statement.tex`, §2.1): a
cup-i product structure on a chain complex `A` is a chain map

`W ⊗_{F₂[Σ₂]} A^{⊗2} → A`,

where `T` acts by transposition on `A^{⊗2}`, and an isomorphism of two such structures
is an automorphism `φ` of `W` with `μ = μ' ∘ (φ ⊗ id)`.

`LeanAxiomatic/MainBridge.lean` states the main theorem with these two definitions
unpacked: the products `∪_i` with their defining identity (`CupIStructure`), and a
choice `ε : ℕ → {0, 1}` (`CupIConstruction.IsIsomorphic`). This file states that the
unpacked definitions are equivalent to the paper's:

* `WStructure X` is a chain map `W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)`, in curried form;
* `wStructureEquiv` is the bijection `μ ↦ (α ∪_i β = μ(e_i ⊗ α ⊗ β))` between such
  chain maps and cup-i product structures ("Unpacking this structure");
* `CupIConstruction.isIsomorphic_iff_exists_aut`: two constructions are isomorphic in
  the sense of `MainBridge.lean` if and only if an automorphism of `W` carries one to
  the other.

`MainBridge.lean` does not depend on this file. It is deliverable 4 of
`FORMALIZATION_PLAN.md`.

## The curried form

A linear map out of `W_i ⊗_{F₂[Σ₂]} A^{⊗2}` is the same as an additive map `μ_i` from
`W_i` to the bilinear maps `A × A → A` that is balanced: `μ_i(T w)(α, β) = μ_i(w)(β, α)`,
since `w T ⊗ α ⊗ β = w ⊗ T(α ⊗ β) = w ⊗ β ⊗ α` in the tensor product over `F₂[Σ₂]`. Here
`μ_i(w)(α, β)` is the image of `w ⊗ α ⊗ β`. Over `F₂`, additive maps are linear. With
`A = C^∨(X)` as in `LeanAxiomatic/Bridge/Cochains.lean` (all degrees together, degree as
a property), the map `μ` preserves degrees if `μ_i(w)(α, β)` has degree `p + q - i` for
`α` of degree `p` and `β` of degree `q`, and it commutes with the differentials if

`∂ μ_i(w)(α, β) = μ_{i-1}(∂w)(α, β) + μ_i(w)(∂α, β) + μ_i(w)(α, ∂β)`,

the right-hand side being `μ` applied to the boundary of `w ⊗ α ⊗ β`.
-/

open CategoryTheory SemiSSet

namespace LeanAxiomatic

/-- A cup-i product structure on `C^∨(X)` in the paper's packaged form (`s:statement`): a
chain map `W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)`, curried. `toFun i w α β` is the image of
`w ⊗ α ⊗ β` for `w ∈ W_i`. -/
structure WStructure (X : SemiSSet.{0}) where
  /-- The image of `w ⊗ α ⊗ β`: additive in `w ∈ W_i` and bilinear in `α, β`. -/
  toFun : ∀ i : ℕ, W.X i →+ (Cochain X →ₗ[ZMod 2] Cochain X →ₗ[ZMod 2] Cochain X)
  /-- The map is defined on the tensor product over `F₂[Σ₂]`, where `T` acts on
  `C^∨(X)^{⊗2}` by transposition: `T w ⊗ α ⊗ β` and `w ⊗ β ⊗ α` have the same image. -/
  balanced : ∀ (i : ℕ) (w : W.X i) (α β : Cochain X),
    toFun i (GroupRing.T • w) α β = toFun i w β α
  /-- The map preserves degrees: for `w ∈ W_i`, `α` of degree `p` and `β` of degree `q`,
  the image of `w ⊗ α ⊗ β` vanishes outside degree `p + q - i`. -/
  degree : ∀ (i p q : ℕ) (w : W.X i) (α β : Cochain X), α.HasDegree p → β.HasDegree q →
    ∀ n, toFun i w α β n ≠ 0 → n + i = p + q
  /-- The map commutes with the differentials, on `W_0 ⊗ C^∨(X)^{⊗2}`, where `∂w = 0`. -/
  map_d_zero : ∀ (w : W.X 0) (α β : Cochain X),
    coboundary (toFun 0 w α β) = toFun 0 w (coboundary α) β + toFun 0 w α (coboundary β)
  /-- The map commutes with the differentials, on `W_{i+1} ⊗ C^∨(X)^{⊗2}`. -/
  map_d_succ : ∀ (i : ℕ) (w : W.X (i + 1)) (α β : Cochain X),
    coboundary (toFun (i + 1) w α β) =
      toFun i ((W.d (i + 1) i).hom w) α β +
        toFun (i + 1) w (coboundary α) β + toFun (i + 1) w α (coboundary β)

namespace WStructure

variable {X : SemiSSet.{0}}

/-- "Unpacking this structure" (`s:statement`): the products `α ∪_i β = μ(e_i ⊗ α ⊗ β)` of
a chain map `μ : W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` satisfy the defining identity of a
cup-i product structure. -/
noncomputable def toCupIStructure (μ : WStructure X) : CupIStructure X where
  cup i := μ.toFun i (W.e i)
  degree i p q α β hα hβ := μ.degree i p q (W.e i) α β hα hβ
  identity := by
    sorry

@[simp]
theorem toCupIStructure_cup (μ : WStructure X) (i : ℕ) (α β : Cochain X) :
    μ.toCupIStructure.cup i α β = μ.toFun i (W.e i) α β :=
  rfl

/-- Every cup-i product structure `∪_i` on `C^∨(X)` comes from exactly one chain map
`μ : W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` with `μ(e_i ⊗ α ⊗ β) = α ∪_i β`. -/
theorem toCupIStructure_bijective :
    Function.Bijective (toCupIStructure : WStructure X → CupIStructure X) := by
  sorry

/-- The chain map `μ ∘ (φ ⊗ id)`, for an automorphism `φ` of `W`. -/
noncomputable def comp (μ : WStructure X) (φ : Aut W) : WStructure X where
  toFun i := (μ.toFun i).comp (φ.hom.f i).hom.toAddMonoidHom
  balanced := by
    sorry
  degree i p q w α β hα hβ := μ.degree i p q _ α β hα hβ
  map_d_zero w α β := μ.map_d_zero _ α β
  map_d_succ := by
    sorry

@[simp]
theorem comp_toFun (μ : WStructure X) (φ : Aut W) (i : ℕ) (w : W.X i) (α β : Cochain X) :
    (μ.comp φ).toFun i w α β = μ.toFun i ((φ.hom.f i).hom w) α β :=
  rfl

end WStructure

/-- Cup-i product structures on `C^∨(X)` in the paper's packaged form, chain maps
`μ : W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)`, correspond to those in the unpacked form of
`MainBridge.lean` by `α ∪_i β = μ(e_i ⊗ α ⊗ β)` (`s:statement`). -/
noncomputable def wStructureEquiv (X : SemiSSet.{0}) : WStructure X ≃ CupIStructure X :=
  Equiv.ofBijective WStructure.toCupIStructure WStructure.toCupIStructure_bijective

@[simp]
theorem wStructureEquiv_apply {X : SemiSSet.{0}} (μ : WStructure X) :
    wStructureEquiv X μ = μ.toCupIStructure :=
  rfl

namespace CupIConstruction

/-- The chain map `W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` of the construction `C` on `X`:
the one with `μ(e_i ⊗ α ⊗ β) = α ∪_i β`. -/
noncomputable def wStructure (C : CupIConstruction) (X : SemiSSet.{0}) : WStructure X :=
  (wStructureEquiv X).symm (C.toStructure X)

/-- `μ(e_i ⊗ α ⊗ β) = α ∪_i β`. -/
theorem wStructure_e (C : CupIConstruction) (X : SemiSSet.{0}) (i : ℕ) (α β : Cochain X) :
    (C.wStructure X).toFun i (W.e i) α β = C.cup X i α β := by
  sorry

/-- Isomorphism of cup-i constructions (`s:statement`): `C` and `C'` are isomorphic in the
sense of `MainBridge.lean` (a choice `ε : ℕ → {0, 1}`) if and only if there is an
automorphism `φ` of `W` making the paper's diagram commute for every `X`:
`μ_X = μ'_X ∘ (φ ⊗ id)`, where `μ_X` and `μ'_X` are the chain maps of `C` and `C'`. The
same `φ` serves for all `X`: this is the paper's "natural family of cup-i isomorphisms". -/
theorem isIsomorphic_iff_exists_aut (C C' : CupIConstruction) :
    C.IsIsomorphic C' ↔
      ∃ φ : Aut W, ∀ X : SemiSSet.{0}, C.wStructure X = (C'.wStructure X).comp φ := by
  sorry

end CupIConstruction

end LeanAxiomatic
