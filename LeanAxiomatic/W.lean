import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Data.ZMod.Basic

/-!
# The complex `W` and its automorphisms

The first paragraph of the subsection "Cup-i products" of `s:statement`
(`sec/statement.tex`, §2.1 of the paper):

* `Σ₂` is the group with one non-identity element `T`;
* `W` is the minimal free resolution of `F₂` by `F₂[Σ₂]`-modules: free of rank one on a
  generator `e_i` in each degree `i ∈ ℕ`, with differential `1 + T`;
* the group of automorphisms of `W` is isomorphic to `∏_ℕ Σ₂`, an automorphism `φ` being
  determined by the choice, for every `i`, between `φ(e_i) = e_i` and `φ(e_i) = T e_i`.

This file depends only on Mathlib. It is deliverable 4 of `FORMALIZATION_PLAN.md`.

## Conventions

* `Σ₂` is `Multiplicative (ZMod 2)`, and `T` is its element `ofAdd 1`.
* `W.X i` is `F₂[Σ₂]` as a module over itself, and `e_i` (`W.e i`) is its element `1`.
  The paper lets `T` act on `W` by right multiplication; `F₂[Σ₂]` is commutative, so this
  is the module structure.
-/

noncomputable section

open CategoryTheory

namespace LeanAxiomatic

/-- `Σ₂`, the group with one non-identity element `T` (`s:statement`). -/
abbrev SymTwo : Type := Multiplicative (ZMod 2)

@[inherit_doc] scoped notation "Σ₂" => SymTwo

/-- The non-identity element `T` of `Σ₂`. -/
def SymTwo.T : Σ₂ := Multiplicative.ofAdd 1

/-- The group ring `F₂[Σ₂]`. -/
abbrev GroupRing : Type := MonoidAlgebra (ZMod 2) Σ₂

@[inherit_doc] scoped notation "F₂[Σ₂]" => GroupRing

namespace GroupRing

/-- An element of `Σ₂` as an element of `F₂[Σ₂]`. -/
abbrev of : Σ₂ →* F₂[Σ₂] := MonoidAlgebra.of (ZMod 2) Σ₂

/-- `T` as an element of `F₂[Σ₂]`. -/
def T : F₂[Σ₂] := of SymTwo.T

/-- The augmentation `F₂[Σ₂] → F₂`, sending `1` and `T` to `1`. -/
def augmentation : F₂[Σ₂] →ₐ[ZMod 2] ZMod 2 :=
  MonoidAlgebra.lift (ZMod 2) (ZMod 2) Σ₂ 1

/-- `(1 + T)² = 0` in `F₂[Σ₂]`. -/
lemma one_add_T_mul_self : (1 + T) * (1 + T) = 0 := by
  sorry

end GroupRing

/-! ### The complex `W` -/

/-- The module `F₂[Σ₂]{e_i}`: free of rank one over `F₂[Σ₂]`. -/
abbrev WModule : ModuleCat F₂[Σ₂] := ModuleCat.of F₂[Σ₂] F₂[Σ₂]

/-- The differential `1 + T` of `W`: multiplication by `1 + T`. -/
def wDifferential : WModule ⟶ WModule :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton F₂[Σ₂] F₂[Σ₂] (1 + GroupRing.T))

/-- `(1 + T) ∘ (1 + T) = 0`. -/
lemma wDifferential_comp : wDifferential ≫ wDifferential = 0 := by
  sorry

/-- The complex `W` (`s:statement`):

`F₂[Σ₂]{e_0} ← F₂[Σ₂]{e_1} ← F₂[Σ₂]{e_2} ← ⋯`,

with every differential equal to `1 + T`. -/
def W : ChainComplex (ModuleCat F₂[Σ₂]) ℕ :=
  ChainComplex.of (fun _ => WModule) (fun _ => wDifferential) (fun _ => wDifferential_comp)

namespace W

/-- The generator `e_i` of `W` in degree `i`. -/
def e (i : ℕ) : W.X i := (1 : F₂[Σ₂])

/-- `∂ e_{i+1} = (1 + T) e_i`. -/
theorem d_e (i : ℕ) : (W.d (i + 1) i).hom (e (i + 1)) = (1 + GroupRing.T) • e i := by
  sorry

/-- `W.X i` is free of rank one on `e_i`: every element is `r e_i` for a unique
`r ∈ F₂[Σ₂]`. -/
theorem existsUnique_smul_e (i : ℕ) (w : W.X i) : ∃! r : F₂[Σ₂], w = r • e i := by
  sorry

/-! ### `W` is a resolution of `F₂` (`s:statement`, "the minimal free resolution of `F₂`") -/

/-- The homology of `W` vanishes in positive degrees. -/
theorem exactAt_succ (i : ℕ) : W.ExactAt (i + 1) := by
  sorry

/-- The augmentation is surjective. Together with `range_d_one_zero` this identifies the
homology of `W` in degree `0`, the cokernel of `1 + T : W_1 → W_0`, with `F₂`. -/
theorem augmentation_surjective : Function.Surjective GroupRing.augmentation := by
  sorry

/-- The image of `1 + T : W_1 → W_0` is the kernel of the augmentation `W_0 → F₂`, where
`w = r e_0` is sent to the augmentation of `r`. -/
theorem range_d_one_zero (r : F₂[Σ₂]) :
    r • e 0 ∈ LinearMap.range (W.d 1 0).hom ↔ GroupRing.augmentation r = 0 := by
  sorry

/-! ### Automorphisms of `W` (`s:statement`, "isomorphic to `∏_ℕ Σ₂`") -/

/-- The chain map `e_i ↦ ε_i e_i` of `W`, for a choice `ε_i ∈ Σ₂ = {1, T}` for every
`i`: in degree `i` it is multiplication by `ε_i`. -/
def twistHom (ε : ℕ → Σ₂) : W ⟶ W where
  f i := ModuleCat.ofHom (LinearMap.toSpanSingleton F₂[Σ₂] F₂[Σ₂] (GroupRing.of (ε i)))
  comm' := by
    sorry

/-- The automorphism `e_i ↦ ε_i e_i` of `W`, as a homomorphism from `∏_ℕ Σ₂` to the
group of automorphisms of `W`. -/
def twist : (ℕ → Σ₂) →* Aut W where
  toFun ε :=
    { hom := twistHom ε
      inv := twistHom ε⁻¹
      hom_inv_id := by
        sorry
      inv_hom_id := by
        sorry }
  map_one' := by
    sorry
  map_mul' := by
    sorry

/-- The automorphism of `W` given by `ε` sends `e_i` to `ε_i e_i`, that is, to `e_i` or to
`T e_i`. -/
theorem twist_e (ε : ℕ → Σ₂) (i : ℕ) :
    ((twist ε).hom.f i).hom (e i) = GroupRing.of (ε i) • e i := by
  sorry

/-- Every automorphism `φ` of `W` is determined by a choice, for every `i ∈ ℕ`, between
`φ(e_i) = e_i` and `φ(e_i) = T e_i`, and every such choice occurs (`s:statement`). -/
theorem twist_bijective : Function.Bijective twist := by
  sorry

/-- The group of automorphisms of `W` is isomorphic to `∏_ℕ Σ₂` (`s:statement`). The
automorphism corresponding to `ε` is `e_i ↦ ε_i e_i` (`autEquiv_symm_apply`). -/
def autEquiv : Aut W ≃* (ℕ → Σ₂) :=
  (MulEquiv.ofBijective twist twist_bijective).symm

@[simp]
theorem autEquiv_symm_apply (ε : ℕ → Σ₂) : autEquiv.symm ε = twist ε :=
  rfl

end W

end LeanAxiomatic

end
