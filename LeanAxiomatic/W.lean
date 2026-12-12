/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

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

/-! #### Arithmetic in `F₂[Σ₂]` -/

/-- `Σ₂ = {1, T}`. -/
lemma _root_.LeanAxiomatic.SymTwo.eq_one_or_eq_T (g : Σ₂) : g = 1 ∨ g = SymTwo.T := by
  have h : ∀ a : ZMod 2, Multiplicative.ofAdd a = 1 ∨ Multiplicative.ofAdd a = SymTwo.T := by
    intro a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact h g.toAdd

/-- `T² = 1`. -/
lemma T_mul_T : T * T = 1 := by
  rw [T, ← map_mul]
  exact map_one _

/-- `F₂[Σ₂]` has characteristic 2. -/
lemma add_self (x : F₂[Σ₂]) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
  rwa [add_smul, one_smul] at h

/-- `2 = 0` in `F₂[Σ₂]`. -/
lemma two_eq_zero : (2 : F₂[Σ₂]) = 0 := by
  rw [← one_add_one_eq_two]
  exact add_self 1

/-- `(1 + T)² = 0` in `F₂[Σ₂]`. -/
lemma one_add_T_mul_self : (1 + T) * (1 + T) = 0 := by
  -- `(1 + T)² = (T² - 1) + 2(1 + T)`
  linear_combination T_mul_T + (1 + T) * two_eq_zero

/-- `g (1 + T) = 1 + T` for `g ∈ Σ₂`. -/
lemma of_mul_one_add_T (g : Σ₂) : of g * (1 + T) = 1 + T := by
  rcases SymTwo.eq_one_or_eq_T g with rfl | rfl
  · rw [map_one, one_mul]
  · change T * (1 + T) = 1 + T
    linear_combination T_mul_T

/-- A property of the elements of `F₂[Σ₂]` holds for all of them if it holds for `1` and
`T` and is preserved by sums. -/
theorem induction_on {motive : F₂[Σ₂] → Prop} (x : F₂[Σ₂]) (one : motive 1) (T : motive T)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  have zero : motive 0 := by simpa [add_self] using add 1 1 one one
  refine MonoidAlgebra.induction_on x (fun g => ?_) add (fun c x hx => ?_)
  · rcases SymTwo.eq_one_or_eq_T g with rfl | rfl
    · exact (map_one (MonoidAlgebra.of (ZMod 2) Σ₂)).symm ▸ one
    · exact T
  · obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
    · simpa using zero
    · simpa using hx

/-- `F₂[Σ₂] = {0, 1, T, 1 + T}`. -/
lemma eq_zero_or (x : F₂[Σ₂]) : x = 0 ∨ x = 1 ∨ x = T ∨ x = 1 + T := by
  induction x using induction_on with
  | one => exact Or.inr (Or.inl rfl)
  | T => exact Or.inr (Or.inr (Or.inl rfl))
  | add x y hx hy =>
    -- the sixteen sums, each computed with `2 = 0`
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | (left; linear_combination (0 : F₂[Σ₂]) * two_eq_zero)
      | (left; linear_combination (1 : F₂[Σ₂]) * two_eq_zero)
      | (left; linear_combination T * two_eq_zero)
      | (left; linear_combination (1 + T) * two_eq_zero)
      | (right; left; linear_combination (0 : F₂[Σ₂]) * two_eq_zero)
      | (right; left; linear_combination T * two_eq_zero)
      | (right; right; left; linear_combination (0 : F₂[Σ₂]) * two_eq_zero)
      | (right; right; left; linear_combination (1 : F₂[Σ₂]) * two_eq_zero)
      | (right; right; right; linear_combination (0 : F₂[Σ₂]) * two_eq_zero)

/-- The augmentation of `T` is `1`. -/
lemma augmentation_T : augmentation T = 1 := by
  simp [augmentation, T]

/-- The augmentation of `1 + T` is `0`. -/
lemma augmentation_one_add_T : augmentation (1 + T) = 0 := by
  rw [map_add, map_one, augmentation_T]
  decide

/-- `1 ≠ T` in `F₂[Σ₂]`. -/
lemma one_ne_T : (1 : F₂[Σ₂]) ≠ T := by
  intro h
  have h' : of 1 = of SymTwo.T := by rw [map_one]; exact h
  have h'' : (1 : Σ₂) = SymTwo.T := MonoidAlgebra.of_injective h'
  exact absurd (congrArg Multiplicative.toAdd h'') (by decide)

/-- `1 + T ≠ 0` in `F₂[Σ₂]`. -/
lemma one_add_T_ne_zero : (1 : F₂[Σ₂]) + T ≠ 0 := by
  intro h
  -- `1 - T = (1 + T) - 2T`
  exact one_ne_T (by linear_combination h - T * two_eq_zero)

/-- The kernel of multiplication by `1 + T` is its image. -/
lemma exists_mul_one_add_T_eq_of_mul_eq_zero {x : F₂[Σ₂]} (hx : x * (1 + T) = 0) :
    ∃ y : F₂[Σ₂], y * (1 + T) = x := by
  rcases eq_zero_or x with rfl | rfl | rfl | rfl
  · exact ⟨0, zero_mul _⟩
  · -- `x = 1` is not in the kernel
    rw [one_mul] at hx
    exact absurd hx one_add_T_ne_zero
  · -- `x = T` is not in the kernel
    rw [show T * (1 + T) = 1 + T from of_mul_one_add_T SymTwo.T] at hx
    exact absurd hx one_add_T_ne_zero
  · exact ⟨1, one_mul _⟩

/-- The image of multiplication by `1 + T` is the kernel of the augmentation. -/
lemma exists_mul_one_add_T_eq_iff (r : F₂[Σ₂]) :
    (∃ x : F₂[Σ₂], x * (1 + T) = r) ↔ augmentation r = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [map_mul, augmentation_one_add_T, mul_zero]
  · -- of the four elements of `F₂[Σ₂]`, those of augmentation `0` are `0` and `1 + T`
    intro hr
    rcases eq_zero_or r with rfl | rfl | rfl | rfl
    · exact ⟨0, zero_mul _⟩
    · rw [map_one] at hr
      exact absurd hr one_ne_zero
    · rw [augmentation_T] at hr
      exact absurd hr one_ne_zero
    · exact ⟨1, one_mul _⟩

/-- The units of `F₂[Σ₂]` are `1` and `T`: an element with an inverse is in `Σ₂`. -/
lemma exists_eq_of_of_mul_eq_one {r s : F₂[Σ₂]} (h : r * s = 1) : ∃ g : Σ₂, r = of g := by
  rcases eq_zero_or r with rfl | rfl | rfl | rfl
  · rw [zero_mul] at h
    have h0 := congrArg augmentation h
    rw [map_zero, map_one] at h0
    exact absurd h0 (by decide)
  · exact ⟨1, (map_one _).symm⟩
  · exact ⟨SymTwo.T, rfl⟩
  · -- `1 + T = (1 + T)((1 + T)s) = (1 + T)² s = 0`
    have h0 : (1 : F₂[Σ₂]) + T = 0 := by
      linear_combination (-(1 + T)) * h + s * one_add_T_mul_self
    exact absurd h0 one_add_T_ne_zero

/-! #### `F₂[Σ₂]` is free over `F₂` on `1` and `T` -/

/-- `1 ≠ T` in `Σ₂`. -/
lemma _root_.LeanAxiomatic.SymTwo.one_ne_T : (1 : Σ₂) ≠ SymTwo.T :=
  fun h => absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- The additive map `F₂[Σ₂] → M` sending `1` to `c` and `T` to `d`: it sends `a + b T` to
`a c + b d`. -/
def extend {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (c d : M) : F₂[Σ₂] →+ M where
  toFun x := x.coeff 1 • c + x.coeff SymTwo.T • d
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
    abel

@[simp]
lemma extend_one {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (c d : M) :
    extend c d 1 = c := by
  simp [extend, MonoidAlgebra.one_def, SymTwo.one_ne_T]

@[simp]
lemma extend_T {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (c d : M) :
    extend c d T = d := by
  simp [extend, T, SymTwo.one_ne_T.symm]

end GroupRing

/-! ### The complex `W` -/

/-- The module `F₂[Σ₂]{e_i}`: free of rank one over `F₂[Σ₂]`. -/
abbrev WModule : ModuleCat F₂[Σ₂] := ModuleCat.of F₂[Σ₂] F₂[Σ₂]

/-- The differential `1 + T` of `W`: multiplication by `1 + T`. -/
def wDifferential : WModule ⟶ WModule :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton F₂[Σ₂] F₂[Σ₂] (1 + GroupRing.T))

/-- `(1 + T) ∘ (1 + T) = 0`. -/
lemma wDifferential_comp : wDifferential ≫ wDifferential = 0 := by
  ext
  simp [wDifferential, GroupRing.one_add_T_mul_self]

/-- The differential of `W` is `x ↦ x (1 + T)`. -/
lemma wDifferential_apply (x : F₂[Σ₂]) : wDifferential.hom x = x * (1 + GroupRing.T) :=
  rfl

/-- The complex `W` (`s:statement`):

`F₂[Σ₂]{e_0} ← F₂[Σ₂]{e_1} ← F₂[Σ₂]{e_2} ← ⋯`,

with every differential equal to `1 + T`. -/
def W : ChainComplex (ModuleCat F₂[Σ₂]) ℕ :=
  ChainComplex.of (fun _ => WModule) (fun _ => wDifferential) (fun _ => wDifferential_comp)

namespace W

/-- The generator `e_i` of `W` in degree `i`. -/
def e (i : ℕ) : W.X i := (1 : F₂[Σ₂])

/-- The differential `W_{i+1} → W_i` is `1 + T`. -/
lemma d_succ (i : ℕ) : W.d (i + 1) i = wDifferential :=
  ChainComplex.of_d (fun _ => WModule) (fun _ => wDifferential) i

/-- `r e_i` is the element `r` of `W_i = F₂[Σ₂]`. -/
lemma smul_e (r : F₂[Σ₂]) (i : ℕ) : r • e i = (show W.X i from r) :=
  mul_one r

/-- The differential of `W` on the element `x` of `W_{i+1} = F₂[Σ₂]` is `x (1 + T)`. -/
lemma d_apply (i : ℕ) (x : F₂[Σ₂]) :
    (W.d (i + 1) i).hom (show W.X (i + 1) from x) = (show W.X i from x * (1 + GroupRing.T)) := by
  rw [d_succ]
  rfl

/-- `∂ e_{i+1} = (1 + T) e_i`. -/
theorem d_e (i : ℕ) : (W.d (i + 1) i).hom (e (i + 1)) = (1 + GroupRing.T) • e i := by
  rw [d_succ]
  change (1 : F₂[Σ₂]) * (1 + GroupRing.T) = (1 + GroupRing.T) * 1
  rw [one_mul, mul_one]

/-- `W.X i` is free of rank one on `e_i`: every element is `r e_i` for a unique
`r ∈ F₂[Σ₂]`. -/
theorem existsUnique_smul_e (i : ℕ) (w : W.X i) : ∃! r : F₂[Σ₂], w = r • e i := by
  refine ⟨(show F₂[Σ₂] from w), (smul_e _ i).symm, fun r hr => ?_⟩
  have hr' : w = r • e i := hr
  rw [smul_e] at hr'
  exact hr'.symm

/-! ### `W` is a resolution of `F₂` (`s:statement`, "the minimal free resolution of `F₂`") -/

/-- The homology of `W` vanishes in positive degrees. -/
theorem exactAt_succ (i : ℕ) : W.ExactAt (i + 1) := by
  rw [HomologicalComplex.exactAt_iff' W (i + 2) (i + 1) i (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  -- a cycle `x` has `x (1 + T) = 0`, and must be shown to be `y (1 + T)` for some `y`
  intro x hx
  have hx' : (W.d (i + 1) i).hom x = 0 := hx
  rw [d_succ] at hx'
  obtain ⟨y, hy⟩ := GroupRing.exists_mul_one_add_T_eq_of_mul_eq_zero (x := x) hx'
  refine ⟨y, ?_⟩
  change (W.d (i + 1 + 1) (i + 1)).hom y = x
  rw [d_succ]
  exact hy

/-- The augmentation is surjective. Together with `range_d_one_zero` this identifies the
homology of `W` in degree `0`, the cokernel of `1 + T : W_1 → W_0`, with `F₂`. -/
theorem augmentation_surjective : Function.Surjective GroupRing.augmentation :=
  fun c => ⟨algebraMap (ZMod 2) F₂[Σ₂] c, GroupRing.augmentation.commutes c⟩

/-- The image of `1 + T : W_1 → W_0` is the kernel of the augmentation `W_0 → F₂`, where
`w = r e_0` is sent to the augmentation of `r`. -/
theorem range_d_one_zero (r : F₂[Σ₂]) :
    r • e 0 ∈ LinearMap.range (W.d 1 0).hom ↔ GroupRing.augmentation r = 0 := by
  rw [show W.d 1 0 = wDifferential from d_succ 0, smul_e]
  exact GroupRing.exists_mul_one_add_T_eq_iff r

/-! ### Automorphisms of `W` (`s:statement`, "isomorphic to `∏_ℕ Σ₂`") -/

/-- The chain map `e_i ↦ ε_i e_i` of `W`, for a choice `ε_i ∈ Σ₂ = {1, T}` for every
`i`: in degree `i` it is multiplication by `ε_i`. -/
def twistHom (ε : ℕ → Σ₂) : W ⟶ W where
  f i := ModuleCat.ofHom (LinearMap.toSpanSingleton F₂[Σ₂] F₂[Σ₂] (GroupRing.of (ε i)))
  comm' i j hij := by
    -- `ε_{j+1} (1 + T) = 1 + T = (1 + T) ε_j`
    obtain rfl : j + 1 = i := hij
    rw [d_succ]
    ext
    change (1 : F₂[Σ₂]) * GroupRing.of (ε (j + 1)) * (1 + GroupRing.T) =
      (1 : F₂[Σ₂]) * (1 + GroupRing.T) * GroupRing.of (ε j)
    rw [one_mul, one_mul, GroupRing.of_mul_one_add_T, mul_comm, GroupRing.of_mul_one_add_T]

/-- In degree `i`, the chain map `e_i ↦ ε_i e_i` is `x ↦ x ε_i`. -/
lemma twistHom_f_apply (ε : ℕ → Σ₂) (i : ℕ) (x : F₂[Σ₂]) :
    ((twistHom ε).f i).hom x = x * GroupRing.of (ε i) :=
  rfl

/-- The chain map for the choice `ε_i = 1` for all `i` is the identity. -/
lemma twistHom_one : twistHom 1 = 𝟙 W := by
  ext i : 3
  change (1 : F₂[Σ₂]) * GroupRing.of 1 = 1
  rw [map_one, one_mul]

/-- Composing the chain maps of `ε` and `ε'` gives the chain map of `ε ε'`. -/
lemma twistHom_comp (ε ε' : ℕ → Σ₂) : twistHom ε ≫ twistHom ε' = twistHom (ε * ε') := by
  ext i : 3
  change (1 : F₂[Σ₂]) * GroupRing.of (ε i) * GroupRing.of (ε' i) =
    (1 : F₂[Σ₂]) * GroupRing.of (ε i * ε' i)
  rw [map_mul, one_mul, one_mul]

/-- The automorphism `e_i ↦ ε_i e_i` of `W`, as a homomorphism from `∏_ℕ Σ₂` to the
group of automorphisms of `W`. -/
def twist : (ℕ → Σ₂) →* Aut W where
  toFun ε :=
    { hom := twistHom ε
      inv := twistHom ε⁻¹
      hom_inv_id := by rw [twistHom_comp, mul_inv_cancel, twistHom_one]
      inv_hom_id := by rw [twistHom_comp, inv_mul_cancel, twistHom_one] }
  map_one' := Iso.ext twistHom_one
  map_mul' ε ε' := Iso.ext (by
    -- the product of `Aut W` is composition, and `∏_ℕ Σ₂` is commutative
    change twistHom (ε * ε') = twistHom ε' ≫ twistHom ε
    rw [twistHom_comp, mul_comm])

/-- The automorphism of `W` given by `ε` sends `e_i` to `ε_i e_i`, that is, to `e_i` or to
`T e_i`. -/
theorem twist_e (ε : ℕ → Σ₂) (i : ℕ) :
    ((twist ε).hom.f i).hom (e i) = GroupRing.of (ε i) • e i := by
  rw [smul_e]
  exact one_mul (GroupRing.of (ε i))

/-- Every automorphism `φ` of `W` is determined by a choice, for every `i ∈ ℕ`, between
`φ(e_i) = e_i` and `φ(e_i) = T e_i`, and every such choice occurs (`s:statement`). -/
theorem twist_bijective : Function.Bijective twist := by
  constructor
  · -- `ε` is recovered from the automorphism: `ε_i e_i` is the image of `e_i`
    intro ε ε' h
    funext i
    have hi := congrArg (fun φ : Aut W => (φ.hom.f i).hom (e i)) h
    simp only [twist_e, smul_e] at hi
    exact MonoidAlgebra.of_injective hi
  · intro φ
    -- `φ(e_i) = r e_i` and `φ⁻¹(e_i) = s e_i` with `r s = 1`, so `r ∈ Σ₂`
    have hφ : ∀ i, ∃ g : Σ₂, (φ.hom.f i).hom (e i) = GroupRing.of g • e i := by
      intro i
      have hinv : (φ.inv.f i).hom ((φ.hom.f i).hom (e i)) = e i :=
        congrArg (fun ψ : W ⟶ W => (ψ.f i).hom (e i)) φ.hom_inv_id
      obtain ⟨r, hr, -⟩ := existsUnique_smul_e i ((φ.hom.f i).hom (e i))
      obtain ⟨s, hs, -⟩ := existsUnique_smul_e i ((φ.inv.f i).hom (e i))
      rw [hr, map_smul, hs, smul_smul, smul_e] at hinv
      obtain ⟨g, rfl⟩ := GroupRing.exists_eq_of_of_mul_eq_one (r := r) (s := s) hinv
      exact ⟨g, hr⟩
    choose ε hε using hφ
    refine ⟨ε, Iso.ext ?_⟩
    -- the two chain maps agree on the generators `e_i`
    ext i : 3
    exact (twist_e ε i).trans (hε i).symm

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
