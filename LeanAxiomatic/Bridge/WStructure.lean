/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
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
@[ext]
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

/-! ### Computing in characteristic 2 -/

/-- `α + α = 0` for cochains with `F₂` coefficients. -/
lemma cochain_add_self {X : SemiSSet.{0}} (α : Cochain X) : α + α = 0 := by
  funext n x
  exact CharTwo.add_self_eq_zero _

/-- In characteristic 2, `a = d + b + c` can be solved for `d`. -/
lemma eq_add_add_of_eq_add_add {X : SemiSSet.{0}} {a b c d : Cochain X} (h : a = d + b + c) :
    d = a + b + c := by
  rw [h, show d + b + c + b + c = d + ((b + c) + (b + c)) by abel, cochain_add_self, add_zero]

/-- The identity for `∪_0`, where `∪_{-1} = 0`: `∪_0` is compatible with the differential. -/
lemma CupIStructure.coboundary_cup_zero {X : SemiSSet.{0}} (S : CupIStructure X)
    (α β : Cochain X) :
    coboundary (S.cup 0 α β) = S.cup 0 (coboundary α) β + S.cup 0 α (coboundary β) := by
  have h : (0 : Cochain X) + 0 = _ := S.identity 0 α β
  rw [add_zero] at h
  rw [eq_add_add_of_eq_add_add h, zero_add]

/-- The identity for `∪_{i+1}`, solved for `∂(α ∪_{i+1} β)`. -/
lemma CupIStructure.coboundary_cup_succ {X : SemiSSet.{0}} (S : CupIStructure X) (i : ℕ)
    (α β : Cochain X) :
    coboundary (S.cup (i + 1) α β) =
      S.cup i α β + S.cup i β α + S.cup (i + 1) (coboundary α) β +
        S.cup (i + 1) α (coboundary β) :=
  eq_add_add_of_eq_add_add (S.identity (i + 1) α β)

namespace WStructure

variable {X : SemiSSet.{0}}

/-- `μ(∂e_{i+1} ⊗ α ⊗ β) = μ(e_i ⊗ α ⊗ β) + μ(e_i ⊗ β ⊗ α)`, since `∂e_{i+1} = (1 + T) e_i`. -/
lemma toFun_d_e (μ : WStructure X) (i : ℕ) (α β : Cochain X) :
    μ.toFun i ((W.d (i + 1) i).hom (W.e (i + 1))) α β =
      μ.toFun i (W.e i) α β + μ.toFun i (W.e i) β α := by
  rw [W.d_e, add_smul, one_smul, map_add, LinearMap.add_apply, LinearMap.add_apply, μ.balanced]

/-- A chain map out of `W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2}` is determined by its values on the
`e_i ⊗ α ⊗ β`. -/
lemma ext_of_e {μ μ' : WStructure X} (h : ∀ i, μ.toFun i (W.e i) = μ'.toFun i (W.e i)) :
    μ = μ' := by
  refine WStructure.ext (funext fun i => AddMonoidHom.ext fun w => ?_)
  -- `w = r e_i`, and `r` is a sum of elements `1` and `T`
  obtain ⟨r, rfl, -⟩ := W.existsUnique_smul_e i w
  induction r using GroupRing.induction_on with
  | one => rw [one_smul, h i]
  | T =>
    refine LinearMap.ext₂ fun α β => ?_
    rw [μ.balanced, μ'.balanced, h i]
  | add x y hx hy => rw [add_smul, map_add, map_add, hx, hy]

/-- "Unpacking this structure" (`s:statement`): the products `α ∪_i β = μ(e_i ⊗ α ⊗ β)` of
a chain map `μ : W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` satisfy the defining identity of a
cup-i product structure. -/
noncomputable def toCupIStructure (μ : WStructure X) : CupIStructure X where
  cup i := μ.toFun i (W.e i)
  degree i p q α β hα hβ := μ.degree i p q (W.e i) α β hα hβ
  identity i α β := by
    cases i with
    | zero =>
      -- `∪_{-1} = 0` and `∂e_0 = 0`
      change (0 : Cochain X) + 0 = _
      rw [μ.map_d_zero, add_assoc, cochain_add_self, cochain_add_self]
    | succ i =>
      -- `∂e_{i+1} = (1 + T) e_i`
      change μ.toFun i (W.e i) α β + μ.toFun i (W.e i) β α = _
      refine eq_add_add_of_eq_add_add ?_
      rw [μ.map_d_succ, toFun_d_e]

@[simp]
theorem toCupIStructure_cup (μ : WStructure X) (i : ℕ) (α β : Cochain X) :
    μ.toCupIStructure.cup i α β = μ.toFun i (W.e i) α β :=
  rfl

/-- The chain map `μ : W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` of a cup-i product structure:
`μ((a + b T) e_i ⊗ α ⊗ β) = a (α ∪_i β) + b (β ∪_i α)`. -/
noncomputable def ofCupIStructure (S : CupIStructure X) : WStructure X where
  toFun i := GroupRing.extend (S.cup i) (S.cup i).flip
  balanced i w α β := by
    refine GroupRing.induction_on (motive := fun w =>
      GroupRing.extend (S.cup i) (S.cup i).flip (GroupRing.T * w) α β =
        GroupRing.extend (S.cup i) (S.cup i).flip w β α) w ?_ ?_ (fun x y hx hy => ?_)
    · rw [mul_one, GroupRing.extend_T, GroupRing.extend_one]
      rfl
    · rw [GroupRing.T_mul_T, GroupRing.extend_T, GroupRing.extend_one]
      rfl
    · rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  degree i p q w α β hα hβ := by
    refine GroupRing.induction_on (motive := fun w => ∀ n,
      GroupRing.extend (S.cup i) (S.cup i).flip w α β n ≠ 0 → n + i = p + q) w ?_ ?_
      (fun x y hx hy => ?_)
    · intro n hn
      rw [GroupRing.extend_one] at hn
      exact S.degree i p q α β hα hβ n hn
    · intro n hn
      rw [GroupRing.extend_T] at hn
      rw [add_comm p q]
      exact S.degree i q p β α hβ hα n hn
    · intro n hn
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply] at hn
      -- one of the two summands is not zero
      by_cases hxn : GroupRing.extend (S.cup i) (S.cup i).flip x α β n = 0
      · refine hy n fun hyn => hn ?_
        rw [Pi.add_apply, hxn, hyn, add_zero]
      · exact hx n hxn
  map_d_zero w α β := by
    refine GroupRing.induction_on (motive := fun w =>
      coboundary (GroupRing.extend (S.cup 0) (S.cup 0).flip w α β) =
        GroupRing.extend (S.cup 0) (S.cup 0).flip w (coboundary α) β +
          GroupRing.extend (S.cup 0) (S.cup 0).flip w α (coboundary β)) w ?_ ?_
      (fun x y hx hy => ?_)
    · -- `w = e_0`: the identity for `∪_0`
      simp only [GroupRing.extend_one]
      exact S.coboundary_cup_zero α β
    · -- `w = T e_0`: the identity for `∪_0` with `α` and `β` exchanged
      simp only [GroupRing.extend_T]
      change coboundary (S.cup 0 β α) = S.cup 0 β (coboundary α) + S.cup 0 (coboundary β) α
      rw [S.coboundary_cup_zero, add_comm]
    · simp only [map_add, LinearMap.add_apply]
      rw [hx, hy]
      abel
  map_d_succ i w α β := by
    have key : ∀ w : F₂[Σ₂],
        coboundary (GroupRing.extend (S.cup (i + 1)) (S.cup (i + 1)).flip w α β) =
          GroupRing.extend (S.cup i) (S.cup i).flip (w * (1 + GroupRing.T)) α β +
            GroupRing.extend (S.cup (i + 1)) (S.cup (i + 1)).flip w (coboundary α) β +
              GroupRing.extend (S.cup (i + 1)) (S.cup (i + 1)).flip w α (coboundary β) := by
      intro w
      induction w using GroupRing.induction_on with
      | one =>
        -- `w = e_{i+1}`, with `∂e_{i+1} = e_i + T e_i`: the identity for `∪_{i+1}`
        simp only [one_mul, map_add, LinearMap.add_apply, GroupRing.extend_one,
          GroupRing.extend_T]
        exact S.coboundary_cup_succ i α β
      | T =>
        -- `w = T e_{i+1}`, with `∂(T e_{i+1}) = e_i + T e_i`: the same with `α`, `β` exchanged
        rw [show GroupRing.T * (1 + GroupRing.T) = 1 + GroupRing.T from
          GroupRing.of_mul_one_add_T SymTwo.T]
        simp only [map_add, LinearMap.add_apply, GroupRing.extend_one, GroupRing.extend_T]
        change coboundary (S.cup (i + 1) β α) =
          S.cup i α β + S.cup i β α + S.cup (i + 1) β (coboundary α) +
            S.cup (i + 1) (coboundary β) α
        rw [S.coboundary_cup_succ]
        abel
      | add x y hx hy =>
        simp only [add_mul, map_add, LinearMap.add_apply]
        rw [hx, hy]
        abel
    rw [show (W.d (i + 1) i).hom w = (show W.X i from (show F₂[Σ₂] from w) * (1 + GroupRing.T))
      from W.d_apply i w]
    exact key w

/-- The products of the chain map of `S` are those of `S`. -/
lemma ofCupIStructure_toCupIStructure (S : CupIStructure X) :
    (ofCupIStructure S).toCupIStructure = S := by
  obtain ⟨cup, hdegree, hidentity⟩ := S
  simp only [toCupIStructure, CupIStructure.mk.injEq]
  funext i
  exact GroupRing.extend_one _ _

/-- Every cup-i product structure `∪_i` on `C^∨(X)` comes from exactly one chain map
`μ : W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` with `μ(e_i ⊗ α ⊗ β) = α ∪_i β`. -/
theorem toCupIStructure_bijective :
    Function.Bijective (toCupIStructure : WStructure X → CupIStructure X) :=
  ⟨fun _ _ h => ext_of_e fun i => congrArg (fun S : CupIStructure X => S.cup i) h,
    fun S => ⟨ofCupIStructure S, ofCupIStructure_toCupIStructure S⟩⟩

/-- The chain map `μ ∘ (φ ⊗ id)`, for an automorphism `φ` of `W`. -/
noncomputable def comp (μ : WStructure X) (φ : Aut W) : WStructure X where
  toFun i := (μ.toFun i).comp (φ.hom.f i).hom.toAddMonoidHom
  balanced i w α β := by
    -- `φ` is `F₂[Σ₂]`-linear
    change μ.toFun i ((φ.hom.f i).hom (GroupRing.T • w)) α β =
      μ.toFun i ((φ.hom.f i).hom w) β α
    rw [map_smul, μ.balanced]
  degree i p q w α β hα hβ := μ.degree i p q _ α β hα hβ
  map_d_zero w α β := μ.map_d_zero _ α β
  map_d_succ i w α β := by
    -- `φ` commutes with the differential of `W`
    have hφ : (φ.hom.f i).hom ((W.d (i + 1) i).hom w) =
        (W.d (i + 1) i).hom ((φ.hom.f (i + 1)).hom w) :=
      (congrArg (fun g : W.X (i + 1) ⟶ W.X i => g.hom w) (φ.hom.comm (i + 1) i)).symm
    change coboundary (μ.toFun (i + 1) ((φ.hom.f (i + 1)).hom w) α β) =
      μ.toFun i ((φ.hom.f i).hom ((W.d (i + 1) i).hom w)) α β + _ + _
    rw [hφ]
    exact μ.map_d_succ i _ α β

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
    (C.wStructure X).toFun i (W.e i) α β = C.cup X i α β :=
  congrArg (fun S : CupIStructure X => S.cup i α β)
    ((wStructureEquiv X).apply_symm_apply (C.toStructure X))

/-- Isomorphism of cup-i constructions (`s:statement`): `C` and `C'` are isomorphic in the
sense of `MainBridge.lean` (a choice `ε : ℕ → {0, 1}`) if and only if there is an
automorphism `φ` of `W` making the paper's diagram commute for every `X`:
`μ_X = μ'_X ∘ (φ ⊗ id)`, where `μ_X` and `μ'_X` are the chain maps of `C` and `C'`. The
same `φ` serves for all `X`: this is the paper's "a single automorphism `φ` of `W` that is a
cup-i isomorphism for every such `X`". -/
theorem isIsomorphic_iff_exists_aut (C C' : CupIConstruction) :
    C.IsIsomorphic C' ↔
      ∃ φ : Aut W, ∀ X : SemiSSet.{0}, C.wStructure X = (C'.wStructure X).comp φ := by
  classical
  constructor
  · -- the automorphism `e_i ↦ T^{ε_i} e_i`
    rintro ⟨ε, hε⟩
    refine ⟨W.twist fun i => if ε i then SymTwo.T else 1, fun X => WStructure.ext_of_e fun i => ?_⟩
    refine LinearMap.ext₂ fun α β => ?_
    rw [wStructure_e, WStructure.comp_toFun, W.twist_e]
    cases hi : ε i with
    | false =>
      -- `ε_i = 0`: `α ∪_i β = α ∪'_i β`
      have h := hε X i α β
      rw [hi] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [map_one, one_smul, wStructure_e, h]
    | true =>
      -- `ε_i = 1`: `α ∪_i β = β ∪'_i α`
      have h := hε X i β α
      rw [hi] at h
      simp only [↓reduceIte] at h ⊢
      change C.cup X i α β = (C'.wStructure X).toFun i (GroupRing.T • W.e i) α β
      rw [WStructure.balanced, wStructure_e, h]
  · -- every automorphism of `W` is `e_i ↦ ε_i e_i` with `ε_i ∈ {1, T}`
    rintro ⟨φ, hφ⟩
    obtain ⟨ε, rfl⟩ := W.twist_bijective.2 φ
    refine ⟨fun i => decide (ε i = SymTwo.T), fun X i α β => ?_⟩
    have key : ∀ α β : Cochain X,
        C.cup X i α β = (C'.wStructure X).toFun i (GroupRing.of (ε i) • W.e i) α β := by
      intro α β
      rw [← wStructure_e, hφ X, WStructure.comp_toFun, W.twist_e]
    rcases SymTwo.eq_one_or_eq_T (ε i) with h | h
    · -- `φ(e_i) = e_i`
      rw [ite_eq_right_of_eq_false _ _ (by simp [h, SymTwo.one_ne_T]), key α β, h, map_one,
        one_smul, wStructure_e]
    · -- `φ(e_i) = T e_i`
      rw [ite_eq_left_of_eq_true _ _ (by simp [h]), key β α, h]
      change C'.cup X i α β = (C'.wStructure X).toFun i (GroupRing.T • W.e i) β α
      rw [WStructure.balanced, wStructure_e]

end CupIConstruction

end LeanAxiomatic
