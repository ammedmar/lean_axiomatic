import LeanAxiomatic.MainBridge
import LeanAxiomatic.Main
import LeanAxiomatic.Chains
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Cup-i constructions and coefficient families (`ss:naturality`, `ss:axioms_revisited`)

A semi-simplicial cup-i construction `C` is determined by its values on the
standard semi-simplices `Δₛ[n]` (Yoneda), and there by the numbers
`⟨Δ_i[n]; V ⊗ W⟩ = (d_V[n]^∗ ∪_i d_W[n]^∗)([n])`, since the cochains of `Δₛ[n]`
are spanned by the indicator cochains of its simplices. This gives the
coefficient family `toFamily C : Family` of `LeanAxiomatic/Main.lean`.
Conversely a coefficient family `Δ` satisfying the cup-i identity defines a
construction `ofFamily Δ` by

`(α ∪_i β)(x) = ∑_{V, W} ⟨Δ_i[n]; V ⊗ W⟩ α(d_V x) β(d_W x)`

for an `n`-simplex `x`, natural because faces commute with maps. The two
assignments are inverse to each other.
-/

universe u

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-! ### From constructions to coefficient families -/

/-- The coefficient family of a construction: `⟨Δ_i[n]; V ⊗ W⟩` is the value of
`d_V[n]^∗ ∪_i d_W[n]^∗` on the top simplex `[n]` of `Δₛ[n]`; it is `0` if `V` or `W` is
the full set (then `d_V[n]` is not a simplex). -/
noncomputable def toFamily (C : CupIConstruction) : Family := fun i n p =>
  if h : p.1 ≠ Finset.univ ∧ p.2 ≠ Finset.univ then
    C.cup Δₛ[n] i (indicator (stdSimplex.deletedFace n p.1 (card_univ_sdiff_eq p.1 h.1)))
      (indicator (stdSimplex.deletedFace n p.2 (card_univ_sdiff_eq p.2 h.2))) n (stdSimplex.top n)
  else 0

/-- The coefficient family of a construction is a cup-i construction in coefficient form:
the degree condition and the cup-i identity on `Δₛ[n]`, evaluated on `[n]`, give
`graded` and `identity` (`ss:naturality`, `ss:axioms_revisited`). -/
theorem isCupIConstruction_toFamily (C : CupIConstruction) :
    IsCupIConstruction (toFamily C) := by
  sorry

/-! ### From coefficient families to constructions -/

variable {X : SemiSSet.{0}}

/-- The value `α(d_V x)` of a cochain on the face `d_V x`, and `0` if `V` is the full set. -/
def faceTerm (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) (V : Finset (Fin (n + 1))) : ZMod 2 :=
  if h : V ≠ Finset.univ then α (n - V.card) (deletedFace x V (card_univ_sdiff_eq V h)) else 0

lemma faceTerm_add (α β : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) (V : Finset (Fin (n + 1))) :
    faceTerm (α + β) x V = faceTerm α x V + faceTerm β x V := by
  unfold faceTerm
  split_ifs <;> simp

lemma faceTerm_smul (c : ZMod 2) (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ)
    (V : Finset (Fin (n + 1))) : faceTerm (c • α) x V = c * faceTerm α x V := by
  unfold faceTerm
  split_ifs <;> simp

/-- The products defined by a coefficient family `Δ` on the cochains of `X`:
`(α ∪_i β)(x) = ∑_{V, W} ⟨Δ_i[n]; V ⊗ W⟩ α(d_V x) β(d_W x)` for `x` an `n`-simplex. -/
def ofFamilyCup (Δ : Family) (X : SemiSSet.{0}) (i : ℕ) :
    Cochain X →ₗ[ZMod 2] Cochain X →ₗ[ZMod 2] Cochain X :=
  LinearMap.mk₂ (ZMod 2)
    (fun α β n x => ∑ p : DeletedVertices n × DeletedVertices n,
      Δ i n p * (faceTerm α x p.1 * faceTerm β x p.2))
    (fun α α' β => by
      funext n x
      simp [faceTerm_add, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c α β => by
      funext n x
      simp [faceTerm_smul, Finset.mul_sum, mul_assoc, mul_left_comm])
    (fun α β β' => by
      funext n x
      simp [faceTerm_add, mul_add, Finset.sum_add_distrib])
    (fun c α β => by
      funext n x
      simp [faceTerm_smul, Finset.mul_sum, mul_left_comm])

lemma ofFamilyCup_apply (Δ : Family) (i : ℕ) (α β : Cochain X) (n : ℕ) (x : X _⦋n⦌ₛ) :
    ofFamilyCup Δ X i α β n x =
      ∑ p : DeletedVertices n × DeletedVertices n,
        Δ i n p * (faceTerm α x p.1 * faceTerm β x p.2) :=
  rfl

/-- The products of a graded family have the right degrees. -/
lemma ofFamilyCup_degree {Δ : Family} (hΔ : IsCupIConstruction Δ) (i p q : ℕ)
    (α β : Cochain X) (hα : α.HasDegree p) (hβ : β.HasDegree q) (n : ℕ)
    (h : ofFamilyCup Δ X i α β n ≠ 0) : n + i = p + q := by
  sorry

/-- The products of a coefficient construction satisfy the cup-i identity: the
coefficient identity `∂Δ_i[n] + Δ_i ∂[n] = (1 + T) Δ_{i-1}[n]`, paired with `α ⊗ β`
and evaluated at `x`. -/
lemma ofFamilyCup_identity {Δ : Family} (hΔ : IsCupIConstruction Δ) (i : ℕ)
    (α β : Cochain X) :
    cupPrev (ofFamilyCup Δ X) i α β + cupPrev (ofFamilyCup Δ X) i β α =
      coboundary (ofFamilyCup Δ X i α β) + ofFamilyCup Δ X i (coboundary α) β +
        ofFamilyCup Δ X i α (coboundary β) := by
  sorry

/-- The products defined by a family are natural, since `d_V (f x) = f (d_V x)`. -/
lemma ofFamilyCup_natural (Δ : Family) {Y : SemiSSet.{0}} (f : X ⟶ Y) (i : ℕ)
    (α β : Cochain Y) :
    pullback f (ofFamilyCup Δ Y i α β) = ofFamilyCup Δ X i (pullback f α) (pullback f β) := by
  sorry

/-- The construction defined by a coefficient family satisfying the cup-i identity. -/
def ofFamily (Δ : Family) (hΔ : IsCupIConstruction Δ) : CupIConstruction where
  toStructure X :=
    { cup := ofFamilyCup Δ X
      degree := fun i p q α β hα hβ n h => ofFamilyCup_degree hΔ i p q α β hα hβ n h
      identity := fun i α β => ofFamilyCup_identity hΔ i α β }
  natural f i α β := ofFamilyCup_natural Δ f i α β

/-! ### The correspondence -/

/-- First sentence of `ss:naturality`: a semi-simplicial cup-i construction is
determined by its restriction to the standard semi-simplices. Two constructions with the
same cup-i product structures on every `Δₛ[n]` are equal: for an `n`-simplex `x` of `X`,
classified by `x̂ : Δₛ[n] ⟶ X` (Yoneda), naturality gives
`(α ∪_i β)(x) = (x̂^∗α ∪_i x̂^∗β)([n])`, and the right side is computed in `Δₛ[n]`. -/
theorem CupIConstruction.ext_of_eq_on_stdSimplex {C C' : CupIConstruction}
    (h : ∀ n, C.toStructure Δₛ[n] = C'.toStructure Δₛ[n]) : C = C' := by
  sorry

/-- `toFamily (ofFamily Δ) = Δ`: evaluating the formula for `ofFamily` on the indicator
cochains of `d_V[n]`, `d_W[n]` at `[n]` recovers `⟨Δ_i[n]; V ⊗ W⟩`. -/
theorem toFamily_ofFamily (Δ : Family) (hΔ : IsCupIConstruction Δ) :
    toFamily (ofFamily Δ hΔ) = Δ := by
  sorry

/-- On `Δₛ[n]`, a construction agrees with the one defined by its coefficient family: the
cochains of `Δₛ[n]` are spanned by the indicator cochains `d_V[n]^∗` (finite dimensionality),
both sides are bilinear, and they agree on indicator cochains by naturality along the
maps `Δₛ[m] ⟶ Δₛ[n]` classifying the simplices of `Δₛ[n]`. -/
theorem ofFamily_toFamily_stdSimplex (C : CupIConstruction) (n : ℕ) :
    (ofFamily (toFamily C) (isCupIConstruction_toFamily C)).toStructure Δₛ[n] =
      C.toStructure Δₛ[n] := by
  sorry

/-- `ofFamily (toFamily C) = C` (`ss:naturality`), from the two previous results. -/
theorem ofFamily_toFamily (C : CupIConstruction) :
    ofFamily (toFamily C) (isCupIConstruction_toFamily C) = C :=
  CupIConstruction.ext_of_eq_on_stdSimplex (ofFamily_toFamily_stdSimplex C)

/-- Constructions with the same coefficient family are equal. -/
theorem toFamily_injective : Function.Injective toFamily := by
  intro C C' h
  rw [← ofFamily_toFamily C, ← ofFamily_toFamily C']
  congr 1

end LeanAxiomatic
