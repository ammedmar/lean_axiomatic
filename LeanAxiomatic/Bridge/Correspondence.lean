/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.MainBridge
import LeanAxiomatic.Main
import LeanAxiomatic.Chains
import LeanAxiomatic.CanonicalIdentity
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

/-- The basis cochain `d_U[n]^∗` of `Δₛ[n]` attached to a set `U` of deleted vertices
(`0` for the full set, which is not a face). -/
noncomputable def stdSimplex.basisCochain (n : ℕ) (U : Finset (Fin (n + 1))) : Cochain Δₛ[n] :=
  if h : U ≠ Finset.univ then
    indicator (stdSimplex.deletedFace n U (card_univ_sdiff_eq U h))
  else 0

/-- The coefficient family of a construction: `⟨Δ_i[n]; V ⊗ W⟩` is the value of
`d_V[n]^∗ ∪_i d_W[n]^∗` on the top simplex `[n]` of `Δₛ[n]`; it is `0` if `V` or `W` is
the full set (then `d_V[n]` is not a simplex). -/
noncomputable def toFamily (C : CupIConstruction) : Family := fun i n p =>
  C.cup Δₛ[n] i (stdSimplex.basisCochain n p.1) (stdSimplex.basisCochain n p.2) n
    (stdSimplex.top n)

/-! ### From coefficient families to constructions -/

variable {X : SemiSSet.{0}}

/-- The value `α(d_V x)` of a cochain on the face `d_V x`, and `0` if `V` is the full set. -/
def faceTerm (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) (V : Finset (Fin (n + 1))) : ZMod 2 :=
  if h : V ≠ Finset.univ then α (n - V.card) (deletedFace x V (card_univ_sdiff_eq V h)) else 0

lemma faceTerm_univ (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) : faceTerm α x Finset.univ = 0 :=
  dite_eq_right (fun h => h rfl)

/-- `faceTerm α x V = α(d_V x)` for `V` not the full set, with the dimension of `d_V x`
given by any proof that `|{0,…,n} ∖ V| = m + 1`. -/
lemma faceTerm_of_ne (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) {V : Finset (Fin (n + 1))}
    (hV : V ≠ Finset.univ) {m : ℕ} (hm : n - V.card = m) (h : (Finset.univ \ V).card = m + 1) :
    faceTerm α x V = α m (deletedFace x V h) := by
  subst hm
  unfold faceTerm
  rw [dite_eq_left hV]

lemma faceTerm_add (α β : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) (V : Finset (Fin (n + 1))) :
    faceTerm (α + β) x V = faceTerm α x V + faceTerm β x V := by
  unfold faceTerm
  split_ifs <;> simp

lemma faceTerm_smul (c : ZMod 2) (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ)
    (V : Finset (Fin (n + 1))) : faceTerm (c • α) x V = c * faceTerm α x V := by
  unfold faceTerm
  split_ifs <;> simp

/-- A non-zero `faceTerm α x V` for `α` of degree `p` forces `V ≠ {0,…,n}` and `n - |V| = p`. -/
lemma faceTerm_ne_zero {α : Cochain X} {p : ℕ} (hα : α.HasDegree p) {n : ℕ} {x : X _⦋n⦌ₛ}
    {V : Finset (Fin (n + 1))} (h : faceTerm α x V ≠ 0) : V ≠ Finset.univ ∧ n - V.card = p := by
  unfold faceTerm at h
  split_ifs at h with hV
  · refine ⟨hV, ?_⟩
    by_contra hne
    exact h (by rw [hα _ hne]; rfl)
  · exact absurd rfl h

/-- `faceTerm` commutes with pullback: `(f^∗α)(d_V x) = α(d_V (f x))`. -/
lemma faceTerm_pullback {Y : SemiSSet.{0}} (f : X ⟶ Y) (α : Cochain Y) {n : ℕ} (x : X _⦋n⦌ₛ)
    (V : Finset (Fin (n + 1))) : faceTerm (pullback f α) x V = faceTerm α (f.app _ x) V := by
  unfold faceTerm
  split_ifs
  · rw [pullback_apply, deletedFace_naturality]
  · rfl

/-! ### Faces of faces, in terms of deleted vertices -/

/-- `P(δ_j)` sends the full set to the full set. -/
lemma coface_univ {n : ℕ} (j : Fin (n + 2)) : coface j Finset.univ = Finset.univ := by
  ext x
  simp only [mem_coface, Finset.mem_univ, iff_true]
  by_cases hx : x = j
  · exact Or.inl hx
  · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hx
    exact Or.inr ⟨u, trivial, rfl⟩

/-- `P(δ_j)(V)` is the full set only if `V` is. -/
lemma coface_ne_univ {n : ℕ} (j : Fin (n + 2)) {V : Finset (Fin (n + 1))} (hV : V ≠ Finset.univ) :
    coface j V ≠ Finset.univ := by
  intro h
  have h1 := card_coface j V
  rw [h, Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- `d_V (d_j x) = d_{P(δ_j)(V)} x`: the face `d_V` of the facet `d_j x` deletes, in `x`, the
vertex `j` and the vertices `δ_j(V)` (`sec/reformulation.tex`, the definition of
`P(δ_j)`). -/
lemma deletedFace_δ {m n : ℕ} (x : X _⦋n + 1⦌ₛ) (j : Fin (n + 2)) (V : Finset (Fin (n + 1)))
    (h : (Finset.univ \ V).card = m + 1) (h' : (Finset.univ \ coface j V).card = m + 1) :
    deletedFace (X.δ j x) V h = deletedFace x (coface j V) h' := by
  -- the composite of the embeddings with images `{0,…,n} ∖ V` and `{0,…,n+1} ∖ {j}` has image
  -- `{0,…,n+1} ∖ P(δ_j)(V)`
  have hcomp : SemiSimplexCategory.homOfFinset (Finset.univ \ V) h ≫ SemiSimplexCategory.δ j =
      SemiSimplexCategory.homOfFinset (Finset.univ \ coface j V) h' := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_comp, SemiSimplexCategory.homEquiv_δ,
      SemiSimplexCategory.homEquiv_homOfFinset, SemiSimplexCategory.homEquiv_homOfFinset]
    apply Finset.orderEmbOfFin_unique'
    intro i
    rw [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    rw [mem_coface] at hmem
    rcases hmem with heq | ⟨u, hu, heq⟩
    · exact Fin.succAbove_ne j _ heq
    · rw [Fin.succAbove_right_inj] at heq
      rw [heq] at hu
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ h i)).2 hu
  change X.map (SemiSimplexCategory.homOfFinset (Finset.univ \ V) h).op
      (X.map (SemiSimplexCategory.δ j).op x) = X.map (SemiSimplexCategory.homOfFinset _ h').op x
  rw [← hcomp, op_comp, X.map_comp]
  rfl

/-- `faceTerm` on a facet: `α(d_V (d_j x)) = α(d_{P(δ_j)(V)} x)`. -/
lemma faceTerm_δ (α : Cochain X) {n : ℕ} (x : X _⦋n + 1⦌ₛ) (j : Fin (n + 2))
    (V : Finset (Fin (n + 1))) : faceTerm α (X.δ j x) V = faceTerm α x (coface j V) := by
  by_cases hV : V = Finset.univ
  · rw [hV, coface_univ, faceTerm_univ, faceTerm_univ]
  · have hcard := card_coface j V
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rw [faceTerm_of_ne α (X.δ j x) hV (m := n - V.card) rfl (card_univ_sdiff_eq V hV),
      faceTerm_of_ne α x (coface_ne_univ j hV) (m := n - V.card) (by omega)
        (card_univ_sdiff_eq (coface j V) (coface_ne_univ j hV) |>.trans (by omega)),
      deletedFace_δ]

/-- The retained vertices of `d_V x` enumerate `{0,…,n} ∖ V`. -/
lemma map_univ_retainedVertex {m n : ℕ} (V : Finset (Fin (n + 1)))
    (h : (Finset.univ \ V).card = m + 1) :
    (Finset.univ : Finset (Fin (m + 1))).map ((Finset.univ \ V).orderEmbOfFin h).toEmbedding =
      Finset.univ \ V := by
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem _ h i
  · intro hv
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ h] at hv
    exact hv

/-- `faceTerm` of a coboundary: `(δα)(d_V x) = ∑_{v ∉ V} α(d_{V ∪ {v}} x)` when `d_V x` has
positive dimension (`|V| < n`), and `0` otherwise (the ordinary boundary vanishes in
degree `0`, as in `subsetBoundary`). -/
lemma faceTerm_coboundary (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ) (V : Finset (Fin (n + 1))) :
    faceTerm (coboundary α) x V =
      if V.card < n then ∑ v ∈ Finset.univ \ V, faceTerm α x (insert v V) else 0 := by
  by_cases hV : V = Finset.univ
  · subst hV
    rw [faceTerm_univ, ite_eq_right (by rw [Finset.card_univ, Fintype.card_fin]; omega)]
  · have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    by_cases hVn : V.card < n
    · -- `d_V x` has dimension `m + 1` with `m + 1 = n - |V|`
      obtain ⟨m, hm⟩ : ∃ m, n - V.card = m + 1 := ⟨n - V.card - 1, by omega⟩
      have h : (Finset.univ \ V).card = m + 2 := by rw [card_univ_sdiff_eq V hV, hm]
      rw [ite_eq_left hVn, faceTerm_of_ne _ x hV hm h, coboundary_apply_succ]
      -- the faces `d_j (d_V x)` are the `d_{V ∪ {v}} x` for `v ∉ V`
      rw [← map_univ_retainedVertex V h, Finset.sum_map]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [δ_deletedFace, RelEmbedding.coe_toEmbedding]
      change α m (deletedFace x (insert (retainedVertex V h j) V) _) =
        faceTerm α x (insert (retainedVertex V h j) V)
      have hne : insert (retainedVertex V h j) V ≠ Finset.univ := by
        intro heq
        have := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem (retainedVertex_notMem V h j), Finset.card_univ,
          Fintype.card_fin] at this
        omega
      rw [faceTerm_of_ne α x hne (m := m) (by
          rw [Finset.card_insert_of_notMem (retainedVertex_notMem V h j)]; omega)
        (card_univ_sdiff_insert V h j)]
    · -- `d_V x` is a vertex, on which the coboundary vanishes
      rw [ite_eq_right hVn, faceTerm_of_ne _ x hV (m := 0) (by omega) (by
        rw [card_univ_sdiff_eq V hV]; omega)]
      rfl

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

/-! ### The products in terms of coefficients

The three terms `∂(α ∪_i β)`, `(∂α) ∪_i β`, `α ∪_i (∂β)` of the cup-i identity for the
products of a family `Δ`, evaluated at `x`, are the pairings of `α ⊗ β` with
`Δ_i ∂[n]`, and with the two halves of `∂ Δ_i[n]`. -/

/-- Pairing with a pushforward: `∑_b (f_∗ ζ)(b) g(b) = ∑_a ζ(a) g(f a)`. -/
lemma sum_pushforward_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (ζ : ι → ZMod 2) (g : κ → ZMod 2) :
    ∑ b, pushforward f ζ b * g b = ∑ a, ζ a * g (f a) := by
  simp only [pushforward, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun a => ζ a * g (f a))]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a ha => ?_))
  rw [(Finset.mem_filter.mp ha).2]

/-- `∂(α ∪_i β)` at an `(n+1)`-simplex `x` is the pairing of `α ⊗ β` with
`Δ_i ∂[n+1] = ∑_j P(δ_j)^{⊗2} Δ_i[n]`: each facet `d_j x` contributes
`∑_q Δ_i[n](q) α(d_{q₁} d_j x) β(d_{q₂} d_j x)`, and `d_V d_j = d_{P(δ_j)(V)}`. -/
lemma coboundary_ofFamilyCup (Δ : Family) (i : ℕ) (α β : Cochain X) {n : ℕ}
    (x : X _⦋n + 1⦌ₛ) :
    coboundary (ofFamilyCup Δ X i α β) (n + 1) x =
      ∑ p : DeletedVertices (n + 1) × DeletedVertices (n + 1),
        faceSum (Δ i n) p * (faceTerm α x p.1 * faceTerm β x p.2) := by
  rw [coboundary_apply_succ]
  simp only [ofFamilyCup_apply, faceTerm_δ]
  have hj : ∀ j : Fin (n + 2), ∑ q : DeletedVertices n × DeletedVertices n,
      Δ i n q * (faceTerm α x (coface j q.1) * faceTerm β x (coface j q.2)) =
        ∑ p, cofacePush j (Δ i n) p * (faceTerm α x p.1 * faceTerm β x p.2) := fun j =>
    (sum_pushforward_mul (fun q : DeletedVertices n × DeletedVertices n =>
      (coface j q.1, coface j q.2)) (Δ i n) (fun p => faceTerm α x p.1 * faceTerm β x p.2)).symm
  simp only [hj, faceSum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The one-variable form of the next two lemmas: pairing a coefficient function `g` with
`(∂α)(d_V x) = ∑_{v ∉ V} α(d_{V ∪ {v}} x)` and reindexing by `V' = V ∪ {v}` gives the
pairing of `α` with `V' ↦ ∑_{v ∈ V'} g(V' ∖ v)`, over the `V'` of positive degree. -/
lemma sum_mul_faceTerm_coboundary {n : ℕ} (g : Finset (Fin (n + 1)) → ZMod 2) (α : Cochain X)
    (x : X _⦋n⦌ₛ) :
    ∑ V, g V * faceTerm (coboundary α) x V =
      ∑ V', (if V'.card ≤ n then ∑ v ∈ V', g (V'.erase v) else 0) * faceTerm α x V' := by
  simp only [faceTerm_coboundary, mul_ite, mul_zero, Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  -- both sides are sums over pairs `(V, v)`, with `v ∉ V` on the left and `v ∈ V'` on the right
  rw [← Finset.sum_finset_product' ((Finset.univ.filter (fun V : Finset (Fin (n + 1)) =>
      V.card < n)) ×ˢ Finset.univ |>.filter (fun p => p.2 ∈ Finset.univ \ p.1)) _ _
      (fun p => by simp),
    ← Finset.sum_finset_product' ((Finset.univ.filter (fun V : Finset (Fin (n + 1)) =>
      V.card ≤ n)) ×ˢ Finset.univ |>.filter (fun p => p.2 ∈ p.1)) _ _ (fun p => by simp)]
  refine Finset.sum_nbij' (fun p => (insert p.2 p.1, p.2)) (fun p => (p.1.erase p.2, p.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      Finset.mem_sdiff] at hp ⊢
    obtain ⟨hlt, hnot⟩ := hp
    rw [Finset.card_insert_of_notMem hnot]
    exact ⟨by omega, Finset.mem_insert_self _ _⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      Finset.mem_sdiff] at hp ⊢
    obtain ⟨hle, hmem⟩ := hp
    rw [Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.mpr ⟨p.2, hmem⟩
    exact ⟨by omega, Finset.notMem_erase _ _⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_sdiff] at hp
    exact Prod.ext (Finset.erase_insert hp.2) rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact Prod.ext (Finset.insert_erase hp.2) rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_sdiff] at hp
    rw [Finset.erase_insert hp.2]

/-- `(∂α) ∪_i β` at `x` is the pairing of `α ⊗ β` with the first half
`∑_{V} ∑_{v ∈ V} Δ_i[n](V∖v, W)` of `∂ Δ_i[n]`. -/
lemma ofFamilyCup_coboundary_left (Δ : Family) (i : ℕ) (α β : Cochain X) {n : ℕ}
    (x : X _⦋n⦌ₛ) :
    ofFamilyCup Δ X i (coboundary α) β n x =
      ∑ p : DeletedVertices n × DeletedVertices n,
        (if p.1.card ≤ n then ∑ v ∈ p.1, Δ i n (p.1.erase v, p.2) else 0) *
          (faceTerm α x p.1 * faceTerm β x p.2) := by
  rw [ofFamilyCup_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  have h := sum_mul_faceTerm_coboundary (fun V => Δ i n (V, W)) α x
  calc ∑ V, Δ i n (V, W) * (faceTerm (coboundary α) x V * faceTerm β x W)
      = (∑ V, Δ i n (V, W) * faceTerm (coboundary α) x V) * faceTerm β x W := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
    _ = (∑ V', (if V'.card ≤ n then ∑ v ∈ V', Δ i n (V'.erase v, W) else 0) *
          faceTerm α x V') * faceTerm β x W := by rw [h]
    _ = _ := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]

/-- `α ∪_i (∂β)` at `x` is the pairing of `α ⊗ β` with the second half
`∑_{W} ∑_{w ∈ W} Δ_i[n](V, W∖w)` of `∂ Δ_i[n]`. -/
lemma ofFamilyCup_coboundary_right (Δ : Family) (i : ℕ) (α β : Cochain X) {n : ℕ}
    (x : X _⦋n⦌ₛ) :
    ofFamilyCup Δ X i α (coboundary β) n x =
      ∑ p : DeletedVertices n × DeletedVertices n,
        (if p.2.card ≤ n then ∑ w ∈ p.2, Δ i n (p.1, p.2.erase w) else 0) *
          (faceTerm α x p.1 * faceTerm β x p.2) := by
  rw [ofFamilyCup_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun V _ => ?_)
  have h := sum_mul_faceTerm_coboundary (fun W => Δ i n (V, W)) β x
  calc ∑ W, Δ i n (V, W) * (faceTerm α x V * faceTerm (coboundary β) x W)
      = faceTerm α x V * ∑ W, Δ i n (V, W) * faceTerm (coboundary β) x W := by
        rw [Finset.mul_sum]
        simp only [mul_left_comm]
    _ = faceTerm α x V * ∑ W', (if W'.card ≤ n then ∑ w ∈ W', Δ i n (V, W'.erase w) else 0) *
          faceTerm β x W' := by rw [h]
    _ = _ := by
        rw [Finset.mul_sum]
        simp only [mul_left_comm]

/-- The right side of the cup-i identity for the products of a family, at `x`, is the
pairing of `α ⊗ β` with `∂ Δ_i[n] + Δ_i ∂[n]`. -/
lemma ofFamilyCup_identity_formula (Δ : Family) (i : ℕ) (α β : Cochain X) {n : ℕ}
    (x : X _⦋n⦌ₛ) :
    coboundary (ofFamilyCup Δ X i α β) n x + ofFamilyCup Δ X i (coboundary α) β n x +
        ofFamilyCup Δ X i α (coboundary β) n x =
      ∑ p : DeletedVertices n × DeletedVertices n,
        (tensorBoundary (Δ i n) + Family.onBoundary Δ i n) p *
          (faceTerm α x p.1 * faceTerm β x p.2) := by
  have htb : ∀ p : DeletedVertices n × DeletedVertices n, tensorBoundary (Δ i n) p =
      (if p.1.card ≤ n then ∑ v ∈ p.1, Δ i n (p.1.erase v, p.2) else 0) +
        (if p.2.card ≤ n then ∑ w ∈ p.2, Δ i n (p.1, p.2.erase w) else 0) := fun p =>
    tensorBoundary_apply (Δ i n) p.1 p.2
  rw [ofFamilyCup_coboundary_left, ofFamilyCup_coboundary_right]
  simp only [Pi.add_apply, htb, add_mul, Finset.sum_add_distrib]
  cases n with
  | zero =>
    -- `∂` vanishes in degree `0`, and so does `Δ_i ∂[0]`
    rw [coboundary_apply_zero, Pi.zero_apply]
    simp [Family.onBoundary]
  | succ n =>
    rw [coboundary_ofFamilyCup, Family.onBoundary, add_assoc, add_comm]

/-- The left side of the cup-i identity for the products of a family, at `x`, is the
pairing of `α ⊗ β` with `(1 + T) Δ_{i-1}[n]`. -/
lemma ofFamilyCup_prev_formula (Δ : Family) (i : ℕ) (α β : Cochain X) {n : ℕ}
    (x : X _⦋n⦌ₛ) :
    cupPrev (ofFamilyCup Δ X) i α β n x + cupPrev (ofFamilyCup Δ X) i β α n x =
      ∑ p : DeletedVertices n × DeletedVertices n,
        symmetrize (Family.prev Δ i n) p * (faceTerm α x p.1 * faceTerm β x p.2) := by
  cases i with
  | zero => simp [cupPrev, Family.prev, symmetrize_zero]
  | succ i =>
    simp only [cupPrev, Family.prev, ofFamilyCup_apply, symmetrize, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    congr 1
    -- the transposed term is the same sum with the roles of the factors exchanged
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => ?_)
    change Δ i n p * (faceTerm β x p.1 * faceTerm α x p.2) =
      Δ i n (p.1, p.2) * (faceTerm α x p.2 * faceTerm β x p.1)
    rw [Prod.mk.eta, mul_comm (faceTerm β x p.1)]

/-! ### The products of a coefficient construction -/

/-- The products of a graded family have the right degrees. -/
lemma ofFamilyCup_degree {Δ : Family} (hΔ : IsCupIConstruction Δ) (i p q : ℕ)
    (α β : Cochain X) (hα : α.HasDegree p) (hβ : β.HasDegree q) (n : ℕ)
    (h : ofFamilyCup Δ X i α β n ≠ 0) : n + i = p + q := by
  -- some summand `Δ_i[n](V, W) α(d_V x) β(d_W x)` is non-zero
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [ofFamilyCup_apply] at hx
  obtain ⟨⟨V, W⟩, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  dsimp only at hne
  have hΔne : Δ i n (V, W) ≠ 0 := left_ne_zero_of_mul hne
  obtain ⟨hV, hp⟩ := faceTerm_ne_zero hα (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
  obtain ⟨hW, hq⟩ := faceTerm_ne_zero hβ (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
  have hgr := hΔ.graded i n V W hΔne
  -- `|V| + |W| + i = n`, `p = n - |V|`, `q = n - |W|`
  have hVn := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV)
  have hWn := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hW)
  rw [Finset.card_univ, Fintype.card_fin] at hVn hWn
  omega

/-- The products of a coefficient construction satisfy the cup-i identity: the
coefficient identity `∂Δ_i[n] + Δ_i ∂[n] = (1 + T) Δ_{i-1}[n]`, paired with `α ⊗ β`
and evaluated at `x`. -/
lemma ofFamilyCup_identity {Δ : Family} (hΔ : IsCupIConstruction Δ) (i : ℕ)
    (α β : Cochain X) :
    cupPrev (ofFamilyCup Δ X) i α β + cupPrev (ofFamilyCup Δ X) i β α =
      coboundary (ofFamilyCup Δ X i α β) + ofFamilyCup Δ X i (coboundary α) β +
        ofFamilyCup Δ X i α (coboundary β) := by
  funext n x
  simp only [Pi.add_apply]
  rw [ofFamilyCup_prev_formula, ofFamilyCup_identity_formula, hΔ.identity i n]

/-- The products defined by a family are natural, since `d_V (f x) = f (d_V x)`. -/
lemma ofFamilyCup_natural (Δ : Family) {Y : SemiSSet.{0}} (f : X ⟶ Y) (i : ℕ)
    (α β : Cochain Y) :
    pullback f (ofFamilyCup Δ Y i α β) = ofFamilyCup Δ X i (pullback f α) (pullback f β) := by
  funext n x
  simp only [pullback_apply, ofFamilyCup_apply, faceTerm_pullback]

/-- The construction defined by a coefficient family satisfying the cup-i identity. -/
def ofFamily (Δ : Family) (hΔ : IsCupIConstruction Δ) : CupIConstruction where
  toStructure X :=
    { cup := ofFamilyCup Δ X
      degree := fun i p q α β hα hβ n h => ofFamilyCup_degree hΔ i p q α β hα hβ n h
      identity := fun i α β => ofFamilyCup_identity hΔ i α β }
  natural f i α β := ofFamilyCup_natural Δ f i α β

/-! ### Cochains of the standard semi-simplices

The cochains of `Δₛ[n]` are spanned by the basis cochains `d_U[n]^∗` (finite
dimensionality, `FORMALIZATION_PLAN.md`, D2), with coefficients given by `faceTerm`. -/

open Classical in
/-- `d_U[n]^∗` evaluated on a `k`-simplex `z`, when `d_U[n]` also has dimension `k`. -/
lemma indicator_deletedFace_apply {m k n : ℕ} (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) (h' : (Finset.univ \ U).card = k + 1)
    (z : Δₛ[n] _⦋k⦌ₛ) :
    indicator (stdSimplex.deletedFace n U h) k z =
      if z = stdSimplex.deletedFace n U h' then 1 else 0 := by
  obtain rfl : m = k := by omega
  rw [indicator_apply]

/-- A face `d_U [n]` has `U` different from the full set. -/
lemma ne_univ_of_card_sdiff {m n : ℕ} {U : Finset (Fin (n + 1))}
    (h : (Finset.univ \ U).card = m + 1) : U ≠ Finset.univ := by
  rintro rfl
  simp at h

open Classical in
/-- The coefficients of the basis cochains: `(d_V[n]^∗)(d_U[n]) = [U = V]`. -/
lemma faceTerm_basisCochain (n : ℕ) (V U : Finset (Fin (n + 1))) :
    faceTerm (stdSimplex.basisCochain n V) (stdSimplex.top n) U =
      if U = V ∧ V ≠ Finset.univ then 1 else 0 := by
  by_cases hV : V = Finset.univ
  · -- the basis cochain of the full set is `0`
    subst hV
    have h0 : stdSimplex.basisCochain n Finset.univ = 0 := dite_eq_right (fun h => h rfl)
    rw [h0, ite_eq_right (fun h => h.2 rfl)]
    unfold faceTerm
    split_ifs <;> rfl
  · by_cases hU : U = Finset.univ
    · subst hU
      rw [faceTerm_univ, ite_eq_right (fun h => hV h.1.symm)]
    · rw [faceTerm_of_ne _ _ hU rfl (card_univ_sdiff_eq U hU)]
      unfold stdSimplex.basisCochain
      rw [dite_eq_left hV]
      by_cases hUV : U = V
      · -- `d_U[n]^∗` is `1` on `d_U[n]`
        subst hUV
        rw [ite_eq_left ⟨rfl, hV⟩, indicator_deletedFace_apply U _ (card_univ_sdiff_eq U hU)]
        exact ite_eq_left rfl
      · rw [ite_eq_right (fun h => hUV h.1)]
        by_cases hdim : n - V.card = n - U.card
        · -- same dimension: `d_U[n] ≠ d_V[n]`
          have hV' : (Finset.univ \ V).card = n - U.card + 1 := by
            rw [card_univ_sdiff_eq V hV, hdim]
          rw [indicator_deletedFace_apply V (card_univ_sdiff_eq V hV) hV']
          refine ite_eq_right (fun heq => hUV ?_)
          have heq' : stdSimplex.deletedFace n U (card_univ_sdiff_eq U hU) =
            stdSimplex.deletedFace n V hV' := heq
          exact stdSimplex.deletedFace_injective n (card_univ_sdiff_eq U hU) hV' heq'
        · -- different dimensions: `d_V[n]^∗` vanishes in the dimension of `d_U[n]`
          rw [indicator_hasDegree _ _ (Ne.symm hdim)]
          rfl

/-- Every cochain of `Δₛ[n]` is the sum of the basis cochains weighted by its values:
`γ = ∑_U γ(d_U[n]) d_U[n]^∗`. -/
lemma cochain_eq_sum_basisCochain {n : ℕ} (γ : Cochain Δₛ[n]) :
    γ = ∑ U, faceTerm γ (stdSimplex.top n) U • stdSimplex.basisCochain n U := by
  funext k z
  obtain ⟨U₀, h₀, hz⟩ := stdSimplex.exists_eq_deletedFace z
  have hU₀ := ne_univ_of_card_sdiff h₀
  have hdim₀ : n - U₀.card = k := by
    have := card_univ_sdiff_eq U₀ hU₀
    omega
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single U₀]
  · -- the summand of `U₀`: the coefficient is `γ(z)` and the basis cochain is `1` on `z`
    have hz' : deletedFace (stdSimplex.top n) U₀ h₀ = z := hz
    rw [faceTerm_of_ne _ _ hU₀ hdim₀ h₀, hz']
    unfold stdSimplex.basisCochain
    rw [dite_eq_left hU₀, indicator_deletedFace_apply U₀ (card_univ_sdiff_eq U₀ hU₀) h₀,
      ite_eq_left hz.symm, mul_one]
  · -- the other basis cochains vanish on `z`
    intro U _ hU
    unfold stdSimplex.basisCochain
    split_ifs with hUne
    · by_cases hdim : n - U.card = k
      · have hU' : (Finset.univ \ U).card = k + 1 := by rw [card_univ_sdiff_eq U hUne, hdim]
        rw [indicator_deletedFace_apply U (card_univ_sdiff_eq U hUne) hU', ite_eq_right, mul_zero]
        intro heq
        rw [← hz] at heq
        exact hU (stdSimplex.deletedFace_injective n hU' h₀ heq.symm)
      · rw [indicator_hasDegree _ _ (Ne.symm hdim), Pi.zero_apply, mul_zero]
    · rw [Pi.zero_apply, Pi.zero_apply, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ U₀) h

/-- The map classifying `x` sends the face `d_U [n]` to `d_U x`. -/
lemma yonedaEquiv_symm_app_deletedFace {X : SemiSSet.{0}} {m n : ℕ} (x : X _⦋n⦌ₛ)
    (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1) :
    (SemiSSet.yonedaEquiv.symm x).app _ (stdSimplex.deletedFace n U h) = deletedFace x U h := by
  rw [stdSimplex.deletedFace_eq, yonedaEquiv_symm_app]
  rfl

/-- The coefficients of the pullback of `α` along the map classifying `x` are the values
of `α` on the faces of `x`. -/
lemma faceTerm_pullback_yonedaEquiv_symm (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ)
    (U : Finset (Fin (n + 1))) :
    faceTerm (pullback (SemiSSet.yonedaEquiv.symm x) α) (stdSimplex.top n) U = faceTerm α x U := by
  rw [faceTerm_pullback, yonedaEquiv_symm_app_top]

/-- Pairing a coefficient function with the basis cochains of `d_V[n]` and `d_W[n]` at the
top simplex picks out its value at `(V, W)`. -/
lemma sum_mul_faceTerm_basisCochain {n : ℕ}
    (c : DeletedVertices n × DeletedVertices n → ZMod 2)
    {V W : Finset (Fin (n + 1))} (hV : V ≠ Finset.univ) (hW : W ≠ Finset.univ) :
    ∑ p, c p * (faceTerm (stdSimplex.basisCochain n V) (stdSimplex.top n) p.1 *
      faceTerm (stdSimplex.basisCochain n W) (stdSimplex.top n) p.2) = c (V, W) := by
  rw [Finset.sum_eq_single (V, W)]
  · simp [faceTerm_basisCochain, hV, hW]
  · intro p _ hp
    rw [faceTerm_basisCochain, faceTerm_basisCochain]
    by_cases h1 : p.1 = V
    · have h2 : p.2 ≠ W := fun h2 => hp (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The correspondence -/

/-- A cup-i product structure is determined by its products. -/
lemma CupIStructure.ext' {X : SemiSSet.{0}} {s t : CupIStructure X} (h : s.cup = t.cup) :
    s = t := by
  cases s
  cases t
  cases h
  rfl

/-- The products of a construction are those defined by its coefficient family
(`ss:naturality`): for an `n`-simplex `x` of `X` with classifying map `x̂ : Δₛ[n] ⟶ X`,
naturality gives `(α ∪_i β)(x) = (x̂^∗α ∪_i x̂^∗β)([n])`; expanding `x̂^∗α` and `x̂^∗β` in the
basis cochains of `Δₛ[n]`, with coefficients `α(d_U x)` and `β(d_{U'} x)`, and using
bilinearity gives `∑_{U, U'} ⟨Δ_i[n]; U ⊗ U'⟩ α(d_U x) β(d_{U'} x)`. -/
theorem cup_eq_ofFamilyCup (C : CupIConstruction) (X : SemiSSet.{0}) (i : ℕ) :
    C.cup X i = ofFamilyCup (toFamily C) X i := by
  refine LinearMap.ext₂ (fun α β => ?_)
  funext n x
  -- pointwise Yoneda: compute at the top simplex of `Δₛ[n]`
  have h₁ : C.cup X i α β n x = pullback (SemiSSet.yonedaEquiv.symm x) (C.cup X i α β) n
      (stdSimplex.top n) := by
    rw [pullback_apply, yonedaEquiv_symm_app_top]
  rw [h₁, C.natural, cochain_eq_sum_basisCochain (pullback (SemiSSet.yonedaEquiv.symm x) α),
    cochain_eq_sum_basisCochain (pullback (SemiSSet.yonedaEquiv.symm x) β)]
  simp only [faceTerm_pullback_yonedaEquiv_symm]
  -- bilinearity
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [ofFamilyCup_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun U _ => Finset.sum_congr rfl (fun U' _ => ?_))
  change faceTerm β x U' * (faceTerm α x U * C.cup Δₛ[n] i (stdSimplex.basisCochain n U)
    (stdSimplex.basisCochain n U') n (stdSimplex.top n)) =
      toFamily C i n (U, U') * (faceTerm α x U * faceTerm β x U')
  rw [← mul_assoc, mul_comm (faceTerm β x U' * faceTerm α x U),
    mul_comm (faceTerm β x U') (faceTerm α x U)]
  rfl

/-- The coefficient family of a construction is a cup-i construction in coefficient form:
the degree condition and the cup-i identity on `Δₛ[n]`, evaluated on `[n]`, give
`graded` and `identity` (`ss:naturality`, `ss:axioms_revisited`). -/
theorem isCupIConstruction_toFamily (C : CupIConstruction) :
    IsCupIConstruction (toFamily C) := by
  -- the basis cochain of the full set is `0`, so the family vanishes there
  have hzero : ∀ i n (V W : Finset (Fin (n + 1))), V = Finset.univ ∨ W = Finset.univ →
      toFamily C i n (V, W) = 0 := by
    intro i n V W h
    unfold toFamily
    have h0 : stdSimplex.basisCochain n Finset.univ = 0 := dite_eq_right (fun h => h rfl)
    rcases h with rfl | rfl
    · rw [h0, map_zero]
      rfl
    · rw [h0, map_zero]
      rfl
  constructor
  · -- grading: `d_V[n]^∗` has degree `n - |V|`, and `∪_i` has degree `i`
    intro i n V W h
    have hV : V ≠ Finset.univ := fun hV => h (hzero i n V W (Or.inl hV))
    have hW : W ≠ Finset.univ := fun hW => h (hzero i n V W (Or.inr hW))
    have hdeg := (C.toStructure Δₛ[n]).degree i (n - V.card) (n - W.card)
      (stdSimplex.basisCochain n V) (stdSimplex.basisCochain n W)
      (by unfold stdSimplex.basisCochain; rw [dite_eq_left hV]; exact indicator_hasDegree _)
      (by unfold stdSimplex.basisCochain; rw [dite_eq_left hW]; exact indicator_hasDegree _)
      n (fun h0 => h (by unfold toFamily; rw [h0]; rfl))
    have hVn := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV)
    have hWn := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hW)
    rw [Finset.card_univ, Fintype.card_fin] at hVn hWn
    omega
  · intro i n
    funext ⟨V, W⟩
    by_cases hVW : V = Finset.univ ∨ W = Finset.univ
    · -- at a full set everything vanishes: `Δ_i[n]`, hence `∂Δ_i[n]`, `Δ_i ∂[n]` and
      -- `(1 + T) Δ_{i-1}[n]` there
      have hprev : ∀ i, Family.prev (toFamily C) i n (V, W) = 0 ∧
          Family.prev (toFamily C) i n (W, V) = 0 := by
        intro i
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i => exact ⟨hzero i n V W hVW, hzero i n W V hVW.symm⟩
      rw [Pi.add_apply, symmetrize, Pi.add_apply, transpose, (hprev i).1, (hprev i).2,
        tensorBoundary_apply]
      have hob : Family.onBoundary (toFamily C) i n (V, W) = 0 := by
        cases n with
        | zero => rfl
        | succ n =>
          rw [Family.onBoundary, faceSum_apply]
          refine Finset.sum_eq_zero (fun j _ => hzero i n _ _ ?_)
          rcases hVW with rfl | rfl
          · exact Or.inl (by ext v; simp [mem_cofaceInv])
          · exact Or.inr (by ext v; simp [mem_cofaceInv])
      rw [hob]
      rcases hVW with rfl | rfl <;> simp [hzero]
    · push Not at hVW
      obtain ⟨hV, hW⟩ := hVW
      -- the cup-i identity of `C` on `Δₛ[n]` for `d_V[n]^∗`, `d_W[n]^∗`, evaluated at `[n]`,
      -- written through the products of the coefficient family
      have hid := (C.toStructure Δₛ[n]).identity i (stdSimplex.basisCochain n V)
        (stdSimplex.basisCochain n W)
      have hfun : (C.toStructure Δₛ[n]).cup = ofFamilyCup (toFamily C) Δₛ[n] :=
        funext (cup_eq_ofFamilyCup C Δₛ[n])
      rw [hfun] at hid
      have hc := congrFun (congrFun hid n) (stdSimplex.top n)
      simp only [Pi.add_apply] at hc
      rw [ofFamilyCup_prev_formula, ofFamilyCup_identity_formula,
        sum_mul_faceTerm_basisCochain _ hV hW, sum_mul_faceTerm_basisCochain _ hV hW] at hc
      exact hc.symm

/-- First sentence of `ss:naturality`: a semi-simplicial cup-i construction is
determined by its restriction to the standard semi-simplices. Two constructions with the
same cup-i product structures on every `Δₛ[n]` are equal: for an `n`-simplex `x` of `X`,
classified by `x̂ : Δₛ[n] ⟶ X` (Yoneda), naturality gives
`(α ∪_i β)(x) = (x̂^∗α ∪_i x̂^∗β)([n])`, and the right side is computed in `Δₛ[n]`. -/
theorem CupIConstruction.ext_of_eq_on_stdSimplex {C C' : CupIConstruction}
    (h : ∀ n, C.toStructure Δₛ[n] = C'.toStructure Δₛ[n]) : C = C' := by
  obtain ⟨S, hS⟩ := C
  obtain ⟨S', hS'⟩ := C'
  simp only [CupIConstruction.mk.injEq]
  funext X
  refine CupIStructure.ext' (funext (fun i => LinearMap.ext₂ (fun α β => ?_)))
  funext n x
  have hx : ∀ (T : ∀ X : SemiSSet.{0}, CupIStructure X)
      (hT : ∀ {X Y : SemiSSet.{0}} (f : X ⟶ Y) (i : ℕ) (α β : Cochain Y),
        pullback f ((T Y).cup i α β) = (T X).cup i (pullback f α) (pullback f β)),
      (T X).cup i α β n x = (T Δₛ[n]).cup i (pullback (SemiSSet.yonedaEquiv.symm x) α)
        (pullback (SemiSSet.yonedaEquiv.symm x) β) n (stdSimplex.top n) := by
    intro T hT
    rw [← hT, pullback_apply, yonedaEquiv_symm_app_top]
  have hn := h n
  dsimp only at hn
  rw [hx S hS, hx S' hS', hn]

/-- `toFamily (ofFamily Δ) = Δ`: evaluating the formula for `ofFamily` on the basis
cochains of `d_V[n]`, `d_W[n]` at `[n]` recovers `⟨Δ_i[n]; V ⊗ W⟩`. -/
theorem toFamily_ofFamily (Δ : Family) (hΔ : IsCupIConstruction Δ) :
    toFamily (ofFamily Δ hΔ) = Δ := by
  funext i n ⟨V, W⟩
  change ofFamilyCup Δ Δₛ[n] i _ _ n (stdSimplex.top n) = _
  rw [ofFamilyCup_apply]
  by_cases hVW : V = Finset.univ ∨ W = Finset.univ
  · -- no summand of `Δ_i[n]` has a full-set factor
    have h0 : Δ i n (V, W) = 0 := by
      by_contra hne
      have := hΔ.graded i n V W hne
      rcases hVW with rfl | rfl <;> simp [Finset.card_univ] at this <;> omega
    rw [h0]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [faceTerm_basisCochain, faceTerm_basisCochain]
    rcases hVW with rfl | rfl <;> simp
  · push Not at hVW
    exact sum_mul_faceTerm_basisCochain _ hVW.1 hVW.2

/-- On `Δₛ[n]`, a construction agrees with the one defined by its coefficient family: the
cochains of `Δₛ[n]` are spanned by the basis cochains `d_V[n]^∗` (finite dimensionality),
both sides are bilinear, and they agree on basis cochains by naturality along the
maps `Δₛ[m] ⟶ Δₛ[n]` classifying the simplices of `Δₛ[n]`. -/
theorem ofFamily_toFamily_stdSimplex (C : CupIConstruction) (n : ℕ) :
    (ofFamily (toFamily C) (isCupIConstruction_toFamily C)).toStructure Δₛ[n] =
      C.toStructure Δₛ[n] :=
  CupIStructure.ext' (funext (fun i => (cup_eq_ofFamilyCup C Δₛ[n] i).symm))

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
