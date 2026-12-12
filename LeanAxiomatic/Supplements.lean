/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Bridge.Axioms
import LeanAxiomatic.Bridge.Simplicial
import LeanAxiomatic.IrreducibleSimplicial

/-!
# Supplements: two results of the paper not needed for the main theorem

This file proves, in the paper's language of `LeanAxiomatic/MainBridge.lean`, two
statements of the paper that `main_theorem_bridge` does not use.

* `isSimplicial_toFamily_of_isSimplicial` is the converse direction of
  `l:simplicial_from_semisimplicial`: a simplicial construction satisfies the codegeneracy
  criterion `P(σ_j)^{⊗2} Δ_i[n] = 0`. Together with the direction proved in
  `LeanAxiomatic/Bridge/Simplicial.lean` it gives the lemma as the paper states it,
  `isSimplicial_iff`.
* `CupIConstruction.IsIrreducible.isSimplicial` is `t:irreducible_implies_simplicial`: every
  irreducible semi-simplicial cup-i construction is simplicial. The coefficient form is
  `isSimplicial_of_isIrreducible` (`LeanAxiomatic/IrreducibleSimplicial.lean`).

## The proof of the converse

The paper's argument is the computation
`P(σ_j)^{⊗2} Δ_i[n] = Δ_i(σ_j) = Δ_i(0) = 0`, which uses that the simplex `σ_j` of the
simplicial set `Δⁿ⁻¹` is degenerate. Dually, in terms of cochains: on the simplicial set
`Δⁿ` (`simplex n` below) the faces `d_U[n]` of the top simplex are non-degenerate and
pairwise distinct, so their indicator cochains `d_U[n]^∗` are normalized and

`(d_{V'}[n]^∗ ∪_i d_{W'}[n]^∗)(s_j[n]) = ⟨P(σ_j)^{⊗2} Δ_i[n + 1]; V' ⊗ W'⟩`

by the formula `ofFamilyCup_σ` for the value of a product on a degenerate simplex. The
left-hand side vanishes for a simplicial construction, since `s_j[n]` is degenerate.

The simplicial set `Δⁿ` is taken here to be the representable functor `yoneda.obj ⦋n⦌`,
whose `m`-simplices are the morphisms `⦋m⦌ ⟶ ⦋n⦌` of the simplex category; this is
Mathlib's `Δ[n]` without the universe lift, and it keeps the imports of this file small.
-/

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-! ### The simplicial set `Δⁿ` and the faces of its top simplex -/

/-- The simplicial set `Δⁿ`: its `m`-simplices are the monotone maps `[m] → [n]`, the
morphisms `⦋m⦌ ⟶ ⦋n⦌` of the simplex category. -/
def simplex (n : ℕ) : SSet.{0} :=
  yoneda.obj ⦋n⦌

/-- The top simplex `[n]` of the simplicial set `Δⁿ`, the identity of `⦋n⦌`. -/
def simplex.top (n : ℕ) : (simplex n) _⦋n⦌ :=
  𝟙 ⦋n⦌

/-- The face `d_U[n]` of the top simplex of `Δⁿ` is the morphism `d_{{0, …, n} ∖ U}` of the
simplex category. -/
lemma simplex.deletedFace_top {m n : ℕ} (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) :
    deletedFace (X := (simplex n).toSemiSSet) (simplex.top n) U h =
      faceHom (Finset.univ \ U) h := by
  rw [deletedFace_toSemiSSet]
  exact Category.comp_id (faceHom (Finset.univ \ U) h)

/-- The morphism `d_S` of the simplex category determines its image `S`. -/
lemma faceHom_injective {m n : ℕ} {S S' : Finset (Fin (n + 1))} (h : S.card = m + 1)
    (h' : S'.card = m + 1) (heq : faceHom S h = faceHom S' h') : S = S' := by
  -- `S` is the range of the underlying map of `d_S`
  have hrange : ∀ (T : Finset (Fin (n + 1))) (hT : T.card = m + 1),
      (T : Set (Fin (n + 1))) = Set.range (fun a => (faceHom T hT).toOrderHom a) := by
    intro T hT
    rw [← Finset.range_orderEmbOfFin T hT]
    exact congrArg Set.range (funext fun a => (faceHom_toOrderHom_apply T hT a).symm)
  apply Finset.coe_injective
  rw [hrange S h, hrange S' h', heq]

/-- Distinct sets of deleted vertices give distinct faces of the top simplex of `Δⁿ`. -/
lemma simplex.deletedFace_top_injective {m n : ℕ} {U U' : Finset (Fin (n + 1))}
    (h : (Finset.univ \ U).card = m + 1) (h' : (Finset.univ \ U').card = m + 1)
    (heq : deletedFace (X := (simplex n).toSemiSSet) (simplex.top n) U h =
      deletedFace (X := (simplex n).toSemiSSet) (simplex.top n) U' h') : U = U' := by
  rw [simplex.deletedFace_top, simplex.deletedFace_top] at heq
  have hS := faceHom_injective h h' heq
  -- complements in `{0, …, n}` determine the sets
  ext v
  have hv := congrArg (fun T : Finset (Fin (n + 1)) => v ∈ T) hS
  exact not_iff_not.mp (by simpa using hv)

/-- The faces of the top simplex of `Δⁿ` are non-degenerate: an injective map `[m] → [n]`
does not factor through `[k]` with `k < m`. -/
lemma simplex.deletedFace_top_notMem_degenerate {m n : ℕ} (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) :
    deletedFace (X := (simplex n).toSemiSSet) (simplex.top n) U h ∉ (simplex n).degenerate m := by
  rw [simplex.deletedFace_top]
  rintro ⟨k, hk, f, g, hg⟩
  -- `d_S = g ∘ f` with `f : [m] → [k]`
  have hg' : f ≫ g = faceHom (Finset.univ \ U) h := hg
  -- `d_S` is injective, hence so is `f`, which is impossible for `k < m`
  have hinj : Function.Injective (fun a => f.toOrderHom a) := by
    intro a b hab
    have hab' : (f ≫ g).toOrderHom a = (f ≫ g).toOrderHom b := congrArg g.toOrderHom hab
    rw [hg', faceHom_toOrderHom_apply, faceHom_toOrderHom_apply] at hab'
    exact ((Finset.univ \ U).orderEmbOfFin h).injective hab'
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-! ### The cochains `d_U[n]^∗` of `Δⁿ` -/

/-- The cochain `d_U[n]^∗` of the simplicial set `Δⁿ`, for `U` not the full set. -/
noncomputable def simplex.basisCochain (n : ℕ) (U : Finset (Fin (n + 1)))
    (hU : U ≠ Finset.univ) : Cochain (simplex n).toSemiSSet :=
  indicator (X := (simplex n).toSemiSSet)
    (deletedFace (X := (simplex n).toSemiSSet) (simplex.top n) U (card_univ_sdiff_eq U hU))

/-- `d_U[n]^∗` is a normalized cochain of `Δⁿ`: it vanishes on degenerate simplices, since
`d_U[n]` is non-degenerate. -/
lemma simplex.vanishesOnDegenerate_basisCochain (n : ℕ) (U : Finset (Fin (n + 1)))
    (hU : U ≠ Finset.univ) :
    (simplex n).VanishesOnDegenerate (simplex.basisCochain n U hU) := by
  classical
  intro k z hz
  by_cases hk : k = n - U.card
  · subst hk
    unfold simplex.basisCochain
    rw [indicator_apply (X := (simplex n).toSemiSSet) _ z]
    refine ite_eq_right (fun heq => ?_)
    rw [heq] at hz
    exact (simplex.deletedFace_top_notMem_degenerate U _ hz).elim
  · -- `d_U[n]^∗` vanishes outside the dimension of `d_U[n]`
    exact congrFun (indicator_hasDegree (X := (simplex n).toSemiSSet) _ k hk) z

open Classical in
/-- `(d_U x)^∗` evaluated on a `k`-simplex `z`, when `d_U x` also has dimension `k`. -/
lemma indicator_deletedFace_eq_ite {X : SemiSSet.{0}} {m k n : ℕ} (x : X _⦋n⦌ₛ)
    (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1)
    (h' : (Finset.univ \ U).card = k + 1) (z : X _⦋k⦌ₛ) :
    indicator (deletedFace x U h) k z = if z = deletedFace x U h' then 1 else 0 := by
  obtain rfl : m = k := by omega
  rw [indicator_apply]

open Classical in
/-- The coefficients of the cochains `d_V[n]^∗` of `Δⁿ`: `(d_V[n]^∗)(d_U[n]) = [U = V]`. -/
lemma simplex.faceTerm_basisCochain (n : ℕ) (V U : Finset (Fin (n + 1)))
    (hV : V ≠ Finset.univ) :
    faceTerm (simplex.basisCochain n V hV) (simplex.top n) U = if U = V then 1 else 0 := by
  by_cases hU : U = Finset.univ
  · subst hU
    rw [faceTerm_univ (X := (simplex n).toSemiSSet) _ (simplex.top n),
      ite_eq_right (fun h => hV h.symm)]
  · rw [faceTerm_of_ne (X := (simplex n).toSemiSSet) _ (simplex.top n) hU rfl
      (card_univ_sdiff_eq U hU)]
    unfold simplex.basisCochain
    by_cases hUV : U = V
    · -- `d_U[n]^∗` is `1` on `d_U[n]`
      subst hUV
      rw [ite_eq_left rfl, indicator_apply (X := (simplex n).toSemiSSet)]
      exact ite_eq_left rfl
    · rw [ite_eq_right hUV]
      by_cases hdim : n - V.card = n - U.card
      · -- same dimension: `d_U[n] ≠ d_V[n]`
        have hV' : (Finset.univ \ V).card = n - U.card + 1 := by
          rw [card_univ_sdiff_eq V hV, hdim]
        rw [indicator_deletedFace_eq_ite (X := (simplex n).toSemiSSet) (simplex.top n) V
          (card_univ_sdiff_eq V hV) hV']
        exact ite_eq_right
          (fun heq => hUV (simplex.deletedFace_top_injective (card_univ_sdiff_eq U hU) hV' heq))
      · -- different dimensions: `d_V[n]^∗` vanishes in the dimension of `d_U[n]`
        exact congrFun
          (indicator_hasDegree (X := (simplex n).toSemiSSet) _ _ (Ne.symm hdim)) _

/-- Pairing a coefficient function with the cochains `d_V[n]^∗` and `d_W[n]^∗` of `Δⁿ` at the
top simplex picks out its value at `(V, W)`. -/
lemma simplex.sum_mul_faceTerm_basisCochain {n : ℕ}
    (c : DeletedVertices n × DeletedVertices n → ZMod 2)
    {V W : Finset (Fin (n + 1))} (hV : V ≠ Finset.univ) (hW : W ≠ Finset.univ) :
    ∑ p, c p * (faceTerm (simplex.basisCochain n V hV) (simplex.top n) p.1 *
      faceTerm (simplex.basisCochain n W hW) (simplex.top n) p.2) = c (V, W) := by
  rw [Finset.sum_eq_single (V, W)]
  · simp [simplex.faceTerm_basisCochain]
  · intro p _ hp
    rw [simplex.faceTerm_basisCochain, simplex.faceTerm_basisCochain]
    by_cases h1 : p.1 = V
    · have h2 : p.2 ≠ W := fun h2 => hp (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The converse of `l:simplicial_from_semisimplicial` -/

/-- `P(σ_j) U` is the full set only when `U` is. -/
lemma eq_univ_of_codegeneracy_eq_some_univ {n : ℕ} (j : Fin (n + 1))
    (U : DeletedVertices (n + 1)) (h : codegeneracy j U = some Finset.univ) :
    U = Finset.univ := by
  have hS := univ_sdiff_of_codegeneracy_eq_some j U Finset.univ h
  rw [Finset.sdiff_self, eq_comm, Finset.image_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hS
  exact Finset.univ_subset_iff.mp hS

/-- The chain `P(σ_j)^{⊗2} Δ_i[n + 1]` of a graded family has no summand `V' ⊗ W'` in which
`V'` or `W'` is the full set: such a summand would come from a summand of `Δ_i[n + 1]`
containing the full set, which the grading excludes. -/
lemma codegeneracyPush_apply_of_eq_univ {Δ : Family} (hΔ : IsCupIConstruction Δ) (i : ℕ)
    {n : ℕ} (j : Fin (n + 1)) (V' W' : DeletedVertices n)
    (h : V' = Finset.univ ∨ W' = Finset.univ) :
    codegeneracyPush j (Δ i (n + 1)) (V', W') = 0 := by
  unfold codegeneracyPush pushforward
  refine Finset.sum_eq_zero ?_
  rintro ⟨V, W⟩ hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hV, hW⟩ := Prod.mk.inj hp.2
  by_contra hne
  have hgr := hΔ.graded i (n + 1) V W hne
  -- one of `V`, `W` is the full set `{0, …, n + 1}`, of cardinality `n + 2`
  have hcard : V.card = n + 2 ∨ W.card = n + 2 := by
    rcases h with rfl | rfl
    · left
      rw [eq_univ_of_codegeneracy_eq_some_univ j V hV, Finset.card_univ, Fintype.card_fin]
    · right
      rw [eq_univ_of_codegeneracy_eq_some_univ j W hW, Finset.card_univ, Fintype.card_fin]
  omega

/-- `l:simplicial_from_semisimplicial`, the converse direction: the coefficient family of a
simplicial construction satisfies the codegeneracy criterion `P(σ_j)^{⊗2} Δ_i[n] = 0`.

The coefficient `⟨P(σ_j)^{⊗2} Δ_i[n + 1]; V' ⊗ W'⟩` is the value of
`d_{V'}[n]^∗ ∪_i d_{W'}[n]^∗` on the degenerate simplex `s_j[n]` of the simplicial set `Δⁿ`,
and the two cochains are normalized. -/
theorem isSimplicial_toFamily_of_isSimplicial (C : CupIConstruction) (h : C.IsSimplicial) :
    IsSimplicial (toFamily C) := by
  intro i n j
  funext ⟨V', W'⟩
  rw [Pi.zero_apply]
  -- summands containing the full set do not occur, by the grading
  by_cases hV : V' = Finset.univ
  · exact codegeneracyPush_apply_of_eq_univ (isCupIConstruction_toFamily C) i j V' W' (Or.inl hV)
  by_cases hW : W' = Finset.univ
  · exact codegeneracyPush_apply_of_eq_univ (isCupIConstruction_toFamily C) i j V' W' (Or.inr hW)
  -- the product of the normalized cochains `d_{V'}[n]^∗`, `d_{W'}[n]^∗` vanishes on `s_j[n]`
  have hα := simplex.vanishesOnDegenerate_basisCochain n V' hV
  have hβ := simplex.vanishesOnDegenerate_basisCochain n W' hW
  have hzero := h (simplex n) i _ _ hα hβ (n + 1) ((simplex n).σ j (simplex.top n))
    ((simplex n).σ_mem_degenerate j (simplex.top n))
  -- and its value there is the coefficient of `V' ⊗ W'` in `P(σ_j)^{⊗2} Δ_i[n + 1]`
  rw [cup_eq_ofFamilyCup C (simplex n).toSemiSSet i,
    ofFamilyCup_σ (toFamily C) (simplex n) i hα hβ (simplex.top n) j] at hzero
  rw [← hzero]
  exact (simplex.sum_mul_faceTerm_basisCochain _ hV hW).symm

/-- `l:simplicial_from_semisimplicial`: a semi-simplicial cup-i construction is simplicial if
and only if `P(σ_j)^{⊗2} Δ_i[n] = 0` for all `i, n` and each codegeneracy
`σ_j : [n] → [n - 1]`. -/
theorem isSimplicial_iff (C : CupIConstruction) :
    C.IsSimplicial ↔ IsSimplicial (toFamily C) :=
  ⟨isSimplicial_toFamily_of_isSimplicial C, isSimplicial_of_isSimplicial_toFamily C⟩

/-! ### Irreducibility implies simpliciality, in the paper's language -/

/-- `t:irreducible_implies_simplicial`: every irreducible semi-simplicial cup-i construction
is simplicial. By `l:dual_axioms` (`isIrreducible_iff`) and `l:simplicial_from_semisimplicial`
(`isSimplicial_iff`) this is the coefficient form `isSimplicial_of_isIrreducible`. -/
theorem CupIConstruction.IsIrreducible.isSimplicial {C : CupIConstruction}
    (h : C.IsIrreducible) : C.IsSimplicial :=
  (isSimplicial_iff C).mpr
    (isSimplicial_of_isIrreducible (isCupIConstruction_toFamily C) ((isIrreducible_iff C).mp h))

end LeanAxiomatic
