/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Bridge.SemiSimplicial

/-!
# Faces indexed by deleted vertices

The paper indexes the faces of an `n`-simplex `x` by the set `U ⊆ {0, …, n}` of
*deleted* vertices: `d_U x` is the face spanned by the remaining vertices
`{0, …, n} ∖ U`, of dimension `n - |U|` (`sec/preliminaries.tex`; this is also the
indexing of the basis of `P(Δⁿ)` in `LeanAxiomatic/Main.lean`). This file expresses
the faces of `Bridge/SemiSimplicial.lean`, which are indexed by the retained
vertices, in these terms, and defines the face relations used by the axioms
of `s:statement`.

The dimension `m` of `d_U x` is recorded by the hypothesis `(univ ∖ U).card = m + 1`
rather than computed as `n - |U|`, so that no casts between `X _⦋n - |U|⦌ₛ` and
`X _⦋m⦌ₛ` are needed. The full set `U = {0, …, n}` is excluded: it would delete
every vertex.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace SemiSSet

variable {X : SemiSSet.{u}}

/-- `|{0, …, n} ∖ U| = (n - |U|) + 1` for `U ≠ {0, …, n}`. -/
lemma card_univ_sdiff_eq {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U ≠ Finset.univ) :
    (Finset.univ \ U).card = n - U.card + 1 := by
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hU)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.card_univ_sdiff, Fintype.card_fin]
  omega

/-- The face `d_U x` of an `n`-simplex `x`: the vertices in `U` are deleted. Its
dimension `m` is determined by `|{0, …, n} ∖ U| = m + 1`. -/
def deletedFace {m n : ℕ} (x : X _⦋n⦌ₛ) (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) : X _⦋m⦌ₛ :=
  X.face (Finset.univ \ U) h x

/-- `d_U` depends only on `U`, not on the proof of its cardinality. -/
lemma deletedFace_congr {m n : ℕ} (x : X _⦋n⦌ₛ) {U U' : Finset (Fin (n + 1))} (hU : U = U')
    (h : (Finset.univ \ U).card = m + 1) :
    deletedFace x U h = deletedFace x U' (hU ▸ h) := by
  subst hU
  rfl

/-- `d_∅ x = x`. -/
lemma deletedFace_empty {n : ℕ} (x : X _⦋n⦌ₛ) (h : (Finset.univ \ ∅).card = n + 1) :
    deletedFace x ∅ h = x := by
  -- `d_∅` is the face along the full set, the identity
  have hid : SemiSimplexCategory.homOfFinset (Finset.univ \ ∅) h = 𝟙 ⦋n⦌ₛ := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_homOfFinset, SemiSimplexCategory.homEquiv_id]
    exact (Finset.orderEmbOfFin_unique' h (f := RelEmbedding.refl _) (fun x => by simp)).symm
  change X.map (SemiSimplexCategory.homOfFinset (Finset.univ \ ∅) h).op x = x
  rw [hid, op_id, X.map_id]
  rfl

/-- `d_{j} x = d_j x`: deleting the single vertex `j` is the face map `d_j`. -/
lemma deletedFace_singleton {n : ℕ} (x : X _⦋n + 1⦌ₛ) (j : Fin (n + 2))
    (h : (Finset.univ \ {j}).card = n + 1) : deletedFace x {j} h = X.δ j x := by
  -- the complement of `{j}` is the image of the coface `δ_j`
  have hδ : SemiSimplexCategory.homOfFinset (Finset.univ \ {j}) h = SemiSimplexCategory.δ j := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_homOfFinset, SemiSimplexCategory.homEquiv_δ]
    exact (Finset.orderEmbOfFin_unique' h (f := Fin.succAboveOrderEmb j)
      (fun x => by simp [Fin.succAbove_ne])).symm
  change X.map (SemiSimplexCategory.homOfFinset (Finset.univ \ {j}) h).op x = X.δ j x
  rw [hδ]
  rfl

/-- Maps of semi-simplicial sets commute with `d_U`. -/
lemma deletedFace_naturality {Y : SemiSSet.{u}} (f : X ⟶ Y) {m n : ℕ} (x : X _⦋n⦌ₛ)
    (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1) :
    deletedFace (f.app _ x) U h = f.app _ (deletedFace x U h) :=
  (congrArg (fun g => g x) (SemiSimplicialObject.face_naturality f (Finset.univ \ U) h)).symm

/-- The `j`-th retained vertex of `d_U x`: the `j`-th element of `{0, …, n} ∖ U`. -/
def retainedVertex {m n : ℕ} (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1)
    (j : Fin (m + 1)) : Fin (n + 1) :=
  (Finset.univ \ U).orderEmbOfFin h j

lemma retainedVertex_mem {m n : ℕ} (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) (j : Fin (m + 1)) :
    retainedVertex U h j ∈ Finset.univ \ U :=
  Finset.orderEmbOfFin_mem (Finset.univ \ U) h j

lemma retainedVertex_notMem {m n : ℕ} (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) (j : Fin (m + 1)) : retainedVertex U h j ∉ U :=
  (Finset.mem_sdiff.mp (retainedVertex_mem U h j)).2

/-- Deleting the retained vertex `v` of `d_U x` as well: `|{0, …, n} ∖ (U ∪ {v})| = m + 1`. -/
lemma card_univ_sdiff_insert {m n : ℕ} (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 2) (j : Fin (m + 2)) :
    (Finset.univ \ insert (retainedVertex U h j) U).card = m + 1 := by
  rw [Finset.sdiff_insert, Finset.card_erase_of_mem (retainedVertex_mem U h j), h]
  rfl

/-- The face maps of a face: `d_j (d_U x) = d_{U ∪ {v}} x`, where `v` is the `j`-th retained
vertex of `d_U x` (`sec/reformulation.tex`, proof of `st:chains_functor_equivalence`:
`∂ d_U[n] = ∑_{ū ∉ U} d_{ū.U}[n]`). -/
lemma δ_deletedFace {m n : ℕ} (x : X _⦋n⦌ₛ) (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 2) (j : Fin (m + 2)) :
    X.δ j (deletedFace x U h) =
      deletedFace x (insert (retainedVertex U h j) U) (card_univ_sdiff_insert U h j) := by
  -- the composite `δ_j ≫ (⦋m+1⦌ₛ ⟶ ⦋n⦌ₛ with image {0,…,n} ∖ U)` has image `{0,…,n} ∖ (U ∪ {v})`
  have hcomp : SemiSimplexCategory.δ j ≫ SemiSimplexCategory.homOfFinset (Finset.univ \ U) h =
      SemiSimplexCategory.homOfFinset (Finset.univ \ insert (retainedVertex U h j) U)
        (card_univ_sdiff_insert U h j) := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_comp, SemiSimplexCategory.homEquiv_δ,
      SemiSimplexCategory.homEquiv_homOfFinset, SemiSimplexCategory.homEquiv_homOfFinset]
    apply Finset.orderEmbOfFin_unique'
    intro i
    rw [Finset.sdiff_insert, Finset.mem_erase, RelEmbedding.trans_apply,
      Fin.succAboveOrderEmb_apply]
    refine ⟨fun heq => ?_, Finset.orderEmbOfFin_mem _ h _⟩
    exact Fin.succAbove_ne j i (((Finset.univ \ U).orderEmbOfFin h).injective heq)
  change X.map (SemiSimplexCategory.δ j).op
      (X.map (SemiSimplexCategory.homOfFinset (Finset.univ \ U) h).op x) =
    X.map (SemiSimplexCategory.homOfFinset _ _).op x
  rw [← hcomp, op_comp, X.map_comp]
  rfl

/-- Faces of faces: `d_{U'} (d_U x) = d_V x`, where `V` is the complement of the image, under
the enumeration of the retained vertices of `d_U x`, of the retained vertices of `d_{U'}`. -/
lemma deletedFace_deletedFace {k m n : ℕ} (x : X _⦋n⦌ₛ) (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) (U' : Finset (Fin (m + 1)))
    (h' : (Finset.univ \ U').card = k + 1) :
    deletedFace (deletedFace x U h) U' h' =
      deletedFace x (Finset.univ \
        (Finset.univ \ U').map ((Finset.univ \ U).orderEmbOfFin h).toEmbedding)
        (by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), Finset.card_map, h']) := by
  unfold deletedFace
  have hff := congrArg (fun g => g x)
    (X.face_face (Finset.univ \ U) h (Finset.univ \ U') h')
  change X.face _ h' (X.face _ h x) = X.face _ _ x at hff
  rw [hff, X.face_congr (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _))]

/-- A face of `d_U x` is a face `d_V x` with `U ⊆ V`. -/
lemma exists_subset_of_isFace_deletedFace {k m n : ℕ} {x : X _⦋n⦌ₛ} {U : Finset (Fin (n + 1))}
    {h : (Finset.univ \ U).card = m + 1} {y : X _⦋k⦌ₛ}
    (hy : ∃ (U' : Finset (Fin (m + 1))) (h' : (Finset.univ \ U').card = k + 1),
      deletedFace (deletedFace x U h) U' h' = y) :
    ∃ (V : Finset (Fin (n + 1))) (hV : (Finset.univ \ V).card = k + 1),
      U ⊆ V ∧ deletedFace x V hV = y := by
  obtain ⟨U', h', rfl⟩ := hy
  rw [deletedFace_deletedFace]
  refine ⟨_, _, ?_, rfl⟩
  -- the retained vertices of the face lie outside `U`
  intro u hu
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ u, fun hmem => ?_⟩
  rw [Finset.mem_map] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ h j)).2 hu

/-- Conversely, `d_V x` with `U ⊆ V` is a face of `d_U x`: delete, among the retained
vertices of `d_U x`, those lying in `V`. -/
lemma exists_deletedFace_eq_of_subset {k m n : ℕ} (x : X _⦋n⦌ₛ) {U V : Finset (Fin (n + 1))}
    (hUV : U ⊆ V) (hU : (Finset.univ \ U).card = m + 1) (hV : (Finset.univ \ V).card = k + 1) :
    ∃ (U' : Finset (Fin (m + 1))) (h' : (Finset.univ \ U').card = k + 1),
      deletedFace (deletedFace x U hU) U' h' = deletedFace x V hV := by
  set e := (Finset.univ \ U).orderEmbOfFin hU with he
  -- the retained vertices of `d_V x`, as indices among those of `d_U x`
  set T : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => e j ∈ Finset.univ \ V) with hT
  have hmap : T.map e.toEmbedding = Finset.univ \ V := by
    ext v
    simp only [Finset.mem_map, hT, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hv
      have hvU : v ∈ Finset.univ \ U :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hUV hv
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hU] at hvU
      obtain ⟨j, rfl⟩ := hvU
      exact ⟨j, hv, rfl⟩
  have hcard : (Finset.univ \ (Finset.univ \ T)).card = k + 1 := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), ← Finset.card_map e.toEmbedding, hmap,
      hV]
  refine ⟨Finset.univ \ T, hcard, ?_⟩
  rw [deletedFace_deletedFace]
  have hVeq : Finset.univ \ (Finset.univ \ (Finset.univ \ T)).map e.toEmbedding = V := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), hmap,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  rw [deletedFace_congr x hVeq]

/-- `y` is a face of `x` (`sec/preliminaries.tex`): `y = d_U x` for some `U`,
possibly empty, so that `x` is a face of itself. -/
def IsFace {m n : ℕ} (y : X _⦋m⦌ₛ) (x : X _⦋n⦌ₛ) : Prop :=
  ∃ (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1), deletedFace x U h = y

/-- `y` is a proper face of `x`: `y = d_U x` for some non-empty `U`, so that
`y ≠ x` (it has smaller dimension). -/
def IsProperFace {m n : ℕ} (y : X _⦋m⦌ₛ) (x : X _⦋n⦌ₛ) : Prop :=
  ∃ (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1),
    U.Nonempty ∧ deletedFace x U h = y

/-- Every simplex is a face of itself. -/
lemma IsFace.refl {n : ℕ} (x : X _⦋n⦌ₛ) : IsFace x x :=
  ⟨∅, by simp, deletedFace_empty x _⟩

/-- A proper face has strictly smaller dimension. -/
lemma IsProperFace.lt {m n : ℕ} {y : X _⦋m⦌ₛ} {x : X _⦋n⦌ₛ} (h : IsProperFace y x) : m < n := by
  obtain ⟨U, hU, hne, -⟩ := h
  rw [Finset.card_univ_sdiff, Fintype.card_fin] at hU
  have := Finset.card_pos.mpr hne
  have := Finset.card_le_univ U
  rw [Fintype.card_fin] at this
  omega

/-! ### The standard semi-simplices

An `m`-simplex of `Δₛ[n]` is a face `d_U [n]` of the top simplex, for a unique
`U ∈ P^n_{n-m}` (`st:chains_functor_equivalence`, on simplices). -/

/-- The face `d_U [n]` of the top simplex of `Δₛ[n]`. -/
def stdSimplex.deletedFace {m : ℕ} (n : ℕ) (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) : Δₛ[n] _⦋m⦌ₛ :=
  SemiSSet.deletedFace (stdSimplex.top n) U h

/-- `d_U [n]` is the simplex given by the morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` with image `{0, …, n} ∖ U`. -/
lemma stdSimplex.deletedFace_eq {m : ℕ} (n : ℕ) (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) :
    stdSimplex.deletedFace n U h =
      stdSimplex.objEquiv.symm (SemiSimplexCategory.homOfFinset (Finset.univ \ U) h) := by
  unfold stdSimplex.deletedFace SemiSSet.deletedFace SemiSimplicialObject.face stdSimplex.top
  rw [stdSimplex.obj_map_objEquiv_symm, Category.comp_id]

/-- Distinct `U` give distinct faces of `[n]`. -/
lemma stdSimplex.deletedFace_injective {m : ℕ} (n : ℕ) {U U' : Finset (Fin (n + 1))}
    (h : (Finset.univ \ U).card = m + 1) (h' : (Finset.univ \ U').card = m + 1)
    (heq : stdSimplex.deletedFace n U h = stdSimplex.deletedFace n U' h') : U = U' := by
  rw [stdSimplex.deletedFace_eq, stdSimplex.deletedFace_eq] at heq
  have himage := congrArg SemiSimplexCategory.image (stdSimplex.objEquiv.symm.injective heq)
  rw [SemiSimplexCategory.image_homOfFinset, SemiSimplexCategory.image_homOfFinset] at himage
  -- `U` is the complement of the image
  rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ U), himage,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ U')]

/-- Distinct `V₁`, `V₂` give distinct faces of a simplex `d_U [n]` of `Δₛ[n]`. -/
lemma stdSimplex.deletedFace_deletedFace_injective {k m n : ℕ} (U : Finset (Fin (n + 1)))
    (hU : (Finset.univ \ U).card = m + 1) {V₁ V₂ : Finset (Fin (m + 1))}
    (h₁ : (Finset.univ \ V₁).card = k + 1) (h₂ : (Finset.univ \ V₂).card = k + 1)
    (heq : SemiSSet.deletedFace (stdSimplex.deletedFace n U hU) V₁ h₁ =
      SemiSSet.deletedFace (stdSimplex.deletedFace n U hU) V₂ h₂) : V₁ = V₂ := by
  unfold stdSimplex.deletedFace at heq
  rw [deletedFace_deletedFace, deletedFace_deletedFace] at heq
  have h0 := stdSimplex.deletedFace_injective n _ _ heq
  -- the complements of the images agree, hence the images, hence the sets
  have h1 := congrArg (fun S => Finset.univ \ S) h0
  simp only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h1
  have h2 := Finset.map_injective _ h1
  have h3 := congrArg (fun S => Finset.univ \ S) h2
  simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h3

/-- Every `m`-simplex of `Δₛ[n]` is a face `d_U [n]`. -/
lemma stdSimplex.exists_eq_deletedFace {m n : ℕ} (x : Δₛ[n] _⦋m⦌ₛ) :
    ∃ (U : Finset (Fin (n + 1))) (h : (Finset.univ \ U).card = m + 1),
      stdSimplex.deletedFace n U h = x := by
  -- `U` is the complement of the image of the morphism `x`
  have hc : (Finset.univ \ (Finset.univ \ SemiSimplexCategory.image (stdSimplex.objEquiv x))).card
      = m + 1 := by
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), SemiSimplexCategory.card_image]
  refine ⟨Finset.univ \ SemiSimplexCategory.image (stdSimplex.objEquiv x), hc, ?_⟩
  rw [stdSimplex.deletedFace_eq, SemiSimplexCategory.homOfFinset_congr
    (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)), SemiSimplexCategory.homOfFinset_image]
  exact stdSimplex.objEquiv.symm_apply_apply x

end SemiSSet
