/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Bridge.Correspondence

/-!
# The codegeneracy criterion for simpliciality (`l:simplicial_from_semisimplicial`)

A semi-simplicial cup-i construction is simplicial (preserves the normalized
cochains of every simplicial set) exactly when `P(σ_j)^{⊗2} Δ_i[n] = 0` for all
`i, n` and every codegeneracy `σ_j : [n] → [n-1]`, which is `IsSimplicial` of
`LeanAxiomatic/Main.lean` for its coefficient family. This file proves the
direction used by the main theorem, that the criterion implies simpliciality
(`isSimplicial_of_isSimplicial_toFamily`); the converse is not needed for it and is
proved in `LeanAxiomatic/Supplements.lean`.

The simplicial identity behind this is `eq:codegeneracies`: a face `d_U (s_j y)` of
a degenerate simplex is degenerate when `U` retains both `j` and `j + 1`, and is
otherwise the face `d_{U'} y` with `U' = P(σ_j) U` (`deletedFace_σ`).
-/

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-! ### The fibres of `σ_j : {0, …, n + 1} → {0, …, n}` -/

/-- `σ_j u = v` if and only if `u = v` with `v ≤ j`, or `u = v + 1` with `j ≤ v`; so the fibre
of `v` is `{v}` for `v < j`, `{v + 1}` for `v > j`, and `{j, j + 1}` for `v = j`. -/
lemma predAbove_eq_iff {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 2)) (v : Fin (n + 1)) :
    j.predAbove u = v ↔ (v ≤ j ∧ u = v.castSucc) ∨ (j ≤ v ∧ u = v.succ) := by
  constructor
  · intro h
    by_cases hu : u ≤ j.castSucc
    · rw [Fin.predAbove_of_le_castSucc _ _ hu] at h
      refine Or.inl ⟨?_, ?_⟩
      · rw [← h, Fin.castPred_le_iff]; exact hu
      · rw [← h, Fin.castSucc_castPred]
    · rw [not_le] at hu
      rw [Fin.predAbove_of_castSucc_lt _ _ hu] at h
      refine Or.inr ⟨?_, ?_⟩
      · rw [← h, Fin.le_pred_iff]; exact hu
      · rw [← h, Fin.succ_pred]
  · rintro (⟨hv, rfl⟩ | ⟨hv, rfl⟩)
    · exact Fin.predAbove_castSucc_of_le _ _ hv
    · exact Fin.predAbove_succ_of_le _ _ hv

/-- Membership in the image `P(σ_j) T` of a set of vertices, by the fibres of `σ_j`. -/
lemma mem_image_predAbove {n : ℕ} (j : Fin (n + 1)) (T : Finset (Fin (n + 2))) (v : Fin (n + 1)) :
    v ∈ T.image j.predAbove ↔ (v ≤ j ∧ v.castSucc ∈ T) ∨ (j ≤ v ∧ v.succ ∈ T) := by
  simp only [Finset.mem_image, predAbove_eq_iff]
  constructor
  · rintro ⟨u, hu, (⟨hv, rfl⟩ | ⟨hv, rfl⟩)⟩
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr ⟨hv, hu⟩
  · rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
    · exact ⟨_, hu, Or.inl ⟨hv, rfl⟩⟩
    · exact ⟨_, hu, Or.inr ⟨hv, rfl⟩⟩

/-! ### The map `P(σ_j)` on deleted vertices -/

/-- `P(σ_j) U = 0` exactly when `U` contains neither `j` nor `j + 1`. -/
lemma codegeneracy_eq_none_iff {n : ℕ} (j : Fin (n + 1)) (U : Finset (Fin (n + 2))) :
    codegeneracy j U = none ↔ j.castSucc ∉ U ∧ j.succ ∉ U := by
  unfold codegeneracy
  split_ifs <;> simp [*]

/-- When `U` contains `j` or `j + 1`, the vertices retained by `P(σ_j) U` are the images
under `σ_j` of the vertices retained by `U`: `{0, …, n} ∖ U' = σ_j({0, …, n + 1} ∖ U)`. -/
lemma univ_sdiff_of_codegeneracy_eq_some {n : ℕ} (j : Fin (n + 1)) (U : Finset (Fin (n + 2)))
    (U' : Finset (Fin (n + 1))) (h : codegeneracy j U = some U') :
    Finset.univ \ U' = (Finset.univ \ U).image j.predAbove := by
  unfold codegeneracy at h
  split_ifs at h with h₁ h₂
  · -- `j + 1 ∈ U`: `U' = σ_j(U ∖ {j + 1})`
    obtain rfl := Option.some_injective _ h
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image_predAbove,
      Finset.mem_erase]
    rcases lt_trichotomy v j with hvj | rfl | hvj
    · have h₃ : ¬ j ≤ v := not_le.mpr hvj
      have h₄ : v.castSucc ≠ j.succ := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at this
        have := hvj
        rw [Fin.lt_def] at this
        omega
      simp [hvj.le, h₃, h₄]
    · have h₄ : v.castSucc ≠ v.succ := Fin.castSucc_lt_succ.ne
      simp [h₁, h₄]
    · have h₃ : ¬ v ≤ j := not_le.mpr hvj
      have h₄ : v.succ ≠ j.succ := fun heq => hvj.ne' (Fin.succ_injective _ heq)
      simp [hvj.le, h₃, h₄]
  · -- `j ∈ U`, `j + 1 ∉ U`: `U' = σ_j(U ∖ {j})`
    obtain rfl := Option.some_injective _ h
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image_predAbove,
      Finset.mem_erase]
    rcases lt_trichotomy v j with hvj | rfl | hvj
    · have h₃ : ¬ j ≤ v := not_le.mpr hvj
      have h₄ : v.castSucc ≠ j.castSucc := fun heq => hvj.ne (Fin.castSucc_injective _ heq)
      simp [hvj.le, h₃, h₄]
    · have h₄ : v.succ ≠ v.castSucc := Fin.castSucc_lt_succ.ne'
      simp [h₁, h₂, h₄]
    · have h₃ : ¬ v ≤ j := not_le.mpr hvj
      have h₄ : v.succ ≠ j.castSucc := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at this
        have := hvj
        rw [Fin.lt_def] at this
        omega
      simp [hvj.le, h₃, h₄]

/-- `σ_j` is injective on a set of vertices missing `j` or `j + 1`. -/
lemma predAbove_injOn {n : ℕ} (j : Fin (n + 1)) {S : Finset (Fin (n + 2))}
    (hS : j.castSucc ∉ S ∨ j.succ ∉ S) : Set.InjOn j.predAbove S := by
  intro u hu u' hu' heq
  rw [Finset.mem_coe] at hu hu'
  generalize hv : j.predAbove u' = v at heq
  have h := (predAbove_eq_iff j u v).mp heq
  have h' := (predAbove_eq_iff j u' v).mp hv
  rcases h with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> rcases h' with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
  · exact h₃.symm
  · -- `u = v` and `u' = v + 1` force `v = j`, so `S` contains both `j` and `j + 1`
    obtain rfl : v = j := le_antisymm h₁ h₂
    rw [h₃] at hu'
    rcases hS with hS | hS <;> contradiction
  · obtain rfl : v = j := le_antisymm h₂ h₁
    rw [h₃] at hu'
    rcases hS with hS | hS <;> contradiction
  · exact h₃.symm

/-- When `U` contains `j` or `j + 1`, `P(σ_j) U` retains as many vertices as `U`. -/
lemma card_univ_sdiff_of_codegeneracy_eq_some {m n : ℕ} (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (h : (Finset.univ \ U).card = m + 1)
    (U' : Finset (Fin (n + 1))) (hU' : codegeneracy j U = some U') :
    (Finset.univ \ U').card = m + 1 := by
  rw [univ_sdiff_of_codegeneracy_eq_some j U U' hU', Finset.card_image_of_injOn, h]
  apply predAbove_injOn
  have hmem : j.castSucc ∈ U ∨ j.succ ∈ U := by
    by_contra hcon
    push Not at hcon
    rw [(codegeneracy_eq_none_iff j U).mpr hcon] at hU'
    simp at hU'
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact hmem

/-! ### Faces of a degenerate simplex -/

/-- The face `d_S : ⦋m⦌ ⟶ ⦋n⦌` of the simplex category, the image under
`SemiSimplexCategory.toSimplexCategory` of the morphism with image `S`; with its codomain and
domain written as objects of the simplex category, so that it composes with the codegeneracies
`SimplexCategory.σ`. -/
def faceHom {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SemiSimplexCategory.toSimplexCategory.map (SemiSimplexCategory.homOfFinset S h)

/-- The underlying monotone map of `d_S` is the order embedding enumerating `S`. -/
lemma faceHom_toOrderHom_apply {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1)
    (a : Fin (m + 1)) : (faceHom S h).toOrderHom a = S.orderEmbOfFin h a := by
  change (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homOfFinset S h)) a = _
  rw [SemiSimplexCategory.homEquiv_homOfFinset]

/-- The underlying monotone map of `σ_j ∘ f` is `σ_j` after `f`. -/
lemma comp_σ_toOrderHom_apply {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n + 1⦌) (j : Fin (n + 1)) (a : Fin (m + 1)) :
    (f ≫ SimplexCategory.σ j).toOrderHom a = j.predAbove (f.toOrderHom a) :=
  rfl

/-- For a simplicial set `X`, the face `d_U x` of the underlying semi-simplicial set is the
image of `x` under `d_{{0, …, n} ∖ U}` of the simplex category. -/
lemma deletedFace_toSemiSSet (X : SSet.{0}) {m n : ℕ} (x : X _⦋n⦌) (U : Finset (Fin (n + 1)))
    (h : (Finset.univ \ U).card = m + 1) :
    deletedFace (X := X.toSemiSSet) x U h = X.map (faceHom (Finset.univ \ U) h).op x :=
  rfl

/-- A face of `s_j y` is the image of `y` under the composite of the face with `σ_j`. -/
lemma deletedFace_σ_eq_map (X : SSet.{0}) {m n : ℕ} (y : X _⦋n⦌) (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (h : (Finset.univ \ U).card = m + 1) :
    deletedFace (X := X.toSemiSSet) (X.σ j y) U h =
      X.map (faceHom (Finset.univ \ U) h ≫ SimplexCategory.σ j).op y := by
  rw [op_comp, X.map_comp]
  rfl

/-- `eq:codegeneracies`, degenerate case: if `U` retains both `j` and `j + 1`, then
`d_U (s_j y)` is degenerate, since the composite `σ_j ∘ d_U` identifies two vertices and so
factors through a codegeneracy. -/
lemma deletedFace_σ_mem_degenerate (X : SSet.{0}) {m n : ℕ} (y : X _⦋n⦌) (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (h : (Finset.univ \ U).card = m + 1)
    (h₁ : j.castSucc ∉ U) (h₂ : j.succ ∉ U) :
    deletedFace (X := X.toSemiSSet) (X.σ j y) U h ∈ X.degenerate m := by
  -- `U` retains two vertices, so the face has dimension `m ≥ 1`
  obtain _ | m := m
  · exfalso
    have hsub : ({j.castSucc, j.succ} : Finset (Fin (n + 2))) ⊆ Finset.univ \ U := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [h₁, h₂]
    have hcard := Finset.card_le_card hsub
    rw [h, Finset.card_pair (Fin.castSucc_lt_succ).ne] at hcard
    omega
  rw [deletedFace_σ_eq_map]
  -- the composite `σ_j ∘ d_U` sends the positions of `j` and `j + 1` in `U` to the same vertex
  have hinj : ¬ Function.Injective
      (faceHom (Finset.univ \ U) h ≫ SimplexCategory.σ j).toOrderHom := by
    intro hinj
    have hmem₁ : j.castSucc ∈ Finset.univ \ U := by simp [h₁]
    have hmem₂ : j.succ ∈ Finset.univ \ U := by simp [h₂]
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ h] at hmem₁ hmem₂
    obtain ⟨a, ha⟩ := hmem₁
    obtain ⟨b, hb⟩ := hmem₂
    have hab : (faceHom (Finset.univ \ U) h ≫ SimplexCategory.σ j).toOrderHom a =
        (faceHom (Finset.univ \ U) h ≫ SimplexCategory.σ j).toOrderHom b := by
      rw [comp_σ_toOrderHom_apply, comp_σ_toOrderHom_apply, faceHom_toOrderHom_apply,
        faceHom_toOrderHom_apply, ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    obtain rfl := hinj hab
    exact Fin.castSucc_lt_succ.ne (ha.symm.trans hb)
  obtain ⟨i, θ', hθ'⟩ := SimplexCategory.eq_σ_comp_of_not_injective _ hinj
  rw [hθ', op_comp, X.map_comp]
  exact X.σ_mem_degenerate i _

/-- `eq:codegeneracies`, non-degenerate case: if `U` contains `j` or `j + 1`, then
`d_U (s_j y) = d_{U'} y` with `U' = P(σ_j) U`, since the composite `σ_j ∘ d_U` is the
order embedding whose image is the set of vertices retained by `U'`. -/
lemma deletedFace_σ_eq_deletedFace (X : SSet.{0}) {m n : ℕ} (y : X _⦋n⦌) (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (h : (Finset.univ \ U).card = m + 1)
    (U' : Finset (Fin (n + 1))) (hU' : codegeneracy j U = some U')
    (h' : (Finset.univ \ U').card = m + 1) :
    deletedFace (X := X.toSemiSSet) y U' h' =
      deletedFace (X := X.toSemiSSet) (X.σ j y) U h := by
  have hS' := univ_sdiff_of_codegeneracy_eq_some j U U' hU'
  have hinj :
      Set.InjOn j.predAbove ((Finset.univ \ U : Finset (Fin (n + 2))) : Set (Fin (n + 2))) := by
    apply predAbove_injOn
    have hmem : j.castSucc ∈ U ∨ j.succ ∈ U := by
      by_contra hcon
      push Not at hcon
      rw [(codegeneracy_eq_none_iff j U).mpr hcon] at hU'
      simp at hU'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact hmem
  -- `σ_j ∘ (orderEmbOfFin (univ \ U))` is strictly monotone with image `univ \ U'`
  have hsm : StrictMono (fun a => j.predAbove ((Finset.univ \ U).orderEmbOfFin h a)) := by
    refine Monotone.strictMono_of_injective
      (fun a b hab => Fin.predAbove_right_monotone j
        (((Finset.univ \ U).orderEmbOfFin h).monotone hab)) ?_
    intro a b hab
    exact ((Finset.univ \ U).orderEmbOfFin h).injective
      (hinj (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem _ h a))
        (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem _ h b)) hab)
  have hmem : ∀ a, j.predAbove ((Finset.univ \ U).orderEmbOfFin h a) ∈ Finset.univ \ U' := by
    intro a
    rw [hS']
    exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ h a)
  -- so the composite `σ_j ∘ d_U` is the face `d_{U'}`, as morphisms of the simplex category
  have hmor :
      faceHom (Finset.univ \ U') h' = faceHom (Finset.univ \ U) h ≫ SimplexCategory.σ j := by
    ext a : 3
    rw [comp_σ_toOrderHom_apply, faceHom_toOrderHom_apply, faceHom_toOrderHom_apply]
    exact (congrFun (Finset.orderEmbOfFin_unique h' hmem hsm) a).symm
  rw [deletedFace_σ_eq_map, ← hmor, deletedFace_toSemiSSet]

/-- For a simplicial set `X` and `y` an `n`-simplex, the faces of the degenerate simplex
`s_j y` are degenerate or are faces of `y`, according to whether the deleted vertices `U`
contain neither or at least one of `j`, `j + 1`; this is the simplicial identity behind
`eq:codegeneracies`. -/
theorem deletedFace_σ (X : SSet.{0}) {m n : ℕ} (y : X _⦋n⦌) (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (h : (Finset.univ \ U).card = m + 1) :
    (j.castSucc ∉ U ∧ j.succ ∉ U ∧
        deletedFace (X := X.toSemiSSet) (X.σ j y) U h ∈ X.degenerate m) ∨
      ((j.castSucc ∈ U ∨ j.succ ∈ U) ∧ ∀ (U' : Finset (Fin (n + 1))),
        codegeneracy j U = some U' → ∃ h' : (Finset.univ \ U').card = m + 1,
          deletedFace (X := X.toSemiSSet) y U' h' =
            deletedFace (X := X.toSemiSSet) (X.σ j y) U h) := by
  by_cases hmem : j.castSucc ∈ U ∨ j.succ ∈ U
  · refine Or.inr ⟨hmem, fun U' hU' => ?_⟩
    exact ⟨card_univ_sdiff_of_codegeneracy_eq_some j U h U' hU',
      deletedFace_σ_eq_deletedFace X y j U h U' hU' _⟩
  · push Not at hmem
    exact Or.inl ⟨hmem.1, hmem.2, deletedFace_σ_mem_degenerate X y j U h hmem.1 hmem.2⟩

/-! ### The terms of `(α ∪_i β)(s_j y)` -/

/-- A face `d_U x` does not depend on the proof of its dimension: evaluating a cochain on it
gives the same value for any two such proofs. -/
lemma apply_deletedFace_congr {X : SemiSSet.{0}} (α : Cochain X) {n : ℕ} (x : X _⦋n⦌ₛ)
    (U : Finset (Fin (n + 1))) {m₁ m₂ : ℕ} (h₁ : (Finset.univ \ U).card = m₁ + 1)
    (h₂ : (Finset.univ \ U).card = m₂ + 1) :
    α m₁ (deletedFace x U h₁) = α m₂ (deletedFace x U h₂) := by
  obtain rfl : m₁ = m₂ := by omega
  rfl

/-- A term of `(α ∪_i β)(s_j y)` with `P(σ_j) U = 0` vanishes for `α` normalized. -/
lemma faceTerm_σ_of_eq_none (X : SSet.{0}) {α : Cochain X.toSemiSSet}
    (hα : X.VanishesOnDegenerate α) {n : ℕ} (y : X _⦋n⦌) (j : Fin (n + 1))
    (U : Finset (Fin (n + 2))) (hU : codegeneracy j U = none) :
    faceTerm α (X.σ j y) U = 0 := by
  rw [codegeneracy_eq_none_iff] at hU
  unfold faceTerm
  split_ifs with hne
  · exact hα _ _ (deletedFace_σ_mem_degenerate X y j U _ hU.1 hU.2)
  · rfl

/-- A term of `(α ∪_i β)(s_j y)` with `P(σ_j) U = U'` is the term of `(α ∪_i β)(y)` for `U'`. -/
lemma faceTerm_σ_of_eq_some (X : SSet.{0}) (α : Cochain X.toSemiSSet) {n : ℕ} (y : X _⦋n⦌)
    (j : Fin (n + 1)) (U : Finset (Fin (n + 2))) (U' : Finset (Fin (n + 1)))
    (hU : codegeneracy j U = some U') :
    faceTerm α (X.σ j y) U = faceTerm α y U' := by
  have hS' := univ_sdiff_of_codegeneracy_eq_some j U U' hU
  by_cases hne : U = Finset.univ
  · -- `U = {0, …, n + 1}` forces `U' = {0, …, n}`, and both terms vanish
    subst hne
    have hU' : U' = Finset.univ := by
      rw [Finset.sdiff_self, Finset.image_empty, Finset.sdiff_eq_empty_iff_subset] at hS'
      exact Finset.univ_subset_iff.mp hS'
    rw [hU', faceTerm_univ α (X.σ j y), faceTerm_univ α y]
  · have hne' : U' ≠ Finset.univ := by
      intro hU'
      rw [hU', Finset.sdiff_self, eq_comm, Finset.image_eq_empty,
        Finset.sdiff_eq_empty_iff_subset] at hS'
      exact hne (Finset.univ_subset_iff.mp hS')
    have h := card_univ_sdiff_eq U hne
    have h' := card_univ_sdiff_of_codegeneracy_eq_some j U h U' hU
    rw [faceTerm_of_ne α (X.σ j y) hne rfl h, faceTerm_of_ne α y hne' (by
      have := card_univ_sdiff_eq U' hne'; omega) h',
      deletedFace_σ_eq_deletedFace X y j U h U' hU h']

/-! ### The codegeneracy criterion -/

/-- The product `α(d_{V'} y) β(d_{W'} y)` of two terms of `(α ∪_i β)(y)`, as a function of the
pair `(P(σ_j) V, P(σ_j) W)`, extended by `0` when one of `P(σ_j) V`, `P(σ_j) W` is `0`. -/
def optionTerm {X : SemiSSet.{0}} (α β : Cochain X) {n : ℕ} (y : X _⦋n⦌ₛ) :
    Option (DeletedVertices n) × Option (DeletedVertices n) → ZMod 2
  | (some V', some W') => faceTerm α y V' * faceTerm β y W'
  | _ => 0

lemma optionTerm_none_left {X : SemiSSet.{0}} (α β : Cochain X) {n : ℕ} (y : X _⦋n⦌ₛ)
    (w : Option (DeletedVertices n)) : optionTerm α β y (none, w) = 0 := by
  rcases w with _ | W' <;> rfl

lemma optionTerm_none_right {X : SemiSSet.{0}} (α β : Cochain X) {n : ℕ} (y : X _⦋n⦌ₛ)
    (v : Option (DeletedVertices n)) : optionTerm α β y (v, none) = 0 := by
  rcases v with _ | V' <;> rfl

/-- `(α ∪_i β)(s_j y)` for normalized `α, β`: the terms in which a factor is evaluated on a
degenerate face vanish, and the remaining terms are indexed by `P(σ_j)^{⊗2} Δ_i[n + 1]`. -/
lemma ofFamilyCup_σ (Δ : Family) (X : SSet.{0}) (i : ℕ) {α β : Cochain X.toSemiSSet}
    (hα : X.VanishesOnDegenerate α) (hβ : X.VanishesOnDegenerate β) {n : ℕ} (y : X _⦋n⦌)
    (j : Fin (n + 1)) :
    ofFamilyCup Δ X.toSemiSSet i α β (n + 1) (X.σ j y) =
      ∑ q, codegeneracyPush j (Δ i (n + 1)) q * optionTerm α β y (some q.1, some q.2) := by
  rw [ofFamilyCup_apply Δ i α β (n + 1) (X.σ j y)]
  -- each term is a term of `(α ∪_i β)(y)` indexed by the images of its deleted vertices
  have hterm : ∀ p : DeletedVertices (n + 1) × DeletedVertices (n + 1),
      Δ i (n + 1) p * (faceTerm α (X.σ j y) p.1 * faceTerm β (X.σ j y) p.2) =
        Δ i (n + 1) p * optionTerm α β y (codegeneracy j p.1, codegeneracy j p.2) := by
    rintro ⟨V, W⟩
    cases hV : codegeneracy j V with
    | none =>
      rw [faceTerm_σ_of_eq_none X hα y j V hV, zero_mul, mul_zero, optionTerm_none_left α β y,
        mul_zero]
    | some V' =>
      cases hW : codegeneracy j W with
      | none =>
        rw [faceTerm_σ_of_eq_none X hβ y j W hW, mul_zero, mul_zero, optionTerm_none_right α β y,
          mul_zero]
      | some W' =>
        rw [faceTerm_σ_of_eq_some X α y j V V' hV, faceTerm_σ_of_eq_some X β y j W W' hW]
        rfl
  rw [Finset.sum_congr rfl (fun p _ => hterm p),
    ← sum_pushforward_mul (fun p : DeletedVertices (n + 1) × DeletedVertices (n + 1) =>
      (codegeneracy j p.1, codegeneracy j p.2)) (Δ i (n + 1)) (optionTerm α β y)]
  -- the pairs with a `0` entry contribute nothing
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => (some q.1, some q.2)) (fun _ _ _ => Finset.mem_univ _)
    (fun q _ _ q' _ _ h => ?_) (fun b _ hb => ?_) (fun q _ _ => rfl)
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Option.some_injective _ h₁) (Option.some_injective _ h₂)
  · rcases b with ⟨_ | V', _ | W'⟩
    · exact absurd (by rw [optionTerm_none_left α β y, mul_zero]) hb
    · exact absurd (by rw [optionTerm_none_left α β y, mul_zero]) hb
    · exact absurd (by rw [optionTerm_none_right α β y, mul_zero]) hb
    · exact ⟨(V', W'), Finset.mem_univ _, hb, rfl⟩

/-- `l:simplicial_from_semisimplicial`, the direction used in the main theorem: a construction
whose coefficient family satisfies the codegeneracy criterion is simplicial. For `α, β`
normalized and `s_j y` a degenerate simplex, `(α ∪_i β)(s_j y)` is a sum indexed by the
summands of `P(σ_j)^{⊗2} Δ_i[n + 1] = 0`. -/
theorem isSimplicial_of_isSimplicial_toFamily (C : CupIConstruction)
    (h : IsSimplicial (toFamily C)) : C.IsSimplicial := by
  intro X i α β hα hβ n x hx
  -- a degenerate simplex has positive dimension and is `s_j y` for some `j`, `y`
  obtain _ | n := n
  · rw [X.degenerate_zero] at hx
    exact (Set.notMem_empty x hx).elim
  rw [X.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
  obtain ⟨j, y, rfl⟩ := hx
  rw [cup_eq_ofFamilyCup C X.toSemiSSet i, ofFamilyCup_σ (toFamily C) X i hα hβ y j, h i n j]
  simp

end LeanAxiomatic
