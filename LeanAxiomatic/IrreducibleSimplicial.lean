/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Irreducible

/-!
# Irreducibility implies simpliciality (`t:irreducible_implies_simplicial`)

Every irreducible semi-simplicial cup-i construction is simplicial, in the coefficient
form of `LeanAxiomatic/Main.lean`: an irreducible family satisfying the cup-i identity
satisfies the codegeneracy criterion `IsSimplicial`.

The paper presents this theorem as a second proof that the canonical construction is
simplicial, showing that the last claim of the main theorem follows from irreducibility
alone; its proof of the main theorem does not use it. The same holds here: no other file
depends on this one, and `main_theorem` proves the simpliciality of the canonical
construction directly (`isSimplicial_canonical`).

The proof follows the paper's. Write `τ` for the exchange of `j` and `j + 1`, acting on
subsets of `{0, …, n + 1}` (`swapAdjacent`).

* `coefficient_comparison` is `eq:coefficient_comparison`: for `X ∩ Y = {k}`,
  `⟨Δ_i[n+1]; X∖k ⊗ Y⟩ + ⟨Δ_i[n+1]; X ⊗ Y∖k⟩ = ⟨P(δ_k)^{⊗2} Δ_i[n]; X ⊗ Y⟩`.
  The paper writes the right-hand side as a coefficient of `Δ_i[n]`; here it is kept as a
  coefficient of the image under the coface, which is all the proof needs.
* `cofacePush_succ_swapAdjacent` replaces the paper's comparison of `σ_j` and `σ_{j+1}`:
  `P(δ_{j+1}) = τ ∘ P(δ_j)` on basis elements.
* `apply_swapAdjacent` is `eq:swap`: `⟨Δ_i[n+1]; V ⊗ W⟩ = ⟨Δ_i[n+1]; τV ⊗ τW⟩` when `j ∈ V`,
  `j + 1 ∈ W` and `V ∩ W = ∅`.
* `isSimplicial_of_isIrreducible` is the theorem: the summands of `Δ_i[n+1]` not killed
  by `P(σ_j)^{⊗2}` are exchanged in pairs by `τ`, with the same image.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### The exchange of `j` and `j + 1` -/

/-- `τU`, where `τ` exchanges `j` and `j + 1` in `{0, …, n + 1}`. -/
def swapAdjacent (j : Fin (n + 1)) (U : DeletedVertices (n + 1)) : DeletedVertices (n + 1) :=
  U.map (Equiv.swap j.castSucc j.succ).toEmbedding

/-- `x ∈ τU` exactly when `τx ∈ U`. -/
lemma mem_swapAdjacent {j : Fin (n + 1)} {U : DeletedVertices (n + 1)} {x : Fin (n + 2)} :
    x ∈ swapAdjacent j U ↔ Equiv.swap j.castSucc j.succ x ∈ U := by
  rw [swapAdjacent, Finset.mem_map_equiv, Equiv.symm_swap]

/-- `j ∈ τU` exactly when `j + 1 ∈ U`. -/
lemma castSucc_mem_swapAdjacent {j : Fin (n + 1)} {U : DeletedVertices (n + 1)} :
    j.castSucc ∈ swapAdjacent j U ↔ j.succ ∈ U := by
  rw [mem_swapAdjacent, Equiv.swap_apply_left]

/-- `j + 1 ∈ τU` exactly when `j ∈ U`. -/
lemma succ_mem_swapAdjacent {j : Fin (n + 1)} {U : DeletedVertices (n + 1)} :
    j.succ ∈ swapAdjacent j U ↔ j.castSucc ∈ U := by
  rw [mem_swapAdjacent, Equiv.swap_apply_right]

/-- For `x` other than `j` and `j + 1`, `x ∈ τU` exactly when `x ∈ U`. -/
lemma mem_swapAdjacent_of_ne {j : Fin (n + 1)} {U : DeletedVertices (n + 1)} {x : Fin (n + 2)}
    (h₀ : x ≠ j.castSucc) (h₁ : x ≠ j.succ) : x ∈ swapAdjacent j U ↔ x ∈ U := by
  rw [mem_swapAdjacent, Equiv.swap_apply_of_ne_of_ne h₀ h₁]

/-- `ττU = U`. -/
lemma swapAdjacent_swapAdjacent (j : Fin (n + 1)) (U : DeletedVertices (n + 1)) :
    swapAdjacent j (swapAdjacent j U) = U := by
  ext x
  rw [mem_swapAdjacent, mem_swapAdjacent, Equiv.swap_apply_self]

/-- `τ` is injective on subsets. -/
lemma swapAdjacent_injective (j : Fin (n + 1)) :
    Function.Injective (swapAdjacent (n := n) j) :=
  Finset.map_injective _

/-- `τU` and `τV` are disjoint exactly when `U` and `V` are. -/
lemma disjoint_swapAdjacent {j : Fin (n + 1)} {U V : DeletedVertices (n + 1)} :
    Disjoint (swapAdjacent j U) (swapAdjacent j V) ↔ Disjoint U V :=
  Finset.disjoint_map _

/-- `τU = U` when `U` contains both or neither of `j`, `j + 1`. -/
lemma swapAdjacent_eq_self {j : Fin (n + 1)} {U : DeletedVertices (n + 1)}
    (h : j.castSucc ∈ U ↔ j.succ ∈ U) : swapAdjacent j U = U := by
  ext x
  rcases eq_or_ne x j.castSucc with rfl | h₀
  · rw [castSucc_mem_swapAdjacent, h]
  rcases eq_or_ne x j.succ with rfl | h₁
  · rw [succ_mem_swapAdjacent, h]
  · exact mem_swapAdjacent_of_ne h₀ h₁

/-- If `j ∈ U` and `j + 1 ∉ U` then `τU ∖ (j + 1) = U ∖ j`. -/
lemma swapAdjacent_erase_succ {j : Fin (n + 1)} {U : DeletedVertices (n + 1)}
    (h₁ : j.succ ∉ U) : (swapAdjacent j U).erase j.succ = U.erase j.castSucc := by
  ext x
  rw [Finset.mem_erase, Finset.mem_erase]
  rcases eq_or_ne x j.castSucc with rfl | hx₀
  · rw [castSucc_mem_swapAdjacent]
    exact ⟨fun h => absurd h.2 h₁, fun h => absurd rfl h.1⟩
  rcases eq_or_ne x j.succ with rfl | hx₁
  · exact ⟨fun h => absurd rfl h.1, fun h => absurd h.2 h₁⟩
  · rw [mem_swapAdjacent_of_ne hx₀ hx₁]
    exact ⟨fun h => ⟨hx₀, h.2⟩, fun h => ⟨hx₁, h.2⟩⟩

/-- If `j + 1 ∈ U` and `j ∉ U` then `τU ∖ j = U ∖ (j + 1)`. -/
lemma swapAdjacent_erase_castSucc {j : Fin (n + 1)} {U : DeletedVertices (n + 1)}
    (h₀ : j.castSucc ∉ U) : (swapAdjacent j U).erase j.castSucc = U.erase j.succ := by
  ext x
  rw [Finset.mem_erase, Finset.mem_erase]
  rcases eq_or_ne x j.succ with rfl | hx₁
  · rw [succ_mem_swapAdjacent]
    exact ⟨fun h => absurd h.2 h₀, fun h => absurd rfl h.1⟩
  rcases eq_or_ne x j.castSucc with rfl | hx₀
  · exact ⟨fun h => absurd rfl h.1, fun h => absurd h.2 h₀⟩
  · rw [mem_swapAdjacent_of_ne hx₀ hx₁]
    exact ⟨fun h => ⟨hx₁, h.2⟩, fun h => ⟨hx₀, h.2⟩⟩

/-- `P(σ_j)(τU) = P(σ_j)(U)`, by inspection of `eq:codegeneracies`. -/
lemma codegeneracy_swapAdjacent (j : Fin (n + 1)) (U : DeletedVertices (n + 1)) :
    codegeneracy j (swapAdjacent j U) = codegeneracy j U := by
  by_cases h₀ : j.castSucc ∈ U <;> by_cases h₁ : j.succ ∈ U
  · rw [swapAdjacent_eq_self (iff_of_true h₀ h₁)]
  · -- `j ∈ U`, `j + 1 ∉ U`: `τU` contains `j + 1`, and `τU ∖ (j + 1) = U ∖ j`
    rw [codegeneracy, ite_eq_left (succ_mem_swapAdjacent.mpr h₀), swapAdjacent_erase_succ h₁,
      codegeneracy, ite_eq_right h₁, ite_eq_left h₀]
  · -- `j + 1 ∈ U`, `j ∉ U`: `τU` contains `j` and not `j + 1`, and `τU ∖ j = U ∖ (j + 1)`
    rw [codegeneracy, ite_eq_right (fun h => h₀ (succ_mem_swapAdjacent.mp h)),
      ite_eq_left (castSucc_mem_swapAdjacent.mpr h₁), swapAdjacent_erase_castSucc h₀,
      codegeneracy, ite_eq_left h₁]
  · rw [swapAdjacent_eq_self (iff_of_false h₀ h₁)]

/-- If `P(σ_j) U ≠ 0` then `U` contains `j` or `j + 1`. -/
lemma codegeneracy_eq_some_imp {j : Fin (n + 1)} {U : DeletedVertices (n + 1)}
    {U' : DeletedVertices n} (h : codegeneracy j U = some U') :
    j.castSucc ∈ U ∨ j.succ ∈ U := by
  by_contra hne
  rw [not_or] at hne
  rw [codegeneracy, ite_eq_right hne.2, ite_eq_right hne.1] at h
  exact Option.some_ne_none U' h.symm

/-! ### Cofaces -/

/-- `τ ∘ δ_j = δ_{j+1}`, for the cofaces `δ_j, δ_{j+1} : [n] → [n + 1]`. -/
lemma swap_succAbove (j a : Fin (n + 1)) :
    Equiv.swap j.castSucc j.succ (j.castSucc.succAbove a) = j.succ.succAbove a := by
  rcases lt_trichotomy a j with h | rfl | h
  · -- `a < j`: both cofaces fix `a`
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h),
      Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr h)
        Fin.castSucc_lt_succ)]
    refine Equiv.swap_apply_of_ne_of_ne (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mpr h))
      (ne_of_lt (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr h) Fin.castSucc_lt_succ))
  · -- `a = j`: `δ_j(j) = j + 1` and `δ_{j+1}(j) = j`
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Equiv.swap_apply_right]
  · -- `a > j`: both cofaces send `a` to `a + 1`
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h.le),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr h)]
    refine Equiv.swap_apply_of_ne_of_ne
      (ne_of_gt (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr h) Fin.castSucc_lt_succ))
      (ne_of_gt (Fin.succ_lt_succ_iff.mpr h))

/-- `P(δ_{j+1})(A) = τ P(δ_j)(A)`. -/
lemma coface_succ (j : Fin (n + 1)) (A : DeletedVertices n) :
    coface j.succ A = swapAdjacent j (coface j.castSucc A) := by
  ext x
  rw [mem_swapAdjacent]
  simp only [coface, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl (Equiv.swap_apply_right _ _)
    · exact Or.inr ⟨a, ha, by rw [← swap_succAbove, Equiv.swap_apply_self]⟩
  · rintro (h | ⟨a, ha, h⟩)
    · exact Or.inl (by rw [← Equiv.swap_apply_self j.castSucc j.succ x, h,
        Equiv.swap_apply_left])
    · exact Or.inr ⟨a, ha, by rw [← swap_succAbove, h, Equiv.swap_apply_self]⟩

/-- `⟨P(δ_{j+1})^{⊗2} ζ; τX ⊗ τY⟩ = ⟨P(δ_j)^{⊗2} ζ; X ⊗ Y⟩`. -/
lemma cofacePush_succ_swapAdjacent (j : Fin (n + 1)) (ζ : TensorChain n)
    (X Y : DeletedVertices (n + 1)) :
    cofacePush j.succ ζ (swapAdjacent j X, swapAdjacent j Y) =
      cofacePush j.castSucc ζ (X, Y) := by
  unfold cofacePush pushforward
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, coface_succ,
    (swapAdjacent_injective j).eq_iff]

/-- Every basis element in the image of `P(δ_m)^{⊗2}` has `m` in its first factor. -/
lemma cofacePush_apply_of_notMem_left {m : Fin (n + 2)} (ζ : TensorChain n)
    {X : DeletedVertices (n + 1)} (Y : DeletedVertices (n + 1)) (h : m ∉ X) :
    cofacePush m ζ (X, Y) = 0 := by
  refine Finset.sum_eq_zero (fun p hp => absurd ?_ h)
  rw [← (Prod.mk.inj (Finset.mem_filter.mp hp).2).1]
  exact Finset.mem_insert_self _ _

/-- Every basis element in the image of `P(δ_m)^{⊗2}` has `m` in its second factor. -/
lemma cofacePush_apply_of_notMem_right {m : Fin (n + 2)} (ζ : TensorChain n)
    (X : DeletedVertices (n + 1)) {Y : DeletedVertices (n + 1)} (h : m ∉ Y) :
    cofacePush m ζ (X, Y) = 0 := by
  refine Finset.sum_eq_zero (fun p hp => absurd ?_ h)
  rw [← (Prod.mk.inj (Finset.mem_filter.mp hp).2).2]
  exact Finset.mem_insert_self _ _

/-- In the proof of `t:irreducible_implies_simplicial`: "`P(δ_m)^{⊗2}(A ⊗ B) = X ⊗ Y`
forces `m = k`", for `X ∩ Y = {k}`. -/
lemma faceSum_apply_of_inter_eq_singleton (ζ : TensorChain n) {X Y : DeletedVertices (n + 1)}
    {k : Fin (n + 2)} (hk : X ∩ Y = {k}) : faceSum ζ (X, Y) = cofacePush k ζ (X, Y) := by
  rw [faceSum, Finset.sum_apply]
  refine Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun m _ hmk => ?_)
  by_cases hX : m ∈ X
  · refine cofacePush_apply_of_notMem_right ζ X (fun hY => hmk ?_)
    exact Finset.mem_singleton.mp (hk ▸ Finset.mem_inter.mpr ⟨hX, hY⟩)
  · exact cofacePush_apply_of_notMem_left ζ Y hX

/-! ### The theorem -/

variable {Δ : Family}

/-- `eq:coefficient_comparison`: for an irreducible cup-i construction and a basis element
`X ⊗ Y` with `X ∩ Y = {k}`,
`⟨Δ_i[n+1]; X∖k ⊗ Y⟩ + ⟨Δ_i[n+1]; X ⊗ Y∖k⟩ = ⟨P(δ_k)^{⊗2} Δ_i[n]; X ⊗ Y⟩`.
This is the coefficient of `X ⊗ Y` in `eq:reducible_part`, `π_red(∂Δ_i[n+1]) = Δ_i∂[n+1]`. -/
lemma coefficient_comparison (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ) (i : ℕ)
    {X Y : DeletedVertices (n + 1)} {k : Fin (n + 2)} (hk : X ∩ Y = {k}) :
    Δ i (n + 1) (X.erase k, Y) + Δ i (n + 1) (X, Y.erase k) = cofacePush k (Δ i n) (X, Y) := by
  have hkXY : k ∈ X ∧ k ∈ Y := Finset.mem_inter.mp (hk ▸ Finset.mem_singleton_self k)
  have hnd : ¬ Disjoint X Y := fun h => Finset.disjoint_left.mp h hkXY.1 hkXY.2
  -- `(1 + T)Δ_{i-1}[n+1]` is a sum of irreducible basis elements
  have hprev : IsIrreducibleChain (Δ.prev i (n + 1)) := by
    cases i with
    | zero => exact IsIrreducibleChain.zero
    | succ i => exact hirr i (n + 1)
  have hsym : symmetrize (Δ.prev i (n + 1)) (X, Y) = 0 := by
    by_contra hne
    exact hnd (hprev.symmetrize X Y hne)
  -- the ordinary and augmented boundaries of `Δ_i[n+1]` agree at the reducible `X ⊗ Y`
  have hbd : tensorBoundary (Δ i (n + 1)) (X, Y) = augmentedBoundary (Δ i (n + 1)) (X, Y) := by
    have h := congrFun (reduciblePart_tensorBoundary_eq (ζ := Δ i (n + 1))
      (fun V W hVW => by have := hΔ.graded i (n + 1) V W hVW; omega)) (X, Y)
    simpa only [reduciblePart, hnd, ite_false] using h
  -- the cup-i identity at `X ⊗ Y`
  have hid := congrFun (hΔ.identity i (n + 1)) (X, Y)
  rw [Pi.add_apply, hsym, hbd, augmentedBoundary_apply_of_inter_eq_singleton (hirr i (n + 1))
    X Y k hk, CharTwo.add_eq_zero] at hid
  rw [hid]
  exact faceSum_apply_of_inter_eq_singleton (Δ i n) hk

/-- `eq:swap`: for an irreducible cup-i construction, `j ∈ V`, `j + 1 ∈ W` and
`V ∩ W = ∅`, `⟨Δ_i[n+1]; V ⊗ W⟩ = ⟨Δ_i[n+1]; τV ⊗ τW⟩`. -/
lemma apply_swapAdjacent (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ) (i : ℕ)
    {j : Fin (n + 1)} {V W : DeletedVertices (n + 1)} (hV : j.castSucc ∈ V) (hW : j.succ ∈ W)
    (hVW : Disjoint V W) :
    Δ i (n + 1) (V, W) = Δ i (n + 1) (swapAdjacent j V, swapAdjacent j W) := by
  have hab : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
  have hV₁ : j.succ ∉ V := fun h => Finset.disjoint_left.mp hVW h hW
  have hW₀ : j.castSucc ∉ W := fun h => Finset.disjoint_left.mp hVW hV h
  -- `W ∪ {j}` meets `V` in `{j}` and `τV` in `{j + 1}`
  have h₁ : V ∩ insert j.castSucc W = {j.castSucc} := by
    ext x
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.2.elim id (fun hx => absurd hx (Finset.disjoint_left.mp hVW h.1)),
      fun h => ⟨h ▸ hV, Or.inl h⟩⟩
  have h₂ : swapAdjacent j V ∩ insert j.castSucc W = {j.succ} := by
    ext x
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxV, hx | hxW⟩
      · rw [hx, castSucc_mem_swapAdjacent] at hxV
        exact absurd hxV hV₁
      · by_contra hx₁
        have hx₀ : x ≠ j.castSucc := fun h => hW₀ (h ▸ hxW)
        exact Finset.disjoint_left.mp hVW ((mem_swapAdjacent_of_ne hx₀ hx₁).mp hxV) hxW
    · rintro rfl
      exact ⟨succ_mem_swapAdjacent.mpr hV, Or.inr hW⟩
  -- `(W ∪ {j}) ∖ (j + 1) = τW`, and `W ∪ {j}` is fixed by `τ`
  have h₃ : (insert j.castSucc W).erase j.succ = swapAdjacent j W := by
    ext x
    rw [Finset.mem_erase, Finset.mem_insert]
    rcases eq_or_ne x j.castSucc with rfl | hx₀
    · rw [castSucc_mem_swapAdjacent]
      exact ⟨fun _ => hW, fun _ => ⟨hab, Or.inl rfl⟩⟩
    rcases eq_or_ne x j.succ with rfl | hx₁
    · rw [succ_mem_swapAdjacent]
      exact ⟨fun h => absurd rfl h.1, fun h => absurd h hW₀⟩
    · rw [mem_swapAdjacent_of_ne hx₀ hx₁]
      exact ⟨fun h => h.2.elim (fun h' => absurd h' hx₀) id, fun h => ⟨hx₁, Or.inr h⟩⟩
  have h₄ : swapAdjacent j (insert j.castSucc W) = insert j.castSucc W :=
    swapAdjacent_eq_self (iff_of_true (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hW))
  -- `eq:coefficient_comparison` at `V ⊗ (W ∪ {j})` and at `τV ⊗ (W ∪ {j})`
  have e₁ := coefficient_comparison hΔ hirr i h₁
  have e₂ := coefficient_comparison hΔ hirr i h₂
  rw [Finset.erase_insert hW₀] at e₁
  rw [swapAdjacent_erase_succ hV₁, h₃] at e₂
  -- the right-hand sides agree, because `P(δ_{j+1}) = τ ∘ P(δ_j)`
  have e₃ : cofacePush j.succ (Δ i n) (swapAdjacent j V, insert j.castSucc W) =
      cofacePush j.castSucc (Δ i n) (V, insert j.castSucc W) := by
    rw [← cofacePush_succ_swapAdjacent, h₄]
  rw [e₃, ← e₁] at e₂
  exact (add_left_cancel e₂).symm

/-- `eq:swap` in both cases: for an irreducible cup-i construction and a basis element
`V ⊗ W` with `V ∩ W = ∅` not killed by `P(σ_j)^{⊗2}`,
`⟨Δ_i[n+1]; τV ⊗ τW⟩ = ⟨Δ_i[n+1]; V ⊗ W⟩`. -/
lemma apply_swapAdjacent_of_disjoint (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ)
    (i : ℕ) {j : Fin (n + 1)} {V W : DeletedVertices (n + 1)}
    (hV : j.castSucc ∈ V ∨ j.succ ∈ V) (hW : j.castSucc ∈ W ∨ j.succ ∈ W)
    (hVW : Disjoint V W) :
    Δ i (n + 1) (swapAdjacent j V, swapAdjacent j W) = Δ i (n + 1) (V, W) := by
  rcases hV with hV | hV <;> rcases hW with hW | hW
  · exact absurd hW (Finset.disjoint_left.mp hVW hV)
  · exact (apply_swapAdjacent hΔ hirr i hV hW hVW).symm
  · -- `j + 1 ∈ V`, `j ∈ W`: the first case applied to `τV ⊗ τW`
    have h := apply_swapAdjacent hΔ hirr i (castSucc_mem_swapAdjacent.mpr hV)
      (succ_mem_swapAdjacent.mpr hW) (disjoint_swapAdjacent.mpr hVW)
    rw [swapAdjacent_swapAdjacent, swapAdjacent_swapAdjacent] at h
    exact h
  · exact absurd hW (Finset.disjoint_left.mp hVW hV)

/-- **Irreducibility implies simpliciality** (`t:irreducible_implies_simplicial`), in
coefficient form: every irreducible semi-simplicial cup-i construction satisfies the
codegeneracy criterion of `l:simplicial_from_semisimplicial`. -/
theorem isSimplicial_of_isIrreducible (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ) :
    IsSimplicial Δ := by
  intro i n j
  funext q
  -- the coefficient of `q` in `P(σ_j)^{⊗2} Δ_i[n+1]` is the sum of the coefficients of the
  -- basis elements `V ⊗ W` with image `q`; `τ` exchanges them in pairs
  change ∑ p ∈ Finset.univ.filter (fun p : DeletedVertices (n + 1) × DeletedVertices (n + 1) =>
    (codegeneracy j p.1, codegeneracy j p.2) = (some q.1, some q.2)), Δ i (n + 1) p = 0
  -- for a basis element with image `q`, both factors contain `j` or `j + 1`
  have hmem : ∀ p ∈ Finset.univ.filter
      (fun p : DeletedVertices (n + 1) × DeletedVertices (n + 1) =>
        (codegeneracy j p.1, codegeneracy j p.2) = (some q.1, some q.2)),
      (j.castSucc ∈ p.1 ∨ j.succ ∈ p.1) ∧ (j.castSucc ∈ p.2 ∨ j.succ ∈ p.2) := by
    intro p hp
    have h := Prod.mk.inj (Finset.mem_filter.mp hp).2
    exact ⟨codegeneracy_eq_some_imp h.1, codegeneracy_eq_some_imp h.2⟩
  refine Finset.sum_involution (fun p _ => (swapAdjacent j p.1, swapAdjacent j p.2))
    (fun p hp => ?_) (fun p hp hne => ?_) (fun p hp => ?_) (fun p _ => ?_)
  · -- the two paired coefficients are equal, so their sum vanishes in `F₂`
    obtain ⟨V, W⟩ := p
    rw [CharTwo.add_eq_zero]
    by_cases hVW : Disjoint V W
    · exact (apply_swapAdjacent_of_disjoint hΔ hirr i (hmem _ hp).1 (hmem _ hp).2 hVW).symm
    · -- both are reducible basis elements, with coefficient `0`
      have h₁ : Δ i (n + 1) (V, W) = 0 := by
        by_contra hne
        exact hVW (hirr _ _ _ _ hne)
      have h₂ : Δ i (n + 1) (swapAdjacent j V, swapAdjacent j W) = 0 := by
        by_contra hne
        exact hVW (disjoint_swapAdjacent.mp (hirr _ _ _ _ hne))
      rw [h₁, h₂]
  · -- a summand of `Δ_i[n+1]` with image `q` is not fixed: `τ` moves `j` or `j + 1`
    -- from one factor to the other
    obtain ⟨V, W⟩ := p
    intro heq
    have hVW : Disjoint V W := hirr _ _ _ _ hne
    obtain ⟨hV, hW⟩ := Prod.mk.inj heq
    have hV' : j.castSucc ∈ V ∧ j.succ ∈ V := by
      rcases (hmem _ hp).1 with h | h
      · exact ⟨h, by rw [← hV]; exact succ_mem_swapAdjacent.mpr h⟩
      · exact ⟨by rw [← hV]; exact castSucc_mem_swapAdjacent.mpr h, h⟩
    rcases (hmem _ hp).2 with h | h
    · exact Finset.disjoint_left.mp hVW hV'.1 h
    · exact Finset.disjoint_left.mp hVW hV'.2 h
  · -- `τV ⊗ τW` has the same image `q`
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [codegeneracy_swapAdjacent, codegeneracy_swapAdjacent]
    exact hp.2
  · -- `τ` is an involution
    exact Prod.ext (swapAdjacent_swapAdjacent j p.1) (swapAdjacent_swapAdjacent j p.2)

end LeanAxiomatic
