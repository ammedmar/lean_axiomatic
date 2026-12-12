/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.CanonicalIdentity

/-!
# Existence (`sec/existence.tex`)

Theorem `t:existence`: the canonical construction is a simplicial, non-zero,
irreducible and free cup-i construction.
-/

namespace LeanAxiomatic

/-- The canonical elements form a cup-i construction (`sec/existence.tex`, via
`medina2025fast_sq`, Theorem 10). -/
theorem isCupIConstruction_canonical : IsCupIConstruction canonical where
  graded := canonical_graded
  identity := canonical_identity

/-- `t:existence`: the canonical construction is non-zero. -/
theorem isNonzero_canonical : IsNonzero canonical := by
  -- `Δᶜⁿ_0[0] = ∅ ⊗ ∅ ≠ 0`
  refine ⟨0, 0, fun h => ?_⟩
  have h' := congrFun h (∅, ∅)
  rw [canonical_self, tensor_apply, ite_eq_left rfl, Pi.zero_apply] at h'
  exact one_ne_zero h'

/-- `t:existence`: the canonical construction is irreducible. -/
theorem isIrreducible_canonical : IsIrreducible canonical := by
  intro i n V W h
  -- a summand `V ⊗ W` is `U^0 ⊗ U^1`, and `U^0 ∩ U^1 = ∅`
  obtain ⟨-, h₀, h₁⟩ := of_canonical_ne_zero h
  have hdisj := disjoint_parityPart_zero_one (V ∪ W)
  rwa [h₀, h₁] at hdisj

/-- `t:existence`: the canonical construction is free. -/
theorem isFree_canonical : IsFree canonical := by
  intro i n hin V W hVW
  -- `V ⊗ W` is `U^0 ⊗ U^1` for `U = V ∪ W ∈ P^n_{n-i}`, which is non-empty since `i ≠ n`
  obtain ⟨hcard, h₀, h₁⟩ := of_canonical_ne_zero hVW
  have hne : (V ∪ W).Nonempty := Finset.card_pos.mp (by omega)
  -- if `W ⊗ V` were also a summand, `(U^1, U^0)` would be `(U'^0, U'^1)` for `U' = W ∪ V`
  rw [canonical_apply, ite_eq_right]
  rintro ⟨-, h₀', h₁'⟩
  refine paritySplit_swap_ne hne (U' := W ∪ V) ?_
  simp only [paritySplit, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨h₁.trans h₀'.symm, h₀.trans h₁'.symm⟩

/-- In the proof of `t:existence`: if `j, j + 1 ∈ U` then `ind_U(j) = ind_U(j + 1)`.
(Only `j ∈ U` is needed: it makes the position of `j + 1` one more than that
of `j`.) -/
lemma indexParity_succ {n : ℕ} (U : DeletedVertices (n + 1)) (j : Fin (n + 1))
    (h₀ : j.castSucc ∈ U) :
    indexParity U j.castSucc = indexParity U j.succ := by
  -- the elements of `U` below `j + 1` are those below `j`, together with `j` itself
  have hfilter : U.filter (· < j.succ) = insert j.castSucc (U.filter (· < j.castSucc)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨hv, hlt⟩
      by_cases hvj : v = j.castSucc
      · exact Or.inl hvj
      · have hne : v.val ≠ j.val := fun h => hvj (Fin.ext (by rw [Fin.val_castSucc]; exact h))
        exact Or.inr ⟨hv, by omega⟩
    · rintro (rfl | ⟨hv, hlt⟩)
      · exact ⟨h₀, by simp [Fin.val_castSucc]⟩
      · exact ⟨hv, by omega⟩
  -- so the position of `j + 1` is one more than that of `j`
  have hpos : position U j.succ = position U j.castSucc + 1 := by
    have hnot : j.castSucc ∉ U.filter (· < j.castSucc) := by simp
    rw [position, position, hfilter, Finset.card_insert_of_notMem hnot]
    omega
  -- and `(j + 1) + (pos + 1)` has the parity of `j + pos`
  rw [indexParity, indexParity, hpos, Fin.val_succ, Fin.val_castSucc]
  omega

/-- In the proof of `t:existence`: `P(σ_j)` sends a basis element containing
neither `j` nor `j + 1` to zero. -/
lemma codegeneracy_eq_none {n : ℕ} (j : Fin (n + 1)) (U : DeletedVertices (n + 1))
    (h₀ : j.castSucc ∉ U) (h₁ : j.succ ∉ U) : codegeneracy j U = none := by
  simp [codegeneracy, h₀, h₁]

/-- In the proof of `t:existence`: for a summand `U^0 ⊗ U^1` of a canonical element,
`P(σ_j)` kills `U^0` or `U^1`. If `j ∉ U` or `j + 1 ∉ U`, the factor not
containing the other one of `j, j + 1` is killed; if `j, j + 1 ∈ U`, they have
the same index, so both lie in `U^0` or both in `U^1`. -/
lemma codegeneracy_parityPart_eq_none {n : ℕ} (j : Fin (n + 1)) (U : DeletedVertices (n + 1)) :
    codegeneracy j (parityPart U 0) = none ∨ codegeneracy j (parityPart U 1) = none := by
  have hmem : ∀ (ε : ℕ) (u : Fin (n + 2)), u ∈ parityPart U ε ↔ u ∈ U ∧ indexParity U u = ε := by
    intro ε u
    exact Finset.mem_filter
  -- an element of `U` lies in `U^0` or in `U^1`, and never in both
  have hparity : ∀ u ∈ U, (u ∈ parityPart U 0 ∧ u ∉ parityPart U 1) ∨
      (u ∉ parityPart U 0 ∧ u ∈ parityPart U 1) := by
    intro u hu
    rcases Nat.mod_two_eq_zero_or_one (u.val + position U u) with h | h
    · exact Or.inl ⟨(hmem 0 u).mpr ⟨hu, h⟩, fun h' => by simp_all [indexParity]⟩
    · exact Or.inr ⟨fun h' => by simp_all [indexParity], (hmem 1 u).mpr ⟨hu, h⟩⟩
  have hnot : ∀ (ε : ℕ) (u : Fin (n + 2)), u ∉ U → u ∉ parityPart U ε :=
    fun ε u hu h => hu ((hmem ε u).mp h).1
  by_cases h₀ : j.castSucc ∈ U <;> by_cases h₁ : j.succ ∈ U
  · -- `j, j + 1 ∈ U`: they have the same index, so they lie in the same part
    have hind := indexParity_succ U j h₀
    rcases hparity _ h₀ with ⟨hj₀, hj₁⟩ | ⟨hj₀, hj₁⟩
    · refine Or.inr (codegeneracy_eq_none j _ hj₁ fun h => ?_)
      have := ((hmem 1 _).mp h).2
      rw [← hind] at this
      exact hj₁ ((hmem 1 _).mpr ⟨h₀, this⟩)
    · refine Or.inl (codegeneracy_eq_none j _ hj₀ fun h => ?_)
      have := ((hmem 0 _).mp h).2
      rw [← hind] at this
      exact hj₀ ((hmem 0 _).mpr ⟨h₀, this⟩)
  · -- `j ∈ U`, `j + 1 ∉ U`: the part not containing `j` contains neither
    rcases hparity _ h₀ with ⟨-, hj₁⟩ | ⟨hj₀, -⟩
    · exact Or.inr (codegeneracy_eq_none j _ hj₁ (hnot 1 _ h₁))
    · exact Or.inl (codegeneracy_eq_none j _ hj₀ (hnot 0 _ h₁))
  · -- `j ∉ U`, `j + 1 ∈ U`: the part not containing `j + 1` contains neither
    rcases hparity _ h₁ with ⟨-, hj₁⟩ | ⟨hj₀, -⟩
    · exact Or.inr (codegeneracy_eq_none j _ (hnot 1 _ h₀) hj₁)
    · exact Or.inl (codegeneracy_eq_none j _ (hnot 0 _ h₀) hj₀)
  · -- neither is in `U`
    exact Or.inl (codegeneracy_eq_none j _ (hnot 0 _ h₀) (hnot 0 _ h₁))

/-- `t:existence`: the canonical construction is simplicial, i.e. satisfies the
codegeneracy criterion `l:simplicial_from_semisimplicial`. -/
theorem isSimplicial_canonical : IsSimplicial canonical := by
  intro i n j
  funext q
  simp only [codegeneracyPush, pushforward, Pi.zero_apply]
  -- no summand of `Δᶜⁿ_i[n+1]` is sent by `P(σ_j)^{⊗2}` to a non-zero basis element
  refine Finset.sum_eq_zero (fun p hp => ?_)
  rw [Finset.mem_filter, Prod.mk.injEq] at hp
  by_contra hne
  obtain ⟨V, W⟩ := p
  obtain ⟨-, h₀, h₁⟩ := of_canonical_ne_zero hne
  rcases codegeneracy_parityPart_eq_none j (V ∪ W) with h | h
  · rw [h₀] at h
    exact Option.some_ne_none _ (h.symm.trans hp.2.1).symm
  · rw [h₁] at h
    exact Option.some_ne_none _ (h.symm.trans hp.2.2).symm

end LeanAxiomatic
