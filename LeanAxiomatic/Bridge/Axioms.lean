import LeanAxiomatic.Bridge.Correspondence

/-!
# The axioms in coefficient form (`l:dual_axioms`)

The axioms of `s:statement` on a construction `C` are equivalent to the
coefficient-form predicates of `LeanAxiomatic/Main.lean` on `toFamily C`, and
isomorphisms of constructions are the twists `Δ'_i[n] = T^{ε_i} Δ_i[n]`.
-/

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-- Non-zero constructions have non-zero coefficient families: the products on `X` are
determined by the family through `ofFamily_toFamily`. -/
theorem isNonzero_iff (C : CupIConstruction) : C.IsNonzero ↔ IsNonzero (toFamily C) := by
  constructor
  · -- a non-zero product has a non-zero coefficient in its formula
    rintro ⟨X, i, α, β, h⟩
    rw [cup_eq_ofFamilyCup] at h
    obtain ⟨n, hn⟩ := Function.ne_iff.mp h
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
    rw [ofFamilyCup_apply] at hx
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨i, n, fun h0 => hp (by rw [h0, Pi.zero_apply, zero_mul])⟩
  · -- a non-zero coefficient is the value of a product of basis cochains
    rintro ⟨i, n, h⟩
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    exact ⟨Δₛ[n], i, stdSimplex.basisCochain n p.1, stdSimplex.basisCochain n p.2,
      fun h0 => hp (by unfold toFamily; rw [h0]; rfl)⟩

/-- `l:dual_axioms` (1): irreducibility is `V ∩ W = ∅` for every summand `V ⊗ W` of
every `Δ_i[n]`: the faces `y₁, y₂` of a proper face `y = d_U [n]` are `d_V [n]`, `d_W [n]`
with `U ⊆ V ∩ W`, and `(y₁^∗ ∪_i y₂^∗)([n]) = ⟨Δ_i[n]; V ⊗ W⟩`. -/
theorem isIrreducible_iff (C : CupIConstruction) :
    C.IsIrreducible ↔ IsIrreducible (toFamily C) := by
  sorry

/-- `l:dual_axioms` (2), one direction: a construction whose coefficient family is free is
free. For `x = d_V [n]`, `x' = d_W [n]`, the cochains `x^∗ ∪_i x'^∗` and `x'^∗ ∪_i x^∗` take, on
a simplex `z = d_U [n]` of `Δₛ[n]`, the values `⟨Δ_i[k]; V' ⊗ W'⟩` and `⟨Δ_i[k]; W' ⊗ V'⟩` for
the unique faces `d_{V'} z = x`, `d_{W'} z = x'` (or `0`); if these are equal they vanish by
freeness, since `|x| ≠ i` or `|x'| ≠ i` forces `k ≠ i`. -/
theorem isFree_of_isFree_toFamily (C : CupIConstruction) (h : IsFree (toFamily C)) :
    C.IsFree := by
  sorry

/-- `l:dual_axioms` (2), the other direction, for irreducible constructions: if `C` is free
and irreducible then its coefficient family is free. For a summand `V ⊗ W` of `Δ_i[n]` with
`i ≠ n`, irreducibility gives `V ∩ W = ∅`, so `[n]` is the only simplex of `Δₛ[n]` having both
`d_V [n]` and `d_W [n]` as faces; hence `d_V[n]^∗ ∪_i d_W[n]^∗ = ⟨Δ_i[n]; V ⊗ W⟩ [n]^∗` and
`d_W[n]^∗ ∪_i d_V[n]^∗ = ⟨Δ_i[n]; W ⊗ V⟩ [n]^∗`, and freeness forbids both coefficients
being `1`. (Without irreducibility the two cochains could differ on a lower face while
both coefficients are `1`; the paper's `l:dual_axioms` does not discuss this case.) -/
theorem isFree_toFamily_of_isFree (C : CupIConstruction) (hirr : C.IsIrreducible)
    (hfree : C.IsFree) : IsFree (toFamily C) := by
  sorry

/-- Isomorphisms of constructions are the twists of coefficient families by an
`ε : ℕ → {0, 1}` independent of `n`. -/
theorem isIsomorphic_iff (C C' : CupIConstruction) :
    C.IsIsomorphic C' ↔ ∃ ε : ℕ → Bool, ∀ i n, toFamily C' i n = twist (ε i) (toFamily C i n) := by
  constructor
  · -- exchanging the arguments of `∪_i` transposes the coefficients
    rintro ⟨ε, hε⟩
    refine ⟨ε, fun i n => ?_⟩
    funext ⟨V, W⟩
    unfold toFamily
    rw [hε]
    cases ε i <;> rfl
  · -- conversely, through the formula for the products in terms of the coefficients
    rintro ⟨ε, hε⟩
    refine ⟨ε, fun X i α β => ?_⟩
    have hfam : toFamily C' = fun i n => twist (ε i) (toFamily C i n) := funext₂ hε
    rw [cup_eq_ofFamilyCup C', cup_eq_ofFamilyCup C, hfam]
    funext n x
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ite_false, ofFamilyCup_apply, twist_false]
    · simp only [h, ite_true, ofFamilyCup_apply, twist_true]
      -- the transposed family pairs with `β ⊗ α`
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => ?_)
      change toFamily C i n (p.2, p.1) * (faceTerm α x p.1 * faceTerm β x p.2) =
        toFamily C i n (p.2, p.1) * (faceTerm β x p.2 * faceTerm α x p.1)
      rw [mul_comm (faceTerm α x p.1)]

/-- Exchanging the arguments of `∪_i` preserves the vanishing on degenerate simplices, so
isomorphic constructions are simplicial together. -/
theorem CupIConstruction.IsIsomorphic.isSimplicial {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsSimplicial) : C'.IsSimplicial := by
  obtain ⟨ε, hε⟩ := h
  intro X i α β hα hβ
  rw [hε]
  split_ifs
  · exact hC X i β α hβ hα
  · exact hC X i α β hα hβ

end LeanAxiomatic
