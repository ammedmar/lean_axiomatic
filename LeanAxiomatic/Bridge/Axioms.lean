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
  sorry

/-- `l:dual_axioms` (1): irreducibility is `V ∩ W = ∅` for every summand `V ⊗ W` of
every `Δ_i[n]`. -/
theorem isIrreducible_iff (C : CupIConstruction) :
    C.IsIrreducible ↔ IsIrreducible (toFamily C) := by
  sorry

/-- `l:dual_axioms` (2): freeness is `V ⊗ W ∈ Λ(i, n) → W ⊗ V ∉ Λ(i, n)` for `i ≠ n`. -/
theorem isFree_iff (C : CupIConstruction) : C.IsFree ↔ IsFree (toFamily C) := by
  sorry

/-- Isomorphisms of constructions are the twists of coefficient families by an
`ε : ℕ → {0, 1}` independent of `n`. -/
theorem isIsomorphic_iff (C C' : CupIConstruction) :
    C.IsIsomorphic C' ↔ ∃ ε : ℕ → Bool, ∀ i n, toFamily C' i n = twist (ε i) (toFamily C i n) := by
  sorry

/-- Exchanging the arguments of `∪_i` preserves the vanishing on degenerate simplices, so
isomorphic constructions are simplicial together. -/
theorem CupIConstruction.IsIsomorphic.isSimplicial {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsSimplicial) : C'.IsSimplicial := by
  sorry

end LeanAxiomatic
