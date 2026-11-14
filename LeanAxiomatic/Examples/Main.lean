import LeanAxiomatic.Independence
import LeanAxiomatic.Bridge.Main
import LeanAxiomatic.Examples.Zero
import LeanAxiomatic.Examples.NonFree
import LeanAxiomatic.Examples.NonIrreducible

/-!
# Proof of the independence of the axioms (`sec/examples.tex`)

Assembles the three examples in coefficient form (`LeanAxiomatic/Examples/`) and the
correspondence between constructions and coefficient families (`LeanAxiomatic/Bridge/`)
into the statements `IndependenceOfAxioms` and `UniquenessFailsWithoutEachAxiom` of
`LeanAxiomatic/Independence.lean`. The second also uses `main_theorem_bridge` and the
fact that an isomorphism of cup-i constructions preserves each of the three axioms.
-/

namespace LeanAxiomatic

/-! ### Isomorphisms preserve the axioms -/

/-- `s:examples`: "an isomorphism of cup-i constructions preserves the property of
being zero". -/
theorem CupIConstruction.IsIsomorphic.isNonzero {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsNonzero) : C'.IsNonzero := by
  sorry

/-- `s:examples`: "an isomorphism of cup-i constructions preserves irreducibility",
the condition being symmetric in the two faces `y₁`, `y₂`. -/
theorem CupIConstruction.IsIsomorphic.isIrreducible {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsIrreducible) : C'.IsIrreducible := by
  sorry

/-- `ss:non_free`: an isomorphism of cup-i constructions "preserves freeness", the
condition being symmetric in the two simplices `x`, `x'`. -/
theorem CupIConstruction.IsIsomorphic.isFree {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsFree) : C'.IsFree := by
  sorry

/-! ### The statements -/

/-- **Independence of the axioms** (`s:examples`): see `IndependenceOfAxioms`. The
examples are `ofFamily` of the zero family, of `transposedCanonical` and of
`symmetrized canonical`. -/
theorem independence_of_axioms : IndependenceOfAxioms := by
  sorry

/-- **No axiom can be removed from the main theorem** (`s:examples`): see
`UniquenessFailsWithoutEachAxiom`. -/
theorem uniqueness_fails_without_each_axiom : UniquenessFailsWithoutEachAxiom := by
  sorry

end LeanAxiomatic
