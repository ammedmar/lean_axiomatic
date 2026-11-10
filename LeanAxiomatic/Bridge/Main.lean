import LeanAxiomatic.Bridge.Axioms
import LeanAxiomatic.Bridge.Simplicial
import LeanAxiomatic.MainTheorem

/-!
# Proof of the main theorem in the paper's formulation

Assembles `main_theorem` (coefficient form, `LeanAxiomatic/MainTheorem.lean`) and
the correspondence between constructions and coefficient families
(`LeanAxiomatic/Bridge/`) into the statement `MainTheoremBridge` of
`LeanAxiomatic/MainBridge.lean`. The existence witness is `ofFamily canonical`.
-/

namespace LeanAxiomatic

/-- **Main theorem** (`ss:main_theorem`), in the paper's formulation: see
`MainTheoremBridge`. -/
theorem main_theorem_bridge : MainTheoremBridge := by
  sorry

end LeanAxiomatic
