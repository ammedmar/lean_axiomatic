/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Proof

/-!
# Proof of the main theorem

Assembles `t:existence` (`LeanAxiomatic/Existence.lean`) and the classification
of `sec/proof.tex` (`LeanAxiomatic/Proof.lean`) into the statement
`MainTheorem` of `LeanAxiomatic/Main.lean`.
-/

namespace LeanAxiomatic

/-- **Main theorem** (`ss:main_theorem`), in coefficient form: see `MainTheorem`. -/
theorem main_theorem : MainTheorem :=
  ⟨⟨isCupIConstruction_canonical, isNonzero_canonical, isIrreducible_canonical, isFree_canonical,
      isSimplicial_canonical⟩,
    fun _ hΔ hnz hirr hfree => classification hΔ hnz hirr hfree⟩

end LeanAxiomatic
