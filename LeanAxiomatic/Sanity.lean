/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Main

/-!
# Sanity checks

Small cases of the definitions of `LeanAxiomatic/Main.lean`, compared with formulas
one knows by hand. Nothing depends on this file. Its purpose is to let a reader confirm
that the definitions in the trusted statement mean what the paper means: that the
canonical construction starts with the Alexander–Whitney diagonal, that the cofaces,
codegeneracies and the boundary are the expected ones, and so on.

Recall that a subset `U ⊆ {0, …, n}` stands for the face `d_U[n]` of the `n`-simplex
whose vertices in `U` are *deleted*. For instance, in `P(Δ²)`, `{2}` is the edge `[0, 1]`
and `{1, 2}` is the vertex `[0]`.

Each check is a finite computation carried out by Lean's kernel (`decide +kernel`: the
kernel evaluates the statement directly; no axiom is added).
-/

namespace LeanAxiomatic

/-! ### The index function of `sec/existence.tex` -/

/-- For `U = {0 < 2}` in `{0, 1, 2}`: `ind_U(0) = 0 + 1`, `ind_U(2) = 2 + 2`, so
`U^0 = {2}` and `U^1 = {0}`. -/
example : parityPart ({0, 2} : DeletedVertices 2) 0 = {2} ∧
    parityPart ({0, 2} : DeletedVertices 2) 1 = {0} := by
  decide +kernel

/-! ### `Δᶜⁿ_0` is the Alexander–Whitney diagonal -/

/-- `Δᶜⁿ_0[0] = [0] ⊗ [0]`. -/
example : canonical 0 0 = tensor ∅ ∅ := by
  decide +kernel

/-- `Δᶜⁿ_0[1] = [0] ⊗ [0, 1] + [0, 1] ⊗ [1]`. -/
example : canonical 0 1 = tensor {1} ∅ + tensor ∅ {0} := by
  decide +kernel

/-- `Δᶜⁿ_0[2] = [0] ⊗ [0, 1, 2] + [0, 1] ⊗ [1, 2] + [0, 1, 2] ⊗ [2]`. -/
example : canonical 0 2 = tensor {1, 2} ∅ + tensor {2} {0} + tensor ∅ {0, 1} := by
  decide +kernel

/-! ### The special cases of `ss:canonical_special_cases` -/

/-- `Δᶜⁿ_1[1] = ∅ ⊗ ∅`, that is `[0, 1] ⊗ [0, 1]`. -/
example : canonical 1 1 = tensor ∅ ∅ := by
  decide +kernel

/-- `Δᶜⁿ_1[2] = {1} ⊗ ∅ + ∅ ⊗ {0} + ∅ ⊗ {2}`: odd `u` on the left, even `u` on the
right. -/
example : canonical 1 2 = tensor {1} ∅ + tensor ∅ {0} + tensor ∅ {2} := by
  decide +kernel

/-! ### Cofaces, codegeneracies and the boundary -/

/-- `P(δ_1)` sends the vertex `[1]` of `Δ¹`, which is `{0}`, to the vertex `[2]` of `Δ²`,
which is `{0, 1}`. -/
example : coface (n := 1) 1 {0} = {0, 1} := by
  decide +kernel

/-- `P(σ_0) : P(Δ²) → P(Δ¹)` sends the vertex `[1]`, which is `{0, 2}`, to the vertex
`[0]`, which is `{1}`; and it sends the edge `[0, 1]`, which is `{2}`, to `0`. -/
example : codegeneracy (n := 1) 0 {0, 2} = some {1} ∧ codegeneracy (n := 1) 0 {2} = none := by
  decide +kernel

/-- `∂[0, 1, 2] = [1, 2] + [0, 2] + [0, 1]`, and a vertex has no boundary. -/
example : subsetBoundary (∅ : DeletedVertices 2) = {{0}, {1}, {2}} ∧
    subsetBoundary ({0, 1} : DeletedVertices 2) = ∅ := by
  decide +kernel

/-- `∂([0, 1] ⊗ [1]) = [1] ⊗ [1] + [0] ⊗ [1]`. -/
example : tensorBoundary (tensor (∅ : DeletedVertices 1) {0}) =
    tensor {0} {0} + tensor {1} {0} := by
  decide +kernel

/-! ### The defining identity in dimension one -/

/-- `∂Δᶜⁿ_0[1] + Δᶜⁿ_0∂[1] = 0`: the Alexander–Whitney diagonal is a chain map. -/
example : tensorBoundary (canonical 0 1) + faceSum (canonical 0 0) = 0 := by
  decide +kernel

/-- `∂Δᶜⁿ_1[1] + Δᶜⁿ_1∂[1] = (1 + T)Δᶜⁿ_0[1]`, where `Δᶜⁿ_1[0] = 0`. -/
example : tensorBoundary (canonical 1 1) + faceSum (canonical 1 0) =
    symmetrize (canonical 0 1) := by
  decide +kernel

/-- `P(σ_0)^{⊗2}Δᶜⁿ_0[1] = 0`. -/
example : codegeneracyPush (n := 0) 0 (canonical 0 1) = 0 := by
  decide +kernel

end LeanAxiomatic
