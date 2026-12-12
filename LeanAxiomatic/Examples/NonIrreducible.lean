/-
Copyright (c) 2026 Anibal M. Medina-Mardones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anibal M. Medina-Mardones
-/
import LeanAxiomatic.Existence
import LeanAxiomatic.Examples.Operations

/-!
# Removing irreducible (`sec/examples.tex`, third subsection)

The construction `Δ̃` of `st:transposing`, in the coefficient form of
`LeanAxiomatic/Main.lean`: it is obtained from a cup-i construction `Δ` by transposing
the single component `Δ_{i₀}[n₀]`, with `i₀ > 0`, and correcting the two components
`Δ_{i₀-1}[n₀]` and `Δ_{i₀-1}[n₀+1]`. For the canonical construction with `i₀ = 1` and
`n₀ = 3` it is simplicial, non-zero and free, and it is not irreducible.

## Conventions

* The paper's `i₀ > 0` is written `i₀ = k + 1`, so that `i₀ - 1 = k` and no subtraction
  of natural numbers appears.
* `Δ_{i₀}∂[n₀+1] = ∑_j P(δ_j)^{⊗2} Δ_{i₀}[n₀]` is `Δ.onBoundary (k + 1) (n₀ + 1)`.
-/

namespace LeanAxiomatic

/-- The family `Δ̃` of `st:transposing`, for `i₀ = k + 1` and `n₀`:

* `Δ̃_{k+1}[n₀] = TΔ_{k+1}[n₀]`;
* `Δ̃_k[n₀+1] = Δ_k[n₀+1] + Δ_{k+1}∂[n₀+1]`;
* `Δ̃_k[n₀] = Δ_k[n₀] + ∂Δ_{k+1}[n₀]`;
* `Δ̃_i[n] = Δ_i[n]` otherwise.

The three conditions exclude each other, so their order is irrelevant. In the second
and third cases `n` is `n₀ + 1` and `n₀`; the formulas are written with `n` so that
they are elements of `P(Δⁿ)^{⊗2}` without a change of type. -/
def transposing (Δ : Family) (k n₀ : ℕ) : Family :=
  fun i n =>
    if i = k + 1 ∧ n = n₀ then transpose (Δ i n)
    else if i = k ∧ n = n₀ + 1 then Δ i n + Δ.onBoundary (k + 1) n
    else if i = k ∧ n = n₀ then Δ i n + tensorBoundary (Δ (k + 1) n)
    else Δ i n

variable {Δ : Family}

/-- Away from the three modified components, `Δ̃_i[n] = Δ_i[n]`. -/
lemma transposing_of_not {k n₀ i n : ℕ} (h₁ : ¬ (i = k + 1 ∧ n = n₀))
    (h₂ : ¬ (i = k ∧ n = n₀ + 1)) (h₃ : ¬ (i = k ∧ n = n₀)) :
    transposing Δ k n₀ i n = Δ i n := by
  rw [transposing, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]

/-! ### Perturbations

The proof of `st:transposing` (Lemma 8.4 of the paper) given in this file differs from
the paper's proof, which checks the defining identity of `Δ̃` in five cases. The five
cases are instances of one computation, and the formal proof is organized around it.

Write the defining identity of a family `Δ` as `dΔ = 0`, where
`(dΔ)_i[n] = ∂Δ_i[n] + Δ_i∂[n] + (1 + T)Δ_{i-1}[n]`. Then `d ∘ d = 0`, so that
`Δ + dg` satisfies the identity whenever `Δ` does, for every family `g`. The family
`Δ̃` is `Δ + dg` for the family `g` whose only non-zero component is
`g_{i₀-1}[n₀] = Δ_{i₀}[n₀]`: its three non-zero components are
`(dg)_{i₀-1}[n₀] = ∂Δ_{i₀}[n₀]`, `(dg)_{i₀-1}[n₀+1] = Δ_{i₀}∂[n₀+1]` and
`(dg)_{i₀}[n₀] = (1 + T)Δ_{i₀}[n₀]`, and `Δ_{i₀}[n₀] + (1 + T)Δ_{i₀}[n₀] = TΔ_{i₀}[n₀]`. -/

/-- The family `dg`, with `(dg)_i[n] = ∂g_i[n] + g_i∂[n] + (1 + T)g_{i-1}[n]`. -/
def perturbation (g : Family) : Family :=
  fun i n => tensorBoundary (g i n) + g.onBoundary i n + symmetrize (g.prev i n)

/-- `d(dg) = 0`: the family `dg` satisfies the defining identity of a cup-i
construction. This uses `∂∂ = 0`, `g∂∂ = 0`, that the cofaces are chain maps, and that
`1 + T` commutes with `∂` and the cofaces and squares to zero. -/
lemma perturbation_identity (g : Family) (i n : ℕ) :
    tensorBoundary (perturbation g i n) + (perturbation g).onBoundary i n =
      symmetrize ((perturbation g).prev i n) := by
  rcases i with _ | i <;> rcases n with _ | _ | n <;>
    simp only [perturbation, Family.onBoundary, Family.prev, tensorBoundary_add, faceSum_add,
      symmetrize_add, tensorBoundary_tensorBoundary, tensorBoundary_faceSum, faceSum_faceSum,
      tensorBoundary_symmetrize, faceSum_symmetrize, symmetrize_symmetrize, symmetrize_zero,
      add_zero, zero_add]
  -- in the remaining cases the term `(∂g_i)∂` occurs twice and cancels
  · exact TensorChain.add_self _
  · exact TensorChain.add_self _
  · exact TensorChain.add_add_add_cancel _ _ _
  · exact TensorChain.add_add_add_cancel _ _ _

/-- `(Δ + Δ')_i∂[n] = Δ_i∂[n] + Δ'_i∂[n]`. -/
lemma Family.onBoundary_add (Δ Δ' : Family) (i n : ℕ) :
    (Δ + Δ').onBoundary i n = Δ.onBoundary i n + Δ'.onBoundary i n := by
  cases n with
  | zero => exact (add_zero _).symm
  | succ n => exact faceSum_add _ _

/-- `(Δ + Δ')_{i-1}[n] = Δ_{i-1}[n] + Δ'_{i-1}[n]`. -/
lemma Family.prev_add (Δ Δ' : Family) (i n : ℕ) :
    (Δ + Δ').prev i n = Δ.prev i n + Δ'.prev i n := by
  cases i with
  | zero => exact (add_zero _).symm
  | succ i => rfl

/-- If `Δ` satisfies the defining identity then so does `Δ + dg`. -/
lemma identity_add_perturbation (hΔ : IsCupIConstruction Δ) (g : Family) (i n : ℕ) :
    tensorBoundary ((Δ + perturbation g) i n) + (Δ + perturbation g).onBoundary i n =
      symmetrize ((Δ + perturbation g).prev i n) := by
  rw [Family.onBoundary_add, Family.prev_add, symmetrize_add, ← hΔ.identity,
    ← perturbation_identity, Pi.add_apply, Pi.add_apply, tensorBoundary_add]
  exact add_add_add_comm _ _ _ _

/-- The family whose only non-zero component is `g_k[n₀] = Δ_{k+1}[n₀]`. -/
def concentrated (Δ : Family) (k n₀ : ℕ) : Family :=
  fun i n => if i = k ∧ n = n₀ then Δ (k + 1) n else 0

/-- `g_i∂[n]` is `Δ_{k+1}∂[n₀+1]` for `i = k`, `n = n₀ + 1`, and zero otherwise. -/
lemma concentrated_onBoundary (Δ : Family) (k n₀ i n : ℕ) :
    (concentrated Δ k n₀).onBoundary i n =
      if i = k ∧ n = n₀ + 1 then Δ.onBoundary (k + 1) n else 0 := by
  cases n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n =>
    simp only [Family.onBoundary, concentrated, Nat.add_right_cancel_iff]
    split_ifs
    · rfl
    · exact faceSum_zero

/-- `g_{i-1}[n]` is `Δ_{k+1}[n₀]` for `i = k + 1`, `n = n₀`, and zero otherwise. -/
lemma concentrated_prev (Δ : Family) (k n₀ i n : ℕ) :
    (concentrated Δ k n₀).prev i n = if i = k + 1 ∧ n = n₀ then Δ i n else 0 := by
  cases i with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ i =>
    simp only [Family.prev, concentrated, Nat.add_right_cancel_iff]
    split_ifs with h
    · rw [h.1]
    · rfl

/-- `Δ̃ = Δ + dg` for the family `g` concentrated in `g_{i₀-1}[n₀] = Δ_{i₀}[n₀]`. -/
lemma transposing_eq (Δ : Family) (k n₀ : ℕ) :
    transposing Δ k n₀ = Δ + perturbation (concentrated Δ k n₀) := by
  funext i n
  rw [Pi.add_apply, Pi.add_apply, perturbation, concentrated_onBoundary, concentrated_prev,
    concentrated, transposing]
  by_cases h₁ : i = k + 1 ∧ n = n₀
  · -- `TΔ_{i₀}[n₀] = Δ_{i₀}[n₀] + (1 + T)Δ_{i₀}[n₀]`
    rw [ite_eq_left h₁, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h₁,
      tensorBoundary_zero, zero_add, zero_add, transpose_eq_add_symmetrize]
  · rw [ite_eq_right h₁, ite_eq_right h₁, symmetrize_zero, add_zero]
    by_cases h₂ : i = k ∧ n = n₀ + 1
    · rw [ite_eq_left h₂, ite_eq_left h₂, ite_eq_right (by omega), tensorBoundary_zero,
        zero_add, h₂.1]
    · rw [ite_eq_right h₂, ite_eq_right h₂, add_zero]
      by_cases h₃ : i = k ∧ n = n₀
      · rw [ite_eq_left h₃, ite_eq_left h₃, h₃.1]
      · rw [ite_eq_right h₃, ite_eq_right h₃, tensorBoundary_zero, add_zero]

/-- `st:transposing` (Lemma 8.4 of the paper): if `Δ` is a cup-i construction then so
is `Δ̃`.

The statement is the paper's; the proof is not. The paper verifies the defining identity
of `Δ̃` directly, in five cases according to the value of `i`. Here the identity follows
from `Δ̃ = Δ + dg` and `d(dg) = 0` (`transposing_eq`, `perturbation_identity`), as
explained under "Perturbations" above. -/
theorem isCupIConstruction_transposing (hΔ : IsCupIConstruction Δ) (k n₀ : ℕ) :
    IsCupIConstruction (transposing Δ k n₀) where
  graded := by
    intro i n V W h
    rw [transposing] at h
    split_ifs at h with h₁ h₂ h₃
    · -- `TΔ_{i₀}[n₀]`: transposition exchanges the two factors
      have := hΔ.graded i n W V h
      omega
    · -- `Δ_{i₀-1}[n₀+1] + Δ_{i₀}∂[n₀+1]`: a coface adds a deleted vertex to each factor
      by_cases h' : Δ i n (V, W) = 0
      · rw [Pi.add_apply, h', zero_add] at h
        obtain ⟨rfl, rfl⟩ := h₂
        obtain ⟨V', W', hne, hV, hW⟩ := exists_of_faceSum_ne_zero h
        have := hΔ.graded _ _ V' W' hne
        omega
      · exact hΔ.graded i n V W h'
    · -- `Δ_{i₀-1}[n₀] + ∂Δ_{i₀}[n₀]`: the boundary adds a deleted vertex
      by_cases h' : Δ i n (V, W) = 0
      · rw [Pi.add_apply, h', zero_add] at h
        obtain ⟨V', W', hne, hcard⟩ := exists_of_tensorBoundary_ne_zero h
        have := hΔ.graded _ _ V' W' hne
        omega
      · exact hΔ.graded i n V W h'
    · exact hΔ.graded i n V W h
  identity := by
    intro i n
    rw [transposing_eq]
    exact identity_add_perturbation hΔ _ i n

/-! ### The example -/

/-- The example of `s:examples`: `Δ̃` for the canonical construction, `i₀ = 1` and
`n₀ = 3`. It differs from the canonical construction in the components
`Δ̃_1[3] = TΔᶜⁿ_1[3]`, `Δ̃_0[3] = (Δᶜⁿ_0 + ∂Δᶜⁿ_1)[3]` and
`Δ̃_0[4] = (Δᶜⁿ_0 + Δᶜⁿ_1∂)[4]`. -/
def transposedCanonical : Family :=
  transposing canonical 0 3

/-- Away from the three modified components, `Δ̃_i[n] = Δᶜⁿ_i[n]`. -/
lemma transposedCanonical_of_not {i n : ℕ} (h₁ : ¬ (i = 1 ∧ n = 3)) (h₂ : ¬ (i = 0 ∧ n = 4))
    (h₃ : ¬ (i = 0 ∧ n = 3)) : transposedCanonical i n = canonical i n :=
  transposing_of_not h₁ h₂ h₃

/-- `Δ̃_1[3] = TΔᶜⁿ_1[3]`. -/
lemma transposedCanonical_one_three : transposedCanonical 1 3 = transpose (canonical 1 3) :=
  rfl

/-- `s:examples`: `Δ̃` is a cup-i construction. -/
theorem isCupIConstruction_transposedCanonical : IsCupIConstruction transposedCanonical :=
  isCupIConstruction_transposing isCupIConstruction_canonical 0 3

/-- `s:examples`: `Δ̃` is non-zero, because `Δ̃_0[0] = Δᶜⁿ_0[0] ≠ 0`. -/
theorem isNonzero_transposedCanonical : IsNonzero transposedCanonical := by
  refine ⟨0, 0, ?_⟩
  rw [transposedCanonical_of_not (by omega) (by omega) (by omega), canonical_self]
  intro h
  have h' := congrFun h (∅, ∅)
  rw [tensor_apply, ite_eq_left rfl, Pi.zero_apply] at h'
  exact one_ne_zero h'

/-! The remaining properties depend on the two components `Δ̃_0[3]` and `Δ̃_0[4]`, which
the paper computes with ComCH. Here they are evaluated by Lean's compiler
(`native_decide`), which the owner allowed for these computations (`CLAUDE.md`). The
statements checked are finite: they quantify over the basis elements of `P(Δ³)^{⊗2}` and
`P(Δ⁴)^{⊗2}`. There are six such computations in this file: the four lemmas that follow,
on which the independence of the axioms depends, and the two lemmas of the next section.
Mathlib's style linter for `native_decide` is switched off for these six lemmas only.
`TrustPolicy.lean` lists the six and repeats each evaluation. -/

set_option linter.style.native false in
/-- `{2} ⊗ {2, 3}` is a summand of `Δ̃_0[3]`. -/
lemma transposedCanonical_zero_three_apply : transposedCanonical 0 3 ({2}, {2, 3}) ≠ 0 := by
  native_decide

set_option linter.style.native false in
/-- `Δ̃_0[3]` does not contain a summand together with its transposition. -/
lemma isFree_transposedCanonical_zero_three : ∀ V W : DeletedVertices 3,
    transposedCanonical 0 3 (V, W) ≠ 0 → transposedCanonical 0 3 (W, V) = 0 := by
  native_decide

set_option linter.style.native false in
/-- `Δ̃_0[4]` does not contain a summand together with its transposition. -/
lemma isFree_transposedCanonical_zero_four : ∀ V W : DeletedVertices 4,
    transposedCanonical 0 4 (V, W) ≠ 0 → transposedCanonical 0 4 (W, V) = 0 := by
  native_decide

set_option linter.style.native false in
/-- The three modified components in dimension `3` and `4` are annihilated by
`P(σ_j)^{⊗2}` for every codegeneracy `σ_j`. -/
lemma codegeneracyPush_transposedCanonical :
    (∀ j : Fin 3, codegeneracyPush j (transposedCanonical 1 3) = 0) ∧
      (∀ j : Fin 3, codegeneracyPush j (transposedCanonical 0 3) = 0) ∧
        ∀ j : Fin 4, codegeneracyPush j (transposedCanonical 0 4) = 0 := by
  native_decide

/-! ### The two chains displayed in the paper

`s:examples` prints `Δ̃_0[3]` and `Δ̃_0[4]` as computed with ComCH, writing `(a…)(b…)` for
`{a, …} ⊗ {b, …}`. The two lemmas below check that the printed chains, with their terms
in the paper's order, are the components of `transposedCanonical`. No other result
depends on them. They are evaluated by `native_decide` like the four lemmas above. -/

set_option linter.style.native false in
/-- The display of `Δ̃_0[3] = (Δᶜⁿ_0 + ∂Δᶜⁿ_1)[3]` in `s:examples`: 16 terms. -/
lemma transposedCanonical_zero_three_eq :
    transposedCanonical 0 3 =
      tensor {0} {2, 3} + tensor {2} {2, 3} + tensor {3} {2, 3} + tensor ∅ {1, 2, 3} +
      tensor {0, 1} {3} + tensor {1, 3} {3} + tensor {1} {1, 3} + tensor {0, 1, 2} ∅ +
      tensor {1, 2} {1} + tensor {1, 2} {2} + tensor {0} {0, 3} + tensor {3} {0, 3} +
      tensor {0, 2} {0} + tensor {2} {0, 2} + tensor {0} {0, 1} + tensor {1} {0, 1} := by
  native_decide

set_option linter.style.native false in
/-- The display of `Δ̃_0[4] = (Δᶜⁿ_0 + Δᶜⁿ_1∂)[4]` in `s:examples`: 35 terms. -/
lemma transposedCanonical_zero_four_eq :
    transposedCanonical 0 4 =
      tensor {1, 2, 3, 4} ∅ + tensor {2, 3, 4} {0} + tensor {3, 4} {0, 1} + tensor {4} {0, 1, 2} +
      tensor ∅ {0, 1, 2, 3} + tensor {0} {0, 3, 4} + tensor {0, 2} {0, 4} + tensor {0, 2, 3} {0} +
      tensor {0} {0, 1, 4} + tensor {0, 3} {0, 1} + tensor {0} {0, 1, 2} + tensor {1} {1, 3, 4} +
      tensor {1, 2} {1, 4} + tensor {1, 2, 3} {1} + tensor {1} {0, 1, 4} + tensor {1, 3} {0, 1} +
      tensor {1} {0, 1, 2} + tensor {2} {2, 3, 4} + tensor {1, 2} {2, 4} + tensor {1, 2, 3} {2} +
      tensor {2} {0, 2, 4} + tensor {2, 3} {0, 2} + tensor {2} {0, 1, 2} + tensor {3} {2, 3, 4} +
      tensor {1, 3} {3, 4} + tensor {1, 2, 3} {3} + tensor {3} {0, 3, 4} + tensor {2, 3} {0, 3} +
      tensor {3} {0, 1, 3} + tensor {4} {2, 3, 4} + tensor {1, 4} {3, 4} + tensor {1, 2, 4} {4} +
      tensor {4} {0, 3, 4} + tensor {2, 4} {0, 4} + tensor {4} {0, 1, 4} := by
  native_decide

/-- `s:examples`: `Δ̃` is simplicial, by the criterion `l:simplicial_from_semisimplicial`.
The unmodified components are those of the canonical construction. -/
theorem isSimplicial_transposedCanonical : IsSimplicial transposedCanonical := by
  intro i n j
  by_cases h₁ : i = 1 ∧ n + 1 = 3
  · obtain ⟨rfl, hn⟩ := h₁
    obtain rfl : n = 2 := by omega
    exact codegeneracyPush_transposedCanonical.1 j
  by_cases h₂ : i = 0 ∧ n + 1 = 4
  · obtain ⟨rfl, hn⟩ := h₂
    obtain rfl : n = 3 := by omega
    exact codegeneracyPush_transposedCanonical.2.2 j
  by_cases h₃ : i = 0 ∧ n + 1 = 3
  · obtain ⟨rfl, hn⟩ := h₃
    obtain rfl : n = 2 := by omega
    exact codegeneracyPush_transposedCanonical.2.1 j
  rw [transposedCanonical_of_not h₁ h₂ h₃]
  exact isSimplicial_canonical i n j

/-- `s:examples`: `Δ̃` is not irreducible; `{2} ⊗ {2, 3}` is a summand of `Δ̃_0[3]`. -/
theorem not_isIrreducible_transposedCanonical : ¬ IsIrreducible transposedCanonical := by
  intro h
  have hdisj := h 0 3 {2} {2, 3} transposedCanonical_zero_three_apply
  exact absurd hdisj (by decide)

/-- `s:examples`: `Δ̃` is free. Neither `Δ̃_0[3]` nor `Δ̃_0[4]` contains a summand
together with its transposition, and every other component is `Δᶜⁿ_i[n]` or
`TΔᶜⁿ_i[n]`. -/
theorem isFree_transposedCanonical : IsFree transposedCanonical := by
  intro i n hin V W hVW
  by_cases h₁ : i = 1 ∧ n = 3
  · -- `TΔᶜⁿ_1[3]` is free because `Δᶜⁿ_1[3]` is
    obtain ⟨rfl, rfl⟩ := h₁
    exact isFree_canonical 1 3 hin W V hVW
  by_cases h₂ : i = 0 ∧ n = 4
  · obtain ⟨rfl, rfl⟩ := h₂
    exact isFree_transposedCanonical_zero_four V W hVW
  by_cases h₃ : i = 0 ∧ n = 3
  · obtain ⟨rfl, rfl⟩ := h₃
    exact isFree_transposedCanonical_zero_three V W hVW
  rw [transposedCanonical_of_not h₁ h₂ h₃] at hVW ⊢
  exact isFree_canonical i n hin V W hVW

end LeanAxiomatic
