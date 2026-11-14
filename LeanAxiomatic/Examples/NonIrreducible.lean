import LeanAxiomatic.Existence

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

/-- `st:transposing`: if `Δ` is a cup-i construction then so is `Δ̃`. -/
theorem isCupIConstruction_transposing (hΔ : IsCupIConstruction Δ) (k n₀ : ℕ) :
    IsCupIConstruction (transposing Δ k n₀) := by
  sorry

/-- `s:examples`: if `Δ` is simplicial then so is `Δ̃`. The components `TΔ_{i₀}[n₀]` and
`∂Δ_{i₀}[n₀]` are annihilated by `P(σ_j)^{⊗2}` because it commutes with `T` and `∂`,
and `Δ_{i₀}∂[n₀+1]` by the cosimplicial identities: the summands `P(δ_m)^{⊗2}` with
`m ∉ {j, j+1}` are annihilated because `Δ` is simplicial, and the two with
`m ∈ {j, j+1}` cancel since `σ_j δ_j = σ_j δ_{j+1} = id`. -/
theorem isSimplicial_transposing (hΔ : IsCupIConstruction Δ) (hs : IsSimplicial Δ)
    (k n₀ : ℕ) : IsSimplicial (transposing Δ k n₀) := by
  sorry

/-- The example of `s:examples`: `Δ̃` for the canonical construction, `i₀ = 1` and
`n₀ = 3`. It differs from the canonical construction in the components
`Δ̃_1[3] = TΔᶜⁿ_1[3]`, `Δ̃_0[3] = (Δᶜⁿ_0 + ∂Δᶜⁿ_1)[3]` and
`Δ̃_0[4] = (Δᶜⁿ_0 + Δᶜⁿ_1∂)[4]`. -/
def transposedCanonical : Family :=
  transposing canonical 0 3

/-- `s:examples`: `Δ̃` is a cup-i construction. -/
theorem isCupIConstruction_transposedCanonical : IsCupIConstruction transposedCanonical := by
  sorry

/-- `s:examples`: `Δ̃` is simplicial. -/
theorem isSimplicial_transposedCanonical : IsSimplicial transposedCanonical := by
  sorry

/-- `s:examples`: `Δ̃` is non-zero, because `Δ̃_0[0] = Δᶜⁿ_0[0] ≠ 0`. -/
theorem isNonzero_transposedCanonical : IsNonzero transposedCanonical := by
  sorry

/-- `s:examples`: `Δ̃` is not irreducible; `{2} ⊗ {2, 3}` is a summand of `Δ̃_0[3]`. -/
theorem not_isIrreducible_transposedCanonical : ¬ IsIrreducible transposedCanonical := by
  sorry

/-- `s:examples`: `Δ̃` is free. Neither `Δ̃_0[3]` nor `Δ̃_0[4]` contains a summand
together with its transposition, and every other component is `Δᶜⁿ_i[n]` or
`TΔᶜⁿ_i[n]`. -/
theorem isFree_transposedCanonical : IsFree transposedCanonical := by
  sorry

end LeanAxiomatic
