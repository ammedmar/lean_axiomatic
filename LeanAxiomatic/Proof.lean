import LeanAxiomatic.Existence
import LeanAxiomatic.Freeness
import LeanAxiomatic.Irreducible

/-!
# Main proof (`sec/proof.tex`)

Let `Δ` be a non-zero, irreducible and free cup-i construction. We show that
for every `i` there is `ε_i ∈ {0, 1}` with `Δ_i[n] = T^{ε_i} Δᶜⁿ_i[n]` for every
`n`, in three stages: `i ≥ n` (`ss:i_geq_n`), `i = n - 1`
(`ss:i_equals_n_minus_1`) and `i ≤ n - 2` (`ss:proof`).

To avoid natural-number subtraction, statements about `Δ_{n-1}[n]` are made
about `Δ_n[n+1]`, and statements about `Δ_i[n]` with `n - i ≥ 2` are made
about `Δ_i[n+1]` with `i + 1 ≤ n`.
-/

namespace LeanAxiomatic

variable {Δ : Family}

/-! ### Stage 1: `i ≥ n` (`ss:i_geq_n`) -/

/-- `ss:i_geq_n`: for `i > n`, `Δ_i[n] = 0`, since `P(Δⁿ)^{⊗2}` vanishes in
degree `n + i > 2n`. -/
lemma eq_zero_of_lt (hΔ : IsCupIConstruction Δ) {i n : ℕ} (h : n < i) : Δ i n = 0 := by
  sorry

/-- `ss:i_geq_n`: the only basis element of degree `2n` is `∅ ⊗ ∅`, so
`Δ_n[n]` is `0` or `∅ ⊗ ∅`. -/
lemma diag_eq_zero_or (hΔ : IsCupIConstruction Δ) (n : ℕ) :
    Δ n n = 0 ∨ Δ n n = tensor ∅ ∅ := by
  sorry

/-- `ss:i_geq_n`, first case: `Δ_n[n] = ∅ ⊗ ∅` and `Δ_{n+1}[n+1] = 0` is
impossible (`(1 + T) Δ_{n-1}[n+1]` would be `∑_u {u} ⊗ {u}`). -/
lemma diag_succ_ne_zero (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ) (n : ℕ)
    (h : Δ n n = tensor ∅ ∅) : Δ (n + 1) (n + 1) ≠ 0 := by
  sorry

/-- `ss:i_geq_n`, second case: `Δ_n[n] = 0` and `Δ_{n+1}[n+1] = ∅ ⊗ ∅` is
impossible (`{u} ⊗ {u}` would occur exactly once in `∂ Δ_n[n+1]`). -/
lemma diag_ne_zero_of_succ (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ) (n : ℕ)
    (h : Δ (n + 1) (n + 1) = tensor ∅ ∅) : Δ n n ≠ 0 := by
  sorry

/-- `ss:i_geq_n`, the zero case: if `Δ_n[n] = 0` for every `n`, then `Δ` is the
zero construction (induction on `n - i`, using `c:free_zero`). -/
lemma eq_zero_of_diag_eq_zero (hΔ : IsCupIConstruction Δ) (hfree : IsFree Δ)
    (h : ∀ n, Δ n n = 0) (i n : ℕ) : Δ i n = 0 := by
  sorry

/-- `ss:i_geq_n`: `Δ_n[n] = ∅ ⊗ ∅ = Δᶜⁿ_n[n]` for every `n`. -/
theorem diag_eq_canonical (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hfree : IsFree Δ)
    (n : ℕ) : Δ n n = canonical n n := by
  sorry

/-- `ss:i_geq_n`: `Δ_i[n] = Δᶜⁿ_i[n]` for `i ≥ n`. -/
theorem eq_canonical_of_le (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hfree : IsFree Δ)
    {i n : ℕ} (h : n ≤ i) : Δ i n = canonical i n := by
  sorry

/-! ### The deviation from a twisted canonical element

The following two lemmas are the common core of stages 2 and 3: if `Δ` agrees
with `T^ε Δᶜⁿ` at `(i, n)`, then the deviation
`δ = Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]` is an irreducible chain in the kernel of
`π_red ∘ ∂`, hence a sum of partition chains. -/

/-- In `ss:i_equals_n_minus_1` and `ss:proof` (equation `eq:main proof a`): if
`Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then `π_red ∂(Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]) = 0`. -/
lemma reduciblePart_tensorBoundary_deviation (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ)
    {i n : ℕ} {ε : Bool} (h : Δ i n = twist ε (canonical i n)) :
    reduciblePart (tensorBoundary (Δ i (n + 1) + twist ε (canonical i (n + 1)))) = 0 := by
  sorry

/-- In `ss:i_equals_n_minus_1` and `ss:proof`: if `Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then
`Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]` is a sum of partition chains (by
`st:augmented_partition_subcomplex`, its degree being at least `n + 1`). -/
lemma exists_deviation_eq_sum_partitionChain (hΔ : IsCupIConstruction Δ)
    (hirr : IsIrreducible Δ) {i n : ℕ} {ε : Bool} (h : Δ i n = twist ε (canonical i n)) :
    ∃ S : Finset (DeletedVertices (n + 1)),
      Δ i (n + 1) + twist ε (canonical i (n + 1)) = ∑ U ∈ S, partitionChain U := by
  sorry

/-! ### Stage 2: `i = n - 1` (`ss:i_equals_n_minus_1`), stated for `Δ_n[n+1]` -/

/-- `ss:i_equals_n_minus_1`: `(1 + T) Δ_n[n+1] = (1 + T) Δᶜⁿ_n[n+1]`, from stage 1. -/
lemma symmetrize_sub_diag (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hfree : IsFree Δ)
    (n : ℕ) : symmetrize (Δ n (n + 1)) = symmetrize (canonical n (n + 1)) := by
  sorry

/-- `ss:i_equals_n_minus_1`: if `Δ_n[n+1] = ∑_{U ∈ P^{n+1}_1} U^ξ ⊗ U^ξ̄`
(equation `eq:triangle_n-1_n`), then `Δ_n[n+1] + Δᶜⁿ_n[n+1]` is the sum of the
partition chains `ζ_{u}` over the `u` with `ξ{u} = 1`. -/
lemma sub_diag_add_canonical (n : ℕ) (ξ : DeletedVertices (n + 1) → Bool) :
    (∑ U ∈ Finset.powersetCard 1 Finset.univ,
        twist (ξ U) (tensor (parityPart U 0) (parityPart U 1))) + canonical n (n + 1) =
      ∑ u ∈ Finset.univ.filter (fun u => ξ {u} = true), partitionChain {u} := by
  sorry

/-- `ss:i_equals_n_minus_1`, last paragraph: if `∂ ∑_{u ∈ S} ζ_{u} = 0` then
`S` is empty or everything, i.e. `ξ` is constant. -/
lemma eq_empty_or_eq_univ_of_tensorBoundary_eq_zero {n : ℕ} (S : Finset (Fin (n + 1)))
    (h : tensorBoundary (∑ u ∈ S, partitionChain {u}) = 0) : S = ∅ ∨ S = Finset.univ := by
  sorry

/-- `ss:i_equals_n_minus_1`, equation `eq:bd_triangle`, for `n = 1` (`δ = 0`). -/
lemma tensorBoundary_sub_diag_deviation_zero (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hfree : IsFree Δ) : tensorBoundary (Δ 0 1 + canonical 0 1) = 0 := by
  sorry

/-- `ss:i_equals_n_minus_1`, equation `eq:bd_triangle`, for `n ≥ 2`, assuming the
induction hypothesis `Δ_{n-2}[n-1] = T^ε Δᶜⁿ_{n-2}[n-1]`. -/
lemma tensorBoundary_sub_diag_deviation_succ (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) {m : ℕ} {ε : Bool}
    (ih : Δ m (m + 1) = twist ε (canonical m (m + 1))) :
    tensorBoundary (Δ (m + 1) (m + 2) + canonical (m + 1) (m + 2)) = 0 := by
  sorry

/-- `ss:i_equals_n_minus_1`: `Δ_n[n+1] = T^ε Δᶜⁿ_n[n+1]` for some `ε`. -/
theorem sub_diag (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ) (hirr : IsIrreducible Δ)
    (hfree : IsFree Δ) (n : ℕ) : ∃ ε : Bool, Δ n (n + 1) = twist ε (canonical n (n + 1)) := by
  sorry

/-! ### Stage 3: `i ≤ n - 2` (`ss:proof`) -/

/-- The twist `ε_i` of `ss:proof`, read off from `Δ_i[i+1]`: `false` (that is,
`0`) if `Δ_i[i+1] = Δᶜⁿ_i[i+1]`, and `true` otherwise. -/
def epsilon (Δ : Family) (i : ℕ) : Bool :=
  decide (Δ i (i + 1) ≠ canonical i (i + 1))

/-- `ss:proof`: `Δ_i[i+1] = T^{ε_i} Δᶜⁿ_i[i+1]`. -/
lemma sub_diag_eq_twist_epsilon (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) (i : ℕ) :
    Δ i (i + 1) = twist (epsilon Δ i) (canonical i (i + 1)) := by
  sorry

/-- `ss:proof`: if `Δ_{i+1} = T^ε Δᶜⁿ_{i+1}` at `[n]` and `[n+1]`, then
`(1 + T) Δ_i[n+1] = (1 + T) Δᶜⁿ_i[n+1]`. -/
lemma symmetrize_eq_of_succ (hΔ : IsCupIConstruction Δ) {i n : ℕ} {ε : Bool}
    (h₀ : Δ (i + 1) n = twist ε (canonical (i + 1) n))
    (h₁ : Δ (i + 1) (n + 1) = twist ε (canonical (i + 1) (n + 1))) :
    symmetrize (Δ i (n + 1)) = symmetrize (canonical i (n + 1)) := by
  sorry

/-- `ss:proof`, the counting step: if `n - i ≥ 2` and
`∑_U U^ξ ⊗ U^ξ̄ + T^ε Δᶜⁿ_i[n]` is a sum of partition chains, then `ξ ≡ ε`
(a partition chain has `2^{n-i} > 2` summands, while the left side has at
most two summands with a given union). -/
lemma choice_eq_of_eq_sum_partitionChain {i n : ℕ} (hk : i + 2 ≤ n)
    (ξ : DeletedVertices n → Bool) (ε : Bool) (S : Finset (DeletedVertices n))
    (h : (∑ U ∈ Finset.powersetCard (n - i) Finset.univ,
        twist (ξ U) (tensor (parityPart U 0) (parityPart U 1))) + twist ε (canonical i n) =
      ∑ U ∈ S, partitionChain U) :
    ∀ U ∈ Finset.powersetCard (n - i) Finset.univ, ξ U = ε := by
  sorry

/-- `ss:proof`, the induction step: for `n + 1 - i ≥ 2`, if
`Δ_{i+1}[n] = T^{ε'} Δᶜⁿ_{i+1}[n]`, `Δ_{i+1}[n+1] = T^{ε'} Δᶜⁿ_{i+1}[n+1]` and
`Δ_i[n] = T^ε Δᶜⁿ_i[n]`, then `Δ_i[n+1] = T^ε Δᶜⁿ_i[n+1]`. -/
lemma eq_twist_succ (hΔ : IsCupIConstruction Δ) (hirr : IsIrreducible Δ) (hfree : IsFree Δ)
    {i n : ℕ} {ε ε' : Bool} (hk : i + 1 ≤ n)
    (h₀ : Δ (i + 1) n = twist ε' (canonical (i + 1) n))
    (h₁ : Δ (i + 1) (n + 1) = twist ε' (canonical (i + 1) (n + 1)))
    (h : Δ i n = twist ε (canonical i n)) :
    Δ i (n + 1) = twist ε (canonical i (n + 1)) := by
  sorry

/-- `ss:proof`: `Δ_i[n] = T^{ε_i} Δᶜⁿ_i[n]` for all `i, n` (induction on `n - i`). -/
theorem eq_twist_epsilon (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) (i n : ℕ) :
    Δ i n = twist (epsilon Δ i) (canonical i n) := by
  sorry

/-- The classification half of the main theorem, in coefficient form: a
non-zero, irreducible and free cup-i construction is a twist of the canonical
one, with a twist depending on `i` only. -/
theorem classification (hΔ : IsCupIConstruction Δ) (hnz : IsNonzero Δ)
    (hirr : IsIrreducible Δ) (hfree : IsFree Δ) :
    ∃ ε : ℕ → Bool, ∀ i n, Δ i n = twist (ε i) (canonical i n) := by
  sorry

end LeanAxiomatic
