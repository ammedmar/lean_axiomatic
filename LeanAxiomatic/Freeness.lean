import LeanAxiomatic.Canonical

/-!
# Freeness (`sec/freeness.tex`)

For a free construction, `Δ_i[n]` is determined by `(1 + T) Δ_i[n]` up to
transposition of its summands. The paper states these results for `Δ_i[n]`
with `i ≠ n`; we state them for any chain with free support, and recover the
paper's form through `IsFree.isFreeChain`.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-- A chain has free support if no basis element occurs together with its
transpose; in particular no symmetric basis element `V ⊗ V` occurs. -/
def IsFreeChain (ζ : TensorChain n) : Prop :=
  ∀ V W, ζ (V, W) ≠ 0 → ζ (W, V) = 0

/-- For a free construction, `Δ_i[n]` has free support when `i ≠ n`. -/
lemma IsFree.isFreeChain {Δ : Family} (h : IsFree Δ) {i : ℕ} (hin : i ≠ n) :
    IsFreeChain (Δ i n) := by
  sorry

/-- `l:freeness`. Let `ζ` have free support and let `Λ` be a set of basis
elements, none symmetric and no two related by transposition. If
`(1 + T) ζ = (1 + T) ∑_{b ∈ Λ} b`, there is a unique `ξ : Λ → {0, 1}` with
`ζ = ∑_{b ∈ Λ} T^{ξ(b)} b`. -/
theorem existsUnique_eq_sum_twist {ζ : TensorChain n} (hζ : IsFreeChain ζ)
    (Λ : Finset (DeletedVertices n × DeletedVertices n))
    (hΛ : ∀ b ∈ Λ, ∀ c ∈ Λ, (b.2, b.1) ≠ c)
    (h : symmetrize ζ = symmetrize (∑ b ∈ Λ, tensor b.1 b.2)) :
    ∃! ξ : Λ → Bool, ζ = ∑ b : Λ, twist (ξ b) (tensor b.1.1 b.1.2) := by
  sorry

/-- `c:free_zero`: a chain with free support and `(1 + T) ζ = 0` is zero. -/
theorem eq_zero_of_symmetrize_eq_zero {ζ : TensorChain n} (hζ : IsFreeChain ζ)
    (h : symmetrize ζ = 0) : ζ = 0 := by
  sorry

/-- `c:free_xi`: a chain `ζ` with free support and
`(1 + T) ζ = (1 + T) Δᶜⁿ_i[n]`, with `i < n`, is
`∑_{U ∈ P^n_{n-i}} U^ξ ⊗ U^ξ̄` for some `ξ : P^n_{n-i} → {0, 1}`.
(The paper assumes `i ≠ n`; for `i > n` its sum is empty, whereas here
`n - i = 0`, so we assume `i < n`.) -/
theorem exists_eq_sum_twist_parityPart {ζ : TensorChain n} (hζ : IsFreeChain ζ) {i : ℕ}
    (hi : i < n) (h : symmetrize ζ = symmetrize (canonical i n)) :
    ∃ ξ : DeletedVertices n → Bool,
      ζ = ∑ U ∈ Finset.powersetCard (n - i) Finset.univ,
        twist (ξ U) (tensor (parityPart U 0) (parityPart U 1)) := by
  sorry

end LeanAxiomatic
