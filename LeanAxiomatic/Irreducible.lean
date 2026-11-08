import LeanAxiomatic.Chains

/-!
# Irreducibility (`sec/irreducible.tex`)

Partition chains, the augmented boundary, and theorem
`st:augmented_partition_subcomplex`: an irreducible chain whose augmented
boundary has no reducible part is a sum of partition chains. We work with
coefficients throughout; the Koszul and Hopf algebra language of the paper is
not formalized.

The augmented complex `P̂(Δⁿ)` has the same basis as `P(Δⁿ)` together with the
full subset in degree `-1`. Since `TensorChain n` already allows the full
subset, both complexes share the ambient space `TensorChain n`; they differ
only in the boundary.
-/

namespace LeanAxiomatic

variable {n : ℕ}

/-! ### Irreducible chains and the reducible projection -/

/-- A chain is irreducible if every summand `V ⊗ W` has `V ∩ W = ∅`. -/
def IsIrreducibleChain (ζ : TensorChain n) : Prop :=
  ∀ V W, ζ (V, W) ≠ 0 → Disjoint V W

/-- The projection `π_red` onto the span of the reducible basis elements
(those `V ⊗ W` with `V ∩ W ≠ ∅`). -/
def reduciblePart (ζ : TensorChain n) : TensorChain n :=
  fun p => if Disjoint p.1 p.2 then 0 else ζ p

/-- `π_red ζ = 0` exactly when `ζ` is irreducible. -/
lemma reduciblePart_eq_zero_iff (ζ : TensorChain n) :
    reduciblePart ζ = 0 ↔ IsIrreducibleChain ζ := by
  sorry

/-- `π_red` is additive. -/
lemma reduciblePart_add (ζ η : TensorChain n) :
    reduciblePart (ζ + η) = reduciblePart ζ + reduciblePart η := by
  sorry

/-- Sums of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.add {ζ η : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (hη : IsIrreducibleChain η) : IsIrreducibleChain (ζ + η) := by
  sorry

/-- Twists of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.twist {ζ : TensorChain n} (ε : Bool) (hζ : IsIrreducibleChain ζ) :
    IsIrreducibleChain (twist ε ζ) := by
  sorry

/-- Symmetrizations of irreducible chains are irreducible. -/
lemma IsIrreducibleChain.symmetrize {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ) :
    IsIrreducibleChain (symmetrize ζ) := by
  sorry

/-! ### Partition chains -/

/-- The partition chain `ζ_U = ∑ V ⊗ W` over all `V ⊔ W = U`. -/
def partitionChain (U : DeletedVertices n) : TensorChain n :=
  ∑ V ∈ U.powerset, tensor V (U \ V)

/-- The coefficient of `V ⊗ W` in `ζ_U` is `1` exactly when `V ∩ W = ∅` and
`V ∪ W = U`. In particular, partition chains of distinct sets share no basis
elements. -/
lemma partitionChain_apply (U V W : DeletedVertices n) :
    partitionChain U (V, W) = if Disjoint V W ∧ V ∪ W = U then 1 else 0 := by
  sorry

/-- Partition chains are fixed by `T`. -/
lemma transpose_partitionChain (U : DeletedVertices n) :
    transpose (partitionChain U) = partitionChain U := by
  sorry

/-- Sums of partition chains are in the kernel of `1 + T`. -/
lemma symmetrize_sum_partitionChain (S : Finset (DeletedVertices n)) :
    symmetrize (∑ U ∈ S, partitionChain U) = 0 := by
  sorry

/-- Partition chains are irreducible. -/
lemma isIrreducibleChain_partitionChain (U : DeletedVertices n) :
    IsIrreducibleChain (partitionChain U) := by
  sorry

/-! ### The augmented boundary -/

/-- The boundary of a basis element `U` of the augmented complex `P̂(Δⁿ)`, as the
set of its summands: `∂U = ∑_{ū ∉ U} ū.U`, now also in degree `0`. -/
def augmentedSubsetBoundary (U : DeletedVertices n) : Finset (DeletedVertices n) :=
  (Finset.univ \ U).image (fun u => insert u U)

/-- The boundary of `P̂(Δⁿ)^{⊗2}`, the linear extension of
`V ⊗ W ↦ ∂V ⊗ W + V ⊗ ∂W`. -/
def augmentedBoundary (ζ : TensorChain n) : TensorChain n :=
  ∑ p, ζ p • (∑ V' ∈ augmentedSubsetBoundary p.1, tensor V' p.2 +
    ∑ W' ∈ augmentedSubsetBoundary p.2, tensor p.1 W')

/-- `c:boundary_partition_chain`, equation `eq:boundary_partition_chain`:
`∂ζ_U = ∑_{ū ∉ U} ζ_{ū.U}` in the augmented complex. -/
lemma augmentedBoundary_partitionChain (U : DeletedVertices n) :
    augmentedBoundary (partitionChain U) =
      ∑ u ∈ Finset.univ \ U, partitionChain (insert u U) := by
  sorry

/-- `eq:boundary_partition_chain` in the ordinary complex, for `|U| < n`; then
no summand of `ζ_U` has a factor of degree `0`, so both boundaries agree. -/
lemma tensorBoundary_partitionChain_of_card_lt (U : DeletedVertices n) (h : U.card < n) :
    tensorBoundary (partitionChain U) = ∑ u ∈ Finset.univ \ U, partitionChain (insert u U) := by
  sorry

/-! ### The largest irreducible subcomplex -/

/-- Equation `eq:reducible_augmented_boundary`, at a basis element `X ⊗ Y` with
`X ∩ Y = {k}`: for irreducible `ζ`, its coefficient in `∂ζ` is
`⟨ζ; X∖k ⊗ Y⟩ + ⟨ζ; X ⊗ Y∖k⟩`. -/
lemma augmentedBoundary_apply_of_inter_eq_singleton {ζ : TensorChain n}
    (hζ : IsIrreducibleChain ζ) (X Y : DeletedVertices n) (k : Fin (n + 1))
    (hk : X ∩ Y = {k}) :
    augmentedBoundary ζ (X, Y) = ζ (X.erase k, Y) + ζ (X, Y.erase k) := by
  sorry

/-- Equation `eq:reducible_augmented_boundary`: for irreducible `ζ`, the
coefficient of `∂ζ` at `X ⊗ Y` vanishes if `X ∩ Y` has at least two elements. -/
lemma augmentedBoundary_apply_of_one_lt_card_inter {ζ : TensorChain n}
    (hζ : IsIrreducibleChain ζ) (X Y : DeletedVertices n) (h : 1 < (X ∩ Y).card) :
    augmentedBoundary ζ (X, Y) = 0 := by
  sorry

/-- In the proof of `st:augmented_partition_subcomplex`: if `π_red(∂ζ) = 0` then
the coefficients of `ζ` are invariant under basic moves, the transfer of a
single element `k` from the first factor to the second. -/
lemma apply_eq_apply_of_basic_move {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (h : reduciblePart (augmentedBoundary ζ) = 0) (V W : DeletedVertices n)
    (hVW : Disjoint V W) (k : Fin (n + 1)) (hk : k ∈ V) :
    ζ (V, W) = ζ (V.erase k, insert k W) := by
  sorry

/-- In the proof of `st:augmented_partition_subcomplex`: basic moves connect any
two partitions of the same set, so the coefficients of `ζ` are constant on the
partitions of each `U`. -/
lemma apply_eq_apply_of_union_eq {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (h : reduciblePart (augmentedBoundary ζ) = 0) (V W V' W' : DeletedVertices n)
    (hVW : Disjoint V W) (hVW' : Disjoint V' W') (hU : V ∪ W = V' ∪ W') :
    ζ (V, W) = ζ (V', W') := by
  sorry

/-- `st:augmented_partition_subcomplex`: partition chains span the largest
subcomplex of the irreducible subspace of `P̂(Δⁿ)^{⊗2}`. In the form used: an
irreducible chain `ζ` satisfies `π_red(∂ζ) = 0` if and only if it is a sum of
partition chains. -/
theorem reduciblePart_augmentedBoundary_eq_zero_iff {ζ : TensorChain n}
    (hζ : IsIrreducibleChain ζ) :
    reduciblePart (augmentedBoundary ζ) = 0 ↔
      ∃ S : Finset (DeletedVertices n), ζ = ∑ U ∈ S, partitionChain U := by
  sorry

/-- After `st:augmented_partition_subcomplex`: for an irreducible chain of degree
at least `n` (that is, `|V| + |W| ≤ n` on its support), the ordinary and
augmented boundaries have the same reducible part. -/
lemma reduciblePart_tensorBoundary_eq {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (hdeg : ∀ V W, ζ (V, W) ≠ 0 → V.card + W.card ≤ n) :
    reduciblePart (tensorBoundary ζ) = reduciblePart (augmentedBoundary ζ) := by
  sorry

/-- After `st:augmented_partition_subcomplex`: an irreducible chain of degree at
least `n` whose ordinary boundary has no reducible part is a sum of partition
chains. -/
theorem exists_eq_sum_partitionChain {ζ : TensorChain n} (hζ : IsIrreducibleChain ζ)
    (hdeg : ∀ V W, ζ (V, W) ≠ 0 → V.card + W.card ≤ n)
    (h : reduciblePart (tensorBoundary ζ) = 0) :
    ∃ S : Finset (DeletedVertices n), ζ = ∑ U ∈ S, partitionChain U := by
  sorry

end LeanAxiomatic
