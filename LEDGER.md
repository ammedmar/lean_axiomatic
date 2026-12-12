# Progress ledger

Each row links a result of the paper (commit recorded in `README.md`, "Paper
version") to its
Lean declaration. Status is one of: **open** (not stated), **stated**
(statement compiles, proof is `sorry`; no row has this status any more),
**proved** (no `sorry`; axioms checked with `#print axioms`),
**proved (native_decide)** (proved, and depends in addition on the axioms
recorded by the `native_decide` computations of
`Examples/NonIrreducible.lean`), **definition(s)** (a definition; nothing to
prove) and **statement** (a definition of type `Prop` that expresses a theorem
of the paper; the theorem is proved by the declaration named in another row).

All Lean declarations are in the namespace `LeanAxiomatic`. Files are in
`LeanAxiomatic/`. The statement phase for certificate version 1 (coefficient
families, deliverable 1 of `FORMALIZATION_PLAN.md`) was completed on
8 November 2026. The owner approved `Main.lean` on 9 November 2026 and the
proof phase began. On 10 November 2026 the proof of `main_theorem` was
completed: the build has no `sorry` and no warnings, and `#print axioms
main_theorem` reports `propext`, `Classical.choice`, `Quot.sound` only. On
13 November 2026 the proof of `main_theorem_bridge` (deliverable 3, the
paper's formulation) was completed with the same checks.

## Main theorem (trusted statement)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `ss:main_theorem` | Statement of the main theorem, coefficient form | `MainTheorem` (definition) | `Main.lean` | statement |
| `ss:main_theorem` | Proof of the main theorem | `main_theorem` | `MainTheorem.lean` | proved |

## Basic facts about chains (used without comment in the paper)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| — | Coefficients of a basis element | `tensor_apply` | `Chains.lean` | proved |
| — | Coefficients of a sum of basis elements ∑_{b∈Λ} b | `sum_tensor_apply` | `Chains.lean` | proved |
| — | T is an involution | `transpose_transpose` | `Chains.lean` | proved |
| — | T is additive | `transpose_add` | `Chains.lean` | proved |
| — | T(V ⊗ W) = W ⊗ V | `transpose_tensor` | `Chains.lean` | proved |
| — | T^ε is additive | `twist_add` | `Chains.lean` | proved |
| — | T^ε commutes with sums | `twist_sum` | `Chains.lean` | proved |
| — | (1 + T)ζ is fixed by T | `transpose_symmetrize` | `Chains.lean` | proved |
| — | (1 + T)T^ε = (1 + T) | `symmetrize_twist` | `Chains.lean` | proved |
| — | 1 + T is additive | `symmetrize_add` | `Chains.lean` | proved |
| `s:proof` ("used without further mention") | Symmetric basis elements have coefficient 0 in the image of 1 + T | `symmetrize_apply_self` | `Chains.lean` | proved |
| — | ∂ is additive | `tensorBoundary_add` | `Chains.lean` | proved |
| — | ∂0 = 0 | `tensorBoundary_zero` | `Chains.lean` | proved |
| — | ∂ commutes with sums | `tensorBoundary_sum` | `Chains.lean` | proved |
| — | ∂ of a basis element | `tensorBoundary_tensor` | `Chains.lean` | proved |
| — | ∂ commutes with T | `tensorBoundary_transpose` | `Chains.lean` | proved |
| — | ∂ commutes with T^ε | `tensorBoundary_twist` | `Chains.lean` | proved |
| — | ∑ⱼ P(δⱼ)^{⊗2} is additive | `faceSum_add` | `Chains.lean` | proved |
| `ss:i_equals_n_minus_1`, `ss:proof` | Coface maps commute with T | `faceSum_twist` | `Chains.lean` | proved |
| `ss:i_equals_n_minus_1`, `ss:proof` | Δ_i ∂[n+1] determined by Δ_i[n], up to twist | `Family.onBoundary_succ_of_eq_twist` | `Chains.lean` | proved |
| — | T, T^ε, 1 + T kill 0 | `transpose_zero`, `twist_zero`, `symmetrize_zero` | `Chains.lean` | proved |
| — | T commutes with scalars and sums | `transpose_smul`, `transpose_sum` | `Chains.lean` | proved |
| — | T ∂(V ⊗ W) = ∂(W ⊗ V) | `transpose_boundaryOfBasis` | `Chains.lean` | proved |
| — | A chain fixed by T is killed by 1 + T | `symmetrize_eq_zero_of_transpose_eq` | `Chains.lean` | proved |
| — | Summands of ∂U | `mem_subsetBoundary`, `filter_mem_subsetBoundary` | `Chains.lean` | proved |
| — | Coefficients of a linear extension of V ⊗ W ↦ ∑ V' ⊗ W (resp. ∑ V ⊗ W') | `sum_smul_sum_tensor_left_apply`, `sum_smul_sum_tensor_right_apply` | `Chains.lean` | proved |
| — | ⟨∂ζ; X ⊗ Y⟩ = ∑_{x∈X} ⟨ζ; X∖x ⊗ Y⟩ + ∑_{y∈Y} ⟨ζ; X ⊗ Y∖y⟩, factors of degree 0 excluded | `tensorBoundary_apply` | `Chains.lean` | proved |
| — | Pushforwards and P(δⱼ)^{⊗2} are additive | `pushforward_add`, `cofacePush_add` | `Chains.lean` | proved |
| — | P(δⱼ)^{⊗2} commutes with T | `cofacePush_transpose` | `Chains.lean` | proved |

## Canonical construction (`sec/existence.tex`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `sec/existence.tex` | U = U⁰ ∪ U¹ | `parityPart_zero_union_one` | `Canonical.lean` | proved |
| `sec/existence.tex` | U⁰ ∩ U¹ = ∅ | `disjoint_parityPart_zero_one` | `Canonical.lean` | proved |
| `sec/freeness.tex` ("parameterized by U = U⁰ ∪ U¹") | The parity split U ↦ (U⁰, U¹) and its injectivity | `paritySplit`, `paritySplit_injective` | `Canonical.lean` | proved |
| `sec/existence.tex` | Membership in U^ε, ind_U ∈ {0, 1}, U¹ = U ∖ U⁰, characterizations of U⁰ = X and U¹ = X | `mem_parityPart`, `indexParity_eq_zero_or_one`, `parityPart_one_eq_sdiff`, `parityPart_zero_eq_iff`, `parityPart_one_eq_iff` | `Canonical.lean` | proved |
| — | In the full set every index is 1: {0,…,n}⁰ = ∅ | `position_univ`, `indexParity_univ`, `parityPart_univ_zero` | `Canonical.lean` | proved |
| `sec/existence.tex` | Coefficients of the canonical elements | `canonical_apply` | `Canonical.lean` | proved |
| `sec/existence.tex` | Canonical elements vanish for i > n | `canonical_eq_zero_of_lt` | `Canonical.lean` | proved |
| `ss:canonical_special_cases` | Δᶜⁿ_n[n] = ∅ ⊗ ∅ | `canonical_self` | `Canonical.lean` | proved |
| — | {u}^ε | `parityPart_singleton` | `Canonical.lean` | proved |
| `ss:canonical_special_cases` | Formula for Δᶜⁿ_{n-1}[n] | `canonical_sub_diag` | `Canonical.lean` | proved |
| — | The subsets of {0, …, n} with n elements are the complements {k}ᶜ | `powersetCard_eq_image_compl_singleton` | `Canonical.lean` | proved |
| — | Position, index and parity split in {k}ᶜ: ({k}ᶜ)⁰ = {k+1, …, n}, ({k}ᶜ)¹ = {0, …, k-1} | `position_compl_singleton`, `indexParity_compl_singleton`, `parityPart_compl_singleton_zero`, `parityPart_compl_singleton_one` | `Canonical.lean` | proved |
| — (used in `sec/introduction.tex`, not a numbered result; complements `ss:canonical_special_cases`) | Δᶜⁿ_0[n] is the Alexander–Whitney diagonal ∑ₖ [0, …, k] ⊗ [k, …, n], for all n | `canonical_zero` | `Canonical.lean` | proved |
| — | A summand of Δᶜⁿ_i[n] is U⁰ ⊗ U¹ with U = V ∪ W ∈ Pⁿ_{n-i} | `of_canonical_ne_zero` | `Canonical.lean` | proved |
| `sec/existence.tex` | Canonical elements are graded | `canonical_graded` | `Canonical.lean` | proved |
| `sec/existence.tex`, citing `medina2025fast_sq` Thm 10 | Canonical elements satisfy the cup-i identity (direct proof by comparing coefficients, see the rows below) | `canonical_identity` | `CanonicalIdentity.lean` | proved |
| `sec/existence.tex` | Canonical elements form a cup-i construction | `isCupIConstruction_canonical` | `Existence.lean` | proved (assembled from the two rows above) |
| `t:existence` | Non-zero | `isNonzero_canonical` | `Existence.lean` | proved |
| `t:existence` | Irreducible | `isIrreducible_canonical` | `Existence.lean` | proved |
| `t:existence` | Free | `isFree_canonical` | `Existence.lean` | proved |
| `t:existence` (proof) | ind_U(j) = ind_U(j+1) when j, j+1 ∈ U (only j ∈ U is needed; the hypothesis j+1 ∈ U was dropped) | `indexParity_succ` | `Existence.lean` | proved |
| `t:existence` (proof), `eq:codegeneracies` | P(σⱼ)(U) = 0 when j, j+1 ∉ U | `codegeneracy_eq_none` | `Existence.lean` | proved |
| `t:existence` (proof) | P(σⱼ) kills U⁰ or U¹ | `codegeneracy_parityPart_eq_none` | `Existence.lean` | proved |
| `t:existence` | Simplicial (codegeneracy criterion) | `isSimplicial_canonical` | `Existence.lean` | proved |

## Proof of the cup-i identity for the canonical construction (`CanonicalIdentity.lean`)

The paper cites `medina2025fast_sq`, Theorem 10; the Lean proof is direct. The
coefficient of `X ⊗ Y` on both sides is compared in three cases: `|X ∩ Y| ≥ 2`,
`X ∩ Y = {k}` (the "reducible identity"), and `X ∩ Y = ∅` (the "irreducible
identity").

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `eq:codegeneracies`, `t:irreducible_implies_simplicial` (proof) | σ_k(X∖k), the inverse of P(δ_k) on sets containing k | `cofaceInv`, `cofaceInv_coface`, `coface_cofaceInv`, `mem_coface`, … | `CanonicalIdentity.lean` | proved |
| `t:irreducible_implies_simplicial` (proof), "P(δ_m)^{⊗2}(A ⊗ B) = X ⊗ Y forces m = k" | ⟨∑ⱼ P(δⱼ)^{⊗2}ζ; X ⊗ Y⟩ = ∑_{k ∈ X∩Y} ⟨ζ; σ_k(X∖k) ⊗ σ_k(Y∖k)⟩ | `cofacePush_apply`, `faceSum_apply` | `CanonicalIdentity.lean` | proved |
| — | P(δ_k) preserves the index function | `val_succAbove`, `filter_lt_coface`, `position_coface`, `indexParity_coface`, `parityPart_coface` | `CanonicalIdentity.lean` | proved |
| — | (P(δ_k)U)^ε as δ_k(U^ε), with or without k | `parityPart_coface_eq_image_iff`, `parityPart_coface_eq_coface_iff`, `card_coface`, `erase_coface` | `CanonicalIdentity.lean` | proved |
| `eq:coefficient_comparison` for Δᶜⁿ | Reducible identity: ⟨Δᶜⁿ_i[n+1]; X∖k ⊗ Y⟩ + ⟨Δᶜⁿ_i[n+1]; X ⊗ Y∖k⟩ = ⟨Δᶜⁿ_i[n]; σ_k(X∖k) ⊗ σ_k(Y∖k)⟩ | `canonical_coface_apply` | `CanonicalIdentity.lean` | proved |
| — | Cut points of a finite linearly ordered set for a predicate, and their number mod 2 | `IsCut`, `card_filter_isCut` | `CanonicalIdentity.lean` | proved |
| — | Removing u from U flips the index above u | `position_erase`, `indexParity_erase` | `CanonicalIdentity.lean` | proved |
| — | (U∖u)^0 = X∖u iff u is a cut point for the agreement of X with U^0 | `parityPart_erase_eq_iff`, `canonical_erase_apply` | `CanonicalIdentity.lean` | proved |
| — | X agrees with U^0 everywhere (nowhere) iff (U^0, U^1) = (X, Y) (resp. (Y, X)) | `filter_not_agree_eq_empty_iff`, `filter_agree_eq_empty_iff` | `CanonicalIdentity.lean` | proved |
| — | Irreducible identity: ⟨∂Δᶜⁿ_i[n]; X ⊗ Y⟩ = ⟨(1+T)Δᶜⁿ_{i-1}[n]; X ⊗ Y⟩ for X ∩ Y = ∅ | `tensorBoundary_canonical_apply_of_disjoint` | `CanonicalIdentity.lean` | proved |
| — | Δᶜⁿ_i∂[n] is reducible; (1+T)Δᶜⁿ_{i-1}[n] is irreducible | `onBoundary_canonical_apply_of_disjoint`, `symmetrize_prev_canonical_apply_of_not_disjoint`, `isIrreducibleChain_canonical` | `CanonicalIdentity.lean` | proved |
| — | At reducible X ⊗ Y, ∂Δᶜⁿ_i[n] and Δᶜⁿ_i∂[n] have the same coefficient | `tensorBoundary_canonical_apply_of_not_disjoint` | `CanonicalIdentity.lean` | proved |

## Irreducibility (`sec/irreducible.tex`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `sec/irreducible.tex` | π_red ζ = 0 iff ζ irreducible | `reduciblePart_eq_zero_iff` | `Irreducible.lean` | proved |
| `sec/irreducible.tex` | π_red is additive | `reduciblePart_add` | `Irreducible.lean` | proved |
| — | Irreducible chains are closed under +, T^ε, 1 + T | `IsIrreducibleChain.add`, `.twist`, `.symmetrize` | `Irreducible.lean` | proved |
| `sec/irreducible.tex` | Coefficients of a partition chain | `partitionChain_apply` | `Irreducible.lean` | proved |
| `sec/irreducible.tex` | Partition chains are fixed by T | `transpose_partitionChain` | `Irreducible.lean` | proved |
| `sec/irreducible.tex` | Sums of partition chains are killed by 1 + T | `symmetrize_sum_partitionChain` | `Irreducible.lean` | proved |
| `sec/irreducible.tex` | Partition chains are irreducible | `isIrreducibleChain_partitionChain` | `Irreducible.lean` | proved |
| `c:boundary_partition_chain` (`eq:boundary_partition_chain`) | ∂ζ_U = ∑_{ū ∉ U} ζ_{ū.U}, augmented | `augmentedBoundary_partitionChain` | `Irreducible.lean` | proved |
| `eq:boundary_partition_chain`, ordinary complex | Same, ordinary boundary, for \|U\| < n | `tensorBoundary_partitionChain_of_card_lt` | `Irreducible.lean` | proved |
| `eq:reducible_augmented_boundary` | Reducible coefficient when X ∩ Y = {k} | `augmentedBoundary_apply_of_inter_eq_singleton` | `Irreducible.lean` | proved |
| `eq:reducible_augmented_boundary` | Reducible coefficient vanishes when \|X ∩ Y\| ≥ 2 | `augmentedBoundary_apply_of_one_lt_card_inter` | `Irreducible.lean` | proved |
| `st:augmented_partition_subcomplex` (proof) | Invariance under basic moves | `apply_eq_apply_of_basic_move` | `Irreducible.lean` | proved |
| `st:augmented_partition_subcomplex` (proof) | Constancy on partitions of a fixed union | `apply_eq_apply_of_union_eq` | `Irreducible.lean` | proved |
| `st:augmented_partition_subcomplex` | Irreducible ζ has π_red(∂ζ) = 0 iff it is a sum of partition chains | `reduciblePart_augmentedBoundary_eq_zero_iff` | `Irreducible.lean` | proved |
| `sec/irreducible.tex`, paragraph after `st:augmented_partition_subcomplex` | Ordinary and augmented boundaries have the same reducible part in degree ≥ n (irreducibility, assumed in the paper, is not needed and was dropped from the statement) | `reduciblePart_tensorBoundary_eq` | `Irreducible.lean` | proved |
| `sec/irreducible.tex`, same paragraph | Ordinary-complex version of `st:augmented_partition_subcomplex` | `exists_eq_sum_partitionChain` | `Irreducible.lean` | proved |
| — | Irreducible chains are closed under finite sums | `IsIrreducibleChain.zero`, `IsIrreducibleChain.sum` | `Irreducible.lean` | proved |
| — | Summands of ∂̂U | `mem_augmentedSubsetBoundary`, `filter_mem_augmentedSubsetBoundary` | `Irreducible.lean` | proved |
| `eq:reducible_augmented_boundary` (general form) | ⟨∂̂ζ; X ⊗ Y⟩ = ∑_{x∈X} ⟨ζ; X∖x ⊗ Y⟩ + ∑_{y∈Y} ⟨ζ; X ⊗ Y∖y⟩ | `augmentedBoundary_apply` | `Irreducible.lean` | proved |
| — | ∂̂ is additive and commutes with sums | `augmentedBoundary_add`, `augmentedBoundary_zero`, `augmentedBoundary_sum` | `Irreducible.lean` | proved |
| `c:boundary_partition_chain` (proof, reducible terms) | π_red(∂̂ζ_U) = 0: the two reducible contributions cancel | `augmentedBoundary_partitionChain_apply_of_not_disjoint` | `Irreducible.lean` | proved |
| `sec/irreducible.tex` ("agrees with its image in the ordinary complex") | ∂ = ∂̂ on chains whose factors have positive degree | `tensorBoundary_eq_augmentedBoundary` | `Irreducible.lean` | proved |

## Freeness (`sec/freeness.tex`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `l:dual_axioms` (2), as used in `sec/freeness.tex` | Free constructions have free-support chains for i ≠ n | `IsFree.isFreeChain` | `Freeness.lean` | proved |
| `l:freeness` | Free chain determined by its symmetrization up to transposition of summands | `existsUnique_eq_sum_twist` | `Freeness.lean` | proved |
| `c:free_zero` | Free chain with (1 + T)ζ = 0 is zero | `eq_zero_of_symmetrize_eq_zero` | `Freeness.lean` | proved |
| `c:free_xi` | Free chain with (1 + T)ζ = (1 + T)Δᶜⁿ_i[n] is ∑ U^ξ ⊗ U^ξ̄ (assumes i < n) | `exists_eq_sum_twist_parityPart` | `Freeness.lean` | proved |
| `l:freeness` (proof), "⟨(1+T)ζ; b⟩ = ⟨ζ; b⟩ + ⟨ζ; Tb⟩" | Coefficients of the symmetrization of ∑_{b∈Λ} b | `symmetrize_sum_tensor_apply` | `Freeness.lean` | proved |
| `l:freeness` (proof) | Coefficients of ∑_{b∈Λ} T^{ξ(b)} b | `twist_tensor`, `sum_twist_tensor_apply` | `Freeness.lean` | proved |
| `sec/freeness.tex`, paragraph before `c:free_zero` | The U⁰ ⊗ U¹ (U ≠ ∅) are not symmetric and pairwise not transposes | `paritySplit_swap_ne` | `Canonical.lean` | proved |

## Main proof (`sec/proof.tex`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `ss:i_geq_n` | Δ_i[n] = 0 for i > n | `eq_zero_of_lt` | `Proof.lean` | proved |
| `ss:i_geq_n` | Δ_n[n] is 0 or ∅ ⊗ ∅ | `diag_eq_zero_or` | `Proof.lean` | proved |
| `ss:i_geq_n`, first contradiction | Δ_n[n] = ∅⊗∅ ⇒ Δ_{n+1}[n+1] ≠ 0 | `diag_succ_ne_zero` | `Proof.lean` | proved |
| `ss:i_geq_n`, second contradiction | Δ_{n+1}[n+1] = ∅⊗∅ ⇒ Δ_n[n] ≠ 0 | `diag_ne_zero_of_succ` | `Proof.lean` | proved |
| `ss:i_geq_n`, zero case | All Δ_n[n] = 0 ⇒ Δ = 0 | `eq_zero_of_diag_eq_zero` | `Proof.lean` | proved |
| `ss:i_geq_n` | Δ_n[n] = Δᶜⁿ_n[n] | `diag_eq_canonical` | `Proof.lean` | proved |
| `ss:i_geq_n` | Δ_i[n] = Δᶜⁿ_i[n] for i ≥ n | `eq_canonical_of_le` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1`, `ss:proof` (`eq:main proof a`) | π_red ∂ of the deviation vanishes | `reduciblePart_tensorBoundary_deviation` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1`, `ss:proof` | The deviation is a sum of partition chains | `exists_deviation_eq_sum_partitionChain` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1` | (1 + T)Δ_{n-1}[n] = (1 + T)Δᶜⁿ_{n-1}[n] | `symmetrize_sub_diag` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1` | Δ_{n-1}[n] + Δᶜⁿ_{n-1}[n] = ∑_{ξ{u}=1} ζ_{u} | `sub_diag_add_canonical` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1`, last paragraph | ∂∑_{u∈S} ζ_{u} = 0 ⇒ ξ constant | `eq_empty_or_eq_univ_of_tensorBoundary_eq_zero` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1`, `eq:bd_triangle`, n = 1 | ∂(Δ_0[1] + Δᶜⁿ_0[1]) = 0 | `tensorBoundary_sub_diag_deviation_zero` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1`, `eq:bd_triangle`, n ≥ 2 | Same, from the induction hypothesis | `tensorBoundary_sub_diag_deviation_succ` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1` | Δ_{n-1}[n] = T^ε Δᶜⁿ_{n-1}[n] | `sub_diag` | `Proof.lean` | proved |
| `ss:proof` | Definition of ε_i from Δ_i[i+1] | `epsilon` (definition) | `Proof.lean` | — |
| `ss:proof` | Δ_i[i+1] = T^{ε_i} Δᶜⁿ_i[i+1] | `sub_diag_eq_twist_epsilon` | `Proof.lean` | proved |
| `ss:proof` | (1 + T)Δ_i[n] = (1 + T)Δᶜⁿ_i[n] from level i+1 | `symmetrize_eq_of_succ` | `Proof.lean` | proved |
| `ss:proof`, counting step | 2^{n-i} > 2 forces ξ ≡ ε | `choice_eq_of_eq_sum_partitionChain` | `Proof.lean` | proved |
| `ss:proof`, induction step | Propagation of T^{ε} from n to n+1 | `eq_twist_succ` | `Proof.lean` | proved |
| `ss:proof` | Δ_i[n] = T^{ε_i} Δᶜⁿ_i[n] for all i, n | `eq_twist_epsilon` | `Proof.lean` | proved |
| `s:proof` | Classification, coefficient form | `classification` | `Proof.lean` | proved |
| — | Δ_i[n] and Δ_{i-1}[n] are irreducible chains | `IsIrreducible.chain`, `IsIrreducible.prev` | `Proof.lean` | proved |
| — | Summands of Δ_i[n] have degree ≥ n | `IsCupIConstruction.card_add_card_le` | `Proof.lean` | proved |
| — | The identity solved for ∂Δ_i[n] | `IsCupIConstruction.tensorBoundary_eq` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1`, `ss:proof` | ∂(Δ_i[n+1] + T^ε Δᶜⁿ_i[n+1]) = (1+T)Δ_{i-1}[n+1] + (1+T)Δᶜⁿ_{i-1}[n+1] | `tensorBoundary_deviation` | `Proof.lean` | proved |
| `ss:i_geq_n`, `ss:i_equals_n_minus_1` | (1+T)Δᶜⁿ_{n-1}[n] = ∑_u ζ_{u}, and ∂(∅ ⊗ ∅) equals it | `symmetrize_canonical_sub_diag`, `tensorBoundary_tensor_empty_empty` | `Proof.lean` | proved |
| `ss:i_geq_n` | ⟨∂ζ; {u} ⊗ {u}⟩ = ⟨ζ; ∅ ⊗ {u}⟩ + ⟨ζ; {u} ⊗ ∅⟩ | `tensorBoundary_apply_singleton_self` | `Proof.lean` | proved |
| `ss:i_geq_n` | Δ_n[n] = ∅ ⊗ ∅ ⇒ (1+T)Δ_{n-1}[n] = (1+T)Δᶜⁿ_{n-1}[n] | `symmetrize_sub_diag_of_diag` | `Proof.lean` | proved |
| `ss:i_geq_n` | Δ_n[n], Δ_{n+1}[n+1] both zero or both ∅ ⊗ ∅ | `diag_eq_zero_iff_succ` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1` | Coefficients of ∑_{u∈S} ζ_{u} at ∅ ⊗ {w}, {w} ⊗ ∅ | `sum_partitionChain_singleton_apply` | `Proof.lean` | proved |
| `ss:i_equals_n_minus_1` | eq:bd_triangle ⇒ ξ constant ⇒ Δ_{n-1}[n] = T^ε Δᶜⁿ_{n-1}[n] | `sub_diag_of_tensorBoundary_eq_zero` | `Proof.lean` | proved |
| `ss:proof`, counting step | Coefficients of ∑_U U^ξ ⊗ U^ξ̄ at a partition of U₀ | `sum_twist_tensor_parityPart_apply` | `Proof.lean` | proved |
| `ss:proof`, "2^{n-i} > 2" | A set with ≥ 2 elements has a partition other than p, Tp | `exists_partition_ne` | `Proof.lean` | proved |
| `ss:proof`, "fixed by T" | T^ε Δᶜⁿ_i[n] = Δᶜⁿ_i[n] for n ≤ i | `twist_canonical_of_le` | `Proof.lean` | proved |

## Bridge to the paper's formulation (deliverable 3)

Design in `FORMALIZATION_PLAN.md` (D1–D6). `MainBridge.lean` is the second
trusted statement file; it imports only Mathlib and the definition files
`Bridge/SemiSimplicial.lean`, `Bridge/Faces.lean`, `Bridge/Cochains.lean`.
Statement phase completed on 10 November 2026; the owner approved
`MainBridge.lean` on 12 November 2026 and the proofs began. The dimension of a
face `d_U x` is now given by a hypothesis `|{0,…,n} ∖ U| = m + 1` instead of
being computed as `n - |U|` (recorded in the plan, D1), which removes all
casts from the face relations.

### Semi-simplicial sets (`Bridge/SemiSimplicial.lean`, Mathlib style, Mathlib only)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| Standard (used in `ss:equivalence_of_functors` without definition) | Cofaces of the semi-simplex category and compatibility with `SimplexCategory.δ` | `SemiSimplexCategory.δ`, `homEquiv_δ`, `toSimplexCategory_map_δ` | `Bridge/SemiSimplicial.lean` | proved |
| Standard (the cosimplicial identities, used in `ss:equivalence_of_functors` without being stated) | `δ_j δ_i = δ_i δ_{j-1}` for `i < j`, and `d_i d_{j+1} = d_j d_i` | `SemiSimplexCategory.δ_comp_δ`, `SemiSimplicialObject.δ_comp_δ` | `Bridge/SemiSimplicial.lean` | proved |
| `st:chains_functor_equivalence` (on morphisms) | Morphisms `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` ↔ subsets of cardinality m+1 | `homOfFinset`, `image`, `homEquivFinset`, `image_homOfFinset` | `Bridge/SemiSimplicial.lean` | proved |
| — | Image of `δ i` is the complement of `{i}` | `image_δ` | `Bridge/SemiSimplicial.lean` | proved |
| `s:statement` ("contravariant functors from the injective simplex category") | Semi-simplicial objects, face maps `d_i` and faces along a subset of retained vertices | `SemiSimplicialObject`, `.δ`, `.face`, `face_naturality` | `Bridge/SemiSimplicial.lean` | proved |
| — | Faces along the full set and composition of faces | `face_univ`, `face_face` | `Bridge/SemiSimplicial.lean` | proved |
| `s:statement` ("simplicial sets without degeneracy maps") | Underlying semi-simplicial object of a simplicial object; `SSet.toSemiSSet` | `SimplicialObject.toSemiSimplicialObject`, `toSemiSimplicialObject_δ`, `SSet.toSemiSSet` | `Bridge/SemiSimplicial.lean` | proved |
| `s:statement` (semi-simplicial sets, `Δⁿ`), `ss:naturality` | Semi-simplicial sets, standard semi-simplices `Δₛ[n]`, their simplices as morphisms, Yoneda | `SemiSSet`, `stdSimplex`, `stdSimplex.objEquiv`, `yonedaEquiv`, `stdSimplex.top` | `Bridge/SemiSimplicial.lean` | definitions |
| `ss:naturality` (pointwise Yoneda) | The map classifying `x` sends `[n]` to `x` and `f` to `X.map f.op x`; functoriality of `Δₛ[n]` on simplices | `yonedaEquiv_symm_app_top`, `yonedaEquiv_symm_app`, `stdSimplex.map_app_objEquiv_symm`, `stdSimplex.obj_map_objEquiv_symm` | `Bridge/SemiSimplicial.lean` | proved |
| D2 (finiteness) | `Δₛ[n]` has finitely many simplices, none above dimension n | `stdSimplex.isEmpty_obj`, `stdSimplex.fintypeObj` | `Bridge/SemiSimplicial.lean` | proved |

### Faces by deleted vertices (`Bridge/Faces.lean`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:statement` (`d_U`) | The face `d_U x`, of the dimension `m` with \|{0,…,n} ∖ U\| = m + 1 | `card_univ_sdiff_eq`, `deletedFace`, `deletedFace_congr` | `Bridge/Faces.lean` | proved |
| `st:chains_functor_equivalence` (proof), `∂ d_U[n] = ∑ d_{ū.U}[n]` | `d_j (d_U x) = d_{U ∪ {v}} x` for `v` the `j`-th retained vertex | `retainedVertex`, `card_univ_sdiff_insert`, `δ_deletedFace` | `Bridge/Faces.lean` | proved |
| — | `d_∅ x = x`, `d_{j} = d_j`, naturality of `d_U` | `deletedFace_empty`, `deletedFace_singleton`, `deletedFace_naturality` | `Bridge/Faces.lean` | proved |
| `s:statement` ("(proper) face") | `y = d_U x` for some (non-empty) `U` | `IsFace`, `IsProperFace`, `IsFace.refl`, `IsProperFace.lt` | `Bridge/Faces.lean` | proved |
| `s:statement` (faces of faces; used without proof) | `d_{U'} (d_U x) = d_V x`; the faces of `d_U x` are the `d_V x` with `U ⊆ V`; distinct `V₁, V₂` give distinct faces of a simplex of `Δₛ[n]` | `deletedFace_deletedFace`, `exists_subset_of_isFace_deletedFace`, `exists_deletedFace_eq_of_subset`, `stdSimplex.deletedFace_deletedFace_injective` | `Bridge/Faces.lean` | proved |
| `st:chains_functor_equivalence` (on simplices) | Every simplex of `Δₛ[n]` is `d_U [n]` for a unique `U` | `stdSimplex.deletedFace`, `stdSimplex.deletedFace_injective`, `stdSimplex.exists_eq_deletedFace` | `Bridge/Faces.lean` | proved |

### Cochains (`Bridge/Cochains.lean`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:statement` (the cochains `C^∨(X)`) | Cochains, degree, coboundary `δ = ∑ d_j^∗`, `δδ = 0`, degree of `δα` | `Cochain`, `Cochain.HasDegree`, `coboundary`, `coboundary_coboundary`, `HasDegree.coboundary` | `Bridge/Cochains.lean` | proved |
| `s:statement` (naturality) | Pullback of cochains and its compatibility with `δ` | `pullback`, `pullback_coboundary` | `Bridge/Cochains.lean` | proved |
| `s:statement` ("identify simplices with their cochain basis elements") | Indicator cochains | `indicator`, `indicator_hasDegree`, `indicator_apply` | `Bridge/Cochains.lean` | proved |
| D2 (finiteness) | Cochains of a finite semi-simplicial set are sums of indicators | `eq_sum_indicator_of_finite` | `Bridge/Cochains.lean` | proved |
| `s:statement`, `ss:naturality` (normalized cochains of a simplicial set), D4 | Vanishing on degenerate simplices | `SSet.VanishesOnDegenerate` | `Bridge/Cochains.lean` | definition |

### Trusted statement (`MainBridge.lean`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:statement` ("Unpacking this structure") | Cup-i product structure on `C^∨(X)`: products, degree, defining identity | `cupPrev`, `CupIStructure` | `MainBridge.lean` | definition |
| `s:statement` | Semi-simplicial cup-i construction (naturality) | `CupIConstruction`, `.cup` | `MainBridge.lean` | definition |
| `s:statement` (axioms), D6 (irreducible and free are stated on the `Δₛ[n]`, as in the paper; revised 12 November 2026, when the version of the paper then followed stated them over all semi-simplicial sets, which is false for the canonical construction) | Non-zero, irreducible, free | `CupIConstruction.IsNonzero`, `.IsIrreducible`, `.IsFree` | `MainBridge.lean` | definitions |
| `s:statement` (simplicial), D4 | Preservation of normalized cochains | `CupIConstruction.IsSimplicial` | `MainBridge.lean` | definition |
| `s:statement` (isomorphism, automorphisms of W), D5 | Isomorphism as a twist `ε : ℕ → {0,1}` | `CupIConstruction.IsIsomorphic` | `MainBridge.lean` | definition |
| `ss:main_theorem` | The main theorem in the paper's formulation | `MainTheoremBridge` (definition) | `MainBridge.lean` | statement |
| `ss:main_theorem` | Its proof | `main_theorem_bridge` | `Bridge/Main.lean` | proved |

### Correspondence with coefficient families (`Bridge/Correspondence.lean`, `Bridge/Axioms.lean`, `Bridge/Simplicial.lean`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `ss:naturality`, `ss:axioms_revisited` | The coefficient family of a construction | `toFamily` | `Bridge/Correspondence.lean` | definition |
| `ss:naturality`, `ss:axioms_revisited` | It is a cup-i construction in coefficient form | `isCupIConstruction_toFamily` | `Bridge/Correspondence.lean` | proved |
| `ss:naturality` (`Δ_i(x) = P(x)^{⊗2} Δ_i[m]`) | The products defined by a family, bilinear | `faceTerm`, `faceTerm_add`, `faceTerm_smul`, `ofFamilyCup`, `ofFamilyCup_apply` | `Bridge/Correspondence.lean` | proved / definitions |
| `ss:naturality` | The three terms of the identity as pairings with `Δ_i ∂[n]` and the two halves of `∂Δ_i[n]`; the left side as a pairing with `(1+T)Δ_{i-1}[n]` | `faceTerm_δ`, `faceTerm_coboundary`, `coboundary_ofFamilyCup`, `ofFamilyCup_coboundary_left`, `ofFamilyCup_coboundary_right`, `ofFamilyCup_identity_formula`, `ofFamilyCup_prev_formula` | `Bridge/Correspondence.lean` | proved |
| `ss:naturality` | Degree, identity and naturality of these products | `ofFamilyCup_degree`, `ofFamilyCup_identity`, `ofFamilyCup_natural` | `Bridge/Correspondence.lean` | proved |
| `ss:naturality` | The construction of a coefficient family | `ofFamily` | `Bridge/Correspondence.lean` | definition |
| `ss:naturality`, first sentence | A construction is determined by its values on the `Δₛ[n]` | `CupIConstruction.ext_of_eq_on_stdSimplex` | `Bridge/Correspondence.lean` | proved |
| D2 (finiteness), `ss:axioms_revisited` | Basis cochains `d_U[n]^∗` of `Δₛ[n]`, their coefficients, and the expansion of every cochain of `Δₛ[n]` | `stdSimplex.basisCochain`, `faceTerm_basisCochain`, `cochain_eq_sum_basisCochain`, `sum_mul_faceTerm_basisCochain` | `Bridge/Correspondence.lean` | proved |
| `ss:naturality` (`Δ_i(x) = P(x)^{⊗2}Δ_i[m]`) | The products of a construction are those of its coefficient family | `cup_eq_ofFamilyCup` | `Bridge/Correspondence.lean` | proved |
| `ss:naturality` | The two assignments are inverse | `toFamily_ofFamily`, `ofFamily_toFamily_stdSimplex`, `ofFamily_toFamily`, `toFamily_injective` | `Bridge/Correspondence.lean` | proved |
| `s:statement` (non-zero) | Non-zero ↔ non-zero family | `isNonzero_iff` | `Bridge/Axioms.lean` | proved |
| `l:dual_axioms` (1) | Irreducible ↔ coefficient form | `isIrreducible_iff` | `Bridge/Axioms.lean` | proved |
| — | Coefficients as values on faces of `[n]`; a non-zero value of `d_V[n]^∗` on `d_{V₁} z` means `d_{V₁} z = d_V[n]`, which forces `U ⊆ V` for `z = d_U[n]` | `toFamily_eq_zero_of_univ`, `toFamily_eq_cup_indicator`, `faceTerm_indicator_ne_zero`, `faceTerm_indicator_of_eq`, `subset_of_deletedFace_eq` | `Bridge/Axioms.lean` | proved |
| `l:dual_axioms` (2) (revised: unconditional) | Free ↔ coefficient-free. Coefficient-free ⇒ free on the faces of `[n]`; free ⇒ coefficient-free by the degree axiom: for a summand `V ⊗ W` of `Δ_i[n]`, `d_V[n]^∗ ∪_i d_W[n]^∗` and `d_W[n]^∗ ∪_i d_V[n]^∗` have degree `n`, so are the multiples of `[n]^∗` by the two coefficients (reproved 13 November 2026 without the irreducibility hypothesis of the first version) | `isFree_of_isFree_toFamily`, `isFree_toFamily_of_isFree`, `isFree_iff` | `Bridge/Axioms.lean` | proved |
| `s:statement` (automorphisms of W) | Isomorphic ↔ twist of families | `isIsomorphic_iff` | `Bridge/Axioms.lean` | proved |
| `ss:main_theorem` ("Furthermore, it is simplicial") | Isomorphisms preserve simpliciality | `CupIConstruction.IsIsomorphic.isSimplicial` | `Bridge/Axioms.lean` | proved |
| `eq:codegeneracies` (fibres of `σ_j`), `P(σ_j)` on deleted vertices | `σ_j u = v` iff `u ∈ {v, v + 1}` as allowed by `j`; `P(σ_j) U = 0` iff `U` contains neither `j` nor `j + 1`; otherwise `P(σ_j) U` retains the images under `σ_j` of the vertices retained by `U`, as many as `U` | `predAbove_eq_iff`, `mem_image_predAbove`, `codegeneracy_eq_none_iff`, `univ_sdiff_of_codegeneracy_eq_some`, `predAbove_injOn`, `card_univ_sdiff_of_codegeneracy_eq_some` | `Bridge/Simplicial.lean` | proved |
| `eq:codegeneracies`, simplicial identities | Faces of a degenerate simplex: `d_U (s_j y)` is degenerate when `U` retains `j` and `j + 1` (the composite `σ_j ∘ d_U` is not injective, so factors through a codegeneracy), and is `d_{P(σ_j) U} y` otherwise (the composite is the order embedding with that image) | `faceHom`, `deletedFace_σ_eq_map`, `deletedFace_σ_mem_degenerate`, `deletedFace_σ_eq_deletedFace`, `deletedFace_σ` | `Bridge/Simplicial.lean` | proved |
| `l:simplicial_from_semisimplicial` (terms of `(α ∪_i β)(s_j y)`) | A term with `P(σ_j) U = 0` vanishes for normalized `α`; a term with `P(σ_j) U = U'` is the term of `(α ∪_i β)(y)` for `U'`; `(α ∪_i β)(s_j y)` is the pairing of `P(σ_j)^{⊗2} Δ_i[n + 1]` with the terms of `(α ∪_i β)(y)` | `faceTerm_σ_of_eq_none`, `faceTerm_σ_of_eq_some`, `optionTerm`, `ofFamilyCup_σ` | `Bridge/Simplicial.lean` | proved |
| `l:simplicial_from_semisimplicial`, direction used in the main theorem | Codegeneracy criterion ⇒ simplicial | `isSimplicial_of_isSimplicial_toFamily` | `Bridge/Simplicial.lean` | proved |
| `l:simplicial_from_semisimplicial`, converse | Simplicial ⇒ codegeneracy criterion (not needed for `main_theorem_bridge`): the coefficient `⟨P(σ_j)^{⊗2} Δ_i[n + 1]; V' ⊗ W'⟩` is the value of `d_{V'}[n]^∗ ∪_i d_{W'}[n]^∗` on the degenerate simplex `s_j[n]` of the simplicial set `Δⁿ`, and the two cochains are normalized | `isSimplicial_toFamily_of_isSimplicial` | `Supplements.lean` | proved |
| `l:simplicial_from_semisimplicial` | Simplicial ⇔ codegeneracy criterion, as the paper states it | `isSimplicial_iff` | `Supplements.lean` | proved |
| `l:simplicial_from_semisimplicial`, converse (the simplicial set `Δⁿ`) | `Δⁿ` as the representable functor of `⦋n⦌`; the faces `d_U[n]` of its top simplex are the morphisms `d_{{0,…,n}∖U}`, pairwise distinct and non-degenerate; the cochains `d_U[n]^∗` are normalized, with `(d_V[n]^∗)(d_U[n]) = [U = V]` | `simplex`, `simplex.top`, `simplex.deletedFace_top`, `faceHom_injective`, `simplex.deletedFace_top_injective`, `simplex.deletedFace_top_notMem_degenerate`, `simplex.basisCochain`, `simplex.vanishesOnDegenerate_basisCochain`, `indicator_deletedFace_eq_ite`, `simplex.faceTerm_basisCochain`, `simplex.sum_mul_faceTerm_basisCochain` | `Supplements.lean` | proved |
| `l:simplicial_from_semisimplicial`, converse (grading) | `P(σ_j) U` is the full set only when `U` is; `P(σ_j)^{⊗2} Δ_i[n + 1]` of a graded family has no summand containing the full set | `eq_univ_of_codegeneracy_eq_some_univ`, `codegeneracyPush_apply_of_eq_univ` | `Supplements.lean` | proved |

## Independence of the axioms (deliverable 5, `s:examples`)

Statement phase completed on 13 November 2026; the owner approved
`Independence.lean` the same day and allowed `native_decide` for the finite
computations of this deliverable only. The proofs were completed on
13 November 2026: the build has no `sorry` and no warnings. `#print axioms
independence_of_axioms` and `#print axioms uniqueness_fails_without_each_axiom`
report `propext`, `Classical.choice`, `Quot.sound` and the four axioms
generated by `native_decide` in `Examples/NonIrreducible.lean`
(`transposedCanonical_zero_three_apply`, `isFree_transposedCanonical_zero_three`,
`isFree_transposedCanonical_zero_four`, `codegeneracyPush_transposedCanonical`);
`main_theorem` and `main_theorem_bridge` still report the three standard axioms
only. On 15 November 2026 two further `native_decide` computations were added
to the same file (`transposedCanonical_zero_three_eq`,
`transposedCanonical_zero_four_eq`, the two chains displayed in the paper);
nothing depends on them. The file therefore contains six `native_decide`
computations, each recording one axiom. Rows marked **proved (native_decide)**
depend on one or more of these six axioms; all other rows depend on the three
standard axioms only. Since 12 December 2026 `TrustPolicy.lean` enforces this
for every declaration of the library and repeats the six evaluations.

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:examples` | Statement: for each axiom, a simplicial construction satisfying the other two and not that one | `IndependenceOfAxioms` (definition) | `Independence.lean` | statement |
| `s:examples` ("cannot be removed from our main theorem") | Statement: without any one axiom there are two non-isomorphic simplicial constructions satisfying the other two | `UniquenessFailsWithoutEachAxiom` (definition) | `Independence.lean` | statement |
| `s:examples`, removing non-zero | The zero family is a cup-i construction, irreducible, free, simplicial, and not non-zero | `isCupIConstruction_zero`, `not_isNonzero_zero`, `isIrreducible_zero`, `isFree_zero`, `isSimplicial_zero` | `Examples/Zero.lean` | proved |
| `st:transposing` (used without comment in its proof) | Linear extension from basis elements | `TensorChain.sum_smul_tensor`, `tensorBoundary_smul`, `cofacePush_smul`, `cofacePush_sum`, `cofacePush_eq_sum` | `Examples/Operations.lean` | proved |
| `st:transposing` (`∂∂ = 0`) | The boundary of `P(Δⁿ)^{⊗2}` squares to zero; in `F₂` a symmetric function sums to zero over ordered pairs of distinct elements | `sum_sum_erase_eq_zero`, `tensorBoundary_tensorBoundary` | `Examples/Operations.lean` | proved |
| `st:transposing` (`∂(Δ_i∂) = (∂Δ_i)∂`) | `P(δ_j)^{⊗2}` is a chain map | `coface_injective`, `coface_insert`, `coface_insert_self`, `subsetBoundary_coface`, `cofacePush_boundaryOfBasis`, `tensorBoundary_cofacePush`, `tensorBoundary_faceSum` | `Examples/Operations.lean` | proved |
| `st:transposing` (`Δ_i∂∂ = 0`) | Cosimplicial identity `δ_k δ_j = δ_{j+1} δ_k` for `k ≤ j` and the vanishing of `∑_k ∑_j P(δ_k)^{⊗2} P(δ_j)^{⊗2}` | `succAbove_succAbove_of_le`, `coface_coface`, `cofacePush_cofacePush`, `sum_sum_eq_zero_of_cosimplicial`, `faceSum_faceSum` | `Examples/Operations.lean` | proved |
| `st:transposing`, `ss:non_free` | `1 + T` commutes with `∂` and the cofaces, `(1 + T)² = 0`, `T = 1 + (1 + T)` | `tensorBoundary_symmetrize`, `faceSum_symmetrize`, `symmetrize_symmetrize`, `transpose_eq_add_symmetrize`, `TensorChain.add_add_add_cancel` | `Examples/Operations.lean` | proved |
| `st:transposing` (degrees) | A summand of `∂ζ` or `ζ∂` comes from a summand of `ζ` with one deleted vertex less (in total, resp. in each factor) | `exists_of_tensorBoundary_ne_zero`, `exists_of_faceSum_ne_zero` | `Examples/Operations.lean` | proved |
| `ss:non_free` | The family `(1 + T)Δ` | `symmetrized` | `Examples/NonFree.lean` | definition |
| `ss:non_free` | `(1 + T)Δ` is a cup-i construction, simplicial and irreducible when `Δ` is | `of_symmetrized_ne_zero`, `isCupIConstruction_symmetrized`, `codegeneracyPush_add`, `codegeneracyPush_transpose`, `isSimplicial_symmetrized`, `isIrreducible_symmetrized` | `Examples/NonFree.lean` | proved |
| `ss:non_free` | `(1 + T)Δᶜⁿ` is non-zero and not free | `symmetrized_canonical_zero_one`, `isNonzero_symmetrized_canonical`, `not_isFree_symmetrized_canonical` | `Examples/NonFree.lean` | proved |
| `st:transposing` | The family `Δ̃`, with `i₀ = k + 1` | `transposing` | `Examples/NonIrreducible.lean` | definition |
| `st:transposing` (proof, reorganized) | With `(dg)_i[n] = ∂g_i[n] + g_i∂[n] + (1 + T)g_{i-1}[n]`: `d(dg) = 0`, so `Δ + dg` satisfies the identity when `Δ` does; `Δ̃ = Δ + dg` for `g` concentrated in `g_{i₀-1}[n₀] = Δ_{i₀}[n₀]`. The paper's five cases are the components of this | `perturbation`, `perturbation_identity`, `Family.onBoundary_add`, `Family.prev_add`, `identity_add_perturbation`, `concentrated`, `concentrated_onBoundary`, `concentrated_prev`, `transposing_eq`, `transposing_of_not` | `Examples/NonIrreducible.lean` | proved / definitions |
| `st:transposing` | `Δ̃` is a cup-i construction | `isCupIConstruction_transposing` | `Examples/NonIrreducible.lean` | proved |
| `s:examples`, removing irreducible | `Δ̃` is simplicial when `Δ` is, for general `Δ`, `i₀`, `n₀` (stated on 13 November 2026 as `isSimplicial_transposing`, then removed: only the example is needed, and it is checked by computation) | — | — | open (not needed) |
| `s:examples`, removing irreducible | The example: `Δ̃` for `Δᶜⁿ`, `i₀ = 1`, `n₀ = 3` | `transposedCanonical` | `Examples/NonIrreducible.lean` | definition |
| `s:examples`, removing irreducible | It is a cup-i construction and non-zero | `transposedCanonical_of_not`, `transposedCanonical_one_three`, `isCupIConstruction_transposedCanonical`, `isNonzero_transposedCanonical` | `Examples/NonIrreducible.lean` | proved |
| `s:examples`, removing irreducible (the ComCH computation of `Δ̃_0[3]`, `Δ̃_0[4]`) | `{2} ⊗ {2, 3}` is a summand of `Δ̃_0[3]`; neither `Δ̃_0[3]` nor `Δ̃_0[4]` contains a summand with its transposition; `Δ̃_1[3]`, `Δ̃_0[3]`, `Δ̃_0[4]` are annihilated by every `P(σ_j)^{⊗2}` | `transposedCanonical_zero_three_apply`, `isFree_transposedCanonical_zero_three`, `isFree_transposedCanonical_zero_four`, `codegeneracyPush_transposedCanonical` | `Examples/NonIrreducible.lean` | proved (native_decide) |
| `s:examples`, removing irreducible | It is simplicial, free, and not irreducible | `isSimplicial_transposedCanonical`, `isFree_transposedCanonical`, `not_isIrreducible_transposedCanonical` | `Examples/NonIrreducible.lean` | proved (native_decide) |
| `s:examples`, the two displayed chains | The chains printed in the paper for `Δ̃_0[3]` (16 terms) and `Δ̃_0[4]` (35 terms) are the components of `transposedCanonical` (added 15 November 2026; nothing depends on them) | `transposedCanonical_zero_three_eq`, `transposedCanonical_zero_four_eq` | `Examples/NonIrreducible.lean` | proved (native_decide) |
| `s:examples` ("an isomorphism … preserves") | Isomorphisms preserve non-zero, irreducible, free | `CupIConstruction.IsIsomorphic.isNonzero`, `CupIConstruction.IsIsomorphic.isIrreducible`, `CupIConstruction.IsIsomorphic.isFree` | `Examples/Main.lean` | proved |
| `l:dual_axioms`, `l:simplicial_from_semisimplicial` (as used for the examples) | The axioms of the construction with coefficients `Δ` are those of `Δ` | `isNonzero_ofFamily_iff`, `isIrreducible_ofFamily_iff`, `isFree_ofFamily_iff`, `isSimplicial_ofFamily` | `Examples/Main.lean` | proved |
| `s:examples` | Independence of the axioms | `independence_of_axioms` | `Examples/Main.lean` | proved (native_decide) |
| `s:examples` | No axiom can be removed from the main theorem | `uniqueness_fails_without_each_axiom` | `Examples/Main.lean` | proved (native_decide) |

## Sanity checks (15 November 2026)

`Sanity.lean` contains only `example`s: small cases of the definitions of `Main.lean`
checked by Lean's kernel (`decide +kernel`, no axiom added) against formulas known by
hand: `Δᶜⁿ_0[n]` is the Alexander–Whitney diagonal for `n ≤ 2` (proved for all `n` as
`canonical_zero`); the special cases of `ss:canonical_special_cases` for `n ≤ 2` (proved
for all `n` as `canonical_self` and `canonical_sub_diag`); examples of `P(δ_j)`, `P(σ_j)` and `∂`; the
defining identity for `Δᶜⁿ_0[1]` and `Δᶜⁿ_1[1]`. Nothing depends on this file.

## Blueprint (`blueprint/`, 14 November 2026; updated 7 December 2026)

The blueprint links every node to the declarations above with `\lean{…}`; the
paper labels keep their names. The labels below are added by the blueprint:
paragraphs of the paper wrapped as definitions, statements the paper makes
without a theorem environment, and the formalization-only chapter
(`blueprint/src/formalization.tex`). They introduce no new declarations.
`blueprint/src/content.tex` was regenerated on 12 December 2026 from the
paper at commit `db9a07f` (see "Paper version" in `README.md`); every paper
label cited in this ledger exists in the paper as compiled from that commit.
(The file `sec/preliminaries.tex` of the paper's repository is not part of the
compiled paper and is not cited.)

| Blueprint label | Content | Lean declarations | Status |
| --- | --- | --- | --- |
| `def:W` | The complex W (`s:statement`), a resolution of F₂ | `SymTwo`, `GroupRing`, `W`, `W.e`, `W.d_e`, `W.exactAt_succ`, `W.range_d_one_zero`, `W.augmentation_surjective` | proved / definitions |
| `def:cup_i_structure` | Cup-i product structure, unpacked (D3) | `cupPrev`, `CupIStructure` | definition |
| `def:cup_i_construction` | (Semi-)simplicial construction, isomorphism | `CupIConstruction`, `.IsIsomorphic`, `.IsSimplicial` | definition |
| `def:nonzero`, `def:axioms` | The axioms (`s:statement`) | `CupIConstruction.IsNonzero`, `.IsIrreducible`, `.IsFree` | definitions |
| `t:main` | Main theorem (`ss:main_theorem`) | `MainTheoremBridge`, `main_theorem_bridge` | proved |
| `def:coefficient_data` | Coefficient form and correspondence (`ss:naturality`, `ss:axioms_revisited`) | `Family`, `IsCupIConstruction`, `IsNonzero`, `IsIrreducible`, `IsFree`, `toFamily`, `ofFamily`, … | proved / definitions |
| `def:canonical` | Canonical construction (`sec/existence.tex`) | `position`, `indexParity`, `parityPart`, `canonical` | definition |
| `def:partition_chain`, `def:irreducible_chain` | Partition chains, irreducible chains (`s:irreducible`) | `partitionChain`, `augmentedBoundary`, `IsIrreducibleChain`, `reduciblePart`, … | proved / definitions |
| `t:classification` | Classification (`s:proof`) | `classification`, `eq_twist_epsilon`, `eq_canonical_of_le`, `sub_diag` | proved |
| `t:independence` | Independence of the axioms (`s:examples`) | `independence_of_axioms`, `uniqueness_fails_without_each_axiom` | proved (native_decide) |
| `t:main_coefficients` | Main theorem, coefficient form | `MainTheorem`, `main_theorem` | proved |
| `def:bridge` | Modelling choices D1–D6 | `SemiSSet`, `SemiSSet.stdSimplex`, `SemiSSet.deletedFace`, `SemiSSet.Cochain`, … | definitions |
| `lem:canonical_identity` | Defining identity of the canonical construction | `canonical_identity`, `canonical_graded`, `isCupIConstruction_canonical` | proved |
| `lem:aut_W` | `Aut(W) ≅ ∏_ℕ Σ₂` (`s:statement`) | `W.twist`, `W.twist_e`, `W.twist_bijective`, `W.autEquiv`, `W.autEquiv_symm_apply` | proved |
| `lem:w_structure` | Chain maps `W ⊗_{F[Σ₂]} A^{⊗2} → A`, curried, correspond to cup-i product structures (`s:statement`) | `WStructure`, `WStructure.toCupIStructure`, `WStructure.toCupIStructure_cup`, `WStructure.ofCupIStructure`, `WStructure.toCupIStructure_bijective`, `wStructureEquiv` | proved |
| `lem:iso_aut_W` | Isomorphic constructions are those related by an automorphism of W (`s:statement`) | `WStructure.comp`, `CupIConstruction.wStructure`, `CupIConstruction.wStructure_e`, `CupIConstruction.isIsomorphic_iff_exists_aut` | proved |
| `t:steenrod cup-i`, `t:real cup-i`, `l:steenrod_recursive` | Results of `s:others` (unnumbered or unlabelled in the paper) | — | open (not part of the deliverables) |

On 7 December 2026 the blueprint was brought up to date with `Supplements.lean`,
`W.lean` and `Bridge/WStructure.lean`: `l:simplicial_from_semisimplicial` is
marked as formalized in both directions (`isSimplicial_iff`),
`t:irreducible_implies_simplicial` also cites its form in the paper's language
(`CupIConstruction.IsIrreducible.isSimplicial`), `def:W` cites the complex, and
the three `lem:` rows above on `W` were added to the chapter "Notes on the
formalization". The only node of the paper's text with Lean declarations that
is not marked as formalized is `st:chains_functor_equivalence`, which is
formalized on simplices and faces, without the chain complexes.

## The complex `W` (deliverable 4)

Reopened by the owner on 7 December 2026, so that the formalization follows
§2.1 of the paper (`s:statement`, subsection "Cup-i products") more closely.
The owner approved the statements on 7 December 2026 and the proofs were
completed the same day: no `sorry`, and `#print axioms` reports `propext`,
`Classical.choice`, `Quot.sound` only for the results listed in
`TrustPolicy.lean`. `MainBridge.lean` is unchanged and does not depend on
these files. Design choices are recorded in
`FORMALIZATION_PLAN.md` (deliverable 4, W1–W5).

### The complex and its automorphisms (`W.lean`, Mathlib only)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:statement` ("the group with one non-identity element `T`") | `Σ₂`, `T`, the group ring `F₂[Σ₂]`, the augmentation | `SymTwo`, `SymTwo.T`, `GroupRing`, `GroupRing.of`, `GroupRing.T`, `GroupRing.augmentation` | `W.lean` | definitions |
| — | Arithmetic of `F₂[Σ₂]`: `Σ₂ = {1, T}`, `T² = 1`, characteristic 2, `g(1 + T) = 1 + T`, `F₂[Σ₂] = {0, 1, T, 1 + T}`, induction on `1`, `T` and sums, augmentation of `T` and `1 + T`, `1 ≠ T`, `1 + T ≠ 0` | `SymTwo.eq_one_or_eq_T`, `SymTwo.one_ne_T`, `GroupRing.T_mul_T`, `GroupRing.add_self`, `GroupRing.two_eq_zero`, `GroupRing.of_mul_one_add_T`, `GroupRing.induction_on`, `GroupRing.eq_zero_or`, `GroupRing.augmentation_T`, `GroupRing.augmentation_one_add_T`, `GroupRing.one_ne_T`, `GroupRing.one_add_T_ne_zero` | `W.lean` | proved |
| — | Multiplication by `1 + T`: its kernel is its image, and its image is the kernel of the augmentation; the units of `F₂[Σ₂]` are `1` and `T` | `GroupRing.exists_mul_one_add_T_eq_of_mul_eq_zero`, `GroupRing.exists_mul_one_add_T_eq_iff`, `GroupRing.exists_eq_of_of_mul_eq_one` | `W.lean` | proved |
| — | `F₂[Σ₂]` is free over `F₂` on `1` and `T`: the additive map with given values on `1` and `T` | `GroupRing.extend`, `GroupRing.extend_one`, `GroupRing.extend_T` | `W.lean` | proved |
| `s:statement` (display defining `W`) | `(1 + T)² = 0` | `GroupRing.one_add_T_mul_self`, `wDifferential_comp` | `W.lean` | proved |
| `s:statement` (display defining `W`) | `W`: `F₂[Σ₂]{e_i}` in each degree, differential `1 + T` | `WModule`, `wDifferential`, `W`, `W.e` | `W.lean` | definitions |
| `s:statement` (display defining `W`) | `∂e_{i+1} = (1 + T)e_i`; `W_i` is free of rank one on `e_i` | `W.d_succ`, `wDifferential_apply`, `W.d_apply`, `W.smul_e`, `W.d_e`, `W.existsUnique_smul_e` | `W.lean` | proved |
| `s:statement` ("the minimal free resolution of `F₂`") | The homology of `W` vanishes in positive degrees | `W.exactAt_succ` | `W.lean` | proved |
| `s:statement` ("the minimal free resolution of `F₂`") | In degree 0 the image of `1 + T` is the kernel of the augmentation, which is onto `F₂` | `W.range_d_one_zero`, `W.augmentation_surjective` | `W.lean` | proved |
| `s:statement` ("`φ(e_i) = e_i` or `φ(e_i) = Te_i`") | The automorphism `e_i ↦ ε_i e_i` for `ε : ℕ → Σ₂`, a group homomorphism `∏_ℕ Σ₂ → Aut(W)` | `W.twistHom`, `W.twistHom_f_apply`, `W.twistHom_one`, `W.twistHom_comp`, `W.twist`, `W.twist_e` | `W.lean` | proved |
| `s:statement` ("the group of automorphisms of `W` is isomorphic to `∏_ℕ Σ₂`") | Every automorphism is `e_i ↦ ε_i e_i` for a unique `ε`; `Aut(W) ≃* (ℕ → Σ₂)` | `W.twist_bijective`, `W.autEquiv`, `W.autEquiv_symm_apply` | `W.lean` | proved |

### Chain maps out of `W` (`Bridge/WStructure.lean`)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:statement` ("a chain map `W ⊗_{F[Σ₂]} A^{⊗2} → A`") | Chain maps `W ⊗_{F₂[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)`, curried: additive in `W_i`, bilinear in the cochains, balanced for `T`, degree preserving, commuting with the differentials | `WStructure` | `Bridge/WStructure.lean` | definition |
| `s:statement` ("Unpacking this structure") | `α ∪_i β = μ(e_i ⊗ α ⊗ β)` satisfies the defining identity | `WStructure.toCupIStructure`, `WStructure.toCupIStructure_cup` | `Bridge/WStructure.lean` | proved |
| — | Characteristic 2 for cochains; the defining identity solved for `∂(α ∪_i β)` | `cochain_add_self`, `eq_add_add_of_eq_add_add`, `CupIStructure.coboundary_cup_zero`, `CupIStructure.coboundary_cup_succ` | `Bridge/WStructure.lean` | proved |
| `s:statement` ("Unpacking this structure") | `μ(∂e_{i+1} ⊗ α ⊗ β) = α ∪_i β + β ∪_i α`; a chain map is determined by its values on the `e_i ⊗ α ⊗ β`; the chain map of a cup-i product structure, `μ((a + bT)e_i ⊗ α ⊗ β) = a(α ∪_i β) + b(β ∪_i α)` | `WStructure.toFun_d_e`, `WStructure.ext_of_e`, `WStructure.ofCupIStructure`, `WStructure.ofCupIStructure_toCupIStructure` | `Bridge/WStructure.lean` | proved |
| `s:statement` ("Unpacking this structure") | Every cup-i product structure comes from exactly one chain map; `WStructure X ≃ CupIStructure X` | `WStructure.toCupIStructure_bijective`, `wStructureEquiv`, `wStructureEquiv_apply` | `Bridge/WStructure.lean` | proved |
| `s:statement` (diagram defining a cup-i isomorphism) | `μ ∘ (φ ⊗ id)` for an automorphism `φ` of `W` | `WStructure.comp`, `WStructure.comp_toFun` | `Bridge/WStructure.lean` | proved |
| `s:statement` | The chain map of a construction on `X`, with `μ(e_i ⊗ α ⊗ β) = α ∪_i β` | `CupIConstruction.wStructure`, `CupIConstruction.wStructure_e` | `Bridge/WStructure.lean` | proved |
| `s:statement` (isomorphism of constructions) | `C.IsIsomorphic C'` iff some automorphism `φ` of `W` has `μ_X = μ'_X ∘ (φ ⊗ id)` for every `X` | `CupIConstruction.isIsomorphic_iff_exists_aut` | `Bridge/WStructure.lean` | proved |


## Not part of deliverables 1–3 and 5

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `s:statement` | Cup-i structures as chain maps `W ⊗_{F[Σ₂]} A^{⊗2} → A`; `Aut(W) ≅ ∏ Σ₂` | see the section "The complex `W` (deliverable 4)" above | `W.lean`, `Bridge/WStructure.lean` | proved (7 December 2026). The earlier file `W.lean` (the complex over F₂ without the Σ₂-action), removed on 15 November 2026, was not reused. |
| `t:irreducible_implies_simplicial` | Irreducible implies simplicial, in coefficient form: an irreducible family satisfying the cup-i identity satisfies the codegeneracy criterion (15 November 2026; peripheral, nothing depends on it) | `isSimplicial_of_isIrreducible` | `IrreducibleSimplicial.lean` | proved |
| `eq:coefficient_comparison` | `⟨Δ_i[n+1]; X∖k ⊗ Y⟩ + ⟨Δ_i[n+1]; X ⊗ Y∖k⟩ = ⟨P(δ_k)^{⊗2}Δ_i[n]; X ⊗ Y⟩` for `X ∩ Y = {k}` (the right-hand side is kept as a coefficient of the image under the coface) | `coefficient_comparison`, `faceSum_apply_of_inter_eq_singleton` | `IrreducibleSimplicial.lean` | proved |
| `eq:swap` | `⟨Δ_i[n+1]; V ⊗ W⟩ = ⟨Δ_i[n+1]; τV ⊗ τW⟩`; the paper's comparison of `σ_j` and `σ_{j+1}` is replaced by `P(δ_{j+1}) = τ ∘ P(δ_j)` | `apply_swapAdjacent`, `apply_swapAdjacent_of_disjoint`, `coface_succ`, `cofacePush_succ_swapAdjacent`, `codegeneracy_swapAdjacent` | `IrreducibleSimplicial.lean` | proved |
| `t:irreducible_implies_simplicial`, in the paper's language | Every irreducible semi-simplicial cup-i construction is simplicial (5 December 2026; from the coefficient form through `isIrreducible_iff` and `isSimplicial_iff`) | `CupIConstruction.IsIrreducible.isSimplicial` | `Supplements.lean` | proved |
| `l:simplicial_from_semisimplicial`, converse | Simplicial ⇒ codegeneracy criterion | `isSimplicial_toFamily_of_isSimplicial`, `isSimplicial_iff` | `Supplements.lean` | proved (5 December 2026; see the rows in the bridge section) |
| — | Universe generality: `CupIConstruction` quantifies over semi-simplicial sets whose sets of simplices live in Lean's lowest universe (`SemiSSet.{0}`, which contains every semi-simplicial set one writes down in practice, in particular all `Δₛ[n]`). Stating the theorem for `SemiSSet.{u}` with `u` arbitrary is a possible addition; it changes no mathematics. | — | — | open (possible addition, not planned) |
