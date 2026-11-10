# Progress ledger

Each row links a result of the paper (version recorded in `README.md`) to its
Lean declaration. Status is one of: **open** (not stated), **stated**
(statement compiles, proof is `sorry`), **proved** (no `sorry`; axioms
checked with `#print axioms`).

All Lean declarations are in the namespace `LeanAxiomatic`. Files are in
`LeanAxiomatic/`. The statement phase for certificate version 1 (coefficient
families, deliverable 1 of `FORMALIZATION_PLAN.md`) was completed on
8 November 2026. The owner approved `Main.lean` on 9 November 2026 and the
proof phase began. On 10 November 2026 the proof of `main_theorem` was
completed: the build has no `sorry` and no warnings, and `#print axioms
main_theorem` reports `propext`, `Classical.choice`, `Quot.sound` only.

## Chain complex W

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `sec/statement.tex` (s:statement), display defining W | The chain complex W over F₂ with basis e, Te | `W` | `W.lean` | proved |
| `sec/statement.tex` | Boundary of W squares to zero | `boundary_sq` | `W.lean` | proved |

## Main theorem (trusted statement)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `ss:main_theorem` | Statement of the main theorem, coefficient form | `MainTheorem` (definition) | `Main.lean` | stated |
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
| `t:irreducible_implies_simplicial` | Irreducible implies simplicial | — | — | open (not needed for the main theorem) |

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

## Bridge to the paper's formulation (deliverable 3, not part of certificate version 1)

| Paper reference | Content | Lean declaration | File | Status |
| --- | --- | --- | --- | --- |
| `sec/reformulation.tex` (eq:hom-tensor) | Cup-i products on C^∨ ↔ cup-i coproducts on C | — | — | open |
| `ss:naturality` | Constructions determined by Δ_i[n] | — | — | open |
| `l:simplicial_from_semisimplicial` | Codegeneracy criterion for simpliciality | — | — | open |
| `st:chains_functor_equivalence` | P ≅ normalized chains | — | — | open |
| `l:dual_axioms` | Axioms in coefficient form | — | — | open |
| `s:statement` | Automorphisms of W ↔ choices e_i ↦ T^{ε_i} e_i | — | — | open |
