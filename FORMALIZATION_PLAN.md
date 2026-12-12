# Formalizing the axiomatic characterization of cup-i products

Infrastructure assessment and proposed plan, 1 October 2026.

## Recommendation and scope

Use Lean 4 with mathlib, grounded from the outset in its category of chain complexes of `ZMod 2`-modules. Define cup-i coproduct structures there, and use the finite-subset formulation in `sec/reformulation.tex` as coordinates on the actual simplex chain complexes. Prove the combinatorial classification in those coordinates, with explicit compatibility lemmas, and recover the paper's natural constructions on normalized cochains. The finite calculations are meaningful learning exercises within this foundation; the complete theorem is a substantial formalization project with additional categorical work.

The primary target is the current manuscript in this repository, **An axiomatic characterization of Steenrod's cup-i products**. Its statement is stronger than uniqueness up to chain homotopy. The core classification must establish

\[
\exists\,\varepsilon:\mathbb N\to\{0,1\},\quad
\forall i,n,\qquad D_i[n]=T^{\varepsilon(i)}C_i[n],
\]

where (C) is the canonical construction. The same choice of transposition must work in every simplex dimension for a fixed (i). Allowing a separate choice for each pair ((i,n)) would not prove the theorem.

Treat the following as separate deliverables:

1. Definitions of cup-i coproduct structures on mathlib chain complexes over `ZMod 2`, and a formal classification of their simplex coefficient families satisfying the grading, differential identity, non-zero, irreducibility, and freeness conditions.
2. An unconditional existence proof for the canonical family.
3. A bridge identifying those coefficient families with the paper's natural semi-simplicial constructions, and transporting the result to normalized cochains and automorphisms of (W).
4. Optional extensions: the chain-map packaging and `Aut(W)`, the stronger result that irreducibility alone implies simpliciality, and comparisons with other formulas and operads.
5. Independence of the axioms (`s:examples`), planned at the end of this document (13 November 2026).

Deliverable 1 is already valuable. Completion of the paper's main theorem requires 1–3, including simplicial compatibility of the canonical construction.

## What already exists

I inspected current mathlib documentation and source at commit `033c22e2f1d9a1a3d694d8354cb3c4892caee931`. I also checked that the normalized-chain, semi-simplex, and finite-cyclic-resolution source files are present at the stable `v4.34.1` tag. These are source-level findings; I did not compile a Lean project during this investigation.

| Needed component | Existing infrastructure | Work still needed here |
| --- | --- | --- |
| Coefficients and finite combinatorics | `ZMod 2`, `Fin`, `Finset`, powersets, sorting, finite sums | A small API for deleted-vertex sets, ranks, and parity partitions |
| Linear combinations of basis elements | `Finsupp`, linear maps, support submodules | Boundary, transposition, coface maps, and their coefficient formulas |
| Tensor bases | `Module.Basis.tensorProduct`, `TensorProduct.equivFinsuppOfBasisRight` | Identification of the pair-of-subsets model with the tensor-chain model |
| Simplex and semi-simplex categories | `SimplexCategory`, `SemiSimplexCategory`, `SemiSimplexCategory.toSimplexCategory` | Semi-simplicial presheaves and the required chain/representable interface |
| Normalized simplicial chains | `SSet.normalizedChainComplex`, `SSet.normalizedChainComplexMap`, `SSet.normalizedChainComplexFunctorObj` | Explicit identification with the paper's complementary-subset model on representables |
| Generator formulas for normalized chains | `SSet.ιNormalizedChainComplex_d`, `SSet.ιNormalizedChainComplex_eq_zero`, `SSet.normalizedChainComplex_hom_ext` | Characteristic-two simplifications and the formulas used by this proof |
| Tensor products of complexes | `HomologicalComplex.tensorObj`, `ιTensorObj`, `tensorHom`, monoidal structure on nonnegative chain complexes | Concrete coefficient interface and compatibility with transposition |
| Resolution (W) | `Rep.FiniteCyclicGroup.resolution` | Specialization to (C_2) over (mathbb F_2), basis conventions, and the automorphism description |
| Cup-i classification | No ready-made development found in the searches performed | The canonical family, partition-chain argument, freeness lemmas, and uniqueness proof |

The semi-simplex category file explicitly describes semi-simplicial objects as a future interface. Having the category does not mean a complete semi-simplicial homology API is available. Conversely, normalized simplicial chains really are present: the nondegenerate-chain module includes generator maps, their differential, vanishing on degeneracies, and induced maps. The unnormalized `SSet.chainComplex` should not silently be substituted for the paper's normalized complex.

For (C_2) in characteristic two, the cyclic resolution's alternating maps (T-1) and the norm (1+T) coincide. This makes the existing resolution a useful foundation for the final packaging. Exact identification with the paper's (W) remains a proof obligation.

Primary sources:

- [Semi-simplex category](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplexCategory/SemiSimplexCategory.html).
- [Normalized chains on nondegenerate simplices](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Nondegenerate.html).
- [Tensor products of chain complexes](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Homology/Monoidal.html).
- [Tensor bases and coefficient equivalences](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/TensorProduct/Basis.html).
- [Finite cyclic projective resolution](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Homological/FiniteCyclic.html).
- [Finite-support linear combinations](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Finsupp/LinearCombination.html).

Lean is my recommendation because the proof uses ordinary finite combinatorics and linear algebra, with existing categorical infrastructure for its eventual interpretation. Cubical Agda has substantial [synthetic cohomology and cup-product formalizations](https://github.com/agda/cubical/blob/master/Cubical/Papers/ComputationalSyntheticCohomology.agda), but that is a different presentation from this paper's concrete normalized-chain operations. I did not conduct an exhaustive comparison of all proof assistants or establish that no cup-i development exists elsewhere.

## A representation that keeps early proofs manageable

### Chain complexes as the foundation

The foundational types should be mathlib's existing complexes:

```lean
-- Proposed aliases; this investigation did not compile them.
abbrev F2 := ZMod 2
abbrev ChF2 := ChainComplex (ModuleCat F2) ℤ
abbrev ChF2Nonneg := ChainComplex (ModuleCat F2) ℕ
```

Both indexing choices exist. Nonnegative indexing matches mathlib's normalized simplicial chains and the resolution (W); integer indexing accommodates the augmented degree (-1) and the paper's grading conventions. Settle the reindexing interface early. In particular, mathlib's `ComplexShape.embeddingDownNat` and `HomologicalComplex.extend` already extend a nonnegative chain complex to an integer-indexed cochain complex by sending degree (n) to (-n), putting zero objects outside the image.

A particularly direct definition of a cup-i coproduct structure is an equivariant **ordinary chain map**

\[
W\otimes C\longrightarrow C\otimes C.
\]

Here (C_2) acts on the first (W)-factor of the source and by transposition on the target. Evaluation on (e_i\otimes c) recovers the degree-(i) linear maps (D_i), and the chain-map equation gives their defining identity. Individual (D_i) are generally not ordinary chain maps. This definition uses tensor complexes and equivariance directly, without first needing to package a closed monoidal structure on the category of complexes.

Relevant additional infrastructure verified in mathlib `v4.34.1`:

- `Mathlib.Algebra.Homology.HomologicalComplex`: complexes, chain maps, componentwise composition, constructors `ChainComplex.of` and `ChainComplex.ofHom`.
- `Mathlib.Algebra.Category.ModuleCat.Abelian`: the abelian category of modules; over a field these objects are vector spaces, without a finite-dimensionality restriction.
- `Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic`, `.Symmetric`, and `.Closed`: tensor products, symmetry, and the tensor–Hom adjunction at the module level.
- `Mathlib.Algebra.Homology.Homotopy`: chain homotopies.
- `Mathlib.Algebra.Homology.BifunctorFlip`: the signed flip for totalized bifunctors, useful with module symmetry to construct tensor transposition. The inspected `Monoidal` file establishes a monoidal structure; do not assume a packaged symmetric structure on complexes merely from the module-level instance.
- `Mathlib.Algebra.Homology.HomotopyCategory.HomComplex`: graded morphisms, their differential, composition, square-zero, identification of degree-zero cocycles with chain maps, and homotopy boundaries. Its supplied bundled `HomComplex` is an integer-indexed **cochain complex of abelian groups**. Its graded pieces have scalar structures and `δ_hom` is linear when the ambient category is linear, so an `F2`-module wrapper can reuse that differential. This is not already a ready-to-use internal Hom object in `ChF2` with every desired adjunction packaged.

Primary references: [complexes](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Homology/HomologicalComplex.html), [module categories](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Category/ModuleCat/Abelian.html), [module-level closed structure](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Category/ModuleCat/Monoidal/Closed.html), [graded Hom complex](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Homology/HomotopyCategory/HomComplex.html), and [bifunctor flip](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Homology/BifunctorFlip.html).

Over `ZMod 2`, signs in tensor differentials, Hom differentials, and graded transposition simplify to (1). These are simplification lemmas to prove using characteristic two, not reasons to redefine the underlying structures. Likewise, preserve actual isomorphisms and chain maps throughout; passing to homotopy or derived categories would forget information needed by the paper's strict uniqueness statement.

### Coordinates on simplex chains

For fixed (n), use finite subsets of `Fin (n + 1)` to represent deleted vertices. Initially use a single ambient vector space of coefficient functions on pairs of subsets:

```lean
-- Proposed types; this sketch has not been typechecked.
abbrev DeletedVertices (n : ℕ) := Finset (Fin (n + 1))
abbrev TensorCoefficients (n : ℕ) :=
  (DeletedVertices n × DeletedVertices n) →₀ ZMod 2
```

Use predicates or submodules to express valid support and degree, rather than placing all degree constraints into dependent types immediately. This reduces transports between equal natural-number expressions. It also allows the augmented and ordinary boundaries to share an ambient coefficient space.

For ordinary chains, valid factors satisfy (|V|\leq n) and (|W|\leq n): the full vertex set represents the augmented degree (-1) generator and must be excluded. For (D_i[n]), express the homogeneous-degree condition without natural-number subtraction:

\[
|V|+|W|+i=n
\qquad\text{whenever the coefficient at }(V,W)\text{ is non-zero}.
\]

Define these conditions separately:

- **Irreducible:** a non-zero coefficient at ((V,W)) implies (V\cap W=\varnothing).
- **Free:** if (i\ne n), a non-zero coefficient at ((V,W)) implies that the coefficient at ((W,V)) is zero. This also forbids fixed points (V=W).
- **Non-zero:** there exist (i,n) with (D_i[n]\ne0). Do not replace this by (D_0[0]\ne0) until the paper's diagonal-propagation argument proves that consequence.
- **Differential identity:** ordinary tensor boundary plus the sum of coface images of (D_i[n-1]) equals ((1+T)D_{i-1}[n]), with explicit zero conventions at (n=0) and (i=0).

Encode the (i=0) identity separately or with an explicit conditional predecessor. Lean's natural-number subtraction makes (0-1=0), whereas the paper means (D_{-1}=0).

For the canonical parity split, define the one-based position of (u\in U) by

\[
1+|\{v\in U:v<u\}|.
\]

Then the parity is that position plus the vertex label. This agrees with the manuscript's (u_j+j), where enumeration starts at one, and avoids using list indexing as the primary definition. Sorting can provide a second description when needed for the existence proof.

Build linear equivalences between this coefficient model and the appropriate tensor-chain spaces alongside the definitions of simplex chains, before treating the coefficient theorem as a theorem about cup-i structures. Writing proofs with coefficients is a representation choice, not permission to omit those equivalences from the full result.

## Milestones and completion criteria

### 0. Learn the proof interface and establish a reproducible project

Create a dedicated `formalization/` Lean project, pin mathlib to `v4.34.1` and Lean to its matching `v4.34.1` toolchain, retrieve its precompiled library cache, and establish a clean build. Establish the `ChF2`/`ChF2Nonneg` aliases and the tensor-complex interface first. Recheck the pin if implementation starts substantially later. Do not use a moving `master` dependency.

The machine has `elan`, `lean`, and `lake`, but its installed toolchains are older than the versions audited here. The default resolves to `v4.34.1`, which was not installed when checked. Setup therefore includes obtaining the matching toolchain; an available launcher alone does not establish a working project.

Work through selected [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) exercises on proofs, sets, functions, finite sums, and algebra. Learn `intro`, `rcases`, `rw`, `simp`, `ext`, `by_cases`, and induction by proving lemmas needed in this project. The first exercises can be transposition involutivity, characteristic-two cancellation, and symmetry of ((1+T)z).

**Done when:** the pinned project builds and contains several small, fully proved lemmas that you can explain from their proof states.

### 1. Prove the freeness lemma as the first substantial result

Build the coefficient/transposition API. First prove the easy corollary: a free chain with ((1+T)z=0) is zero. Then prove the full lemma in `sec/freeness.tex`: if the symmetrization agrees with that of an orbit-representative sum, the free chain chooses exactly one element from each orbit and contains no other terms.

This stage needs neither simplicial sets nor tensor products of complexes. It teaches coefficient extensionality, finite support, and small case splits in (mathbb F_2). It also supplies the lemma used throughout the main proof.

**Done when:** the lemma and both corollaries are proved for arbitrary finite-support chains with an involution and the stated support assumptions.

### 2. Build the simplex model and partition-chain theorem

Construct the ordinary and augmented simplex models as actual mathlib chain complexes with chosen bases. Prove that the coordinate boundaries are the component differentials. Define ordinary and augmented boundaries separately, coface pushforwards as chain maps, and partition chains

\[
\zeta_U=\sum_{V\subseteq U} V\otimes(U\setminus V).
\]

Prove boundary-square-zero, compatibility with transposition, coface chain-map identities, partition-chain symmetry, and the augmented boundary formula. Then prove the largest-irreducible-subcomplex theorem from `sec/irreducible.tex` through coefficients:

1. A reducible coefficient in the boundary detects a pair of partitions differing by transfer of one element.
2. Vanishing reducible boundary makes coefficients invariant under these transfers.
3. An induction transfers all elements from one side to the other, proving constancy across every partition of a fixed union.
4. Such chains are precisely sums of complete partition chains.

This gives the proof's essential lemma without requiring a complete formal Hopf algebra model. The exterior-algebra interpretation can be added later if desired.

Prove the comparison with the ordinary boundary under the degree hypothesis used in the manuscript. The augmented theorem cannot simply be applied to ordinary chains without this comparison.

**Done when:** the partition-chain characterization and its ordinary-chain corollary are unconditional, kernel-checked theorems.

### 3. Define and verify the canonical family

Define (C_i[n]) by summing the two parity parts over subsets of cardinality (n-i), explicitly setting it to zero when (i>n). Prove its grading, non-zero value, irreducibility, freeness, diagonal formulas, and degeneracy vanishing.

The substantial task is the defining differential identity. `sec/existence.tex` imports this from Theorem 10 of **New formulas for cup-i products and fast computation of Steenrod squares** ([paper and source](https://arxiv.org/abs/2105.08025)). Its source contains a sequence of lemmas for face boundaries, coface reindexing, and the final parity cancellation. These need formal proofs; a citation cannot discharge a Lean goal.

Separate the cancellation into coefficients associated with a common deleted-vertex union, and prove the corresponding reindexing or pairing identities. Handle (i=0) directly with the Alexander–Whitney formula if the positive-(i) cancellation requires it. Check the formula against degrees: the downloaded source has an inconsistent index in one displayed statement, while the later proof uses the degree-consistent identity with (D_i\partial).

Stages 3 and 4 can be organized independently in the dependency graph: a provisional classification theorem may explicitly take a verified reference family and its properties as hypotheses. Those hypotheses must be discharged to claim unconditional existence and classification.

**Done when:** the canonical family satisfies every defining condition for all (i,n), with no assumed differential identity, and descends through codegeneracies.

### 4. Formalize the classification proof

Follow the three stages of `sec/proof.tex`:

- For (i>n), prove vanishing from support degree. On (i=n), prove propagation of the diagonal coefficient and use non-zero plus freeness to rule out the everywhere-zero alternative.
- On (i=n-1), obtain the choice function from freeness and use partition chains to force it to be constant within that simplex dimension.
- Define (arepsilon_i) from (D_i[i+1]), and use strong induction on (n-i) to propagate it to all (n). Form the deviation from the twisted canonical family; its reducible boundary vanishes, so it is a sum of partition chains. Its support has at most two partitions of a given union, while a complete family has (2^{n-i}>2) when (n-i>1). Hence the deviation is zero.

Prefer successor-based statements or explicit boundary cases to informal occurrences of (n-2), (n-3), and (i-1). The paper uses negative-index zero conventions at several small-dimensional steps.

**Done when:** the coefficient-family theorem has the quantifiers displayed at the start of this document, including an (n)-independent twist for each (i).

### 5. Recover the paper's theorem

Use representable semi-simplicial sets and their finite-dimensional chain spaces. Prove that arbitrary top-simplex families with the stated identities extend to natural degree-(i) coproducts by evaluating faces, and that restriction recovers the family. Prove both directions of the axiom translations, including freeness on the unique top simplex of a representable.

Identify the subset model with normalized chains on standard simplices, and prove the codegeneracy criterion. For arbitrary simplicial sets, show the canonical construction descends through degeneracies. Then construct cochain products by evaluation of finite chain outputs. Only use finite-dimensional duality on representables: cochains on an infinite simplicial set are not freely spanned by the individual simplex indicator cochains.

Finally identify the degreewise transpositions with automorphisms of (W). Prove both that an arbitrary sequence of choices defines a chain automorphism and that these are all the equivariant chain automorphisms of (W).

**Done when:** the formal statement directly describes the natural constructions in the manuscript, proves existence and uniqueness up to its specified isomorphisms, and proves that the canonical construction is simplicial.

## Computational companion and verification limits

The existing `python/claude_checks/cupi.py` is useful as an executable reference. In a separate, read-only check I verified the canonical identity, grading, irreducibility, and strict freeness in 52 cases covering dimensions 0–7, plus 224 codegeneracy-vanishing cases. These checks support the proposed conventions; they are not proofs in arbitrary dimension and do not validate Lean imports.

There is a specific mismatch to resolve before treating the Python predicates as specifications: `is_free` permits symmetric basis terms. The manuscript's dual freeness condition forbids them when (i\ne n\). For example, the homogeneous chain ({0}\otimes{0}) at ((i,n)=(0,2)) is accepted by the helper but violates that support condition. It is reducible, so this example does not challenge the canonical construction or the main theorem with all hypotheses. Use the strict predicate in the formalization and reconcile the companion separately. The README also references `theorem_check.py`, which is absent from the inspected file inventory.

Use concrete Lean examples as regression checks while proving general theorems. Maintain a theorem ledger linking each manuscript result to its Lean declaration and recording outstanding assumptions. Completion means a reproducible build with no `sorry` or project-specific unproved axioms in the target theorem's dependency graph; inspect theorem assumptions explicitly. Prefer ordinary kernel proofs for finite computations when straightforward.

## Suggested project organization and effort

Other established libraries inspected for the chain-complex foundation:

| Repository | Verified infrastructure | Assessment for this project |
| --- | --- | --- |
| [UniMath, Rocq](https://github.com/UniMath/UniMath/tree/master/UniMath/HomologicalAlgebra) | Integer-indexed complexes in additive categories, their abelian-category structure, cohomology, cones, translations, and homotopy/triangulated constructions | A genuine categorical alternative. A comparable tensor-complex/graded-Hom interface for cup-i structures was not verified in this audit. |
| [MathComp, Rocq](https://github.com/math-comp/math-comp/blob/master/algebra/vector.v) | Finite fields in `algebra/zmodp.v`, finite-dimensional vector spaces, matrices, and linear maps | Strong for finite linear algebra and certified computation. Its inspected core tree does not provide a comparable general chain-complex package; additional homological infrastructure would need separate assessment. |
| [Cubical Agda](https://github.com/agda/cubical/blob/master/Cubical/Algebra/ChainComplex/Base.agda) | Nonnegative chain complexes of abelian groups, chain maps, homotopies, equivalences, and homology | A genuine chain-complex development, alongside synthetic cohomology. The inspected chain foundation is over abelian groups; a comparable tensor/Hom framework over `F2`-modules was not verified. |

These are established repositories, but that does not imply equal coverage of the structures needed here. Mathlib currently offers the most directly matched combination among the libraries inspected. This comparison is based on documentation and source inspection, not builds of the alternative repositories.

Suggested modules, to create after settling definitions:

```text
CupI/Coefficients.lean
CupI/Freeness.lean
CupI/SimplexModel.lean
CupI/PartitionChains.lean
CupI/Canonical.lean
CupI/CanonicalIdentity.lean
CupI/Classification.lean
CupI/Representables.lean
CupI/NormalizedChains.lean
CupI/Resolution.lean
CupI/Main.lean
```

Keep the learning exercises near the mathematics they support. The first checkpoint should be the proved freeness-zero corollary; the next should be a partition-chain result. Reassess scope after those checkpoints, using actual proof effort rather than a calendar promise. For someone learning the assistant, the complete theorem should be budgeted as a project over months. The main uncertainties are the canonical cancellation argument and the representable/normalized-chain bridge, rather than the number of pages in the manuscript.

The most useful immediate next session is to establish the pinned project and prove the freeness-zero corollary together, with you following the proof states. That would test the proposed coefficient representation and provide a small finished theorem before committing to the full categorical development.

## Deviations recorded during implementation

8 November 2026, statement phase of certificate version 1 (deliverable 1):

- **Coefficient space.** Chains of `P(Δⁿ)^{⊗2}` are plain functions
  `DeletedVertices n × DeletedVertices n → ZMod 2` (`TensorChain n`) rather
  than `Finsupp`. Reason: the index set is finite, so `Finsupp` adds no
  generality, while plain functions make equality pointwise and let every
  operation be written as the linear extension `∑ p, ζ p • f p` of its value
  on basis elements, which is close to the paper's formulas.
- **Statement as a proposition.** `Main.lean` defines the statement as
  `MainTheorem : Prop`; the theorem `main_theorem : MainTheorem` is in
  `MainTheorem.lean`. Reason: supporting files import the definitions in
  `Main.lean`, so a theorem in `Main.lean` could not use their lemmas without
  an import cycle.
- **Module names.** The suggested `CupI/…` modules became
  `LeanAxiomatic/{Main, Chains, Canonical, CanonicalIdentity, Existence,
  Irreducible, Freeness, Proof, MainTheorem}.lean`, following the paper's
  sections as required by `CLAUDE.md`.
- **Simpliciality** is formalized at the coefficient level as the codegeneracy
  criterion of `l:simplicial_from_semisimplicial` (`IsSimplicial`), and is
  part of `MainTheorem`. The equivalence with naturality for degeneracies is
  left to the bridge (deliverable 3).
- **Name.** The boundary of `P(Δⁿ)^{⊗2}` is `tensorBoundary`. (The name
  `boundary` was the differential `1 + T` of `W` in `W.lean`, removed on
  15 November 2026; see deliverable 4.)

10 November 2026, proof phase of certificate version 1:

- **Canonical identity.** Milestone 3 planned to formalize the cited proof
  (`medina2025fast_sq`, Theorem 10) from its source. Instead
  `CanonicalIdentity.lean` gives a self-contained coefficient proof: at a basis
  element `X ⊗ Y`, the reducible case `X ∩ Y = {k}` follows from the fact that
  the coface `δ_k` preserves the index function, and the irreducible case
  `X ∩ Y = ∅` from a counting of "cut points" (see the module docstring and
  `LEDGER.md`). Deliverables 1 and 2 are complete: `main_theorem` is proved with
  no `sorry`, depending only on `propext`, `Classical.choice`, `Quot.sound`.

## Deliverable 3: the bridge to the paper's formulation (design, 10 November 2026)

Certificate version 1 proves `MainTheorem`, a statement about coefficient
families `Δ_i[n] ∈ P(Δⁿ)^{⊗2}`. The paper's main theorem (`ss:main_theorem`)
is about cup-i product structures on the normalized cochains of
(semi-)simplicial sets, natural in the (semi-)simplicial set. Deliverable 3
states the paper's theorem in that language and derives it from
`MainTheorem`, following `sec/reformulation.tex`. This section is the design
to be approved before any Lean is written (CLAUDE.md, workflow step 1); the
statement phase then adds a second trusted file, `MainBridge.lean`, with the
same audit requirements as `Main.lean`.

### What the bridge must say

The paper (`s:statement`) defines, for a chain complex `A`, a cup-i product
structure as a chain map `W ⊗_{F[Σ₂]} A^{⊗2} → A`, and immediately unpacks it
("Unpacking this structure we have the following defining identity") into
maps `∪_i` of degree `i` with

```
α ∪_{i-1} β + β ∪_{i-1} α = ∂(α ∪_i β) + (∂α) ∪_i β + α ∪_i (∂β),    α ∪_{-1} β = 0.
```

A semi-simplicial cup-i construction is such a structure on `C^∨(X)` for
every semi-simplicial set `X`, natural in `X`; it is simplicial if it is
defined on all simplicial sets, naturally. An isomorphism is an automorphism
of `W`, that is a choice `e_i ↦ T^{ε_i} e_i` for each `i`. The axioms
non-zero, irreducible and free are stated on cochains (boxed formulas in
`s:statement`), with simplices identified with their indicator cochains.

### Design decisions (to approve)

**D1. Semi-simplicial sets as functors.** `SemiSimplicialSet :=
SemiSimplexCategoryᵒᵖ ⥤ Type`, using Mathlib's `SemiSimplexCategory`
(objects `⦋n⦌ₛ`, morphisms the order embeddings `Fin (n+1) ↪o Fin (m+1)`).
Mathlib has no semi-simplicial objects yet ("TODO" in that file), so the
few general facts needed are proved here. A simplicial set `X : SSet`
restricts along `SemiSimplexCategory.toSimplexCategory` to its underlying
semi-simplicial set, which is how simpliciality is stated (D4). The
representable `Δⁿ` is `yoneda.obj ⦋n⦌ₛ`; its `m`-simplices are the order
embeddings `Fin (m+1) ↪o Fin (n+1)`, equivalently (by `Finset.orderEmbOfFin`)
the subsets `S ⊆ {0,…,n}` of cardinality `m+1`, whose complement is the
deleted-vertex set `U ∈ P^n_{n-m}` of `Main.lean`. This is the bijection
`Ψ` of `st:chains_functor_equivalence`, here between `Δⁿ_m` and
`P^n_{n-m}` directly. Faces `d_U x` of an `n`-simplex `x` are the images
under `X` of the embedding with image `{0,…,n} ∖ U`, for `U ≠ {0,…,n}`.
Universe level `0` throughout.

**D2. Cochains, ungraded.** `Cochain X := (n : ℕ) → (X.obj (op ⦋n⦌ₛ) → F₂)`
with the coboundary `(δα)_{n+1}(x) = ∑_j α_n(d_j x)`, `(δα)_0 = 0`, defined
by pattern matching so that no natural-number subtraction appears. A cochain
has degree `p` if it vanishes outside component `p`; the indicator cochain
`x^∗` of an `n`-simplex `x` has degree `n`. Linear maps and bilinear maps
between these function spaces are ordinary `F₂`-linear maps. Reason: the
paper's cochains live in non-positive degrees and `∪_i` has degree `i`;
putting all degrees in one space makes the identity above literally
statable, and homogeneity ("`∪_i` has degree `i`": `α` of degree `p` and
`β` of degree `q` give `α ∪_i β` of degree `p + q − i`, zero if `i > p + q`)
becomes a property, exactly as `graded` is in `IsCupIConstruction`.
`Cochain X` is an infinite product, which is larger than the paper's direct
sum of degrees; this is safe because every statement is reduced, by the
extensionality lemma of `ss:naturality` below, to the standard semi-simplices
`Δₛ[n]`, and `Cochain Δₛ[n]` is finite dimensional: `Δₛ[n]` has finitely many
simplices in each dimension and none in dimension `> n`, so its cochains are
finite sums of indicator cochains (`eq_sum_indicator_of_finite`). Normalized
cochains of a simplicial set are the cochains vanishing on degenerate
simplices (`SSet.degenerate`, predicate `VanishesOnDegenerate`); this is the
dual of Mathlib's `normalizedChainComplex` and is all that D4 needs.

**D3. The unpacked definition is the definition.** `CupIStructure X` is a
family `cup : ℕ → Cochain X →ₗ Cochain X →ₗ Cochain X` (`cup i α β` is
`α ∪_i β`) with two fields: `degree` (homogeneity as in D2) and `identity`
(the display above, with `cup (i-1)` written through a `prev` as in
`Family.prev`). A `CupIConstruction` is `CupIStructure X` for every
`X : SemiSimplicialSet`, with `natural : ∀ f : X ⟶ Y, f^∗(α ∪_i β) =
f^∗α ∪_i f^∗β`. The equivalence of this with a chain map
`W ⊗_{F[Σ₂]} C^∨(X)^{⊗2} → C^∨(X)` in Mathlib's monoidal category of chain
complexes is not part of deliverable 3 (it is the packaging the paper itself
unpacks in one sentence); it is listed under deliverable 4, together with
the description of `Aut(W)` (`s:statement`), should the owner want them.

**D4. Simplicial means: preserves normalized cochains.** The predicate
`VanishesOnDegenerate X α` says that the cochain `α` of the underlying
semi-simplicial set of `X : SSet` vanishes on the degenerate simplices of `X`;
these are the normalized cochains. A construction is simplicial
(`CupIConstruction.IsSimplicial`) if for every simplicial set `X` all its
products `∪_i` preserve the cochains vanishing on degenerate simplices. This
is a modelling choice, equivalent to the paper's definition of a simplicial
cup-i construction (a natural cup-i product structure on the normalized
cochains of every simplicial set) rather than a consequence of it: given a
semi-simplicial construction preserving normalized cochains, its restriction
to normalized cochains is a cup-i product structure on `C^∨(X)` for every
simplicial set `X`, natural for simplicial maps since these are
semi-simplicial maps; conversely a simplicial construction in the paper's
sense restricts along the forgetful functor to a semi-simplicial one ("a
simplicial cup-i construction is a semi-simplicial one satisfying additional
constraints", `s:statement`), and the additional constraint is exactly the
preservation. The criterion `l:simplicial_from_semisimplicial`
(`IsSimplicial` in `Main.lean`) is then a theorem about this definition.

**D5. Isomorphisms as twists.** Two constructions `C, C'` are isomorphic if
there is `ε : ℕ → Bool` with `C'.cup X i α β = C.cup X i (if ε i then β else
α) (if ε i then α else β)` for all `X, i, α, β`: the automorphism
`e_i ↦ T^{ε_i} e_i` of `W` acts on `W ⊗_{F[Σ₂]} A^{⊗2}` by transposing the
arguments of `∪_i` for the `i` with `ε_i = 1`. Identifying these `ε` with
`Aut(W)` is deliverable 4.

**D6. Axioms on cochains, on the standard semi-simplices.** With `x^∗` the
indicator cochain, and with the face relations of `sec/preliminaries.tex`: `y`
is a face of `x` (`IsFace y x`) if `y = d_U x` for some set `U` of deleted
vertices, where `U` may be empty, so that `x` is a face of itself; `y` is a
proper face of `x` (`IsProperFace y x`) if `y = d_U x` for some non-empty `U`,
which excludes `x` itself (a proper face has smaller dimension):

* non-zero: `∃ X i α β, α ∪_i β ≠ 0`;
* irreducible: for every `n`, every proper face `y` of the top simplex `[n]`
  of `Δₛ[n]`, and all faces `y₁, y₂` of `y` (which may equal `y` and each
  other), `(y₁^∗ ∪_i y₂^∗)([n]) = 0`;
* free: for every `n` and simplices `x, x'` of `Δₛ[n]` with `|x| ≠ i` or
  `|x'| ≠ i`, `x^∗ ∪_i x'^∗ = x'^∗ ∪_i x^∗` as cochains of `Δₛ[n]` implies
  `x^∗ ∪_i x'^∗ = 0`.

*Revision of 12 November 2026.* The paper states irreducibility and freeness
for the simplices of an arbitrary semi-simplicial set `X`, and the first
version of `MainBridge.lean` did the same. That reading is false for the
canonical construction: on the semi-simplicial set with one `2`-simplex `x`,
one edge `e` (`d_0 x = d_1 x = d_2 x = e`) and one vertex, the Alexander–Whitney
formula gives `(e^∗ ∪_0 e^∗)(x) = e^∗(d_2 x) e^∗(d_0 x) = 1`, although `e` is a
proper face of `x` and a face of itself, and `e^∗ ∪_0 e^∗ = e^∗ ∪_0 e^∗ ≠ 0`
with `|e| = 1 ≠ 0`. By naturality a construction is determined by its values
on the `Δₛ[n]`, but these two axioms do not transfer: on a general `X`,
`(y₁^∗ ∪_i y₂^∗)(x)` is a sum over all pairs `(V, W)` with `d_V x = y₁` and
`d_W x = y₂`, and distinct disjoint pairs can give the same faces. The paper's
proof of `l:dual_axioms` works on `[n]` in `Δⁿ`; the axioms are therefore
stated on the `Δₛ[n]`, as above, where they are equivalent to the coefficient
forms of `Main.lean` (`isIrreducible_iff`, `isFree_iff`; the latter was first
proved with an irreducibility hypothesis in one direction and reproved
unconditionally on 13 November 2026 by the degree argument of the revised
`l:dual_axioms` (2), see `Bridge/Axioms.lean`). `IsSimplicial` is
unaffected: the vanishing on degenerate simplices does transfer from the
codegeneracy criterion to every simplicial set.

### The theorem to state (`MainBridge.lean`)

`MainBridge.lean` is a second trusted statement file. It imports only Mathlib
and the definition files `Bridge/SemiSimplicial.lean`, `Bridge/Faces.lean` and
`Bridge/Cochains.lean` (D1, D2), never `Main.lean`, and it states the theorem
as a proposition:

```
def MainTheoremBridge : Prop :=
  (∃ C : CupIConstruction, C.IsNonzero ∧ C.IsIrreducible ∧ C.IsFree ∧ C.IsSimplicial) ∧
  (∀ C C' : CupIConstruction, C.IsNonzero → C.IsIrreducible → C.IsFree →
    C'.IsNonzero → C'.IsIrreducible → C'.IsFree → C.IsIsomorphic C') ∧
  ∀ C C' : CupIConstruction, C.IsIsomorphic C' → C.IsSimplicial → C'.IsSimplicial
```

The third conjunct (isomorphisms preserve simpliciality) makes the statement
say by itself that the unique isomorphism class is simplicial. The theorem
`main_theorem_bridge : MainTheoremBridge` is proved in `Bridge/Main.lean`,
with existence witness `ofFamily canonical`.

### Lemmas (paper references) and files

`Bridge/SemiSimplicial.lean` (D1, Mathlib style): written in the conventions
of `Mathlib.AlgebraicTopology.SimplicialObject.Basic` and
`SimplicialSet.StdSimplex`, depending on Mathlib only, so that it can later be
proposed for Mathlib: `SemiSimplicialObject C`, face maps `X.δ i` and
`X.face S h` (faces indexed by the retained vertices `S`), the restriction of
simplicial objects, `SemiSSet`, the standard semi-simplices `Δₛ[n]`
(`uliftYoneda`, as `SSet.stdSimplex`), `yonedaEquiv`, and the identification
`homEquivFinset` of morphisms `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` with subsets of cardinality
`m + 1`.

`Bridge/Faces.lean` (D1, project conventions): the paper's faces `d_U x`
indexed by deleted vertices (`deletedFace`, the face along the complement of
`U`; its dimension `m` is given by the hypothesis `|{0,…,n} ∖ U| = m + 1`
rather than computed as `n - |U|`, so that the face relations need no casts
between `X _⦋n - |U|⦌ₛ` and `X _⦋m⦌ₛ`), `IsFace`, `IsProperFace`, and `Δⁿ_m ≃ P^n_{n-m}` in the form "every
simplex of `Δₛ[n]` is `d_U [n]` for a unique `U`"
(`st:chains_functor_equivalence`, on simplices). The identification of
`coface` and `codegeneracy` of `Main.lean` with `P(δ_j)` and `P(σ_j)` belongs
to `Bridge/Correspondence.lean` and `Bridge/Simplicial.lean`.

`Bridge/Cochains.lean` (D2): cochains, coboundary, `δ ∘ δ = 0`, pullback
along maps, indicator cochains, normalized cochains.

`MainBridge.lean` (D3–D6, trusted): the definitions and
`main_theorem_bridge`.

`Bridge/Correspondence.lean` (`ss:naturality`, `ss:axioms_revisited`):

* `CupIConstruction.ext_of_eq_on_stdSimplex`, the first sentence of
  `ss:naturality`: two constructions with the same cup-i product structures on
  every `Δₛ[n]` are equal. Proof: for an `n`-simplex `x` of `X` with
  classifying map `x̂ : Δₛ[n] ⟶ X` (pointwise Yoneda), naturality gives
  `(α ∪_i β)(x) = (x̂^∗α ∪_i x̂^∗β)([n])`, computed in `Δₛ[n]`;
* `toFamily C : Family`, `toFamily C i n (V, W) := (V^∗ ∪_i W^∗)([n])` on
  `X = Δⁿ`, where `V^∗` is the indicator cochain of the face `d_V[n]`;
* `ofFamily Δ : CupIConstruction`, `(α ∪_i β)(x) := ∑_{V,W} Δ_i[n](V,W)
  α(d_V x) β(d_W x)` for `x ∈ X_n` (sum over `V, W ≠ {0,…,n}`; the terms with a
  full-set factor are absent, as `graded` makes them zero), natural because
  `d_V (f x) = f (d_V x)`;
* `toFamily_ofFamily : toFamily (ofFamily Δ) = Δ`, and
  `ofFamily_toFamily : ofFamily (toFamily C) = C`, derived from the
  extensionality lemma: it suffices to compare the two constructions on each
  `Δₛ[n]` (`ofFamily_toFamily_stdSimplex`), where both sides are bilinear,
  the cochains are spanned by indicator cochains (finite dimensionality), and
  the values on indicator cochains agree by naturality along the maps
  `Δₛ[m] ⟶ Δₛ[n]` classifying the simplices of `Δₛ[n]`;
* `isCupIConstruction_toFamily`: the cochain identity and homogeneity of `C`
  are equivalent to `IsCupIConstruction (toFamily C)` (both directions are
  needed: `ofFamily` of a coefficient construction is a cup-i structure).

`Bridge/Axioms.lean` (`l:dual_axioms`): `IsNonzero`, `IsIrreducible` of `C`
are equivalent to the coefficient-form predicates of `toFamily C`;
`C.IsFree ↔ IsFree (toFamily C)` (`isFree_iff`: for a summand `V ⊗ W` of
`Δ_i[n]` the grading gives `|d_V[n]| + |d_W[n]| = n + i`, so by the degree
axiom the products `d_V[n]^∗ ∪_i d_W[n]^∗` and `d_W[n]^∗ ∪_i d_V[n]^∗` live
in degree `n`, where `[n]` is the only simplex, and are determined by the
two coefficients); `IsIsomorphic C C' ↔ ∃ ε, ∀ i n, toFamily C' i n =
twist (ε i) (toFamily C i n)`.

`Bridge/Simplicial.lean` (`l:simplicial_from_semisimplicial`): the
direction used by the theorem, `IsSimplicial (toFamily C) → C.IsSimplicial`
(`isSimplicial_of_isSimplicial_toFamily`): if `P(σ_j)^{⊗2} Δ_i[n] = 0` for
all `j` then `α ∪_i β` vanishes on every degenerate simplex `s_j y` when
`α, β` are normalized. The proof expands `(α ∪_i β)(s_j y)` by the formula
of `ofFamily`, rewrites `d_V(s_j y)` by the simplicial identities
(`deletedFace_σ`), and groups the terms by their image under
`P(σ_j)^{⊗2}`; terms whose image is `0` vanish because `α` or `β` is
evaluated on a degenerate simplex, and the others are the pairing of
`P(σ_j)^{⊗2} Δ_i[n + 1] = 0` with the terms of `(α ∪_i β)(y)`
(`ofFamilyCup_σ`). The converse (simplicial ⇒ criterion), which the paper's
lemma also asserts, is not needed by the main theorem; it was left open on
13 November 2026 and proved on 5 December 2026 in `Supplements.lean`
(`isSimplicial_toFamily_of_isSimplicial`, `isSimplicial_iff`): it evaluates
`(d_V[n]^∗ ∪_i d_W[n]^∗)(s_j[n])` on the simplicial set `Δⁿ`, where the faces
of the identity simplex are non-degenerate and pairwise distinct. `Δⁿ` is
taken to be the representable functor `yoneda.obj ⦋n⦌` rather than Mathlib's
`Δ[n]` (the same functor with a universe lift), which avoids importing
Mathlib's file on standard simplices. The same file states
`t:irreducible_implies_simplicial` in the paper's language
(`CupIConstruction.IsIrreducible.isSimplicial`).

`Bridge/Main.lean`: assembly of `main_theorem_bridge` from `main_theorem`.

### Risks and conventions to watch

* Mathlib's `SemiSimplexCategory.Hom` is irreducible; all computations go
  through `homEquiv`. Faces are `Fin.succAboveOrderEmb`.
* The correspondence `Fin (m+1) ↪o Fin (n+1) ≃ {S : Finset (Fin (n+1)) //
  S.card = m+1}` is built from `Finset.orderEmbOfFin` and its uniqueness;
  `Main.lean` records the complement `U`, so `d_U` is the face whose vertex
  set is the complement. Off-by-one checks against the paper's `d_U[n]`
  and `P(δ_j)(U) = δ_j(U) ∪ {j}` belong to `Bridge/SemiSimplicial.lean`.
* `Cochain X` is a function type in two arguments, so equalities of cochains
  are proved by `funext` twice; bilinear maps are stated with `→ₗ[F₂]`.
* Degenerate simplices: `SSet.degenerate X n` is a `Set`; normalized cochains
  are defined by vanishing on it. Nothing from Mathlib's
  `normalizedChainComplex` (a coproduct in a general category) is needed.

### Milestones

1. Statements: D1–D6 and `MainTheoremBridge`, all lemmas above with
   `sorry`, `lake build` passing, ledger rows added. Stop for review of
   `MainBridge.lean` against `s:statement`. (Completed 10 November 2026; the
   review is pending.)
2. `Bridge/SemiSimplicial.lean` and `Bridge/Cochains.lean`. (Completed
   11 November 2026.)
3. `Bridge/Correspondence.lean` and `Bridge/Axioms.lean`. (Completed
   12 November 2026, with D6 revised.)
4. `Bridge/Simplicial.lean`. (Completed 13 November 2026, in the direction
   used by the theorem.)
5. `Bridge/Main.lean`; `#print axioms main_theorem_bridge`. (Completed
   13 November 2026: `propext`, `Classical.choice`, `Quot.sound` only.)

Deliverable 4 (optional, not planned here): the chain-map packaging
`W ⊗_{F[Σ₂]} A^{⊗2} → A` and `Aut(W) ≅ ∏_ℕ Σ₂`; `t:irreducible_implies_simplicial`
(proved on 15 November 2026 as peripheral work, in `IrreducibleSimplicial.lean`);
Steenrod's formula (`t:steenrod cup-i`). Independence of the axioms, first
listed here, is deliverable 5 below.

### Deliverable 4: the complex `W` (reopened 7 December 2026)

The owner reopened the chain-map packaging and `Aut(W)` so that the Lean
statements follow §2.1 of the paper more closely. Files: `W.lean` (Mathlib
only) and `Bridge/WStructure.lean` (imports `MainBridge.lean` and `W.lean`).
`MainBridge.lean` does not change and does not import them: the referee reads
the same main theorem, and these files certify that its definitions are the
unpacking of the paper's. Statements first (approved by the owner on
7 December 2026; proofs completed the same day); choices made in them:

**W1. `Σ₂` and the group ring.** `Σ₂` is `Multiplicative (ZMod 2)` ("the group
with one non-identity element `T`"), and `F₂[Σ₂]` is Mathlib's
`MonoidAlgebra (ZMod 2) Σ₂`, a commutative ring. `W` is a
`ChainComplex (ModuleCat F₂[Σ₂]) ℕ` with `W.X i = F₂[Σ₂]`, `e_i = 1` and
differential multiplication by `1 + T`. Since the ring is commutative, the
paper's right action of `T` on `W` is the module structure.

**W2. Homology of `W`.** Positive degrees: Mathlib's `ExactAt`. Degree 0: the
image of `1 + T : W_1 → W_0` is the kernel of the augmentation
`F₂[Σ₂] → F₂`, which is surjective. This identifies `H_0(W)` with `F₂` without
choosing an `F₂[Σ₂]`-module structure on `ZMod 2` as a Lean instance.

**W3. `Aut(W)`.** The homomorphism `W.twist : (ℕ → Σ₂) →* Aut W`,
`ε ↦ (e_i ↦ ε_i e_i)`, is defined explicitly, the theorem is that it is
bijective, and `W.autEquiv : Aut W ≃* (ℕ → Σ₂)` is the inverse of the
resulting isomorphism.

**W4. Chain maps out of `W ⊗ A^{⊗2}`, curried.** `WStructure X` is a family of
additive maps `μ_i` from `W_i` to the bilinear maps on `Cochain X` that is
balanced (`μ_i(Tw)(α, β) = μ_i(w)(β, α)`), preserves degrees and commutes with
the differentials. The tensor product of complexes over `F₂[Σ₂]` is not built:
it would need a graded model of the cochains, while `Cochain X` has all
degrees together with degree as a property (D2). Additive maps are used for
`μ_i` because `W.X i` carries an `F₂[Σ₂]`-module structure only; over `F₂`
they are the linear maps, and with balancedness they are the maps out of the
tensor product over `F₂[Σ₂]`. The chain-map condition is split into the cases
`W_0` and `W_{i+1}` to avoid `i - 1` in `ℕ`.

**W5. Isomorphisms.** `C.IsIsomorphic C'` if and only if there is `φ : Aut W`
with `μ_X = μ'_X ∘ (φ ⊗ id)` for every `X`, following the orientation of the
paper's diagram with `C` on the left. One `φ` serves all `X`; the paper's
"natural family of cup-i isomorphisms" is read in this way, as in D5.

## Deliverable 5: independence of the axioms (design, 13 November 2026)

`sec/examples.tex` (`s:examples`) shows that none of the three axioms of the
main theorem can be removed: for each axiom it exhibits a simplicial cup-i
construction satisfying the other two which is not isomorphic to the canonical
one. Deliverable 5 states this in the language of `MainBridge.lean` and proves
it from three examples in coefficient form, transported by `ofFamily`.

### The statements (`Independence.lean`, trusted)

`Independence.lean` is a third trusted statement file. It imports only
`MainBridge.lean` and contains no definition other than two propositions:

```
def IndependenceOfAxioms : Prop :=
  (∃ C : CupIConstruction, C.IsSimplicial ∧ ¬ C.IsNonzero ∧ C.IsIrreducible ∧ C.IsFree) ∧
  (∃ C : CupIConstruction, C.IsSimplicial ∧ C.IsNonzero ∧ ¬ C.IsIrreducible ∧ C.IsFree) ∧
  ∃ C : CupIConstruction, C.IsSimplicial ∧ C.IsNonzero ∧ C.IsIrreducible ∧ ¬ C.IsFree

def UniquenessFailsWithoutEachAxiom : Prop :=
  (∃ C C' : CupIConstruction, C.IsSimplicial ∧ C'.IsSimplicial ∧
    C.IsIrreducible ∧ C.IsFree ∧ C'.IsIrreducible ∧ C'.IsFree ∧ ¬ C.IsIsomorphic C') ∧
  (… C.IsNonzero ∧ C.IsFree ∧ C'.IsNonzero ∧ C'.IsFree ∧ ¬ C.IsIsomorphic C') ∧
  (… C.IsNonzero ∧ C.IsIrreducible ∧ C'.IsNonzero ∧ C'.IsIrreducible ∧ ¬ C.IsIsomorphic C')
```

Design decisions (to approve):

**E1. Simpliciality is part of both statements.** The paper says "All examples
are in fact simplicial"; requiring `C.IsSimplicial` makes the statements
stronger (the axioms are independent among simplicial constructions too) and
costs the codegeneracy criterion for each example.

**E2. The corollary is existential.** "Uniqueness fails without axiom A" is
stated as the existence of two non-isomorphic simplicial constructions
satisfying the other two axioms, rather than as the negation of the second
conjunct of `MainTheoremBridge` with one hypothesis removed; the two are
equivalent and the existential form is read without unfolding a negated
universal statement. It is a proposition, not a theorem of the trusted file,
for the same reason as `MainTheoremBridge`: its proof uses
`main_theorem_bridge` and the bridge.

**E3. Preservation of the axioms by isomorphisms is not in the trusted file.**
The three facts (`IsIsomorphic.isNonzero`, `.isIrreducible`, `.isFree`) are
lemmas of `Examples/Main.lean` about the definitions of `MainBridge.lean`;
they are the paper's sentences "an isomorphism … preserves the property of
being zero / freeness / irreducibility". Each holds because the axiom is
symmetric in the two arguments of `∪_i`. Only the direction `C ≅ C'`,
`C` satisfies A ⇒ `C'` satisfies A is needed: `C` is the construction of the
main theorem and `C'` the example.

### The examples (coefficient form) and files

Files follow `sec/examples.tex`, in `LeanAxiomatic/Examples/`.

`Examples/Zero.lean` (removing non-zero): the zero family `0 : Family` is a
cup-i construction, irreducible, free and simplicial, and not non-zero.

`Examples/NonFree.lean` (`ss:non_free`): `symmetrized Δ i n :=
symmetrize (Δ i n)`, the paper's `(1 + T)Δ`. General lemmas: it is a cup-i
construction, simplicial, irreducible when `Δ` is. For `Δ = canonical`: it is
non-zero and not free, both witnessed by the summands `{1} ⊗ ∅` and `∅ ⊗ {1}`
of `(1 + T)Δᶜⁿ_0[1]`.

`Examples/NonIrreducible.lean` (`st:transposing` and the example after it):
`transposing Δ k n₀`, the paper's `Δ̃` with `i₀ = k + 1` (so `i₀ > 0` and
`i₀ - 1 = k` without subtraction). The component in dimension `n₀ + 1` is
written `Δ k n + Δ.onBoundary (k + 1) n` under the condition `n = n₀ + 1`, so
that no cast between `TensorChain n` and `TensorChain (n₀ + 1)` is needed.
General lemmas: `isCupIConstruction_transposing` (`st:transposing`, the five
cases of the paper's proof) and `isSimplicial_transposing`. The example is
`transposedCanonical := transposing canonical 0 3`: non-zero, free, not
irreducible (`{2} ⊗ {2, 3}` is a summand of `Δ̃_0[3]`).

`Examples/Main.lean`: the three preservation lemmas (E3), then
`independence_of_axioms` (examples `ofFamily 0`, `ofFamily transposedCanonical`,
`ofFamily (symmetrized canonical)`, through `isNonzero_iff`,
`isIrreducible_iff`, `isFree_iff`, `toFamily_ofFamily` and
`isSimplicial_of_isSimplicial_toFamily`, exactly as the existence part of
`main_theorem_bridge`) and `uniqueness_fails_without_each_axiom`.

### Checks made before stating

With `paper/python/claude_checks/cupi.py` (strict freeness, codegeneracies
from `simplicial_check.py`), for all `i ≤ 8`, `n ≤ 7`: the zero family,
`(1 + T)Δᶜⁿ` and `transposing canonical 0 3` satisfy the grading, the identity
and the codegeneracy criterion, and each fails exactly the expected axiom;
`Δ̃_0[3]` and `Δ̃_0[4]` have the 16 and 35 summands displayed in the paper. The
same check shows that `i₀ = 1`, `n₀ = 3` matters: `transposing canonical k n₀`
is also not free for `(k, n₀) = (0, 1), (1, 2), (2, 4)`, and equals a twist of
the canonical construction (all axioms hold) when `n₀ = k`.

### Risks

* (Settled, see the deviations below.) **Freeness of `transposedCanonical`.** The paper computes `Δ̃_0[3]` and
  `Δ̃_0[4]` with ComCH. `native_decide` is forbidden, and `decide` on chains of
  `P(Δ⁴)^{⊗2}` (1024 basis elements, sums over them in `tensorBoundary` and
  `faceSum`) may be too slow for the kernel. Fallback: a structural argument
  from `canonical_apply`, `tensorBoundary_apply` and the description of the
  summands of `∂Δᶜⁿ_1[3]` and `Δᶜⁿ_1∂[4]`. To be settled first in the proof
  phase, since it decides the shape of the other lemmas of that file.
* **`isSimplicial_transposing`** needs that `P(σ_j)^{⊗2}` commutes with
  `tensorBoundary` and the cosimplicial identities `σ_j δ_m` on deleted-vertex
  sets; neither is in `Chains.lean` or `Bridge/Simplicial.lean` yet. Degree `0`
  needs care: `subsetBoundary` is `0` on vertices, and `P(σ_j)` is `0` on sets
  containing neither `j` nor `j + 1`. The hypothesis `IsCupIConstruction Δ` is
  included in case the grading is needed there; drop it if it is not.
* **`st:transposing`** has many cases; the paper's proof uses
  `(1 + T)Δ_i∂ = (1 + T)∂Δ_i` and `∂∂ = 0`, `Δ∂∂ = 0` on families, to be stated
  as lemmas about `tensorBoundary`, `faceSum` and `onBoundary` first.

### Milestones

1. Statements: `Independence.lean` and all lemmas above with `sorry`,
   `lake build` passing, ledger rows added. Stop for review of
   `Independence.lean` against `s:examples`. (Completed and approved by the
   owner on 13 November 2026.)
2. `Examples/Zero.lean`, `Examples/NonFree.lean`, and the preservation lemmas.
   (Completed 13 November 2026.)
3. `Examples/NonIrreducible.lean`: the example's axioms, then `st:transposing`,
   then simpliciality. (Completed 13 November 2026, with the deviations below.)
4. `Examples/Main.lean`; `#print axioms independence_of_axioms` and
   `uniqueness_fails_without_each_axiom`. (Completed 13 November 2026.)

### Deviations recorded during the proof phase (13 November 2026)

- **`native_decide`.** The owner allowed it for the finite computations of this
  deliverable, provided it does not enter the main proof (`CLAUDE.md`). It is
  used in four lemmas of `Examples/NonIrreducible.lean`, which replace the
  paper's ComCH computation of `Δ̃_0[3]` and `Δ̃_0[4]`: one coefficient of
  `Δ̃_0[3]`, the freeness of `Δ̃_0[3]` and of `Δ̃_0[4]`, and the codegeneracy
  criterion for `Δ̃_1[3]`, `Δ̃_0[3]`, `Δ̃_0[4]`. `decide` fails on these (already
  on a single coefficient). Consequently `independence_of_axioms` and
  `uniqueness_fails_without_each_axiom` depend on four compiler-evaluation
  axioms in addition to the three standard ones; `main_theorem` and
  `main_theorem_bridge` do not, since nothing they depend on imports
  `Examples/`. The first and third examples (zero, `(1 + T)Δᶜⁿ`) and
  `st:transposing` itself use no `native_decide`. (Two further `native_decide`
  lemmas, on which nothing depends, were added on 15 November 2026 for the two
  chains displayed in the paper; the file has six such computations in all.)
- **Simpliciality of `Δ̃`.** The general lemma `isSimplicial_transposing`
  (for every simplicial `Δ`, `i₀`, `n₀`), stated in the statement phase, was
  removed. Only the example is needed, and its three modified components are
  checked by the computation above. The paper's general argument
  (`P(σ_j)^{⊗2}` commutes with `T` and `∂`; cosimplicial identities for
  `σ_j δ_m`) remains open; it would need `P(σ_j)^{⊗2}` as a chain map and the
  identities `σ_j δ_m` on deleted-vertex sets.
- **Proof of `st:transposing`.** Instead of the paper's five cases, the proof
  writes the identity as `dΔ = 0` with `(dΔ)_i[n] = ∂Δ_i[n] + Δ_i∂[n] +
  (1 + T)Δ_{i-1}[n]`, proves `d(dg) = 0` for every family `g`
  (`perturbation_identity`), and shows `Δ̃ = Δ + dg` for `g` concentrated in
  `g_{i₀-1}[n₀] = Δ_{i₀}[n₀]` (`transposing_eq`). The five cases are the
  components of `d(dg) = 0`. The statement proved is the paper's.
- **New file `Examples/Operations.lean`.** `∂∂ = 0`, the cofaces as chain maps
  and `Δ_i∂∂ = 0`, which the paper's proof uses without comment and the main
  theorem did not need, are proved there.
