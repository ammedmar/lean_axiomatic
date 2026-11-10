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
    IsFreeChain (Δ i n) :=
  h i n hin

/-! ### Coefficients of sums of basis elements -/

/-- The coefficient of `p` in `∑_{b ∈ Λ} b` is `1` if `p ∈ Λ` and `0` otherwise. -/
lemma sum_tensor_apply (Λ : Finset (DeletedVertices n × DeletedVertices n))
    (p : DeletedVertices n × DeletedVertices n) :
    (∑ b ∈ Λ, tensor b.1 b.2) p = if p ∈ Λ then 1 else 0 := by
  simp [tensor, Finset.sum_apply, Pi.single_apply]

/-- The coefficient of `p` in `(1 + T) ∑_{b ∈ Λ} b` is `[p ∈ Λ] + [T p ∈ Λ]`. -/
lemma symmetrize_sum_tensor_apply (Λ : Finset (DeletedVertices n × DeletedVertices n))
    (p : DeletedVertices n × DeletedVertices n) :
    symmetrize (∑ b ∈ Λ, tensor b.1 b.2) p =
      (if p ∈ Λ then 1 else 0) + (if p.swap ∈ Λ then 1 else 0) := by
  simp only [symmetrize, Pi.add_apply, transpose, sum_tensor_apply]
  rfl

/-- `T^ε b` is the basis element `b` if `ε = 0` and `T b` if `ε = 1`. -/
lemma twist_tensor (ε : Bool) (b : DeletedVertices n × DeletedVertices n) :
    twist ε (tensor b.1 b.2) =
      tensor (if ε then b.swap else b).1 (if ε then b.swap else b).2 := by
  cases ε <;> simp [twist, transpose_tensor]

/-- Let `Λ` be a set of basis elements, none symmetric and no two related by
transposition, and `ξ : Λ → {0, 1}`. The coefficient of `p` in
`∑_{b ∈ Λ} T^{ξ(b)} b` is `1` if `p` is one of the chosen elements `T^{ξ(b)} b`
and `0` otherwise. -/
lemma sum_twist_tensor_apply {Λ : Finset (DeletedVertices n × DeletedVertices n)}
    (hΛ : ∀ b ∈ Λ, ∀ c ∈ Λ, (b.2, b.1) ≠ c) (ξ : Λ → Bool)
    (p : DeletedVertices n × DeletedVertices n) :
    (∑ b : Λ, twist (ξ b) (tensor b.1.1 b.1.2)) p =
      if ∃ b : Λ, (if ξ b then b.1.swap else b.1) = p then 1 else 0 := by
  -- the chosen element `T^{ξ(b)} b` of each `b ∈ Λ`
  set chosen : Λ → DeletedVertices n × DeletedVertices n :=
    fun b => if ξ b then b.1.swap else b.1 with hchosen
  have hcoef : ∀ b : Λ, twist (ξ b) (tensor b.1.1 b.1.2) p = if chosen b = p then 1 else 0 := by
    intro b
    rw [twist_tensor, tensor_apply, hchosen]
    simp only [Prod.mk.eta, eq_comm]
  -- distinct `b` have distinct chosen elements, since `b, T b` for `b ∈ Λ` are pairwise distinct
  have hinj : Function.Injective chosen := by
    intro b c hbc
    apply Subtype.ext
    simp only [hchosen] at hbc
    split_ifs at hbc with hb hc hc
    · exact Prod.swap_inj.mp hbc
    · exact absurd hbc (hΛ b.1 b.2 c.1 c.2)
    · exact absurd hbc.symm (hΛ c.1 c.2 b.1 b.2)
    · exact hbc
  simp only [Finset.sum_apply, hcoef]
  split_ifs with hex
  · -- exactly one summand contributes
    obtain ⟨b₀, hb₀⟩ := hex
    rw [Fintype.sum_eq_single b₀ (fun b hb => ?_), ite_eq_left hb₀]
    rw [ite_eq_right]
    exact fun hb' => hb (hinj (hb'.trans hb₀.symm))
  · -- no summand contributes
    push Not at hex
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right (hex b))

/-! ### The freeness lemma and its corollaries -/

/-- `l:freeness`. Let `ζ` have free support and let `Λ` be a set of basis
elements, none symmetric and no two related by transposition. If
`(1 + T) ζ = (1 + T) ∑_{b ∈ Λ} b`, there is a unique `ξ : Λ → {0, 1}` with
`ζ = ∑_{b ∈ Λ} T^{ξ(b)} b`. -/
theorem existsUnique_eq_sum_twist {ζ : TensorChain n} (hζ : IsFreeChain ζ)
    (Λ : Finset (DeletedVertices n × DeletedVertices n))
    (hΛ : ∀ b ∈ Λ, ∀ c ∈ Λ, (b.2, b.1) ≠ c)
    (h : symmetrize ζ = symmetrize (∑ b ∈ Λ, tensor b.1 b.2)) :
    ∃! ξ : Λ → Bool, ζ = ∑ b : Λ, twist (ξ b) (tensor b.1.1 b.1.2) := by
  -- the identity `⟨(1 + T) ζ; b⟩ = ⟨ζ; b⟩ + ⟨ζ; T b⟩`, with the hypothesis, gives
  -- `⟨ζ; p⟩ + ⟨ζ; T p⟩ = [p ∈ Λ] + [T p ∈ Λ]` for every basis element `p`
  have hcoef : ∀ p, ζ p + ζ p.swap = (if p ∈ Λ then 1 else 0) + (if p.swap ∈ Λ then 1 else 0) := by
    intro p
    have hp := congrFun h p
    rwa [symmetrize_sum_tensor_apply] at hp
  -- freeness: `ζ` does not contain both `p` and `T p`
  have hfree : ∀ p, ζ p ≠ 0 → ζ p.swap = 0 := fun p hp => hζ p.1 p.2 hp
  -- no element of `Λ` is symmetric
  have hnotsymm : ∀ p ∈ Λ, p.swap ∉ Λ := fun p hp hp' => hΛ p hp p.swap hp' rfl
  -- if `⟨(1 + T) ζ; p⟩ = 0` then neither `p` nor `T p` is a summand of `ζ`
  have hzero : ∀ p, p ∉ Λ → p.swap ∉ Λ → ζ p = 0 := by
    intro p hp hp'
    have h₁ := hcoef p
    rw [ite_eq_right hp, ite_eq_right hp', add_zero] at h₁
    by_contra hne
    rw [hfree p hne, add_zero] at h₁
    exact hne h₁
  -- if `⟨(1 + T) ζ; p⟩ = 1` then exactly one of `p`, `T p` is a summand of `ζ`
  have hone : ∀ p ∈ Λ, ζ p + ζ p.swap = 1 := by
    intro p hp
    have h₁ := hcoef p
    rwa [ite_eq_left hp, ite_eq_right (hnotsymm p hp), add_zero] at h₁
  -- define `ξ(b) = 1` exactly when `b` is not a summand of `ζ` (so that `T b` is)
  refine ⟨fun b => decide (ζ b.1 = 0), ?_, ?_⟩
  · -- existence: compare coefficients at every `p`
    funext p
    rw [sum_twist_tensor_apply hΛ]
    split_ifs with hex
    · -- `p` is the chosen element of some `b ∈ Λ`
      obtain ⟨b, hb⟩ := hex
      by_cases hb0 : ζ b.1 = 0
      · -- then `ξ(b) = 1`, `p = T b`, and `⟨ζ; T b⟩ = 1` since `⟨ζ; b⟩ + ⟨ζ; T b⟩ = 1`
        have hb' : b.1.swap = p := by simpa [hb0] using hb
        have h₁ := hone b.1 b.2
        rwa [hb0, zero_add, hb'] at h₁
      · -- then `ξ(b) = 0`, `p = b`, and `⟨ζ; b⟩ ≠ 0`
        have hb' : b.1 = p := by simpa [hb0] using hb
        rw [← hb']
        exact Fin.eq_one_of_ne_zero _ hb0
    · -- `p` is not a chosen element, so `⟨ζ; p⟩ = 0`
      push Not at hex
      by_contra hne
      by_cases hp : p ∈ Λ
      · -- `p ∈ Λ` with `⟨ζ; p⟩ ≠ 0` means `ξ(p) = 0`, so `p` is chosen
        exact hex ⟨p, hp⟩ (by simp [decide_eq_false hne])
      · by_cases hp' : p.swap ∈ Λ
        · -- `T p ∈ Λ` with `⟨ζ; T p⟩ = 0` by freeness means `ξ(T p) = 1`, so `p` is chosen
          exact hex ⟨p.swap, hp'⟩ (by simp [decide_eq_true (hfree p hne)])
        · exact hne (hzero p hp hp')
  · -- uniqueness: a function `ξ` with `ζ = ∑ T^{ξ(b)} b` is determined by the summands of `ζ`
    intro ξ hξ
    funext b
    have hb := congrFun hξ b.1
    rw [sum_twist_tensor_apply hΛ] at hb
    cases hξb : ξ b
    · -- `ξ(b) = 0`: `b` is chosen, so `⟨ζ; b⟩ = 1`
      have h₁ : ζ b.1 = 1 := by
        rw [hb, ite_eq_left ⟨b, by simp [hξb]⟩]
      simp [h₁]
    · -- `ξ(b) = 1`: `b` is chosen by no `c`, since `c = b` chooses `T b ≠ b`, and `c ≠ b`
      -- would have to choose `T c = b` with `c, b ∈ Λ`
      have h₁ : ζ b.1 = 0 := by
        rw [hb, ite_eq_right]
        rintro ⟨c, hc⟩
        by_cases hξc : ξ c
        · rw [ite_eq_left hξc] at hc
          exact hΛ c.1 c.2 b.1 b.2 hc
        · rw [ite_eq_right hξc] at hc
          obtain rfl : c = b := Subtype.ext hc
          exact hξc hξb
      simp [h₁]

/-- `c:free_zero`: a chain with free support and `(1 + T) ζ = 0` is zero. -/
theorem eq_zero_of_symmetrize_eq_zero {ζ : TensorChain n} (hζ : IsFreeChain ζ)
    (h : symmetrize ζ = 0) : ζ = 0 := by
  -- apply `l:freeness` with `Λ = ∅`
  have h' : symmetrize ζ = symmetrize (∑ b ∈ (∅ : Finset (DeletedVertices n × DeletedVertices n)),
      tensor b.1 b.2) := by
    rw [h, Finset.sum_empty, symmetrize_zero]
  obtain ⟨ξ, hξ, -⟩ := existsUnique_eq_sum_twist hζ ∅ (by simp) h'
  rw [hξ]
  have : IsEmpty ((∅ : Finset (DeletedVertices n × DeletedVertices n)) : Type) :=
    Finset.isEmpty_coe_sort.mpr rfl
  exact Fintype.sum_empty _

/-- The basis elements `U^0 ⊗ U^1` with `U ≠ ∅` satisfy the hypotheses of
`l:freeness` (`sec/freeness.tex`, paragraph before `c:free_zero`): none is
symmetric, since `U^0 = U^1` forces `U = ∅`, and no two of them are related by
transposition, since `(U^1, U^0) = (U'^0, U'^1)` forces `U = U'`. -/
lemma paritySplit_swap_ne {U U' : DeletedVertices n} (hU : U.Nonempty) :
    (paritySplit U).swap ≠ paritySplit U' := by
  intro h
  simp only [paritySplit, Prod.swap_prod_mk, Prod.mk.injEq] at h
  -- `U = U^0 ∪ U^1 = U'^1 ∪ U'^0 = U'`
  have hUU' : U = U' := by
    rw [← parityPart_zero_union_one U, ← parityPart_zero_union_one U', h.1, h.2,
      Finset.union_comm]
  subst hUU'
  -- so `U^0 = U^1`, and these are disjoint, hence empty; then `U = ∅`
  have h0 : parityPart U 0 = ∅ := by
    have hdisj := disjoint_parityPart_zero_one U
    rw [← h.2] at hdisj
    exact (Finset.disjoint_self_iff_empty _).mp hdisj
  have hempty : U = ∅ := by
    rw [← parityPart_zero_union_one U, ← h.2, h0, Finset.union_empty]
  exact hU.ne_empty hempty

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
  -- the set `Λ` of basis elements `U^0 ⊗ U^1` with `U ∈ P^n_{n-i}`
  set Λ := (Finset.powersetCard (n - i) (Finset.univ : Finset (Fin (n + 1)))).image paritySplit
    with hΛdef
  -- `Δᶜⁿ_i[n]` is the sum of the elements of `Λ`
  have hcan : canonical i n = ∑ b ∈ Λ, tensor b.1 b.2 := by
    rw [canonical, ite_eq_left hi.le, hΛdef, Finset.sum_image paritySplit_injective.injOn]
    rfl
  -- `Λ` satisfies the hypotheses of `l:freeness`, since `|U| = n - i > 0`
  have hΛ : ∀ b ∈ Λ, ∀ c ∈ Λ, (b.2, b.1) ≠ c := by
    intro b hb c hc
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨U', -, rfl⟩ := Finset.mem_image.mp hc
    have hcard : U.card = n - i := (Finset.mem_powersetCard.mp hU).2
    exact paritySplit_swap_ne (Finset.card_pos.mp (by omega))
  -- `l:freeness` gives `ξ : Λ → {0, 1}` with `ζ = ∑_{b ∈ Λ} T^{ξ(b)} b`
  obtain ⟨ξ, hξ, -⟩ := existsUnique_eq_sum_twist hζ Λ hΛ (by rw [h, hcan])
  -- extend `ξ` to all basis elements and reindex the sum by the parity split
  set ξ' : DeletedVertices n × DeletedVertices n → Bool :=
    fun b => if hb : b ∈ Λ then ξ ⟨b, hb⟩ else false with hξ'
  refine ⟨fun U => ξ' (paritySplit U), ?_⟩
  calc ζ = ∑ b : Λ, twist (ξ b) (tensor b.1.1 b.1.2) := hξ
    _ = ∑ b : Λ, twist (ξ' b.1) (tensor b.1.1 b.1.2) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp only [hξ', dite_eq_left b.2, Subtype.coe_eta]
    _ = ∑ b ∈ Λ, twist (ξ' b) (tensor b.1 b.2) :=
        Finset.sum_coe_sort Λ (fun b => twist (ξ' b) (tensor b.1 b.2))
    _ = ∑ U ∈ Finset.powersetCard (n - i) Finset.univ,
          twist (ξ' (paritySplit U)) (tensor (parityPart U 0) (parityPart U 1)) :=
        Finset.sum_image paritySplit_injective.injOn

end LeanAxiomatic
