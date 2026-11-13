import LeanAxiomatic.Bridge.Correspondence

/-!
# The axioms in coefficient form (`l:dual_axioms`)

The axioms of `s:statement` on a construction `C` are equivalent to the
coefficient-form predicates of `LeanAxiomatic/Main.lean` on `toFamily C`, and
isomorphisms of constructions are the twists `Δ'_i[n] = T^{ε_i} Δ_i[n]`.
-/

open CategoryTheory Opposite Simplicial SemiSSet

namespace LeanAxiomatic

/-- Non-zero constructions have non-zero coefficient families: the products on `X` are
determined by the family through `ofFamily_toFamily`. -/
theorem isNonzero_iff (C : CupIConstruction) : C.IsNonzero ↔ IsNonzero (toFamily C) := by
  constructor
  · -- a non-zero product has a non-zero coefficient in its formula
    rintro ⟨X, i, α, β, h⟩
    rw [cup_eq_ofFamilyCup] at h
    obtain ⟨n, hn⟩ := Function.ne_iff.mp h
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
    rw [ofFamilyCup_apply] at hx
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨i, n, fun h0 => hp (by rw [h0, Pi.zero_apply, zero_mul])⟩
  · -- a non-zero coefficient is the value of a product of basis cochains
    rintro ⟨i, n, h⟩
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    exact ⟨Δₛ[n], i, stdSimplex.basisCochain n p.1, stdSimplex.basisCochain n p.2,
      fun h0 => hp (by unfold toFamily; rw [h0]; rfl)⟩

/-! ### Coefficients as values on faces of `[n]` -/

/-- The coefficient family of a construction vanishes when a factor is the full set. -/
lemma toFamily_eq_zero_of_univ (C : CupIConstruction) (i n : ℕ) {V W : Finset (Fin (n + 1))}
    (h : V = Finset.univ ∨ W = Finset.univ) : toFamily C i n (V, W) = 0 := by
  unfold toFamily
  have h0 : stdSimplex.basisCochain n Finset.univ = 0 := dite_eq_right (fun h => h rfl)
  rcases h with rfl | rfl
  · rw [h0, map_zero]
    rfl
  · rw [h0, map_zero]
    rfl

/-- `⟨Δ_i[n]; V ⊗ W⟩ = (d_V[n]^∗ ∪_i d_W[n]^∗)([n])` for `V`, `W` not the full set, for any
proofs of the dimensions of the faces. -/
lemma toFamily_eq_cup_indicator (C : CupIConstruction) (i n : ℕ) {V W : Finset (Fin (n + 1))}
    (hV : V ≠ Finset.univ) (hW : W ≠ Finset.univ)
    (h : (Finset.univ \ V).card = n - V.card + 1) (h' : (Finset.univ \ W).card = n - W.card + 1) :
    toFamily C i n (V, W) =
      C.cup Δₛ[n] i (indicator (deletedFace (stdSimplex.top n) V h))
        (indicator (deletedFace (stdSimplex.top n) W h')) n (stdSimplex.top n) := by
  unfold toFamily stdSimplex.basisCochain
  rw [dite_eq_left hV, dite_eq_left hW]
  rfl

/-- If `(d_V[n])^∗` has a non-zero value on the face `d_{V₁} z` of a simplex `z` of `Δₛ[n]`,
then `d_{V₁} z = d_V[n]`. -/
lemma faceTerm_indicator_ne_zero {m k n : ℕ} {V : Finset (Fin (n + 1))}
    (hV : (Finset.univ \ V).card = m + 1) {z : Δₛ[n] _⦋k⦌ₛ} {V₁ : Finset (Fin (k + 1))}
    (h : faceTerm (indicator (stdSimplex.deletedFace n V hV)) z V₁ ≠ 0) :
    ∃ h₁ : (Finset.univ \ V₁).card = m + 1,
      deletedFace z V₁ h₁ = stdSimplex.deletedFace n V hV := by
  unfold faceTerm at h
  split_ifs at h with hV₁
  · by_cases hdim : k - V₁.card = m
    · subst hdim
      rw [indicator_apply] at h
      split_ifs at h with heq
      · exact ⟨card_univ_sdiff_eq V₁ hV₁, heq⟩
      · exact absurd rfl h
    · rw [indicator_hasDegree _ _ hdim] at h
      exact absurd rfl h
  · exact absurd rfl h

/-- `(d_V[n])^∗` takes the value `1` on `d_{V₁} z = d_V[n]`. -/
lemma faceTerm_indicator_of_eq {m k n : ℕ} {V : Finset (Fin (n + 1))}
    (hV : (Finset.univ \ V).card = m + 1) {z : Δₛ[n] _⦋k⦌ₛ} {V₁ : Finset (Fin (k + 1))}
    (h₁ : (Finset.univ \ V₁).card = m + 1)
    (heq : deletedFace z V₁ h₁ = stdSimplex.deletedFace n V hV) :
    faceTerm (indicator (stdSimplex.deletedFace n V hV)) z V₁ = 1 := by
  have hV₁ := ne_univ_of_card_sdiff h₁
  have hdim : k - V₁.card = m := by
    have := card_univ_sdiff_eq V₁ hV₁
    omega
  rw [faceTerm_of_ne _ _ hV₁ hdim h₁, heq, indicator_apply, ite_eq_left rfl]

/-- A face `d_{V₁} z` of a simplex `z = d_U [n]` of `Δₛ[n]` which equals `d_V [n]` forces
`U ⊆ V`. -/
lemma subset_of_deletedFace_eq {m k n : ℕ} {U : Finset (Fin (n + 1))}
    (hU : (Finset.univ \ U).card = k + 1) {V : Finset (Fin (n + 1))}
    (hV : (Finset.univ \ V).card = m + 1) {V₁ : Finset (Fin (k + 1))}
    (h₁ : (Finset.univ \ V₁).card = m + 1)
    (heq : deletedFace (stdSimplex.deletedFace n U hU) V₁ h₁ = stdSimplex.deletedFace n V hV) :
    U ⊆ V := by
  obtain ⟨V', hV', hUV', heq'⟩ := exists_subset_of_isFace_deletedFace ⟨V₁, h₁, heq⟩
  obtain rfl := stdSimplex.deletedFace_injective n hV' hV heq'
  exact hUV'

/-! ### Irreducibility -/

/-- `l:dual_axioms` (1): irreducibility is `V ∩ W = ∅` for every summand `V ⊗ W` of
every `Δ_i[n]`: the faces `y₁, y₂` of a proper face `y = d_U [n]` are `d_V [n]`, `d_W [n]`
with `U ⊆ V ∩ W`, and `(y₁^∗ ∪_i y₂^∗)([n]) = ⟨Δ_i[n]; V ⊗ W⟩`. -/
theorem isIrreducible_iff (C : CupIConstruction) :
    C.IsIrreducible ↔ IsIrreducible (toFamily C) := by
  constructor
  · -- a summand `V ⊗ W` with `k ∈ V ∩ W`: `d_V [n]`, `d_W [n]` are faces of the proper face
    -- `d_{k} [n]`
    intro h i n V W hne
    by_contra hVW
    obtain ⟨k, hkV, hkW⟩ := Finset.not_disjoint_iff.mp hVW
    have hV : V ≠ Finset.univ := fun hV => hne (toFamily_eq_zero_of_univ C i n (Or.inl hV))
    have hW : W ≠ Finset.univ := fun hW => hne (toFamily_eq_zero_of_univ C i n (Or.inr hW))
    have hk : ({k} : Finset (Fin (n + 1))) ≠ Finset.univ := by
      intro hk
      obtain ⟨v, hv⟩ : ∃ v, v ∉ V := by
        by_contra hall
        push Not at hall
        exact hV (Finset.eq_univ_iff_forall.mpr hall)
      have hvk : v ∈ ({k} : Finset (Fin (n + 1))) := hk ▸ Finset.mem_univ v
      rw [Finset.mem_singleton] at hvk
      exact hv (hvk ▸ hkV)
    have hcard : (Finset.univ \ {k}).card = n - 1 + 1 := by
      rw [card_univ_sdiff_eq _ hk, Finset.card_singleton]
    have hy : IsProperFace (stdSimplex.deletedFace n {k} hcard) (stdSimplex.top n) :=
      ⟨{k}, hcard, Finset.singleton_nonempty k, rfl⟩
    obtain ⟨U₁, h₁, e₁⟩ := exists_deletedFace_eq_of_subset (stdSimplex.top n)
      (Finset.singleton_subset_iff.mpr hkV) hcard (card_univ_sdiff_eq V hV)
    obtain ⟨U₂, h₂, e₂⟩ := exists_deletedFace_eq_of_subset (stdSimplex.top n)
      (Finset.singleton_subset_iff.mpr hkW) hcard (card_univ_sdiff_eq W hW)
    have h0 := h n _ hy _ _ ⟨U₁, h₁, e₁⟩ ⟨U₂, h₂, e₂⟩ i
    rw [← toFamily_eq_cup_indicator C i n hV hW] at h0
    exact hne h0
  · -- conversely, faces of a proper face `d_U [n]` are `d_{V₁}[n]`, `d_{V₂}[n]` with
    -- `∅ ≠ U ⊆ V₁ ∩ V₂`, so the coefficient vanishes
    intro h n m y hy m₁ y₁ m₂ y₂ h₁ h₂ i
    obtain ⟨U, hU, hUne, rfl⟩ := hy
    obtain ⟨V₁, hV₁, hUV₁, rfl⟩ := exists_subset_of_isFace_deletedFace h₁
    obtain ⟨V₂, hV₂, hUV₂, rfl⟩ := exists_subset_of_isFace_deletedFace h₂
    have hne₁ := ne_univ_of_card_sdiff hV₁
    have hne₂ := ne_univ_of_card_sdiff hV₂
    obtain rfl : m₁ = n - V₁.card := by
      have := card_univ_sdiff_eq V₁ hne₁
      omega
    obtain rfl : m₂ = n - V₂.card := by
      have := card_univ_sdiff_eq V₂ hne₂
      omega
    rw [← toFamily_eq_cup_indicator C i n hne₁ hne₂ hV₁ hV₂]
    by_contra hne
    obtain ⟨u, hu⟩ := hUne
    exact Finset.disjoint_left.mp (h i n V₁ V₂ hne) (hUV₁ hu) (hUV₂ hu)

/-! ### Freeness -/

/-- `l:dual_axioms` (2), one direction: a construction whose coefficient family is free is
free. For `x = d_V [n]`, `x' = d_W [n]`, the cochains `x^∗ ∪_i x'^∗` and `x'^∗ ∪_i x^∗` take, on
a simplex `z = d_U [n]` of `Δₛ[n]`, the values `⟨Δ_i[k]; V' ⊗ W'⟩` and `⟨Δ_i[k]; W' ⊗ V'⟩` for
the unique faces `d_{V'} z = x`, `d_{W'} z = x'` (or `0`); if these are equal they vanish by
freeness, since `|x| ≠ i` or `|x'| ≠ i` forces `k ≠ i`. -/
theorem isFree_of_isFree_toFamily (C : CupIConstruction) (h : IsFree (toFamily C)) :
    C.IsFree := by
  intro n i m x m' x' hmi hcup
  rw [cup_eq_ofFamilyCup] at hcup ⊢
  funext k z
  obtain ⟨U, hU, rfl⟩ := stdSimplex.exists_eq_deletedFace z
  have hc := congrFun (congrFun hcup k) (stdSimplex.deletedFace n U hU)
  rw [ofFamilyCup_apply, ofFamilyCup_apply] at hc
  rw [ofFamilyCup_apply]
  simp only [Pi.zero_apply]
  -- at most one `V₁` has `d_{V₁} z = y`, for any simplex `y` of `Δₛ[n]`
  have huniq : ∀ {d : ℕ} (y : Δₛ[n] _⦋d⦌ₛ) (V₁ V₂ : Finset (Fin (k + 1))),
      faceTerm (indicator y) (stdSimplex.deletedFace n U hU) V₁ ≠ 0 →
        faceTerm (indicator y) (stdSimplex.deletedFace n U hU) V₂ ≠ 0 → V₁ = V₂ := by
    intro d y V₁ V₂ h₁ h₂
    obtain ⟨Y, hY, rfl⟩ := stdSimplex.exists_eq_deletedFace y
    obtain ⟨c₁, e₁⟩ := faceTerm_indicator_ne_zero _ h₁
    obtain ⟨c₂, e₂⟩ := faceTerm_indicator_ne_zero _ h₂
    exact stdSimplex.deletedFace_deletedFace_injective U hU c₁ c₂ (e₁.trans e₂.symm)
  -- from now on only the values on faces matter: make the simplices opaque
  generalize hz : stdSimplex.deletedFace n U hU = z at hc huniq ⊢
  by_cases hex : (∃ V₁, faceTerm (indicator x) z V₁ ≠ 0) ∧
      (∃ W₁, faceTerm (indicator x') z W₁ ≠ 0)
  · obtain ⟨⟨V₁, hV₁⟩, ⟨W₁, hW₁⟩⟩ := hex
    -- the two sums collapse to the terms of `(V₁, W₁)` and `(W₁, V₁)`
    have hL : ∀ c : TensorChain k, ∑ p, c p * (faceTerm (indicator x) z p.1 *
        faceTerm (indicator x') z p.2) = c (V₁, W₁) * (faceTerm (indicator x) z V₁ *
          faceTerm (indicator x') z W₁) := by
      intro c
      refine Finset.sum_eq_single (V₁, W₁) (fun p _ hp => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      by_contra hne
      have hp1 := huniq x _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul hne)) hV₁
      have hp2 := huniq x' _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul hne)) hW₁
      exact hp (Prod.ext hp1 hp2)
    have hR : ∀ c : TensorChain k, ∑ p, c p * (faceTerm (indicator x') z p.1 *
        faceTerm (indicator x) z p.2) = c (W₁, V₁) * (faceTerm (indicator x') z W₁ *
          faceTerm (indicator x) z V₁) := by
      intro c
      refine Finset.sum_eq_single (W₁, V₁) (fun p _ hp => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      by_contra hne
      have hp1 := huniq x' _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul hne)) hW₁
      have hp2 := huniq x _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul hne)) hV₁
      exact hp (Prod.ext hp1 hp2)
    rw [hL, hR] at hc
    rw [hL]
    -- both values on the faces are `1`, so `⟨Δ_i[k]; V₁ ⊗ W₁⟩ = ⟨Δ_i[k]; W₁ ⊗ V₁⟩`
    rw [show faceTerm (indicator x) z V₁ = 1 from Fin.eq_one_of_ne_zero _ hV₁,
      show faceTerm (indicator x') z W₁ = 1 from Fin.eq_one_of_ne_zero _ hW₁] at hc ⊢
    simp only [mul_one] at hc ⊢
    by_contra hne
    -- `|x| ≠ i` or `|x'| ≠ i` forces `k ≠ i`
    have hik : i ≠ k := by
      intro hik
      have hdeg := (isCupIConstruction_toFamily C).graded i k V₁ W₁ hne
      obtain ⟨c₁, d₁⟩ := faceTerm_ne_zero (indicator_hasDegree x) hV₁
      obtain ⟨c₂, d₂⟩ := faceTerm_ne_zero (indicator_hasDegree x') hW₁
      rcases hmi with hmi | hmi <;> omega
    exact hne (hc.trans (h i k hik V₁ W₁ hne))
  · -- some factor vanishes in every term
    push Not at hex
    refine Finset.sum_eq_zero (fun p _ => ?_)
    by_cases h1 : faceTerm (indicator x) z p.1 = 0
    · rw [h1, zero_mul, mul_zero]
    · rw [hex ⟨p.1, h1⟩ p.2, mul_zero, mul_zero]

/-- `l:dual_axioms` (2), the other direction, for irreducible constructions: if `C` is free
and irreducible then its coefficient family is free. For a summand `V ⊗ W` of `Δ_i[n]` with
`i ≠ n`, irreducibility gives `V ∩ W = ∅`, so `[n]` is the only simplex of `Δₛ[n]` having both
`d_V [n]` and `d_W [n]` as faces; hence `d_V[n]^∗ ∪_i d_W[n]^∗ = ⟨Δ_i[n]; V ⊗ W⟩ [n]^∗` and
`d_W[n]^∗ ∪_i d_V[n]^∗ = ⟨Δ_i[n]; W ⊗ V⟩ [n]^∗`, and freeness forbids both coefficients
being `1`. (Without irreducibility the two cochains could differ on a lower face while
both coefficients are `1`; the paper's `l:dual_axioms` does not discuss this case.) -/
theorem isFree_toFamily_of_isFree (C : CupIConstruction) (hirr : C.IsIrreducible)
    (hfree : C.IsFree) : IsFree (toFamily C) := by
  intro i n hin V W hVW
  by_contra hWV
  have hirr' := (isIrreducible_iff C).mp hirr
  have hV : V ≠ Finset.univ := fun hV => hVW (toFamily_eq_zero_of_univ C i n (Or.inl hV))
  have hW : W ≠ Finset.univ := fun hW => hVW (toFamily_eq_zero_of_univ C i n (Or.inr hW))
  have hdisj : Disjoint V W := hirr' i n V W hVW
  -- for disjoint `V`, `W`, the product of `d_V[n]^∗` and `d_W[n]^∗` is a multiple of `[n]^∗`
  have key : ∀ (V W : Finset (Fin (n + 1))) (hV : V ≠ Finset.univ) (hW : W ≠ Finset.univ),
      Disjoint V W →
      C.cup Δₛ[n] i (indicator (stdSimplex.deletedFace n V (card_univ_sdiff_eq V hV)))
        (indicator (stdSimplex.deletedFace n W (card_univ_sdiff_eq W hW))) =
        toFamily C i n (V, W) • indicator (stdSimplex.top n) := by
    intro V W hV hW hd
    rw [cup_eq_ofFamilyCup]
    funext k z
    obtain ⟨U, hU, rfl⟩ := stdSimplex.exists_eq_deletedFace z
    rw [ofFamilyCup_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hUe : U = ∅
    · -- at `z = [n]` the sum collapses to `⟨Δ_i[n]; V ⊗ W⟩`
      subst hUe
      obtain rfl : n = k := by
        rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin] at hU
        omega
      have htop : stdSimplex.deletedFace n ∅ hU = stdSimplex.top n :=
        deletedFace_empty (stdSimplex.top n) hU
      rw [htop, indicator_apply, ite_eq_left rfl, mul_one]
      have hsum := sum_mul_faceTerm_basisCochain (toFamily C i n) hV hW
      unfold stdSimplex.basisCochain at hsum
      rw [dite_eq_left hV, dite_eq_left hW] at hsum
      exact hsum
    · -- a simplex `z ≠ [n]` does not have both `d_V [n]` and `d_W [n]` as faces
      have hz : indicator (stdSimplex.top n) k (stdSimplex.deletedFace n U hU) = 0 := by
        by_cases hk : k = n
        · subst hk
          rw [indicator_apply, ite_eq_right]
          intro heq
          have hempty : (Finset.univ \ (∅ : Finset (Fin (k + 1)))).card = k + 1 := by simp
          have : stdSimplex.deletedFace k U hU = stdSimplex.deletedFace k ∅ hempty := by
            rw [heq]
            exact (deletedFace_empty _ _).symm
          exact hUe (stdSimplex.deletedFace_injective k hU hempty this)
        · rw [indicator_hasDegree _ _ hk]
          rfl
      rw [hz, mul_zero]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      by_contra hne
      obtain ⟨h₁, e₁⟩ :=
        faceTerm_indicator_ne_zero _ (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
      obtain ⟨h₂, e₂⟩ :=
        faceTerm_indicator_ne_zero _ (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
      have hUV := subset_of_deletedFace_eq hU _ h₁ e₁
      have hUW := subset_of_deletedFace_eq hU _ h₂ e₂
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
      exact Finset.disjoint_left.mp hd (hUV hu) (hUW hu)
  have hVW1 := key V W hV hW hdisj
  have hWV1 := key W V hW hV hdisj.symm
  -- both coefficients are `1`, so the two cochains are equal, and freeness makes them `0`
  rw [show toFamily C i n (V, W) = 1 from Fin.eq_one_of_ne_zero _ hVW] at hVW1
  rw [show toFamily C i n (W, V) = 1 from Fin.eq_one_of_ne_zero _ hWV] at hWV1
  have hdeg := (isCupIConstruction_toFamily C).graded i n V W hVW
  have hVn := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV)
  have hWn := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hW)
  rw [Finset.card_univ, Fintype.card_fin] at hVn hWn
  have hmi : n - V.card ≠ i ∨ n - W.card ≠ i := by omega
  have h0 := hfree n i _ _ hmi (hVW1.trans hWV1.symm)
  rw [hVW1] at h0
  have h1 := congrFun (congrFun h0 n) (stdSimplex.top n)
  rw [Pi.smul_apply, Pi.smul_apply, indicator_apply, ite_eq_left rfl, smul_eq_mul, mul_one,
    Pi.zero_apply, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Isomorphisms of constructions are the twists of coefficient families by an
`ε : ℕ → {0, 1}` independent of `n`. -/
theorem isIsomorphic_iff (C C' : CupIConstruction) :
    C.IsIsomorphic C' ↔ ∃ ε : ℕ → Bool, ∀ i n, toFamily C' i n = twist (ε i) (toFamily C i n) := by
  constructor
  · -- exchanging the arguments of `∪_i` transposes the coefficients
    rintro ⟨ε, hε⟩
    refine ⟨ε, fun i n => ?_⟩
    funext ⟨V, W⟩
    unfold toFamily
    rw [hε]
    cases ε i <;> rfl
  · -- conversely, through the formula for the products in terms of the coefficients
    rintro ⟨ε, hε⟩
    refine ⟨ε, fun X i α β => ?_⟩
    have hfam : toFamily C' = fun i n => twist (ε i) (toFamily C i n) := funext₂ hε
    rw [cup_eq_ofFamilyCup C', cup_eq_ofFamilyCup C, hfam]
    funext n x
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ite_false, ofFamilyCup_apply, twist_false]
    · simp only [h, ite_true, ofFamilyCup_apply, twist_true]
      -- the transposed family pairs with `β ⊗ α`
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => ?_)
      change toFamily C i n (p.2, p.1) * (faceTerm α x p.1 * faceTerm β x p.2) =
        toFamily C i n (p.2, p.1) * (faceTerm β x p.2 * faceTerm α x p.1)
      rw [mul_comm (faceTerm α x p.1)]

/-- Exchanging the arguments of `∪_i` preserves the vanishing on degenerate simplices, so
isomorphic constructions are simplicial together. -/
theorem CupIConstruction.IsIsomorphic.isSimplicial {C C' : CupIConstruction}
    (h : C.IsIsomorphic C') (hC : C.IsSimplicial) : C'.IsSimplicial := by
  obtain ⟨ε, hε⟩ := h
  intro X i α β hα hβ
  rw [hε]
  split_ifs
  · exact hC X i β α hβ hα
  · exact hC X i α β hα hβ

end LeanAxiomatic
