module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kapur, Paliath Narendran, "Existence
   and Construction of a Gr\"obner Basis for a Polynomial Ideal", arXiv:2306.09602,
   https://arxiv.org/abs/2306.09602v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09602.Specializations

/-!
# Zacharias–Trinks–Schaller Specialization, PID Counterexample, and Non-Vacuity Witnesses

Completes Section 7 ("Instances of the Algorithm over Various Structures") of Kapur and Narendran
(`arXiv:2306.09602`, lines 209 and 212–214):

- **Multi-element PID pairwise counterexample** (`multiElementIntReductionSystem`,
  `counterexample_pid_pairwise_multiElement`): valid `ReductionSystem ℤ` with multi-element rules
  and `B = {6x, 10x, 15x} ⊆ ℤ[x]` where all pairwise G- and M-polynomials reduce to `0` yet
  `x ∈ (B)` is in normal form.
- **Zacharias–Trinks–Schaller M-polynomial specialization** (`idealMembershipReductionSystem`,
  `identityWeakGroebnerOracle`, `gPoly_redStar_zero_of_mPoly_redStar_zero`,
  `zacharias_trinks_schaller_weakPolyGroebnerBasis`): over any commutative ring `R` where ideal
  membership is reducible, M-polynomials alone certify a weak Gröbner basis.
- **Concrete non-vacuity witnesses** over `ℤ[x, y]`, `ℚ[z][x, y]`, and `ℚ[x, y]`.
-/

public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

private lemma monomial_ht_hc {σ R : Type*} [CommRing R] (m : MonomialOrder σ)
    {e : σ →₀ ℕ} {c : R} (hc0 : c ≠ 0) :
    monomial e c ≠ 0 ∧ ht m (monomial e c) = e ∧ hc m (monomial e c) = c := by
  classical
  have h0 : monomial e c ≠ 0 := MvPolynomial.monomial_eq_zero.not.2 hc0
  have hht : ht m (monomial e c) = e := by
    change m.degree _ = _; rw [m.degree_monomial, ite_eq_right hc0]
  exact ⟨h0, hht, by rw [← coeff_ht m, hht, MvPolynomial.coeff_monomial, ite_eq_left rfl]⟩

private lemma pairMPoly_monomial_eq_zero {σ R : Type*} [CommRing R] [GCDMonoid R]
    (m : MonomialOrder σ) {e₁ e₂ : σ →₀ ℕ} {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    pairMPoly m (monomial e₁ c₁) (monomial e₂ c₂) = 0 := by
  obtain ⟨_, hht₁, hhc₁⟩ := monomial_ht_hc m hc₁
  obtain ⟨_, hht₂, hhc₂⟩ := monomial_ht_hc m hc₂
  have hpair_def : pairMPoly m (monomial e₁ c₁) (monomial e₂ c₂) =
      monomial ((ht m (monomial e₁ c₁) ⊔ ht m (monomial e₂ c₂)) - ht m (monomial e₁ c₁))
        (Classical.choose (dvd_lcm_left (hc m (monomial e₁ c₁)) (hc m (monomial e₂ c₂)))) *
          monomial e₁ c₁ -
      monomial ((ht m (monomial e₁ c₁) ⊔ ht m (monomial e₂ c₂)) - ht m (monomial e₂ c₂))
        (Classical.choose (dvd_lcm_right (hc m (monomial e₁ c₁)) (hc m (monomial e₂ c₂)))) *
          monomial e₂ c₂ := rfl
  have hk₁ := (Classical.choose_spec (dvd_lcm_left (hc m (monomial e₁ c₁))
    (hc m (monomial e₂ c₂)))).symm
  have hk₂ := (Classical.choose_spec (dvd_lcm_right (hc m (monomial e₁ c₁))
    (hc m (monomial e₂ c₂)))).symm
  have hL : Classical.choose (dvd_lcm_left (hc m (monomial e₁ c₁)) (hc m (monomial e₂ c₂))) *
      c₁ = GCDMonoid.lcm (hc m (monomial e₁ c₁)) (hc m (monomial e₂ c₂)) :=
    (mul_comm _ c₁).trans ((congrArg (· * _) hhc₁.symm).trans hk₁)
  have hR : Classical.choose (dvd_lcm_right (hc m (monomial e₁ c₁)) (hc m (monomial e₂ c₂))) *
      c₂ = GCDMonoid.lcm (hc m (monomial e₁ c₁)) (hc m (monomial e₂ c₂)) :=
    (mul_comm _ c₂).trans ((congrArg (· * _) hhc₂.symm).trans hk₂)
  rw [hpair_def, hht₁, hht₂, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    tsub_add_cancel_of_le le_sup_left, tsub_add_cancel_of_le le_sup_right, hL, hR, sub_self]

section PIDPairwiseCounterexample

private lemma mem_span_of_multiElementInt {S : Finset ℤ} {a d : ℤ}
    (h : (S, a, d) ∈
      {x : Finset ℤ × ℤ × ℤ | x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧
        ((∃ b ∈ x.1, b ∣ x.2.1) ∨ (2 ≤ x.2.1.natAbs ∧ x.2.1 ∈ Ideal.span (x.1 : Set ℤ)))}) :
    a ∈ Ideal.span (S : Set ℤ) := by
  rcases h with ⟨_, _, _, ⟨b, hbS, k, rfl⟩ | ⟨_, haS⟩⟩
  · rw [mul_comm]; exact Ideal.mul_mem_left _ k (Ideal.subset_span hbS)
  · exact haS

/-- Multi-element reduction system on `ℤ` (Section 7, line 209; Formalization Note #2):
a nonzero integer `a` reduces to `0` using `S` whenever either some `b ∈ S` divides `a`, or
`|a| ≥ 2` and `a ∈ (S)`. -/
@[expose] def multiElementIntReductionSystem : ReductionSystem ℤ where
  redRel := {x | x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧
    ((∃ b ∈ x.1, b ∣ x.2.1) ∨ (2 ≤ x.2.1.natAbs ∧ x.2.1 ∈ Ideal.span (x.1 : Set ℤ)))}
  nonempty_of_redRel h := h.1
  sub_mem_span_of_redRel h := by
    have hmem := mem_span_of_multiElementInt h
    rcases h with ⟨_, _, rfl, _⟩; simpa using hmem
  redRel_zero_of_dvd {S a b} ha hbS hdvd := ⟨⟨b, hbS⟩, ha, rfl, .inl ⟨b, hbS, hdvd⟩⟩
  redRel_mono hSS' h := by
    rcases h with ⟨hne, ha0, hc0, ⟨b, hb, hdvd⟩ | ⟨h2, haS⟩⟩
    · exact ⟨hne.mono hSS', ha0, hc0, .inl ⟨b, hSS' hb, hdvd⟩⟩
    · exact ⟨hne.mono hSS', ha0, hc0, .inr ⟨h2, Ideal.span_mono hSS' haS⟩⟩
  not_redRel_zero _ _ h := h.2.1 rfl
  wf_red := ⟨fun a ↦ ⟨a, by
    rintro c ⟨_, _, _, hc0, _⟩; subst hc0
    exact ⟨0, by rintro _ ⟨_, _, h0, _, _⟩; exact False.elim (h0 rfl)⟩⟩⟩
  red_trans {S T a d} h hST := by
    have haS := mem_span_of_multiElementInt h
    have ha0 : a ≠ 0 := h.2.1; have hd0 : d = 0 := h.2.2.1; subst hd0
    have hdisj := h.2.2.2
    have hS_nz : ∃ b₀ ∈ S, b₀ ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Ideal.span_eq_bot.2 hall] at haS; exact ha0 haS
    obtain ⟨b₀, hb₀S, hb₀0⟩ := hS_nz
    obtain ⟨_, hb₀T⟩ := hST b₀ hb₀S hb₀0
    have hTne : T.Nonempty := hb₀T.1
    have hspan_le : Ideal.span (S : Set ℤ) ≤ Ideal.span (T : Set ℤ) := Ideal.span_le.2 fun b hb ↦ by
      rcases eq_or_ne b 0 with rfl | hb0
      · exact Ideal.zero_mem _
      · obtain ⟨_, hbT⟩ := hST b hb hb0; exact mem_span_of_multiElementInt hbT
    by_cases ha2 : 2 ≤ a.natAbs
    · exact ⟨0, hTne, ha0, rfl, .inr ⟨ha2, hspan_le haS⟩⟩
    · have ha1 : a.natAbs = 1 := by have := Int.natAbs_pos.2 ha0; omega
      rcases hdisj with ⟨b, hbS, hb_dvd⟩ | ⟨ha2', _⟩
      · have hb0 : b ≠ 0 := fun hb0 ↦ ha0 (by simpa [hb0] using hb_dvd)
        have hb1 : b.natAbs = 1 :=
          Nat.eq_one_of_dvd_one (ha1 ▸ Int.natAbs_dvd_natAbs.2 hb_dvd)
        obtain ⟨_, hbT⟩ := hST b hbS hb0
        rcases hbT.2.2.2 with ⟨t, htT, ht_dvd⟩ | ⟨hb2, _⟩
        · exact ⟨0, hTne, ha0, rfl, .inl ⟨t, htT, ht_dvd.trans hb_dvd⟩⟩
        · change 2 ≤ b.natAbs at hb2; omega
      · change 2 ≤ a.natAbs at ha2'; omega

/-- Unfolding lemma for `multiElementIntReductionSystem`. -/
lemma multiElementIntReductionSystem_def :
    multiElementIntReductionSystem.redRel =
      {x : Finset ℤ × ℤ × ℤ | x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧
        ((∃ b ∈ x.1, b ∣ x.2.1) ∨
          (2 ≤ x.2.1.natAbs ∧ x.2.1 ∈ Ideal.span (x.1 : Set ℤ)))} := rfl

private lemma gcd_pair_ge_two_6_10_15 {a b : ℤ}
    (ha : a = 6 ∨ a = 10 ∨ a = 15) (hb : b = 6 ∨ b = 10 ∨ b = 15) :
    2 ≤ (GCDMonoid.gcd a b).natAbs := by
  have hne0 (d : ℤ) (hd : 2 ≤ d) (hdx : d ∣ GCDMonoid.gcd a b) :
      2 ≤ (GCDMonoid.gcd a b).natAbs := by
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl | rfl <;> omega
    have hg0 : GCDMonoid.gcd a b ≠ 0 := fun h ↦ ha0 (zero_dvd_iff.1 (h ▸ gcd_dvd_left a b))
    exact (by omega : 2 ≤ d.natAbs).trans
      (Nat.le_of_dvd (Int.natAbs_pos.2 hg0) (Int.natAbs_dvd_natAbs.2 hdx))
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
    | exact hne0 2 (by omega) (dvd_gcd (by decide) (by decide))
    | exact hne0 3 (by omega) (dvd_gcd (by decide) (by decide))
    | exact hne0 5 (by omega) (dvd_gcd (by decide) (by decide))

/-- Counterexample showing that over `ℤ` equipped with `multiElementIntReductionSystem`,
pairwise critical-pair reduction of `B = {6x, 10x, 15x}` does not imply a weak Gröbner basis
or reduction of 3-element G-polynomials (Section 7, line 209; Formalization Note #2). -/
theorem counterexample_pid_pairwise_multiElement :
    let m : MonomialOrder Unit := MonomialOrder.lex
    let sys := multiElementIntReductionSystem
    let B : Set (MvPolynomial Unit ℤ) :=
      {(6 : ℤ) • MvPolynomial.X (), (10 : ℤ) • MvPolynomial.X (), (15 : ℤ) • MvPolynomial.X ()}
    HasPairGPolyRedStarZero m sys B ∧
      (∀ q : MvPolynomial Unit ℤ, IsPairMPoly m B q → PolyRedStar m sys B q 0) ∧
      (MvPolynomial.X () : MvPolynomial Unit ℤ) ∈ Ideal.span B ∧
      IsPolyNormalForm m sys B (MvPolynomial.X ()) ∧
      ¬ IsWeakPolyGroebnerBasis m sys B (Ideal.span B) ∧
      ∃ q : MvPolynomial Unit ℤ, IsGPoly m (pidGcdOracle sys) B q ∧ ¬ PolyRedStar m sys B q 0 := by
  intro m sys B
  have hsmul (c : ℤ) : c • (MvPolynomial.X () : MvPolynomial Unit ℤ) =
      monomial (Finsupp.single () 1) c := by
    rw [MvPolynomial.X, smul_monomial, smul_eq_mul, mul_one]
  have h6 := monomial_ht_hc m (e := Finsupp.single () 1) (c := (6 : ℤ)) (by decide)
  have h10 := monomial_ht_hc m (e := Finsupp.single () 1) (c := (10 : ℤ)) (by decide)
  have h15 := monomial_ht_hc m (e := Finsupp.single () 1) (c := (15 : ℤ)) (by decide)
  rw [← hsmul 6] at h6; rw [← hsmul 10] at h10; rw [← hsmul 15] at h15
  have hB_props : ∀ p ∈ B, p ≠ 0 ∧ ht m p = Finsupp.single () 1 ∧
      (hc m p = 6 ∨ hc m p = 10 ∨ hc m p = 15) := by
    rintro p (rfl | rfl | rfl)
    · exact ⟨h6.1, h6.2.1, .inl h6.2.2⟩
    · exact ⟨h10.1, h10.2.1, .inr (.inl h10.2.2)⟩
    · exact ⟨h15.1, h15.2.1, .inr (.inr h15.2.2)⟩
  have hB_eq : ∀ p ∈ B, p = monomial (Finsupp.single () 1) (hc m p) := by
    rintro p (rfl | rfl | rfl) <;> [rw [h6.2.2, hsmul]; rw [h10.2.2, hsmul]; rw [h15.2.2, hsmul]]
  let F₀ : Finset (MvPolynomial Unit ℤ) :=
    {(6 : ℤ) • MvPolynomial.X (), (10 : ℤ) • MvPolynomial.X (), (15 : ℤ) • MvPolynomial.X ()}
  have hF₀B : (F₀ : Set (MvPolynomial Unit ℤ)) ⊆ B := by simp [F₀, B]
  have hF₀nz : ∀ p ∈ F₀, p ≠ 0 := fun p hp ↦ (hB_props p (hF₀B hp)).1
  have h6_10 : (6 : ℤ) • (MvPolynomial.X () : MvPolynomial Unit ℤ) ≠
      (10 : ℤ) • MvPolynomial.X () := fun h ↦ by
    have := congrArg (hc m) h; rw [h6.2.2, h10.2.2] at this; omega
  have h6_15 : (6 : ℤ) • (MvPolynomial.X () : MvPolynomial Unit ℤ) ≠
      (15 : ℤ) • MvPolynomial.X () := fun h ↦ by
    have := congrArg (hc m) h; rw [h6.2.2, h15.2.2] at this; omega
  have h10_15 : (10 : ℤ) • (MvPolynomial.X () : MvPolynomial Unit ℤ) ≠
      (15 : ℤ) • MvPolynomial.X () := fun h ↦ by
    have := congrArg (hc m) h; rw [h10.2.2, h15.2.2] at this; omega
  let c₀ : MvPolynomial Unit ℤ → ℤ := fun p ↦
    if p = (6 : ℤ) • MvPolynomial.X () then 1
    else if p = (10 : ℤ) • MvPolynomial.X () then 1 else -1
  have hc₀_sum : ∑ p ∈ F₀, c₀ p * hc m p = 1 := by
    simp only [F₀, Finset.sum_insert (Finset.mem_insert.not.2 (not_or.2 ⟨h6_10,
      Finset.mem_singleton.not.2 h6_15⟩)), Finset.sum_insert (Finset.mem_singleton.not.2 h10_15),
      Finset.sum_singleton, c₀, ↓reduceIte, h6_10.symm, h6_15.symm, h10_15.symm, h6.2.2, h10.2.2,
      h15.2.2]
    norm_num
  have hc₀_poly : ∑ p ∈ F₀, monomial (0 : Unit →₀ ℕ) (c₀ p) * p = MvPolynomial.X () := by
    simp only [F₀, Finset.sum_insert (Finset.mem_insert.not.2 (not_or.2 ⟨h6_10,
      Finset.mem_singleton.not.2 h6_15⟩)), Finset.sum_insert (Finset.mem_singleton.not.2 h10_15),
      Finset.sum_singleton, c₀, ↓reduceIte, h6_10.symm, h6_15.symm, h10_15.symm,
      MvPolynomial.monomial_zero', map_neg, map_one, one_mul, neg_mul]
    rw [← neg_smul, ← add_smul, ← add_smul]; norm_num
  have hx_mem : (MvPolynomial.X () : MvPolynomial Unit ℤ) ∈ Ideal.span B :=
    hc₀_poly ▸ Ideal.sum_mem _ fun p hp ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hF₀B hp))
  have hx_nf : IsPolyNormalForm m sys B (MvPolynomial.X ()) := by
    classical
    rintro q ⟨F, hFB, _, _, t, htsupp, _, d, _, hred, _, _⟩
    rw [MvPolynomial.support_X, Finset.mem_singleton] at htsupp
    rw [htsupp, MvPolynomial.coeff_X, ite_eq_left rfl] at hred
    rcases hred.2.2.2 with ⟨b, hbimg, k, hk⟩ | ⟨h2, _⟩
    · obtain ⟨f, hfF, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq ℤ) (hc m) F b).1 hbimg
      change (1 : ℤ) = hc m f * k at hk
      rcases (hB_props f (hFB hfF)).2.2 with hc6 | hc10 | hc15 <;>
        [rw [hc6] at hk; rw [hc10] at hk; rw [hc15] at hk] <;> omega
    · change 2 ≤ (1 : ℤ).natAbs at h2; omega
  have hx_not_red : ¬ PolyRedStar m sys B (MvPolynomial.X ()) 0 := fun hred ↦
    (Relation.ReflTransGen.cases_head hred).elim (MvPolynomial.X_ne_zero ())
      fun ⟨q, hstep, _⟩ ↦ hx_nf q hstep
  refine ⟨?_, ?_, hx_mem, hx_nf, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hp₁0 _
    obtain ⟨_, ht₁, hc₁⟩ := hB_props p₁ hp₁; obtain ⟨_, ht₂, hc₂⟩ := hB_props p₂ hp₂
    let g : ℤ := GCDMonoid.gcd (hc m p₁) (hc m p₂)
    have hg0 : g ≠ 0 := fun h ↦ (hc_ne_zero_iff m).2 hp₁0 (zero_dvd_iff.1 (h ▸ gcd_dvd_left _ _))
    have hg_span : g ∈ Ideal.span ({hc m p₁, hc m p₂} : Set ℤ) := by
      let d₀ := Submodule.IsPrincipal.generator (Ideal.span ({hc m p₁, hc m p₂} : Set ℤ))
      have hd₀ : Ideal.span {d₀} = Ideal.span ({hc m p₁, hc m p₂} : Set ℤ) :=
        Ideal.span_singleton_generator _
      exact hd₀ ▸ Ideal.mem_span_singleton.2 (dvd_gcd
        (Ideal.mem_span_singleton.1 (hd₀ ▸ Ideal.subset_span (by simp)))
        (Ideal.mem_span_singleton.1 (hd₀ ▸ Ideal.subset_span (by simp))))
    obtain ⟨u₁, u₂, hu⟩ := Ideal.mem_span_pair.1 hg_span
    refine ⟨u₁, u₂, hu.symm, ?_⟩
    have hq_eq : monomial ((ht m p₁ ⊔ ht m p₂) - ht m p₁) u₁ * p₁ +
        monomial ((ht m p₁ ⊔ ht m p₂) - ht m p₂) u₂ * p₂ = monomial (Finsupp.single () 1) g := by
      rw [ht₁, ht₂, sup_idem, tsub_self]
      have h1 : monomial (0 : Unit →₀ ℕ) u₁ * p₁ =
          monomial (Finsupp.single () 1) (u₁ * hc m p₁) := by
        conv_lhs => rw [hB_eq p₁ hp₁, MvPolynomial.monomial_mul_monomial, zero_add]
      have h2 : monomial (0 : Unit →₀ ℕ) u₂ * p₂ =
          monomial (Finsupp.single () 1) (u₂ * hc m p₂) := by
        conv_lhs => rw [hB_eq p₂ hp₂, MvPolynomial.monomial_mul_monomial, zero_add]
      rw [h1, h2, ← map_add, hu]
    rw [hq_eq]
    classical
    refine .single ⟨F₀, hF₀B, ⟨_, Finset.mem_insert_self _ _⟩, hF₀nz, Finsupp.single () 1,
      MvPolynomial.mem_support_iff.2 (by simp [hg0]), fun f hf ↦ by rw [(hB_props f (hF₀B hf)).2.1],
      0, fun f ↦ g * c₀ f.1, ?_, ?_, ?_⟩
    · refine ⟨⟨6, (@Finset.mem_image _ _ (Classical.decEq ℤ) (hc m) F₀ 6).2
          ⟨_, Finset.mem_insert_self _ _, h6.2.2⟩⟩, by simpa using hg0, rfl, .inr ⟨?_, ?_⟩⟩
      · simpa using gcd_pair_ge_two_6_10_15 hc₁ hc₂
      · rw [@Finset.coe_image _ _ (Classical.decEq ℤ), MvPolynomial.coeff_monomial,
          ite_eq_left rfl, ← mul_one g, ← hc₀_sum]
        exact Ideal.mul_mem_left _ g (Ideal.sum_mem _ fun p hp ↦ Ideal.mul_mem_left _ (c₀ p)
          (Ideal.subset_span ⟨p, hp, rfl⟩))
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, add_zero]
      dsimp only; rw [Finset.sum_coe_sort F₀ (fun p ↦ (g * c₀ p) * hc m p)]
      simp_rw [mul_assoc, ← Finset.mul_sum, hc₀_sum, mul_one]
    · have hsum_g : (∑ f : F₀, monomial (Finsupp.single () 1 - ht m f.1) (g * c₀ f.1) * f.1) =
          monomial (Finsupp.single () 1) g := by
        have hstep : ∀ f ∈ F₀, monomial (Finsupp.single () 1 - ht m f) (g * c₀ f) * f =
            monomial 0 g * (monomial 0 (c₀ f) * f) := fun f hf ↦ by
          rw [(hB_props f (hF₀B hf)).2.1, tsub_self, ← mul_assoc,
            MvPolynomial.monomial_mul_monomial, zero_add]
        rw [Finset.sum_coe_sort F₀ (fun p ↦ monomial (Finsupp.single () 1 - ht m p) (g * c₀ p) * p),
          Finset.sum_congr rfl hstep, ← Finset.mul_sum, hc₀_poly, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
      rw [hsum_g, sub_self]
  · rintro q ⟨p₁, hp₁, p₂, hp₂, _, _, rfl⟩
    have hnz (p : MvPolynomial Unit ℤ) (hp : p ∈ B) : hc m p ≠ 0 :=
      (hc_ne_zero_iff m).2 (hB_props p hp).1
    have hpair0 : pairMPoly m p₁ p₂ = 0 := by
      conv_lhs => arg 2; rw [hB_eq p₁ hp₁]
      conv_lhs => arg 3; rw [hB_eq p₂ hp₂]
      exact pairMPoly_monomial_eq_zero m (hnz p₁ hp₁) (hnz p₂ hp₂)
    rw [hpair0]
  · exact fun hweak ↦ hx_not_red (hweak.2.2 _ hx_mem)
  · have hlcm_eq : lcmTerm m F₀ = Finsupp.single () 1 := le_antisymm
      (Finset.sup_le fun p hp ↦ by rw [(hB_props p (hF₀B hp)).2.1])
      ((hB_props _ (Set.mem_insert _ _)).2.1 ▸ ht_le_lcmTerm m (Finset.mem_insert_self _ _))
    have hcof : ∀ p ∈ F₀, cofactorTerm m F₀ p = 0 := fun p hp ↦ add_right_cancel (b := ht m p) <| by
      rw [cofactorTerm_add_ht m hp, hlcm_eq, (hB_props p (hF₀B hp)).2.1, zero_add]
    have hgcd1 : (@Finset.image _ _ (Classical.decEq ℤ) (hc m) F₀).gcd id = 1 := by
      let img := @Finset.image _ _ (Classical.decEq ℤ) (hc m) F₀
      have hdvd1 : img.gcd id ∣ (1 : ℤ) := hc₀_sum ▸ Finset.dvd_sum fun p hp ↦
        dvd_mul_of_dvd_right (Finset.gcd_dvd
          ((@Finset.mem_image _ _ (Classical.decEq ℤ) (hc m) F₀ (hc m p)).2 ⟨p, hp, rfl⟩)) (c₀ p)
      exact (Finset.normalize_gcd.symm).trans (normalize_eq_one.2 (isUnit_of_dvd_one hdvd1))
    have hgroeb : (pidGcdOracle sys).groebner (@Finset.image _ _ (Classical.decEq ℤ) (hc m) F₀) =
        @ite (Finset ℤ) ((@Finset.image _ _ (Classical.decEq ℤ) (hc m) F₀).gcd id = 0)
          (Classical.propDecidable _) ∅
          {(@Finset.image _ _ (Classical.decEq ℤ) (hc m) F₀).gcd id} := rfl
    refine ⟨MvPolynomial.X (), ⟨F₀, hF₀B, hF₀nz, 1, fun p ↦ c₀ p.1, ?_, ?_, ?_⟩, hx_not_red⟩
    · rw [hgroeb, hgcd1]
      split_ifs with h
      · exact absurd h one_ne_zero
      · exact Finset.mem_singleton_self _
    · dsimp only; rw [Finset.sum_coe_sort F₀ (fun p ↦ c₀ p * hc m p), hc₀_sum]
    · dsimp only
      rw [Finset.sum_coe_sort F₀ (fun p ↦ monomial (cofactorTerm m F₀ p) (c₀ p) * p),
        Finset.sum_congr rfl (fun p hp ↦ by rw [hcof p hp]), hc₀_poly]

end PIDPairwiseCounterexample

section ZachariasTrinksSchaller

/-- Ideal-membership reduction system on a commutative ring `R` (Section 7, lines 212–214):
`a → 0` using `S` whenever `S` is nonempty and `a ∈ (S) \ {0}`. -/
@[expose] def idealMembershipReductionSystem (R : Type*) [CommRing R] : ReductionSystem R where
  redRel := {x | x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧ x.2.1 ∈ Ideal.span (x.1 : Set R)}
  nonempty_of_redRel h := h.1
  sub_mem_span_of_redRel {S a c} h := by rcases h with ⟨_, _, rfl, hmem⟩; simpa using hmem
  redRel_zero_of_dvd {S a b} ha hbS hdvd := by
    obtain ⟨q, rfl⟩ := hdvd
    exact ⟨⟨b, hbS⟩, ha, rfl, Ideal.mul_mem_right q _ (Ideal.subset_span hbS)⟩
  redRel_mono hSS' h := ⟨h.1.mono hSS', h.2.1, h.2.2.1, Ideal.span_mono hSS' h.2.2.2⟩
  not_redRel_zero _ _ h := h.2.1 rfl
  wf_red := ⟨fun a ↦ ⟨a, by
    rintro c ⟨_, _, _, hc0, _⟩; subst hc0
    exact ⟨0, by rintro _ ⟨_, _, h0, _, _⟩; exact False.elim (h0 rfl)⟩⟩⟩
  red_trans {S T a d} h hST := by
    rcases h with ⟨_, ha0, _, haS⟩
    have hS_nz : ∃ b ∈ S, b ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Ideal.span_eq_bot.2 hall] at haS; exact ha0 haS
    obtain ⟨b₀, hb₀S, hb₀0⟩ := hS_nz
    obtain ⟨_, hTne, _, _, _⟩ := hST b₀ hb₀S hb₀0
    have hspan_le : Ideal.span (S : Set R) ≤ Ideal.span (T : Set R) := Ideal.span_le.2 fun b hb ↦ by
      rcases eq_or_ne b 0 with rfl | hb0
      · exact Ideal.zero_mem _
      · obtain ⟨_, _, _, _, hbT⟩ := hST b hb hb0; exact hbT
    exact ⟨0, hTne, ha0, rfl, hspan_le haS⟩

/-- Unfolding lemma for `idealMembershipReductionSystem`. -/
lemma idealMembershipReductionSystem_def (R : Type*) [CommRing R] :
    (idealMembershipReductionSystem R).redRel =
      {x : Finset R × R × R |
        x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧ x.2.1 ∈ Ideal.span (x.1 : Set R)} := rfl

/-- Under `idealMembershipReductionSystem R`, `Gröbner(B) = B` is already a weak Gröbner basis
of `(B)` for every finite `B : Finset R` (Section 7, lines 212–214). -/
@[expose] def identityWeakGroebnerOracle (R : Type*) [CommRing R] :
    WeakGroebnerOracle (idealMembershipReductionSystem R) where
  groebner B := B
  isWeakGroebnerBasis B := by
    refine ⟨Ideal.subset_span, rfl, fun a ha ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact .refl
    · have hBne : B.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.coe_empty, Ideal.span_empty, Ideal.mem_bot] at ha
        exact ha0 ha
      exact .single ⟨B, Set.Subset.rfl, hBne, ha0, rfl, ha⟩

/-- Unfolding lemma for `identityWeakGroebnerOracle`. -/
lemma identityWeakGroebnerOracle_def (R : Type*) [CommRing R] (B : Finset R) :
    (identityWeakGroebnerOracle R).groebner B = B := rfl

variable {σ R : Type*} [CommRing R]

/-- **Zacharias–Trinks–Schaller M-polynomial specialization** (Section 7, lines 212–214):
over any commutative ring `R` equipped with `idealMembershipReductionSystem R` and any
generating family `syzGen` of the head-coefficient syzygy modules, considering only M-polynomials
suffices to certify a weak Gröbner basis of `(B)`. -/
theorem zacharias_trinks_schaller_weakPolyGroebnerBasis (m : MonomialOrder σ)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q →
      PolyRedStar m (idealMembershipReductionSystem R) B q 0) :
    IsWeakPolyGroebnerBasis m (idealMembershipReductionSystem R) B (Ideal.span B) := by
  classical
  refine weakPolyGroebnerBasis_of_headCoeffRed m (idealMembershipReductionSystem R) hsyz
    (fun F hFB hFnz c hc_span hc0 ↦ ?_) hM
  have hFne : F.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    simp [he, hc0] at hc_span
  exact ⟨F, hFB, hFnz, fun b hb ↦ ht_le_lcmTerm m hb, 0, ⟨hFne.image _, hc0, rfl, hc_span⟩⟩

/-- Under `idealMembershipReductionSystem R` and `identityWeakGroebnerOracle R`, if all
M-polynomials of `B` from a generating family `syzGen` reduce to `0` using `B`, then every
G-polynomial of `B` also reduces to `0` using `B` (Section 7, lines 212–214). -/
theorem gPoly_redStar_zero_of_mPoly_redStar_zero (m : MonomialOrder σ)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q →
      PolyRedStar m (idealMembershipReductionSystem R) B q 0) :
    ∀ q : MvPolynomial σ R, IsGPoly m (identityWeakGroebnerOracle R) B q →
      PolyRedStar m (idealMembershipReductionSystem R) B q 0 := by
  have hweak := zacharias_trinks_schaller_weakPolyGroebnerBasis m hsyz hM
  rintro q ⟨F, hFB, _, _, c, _, _, rfl⟩
  exact hweak.2.2 _ (Ideal.sum_mem _ fun p _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2)))

end ZachariasTrinksSchaller

section NonVacuityWitnesses

private lemma coeff_x0_ne (a b : ℤ) (ha : a ≠ 0) :
    (a • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) + b • MvPolynomial.X 1).coeff
      (Finsupp.single 0 1) ≠ 0 := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  have h01 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  simp [h01, ha]

/-- Concrete non-vacuity witness on `ℤ[x, y]` with lexicographic term order:
for `f₁ = 2 x + 3 y` and `f₂ = 3 x - y`, the pairwise syzygy vector `pairSyzVec` produces an
M-polynomial in `Ideal.span {f₁, f₂}` whose support lies strictly below `lcmTerm m {f₁, f₂}`. -/
theorem nonvacuity_witness_int_lex :
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let f₁ : MvPolynomial (Fin 2) ℤ := (2 : ℤ) • MvPolynomial.X 0 + (3 : ℤ) • MvPolynomial.X 1
    let f₂ : MvPolynomial (Fin 2) ℤ := (3 : ℤ) • MvPolynomial.X 0 + (-1 : ℤ) • MvPolynomial.X 1
    let F : Finset (MvPolynomial (Fin 2) ℤ) := {f₁, f₂}
    ∃ (q : MvPolynomial (Fin 2) ℤ),
      IsMPoly m (pairSyzGen m) (F : Set (MvPolynomial (Fin 2) ℤ)) q ∧
      q ∈ Ideal.span (F : Set (MvPolynomial (Fin 2) ℤ)) ∧
      ∀ u ∈ q.support, u ≺[m] lcmTerm m F := by
  intro m f₁ f₂ F
  have hf₁0 : f₁ ≠ 0 := fun h ↦ coeff_x0_ne 2 3 (by decide) (by dsimp only [f₁] at h; rw [h]; simp)
  have hf₂0 : f₂ ≠ 0 :=
    fun h ↦ coeff_x0_ne 3 (-1) (by decide) (by dsimp only [f₂] at h; rw [h]; simp)
  have hf₁₂ : f₁ ≠ f₂ := fun h ↦ by
    have h1 := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff (Finsupp.single 0 1)) h
    dsimp only [f₁, f₂] at h1
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X] at h1
    have h01 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) ≠ Finsupp.single 0 1 := fun heq ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simp at this
    simp [h01] at h1
  have hFnz : ∀ p ∈ F, p ≠ 0 := fun p hp ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [exact hf₁0; exact hf₂0]
  let p₁ : F := ⟨f₁, Finset.mem_insert_self _ _⟩
  let p₂ : F := ⟨f₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let v := pairSyzVec m F p₁ p₂
  refine ⟨∑ p : F, monomial (cofactorTerm m F p.1) (v p) * p.1,
    ⟨F, Set.Subset.rfl, hFnz, v, ⟨p₁, p₂, fun h ↦ hf₁₂ (congrArg Subtype.val h), rfl⟩, rfl⟩,
    Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span p.2),
    fun u hu ↦ support_lt_lcmTerm_of_syzygy m (pairSyzVec_mem_headCoeffSyzygySubmodule m) hu⟩

private lemma polyRedStar_monomial_mul_mem {σ R : Type*} [CommRing R] [IsDomain R]
    (m : MonomialOrder σ) (sys : ReductionSystem R) {B : Set (MvPolynomial σ R)}
    {p : MvPolynomial σ R} (hpB : p ∈ B) (hp0 : p ≠ 0) {w : σ →₀ ℕ} {k : R} :
    PolyRedStar m sys B (monomial w k * p) 0 := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [map_zero, zero_mul]; exact .refl
  · have hcoeff : (monomial w k * p).coeff (w + ht m p) = k * hc m p := by
      rw [MvPolynomial.coeff_monomial_mul, coeff_ht]
    have hsupp : w + ht m p ∈ (monomial w k * p).support :=
      MvPolynomial.mem_support_iff.2 (hcoeff ▸ mul_ne_zero hk0 ((hc_ne_zero_iff m).2 hp0))
    refine .single ⟨{p}, by simpa using hpB, Finset.singleton_nonempty p, by simp [hp0],
      w + ht m p, hsupp, by simp, 0, fun _ ↦ k, ?_, ?_, ?_⟩
    · rw [Finset.image_singleton]
      exact sys.redFinset_zero_of_dvd (MvPolynomial.mem_support_iff.1 hsupp)
        (Finset.mem_singleton_self _) (hcoeff ▸ dvd_mul_left (hc m p) k)
    · rw [hcoeff]; simp
    · simp

private lemma pair_criticalPairs_of_one_and_monomial {σ R : Type*} [CommRing R] [IsDomain R]
    [GCDMonoid R] (m : MonomialOrder σ) (sys : ReductionSystem R) {e₁ e₂ : σ →₀ ℕ} {c₂ : R}
    (hc₂ : c₂ ≠ 0) :
    let B : Set (MvPolynomial σ R) := {monomial e₁ (1 : R), monomial e₂ c₂}
    HasPairGPolyRedStarZero m sys B ∧
      (∀ q : MvPolynomial σ R, IsPairMPoly m B q → PolyRedStar m sys B q 0) := by
  intro B
  have hx := monomial_ht_hc m (e := e₁) (c := (1 : R)) one_ne_zero
  have hy := monomial_ht_hc m (e := e₂) (c := c₂) hc₂
  refine ⟨?_, ?_⟩
  · rintro p₁ (rfl | hp₁) p₂ (rfl | hp₂) _ _
    · let g := GCDMonoid.gcd (hc m (monomial e₁ (1 : R))) (hc m (monomial e₁ (1 : R)))
      refine ⟨g, 0, by dsimp only [g]; rw [hx.2.2, mul_one, zero_mul, add_zero], ?_⟩
      rw [map_zero, zero_mul, add_zero]
      exact polyRedStar_monomial_mul_mem m sys (Set.mem_insert _ _) hx.1
    · rw [Set.mem_singleton_iff.1 hp₂]
      let g := GCDMonoid.gcd (hc m (monomial e₁ (1 : R))) (hc m (monomial e₂ c₂))
      refine ⟨g, 0, by dsimp only [g]; rw [hx.2.2, mul_one, zero_mul, add_zero], ?_⟩
      rw [map_zero, zero_mul, add_zero]
      exact polyRedStar_monomial_mul_mem m sys (Set.mem_insert _ _) hx.1
    · rw [Set.mem_singleton_iff.1 hp₁]
      let g := GCDMonoid.gcd (hc m (monomial e₂ c₂)) (hc m (monomial e₁ (1 : R)))
      refine ⟨0, g, by dsimp only [g]; rw [hx.2.2, mul_one, zero_mul, zero_add], ?_⟩
      rw [map_zero, zero_mul, zero_add]
      exact polyRedStar_monomial_mul_mem m sys (Set.mem_insert _ _) hx.1
    · rw [Set.mem_singleton_iff.1 hp₁, Set.mem_singleton_iff.1 hp₂]
      obtain ⟨k, hk⟩ :=
        dvd_gcd (dvd_refl (hc m (monomial e₂ c₂))) (dvd_refl (hc m (monomial e₂ c₂)))
      refine ⟨k, 0, by rw [hk, mul_comm k, zero_mul, add_zero], ?_⟩
      rw [map_zero, zero_mul, add_zero]
      exact polyRedStar_monomial_mul_mem m sys
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hy.1
  · rintro q ⟨p₁, hp₁, p₂, hp₂, _, _, rfl⟩
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · rw [pairMPoly_monomial_eq_zero m one_ne_zero one_ne_zero]
    · rw [Set.mem_singleton_iff.1 hp₂, pairMPoly_monomial_eq_zero m one_ne_zero hc₂]
    · rw [Set.mem_singleton_iff.1 hp₁, pairMPoly_monomial_eq_zero m hc₂ one_ne_zero]
    · rw [Set.mem_singleton_iff.1 hp₁, Set.mem_singleton_iff.1 hp₂,
        pairMPoly_monomial_eq_zero m hc₂ hc₂]

/-- Concrete non-vacuity witness for `int_euclidean_weakPolyGroebnerBasis_of_pairwise` on
`B = {x, 2 y} ⊆ ℤ[x, y]` with `MonomialOrder.lex`. -/
theorem nonvacuity_witness_int_euclidean_gb :
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let B : Set (MvPolynomial (Fin 2) ℤ) := {MvPolynomial.X 0, (2 : ℤ) • MvPolynomial.X 1}
    IsWeakPolyGroebnerBasis m intEuclideanReductionSystem B (Ideal.span B) := by
  intro m B
  have hx_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hy_eq : (2 : ℤ) • (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 1 1) 2 := by
    rw [MvPolynomial.X, smul_monomial, smul_eq_mul, mul_one]
  obtain ⟨hG, hM⟩ := pair_criticalPairs_of_one_and_monomial m intEuclideanReductionSystem
    (e₁ := Finsupp.single (0 : Fin 2) 1) (e₂ := Finsupp.single (1 : Fin 2) 1) (c₂ := (2 : ℤ))
    (by decide)
  rw [← hx_eq, ← hy_eq] at hG hM
  exact int_euclidean_weakPolyGroebnerBasis_of_pairwise m hG hM

/-- Concrete non-vacuity witness for `poly_euclidean_strongPolyGroebnerBasis_of_pairwise` on
`B = {x, z * y} ⊆ ℚ[z][x, y]` with `MonomialOrder.lex`. -/
theorem nonvacuity_witness_poly_rat_euclidean_gb :
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let B : Set (MvPolynomial (Fin 2) (Polynomial ℚ)) :=
      {MvPolynomial.X 0, MvPolynomial.C Polynomial.X * MvPolynomial.X 1}
    IsStrongPolyGroebnerBasis m (polyEuclideanReductionSystem ℚ) B (Ideal.span B) := by
  intro m B
  let _gcd : GCDMonoid (Polynomial ℚ) := EuclideanDomain.gcdMonoid (Polynomial ℚ)
  have hx_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (Polynomial ℚ)) =
      monomial (Finsupp.single 0 1) 1 := rfl
  have hy_eq : MvPolynomial.C Polynomial.X *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) (Polynomial ℚ)) =
      monomial (Finsupp.single 1 1) Polynomial.X := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  obtain ⟨hG, hM⟩ := pair_criticalPairs_of_one_and_monomial m (polyEuclideanReductionSystem ℚ)
    (e₁ := Finsupp.single (0 : Fin 2) 1) (e₂ := Finsupp.single (1 : Fin 2) 1)
    (c₂ := (Polynomial.X : Polynomial ℚ)) Polynomial.X_ne_zero
  rw [← hx_eq, ← hy_eq] at hG hM
  exact poly_euclidean_strongPolyGroebnerBasis_of_pairwise m hG hM

/-- Concrete non-vacuity witness for `idealMembershipReductionSystem` and
`zacharias_trinks_schaller_weakPolyGroebnerBasis` on `ℚ[x, y]` with `MonomialOrder.lex`, using the
finite pairwise syzygy generating set `pairSyzGen`. -/
theorem nonvacuity_witness_rat_idealMembership :
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let B : Set (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 0, MvPolynomial.X 1}
    IsWeakPolyGroebnerBasis m (idealMembershipReductionSystem ℚ) B (Ideal.span B) := by
  classical
  intro m B
  let _gcd : GCDMonoid ℚ := EuclideanDomain.gcdMonoid ℚ
  let syzGen : ∀ F : Finset (MvPolynomial (Fin 2) ℚ), Set (F → ℚ) := fun F ↦
    if ∀ p ∈ F, p ≠ 0 then pairSyzGen m F else (headCoeffSyzygySubmodule m F : Set (F → ℚ))
  have hsyz : ∀ F, Submodule.span ℚ (syzGen F) = headCoeffSyzygySubmodule m F := fun F ↦ by
    dsimp only [syzGen]
    split_ifs with hF
    · exact span_pairSyzGen_eq_headCoeffSyzygySubmodule m F hF
    · exact Submodule.span_eq _
  have hM_pair : ∀ q : MvPolynomial (Fin 2) ℚ, IsPairMPoly m B q →
      PolyRedStar m (idealMembershipReductionSystem ℚ) B q 0 :=
    (pair_criticalPairs_of_one_and_monomial m (idealMembershipReductionSystem ℚ)
      (e₁ := Finsupp.single (0 : Fin 2) 1) (e₂ := Finsupp.single (1 : Fin 2) 1)
      (c₂ := (1 : ℚ)) one_ne_zero).2
  refine zacharias_trinks_schaller_weakPolyGroebnerBasis m hsyz ?_
  rintro q ⟨F, hFB, hFnz, b, hb, rfl⟩
  rw [show syzGen F = pairSyzGen m F from ite_eq_left hFnz] at hb
  exact mPoly_pairSyzGen_redStar_zero_of_isPairMPoly m (idealMembershipReductionSystem ℚ)
    hM_pair _ ⟨F, hFB, hFnz, b, hb, rfl⟩

private lemma sPolynomial_monomial_one_eq_zero {σ k : Type*} [Field k] (m : MonomialOrder σ)
    (e₁ e₂ : σ →₀ ℕ) : m.sPolynomial (monomial e₁ (1 : k)) (monomial e₂ (1 : k)) = 0 := by
  classical
  have h₁ := monomial_ht_hc m (e := e₁) (c := (1 : k)) one_ne_zero
  have h₂ := monomial_ht_hc m (e := e₂) (c := (1 : k)) one_ne_zero
  rw [MonomialOrder.sPolynomial_def]
  change monomial (ht m (monomial e₁ (1 : k)) ⊔ ht m (monomial e₂ 1) -
      ht m (monomial e₁ 1)) (hc m (monomial e₂ 1)) * monomial e₁ 1 -
    monomial (ht m (monomial e₁ 1) ⊔ ht m (monomial e₂ 1) -
      ht m (monomial e₂ 1)) (hc m (monomial e₁ 1)) * monomial e₂ 1 = 0
  rw [h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, tsub_add_cancel_of_le le_sup_left,
    tsub_add_cancel_of_le le_sup_right, sub_self]

/-- Concrete non-vacuity witness for `field_strongPolyGroebnerBasis_of_pairwise_sPoly` on
`B = {x, y} ⊆ ℚ[x, y]` with `MonomialOrder.lex`. -/
theorem nonvacuity_witness_rat_field_sPoly :
    let m : MonomialOrder (Fin 2) := MonomialOrder.lex
    let B : Set (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 0, MvPolynomial.X 1}
    IsStrongPolyGroebnerBasis m (fieldReductionSystem ℚ) B (Ideal.span B) := by
  intro m B
  refine field_strongPolyGroebnerBasis_of_pairwise_sPoly m ?_
  rintro p₁ (rfl | hp₁) p₂ (rfl | hp₂) _ _
  · rw [MonomialOrder.sPolynomial_self]
  · rw [Set.mem_singleton_iff.1 hp₂, show (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 0 1) 1 from rfl, show (MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 1 1) 1 from rfl,
      sPolynomial_monomial_one_eq_zero]
  · rw [Set.mem_singleton_iff.1 hp₁, show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 1 1) 1 from rfl, show (MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 0 1) 1 from rfl,
      sPolynomial_monomial_one_eq_zero]
  · rw [Set.mem_singleton_iff.1 hp₁, Set.mem_singleton_iff.1 hp₂, MonomialOrder.sPolynomial_self]

end NonVacuityWitnesses

end Papers.arxiv_2306_09602
