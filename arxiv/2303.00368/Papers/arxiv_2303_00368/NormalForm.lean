module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00368.WeightedDegree

/-!
# Normal Form Modulo Radical Towers and Degree Preservation

This module defines the normal form operator `RadicalTower.normalForm` (`N(f)`) modulo
`T.ideal = ⟨E₀, …, E_{m-1}⟩` with respect to `towerLex m` (`\label{def-NF}`):

- `RadicalTower.normalForm`: linear projection `ℂ[t, Δ] →ₗ[ℂ] ℂ[t, Δ]` onto polynomials with
  `deg_{Δᵢ}(r) < eᵢ` for every `i`, congruent to `f` modulo `T.ideal`.
- `RadicalTower.normalForm_liftTPoly`: `N(f) = f` for `f ∈ ℂ[t]` (`\label{def-NF}`).
- `RadicalTower.towerDeg_normalForm_le`: reducing any polynomial modulo `T.ideal` cannot
  increase its weighted degree `towerDeg`.
- Examples `\label{ej:eje}` and `\label{ej:eje2}`: `P(t, Δ₁) = (0, t - Δ₁)` over
  `Δ₁² = t² - 1` has `towerDeg (t - Δ₁) = 1 > towerDeg 1 = 0`, yet `N((t - Δ₁)(t + Δ₁)) = 1`
  drops degree, `(0, 0) ∈ P.XPBar \ P.XP`, and `¬ P.IsSurjective`.

## Main declarations

* `Papers.«arxiv-2303.00368».RadicalTower.normalForm`,
  `Papers.«arxiv-2303.00368».RadicalTower.degreeOf_normalForm_lt`,
  `Papers.«arxiv-2303.00368».RadicalTower.normalForm_eq_iff`,
  `Papers.«arxiv-2303.00368».RadicalTower.normalForm_of_degreeOf_lt`,
  `Papers.«arxiv-2303.00368».RadicalTower.normalForm_liftTPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.normalForm_g`,
  `Papers.«arxiv-2303.00368».RadicalTower.normalForm_X_delta_pow`,
  `Papers.«arxiv-2303.00368».RadicalTower.normalForm_eq_zero_iff`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_normalForm_le`.
* `Papers.«arxiv-2303.00368».RadicalTower.ejEjeTower`,
  `Papers.«arxiv-2303.00368».RadicalParam.ejEjeParam`,
  `Papers.«arxiv-2303.00368».RadicalParam.ejEje_degree_cond`,
  `Papers.«arxiv-2303.00368».RadicalParam.ejEje_conjugate_normalForm`,
  `Papers.«arxiv-2303.00368».RadicalParam.ejEje_origin_mem_XPBar_diff_XP`,
  `Papers.«arxiv-2303.00368».RadicalParam.ejEje_not_isSurjective`.

## Source correspondence

* Section 2 (`\label{sec:previos}`): Example `\label{ej:eje}`, Definition `\label{def-NF}`,
  Example `\label{ej:eje2}` (`ejEjeTower`, `ejEjeParam`, `ejEje_conjugate_normalForm`,
  `ejEje_not_isSurjective`).
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial
open scoped MonomialOrder

public section

namespace RadicalTower

variable {m : ℕ} (T : RadicalTower m)

theorem isUnit_leadingCoeff_E :
    ∀ g ∈ Set.range T.E, g ≠ 0 → IsUnit ((towerLex m).leadingCoeff g) := by
  rintro _ ⟨i, rfl⟩ _
  rw [T.leadingCoeff_E i]
  exact isUnit_one

/-! ### 1. Normal form definition and Gröbner API (`def-NF`) -/

/-- Normal form `N(f)` of `f ∈ ℂ[t, Δ]` modulo `{E₀, …, E_{m-1}}` (Definition `\label{def-NF}`):
the unique polynomial with `deg_{Δᵢ}(N(f)) < eᵢ` for all `i` congruent to `f` modulo `T.ideal`. -/
@[expose]
noncomputable def normalForm :
    MvPolynomial (TowerVar m) ℂ →ₗ[ℂ] MvPolynomial (TowerVar m) ℂ :=
  T.isGroebnerBasis_E.normalForm (isUnit_leadingCoeff_E T)

theorem normalForm_def :
    T.normalForm = T.isGroebnerBasis_E.normalForm (isUnit_leadingCoeff_E T) := rfl

theorem normalForm_mem_restrictSupport (f : MvPolynomial (TowerVar m) ℂ) :
    T.normalForm f ∈ MvPolynomial.restrictSupport ℂ ((towerLex m).standardMonomials T.ideal) :=
  T.isGroebnerBasis_E.normalForm_mem_restrictSupport (isUnit_leadingCoeff_E T) f

@[simp]
theorem degreeOf_normalForm_lt (f : MvPolynomial (TowerVar m) ℂ) (i : Fin m) :
    (T.normalForm f).degreeOf (.delta i) < T.e i :=
  (T.mem_restrictSupport_standardMonomials_iff.1 (T.normalForm_mem_restrictSupport f)) i

theorem sub_normalForm_mem (f : MvPolynomial (TowerVar m) ℂ) : f - T.normalForm f ∈ T.ideal :=
  T.isGroebnerBasis_E.sub_normalForm_mem (isUnit_leadingCoeff_E T) f

theorem normalForm_eq_iff {f r : MvPolynomial (TowerVar m) ℂ} :
    T.normalForm f = r ↔ (∀ i : Fin m, r.degreeOf (.delta i) < T.e i) ∧ f - r ∈ T.ideal := by
  rw [normalForm_def, T.isGroebnerBasis_E.normalForm_eq_iff (isUnit_leadingCoeff_E T),
    T.mem_restrictSupport_standardMonomials_iff]

@[simp]
theorem normalForm_of_degreeOf_lt {f : MvPolynomial (TowerVar m) ℂ}
    (hf : ∀ i : Fin m, f.degreeOf (.delta i) < T.e i) : T.normalForm f = f :=
  T.normalForm_eq_iff.2 ⟨hf, by simp⟩

@[simp]
theorem normalForm_liftTPoly (p : Polynomial ℂ) : T.normalForm (liftTPoly m p) = liftTPoly m p :=
  T.normalForm_of_degreeOf_lt fun i ↦ by
    rw [degreeOf_delta_liftTPoly]
    exact T.e_pos i

@[simp]
theorem normalForm_g (i : Fin m) : T.normalForm (T.g i) = T.g i := by
  refine T.normalForm_of_degreeOf_lt fun j ↦ ?_
  by_cases hji : j < i
  · exact T.g_deg_lt i j hji
  · rw [T.g_vars i j (le_of_not_gt hji)]
    exact T.e_pos j

@[simp]
theorem normalForm_E (i : Fin m) : T.normalForm (T.E i) = 0 := by
  rw [normalForm_def, MonomialOrder.IsGroebnerBasis.normalForm_eq_zero_iff]
  exact T.E_mem_ideal i

@[simp]
theorem normalForm_X_delta_pow (i : Fin m) : T.normalForm (X (.delta i) ^ T.e i) = T.g i := by
  refine T.normalForm_eq_iff.2 ⟨fun j ↦ ?_, ?_⟩
  · by_cases hji : j < i
    · exact T.g_deg_lt i j hji
    · rw [T.g_vars i j (le_of_not_gt hji)]
      exact T.e_pos j
  · rw [← E_def]
    exact T.E_mem_ideal i

theorem normalForm_normalForm (f : MvPolynomial (TowerVar m) ℂ) :
    T.normalForm (T.normalForm f) = T.normalForm f :=
  T.isGroebnerBasis_E.normalForm_normalForm (isUnit_leadingCoeff_E T) f

theorem normalForm_eq_normalForm_iff {f g : MvPolynomial (TowerVar m) ℂ} :
    T.normalForm f = T.normalForm g ↔ f - g ∈ T.ideal :=
  T.isGroebnerBasis_E.normalForm_eq_normalForm_iff (isUnit_leadingCoeff_E T)

@[simp]
theorem normalForm_eq_zero_iff {f : MvPolynomial (TowerVar m) ℂ} :
    T.normalForm f = 0 ↔ f ∈ T.ideal :=
  T.isGroebnerBasis_E.normalForm_eq_zero_iff (isUnit_leadingCoeff_E T)

@[simp]
theorem normalForm_normalForm_mul (f g : MvPolynomial (TowerVar m) ℂ) :
    T.normalForm (T.normalForm f * g) = T.normalForm (f * g) :=
  T.isGroebnerBasis_E.normalForm_normalForm_mul (isUnit_leadingCoeff_E T) f g

@[simp]
theorem normalForm_mul_normalForm (f g : MvPolynomial (TowerVar m) ℂ) :
    T.normalForm (f * T.normalForm g) = T.normalForm (f * g) :=
  T.isGroebnerBasis_E.normalForm_mul_normalForm (isUnit_leadingCoeff_E T) f g

/-! ### 2. Normal-form degree non-increase (`towerDeg_normalForm_le`) -/

private noncomputable def redPart (T : RadicalTower m) (f : MvPolynomial (TowerVar m) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  ∑ d ∈ f.support.filter (fun d ↦ ∃ i : Fin m, T.e i ≤ d (.delta i)),
    monomial d (f.coeff d)

private lemma coeff_redPart (f : MvPolynomial (TowerVar m) ℂ) (d : TowerVar m →₀ ℕ) :
    (T.redPart f).coeff d =
      if d ∈ f.support ∧ ∃ i : Fin m, T.e i ≤ d (.delta i) then f.coeff d else 0 := by
  classical
  rw [redPart, coeff_sum]
  simp only [coeff_monomial]
  by_cases hd : d ∈ f.support ∧ ∃ i : Fin m, T.e i ≤ d (.delta i)
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · exact ite_eq_left rfl
    · intro b _ hbd
      exact ite_eq_right hbd
    · intro hnt
      exact absurd (Finset.mem_filter.2 hd) hnt
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b ≠ d := by
      rintro rfl
      exact hd (Finset.mem_filter.1 hb)
    exact ite_eq_right hne

private lemma support_redPart (f : MvPolynomial (TowerVar m) ℂ) :
    (T.redPart f).support = f.support.filter fun d ↦ ∃ i : Fin m, T.e i ≤ d (.delta i) := by
  classical
  ext d
  simp only [mem_support_iff, T.coeff_redPart, Finset.mem_filter]
  split_ifs with hd
  · simp [hd]
  · simp [hd]

private lemma redPart_eq_zero_iff (f : MvPolynomial (TowerVar m) ℂ) :
    T.redPart f = 0 ↔ ∀ i : Fin m, f.degreeOf (.delta i) < T.e i := by
  rw [← support_eq_empty, T.support_redPart, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    refine (degreeOf_lt_iff (T.e_pos i)).mpr fun d hd ↦ ?_
    by_contra! hle
    exact h hd ⟨i, hle⟩
  · rintro h d hd ⟨i, hle⟩
    exact hle.not_gt ((degreeOf_lt_iff (T.e_pos i)).mp (h i) d hd)

/-- Normal-form reduction modulo `T.ideal` never increases `towerDeg` (`\label{def-NF}`). -/
theorem towerDeg_normalForm_le (f : MvPolynomial (TowerVar m) ℂ) :
    T.towerDeg (T.normalForm f) ≤ T.towerDeg f := by
  classical
  induction hds : (towerLex m).toWithBotSyn ((towerLex m).withBotDegree (T.redPart f))
      using WellFoundedLT.induction generalizing f with
  | ind syn ih =>
    subst hds
    by_cases hred : T.redPart f = 0
    · rw [T.normalForm_of_degreeOf_lt ((T.redPart_eq_zero_iff f).mp hred)]
    set d₀ : TowerVar m →₀ ℕ := (towerLex m).degree (T.redPart f)
    have hd₀_red : d₀ ∈ (T.redPart f).support := (towerLex m).degree_mem_support hred
    rw [T.support_redPart, Finset.mem_filter] at hd₀_red
    obtain ⟨hd₀_supp, i, hi⟩ := hd₀_red
    set d₁ : TowerVar m →₀ ℕ := d₀ - Finsupp.single (.delta i) (T.e i)
    have hd₀_eq : d₀ = d₁ + Finsupp.single (.delta i) (T.e i) := by
      ext v
      by_cases hv : v = .delta i
      · subst hv
        simp only [d₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [d₁, hv]
    have hmon_mul :
        monomial d₁ (f.coeff d₀) * (X (.delta i) ^ T.e i : MvPolynomial (TowerVar m) ℂ) =
          monomial d₀ (f.coeff d₀) := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hd₀_eq]
    set f' : MvPolynomial (TowerVar m) ℂ := f - monomial d₁ (f.coeff d₀) * T.E i
    have hf'_eq : f' = (f - monomial d₀ (f.coeff d₀)) + monomial d₁ (f.coeff d₀) * T.g i := by
      simp only [f', E_def, mul_sub, hmon_mul]
      abel
    have hnf : T.normalForm f = T.normalForm f' := by
      rw [T.normalForm_eq_normalForm_iff]
      change f - (f - monomial d₁ (f.coeff d₀) * T.E i) ∈ T.ideal
      rw [sub_sub_cancel]
      exact Ideal.mul_mem_left T.ideal _ (T.E_mem_ideal i)
    have hf'_deg : T.towerDeg f' ≤ T.towerDeg f := by
      by_cases hf'0 : f' = 0
      · rw [hf'0, T.towerDeg_zero]
        exact T.towerDeg_ge_neg_one f
      refine (T.towerDeg_le_iff hf'0).2 fun d hd ↦ ?_
      rw [hf'_eq] at hd
      rcases Finset.mem_union.1 (support_add hd) with hd_sub | hd_mul
      · have hd_ne : d ≠ d₀ := by
          rintro rfl
          rw [mem_support_iff, coeff_sub, coeff_monomial, ite_eq_left rfl, sub_self] at hd_sub
          exact hd_sub rfl
        have hd_supp : d ∈ f.support := by
          rw [mem_support_iff, coeff_sub, coeff_monomial, ite_eq_right (Ne.symm hd_ne),
            sub_zero] at hd_sub
          exact mem_support_iff.2 hd_sub
        exact T.weight_le_towerDeg hd_supp
      · have hwt_d0 : Finsupp.weight T.towerWeight d₀ =
            Finsupp.weight T.towerWeight d₁ + T.towerDeg (T.g i) := by
          conv_lhs => rw [hd₀_eq, map_add]
          rw [← T.towerDeg_X_delta_pow_eq i,
            ← T.towerDeg_monomial (Finsupp.single (.delta i) (T.e i)) one_ne_zero,
            X_pow_eq_monomial]
        have hc0 : f.coeff d₀ ≠ 0 := mem_support_iff.1 hd₀_supp
        have hmon0 : (monomial d₁ (f.coeff d₀) : MvPolynomial (TowerVar m) ℂ) ≠ 0 :=
          mt monomial_eq_zero.1 hc0
        have hle := T.weight_le_towerDeg hd_mul
        rw [T.towerDeg_mul hmon0 (T.g_ne_zero i), T.towerDeg_monomial d₁ hc0, ← hwt_d0] at hle
        exact hle.trans (T.weight_le_towerDeg hd₀_supp)
    have hlt_syn : (towerLex m).toWithBotSyn ((towerLex m).withBotDegree (T.redPart f')) <
        (towerLex m).toWithBotSyn ((towerLex m).withBotDegree (T.redPart f)) := by
      rw [(towerLex m).withBotDegree_eq_coe_degree_iff _ |>.2 hred,
        MonomialOrder.toWithBotSyn_apply_coe]
      by_cases hred' : T.redPart f' = 0
      · rw [hred', MonomialOrder.withBotDegree_zero, MonomialOrder.toWithBotSyn_apply_bot]
        exact WithBot.bot_lt_coe _
      rw [(towerLex m).withBotDegree_eq_coe_degree_iff _ |>.2 hred',
        MonomialOrder.toWithBotSyn_apply_coe, WithBot.coe_lt_coe]
      set d' := (towerLex m).degree (T.redPart f')
      have hd'_red : d' ∈ (T.redPart f').support := (towerLex m).degree_mem_support hred'
      rw [T.support_redPart, Finset.mem_filter] at hd'_red
      obtain ⟨hd'_supp, j, hj⟩ := hd'_red
      rw [hf'_eq] at hd'_supp
      rcases Finset.mem_union.1 (support_add hd'_supp) with hd'_sub | hd'_mul
      · have hd'_ne : d' ≠ d₀ := by
          intro hd'_eq
          rw [hd'_eq, mem_support_iff, coeff_sub, coeff_monomial, ite_eq_left rfl,
            sub_self] at hd'_sub
          exact hd'_sub rfl
        have hd'_f : d' ∈ f.support := by
          rw [mem_support_iff, coeff_sub, coeff_monomial, ite_eq_right (Ne.symm hd'_ne),
            sub_zero] at hd'_sub
          exact mem_support_iff.2 hd'_sub
        have hd'_mem : d' ∈ (T.redPart f).support := by
          rw [T.support_redPart, Finset.mem_filter]
          exact ⟨hd'_f, j, hj⟩
        exact lt_of_le_of_ne ((towerLex m).le_degree hd'_mem) fun heq ↦
          hd'_ne ((towerLex m).toSyn.injective heq)
      · rw [mem_support_iff, coeff_mul] at hd'_mul
        obtain ⟨⟨a, e⟩, hae, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd'_mul
        have ha : a = d₁ := by
          by_contra hane
          simp [coeff_monomial, ite_eq_right (Ne.symm hane)] at hnz
        have he : e ∈ (T.g i).support := mem_support_iff.2 (right_ne_zero_of_mul hnz)
        have hlt_e : e ≺[towerLex m] Finsupp.single (.delta i) (T.e i) :=
          T.mem_support_g_lt_single i he
        have hd'_eq : d' = d₁ + e := by
          rw [← Finset.mem_antidiagonal.1 hae, ha]
        calc
          (towerLex m).toSyn d' = (towerLex m).toSyn d₁ + (towerLex m).toSyn e := by
            rw [hd'_eq, map_add]
          _ < (towerLex m).toSyn d₁ + (towerLex m).toSyn (Finsupp.single (.delta i) (T.e i)) :=
            add_lt_add_right hlt_e _
          _ = (towerLex m).toSyn d₀ := by rw [hd₀_eq, map_add]
    rw [hnf]
    exact (ih _ hlt_syn f' rfl).trans hf'_deg

end RadicalTower

/-! ### 3. Examples `\label{ej:eje}` and `\label{ej:eje2}` (`t - √(t² - 1)`) -/

namespace RadicalParam

open RadicalTower

/-- Tower `E₁ = Δ₁² - (t² - 1)` used in Examples `\label{ej:eje}` and `\label{ej:eje2}`. -/
@[expose]
noncomputable def ejEjeTower : RadicalTower 1 :=
  RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun _ ↦ Polynomial.X ^ 2 - 1) (fun _ h0 ↦ by
      have h := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h0
      norm_num at h)

/-- Parametrization `P(t, Δ₁) = (0, t - Δ₁)` over `Δ₁² = t² - 1` (`\label{ej:eje}`). -/
@[expose]
noncomputable def ejEjeParam : RadicalParam ejEjeTower 2 :=
  RadicalParam.mk
    (fun j ↦ match j with | 0 => 0 | 1 => X (.t : TowerVar 1) - X (.delta 0))
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)

private lemma ejEje_g_lift :
    ejEjeTower.g 0 = liftTPoly 1 (Polynomial.X ^ 2 - 1) := by
  rw [ejEjeTower, ofUnnested_g]

private lemma ejEje_g_eq :
    ejEjeTower.g 0 = X (.t : TowerVar 1) ^ 2 - 1 := by
  rw [ejEje_g_lift, map_sub, map_pow, liftTPoly_X, map_one]

private lemma ejEje_e_eq : ejEjeTower.e 0 = 2 := by
  rw [ejEjeTower, ofUnnested_e]

private lemma ejEje_p_one : ejEjeParam.p 1 = X (.t : TowerVar 1) - X (.delta 0) := by
  rw [ejEjeParam, mk_p]

private lemma ejEje_q_one : ejEjeParam.q 1 = 1 := by
  rw [ejEjeParam, mk_q]

/-- Degree comparison holds for `P(t, Δ₁) = (0, t - Δ₁)`: `deg(t - Δ₁) = 1 > deg(1) = 0`. -/
theorem ejEje_degree_cond :
    ejEjeTower.towerDeg (ejEjeParam.p 1) > ejEjeTower.towerDeg (ejEjeParam.q 1) := by
  have h1 : ejEjeTower.towerDeg (ejEjeParam.q 1) = 0 := by
    rw [ejEje_q_one, towerDeg_one]
  have hg_ne : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ≠ 0 := by
    intro h0
    have h := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h0
    norm_num at h
  have hg : ejEjeTower.towerDeg (ejEjeTower.g 0) = 2 := by
    rw [ejEje_g_lift, ejEjeTower.towerDeg_liftTPoly hg_ne]
    have hdeg : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree = 2 := by
      compute_degree!
    rw [hdeg]
    norm_num
  have hd : ejEjeTower.towerDeg (X (.delta 0 : TowerVar 1)) = 1 := by
    rw [ejEjeTower.towerDeg_X_delta 0, hg, ejEje_e_eq]
    norm_num
  have hne : ejEjeTower.topComp (X (.t : TowerVar 1)) +
      ejEjeTower.topComp (-X (.delta 0 : TowerVar 1)) ≠ 0 := by
    rw [topComp_X, topComp_neg, topComp_X, ← sub_eq_add_neg]
    intro h0
    have hc := congrArg (fun f : MvPolynomial (TowerVar 1) ℂ ↦
      f.coeff (Finsupp.single (.t : TowerVar 1) 1)) h0
    have hneq : Finsupp.single (.delta 0 : TowerVar 1) 1 ≠ Finsupp.single (.t : TowerVar 1) 1 := by
      intro h
      have := congrArg (fun f : TowerVar 1 →₀ ℕ ↦ f .t) h
      simp at this
    simp at hc
  have hp : ejEjeTower.towerDeg (ejEjeParam.p 1) = 1 := by
    rw [ejEje_p_one, sub_eq_add_neg,
      ejEjeTower.towerDeg_add_of_eq (by rw [towerDeg_neg, hd, towerDeg_X_t]) hne, towerDeg_X_t]
  rw [hp, h1]
  norm_num

/-- In Example `\label{ej:eje2}`, multiplying `t - Δ₁` by its conjugate `t + Δ₁` gives
`N((t - Δ₁)(t + Δ₁)) = 1`, dropping degree from `2` to `0`. -/
theorem ejEje_conjugate_normalForm :
    ejEjeTower.normalForm
      ((X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1)) *
        (X (.t : TowerVar 1) + X (.delta 0 : TowerVar 1))) = 1 := by
  have hmul :
      (X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1)) *
        (X (.t : TowerVar 1) + X (.delta 0 : TowerVar 1)) =
      (X (.t : TowerVar 1) ^ 2 - X (.delta 0 : TowerVar 1) ^ 2 : MvPolynomial (TowerVar 1) ℂ) := by
    ring
  rw [hmul, map_sub]
  nth_rw 2 [← ejEje_e_eq]
  rw [ejEjeTower.normalForm_X_delta_pow 0, ejEje_g_eq]
  have htp : (X (.t : TowerVar 1) ^ 2 : MvPolynomial (TowerVar 1) ℂ) =
      liftTPoly 1 Polynomial.X ^ 2 := by rw [liftTPoly_X]
  rw [htp, ← map_pow, ejEjeTower.normalForm_liftTPoly]
  ring

/-- The origin `(0, 0)` belongs to `XPBar \ XP` for `P(t, Δ₁) = (0, t - Δ₁)`. -/
theorem ejEje_origin_mem_XPBar_diff_XP :
    (0 : Fin 2 → ℂ) ∈ ejEjeParam.XPBar \ ejEjeParam.XP := by
  refine ⟨?_, ?_⟩
  · rw [XPBar_def, MvPolynomial.mem_zariskiClosure_iff]
    intro f hf
    let toPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval fun j : Fin 2 ↦ match j with | 0 => 0 | 1 => Polynomial.X
    let p : Polynomial ℂ := toPoly f
    have hp_eval (y : ℂ) :
        p.eval y = aeval (fun j : Fin 2 ↦ match j with | 0 => 0 | 1 => y) f := by
      have hcomp : (Polynomial.aeval y).comp toPoly =
          aeval (fun j : Fin 2 ↦ match j with | 0 => 0 | 1 => y) := by
        apply MvPolynomial.algHom_ext
        intro j
        fin_cases j <;> simp [toPoly]
      simpa [p, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp f
    have hinf : ({y : ℂ | y ≠ 0}).Infinite := by
      refine ((Set.infinite_range_of_injective Nat.cast_injective).sdiff
        (Set.finite_singleton 0)).mono ?_
      intro _ hy
      exact hy.2
    have hp_root (y : ℂ) (hy : y ≠ 0) : p.eval y = 0 := by
      rw [hp_eval y]
      refine hf _ ?_
      rw [XP_def]
      refine ⟨(y ^ 2 + 1) / (2 * y), fun _ ↦ (y ^ 2 + 1) / (2 * y) - y, ?_, ?_, ?_⟩
      · intro i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [E_def, ejEje_e_eq, ejEje_g_eq]
        simp only [map_sub, map_pow, map_one, aeval_X, TowerVar.elim_t, TowerVar.elim_delta]
        field_simp [hy]
        ring
      · intro j
        fin_cases j <;> simp [ejEjeParam]
      · funext j
        fin_cases j <;> simp [evalAt_def, ejEjeParam]
    have hp0 : p = 0 := by
      by_contra hne
      obtain ⟨y, hy_ne, hy_nmem⟩ := hinf.exists_notMem_finset p.roots.toFinset
      apply hy_nmem
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hp_root y hy_ne
    have h0 := hp_eval 0
    rw [hp0, Polynomial.eval_zero] at h0
    have hz : (fun j : Fin 2 ↦ match j with | 0 => (0 : ℂ) | 1 => 0) = 0 := by
      funext j
      fin_cases j <;> simp
    rw [← hz]
    exact h0.symm
  · rintro ⟨t₀, δ, hE, -, hval⟩
    have h0 := hE 0
    rw [E_def, ejEje_e_eq, ejEje_g_eq] at h0
    simp only [map_sub, map_pow, map_one, aeval_X, TowerVar.elim_t, TowerVar.elim_delta] at h0
    have hy : aeval (TowerVar.elim t₀ δ) (ejEjeParam.p 1) = 0 := by
      have hv := congrFun hval 1
      simpa [evalAt_def, ejEje_q_one] using hv
    rw [ejEje_p_one, map_sub, aeval_X, aeval_X, TowerVar.elim_t, TowerVar.elim_delta] at hy
    have htd : δ 0 = t₀ := (sub_eq_zero.1 hy).symm
    rw [htd] at h0
    ring_nf at h0
    norm_num at h0

/-- Example `\label{ej:eje}`: `P(t, Δ₁) = (0, t - Δ₁)` is not surjective even though
`deg(t - Δ₁) > deg(1)`. -/
theorem ejEje_not_isSurjective : ¬ ejEjeParam.IsSurjective := by
  intro hsurj
  rw [isSurjective_iff_XPBar_eq_XP] at hsurj
  have hmem := ejEje_origin_mem_XPBar_diff_XP
  rw [hsurj] at hmem
  exact hmem.2 hmem.1

end RadicalParam

end

end Papers.arxiv_2303_00368
