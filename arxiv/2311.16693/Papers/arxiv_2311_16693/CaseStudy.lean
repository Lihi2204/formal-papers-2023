module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16693.AcceptanceSamplingPlan
public import Papers.arxiv_2311_16693.BayesianEstimators
public import Papers.arxiv_2311_16693.ChildsExactMoments
public import Papers.arxiv_2311_16693.DeltaMethodNormal
public import Papers.arxiv_2311_16693.HybridCensoring

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2311_16693.ChildsExactLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Linex Small-Asymmetry Limit, Case Study, and Table Checks

Formalization of the Section 2 small-`c` Linex behavior (`line 163`), the Section 4 real-life
appliance case study (`lines 541--558`), and exact feasibility/discrepancy theorems for Section 4
Tables 1--4 (`lines 402--539`) of Mathai and Kumar (`main.tex`,
`arXiv:2311.16693v1`).

## Main declarations

* **Linex asymmetry & small-`c` SEL limit** (Section 2, `line 163`):
  * `Papers.arxiv_2311_16693.linexLoss_symm_asymmetry_pos` and
    `Papers.arxiv_2311_16693.linexLoss_symm_asymmetry_neg` — strict directional asymmetry for
    arbitrary
    `c > 0` and `c < 0`.
  * `Papers.arxiv_2311_16693.linexBayesEstimate_lt_selBayesEstimate_of_pos`,
    `Papers.arxiv_2311_16693.selBayesEstimate_lt_linexBayesEstimate_of_neg` — strict Jensen
    comparison
    between Linex and SEL Bayes estimates for non-a.e.-constant posteriors.
  * `Papers.arxiv_2311_16693.tendsto_linexLoss_div_sq` and
    `Papers.arxiv_2311_16693.tendsto_linexLoss_div_half_sq_sqErrorLoss` — convergence
    `linexLoss c η ηHat / c^2 → (1/2) * sqErrorLoss η ηHat` as `c → 0` (`c ≠ 0`).
* **Real-life appliance case study** (Section 4, `lines 541--558`):
  * `Papers.arxiv_2311_16693.caseStudyLifetimes`,
    `Papers.arxiv_2311_16693.caseStudyLifetimes_strictMono`,
    `Papers.arxiv_2311_16693.caseStudyLifetimes_pos` — the 36 appliance failure-cycle
    measurements.
  * `Papers.arxiv_2311_16693.caseStudy_sel_failureCount`,
    `Papers.arxiv_2311_16693.caseStudy_sel_terminationTime`,
    `Papers.arxiv_2311_16693.caseStudy_sel_totalTimeOnTest`,
    `Papers.arxiv_2311_16693.caseStudy_sel_condMLE`,
    `Papers.arxiv_2311_16693.caseStudy_sel_estimate`,
    `Papers.arxiv_2311_16693.caseStudy_sel_accept`,
    `Papers.arxiv_2311_16693.caseStudy_sel_optimal` — Item 1 (`n = 31`, `γ = 9`, `T = 2000`).
  * `Papers.arxiv_2311_16693.caseStudy_linex_failureCount`,
    `Papers.arxiv_2311_16693.caseStudy_linex_terminationTime`,
    `Papers.arxiv_2311_16693.caseStudy_linex_totalTimeOnTest`,
    `Papers.arxiv_2311_16693.caseStudy_linex_condMLE`,
    `Papers.arxiv_2311_16693.caseStudy_linex_logArg_eq`,
    `Papers.arxiv_2311_16693.caseStudy_linex_estimate_bounds` — Item 2 (`n = 27`, `γ = 11`, `T =
    2000`,
    `c = 1/2`), including lot acceptance `2157 ≤ hybridLinexEstimate ...`.
* **Table feasibility & numerical discrepancy checks** (Section 4, `lines 402--539`):
  * `Papers.arxiv_2311_16693.not_isFeasibleSELPlan_tabSEL_row3`, `row4`, `row8`,
    `Papers.arxiv_2311_16693.not_isFeasibleLinexPlan_tabLL1_row7`, `tabLL2_row4`, `tabLL2_row5` —
    infeasibility of printed rows violating `t₁ < t₂`.
  * `Papers.arxiv_2311_16693.childsMleMean_ge_markov`,
    `Papers.arxiv_2311_16693.selExpectedTestingCost_tabSEL_row10_gt`,
    `Papers.arxiv_2311_16693.selExpectedTestingCost_tabSEL_row11_gt` — Markov lower bounds showing
    the printed `ETC` values (`475.5810`, `480.9310`) in `Tab:SEL` rows 10--11 (`ϑ_A = 3000`) are
    strictly below the actual plan ETC for `d ≥ 8` (row 10) and `d ≥ 4` (row 11) and `t₁ ≤ t₂`.

## Source correspondence

From `main.tex` (`arXiv:2311.16693v1`):
* Section 2 (`line 163`): `linexLoss_symm_asymmetry_pos`,
  `linexLoss_symm_asymmetry_neg`, `linexBayesEstimate_lt_selBayesEstimate_of_pos`,
  `selBayesEstimate_lt_linexBayesEstimate_of_neg`, `tendsto_linexLoss_div_sq`.
* Section 4 Tables 1--4 (`lines 402--539`): infeasibility proofs and `Tab:SEL` rows 10--11 lower
  bounds.
* Section 4 Case Study (`lines 541--558`): `caseStudyLifetimes`, Items 1 and 2.

## Formalization Notes

Documents and proves formal counterexamples for Section 4 discrepancies:
1. Six rows across Tables 1--3 (`Tab:SEL` rows 3, 4, 8; `Tab:LL1` row 7; `Tab:LL2` rows 4, 5)
   print `t₂ ≤ t₁`, violating the required `t₁ < t₂` constraint (`P₁`/`P₂`).
2. `Tab:SEL` rows 10--11 (`lines 433, 435`, `ϑ_A = 3000`, `T = 1000`) duplicate the `ETC` values
   `475.5810` and `480.9310` from rows 4--5 (`ϑ_A = 500`, `T = 50`), whereas the actual plan
   `ETC` strictly exceeds `476` (row 10, `d ≥ 8`) and `481` (row 11, `d ≥ 4`).
3. `Line 402` states `ETC = 144.1837` for `ϑ_A = 200, ϑ_U = 100, T = 100, α = 0.05, β = 0.25`,
   while `Tab:comparison` row 1 (`line 534`) prints `123.4077` (matching `Tab:SEL` row 1 at
   `β = 0.05`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_16693

open Filter MeasureTheory ProbabilityTheory Real Set Finset TauCeti.Probability
open scoped ENNReal Topology

/-! ### Linex Asymmetry, Bias Comparison, and Small-`c` Quadratic Limit (Section 2, line 163) -/

section LinexProperties

private lemma add_lt_exp_sub_exp_neg {t : ℝ} (ht : 0 < t) : 2 * t < Real.exp t - Real.exp (-t) := by
  let h : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hmono : StrictMonoOn h (Set.Ici (0 : ℝ)) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
      (continuous_const.mul continuous_id)).continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    have hd : HasDerivAt h (Real.exp x + Real.exp (-x) - 2) x :=
      (((Real.hasDerivAt_exp x).fun_sub (by simpa using (hasDerivAt_id x).neg.exp)).fun_sub
        (by simpa using (hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    linarith [Real.add_one_lt_exp hx.ne', Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  have hlt := hmono (le_refl 0) ht.le ht
  dsimp [h] at hlt
  simp only [neg_zero, Real.exp_zero, mul_zero, sub_self] at hlt
  linarith

/-- For any `c > 0` and error magnitude `δ > 0`, overestimating (`η + δ`) incurs strictly greater
Linex loss than underestimating by the same amount (`η - δ`). -/
theorem linexLoss_symm_asymmetry_pos {c : ℝ} (hc : 0 < c) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    linexLoss c η (η - δ) < linexLoss c η (η + δ) := by
  rw [linexLoss_def, linexLoss_def, add_sub_cancel_left, sub_sub_cancel_left, mul_neg]
  linarith [add_lt_exp_sub_exp_neg (mul_pos hc hδ)]

/-- For any `c < 0` and error magnitude `δ > 0`, underestimating (`η - δ`) incurs strictly greater
Linex loss than overestimating by the same amount (`η + δ`). -/
theorem linexLoss_symm_asymmetry_neg {c : ℝ} (hc : c < 0) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    linexLoss c η (η + δ) < linexLoss c η (η - δ) := by
  rw [linexLoss_def, linexLoss_def, add_sub_cancel_left, sub_sub_cancel_left]
  have hlt := add_lt_exp_sub_exp_neg (mul_pos (neg_pos.mpr hc) hδ)
  rw [neg_mul, neg_neg] at hlt
  have hrew : c * -δ = -(c * δ) := by ring
  rw [hrew]
  linarith

private lemma exp_neg_mul_gt_linear (m y : ℝ) (c : ℝ) :
    Real.exp (-c * m) * (1 - c * (y - m)) ≤ Real.exp (-c * y) := by
  have hexp : Real.exp (-c * y) = Real.exp (-c * m) * Real.exp (-c * (y - m)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-c * (y - m))])
    (Real.exp_pos _).le

/-- Whenever `g` and `exp (-c * g)` are integrable under a probability measure `ν` and `g` is not
`ν`-almost everywhere constant, `exp (-c * selBayesEstimate ν g) < ∫ θ, exp (-c * g θ) ∂ν`. -/
private lemma linexBayesEstimate_strict_jensen {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν)
    (hnonconst : ¬ (∀ᵐ θ ∂ν, g θ = selBayesEstimate ν g)) :
    Real.exp (-c * selBayesEstimate ν g) < ∫ θ, Real.exp (-c * g θ) ∂ν := by
  set m := selBayesEstimate ν g
  let lin : ℝ → ℝ := fun θ ↦ Real.exp (-c * m) * (1 - c * (g θ - m))
  let diff : ℝ → ℝ := fun θ ↦ Real.exp (-c * g θ) - lin θ
  have hlin_int : Integrable lin ν :=
    ((integrable_const (1 : ℝ)).sub ((hg.sub (integrable_const m)).const_mul c)).const_mul _
  have hlin_val : ∫ θ, lin θ ∂ν = Real.exp (-c * m) := by
    have hg_int : ∫ θ, g θ ∂ν = m := (selBayesEstimate_def ν g).symm
    have hsub_int : ∫ θ, (g θ - m) ∂ν = 0 := by
      rw [integral_sub hg (integrable_const m), hg_int, integral_const, probReal_univ, one_smul,
        sub_self]
    have hcm_int : Integrable (fun θ ↦ c * (g θ - m)) ν :=
      (hg.sub (integrable_const m)).const_mul c
    have hmul_int : ∫ θ, (1 - c * (g θ - m)) ∂ν = 1 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hcm_int, integral_const, probReal_univ,
        one_smul, integral_const_mul, hsub_int, mul_zero, sub_zero]
    rw [show lin = fun θ ↦ Real.exp (-c * m) * (1 - c * (g θ - m)) from rfl,
      integral_const_mul, hmul_int, mul_one]
  have hdiff_nn : ∀ θ, 0 ≤ diff θ := fun θ ↦ sub_nonneg.mpr (exp_neg_mul_gt_linear m (g θ) c)
  have hdiff_int : Integrable diff ν := hexp.sub hlin_int
  have hdiff_pos : 0 < ∫ θ, diff θ ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall hdiff_nn) hdiff_int]
    by_contra! hzero
    have hsupp_zero : ν (Function.support diff) = 0 := le_zero_iff.mp hzero
    have hae0 : ∀ᵐ θ ∂ν, diff θ = 0 := by
      change ν {θ | ¬ diff θ = 0} = 0
      simpa only [Function.support, ne_eq] using hsupp_zero
    apply hnonconst
    filter_upwards [hae0] with θ hθ
    by_contra hne
    have hlt := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hc) (sub_ne_zero.mpr hne))
    have hexp_eq : Real.exp (-c * g θ) = Real.exp (-c * m) * Real.exp (-c * (g θ - m)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstrict : lin θ < Real.exp (-c * g θ) := by
      rw [hexp_eq]; dsimp only [lin]
      exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
    dsimp only [diff] at hθ
    linarith
  rw [show diff = fun θ ↦ Real.exp (-c * g θ) - lin θ from rfl,
    integral_sub hexp hlin_int, hlin_val] at hdiff_pos
  linarith

/-- For `c > 0`, the Linex Bayes estimator is strictly smaller than the SEL posterior mean
whenever `g` is not `ν`-almost everywhere constant (`line 163`). -/
theorem linexBayesEstimate_lt_selBayesEstimate_of_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν)
    (hnonconst : ¬ (∀ᵐ θ ∂ν, g θ = selBayesEstimate ν g)) :
    linexBayesEstimate ν c g < selBayesEstimate ν g := by
  have hlt := linexBayesEstimate_strict_jensen hc.ne' hg hexp hnonconst
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp] at hlog
  rw [linexBayesEstimate_def, one_div, neg_mul]
  have hc_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hmul := mul_lt_mul_of_pos_left hlog hc_pos
  have heq : c⁻¹ * (-c * selBayesEstimate ν g) = -selBayesEstimate ν g := by
    field_simp [hc.ne']
  rw [heq] at hmul
  linarith

/-- For `c < 0`, the Linex Bayes estimator is strictly larger than the SEL posterior mean
whenever `g` is not `ν`-almost everywhere constant (`line 163`). -/
theorem selBayesEstimate_lt_linexBayesEstimate_of_neg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c < 0) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν)
    (hnonconst : ¬ (∀ᵐ θ ∂ν, g θ = selBayesEstimate ν g)) :
    selBayesEstimate ν g < linexBayesEstimate ν c g := by
  have hlt := linexBayesEstimate_strict_jensen hc.ne hg hexp hnonconst
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp] at hlog
  rw [linexBayesEstimate_def, one_div, neg_mul]
  have hneg : 0 < -c⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hc)
  have hmul := mul_lt_mul_of_pos_left hlog hneg
  have heq : -c⁻¹ * (-c * selBayesEstimate ν g) = selBayesEstimate ν g := by
    field_simp [hc.ne]
  rw [heq, neg_mul] at hmul
  exact hmul

/-- Small-`c` quadratic convergence of Linex loss to squared error loss (`line 163`):
`linexLoss c η ηHat / c² → (1 / 2) * sqErrorLoss η ηHat` as `c → 0` (`c ≠ 0`). -/
theorem tendsto_linexLoss_div_sq (η ηHat : ℝ) :
    Tendsto (fun c : ℝ ↦ linexLoss c η ηHat / c ^ 2) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * sqErrorLoss η ηHat)) := by
  set δ := ηHat - η
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_cases hδ : δ = 0
  · refine ⟨1, one_pos, fun {c} _ _ ↦ ?_⟩
    have h0 : ηHat = η := sub_eq_zero.mp hδ
    subst h0
    simp only [linexLoss_self, zero_div, sqErrorLoss_self, mul_zero, dist_self, hε]
  · refine ⟨min (1 / |δ|) (ε / |δ| ^ 3), lt_min (div_pos one_pos (abs_pos.mpr hδ))
      (div_pos hε (pow_pos (abs_pos.mpr hδ) 3)), fun {c} hc0 hc_dist ↦ ?_⟩
    have hc_ne : c ≠ 0 := Set.mem_compl_singleton_iff.mp hc0
    rw [Real.dist_eq, sub_zero] at hc_dist
    have h1 : |c| < 1 / |δ| := hc_dist.trans_le (min_le_left _ _)
    have h2 : |c| < ε / |δ| ^ 3 := hc_dist.trans_le (min_le_right _ _)
    have hcd : |c * δ| ≤ 1 := by
      rw [abs_mul]
      exact ((mul_lt_mul_of_pos_right h1 (abs_pos.mpr hδ)).trans_eq
        (div_mul_cancel₀ 1 (abs_ne_zero.mpr hδ))).le
    have hrem := Real.exp_bound hcd (n := 3) (by omega)
    have hsum3 : (∑ m ∈ Finset.range 3, (c * δ) ^ m / (m.factorial : ℝ)) =
        1 + c * δ + (c * δ) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hsum3] at hrem
    have hlin_eq : linexLoss c η ηHat / c ^ 2 - (1 / 2 : ℝ) * sqErrorLoss η ηHat =
        (Real.exp (c * δ) - (1 + c * δ + (c * δ) ^ 2 / 2)) / c ^ 2 := by
      rw [linexLoss_def, sqErrorLoss_def]
      change (Real.exp (c * δ) - c * δ - 1) / c ^ 2 - (1 / 2 : ℝ) * δ ^ 2 =
        (Real.exp (c * δ) - (1 + c * δ + (c * δ) ^ 2 / 2)) / c ^ 2
      field_simp [hc_ne]
      ring
    rw [Real.dist_eq, hlin_eq, abs_div, abs_sq]
    have hfac : ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ)) : ℝ) = 2 / 9 := by norm_num
    rw [hfac] at hrem
    have hrem' : |Real.exp (c * δ) - (1 + c * δ + (c * δ) ^ 2 / 2)| ≤
        |c| ^ 3 * |δ| ^ 3 * (2 / 9) :=
      hrem.trans_eq (by rw [abs_mul, mul_pow])
    have hbound : |Real.exp (c * δ) - (1 + c * δ + (c * δ) ^ 2 / 2)| / c ^ 2 ≤
        |c| * |δ| ^ 3 * (2 / 9) := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hc_ne)]
      calc
        |Real.exp (c * δ) - (1 + c * δ + (c * δ) ^ 2 / 2)|
          ≤ |c| ^ 3 * |δ| ^ 3 * (2 / 9) := hrem'
        _ = |c| * |δ| ^ 3 * (2 / 9) * |c| ^ 2 := by ring
        _ = |c| * |δ| ^ 3 * (2 / 9) * c ^ 2 := by rw [sq_abs]
    have hlt_eps : |c| * |δ| ^ 3 * (2 / 9) < ε := by
      have hcd3 : |c| * |δ| ^ 3 < ε := (lt_div_iff₀ (pow_pos (abs_pos.mpr hδ) 3)).mp h2
      nlinarith [mul_pos (abs_pos.mpr hc_ne) (pow_pos (abs_pos.mpr hδ) 3)]
    exact hbound.trans_lt hlt_eps

/-- Normalized small-`c` ratio `linexLoss c η ηHat / ((1 / 2) * c² * sqErrorLoss η ηHat) → 1`
as `c → 0` (`c ≠ 0`) whenever `ηHat ≠ η`. -/
theorem tendsto_linexLoss_div_half_sq_sqErrorLoss {η ηHat : ℝ} (hne : ηHat ≠ η) :
    Tendsto (fun c : ℝ ↦ linexLoss c η ηHat / ((1 / 2 : ℝ) * c ^ 2 * sqErrorLoss η ηHat))
      (𝓝[≠] 0) (𝓝 1) := by
  have hL : (1 / 2 : ℝ) * sqErrorLoss η ηHat ≠ 0 :=
    mul_ne_zero (by norm_num) ((sqErrorLoss_pos_iff η ηHat).mpr hne).ne'
  have hlim := ((tendsto_linexLoss_div_sq η ηHat).div_const ((1 / 2 : ℝ) * sqErrorLoss η ηHat))
  rw [div_self hL] at hlim
  refine hlim.congr fun c ↦ ?_
  ring

end LinexProperties

/-! ### Section 4 Real-Life Appliance Case Study (lines 541--558) -/

section CaseStudy

/-- The 36 appliance failure lifetimes (integer cycle counts) from the Section 4 case study
(`main.tex`, lines 544--549, citing Alizadeh Noughabi 2015). -/
def caseStudyLifetimesNat : Fin 36 → ℕ :=
  ![11, 35, 49, 170, 329, 381, 708, 958, 1062, 1167, 1594, 1925,
    1990, 2223, 2327, 2400, 2451, 2471, 2551, 2565, 2568, 2694, 2702, 2761,
    2831, 3034, 3059, 3112, 3214, 3478, 3504, 4329, 6367, 6976, 7846, 13403]

/-- Definitional expansion of `Papers.arxiv_2311_16693.caseStudyLifetimesNat`. -/
theorem caseStudyLifetimesNat_def :
    caseStudyLifetimesNat =
      ![11, 35, 49, 170, 329, 381, 708, 958, 1062, 1167, 1594, 1925,
        1990, 2223, 2327, 2400, 2451, 2471, 2551, 2565, 2568, 2694, 2702, 2761,
        2831, 3034, 3059, 3112, 3214, 3478, 3504, 4329, 6367, 6976, 7846, 13403] := rfl

/-- The 36 appliance failure lifetimes (real-valued cycle counts) from the Section 4 case study
(`main.tex`, lines 544--549, citing Alizadeh Noughabi 2015). -/
def caseStudyLifetimes : Fin 36 → ℝ :=
  fun i ↦ (caseStudyLifetimesNat i : ℝ)

/-- Definitional expansion of `Papers.arxiv_2311_16693.caseStudyLifetimes`. -/
theorem caseStudyLifetimes_def (i : Fin 36) :
    caseStudyLifetimes i = (caseStudyLifetimesNat i : ℝ) := rfl

private lemma caseStudyLifetimes_eq_nat (i : Fin 36) :
    caseStudyLifetimes i = (caseStudyLifetimesNat i : ℝ) := rfl

private lemma caseStudyLifetimesNat_succ (i : Fin 35) :
    caseStudyLifetimesNat i.castSucc < caseStudyLifetimesNat i.succ := by
  fin_cases i <;> decide

/-- The 36 appliance failure lifetimes are strictly increasing. -/
theorem caseStudyLifetimes_strictMono : StrictMono caseStudyLifetimes := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  rw [caseStudyLifetimes_eq_nat, caseStudyLifetimes_eq_nat]
  exact_mod_cast caseStudyLifetimesNat_succ i

/-- Every appliance failure lifetime in `caseStudyLifetimes` is strictly positive. -/
theorem caseStudyLifetimes_pos (i : Fin 36) : 0 < caseStudyLifetimes i := by
  rw [caseStudyLifetimes_eq_nat i]
  have h : 0 < caseStudyLifetimesNat i := by fin_cases i <;> decide
  exact_mod_cast h

/-- First `n` appliance lifetimes extracted from `caseStudyLifetimes` (`n ≤ 36`). -/
def caseStudySubsample (n : ℕ) (hn : n ≤ 36) : Fin n → ℝ :=
  fun i ↦ caseStudyLifetimes ⟨i.1, lt_of_lt_of_le i.2 hn⟩

/-- Definitional expansion of `Papers.arxiv_2311_16693.caseStudySubsample`. -/
theorem caseStudySubsample_def (n : ℕ) (hn : n ≤ 36) (i : Fin n) :
    caseStudySubsample n hn i = caseStudyLifetimes ⟨i.1, lt_of_lt_of_le i.2 hn⟩ := rfl

private lemma caseStudySubsample_monotone (n : ℕ) (hn : n ≤ 36) :
    Monotone (caseStudySubsample n hn) := by
  intro i j hij
  exact caseStudyLifetimes_strictMono.monotone (Fin.mk_le_mk.mpr hij)

private lemma caseStudySubsample_eq_nat (n : ℕ) (hn : n ≤ 36) (i : Fin n) :
    caseStudySubsample n hn i = (caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 hn⟩ : ℝ) :=
  caseStudyLifetimes_eq_nat ⟨i.1, lt_of_lt_of_le i.2 hn⟩

/-- For the Section 4 SEL case study (`n = 31`, `γ = 9`, `T = 2000`), the observed failure count
is `D = 9` (Data type I). -/
theorem caseStudy_sel_failureCount :
    hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) = 9 := by
  have hcard : #{i : Fin 31 | caseStudySubsample 31 (by omega) i ≤ 2000} = 13 := by
    have hnat : ∀ i : Fin 31, (caseStudySubsample 31 (by omega) i ≤ 2000 ↔
        caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ ≤ 2000) := fun i ↦ by
      rw [caseStudySubsample_eq_nat]; exact_mod_cast Iff.rfl
    have hfilt : (Finset.univ.filter fun i : Fin 31 ↦
        caseStudySubsample 31 (by omega) i ≤ 2000) =
        Finset.univ.filter fun i : Fin 31 ↦
          caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ ≤ 2000 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnat i]
    rw [hfilt]; decide
  rw [hybridFailureCount_def, hcard]
  decide

/-- For the Section 4 SEL case study (`n = 31`, `γ = 9`, `T = 2000`), the termination time is
`T* = 1062` (`X_{9,31}`). -/
theorem caseStudy_sel_terminationTime :
    hybridTerminationTime 9 2000 (caseStudySubsample 31 (by omega)) = 1062 := by
  rw [hybridTerminationTime_eq_orderStatistic_of_le (by omega) (by omega)
      caseStudy_sel_failureCount,
    TauCeti.orderStatistic_def,
    Tuple.sort_eq_refl_iff_monotone.mpr (caseStudySubsample_monotone 31 (by omega))]
  simp [caseStudySubsample_eq_nat, caseStudyLifetimesNat]

/-- For the Section 4 SEL case study (`n = 31`, `γ = 9`, `T = 2000`), the total time on test is
`W = 27067`. -/
theorem caseStudy_sel_totalTimeOnTest :
    hybridTotalTimeOnTest 9 2000 (caseStudySubsample 31 (by omega)) = 27067 := by
  have hnat : (∑ i : Fin 31,
      min (caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) 1062) = 27067 := by
    decide
  rw [hybridTotalTimeOnTest_def, caseStudy_sel_terminationTime]
  have hcongr : (∑ i : Fin 31, min (caseStudySubsample 31 (by omega) i) (1062 : ℝ)) =
      ((∑ i : Fin 31,
        min (caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) 1062 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [caseStudySubsample_eq_nat]
    exact_mod_cast rfl
  rw [hcongr, hnat]
  norm_num

/-- For the Section 4 SEL case study (`n = 31`, `γ = 9`, `T = 2000`), the conditional MLE is
`27067 / 9`. -/
theorem caseStudy_sel_condMLE :
    hybridExpCondMLE 9 2000 (caseStudySubsample 31 (by omega)) = 27067 / 9 := by
  rw [hybridExpCondMLE_of_count_ne_zero (by rw [caseStudy_sel_failureCount]; omega),
    caseStudy_sel_failureCount, caseStudy_sel_totalTimeOnTest]
  norm_num

/-- For the Section 4 SEL case study (`n = 31`, `γ = 9`, `T = 2000`, `a = 5 / 4`, `b = 5 / 2`), the
SEL Bayesian estimate equals `36091 / 14` (`≈ 2577.928571...`, matching `2577.9286`). -/
theorem caseStudy_sel_estimate :
    hybridSelEstimate (hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ)
        (5 / 4) (5 / 2) 9 2000 (caseStudySubsample 31 (by omega)) = 36091 / 14 := by
  rw [hybridSelEstimate_def, selTransform_eq, caseStudy_sel_failureCount, caseStudy_sel_condMLE]
  norm_num

/-- Numerical verification of `2577.9285 < 36091 / 14 < 2577.9286` and lot acceptance `≥ 2065` for
the Section 4 SEL case study (`t₂ = 2065`, `line 556`). -/
theorem caseStudy_sel_accept :
    (2577.9285 : ℝ) <
      hybridSelEstimate (hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ)
        (5 / 4) (5 / 2) 9 2000 (caseStudySubsample 31 (by omega)) ∧
      hybridSelEstimate (hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ)
        (5 / 4) (5 / 2) 9 2000 (caseStudySubsample 31 (by omega)) < 2577.9286 ∧
      (2065 : ℝ) ≤
        hybridSelEstimate (hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ)
          (5 / 4) (5 / 2) 9 2000 (caseStudySubsample 31 (by omega)) := by
  rw [caseStudy_sel_estimate]
  norm_num

/-- Squared-error Bayes optimality instantiation on the Section 4 SEL case study posterior
`InvGamma(9 + 5/2, 9 * (27067/9) + 5/4)`. -/
theorem caseStudy_sel_optimal (c : ℝ) :
    ∫ θ, sqErrorLoss θ
        (hybridSelEstimate (hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ)
          (5 / 4) (5 / 2) 9 2000 (caseStudySubsample 31 (by omega)))
        ∂TauCeti.Probability.inverseGammaMeasure
          ((hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ) + 5 / 2)
          ((hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ) *
            hybridExpCondMLE 9 2000 (caseStudySubsample 31 (by omega)) + 5 / 4) ≤
      ∫ θ, sqErrorLoss θ c
        ∂TauCeti.Probability.inverseGammaMeasure
          ((hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ) + 5 / 2)
          ((hybridFailureCount 9 2000 (caseStudySubsample 31 (by omega)) : ℝ) *
            hybridExpCondMLE 9 2000 (caseStudySubsample 31 (by omega)) + 5 / 4) := by
  rw [hybridSelEstimate_eq_selHybridEstimate]
  refine selHybridEstimate_optimal_sqErrorLoss ?_ ?_ c
  · rw [caseStudy_sel_failureCount, caseStudy_sel_condMLE]; norm_num
  · rw [caseStudy_sel_failureCount]; norm_num

/-- For the Section 4 Linex case study (`n = 27`, `γ = 11`, `T = 2000`), the observed failure count
is `D = 11` (Data type I). -/
theorem caseStudy_linex_failureCount :
    hybridFailureCount 11 2000 (caseStudySubsample 27 (by omega)) = 11 := by
  have hcard : #{i : Fin 27 | caseStudySubsample 27 (by omega) i ≤ 2000} = 13 := by
    have hnat : ∀ i : Fin 27, (caseStudySubsample 27 (by omega) i ≤ 2000 ↔
        caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ ≤ 2000) := fun i ↦ by
      rw [caseStudySubsample_eq_nat]; exact_mod_cast Iff.rfl
    have hfilt : (Finset.univ.filter fun i : Fin 27 ↦
        caseStudySubsample 27 (by omega) i ≤ 2000) =
        Finset.univ.filter fun i : Fin 27 ↦
          caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ ≤ 2000 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnat i]
    rw [hfilt]; decide
  rw [hybridFailureCount_def, hcard]
  decide

/-- For the Section 4 Linex case study (`n = 27`, `γ = 11`, `T = 2000`), the termination time is
`T* = 1594` (`X_{11,27}`). -/
theorem caseStudy_linex_terminationTime :
    hybridTerminationTime 11 2000 (caseStudySubsample 27 (by omega)) = 1594 := by
  rw [hybridTerminationTime_eq_orderStatistic_of_le (by omega) (by omega)
      caseStudy_linex_failureCount,
    TauCeti.orderStatistic_def,
    Tuple.sort_eq_refl_iff_monotone.mpr (caseStudySubsample_monotone 27 (by omega))]
  simp [caseStudySubsample_eq_nat, caseStudyLifetimesNat]

/-- For the Section 4 Linex case study (`n = 27`, `γ = 11`, `T = 2000`), the total time on test is
`W = 31968`. -/
theorem caseStudy_linex_totalTimeOnTest :
    hybridTotalTimeOnTest 11 2000 (caseStudySubsample 27 (by omega)) = 31968 := by
  have hnat : (∑ i : Fin 27,
      min (caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) 1594) = 31968 := by
    decide
  rw [hybridTotalTimeOnTest_def, caseStudy_linex_terminationTime]
  have hcongr : (∑ i : Fin 27, min (caseStudySubsample 27 (by omega) i) (1594 : ℝ)) =
      ((∑ i : Fin 27,
        min (caseStudyLifetimesNat ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) 1594 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [caseStudySubsample_eq_nat]
    exact_mod_cast rfl
  rw [hcongr, hnat]
  norm_num

/-- For the Section 4 Linex case study (`n = 27`, `γ = 11`, `T = 2000`), the conditional MLE is
`31968 / 11`. -/
theorem caseStudy_linex_condMLE :
    hybridExpCondMLE 11 2000 (caseStudySubsample 27 (by omega)) = 31968 / 11 := by
  rw [hybridExpCondMLE_of_count_ne_zero (by rw [caseStudy_linex_failureCount]; omega),
    caseStudy_linex_failureCount, caseStudy_linex_totalTimeOnTest]
  norm_num

/-- Exact closed form of the Section 4 Linex case study estimate (`n = 27`, `γ = 11`, `T = 2000`,
`c = 1/2`, `a = 5/4`, `b = 5/2`): `31968 / 11 - 2 * Real.log (1024072955 / 10648)`. -/
theorem caseStudy_linex_logArg_eq :
    hybridLinexEstimate (hybridFailureCount 11 2000 (caseStudySubsample 27 (by omega)) : ℝ)
        (5 / 4) (5 / 2) (1 / 2) 11 2000 (caseStudySubsample 27 (by omega)) =
      31968 / 11 - 2 * Real.log (1024072955 / 10648) := by
  rw [hybridLinexEstimate_def, linexTransform_eq, caseStudy_linex_failureCount,
    caseStudy_linex_condMLE]
  norm_num

/-- Verified bounds `2883.2339 < hybridLinexEstimate < 2883.2340` for the Section 4 Linex case
study (`line 557`), confirming the printed `2883.2339` (truncated from `2883.233965...`) and lot
acceptance `≥ 2157` (`t₂ = 2157`). -/
theorem caseStudy_linex_estimate_bounds :
    (2883.2339 : ℝ) <
      hybridLinexEstimate (hybridFailureCount 11 2000 (caseStudySubsample 27 (by omega)) : ℝ)
        (5 / 4) (5 / 2) (1 / 2) 11 2000 (caseStudySubsample 27 (by omega)) ∧
      hybridLinexEstimate (hybridFailureCount 11 2000 (caseStudySubsample 27 (by omega)) : ℝ)
        (5 / 4) (5 / 2) (1 / 2) 11 2000 (caseStudySubsample 27 (by omega)) < 2883.2340 ∧
      (2157 : ℝ) ≤
        hybridLinexEstimate (hybridFailureCount 11 2000 (caseStudySubsample 27 (by omega)) : ℝ)
          (5 / 4) (5 / 2) (1 / 2) 11 2000 (caseStudySubsample 27 (by omega)) := by
  rw [caseStudy_linex_logArg_eq]
  let xLo : ℝ := 47391 / 100000
  let xHi : ℝ := 47395 / 100000
  have hlo_ub : Real.exp xLo < 1024072955 / 10648 / Real.exp 1 ^ 11 := by
    have hrem := Real.exp_bound' (x := xLo) (by norm_num [xLo]) (by norm_num [xLo])
      (n := 6) (by decide)
    have hsum6 : (∑ m ∈ Finset.range 6, xLo ^ m / (m.factorial : ℝ)) +
        xLo ^ 6 * ((6 : ℕ) + 1) / ((6 : ℕ).factorial * (6 : ℕ)) <
        1024072955 / 10648 / (2.7182818286 : ℝ) ^ 11 := by
      norm_num [xLo, Finset.sum_range_succ, Nat.factorial]
    have hexp11 : Real.exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
    have hdiv_lt : 1024072955 / 10648 / (2.7182818286 : ℝ) ^ 11 <
        1024072955 / 10648 / Real.exp 1 ^ 11 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos (Real.exp_pos 1) 11) hexp11
    exact (hrem.trans_lt hsum6).trans hdiv_lt
  have hhi_lb : 1024072955 / 10648 / Real.exp 1 ^ 11 < Real.exp xHi := by
    have hsum6 := Real.sum_le_exp_of_nonneg (x := xHi) (by norm_num [xHi]) 6
    have hexp11 : (2.7182818283 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by omega)
    have hdiv_lt : 1024072955 / 10648 / Real.exp 1 ^ 11 <
        1024072955 / 10648 / (2.7182818283 : ℝ) ^ 11 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hexp11
    have hcmp : 1024072955 / 10648 / (2.7182818283 : ℝ) ^ 11 <
        ∑ m ∈ Finset.range 6, xHi ^ m / (m.factorial : ℝ) := by
      norm_num [xHi, Finset.sum_range_succ, Nat.factorial]
    exact (hdiv_lt.trans hcmp).trans_le hsum6
  have hexp_split : ∀ t : ℝ, Real.exp (11 + t) = Real.exp 1 ^ 11 * Real.exp t := fun t ↦ by
    rw [Real.exp_add, show Real.exp 11 = Real.exp 1 ^ 11 by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]]
  have hlog_lo : 11 + xLo < Real.log (1024072955 / 10648) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), hexp_split]
    exact (mul_lt_mul_of_pos_left hlo_ub (pow_pos (Real.exp_pos 1) 11)).trans_eq
      (mul_div_cancel₀ _ (pow_pos (Real.exp_pos 1) 11).ne')
  have hlog_hi : Real.log (1024072955 / 10648) < 11 + xHi := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), hexp_split]
    exact (mul_div_cancel₀ _ (pow_pos (Real.exp_pos 1) 11).ne').symm.trans_lt
      (mul_lt_mul_of_pos_left hhi_lb (pow_pos (Real.exp_pos 1) 11))
  dsimp only [xLo, xHi] at hlog_lo hlog_hi
  refine ⟨by linarith, by linarith, by linarith⟩

end CaseStudy

/-! ### Section 4 Tables 1--4 Feasibility and Discrepancy Theorems (lines 402--539) -/

section TableChecks

/-- Helper: any threshold pair with `t₂ ≤ t₁` fails `IsFeasibleSELPlan`. -/
theorem not_isFeasibleSELPlan_of_le (n γ : ℕ) (T ϑA ϑU d a b α β : ℝ) {t₁ t₂ : ℝ}
    (hle : t₂ ≤ t₁) : ¬ IsFeasibleSELPlan n γ T ϑA ϑU d a b α β t₁ t₂ :=
  fun h ↦ not_lt_of_ge hle h.2.2.2.1

/-- Helper: any threshold pair with `t₂ ≤ t₁` fails `IsFeasibleLinexPlan`. -/
theorem not_isFeasibleLinexPlan_of_le (n γ : ℕ) (T ϑA ϑU d a b c α β : ℝ) {t₁ t₂ : ℝ}
    (hle : t₂ ≤ t₁) : ¬ IsFeasibleLinexPlan n γ T ϑA ϑU d a b c α β t₁ t₂ :=
  fun h ↦ not_lt_of_ge hle h.2.2.2.1

/-- `Tab:SEL` row 3 (`line 419`): `t₁ = 146.3421 > 146.3394 = t₂` violates `t₁ < t₂`. -/
theorem not_isFeasibleSELPlan_tabSEL_row3 (d : ℝ) :
    ¬ IsFeasibleSELPlan 26 25 100 200 100 d (5 / 4) (5 / 2) (1 / 100) (1 / 100)
      146.3421 146.3394 :=
  not_isFeasibleSELPlan_of_le _ _ _ _ _ _ _ _ _ _ (by norm_num)

/-- `Tab:SEL` row 4 (`line 421`): `t₁ = 313.5638 = t₂` violates `t₁ < t₂`. -/
theorem not_isFeasibleSELPlan_tabSEL_row4 (d : ℝ) :
    ¬ IsFeasibleSELPlan 26 21 50 500 200 d (5 / 4) (5 / 2) (5 / 100) (5 / 100)
      313.5638 313.5638 :=
  not_isFeasibleSELPlan_of_le _ _ _ _ _ _ _ _ _ _ (by norm_num)

/-- `Tab:SEL` row 8 (`line 429`): `t₁ = 311.1179 = t₂` violates `t₁ < t₂`. -/
theorem not_isFeasibleSELPlan_tabSEL_row8 (d : ℝ) :
    ¬ IsFeasibleSELPlan 19 14 100 500 200 d (5 / 4) (5 / 2) (1 / 100) (5 / 100)
      311.1179 311.1179 :=
  not_isFeasibleSELPlan_of_le _ _ _ _ _ _ _ _ _ _ (by norm_num)

/-- `Tab:LL1` row 7 (`line 469`, `c = 0.5`): `t₁ = 367.4918 = t₂` violates `t₁ < t₂`. -/
theorem not_isFeasibleLinexPlan_tabLL1_row7 (d : ℝ) :
    ¬ IsFeasibleLinexPlan 39 22 100 500 200 d (5 / 4) (5 / 2) (1 / 2) (5 / 100) (5 / 100)
      367.4918 367.4918 :=
  not_isFeasibleLinexPlan_of_le _ _ _ _ _ _ _ _ _ _ _ (by norm_num)

/-- `Tab:LL2` row 4 (`line 505`, `c = -0.5`): `t₁ = 400.025 > 400.0248 = t₂` violates `t₁ < t₂`. -/
theorem not_isFeasibleLinexPlan_tabLL2_row4 (d : ℝ) :
    ¬ IsFeasibleLinexPlan 25 12 50 500 200 d (5 / 4) (5 / 2) (-1 / 2) (5 / 100) (5 / 100)
      400.025 400.0248 :=
  not_isFeasibleLinexPlan_of_le _ _ _ _ _ _ _ _ _ _ _ (by norm_num)

/-- `Tab:LL2` row 5 (`line 507`, `c = -0.5`): `t₁ = 396.9158 = t₂` violates `t₁ < t₂`. -/
theorem not_isFeasibleLinexPlan_tabLL2_row5 (d : ℝ) :
    ¬ IsFeasibleLinexPlan 26 15 50 500 200 d (5 / 4) (5 / 2) (-1 / 2) (1 / 100) (5 / 100)
      396.9158 396.9158 :=
  not_isFeasibleLinexPlan_of_le _ _ _ _ _ _ _ _ _ _ _ (by norm_num)

private lemma measureReal_card_le_compl_le {n γ : ℕ} (hγ₁ : 1 ≤ γ) {θ t : ℝ} (hθ : 0 < θ)
    (ht0 : 0 ≤ t) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹
    μ.real {x : Fin n → ℝ | (#{i : Fin n | x i ≤ t} : ℝ) < (γ : ℝ)}ᶜ ≤
      (n : ℝ) * t / ((γ : ℝ) * θ) := by
  intro μ
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ := isProbabilityMeasure_expMeasure hr
  have hlaw : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ ↦ x i) (expMeasure θ⁻¹) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  let N : (Fin n → ℝ) → ℝ := fun x ↦ (#{i : Fin n | x i ≤ t} : ℝ)
  have hN_sum : N = fun x ↦ ∑ i : Fin n, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i) := by
    ext x; simp only [N, Set.indicator_apply, Set.mem_Iic, Finset.sum_boole]
  have hN_int : Integrable N μ := by
    rw [hN_sum]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_const (1 : ℝ)).indicator ((measurable_pi_apply i) measurableSet_Iic)
  have hN_integral : ∫ x, N x ∂μ ≤ (n : ℝ) * (t / θ) := by
    have hsum_int : ∫ x, (∑ i : Fin n, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i)) ∂μ =
        ∑ i : Fin n, ∫ x, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i) ∂μ :=
      integral_finsetSum _ fun i _ ↦
        (integrable_const (1 : ℝ)).indicator ((measurable_pi_apply i) measurableSet_Iic)
    rw [hN_sum, hsum_int]
    have hterm : ∀ i : Fin n,
        ∫ x : Fin n → ℝ, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i) ∂μ ≤ t / θ := by
      intro i
      have hmap : ∫ x : Fin n → ℝ, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i) ∂μ =
          ∫ y : ℝ, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) y ∂expMeasure θ⁻¹ := by
        rw [← (hlaw i).map_eq]; symm
        exact integral_map (measurable_pi_apply i).aemeasurable
          (aestronglyMeasurable_one.indicator measurableSet_Iic)
      rw [hmap, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
        ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
        TauCeti.Probability.measureReal_Ioi_expMeasure hr t, ite_eq_left ht0,
        show -(θ⁻¹ * t) = -(t / θ) by ring]
      linarith [Real.add_one_le_exp (-(t / θ))]
    calc
      ∑ i : Fin n, ∫ x, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i) ∂μ
        ≤ ∑ _i : Fin n, (t / θ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * (t / θ) := by simp
  have hS_eq : {x : Fin n → ℝ | N x < (γ : ℝ)}ᶜ = {x | (γ : ℝ) ≤ N x} := by ext x; simp
  have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ₁
  rw [hS_eq, le_div_iff₀ (mul_pos hγ_pos hθ)]
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ Nat.cast_nonneg _)
    hN_int (γ : ℝ)
  calc
    μ.real {x | (γ : ℝ) ≤ N x} * ((γ : ℝ) * θ) = (γ : ℝ) * μ.real {x | (γ : ℝ) ≤ N x} * θ := by
      ring
    _ ≤ (∫ x, N x ∂μ) * θ := mul_le_mul_of_nonneg_right hm hθ.le
    _ ≤ ((n : ℝ) * (t / θ)) * θ := mul_le_mul_of_nonneg_right hN_integral hθ.le
    _ = (n : ℝ) * t := by field_simp [hθ.ne']

private lemma hybridExpCondMLE_ge_of_card_lt {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t ≤ T) {x : Fin n → ℝ}
    (hxS : #{i : Fin n | x i ≤ t} < γ) (hxD : 1 ≤ hybridFailureCount γ T x)
    (hxP : ∀ i : Fin n, 0 < x i) :
    (((n - γ + 1 : ℕ) : ℝ) * t / (γ : ℝ)) ≤ hybridExpCondMLE γ T x := by
  have hx_gt : t < TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x := by
    rw [← not_le, TauCeti.orderStatistic_le_iff]
    change ¬ (γ - 1 < #{i : Fin n | x i ≤ t})
    omega
  have hTstar : t ≤ hybridTerminationTime γ T x := by
    rw [hybridTerminationTime_eq_min hγ₁ hγn]
    exact le_min htT hx_gt.le
  have hTstar_nn : 0 ≤ hybridTerminationTime γ T x :=
    hybridTerminationTime_nonneg hT.le fun i ↦ (hxP i).le
  have hbig : n - γ + 1 ≤ #{i : Fin n | t ≤ x i} := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ x i ≤ t)
    rw [Finset.card_fin] at htot
    have hsub : Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≤ t) ⊆
        Finset.univ.filter (fun i : Fin n ↦ t ≤ x i) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi ⊢
      exact hi.le
    have hle := Finset.card_le_card hsub
    omega
  have hW_ge : ((n - γ + 1 : ℕ) : ℝ) * t ≤ hybridTotalTimeOnTest γ T x := by
    rw [hybridTotalTimeOnTest_def]
    have h1 : ((n - γ + 1 : ℕ) : ℝ) * t ≤ (#{i : Fin n | t ≤ x i} : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) ht0
    have h2 : (#{i : Fin n | t ≤ x i} : ℝ) * t =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ t ≤ x i), t := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ t ≤ x i), t) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ t ≤ x i),
          min (x i) (hybridTerminationTime γ T x) :=
      Finset.sum_le_sum fun i hi ↦ le_min (Finset.mem_filter.mp hi).2 hTstar
    have h4 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ t ≤ x i),
          min (x i) (hybridTerminationTime γ T x)) ≤
        ∑ i : Fin n, min (x i) (hybridTerminationTime γ T x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
        le_min (hxP i).le hTstar_nn
    exact h1.trans (h2.trans_le (h3.trans h4))
  have hD_le : (hybridFailureCount γ T x : ℝ) ≤ (γ : ℝ) := by
    exact_mod_cast hybridFailureCount_le_gamma γ T x
  have hD_cast_pos : (0 : ℝ) < (hybridFailureCount γ T x : ℝ) := by exact_mod_cast hxD
  rw [hybridExpCondMLE_of_count_ne_zero (by omega)]
  calc
    (((n - γ + 1 : ℕ) : ℝ) * t / (γ : ℝ))
      ≤ ((n - γ + 1 : ℕ) : ℝ) * t / (hybridFailureCount γ T x : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht0) hD_cast_pos hD_le
    _ ≤ hybridTotalTimeOnTest γ T x / (hybridFailureCount γ T x : ℝ) :=
        div_le_div_of_nonneg_right hW_ge hD_cast_pos.le

/-- Quantitative Markov lower bound on `childsMleMean n γ T θ` for any `0 ≤ t ≤ T`:
`((n - γ + 1) * t / γ) * (1 - n * t / (γ * θ) - (1 + T / θ)⁻¹ ^ n) ≤ childsMleMean n γ T θ`. -/
theorem childsMleMean_ge_markov {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) {T θ t : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (((n - γ + 1 : ℕ) : ℝ) * t / (γ : ℝ)) *
        (1 - (n : ℝ) * t / ((γ : ℝ) * θ) - (1 + T / θ)⁻¹ ^ n) ≤
      childsMleMean n γ T θ := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ := isProbabilityMeasure_expMeasure hr
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹
  let E : Set (Fin n → ℝ) := {x | 1 ≤ hybridFailureCount γ T x}
  have hE_eq : E = hybridObsEvent n γ T := (hybridObsEvent_def n γ T).symm
  have hμ_E_ne : μ E ≠ 0 := by
    rw [hE_eq]; exact measure_hybridObsEvent_ne_zero hγ₁ hγn hT hθ
  have _ : IsProbabilityMeasure (μ[| E]) := cond_isProbabilityMeasure hμ_E_ne
  have hindep : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) μ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ ↦ x i) (expMeasure θ⁻¹) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hmle_eq : ∫ x, hybridExpCondMLE γ T x ∂(μ[| E]) = childsMleMean n γ T θ :=
    cond_integral_hybridExpCondMLE_eq_childsMleMean hγ₁ hγn hT hθ hindep hlaw
  have hmle_int : Integrable (hybridExpCondMLE γ T) (μ[| E]) := by
    have hcl := cond_hasLaw_hybridExpCondMLE (T := T) hγ₁ hγn hT hθ hindep hlaw
    refine (integrable_map_measure aestronglyMeasurable_id hcl.aemeasurable).mp ?_
    rw [hcl.map_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_childsMlePDF n γ T θ).aemeasurable
      (ae_of_all _ (childsMlePDF_nonneg hγ₁ hγn hT hθ))]
    simpa only [id_eq, smul_eq_mul, mul_comm] using integrable_mul_childsMlePDF n γ hγ₁ T hθ
  have hpos_ae : ∀ᵐ x ∂μ, ∀ i : Fin n, 0 < x i :=
    ae_all_iff.mpr fun i ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw i)
  have hmle_nn_ae : ∀ᵐ x ∂(μ[| E]), 0 ≤ hybridExpCondMLE γ T x := by
    filter_upwards [cond_absolutelyContinuous hpos_ae] with x hx
    exact hybridExpCondMLE_nonneg hT.le fun i ↦ (hx i).le
  let S : Set (Fin n → ℝ) := {x | (#{i : Fin n | x i ≤ t} : ℝ) < (γ : ℝ)}
  have hS_compl := measureReal_card_le_compl_le (n := n) hγ₁ hθ ht0
  have hEc_le : μ.real Eᶜ ≤ (1 + T / θ)⁻¹ ^ n := by
    have hcomp : μ.real Eᶜ = Real.exp (-T / θ) ^ n := by
      have hm := measureReal_hybridObsEvent_eq (n := n) (γ := γ) hγ₁ hT.le hθ
      rw [hE_eq, probReal_compl_eq_one_sub (measurableSet_hybridObsEvent n γ T)]
      change 1 - (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).real (hybridObsEvent n γ T) = _
      rw [hm]; ring
    rw [hcomp]
    have hexp_le : Real.exp (-T / θ) ≤ (1 + T / θ)⁻¹ := by
      rw [show -T / θ = -(T / θ) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (T / θ)])
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le n
  have hN_meas : Measurable (fun x : Fin n → ℝ ↦ (#{i : Fin n | x i ≤ t} : ℝ)) := by
    rw [show (fun x : Fin n → ℝ ↦ (#{i : Fin n | x i ≤ t} : ℝ)) =
        fun x ↦ ∑ i : Fin n, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (x i) by
      ext x; simp only [Set.indicator_apply, Set.mem_Iic, Finset.sum_boole]]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)
  have hmeas_S : MeasurableSet S := hN_meas measurableSet_Iio
  have hmeas_E : MeasurableSet E := hE_eq ▸ measurableSet_hybridObsEvent n γ T
  have hSE_real : 1 - (n : ℝ) * t / ((γ : ℝ) * θ) - (1 + T / θ)⁻¹ ^ n ≤ μ.real (S ∩ E) := by
    have hunion : (S ∩ E)ᶜ = Sᶜ ∪ Eᶜ := Set.compl_inter S E
    have hcomp := probReal_compl_eq_one_sub (hmeas_S.inter hmeas_E) (μ := μ)
    have hsub := measureReal_union_le (μ := μ) Sᶜ Eᶜ
    rw [← hunion] at hsub
    linarith
  let Ppos : Set (Fin n → ℝ) := {x | ∀ i : Fin n, 0 < x i}
  have hSE_cond : 1 - (n : ℝ) * t / ((γ : ℝ) * θ) - (1 + T / θ)⁻¹ ^ n ≤
      (μ[| E]).real (S ∩ E ∩ Ppos) := by
    have hEq_set : (S ∩ E ∩ Ppos : Set (Fin n → ℝ)) =ᵐ[μ] (S ∩ E : Set (Fin n → ℝ)) := by
      filter_upwards [hpos_ae] with x hx; simp [Ppos, hx]
    have hSE_eq : μ.real (S ∩ E ∩ Ppos) = μ.real (S ∩ E) := by
      simp only [measureReal_def, measure_congr hEq_set]
    refine hSE_real.trans ?_
    have hE_pos : 0 < μ.real E := by
      rw [hE_eq]; exact measureReal_hybridObsEvent_pos hγ₁ hγn hT hθ
    rw [← hSE_eq, measureReal_def, measureReal_def,
      ProbabilityTheory.cond_apply hmeas_E (μ := μ) (S ∩ E ∩ Ppos),
      show E ∩ (S ∩ E ∩ Ppos) = S ∩ E ∩ Ppos by ext x; simp only [Set.mem_inter_iff]; tauto,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      show (μ.real E)⁻¹ * μ.real (S ∩ E ∩ Ppos) = μ.real (S ∩ E ∩ Ppos) / μ.real E from by ring,
      le_div_iff₀ hE_pos]
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  let c : ℝ := (((n - γ + 1 : ℕ) : ℝ) * t / (γ : ℝ))
  have hc_sub : S ∩ E ∩ Ppos ⊆ {x | c ≤ hybridExpCondMLE γ T x} := by
    rintro x ⟨⟨hxS, hxE⟩, hxP⟩
    exact hybridExpCondMLE_ge_of_card_lt hγ₁ hγn hT ht0 htT
      (by exact_mod_cast (by simpa [S] using hxS : (#{i : Fin n | x i ≤ t} : ℝ) < γ))
      (by rwa [hE_eq, mem_hybridObsEvent_iff] at hxE) hxP
  have hmeas_ge : (μ[| E]).real (S ∩ E ∩ Ppos) ≤
      (μ[| E]).real {x | c ≤ hybridExpCondMLE γ T x} := measureReal_mono hc_sub
  have hm := mul_meas_ge_le_integral_of_nonneg hmle_nn_ae hmle_int c
  rw [hmle_eq] at hm
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  calc
    c * (1 - (n : ℝ) * t / ((γ : ℝ) * θ) - (1 + T / θ)⁻¹ ^ n)
      ≤ c * (μ[| E]).real {x | c ≤ hybridExpCondMLE γ T x} :=
        mul_le_mul_of_nonneg_left (hSE_cond.trans hmeas_ge) hc_nn
    _ ≤ childsMleMean n γ T θ := hm

/-- `Tab:SEL` row 10 (`line 433`, `n = 62`, `γ = 16`, `T = 1000`, `ϑ_A = 3000`, `a = 5/4`,
`b = 5/2`, `C = 1`): for every `d ≥ 8` (in particular `d = γ = 16`) and every `t₁ ≤ t₂`,
`selExpectedTestingCost` strictly exceeds the printed value `475.5810`. -/
theorem selExpectedTestingCost_tabSEL_row10_gt {d t₁ t₂ : ℝ} (hd : 8 ≤ d) (ht : t₁ ≤ t₂) :
    (475.5810 : ℝ) < selExpectedTestingCost 1 62 16 1000 3000 d (5 / 4) (5 / 2) t₁ t₂ := by
  have hm_ge := childsMleMean_ge_markov (n := 62) (γ := 16) (T := 1000) (θ := 3000) (t := 387)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm_lb : (568 : ℝ) < childsMleMean 62 16 1000 3000 := by
    have hnum : (568 : ℝ) < (((62 - 16 + 1 : ℕ) : ℝ) * 387 / (16 : ℝ)) *
        (1 - (62 : ℝ) * 387 / ((16 : ℝ) * 3000) - (1 + (1000 : ℝ) / 3000)⁻¹ ^ 62) := by
      norm_num
    exact hnum.trans_le hm_ge
  have hmean_gt : (476 : ℝ) < selApproxMean 62 16 1000 3000 d (5 / 4) (5 / 2) := by
    rw [selApproxMean_eq, lt_div_iff₀ (by linarith)]
    nlinarith
  have hvar_pos : 0 < selApproxVar 62 16 1000 3000 d (5 / 2) :=
    selApproxVar_pos (by linarith) (by linarith) (childsMleVar_pos (by omega) (by omega)
      (by norm_num) (by norm_num))
  have hle := mul_le_expectedTestingCost (C := 1) (μA := selApproxMean 62 16 1000 3000 d (5 / 4)
    (5 / 2)) (by norm_num) (by linarith) (Real.toNNReal_pos.2 hvar_pos).ne' ht
  rw [← selExpectedTestingCost_def] at hle
  linarith

/-- `Tab:SEL` row 11 (`line 435`, `n = 92`, `γ = 10`, `T = 1000`, `ϑ_A = 3000`, `a = 5/4`,
`b = 5/2`, `C = 1`): for every `d ≥ 4` (in particular `d = γ = 10`) and every `t₁ ≤ t₂`,
`selExpectedTestingCost` strictly exceeds the printed value `480.9310`. -/
theorem selExpectedTestingCost_tabSEL_row11_gt {d t₁ t₂ : ℝ} (hd : 4 ≤ d) (ht : t₁ ≤ t₂) :
    (480.9310 : ℝ) < selExpectedTestingCost 1 92 10 1000 3000 d (5 / 4) (5 / 2) t₁ t₂ := by
  have hm_ge := childsMleMean_ge_markov (n := 92) (γ := 10) (T := 1000) (θ := 3000) (t := 163)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm_lb : (676 : ℝ) < childsMleMean 92 10 1000 3000 := by
    have hnum : (676 : ℝ) < (((92 - 10 + 1 : ℕ) : ℝ) * 163 / (10 : ℝ)) *
        (1 - (92 : ℝ) * 163 / ((10 : ℝ) * 3000) - (1 + (1000 : ℝ) / 3000)⁻¹ ^ 92) := by
      norm_num
    exact hnum.trans_le hm_ge
  have hmean_gt : (481 : ℝ) < selApproxMean 92 10 1000 3000 d (5 / 4) (5 / 2) := by
    rw [selApproxMean_eq, lt_div_iff₀ (by linarith)]
    nlinarith
  have hvar_pos : 0 < selApproxVar 92 10 1000 3000 d (5 / 2) :=
    selApproxVar_pos (by linarith) (by linarith) (childsMleVar_pos (by omega) (by omega)
      (by norm_num) (by norm_num))
  have hle := mul_le_expectedTestingCost (C := 1) (μA := selApproxMean 92 10 1000 3000 d (5 / 4)
    (5 / 2)) (by norm_num) (by linarith) (Real.toNNReal_pos.2 hvar_pos).ne' ht
  rw [← selExpectedTestingCost_def] at hle
  linarith

end TableChecks

end Papers.arxiv_2311_16693
