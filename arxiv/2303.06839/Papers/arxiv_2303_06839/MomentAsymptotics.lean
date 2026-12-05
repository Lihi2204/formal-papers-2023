module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06839.GeneralMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Behavior of Normalized Moments for Truncated Distributions

This module formalizes the integration-by-parts representation of normalized rescaled moments,
pointwise convergence of the rescaled truncated cumulative distribution function on the full real
line, and the small-interval and large-interval moment asymptotics (Theorem 2.8) from Section 2.1
of Roberto Vila, Narayanaswamy Balakrishnan, and Raul Matsushita, *"A closed-form expression for
the variance of truncated distribution and its uses"* (`arXiv:2303.06839v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_06839.integral_div_rpow_truncatedMeasure_eq`,
  `Papers.arxiv_2303_06839.integral_div_pow_truncatedMeasure_eq`:
  integration-by-parts representation of $\mathbb{E}[((X - a) / (b - a))^p]$ in terms of
  `truncatedCdf`.
* `Papers.arxiv_2303_06839.tendsto_truncatedCdf_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_cdf_truncatedMeasure_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_truncatedCdf_atTop_of_lt_half`,
  `Papers.arxiv_2303_06839.tendsto_truncatedCdf_atTop_of_half_lt`,
  `Papers.arxiv_2303_06839.tendsto_cdf_truncatedMeasure_atTop`:
  pointwise convergence of the rescaled truncated cumulative distribution function to the uniform
  distribution on $[0, 1]$ as $\ell \to 0^+$ (for all $z \in \mathbb{R}$) and to the Dirac step
  function at $1 / 2$ as $\ell \to \infty$ (for all $z \ne 1 / 2$).
* `Papers.arxiv_2303_06839.tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_integral_div_pow_truncatedMeasure_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_integral_div_rpow_truncatedMeasure_right_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero_of_gt_neg_one`:
  small-interval asymptotic limit $\lim_{\ell \to 0^+} \mathbb{E}[((X - a) / (b - a))^p] =
  1 / (p + 1)$.
* `Papers.arxiv_2303_06839.tendsto_integral_div_rpow_truncatedMeasure_atTop`,
  `Papers.arxiv_2303_06839.tendsto_integral_div_pow_truncatedMeasure_atTop`:
  large-interval asymptotic limit $\lim_{\ell \to \infty} \mathbb{E}[((X - a) / (b - a))^p] =
  1 / 2^p$.

## Source correspondence

* Proof of Theorem 2.8 (`\label{prop-limits}`, lines 545–571) ↔
  `integral_div_rpow_truncatedMeasure_eq`, `integral_div_pow_truncatedMeasure_eq`,
  `tendsto_truncatedCdf_nhdsGT_zero`, `tendsto_cdf_truncatedMeasure_nhdsGT_zero`,
  `tendsto_truncatedCdf_atTop_of_lt_half`, `tendsto_truncatedCdf_atTop_of_half_lt`,
  `tendsto_cdf_truncatedMeasure_atTop`
* Theorem 2.8 (`\label{prop-limits}`, lines 529–586) ↔
  `tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero`,
  `tendsto_integral_div_pow_truncatedMeasure_nhdsGT_zero`,
  `tendsto_integral_div_rpow_truncatedMeasure_right_nhdsGT_zero`,
  `tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero_of_gt_neg_one`,
  `tendsto_integral_div_rpow_truncatedMeasure_atTop`,
  `tendsto_integral_div_pow_truncatedMeasure_atTop`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_06839

/-! ### Normalized rescaled moment representation -/

private theorem intervalIntegrable_rpow_mul_truncatedCdf (G : StieltjesFunction ℝ)
    {a b p : ℝ} (hab : a ≤ b) (hp : 0 < p) :
    IntervalIntegrable
      (fun z : ℝ ↦ z ^ (p - 1) * truncatedCdf G a b (a + z * (b - a))) volume 0 1 := by
  rw [intervalIntegrable_iff]
  have hrpow : IntegrableOn (fun z : ℝ ↦ z ^ (p - 1)) (Set.uIoc 0 1) volume :=
    intervalIntegrable_iff.mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hmono : Monotone (fun z : ℝ ↦ G (a + z * (b - a))) := by
    intro z₁ z₂ hz
    exact G.mono (add_le_add_right (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hab)) a)
  have hcdf_meas : Measurable (fun z : ℝ ↦ truncatedCdf G a b (a + z * (b - a))) :=
    (hmono.measurable.sub measurable_const).div_const (G b - G a)
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ z ^ (p - 1) * truncatedCdf G a b (a + z * (b - a)))
      (volume.restrict (Set.uIoc 0 1)) :=
    hrpow.aestronglyMeasurable.mul hcdf_meas.aestronglyMeasurable
  let M : ℝ := max ‖truncatedCdf G a b a‖ ‖truncatedCdf G a b b‖
  refine (hrpow.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIoc_of_le zero_le_one] using Set.Ioc_subset_Icc_self hz
  have hax : a ≤ a + z * (b - a) :=
    le_add_of_nonneg_right (mul_nonneg hzIcc.1 (sub_nonneg.mpr hab))
  have hxb : a + z * (b - a) ≤ b := by
    calc
      a + z * (b - a) ≤ a + 1 * (b - a) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hzIcc.2 (sub_nonneg.mpr hab)) a
      _ = b := by ring
  have hG1 : G a ≤ G (a + z * (b - a)) := G.mono hax
  have hG2 : G (a + z * (b - a)) ≤ G b := G.mono hxb
  have hlo : truncatedCdf G a b a ≤ truncatedCdf G a b (a + z * (b - a)) := by
    simp only [truncatedCdf_apply]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hG1 (G a))
      (sub_nonneg.mpr (G.mono hab))
  have hhi : truncatedCdf G a b (a + z * (b - a)) ≤ truncatedCdf G a b b := by
    simp only [truncatedCdf_apply]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hG2 (G a))
      (sub_nonneg.mpr (G.mono hab))
  have hbound : ‖truncatedCdf G a b (a + z * (b - a))‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -‖truncatedCdf G a b a‖ ≤ truncatedCdf G a b a := neg_abs_le _
      exact (neg_le_neg (le_max_left _ _)).trans (this.trans hlo)
    · have : truncatedCdf G a b b ≤ ‖truncatedCdf G a b b‖ := le_abs_self _
      exact hhi.trans (this.trans (le_max_right _ _))
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- Exact integration-by-parts representation of the normalized real-power moment
$\mathbb{E}[((X - a) / (b - a))^p]$ of a truncated distribution in terms of `truncatedCdf`. -/
theorem integral_div_rpow_truncatedMeasure_eq (G : StieltjesFunction ℝ) {a b p : ℝ}
    (hab : a < b) (hG : G a < G b) (hp : 0 < p) :
    ∫ x, ((x - a) / (b - a)) ^ p ∂truncatedMeasure G a b =
      1 - p * ∫ z in (0 : ℝ)..1, z ^ (p - 1) * truncatedCdf G a b (a + z * (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hGba : 0 < G b - G a := sub_pos.mpr hG
  have hcongr : (fun x : ℝ ↦ ((x - a) / (b - a)) ^ p) =ᵐ[truncatedMeasure G a b]
      fun x : ℝ ↦ (x - a) ^ p / (b - a) ^ p := by
    rw [EventuallyEq, ae_iff, truncatedMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc]
    have hsub : {x : ℝ | ¬((x - a) / (b - a)) ^ p = (x - a) ^ p / (b - a) ^ p} ∩
        Set.Ioc a b = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hnot hax _
      exact hnot (Real.div_rpow (sub_nonneg.mpr hax.le) hba.le p)
    rw [Set.inter_comm, hsub, measure_empty, mul_zero]
  rw [integral_congr_ae hcongr, integral_div ((b - a) ^ p),
    integral_sub_rpow_truncatedMeasure_of_le G a hab.le hp, sub_self,
    Real.zero_rpow hp.ne', zero_mul, sub_zero]
  have h_cov : shiftedCdfIntegral G a 0 (b - a) p =
      (b - a) ^ p * ∫ z in (0 : ℝ)..1, z ^ (p - 1) * G (a + z * (b - a)) := by
    rw [shiftedCdfIntegral_apply]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun y : ℝ ↦ y ^ (p - 1) * G (y + a)) hba.ne' (a := (0 : ℝ)) (b := 1)
    rw [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [← mul_inv_cancel_left₀ hba.ne' (∫ y in (0 : ℝ)..(b - a), y ^ (p - 1) * G (y + a)),
      ← hcomp]
    have hint_eq : (∫ z in (0 : ℝ)..1, (z * (b - a)) ^ (p - 1) * G (z * (b - a) + a)) =
        (b - a) ^ (p - 1) * ∫ z in (0 : ℝ)..1, z ^ (p - 1) * G (a + z * (b - a)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with z hz
      rw [Set.uIoc_of_le zero_le_one] at hz
      rw [Real.mul_rpow hz.1.le hba.le, add_comm (z * (b - a)) a]
      ring
    rw [hint_eq, ← mul_assoc]
    congr 1
    have hpow := Real.rpow_add hba 1 (p - 1)
    rw [Real.rpow_one, add_sub_cancel] at hpow
    exact hpow.symm
  have h_cdf_int : (∫ z in (0 : ℝ)..1, z ^ (p - 1) * G (a + z * (b - a))) =
      G a / p + (G b - G a) *
        ∫ z in (0 : ℝ)..1, z ^ (p - 1) * truncatedCdf G a b (a + z * (b - a)) := by
    have hrpow_int : IntervalIntegrable (fun z : ℝ ↦ z ^ (p - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcdf_int := intervalIntegrable_rpow_mul_truncatedCdf G hab.le hp
    have hpt : ∀ z : ℝ, z ^ (p - 1) * G (a + z * (b - a)) =
        G a * z ^ (p - 1) +
          (G b - G a) * (z ^ (p - 1) * truncatedCdf G a b (a + z * (b - a))) := by
      intro z
      rw [truncatedCdf_apply]
      field_simp [hGba.ne']
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hrpow_int.const_mul (G a))
      (hcdf_int.const_mul (G b - G a)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, mul_one_div]
  rw [h_cov, h_cdf_int]
  have hbap : (b - a) ^ p ≠ 0 := (Real.rpow_pos_of_pos hba p).ne'
  field_simp [hbap, hGba.ne', hp.ne']
  ring

/-- Exact integration-by-parts representation of the normalized natural-power moment
$\mathbb{E}[((X - a) / (b - a))^p]$ of a truncated distribution in terms of `truncatedCdf`. -/
theorem integral_div_pow_truncatedMeasure_eq (G : StieltjesFunction ℝ) {a b : ℝ} {p : ℕ}
    (hab : a < b) (hG : G a < G b) (hp : 0 < p) :
    ∫ x, ((x - a) / (b - a)) ^ p ∂truncatedMeasure G a b =
      1 - (p : ℝ) * ∫ z in (0 : ℝ)..1, z ^ (p - 1) * truncatedCdf G a b (a + z * (b - a)) := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp1 : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  simpa only [Real.rpow_natCast, hp1] using
    integral_div_rpow_truncatedMeasure_eq G hab hG hp_real

/-! ### Pointwise convergence of the rescaled truncated CDF -/

/-- Directional difference quotient limit `(G (m + c * ℓ) - G m) / ℓ → c * g` as `ℓ → 0⁺`. -/
theorem tendsto_div_sub_nhdsGT_zero {G : ℝ → ℝ} {m g : ℝ}
    (hd : HasDerivAt G g m) (c : ℝ) :
    Tendsto (fun ℓ : ℝ ↦ (G (m + c * ℓ) - G m) / ℓ) (𝓝[>] 0) (𝓝 (c * g)) := by
  have hcomp : HasDerivAt (fun ℓ : ℝ ↦ G (m + c * ℓ)) (g * c) 0 := by
    have hlin : HasDerivAt (fun ℓ : ℝ ↦ m + c * ℓ) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c |>.const_add m
    have hd' : HasDerivAt G g (m + c * 0) := by
      simpa only [mul_zero, add_zero] using hd
    exact hd'.comp (0 : ℝ) hlin
  rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp
  have hne : Tendsto (fun ℓ : ℝ ↦ (G (m + c * ℓ) - G m) / ℓ) (𝓝[≠] 0) (𝓝 (c * g)) := by
    simpa only [smul_eq_mul, zero_add, mul_zero, add_zero, div_eq_inv_mul,
      mul_comm g c] using hcomp
  exact hne.mono_left (nhdsGT_le_nhdsNE 0)

private theorem tendsto_div_symm_diff_nhdsGT_zero {G : ℝ → ℝ} {m g : ℝ}
    (hd : HasDerivAt G g m) :
    Tendsto (fun ℓ : ℝ ↦ (G (m + ℓ) - G (m - ℓ)) / ℓ) (𝓝[>] 0) (𝓝 (2 * g)) := by
  have h1 := tendsto_div_sub_nhdsGT_zero hd 1
  have h2 := tendsto_div_sub_nhdsGT_zero hd (-1)
  have hsub := h1.sub h2
  have hrew : (fun ℓ : ℝ ↦ (G (m + 1 * ℓ) - G m) / ℓ - (G (m + -1 * ℓ) - G m) / ℓ) =
      fun ℓ : ℝ ↦ (G (m + ℓ) - G (m - ℓ)) / ℓ := by
    ext ℓ
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg]
    ring
  rw [hrew] at hsub
  convert hsub using 2
  ring

/-- Eventually as `ℓ → 0⁺`, `0 < ℓ` and `G (m - ℓ) < G (m + ℓ)` whenever `G` has positive
derivative `g > 0` at `m`. -/
theorem eventually_lt_symm_of_hasDerivAt (G : StieltjesFunction ℝ) {m g : ℝ}
    (hd : HasDerivAt G g m) (hg : 0 < g) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < ℓ ∧ G (m - ℓ) < G (m + ℓ) := by
  have hlim := tendsto_div_symm_diff_nhdsGT_zero hd
  have hpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < (G (m + ℓ) - G (m - ℓ)) / ℓ :=
    hlim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hpos] with ℓ hℓ hquot
  refine ⟨hℓ, ?_⟩
  have hsub : 0 < G (m + ℓ) - G (m - ℓ) := by
    have := mul_pos hquot hℓ
    rwa [div_mul_cancel₀ _ (ne_of_gt hℓ)] at this
  linarith

/-- Pointwise convergence of the rescaled truncated cumulative distribution function
`truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))` to the uniform cumulative
distribution function `z` on `[0, 1]` as the semi-range `ℓ → 0⁺`. -/
theorem tendsto_truncatedCdf_nhdsGT_zero (G : StieltjesFunction ℝ) {m g : ℝ}
    (hd : HasDerivAt G g m) (hg : 0 < g) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun ℓ ↦ truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))))
      (𝓝[>] 0) (𝓝 z) := by
  have hnum : Tendsto
      (fun ℓ : ℝ ↦ (G ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))) - G (m - ℓ)) / ℓ)
      (𝓝[>] 0) (𝓝 (2 * z * g)) := by
    have h1 := tendsto_div_sub_nhdsGT_zero hd (2 * z - 1)
    have h2 := tendsto_div_sub_nhdsGT_zero hd (-1)
    have hsub := h1.sub h2
    have hrew : (fun ℓ : ℝ ↦
        (G (m + (2 * z - 1) * ℓ) - G m) / ℓ - (G (m + -1 * ℓ) - G m) / ℓ) =
        fun ℓ : ℝ ↦ (G ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))) - G (m - ℓ)) / ℓ := by
      ext ℓ
      have harg1 : m + (2 * z - 1) * ℓ = (m - ℓ) + z * ((m + ℓ) - (m - ℓ)) := by ring
      have harg2 : m + -1 * ℓ = m - ℓ := by ring
      rw [harg1, harg2]
      ring
    rw [hrew] at hsub
    convert hsub using 2
    ring
  have hden := tendsto_div_symm_diff_nhdsGT_zero hd
  have hdiv := hnum.div hden (by linarith : 2 * g ≠ 0)
  have hval : 2 * z * g / (2 * g) = z := by
    field_simp [hg.ne']
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
  have hmem : (m - ℓ) + z * ((m + ℓ) - (m - ℓ)) ∈ Set.Icc (m - ℓ) (m + ℓ) :=
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  rw [← cdf_truncatedMeasure_eq_truncatedCdf hG hmem,
    cdf_truncatedMeasure_eq_truncatedCdf hG hmem, truncatedCdf_apply]
  exact div_div_div_cancel_right₀ hℓ.ne' _ _

/-- Full-line pointwise convergence of the rescaled truncated cumulative distribution function
`ProbabilityTheory.cdf (truncatedMeasure G (m - ℓ) (m + ℓ)) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))`
to the uniform cumulative distribution function `max 0 (min 1 z)` for every `z ∈ ℝ` as `ℓ → 0⁺`. -/
theorem tendsto_cdf_truncatedMeasure_nhdsGT_zero (G : StieltjesFunction ℝ) {m g : ℝ}
    (hd : HasDerivAt G g m) (hg : 0 < g) (z : ℝ) :
    Tendsto
      (fun ℓ ↦ ProbabilityTheory.cdf (truncatedMeasure G (m - ℓ) (m + ℓ))
        ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))))
      (𝓝[>] 0) (𝓝 (max 0 (min 1 z))) := by
  by_cases hz0 : z ≤ 0
  · have hval : max (0 : ℝ) (min 1 z) = 0 := max_eq_left (min_le_of_right_le hz0)
    rw [hval]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
    exact (cdf_truncatedMeasure_eq_zero_of_le hG (by nlinarith)).symm
  · push Not at hz0
    by_cases hz1 : 1 ≤ z
    · have hval : max (0 : ℝ) (min 1 z) = 1 := by
        rw [min_eq_left hz1, max_eq_right zero_le_one]
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
      exact (cdf_truncatedMeasure_eq_one_of_ge hG (by nlinarith)).symm
    · push Not at hz1
      have hval : max (0 : ℝ) (min 1 z) = z := by
        rw [min_eq_right hz1.le, max_eq_right hz0.le]
      rw [hval]
      refine (tendsto_truncatedCdf_nhdsGT_zero G hd hg ⟨hz0.le, hz1.le⟩).congr' ?_
      filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
      exact (cdf_truncatedMeasure_eq_truncatedCdf hG ⟨by nlinarith, by nlinarith⟩).symm

/-- For `z < 1 / 2`, the rescaled truncated cumulative distribution function tends to `0` as the
semi-range `ℓ → ∞`. -/
theorem tendsto_truncatedCdf_atTop_of_lt_half (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) {z : ℝ} (hz : z < 1 / 2) :
    Tendsto
      (fun ℓ ↦ truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))))
      atTop (𝓝 0) := by
  have harg_bot : Tendsto (fun ℓ : ℝ ↦ (m - ℓ) + z * ((m + ℓ) - (m - ℓ))) atTop atBot := by
    have hmul : Tendsto (fun ℓ : ℝ ↦ m + ℓ * (2 * z - 1)) atTop atBot :=
      tendsto_const_nhds.add_atBot
        (tendsto_id.atTop_mul_const_of_neg (by linarith : 2 * z - 1 < 0))
    exact hmul.congr fun ℓ ↦ by ring
  have hleft_bot : Tendsto (fun ℓ : ℝ ↦ m - ℓ) atTop atBot := by
    have hadd : Tendsto (fun ℓ : ℝ ↦ m + -ℓ) atTop atBot :=
      tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
    exact hadd.congr fun ℓ ↦ (sub_eq_add_neg m ℓ).symm
  have hright_top : Tendsto (fun ℓ : ℝ ↦ m + ℓ) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have hG_arg : Tendsto (fun ℓ : ℝ ↦ G ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))) atTop (𝓝 0) :=
    h0.comp harg_bot
  have hG_left : Tendsto (fun ℓ : ℝ ↦ G (m - ℓ)) atTop (𝓝 0) := h0.comp hleft_bot
  have hG_right : Tendsto (fun ℓ : ℝ ↦ G (m + ℓ)) atTop (𝓝 1) := h1.comp hright_top
  have hlim := (hG_arg.sub hG_left).div (hG_right.sub hG_left) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simpa only [Pi.div_def, sub_zero, zero_div, truncatedCdf_apply] using hlim

/-- For `1 / 2 < z`, the rescaled truncated cumulative distribution function tends to `1` as the
semi-range `ℓ → ∞`. -/
theorem tendsto_truncatedCdf_atTop_of_half_lt (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) {z : ℝ} (hz : 1 / 2 < z) :
    Tendsto
      (fun ℓ ↦ truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))))
      atTop (𝓝 1) := by
  have harg_top : Tendsto (fun ℓ : ℝ ↦ (m - ℓ) + z * ((m + ℓ) - (m - ℓ))) atTop atTop := by
    have hmul : Tendsto (fun ℓ : ℝ ↦ m + ℓ * (2 * z - 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (tendsto_id.atTop_mul_const (by linarith : 0 < 2 * z - 1))
    exact hmul.congr fun ℓ ↦ by ring
  have hleft_bot : Tendsto (fun ℓ : ℝ ↦ m - ℓ) atTop atBot := by
    have hadd : Tendsto (fun ℓ : ℝ ↦ m + -ℓ) atTop atBot :=
      tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
    exact hadd.congr fun ℓ ↦ (sub_eq_add_neg m ℓ).symm
  have hright_top : Tendsto (fun ℓ : ℝ ↦ m + ℓ) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have hG_arg : Tendsto (fun ℓ : ℝ ↦ G ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))) atTop (𝓝 1) :=
    h1.comp harg_top
  have hG_left : Tendsto (fun ℓ : ℝ ↦ G (m - ℓ)) atTop (𝓝 0) := h0.comp hleft_bot
  have hG_right : Tendsto (fun ℓ : ℝ ↦ G (m + ℓ)) atTop (𝓝 1) := h1.comp hright_top
  have hlim := (hG_arg.sub hG_left).div (hG_right.sub hG_left) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simpa only [Pi.div_def, sub_zero, div_one, truncatedCdf_apply] using hlim

/-- Eventually as `ℓ → ∞`, `0 < ℓ` and `G (m - ℓ) < G (m + ℓ)` whenever `G(-∞) = 0` and
`G(+∞) = 1`. -/
theorem eventually_lt_symm_atTop (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) :
    ∀ᶠ ℓ in atTop, 0 < ℓ ∧ G (m - ℓ) < G (m + ℓ) := by
  have hleft_bot : Tendsto (fun ℓ : ℝ ↦ m - ℓ) atTop atBot := by
    have hadd : Tendsto (fun ℓ : ℝ ↦ m + -ℓ) atTop atBot :=
      tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
    exact hadd.congr fun ℓ ↦ (sub_eq_add_neg m ℓ).symm
  have hleft : Tendsto (fun ℓ : ℝ ↦ G (m - ℓ)) atTop (𝓝 0) := h0.comp hleft_bot
  have hright : Tendsto (fun ℓ : ℝ ↦ G (m + ℓ)) atTop (𝓝 1) :=
    h1.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hlt1 : ∀ᶠ ℓ in atTop, G (m - ℓ) < 1 / 2 :=
    hleft.eventually (gt_mem_nhds (by norm_num))
  have hlt2 : ∀ᶠ ℓ in atTop, 1 / 2 < G (m + ℓ) :=
    hright.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlt1, hlt2] with ℓ hℓ h1 h2
  exact ⟨hℓ, h1.trans h2⟩

/-- Full-line pointwise convergence of the rescaled truncated cumulative distribution function
`ProbabilityTheory.cdf (truncatedMeasure G (m - ℓ) (m + ℓ)) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))`
to the Dirac step function at `1 / 2` for every `z ≠ 1 / 2` as `ℓ → ∞`. -/
theorem tendsto_cdf_truncatedMeasure_atTop (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) {z : ℝ} (hz : z ≠ 1 / 2) :
    Tendsto
      (fun ℓ ↦ ProbabilityTheory.cdf (truncatedMeasure G (m - ℓ) (m + ℓ))
        ((m - ℓ) + z * ((m + ℓ) - (m - ℓ))))
      atTop (𝓝 (if z < 1 / 2 then 0 else 1)) := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [ite_eq_left hlt]
    by_cases hz0 : z ≤ 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
      exact (cdf_truncatedMeasure_eq_zero_of_le hG (by nlinarith)).symm
    · push Not at hz0
      refine (tendsto_truncatedCdf_atTop_of_lt_half G m h0 h1 hlt).congr' ?_
      filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
      exact (cdf_truncatedMeasure_eq_truncatedCdf hG ⟨by nlinarith, by nlinarith⟩).symm
  · rw [ite_eq_right hgt.not_gt]
    by_cases hz1 : 1 ≤ z
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
      exact (cdf_truncatedMeasure_eq_one_of_ge hG (by nlinarith)).symm
    · push Not at hz1
      refine (tendsto_truncatedCdf_atTop_of_half_lt G m h0 h1 hgt).congr' ?_
      filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
      exact (cdf_truncatedMeasure_eq_truncatedCdf hG ⟨by nlinarith, by nlinarith⟩).symm

/-! ### Asymptotic behavior of moments (Theorem 2.8) -/

private theorem truncatedCdf_mem_Icc_of_mem_Icc (G : StieltjesFunction ℝ) {a b z : ℝ}
    (hab : a ≤ b) (hG : G a < G b) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    truncatedCdf G a b (a + z * (b - a)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hGba : 0 < G b - G a := sub_pos.mpr hG
  have hax : a ≤ a + z * (b - a) :=
    le_add_of_nonneg_right (mul_nonneg hz.1 (sub_nonneg.mpr hab))
  have hxb : a + z * (b - a) ≤ b := by
    calc
      a + z * (b - a) ≤ a + 1 * (b - a) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hz.2 (sub_nonneg.mpr hab)) a
      _ = b := by ring
  rw [truncatedCdf_apply, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr (G.mono hax)) hGba.le,
    (div_le_one hGba).mpr (sub_le_sub_right (G.mono hxb) (G a))⟩

/-- Small-interval asymptotic limit of the normalized real-power moment: as the semi-range
$\ell = (b - a) / 2 \to 0^+$ about $m$ where $G$ has a positive derivative $g > 0$,
$\mathbb{E}[((X - (m - \ell)) / ((m + \ell) - (m - \ell)))^p] \to 1 / (p + 1)$ for $p > 0$. -/
theorem tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero (G : StieltjesFunction ℝ)
    {m g p : ℝ} (hd : HasDerivAt G g m) (hg : 0 < g) (hp : 0 < p) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p
        ∂truncatedMeasure G (m - ℓ) (m + ℓ))
      (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ℓ z ↦
    z ^ (p - 1) * truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))
  have hF_int : Tendsto (fun ℓ ↦ ∫ z, F ℓ z ∂μ) (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
    have h_lim_eq : ∫ z, z ^ p ∂μ = 1 / (p + 1) := by
      change ∫ z in Set.Ioc (0 : ℝ) 1, z ^ p = 1 / (p + 1)
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < p)),
        Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
    rw [← h_lim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ z ^ (p - 1)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, _⟩
      have hint := intervalIntegrable_rpow_mul_truncatedCdf G (by linarith : m - ℓ ≤ m + ℓ) hp
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
        |>.aestronglyMeasurable)
    · filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hcdf := truncatedCdf_mem_Icc_of_mem_Icc G (by linarith : m - ℓ ≤ m + ℓ) hG
        ⟨hz.1.le, hz.2⟩
      have hzpow : 0 ≤ z ^ (p - 1) := Real.rpow_nonneg hz.1.le (p - 1)
      change |z ^ (p - 1) *
        truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))| ≤ z ^ (p - 1)
      rw [abs_mul, abs_of_nonneg hzpow, abs_of_nonneg hcdf.1]
      exact mul_le_of_le_one_right hzpow hcdf.2
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hpt := (tendsto_truncatedCdf_nhdsGT_zero G hd hg ⟨hz.1.le, hz.2⟩).const_mul
        (z ^ (p - 1))
      have hzpow : z ^ (p - 1) * z = z ^ p := by
        rw [← Real.rpow_add_one hz.1.ne' (p - 1), sub_add_cancel]
      rwa [hzpow] at hpt
  have h1 : Tendsto (fun ℓ ↦ 1 - p * ∫ z, F ℓ z ∂μ) (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hF_int.const_mul p)
    convert h using 2
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
  refine h1.congr' ?_
  filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨hℓ, hG⟩
  rw [integral_div_rpow_truncatedMeasure_eq G (by linarith : m - ℓ < m + ℓ) hG hp,
    intervalIntegral.integral_of_le zero_le_one]

/-- Small-interval asymptotic limit of the normalized natural-power moment: as $\ell \to 0^+$,
$\mathbb{E}[((X - (m - \ell)) / ((m + \ell) - (m - \ell)))^p] \to 1 / (p + 1)$ for all
$p \in \mathbb{N}$. -/
theorem tendsto_integral_div_pow_truncatedMeasure_nhdsGT_zero (G : StieltjesFunction ℝ)
    {m g : ℝ} (hd : HasDerivAt G g m) (hg : 0 < g) (p : ℕ) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p
        ∂truncatedMeasure G (m - ℓ) (m + ℓ))
      (𝓝[>] 0) (𝓝 (1 / ((p : ℝ) + 1))) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, Nat.cast_zero, zero_add, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_symm_of_hasDerivAt G hd hg] with ℓ ⟨_, hG⟩
    have : IsProbabilityMeasure (truncatedMeasure G (m - ℓ) (m + ℓ)) :=
      isProbabilityMeasure_truncatedMeasure hG
    simp
  · simpa only [Real.rpow_natCast] using
      tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero G hd hg (Nat.cast_pos.mpr hp)

/-- Fixed-left-endpoint variant of the small-interval asymptotic moment limit: for a fixed left
endpoint $a$ with $b = a + 2\ell$ and $\ell \to 0^+$, if $G$ has derivative $g > 0$ at $a$, then
$\mathbb{E}[((X - a) / ((a + 2\ell) - a))^p] \to 1 / (p + 1)$ for $p > 0$. -/
theorem tendsto_integral_div_rpow_truncatedMeasure_right_nhdsGT_zero (G : StieltjesFunction ℝ)
    {a g p : ℝ} (hd : HasDerivAt G g a) (hg : 0 < g) (hp : 0 < p) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - a) / ((a + 2 * ℓ) - a)) ^ p
        ∂truncatedMeasure G a (a + 2 * ℓ))
      (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
  have hev : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < ℓ ∧ G a < G (a + 2 * ℓ) := by
    have hlim := tendsto_div_sub_nhdsGT_zero hd 2
    have hpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < (G (a + 2 * ℓ) - G a) / ℓ :=
      hlim.eventually (lt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hpos] with ℓ hℓ hquot
    refine ⟨hℓ, ?_⟩
    have := mul_pos hquot hℓ
    rw [div_mul_cancel₀ _ hℓ.ne'] at this
    linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ℓ z ↦
    z ^ (p - 1) * truncatedCdf G a (a + 2 * ℓ) (a + z * ((a + 2 * ℓ) - a))
  have hF_int : Tendsto (fun ℓ ↦ ∫ z, F ℓ z ∂μ) (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
    have h_lim_eq : ∫ z, z ^ p ∂μ = 1 / (p + 1) := by
      change ∫ z in Set.Ioc (0 : ℝ) 1, z ^ p = 1 / (p + 1)
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < p)),
        Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
    rw [← h_lim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ z ^ (p - 1)) ?_ ?_ ?_ ?_
    · filter_upwards [hev] with ℓ ⟨hℓ, _⟩
      have hint := intervalIntegrable_rpow_mul_truncatedCdf G (by linarith : a ≤ a + 2 * ℓ) hp
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
        |>.aestronglyMeasurable)
    · filter_upwards [hev] with ℓ ⟨hℓ, hG⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hcdf := truncatedCdf_mem_Icc_of_mem_Icc G (by linarith : a ≤ a + 2 * ℓ) hG
        ⟨hz.1.le, hz.2⟩
      have hzpow : 0 ≤ z ^ (p - 1) := Real.rpow_nonneg hz.1.le (p - 1)
      change |z ^ (p - 1) *
        truncatedCdf G a (a + 2 * ℓ) (a + z * ((a + 2 * ℓ) - a))| ≤ z ^ (p - 1)
      rw [abs_mul, abs_of_nonneg hzpow, abs_of_nonneg hcdf.1]
      exact mul_le_of_le_one_right hzpow hcdf.2
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hnum := tendsto_div_sub_nhdsGT_zero hd (2 * z)
      have hden := tendsto_div_sub_nhdsGT_zero hd 2
      have hdiv := hnum.div hden (by linarith : 2 * g ≠ 0)
      have hval : 2 * z * g / (2 * g) = z := by field_simp [hg.ne']
      rw [hval] at hdiv
      have hcdf_lim : Tendsto
          (fun ℓ ↦ truncatedCdf G a (a + 2 * ℓ) (a + z * ((a + 2 * ℓ) - a)))
          (𝓝[>] 0) (𝓝 z) := by
        refine hdiv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
        rw [truncatedCdf_apply]
        have harg : a + z * ((a + 2 * ℓ) - a) = a + 2 * z * ℓ := by ring
        rw [harg]
        exact div_div_div_cancel_right₀ hℓ.ne' _ _
      have hpt := hcdf_lim.const_mul (z ^ (p - 1))
      have hzpow : z ^ (p - 1) * z = z ^ p := by
        rw [← Real.rpow_add_one hz.1.ne' (p - 1), sub_add_cancel]
      rwa [hzpow] at hpt
  have h1 : Tendsto (fun ℓ ↦ 1 - p * ∫ z, F ℓ z ∂μ) (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hF_int.const_mul p)
    convert h using 2
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
  refine h1.congr' ?_
  filter_upwards [hev] with ℓ ⟨hℓ, hG⟩
  rw [integral_div_rpow_truncatedMeasure_eq G (by linarith : a < a + 2 * ℓ) hG hp,
    intervalIntegral.integral_of_le zero_le_one]

private theorem restrict_measure_eq_withDensity_of_hasDerivAt (G : StieltjesFunction ℝ)
    {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt G (g x) x)
    (hcont : ContinuousOn g (Set.Icc a b)) :
    G.measure.restrict (Set.Ioc a b) =
      (volume.withDensity (fun t ↦ ENNReal.ofReal (g t))).restrict (Set.Ioc a b) := by
  have hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x :=
    fun x hx ↦ (hd x hx).nonneg_of_monotone G.mono
  have : IsFiniteMeasure (G.measure.restrict (Set.Ioc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, G.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hsub_ftc : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      G v - G u = ∫ t in Set.Ioc u v, g t := by
    intro u v hau huv hvb
    have hsub : Set.uIcc u v ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le huv]
      exact Set.Icc_subset_Icc hau hvb
    have hint : IntervalIntegrable g volume u v :=
      (hcont.mono hsub).intervalIntegrable
    rw [← intervalIntegral.integral_of_le huv]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd x (hsub hx)) hint).symm
  have : IsFiniteMeasure
      ((volume.withDensity (fun t ↦ ENNReal.ofReal (g t))).restrict (Set.Ioc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, withDensity_apply _ measurableSet_Ioc]
    have hint : IntegrableOn g (Set.Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (by rwa [Set.uIcc_of_le hab] : ContinuousOn g (Set.uIcc a b)).intervalIntegrable
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
        hg_nonneg x (Set.Ioc_subset_Icc_self hx))]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc' _ _ (fun _ _ _ ↦ measure_ne_top _ _) ?_
  intro l r hlr
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Set.Ioc_inter_Ioc]
  by_cases hle : max l a ≤ min r b
  · have ha_max : a ≤ max l a := le_max_right l a
    have hmin_b : min r b ≤ b := min_le_right r b
    rw [G.measure_Ioc, withDensity_apply _ measurableSet_Ioc]
    have hsub : Set.Icc (max l a) (min r b) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc ha_max hmin_b
    have hint : IntegrableOn g (Set.Ioc (max l a) (min r b)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
        (hcont.mono (by rwa [Set.uIcc_of_le hle])).intervalIntegrable
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
        hg_nonneg x (hsub (Set.Ioc_subset_Icc_self hx))),
      hsub_ftc (max l a) (min r b) ha_max hle hmin_b]
  · rw [Set.Ioc_eq_empty (fun hlt ↦ hle hlt.le), measure_empty, measure_empty]

/-- Small-interval asymptotic limit of the normalized real-power moment for all $p > -1$
(Theorem 2.8, first limit): when $G$ has a derivative $g$ in a neighborhood of $m$ that is
continuous near $m$ with $g(m) > 0$,
$\mathbb{E}[((X - (m - \ell)) / ((m + \ell) - (m - \ell)))^p] \to 1 / (p + 1)$ as
$\ell \to 0^+$. -/
theorem tendsto_integral_div_rpow_truncatedMeasure_nhdsGT_zero_of_gt_neg_one
    (G : StieltjesFunction ℝ) {m p : ℝ} {g : ℝ → ℝ}
    (hd : ∀ᶠ x in 𝓝 m, HasDerivAt G (g x) x) (hcont : ∀ᶠ x in 𝓝 m, ContinuousAt g x)
    (hg : 0 < g m) (hp : -1 < p) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p
        ∂truncatedMeasure G (m - ℓ) (m + ℓ))
      (𝓝[>] 0) (𝓝 (1 / (p + 1))) := by
  have hgm : ContinuousAt g m := hcont.self_of_nhds
  have hdm : HasDerivAt G (g m) m := hd.self_of_nhds
  have hbound_ev : ∀ᶠ x in 𝓝 m, |g x| ≤ 2 * g m := by
    have hlt : ContinuousAt (fun x ↦ |g x|) m := hgm.abs
    have hmem : {y : ℝ | y < 2 * g m} ∈ 𝓝 |g m| := by
      rw [abs_of_pos hg]
      exact Iio_mem_nhds (by linarith)
    exact (hlt.eventually hmem).mono fun x hx ↦ le_of_lt hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hd.and (hcont.and hbound_ev))
  let δ₂ : ℝ := δ / 2
  have hδ₂ : 0 < δ₂ := half_pos hδ
  have hIcc_sub : ∀ x ∈ Set.Icc (m - δ₂) (m + δ₂),
      HasDerivAt G (g x) x ∧ ContinuousAt g x ∧ |g x| ≤ 2 * g m := by
    intro x hx
    apply hball
    rw [Real.dist_eq, abs_lt]
    exact ⟨by dsimp [δ₂] at hx; linarith [hx.1], by dsimp [δ₂] at hx; linarith [hx.2]⟩
  have hev_δ₂ : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < ℓ ∧ ℓ ≤ δ₂ :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hδ₂))
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ℓ z ↦ g ((m - ℓ) + 2 * ℓ * z) * z ^ p
  have hF_int : Tendsto (fun ℓ ↦ ∫ z, F ℓ z ∂μ) (𝓝[>] 0) (𝓝 (g m / (p + 1))) := by
    have h_lim_eq : ∫ z, g m * z ^ p ∂μ = g m / (p + 1) := by
      change ∫ z in Set.Ioc (0 : ℝ) 1, g m * z ^ p = g m / (p + 1)
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hp),
        Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, mul_one_div]
    rw [← h_lim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ (2 * g m) * z ^ p) ?_ ?_ ?_ ?_
    · filter_upwards [hev_δ₂] with ℓ ⟨hℓ, hℓδ⟩
      have hcont_z : ContinuousOn (fun z : ℝ ↦ g ((m - ℓ) + 2 * ℓ * z)) (Set.Icc 0 1) := by
        intro z hz
        have hmem : (m - ℓ) + 2 * ℓ * z ∈ Set.Icc (m - δ₂) (m + δ₂) :=
          ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
        have hlin : ContinuousAt (fun z : ℝ ↦ (m - ℓ) + 2 * ℓ * z) z := by fun_prop
        exact (ContinuousAt.comp (g := g) (f := fun z : ℝ ↦ (m - ℓ) + 2 * ℓ * z)
          (hIcc_sub _ hmem).2.1 hlin).continuousWithinAt
      have hrpow_meas : AEStronglyMeasurable (fun z : ℝ ↦ z ^ p) μ :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' hp)).aestronglyMeasurable
      have hg_meas : AEStronglyMeasurable (fun z : ℝ ↦ g ((m - ℓ) + 2 * ℓ * z)) μ :=
        (hcont_z.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hg_meas.mul hrpow_meas
    · filter_upwards [hev_δ₂] with ℓ ⟨hℓ, hℓδ⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hmem : (m - ℓ) + 2 * ℓ * z ∈ Set.Icc (m - δ₂) (m + δ₂) :=
        ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
      have hzpow : 0 ≤ z ^ p := Real.rpow_nonneg hz.1.le p
      change |g ((m - ℓ) + 2 * ℓ * z) * z ^ p| ≤ 2 * g m * z ^ p
      rw [abs_mul, abs_of_nonneg hzpow]
      exact mul_le_mul_of_nonneg_right (hIcc_sub _ hmem).2.2 hzpow
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hp)).const_mul (2 * g m)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z _
      have harg : Tendsto (fun ℓ : ℝ ↦ (m - ℓ) + 2 * ℓ * z) (𝓝[>] 0) (𝓝 m) := by
        have hcont_lin : Continuous (fun ℓ : ℝ ↦ (m - ℓ) + 2 * ℓ * z) := by fun_prop
        simpa using hcont_lin.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      exact (hgm.tendsto.comp harg).mul_const (z ^ p)
  have hquot : Tendsto (fun ℓ : ℝ ↦ (2 * ℓ) / (G (m + ℓ) - G (m - ℓ)))
      (𝓝[>] 0) (𝓝 (1 / g m)) := by
    have hden := tendsto_div_symm_diff_nhdsGT_zero hdm
    have hinv := (tendsto_const_nhds (x := (2 : ℝ))).div hden (by linarith : 2 * g m ≠ 0)
    have hval : 2 / (2 * g m) = 1 / g m := by field_simp [hg.ne']
    rw [hval] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
    exact div_div_eq_mul_div 2 (G (m + ℓ) - G (m - ℓ)) ℓ
  have hprod := hquot.mul hF_int
  have hprod_val : (1 / g m) * (g m / (p + 1)) = 1 / (p + 1) := by
    field_simp [hg.ne']
  rw [hprod_val] at hprod
  refine hprod.congr' ?_
  have hev : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), (0 < ℓ ∧ G (m - ℓ) < G (m + ℓ)) ∧ ℓ ≤ δ₂ :=
    (eventually_lt_symm_of_hasDerivAt G hdm hg).and (nhdsWithin_le_nhds (Iic_mem_nhds hδ₂))
  filter_upwards [hev] with ℓ ⟨⟨hℓ, _⟩, hℓδ⟩
  have hsub : Set.Icc (m - ℓ) (m + ℓ) ⊆ Set.Icc (m - δ₂) (m + δ₂) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hcont_on : ContinuousOn g (Set.Icc (m - ℓ) (m + ℓ)) :=
    fun x hx ↦ (hIcc_sub x (hsub hx)).2.1.continuousWithinAt
  rw [integral_truncatedMeasure_eq]
  have hrest := restrict_measure_eq_withDensity_of_hasDerivAt G (by linarith : m - ℓ ≤ m + ℓ)
    (fun x hx ↦ (hIcc_sub x (hsub hx)).1) hcont_on
  rw [hrest]
  have hg_aemeas : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (g t))
      (volume.restrict (Set.Ioc (m - ℓ) (m + ℓ))) :=
    ((hcont_on.mono Set.Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal
  have hg_lt_top : ∀ᵐ t ∂volume.restrict (Set.Ioc (m - ℓ) (m + ℓ)),
      ENNReal.ofReal (g t) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul₀ hg_aemeas hg_lt_top]
  have hcongr_toReal :
      (fun x : ℝ ↦ (ENNReal.ofReal (g x)).toReal •
        ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p) =ᵐ[volume.restrict (Set.Ioc (m - ℓ) (m + ℓ))]
      fun x : ℝ ↦ g x * ((x - (m - ℓ)) / (2 * ℓ)) ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxIcc : x ∈ Set.Icc (m - ℓ) (m + ℓ) := Set.Ioc_subset_Icc_self hx
    have hg_nn : 0 ≤ g x := ((hIcc_sub x (hsub hxIcc)).1).nonneg_of_monotone G.mono
    rw [ENNReal.toReal_ofReal hg_nn, smul_eq_mul]
    congr 2
    ring
  rw [integral_congr_ae hcongr_toReal,
    ← intervalIntegral.integral_of_le (by linarith : m - ℓ ≤ m + ℓ)]
  have hcov : (∫ x in (m - ℓ)..(m + ℓ), g x * ((x - (m - ℓ)) / (2 * ℓ)) ^ p) =
      (2 * ℓ) * ∫ z in (0 : ℝ)..1, g ((m - ℓ) + 2 * ℓ * z) * z ^ p := by
    have h2ℓ : (2 * ℓ : ℝ) ≠ 0 := by linarith
    have hcomp2 := intervalIntegral.integral_comp_add_right
      (fun y : ℝ ↦ g ((m - ℓ) + y) * (y / (2 * ℓ)) ^ p) (-(m - ℓ))
      (a := m - ℓ) (b := m + ℓ)
    have h1 : (m - ℓ) + -(m - ℓ) = 0 := by ring
    have h2 : (m + ℓ) + -(m - ℓ) = 2 * ℓ := by ring
    rw [h1, h2] at hcomp2
    have hcomp3 := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦ g ((m - ℓ) + y) * (y / (2 * ℓ)) ^ p) h2ℓ
      (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp3
    have hsub_eq : (∫ x in (m - ℓ)..(m + ℓ), g x * ((x - (m - ℓ)) / (2 * ℓ)) ^ p) =
        ∫ x in (m - ℓ)..(m + ℓ),
          g ((m - ℓ) + (x + -(m - ℓ))) * ((x + -(m - ℓ)) / (2 * ℓ)) ^ p := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 2
      ring
    rw [hsub_eq, hcomp2,
      ← mul_inv_cancel_left₀ h2ℓ (∫ y in (0 : ℝ)..(2 * ℓ), g ((m - ℓ) + y) * (y / (2 * ℓ)) ^ p),
      ← hcomp3]
    congr 1
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [mul_div_cancel_left₀ z h2ℓ]
  rw [hcov, intervalIntegral.integral_of_le zero_le_one]
  dsimp [F, μ]
  ring

/-- Large-interval asymptotic limit of the normalized real-power moment (Theorem 2.8, second
limit): as the semi-range $\ell = (b - a) / 2 \to \infty$, if $G(-\infty) = 0$ and
$G(+\infty) = 1$, then $\mathbb{E}[((X - (m - \ell)) / ((m + \ell) - (m - \ell)))^p] \to 1 / 2^p$
for $p > 0$. -/
theorem tendsto_integral_div_rpow_truncatedMeasure_atTop (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) {p : ℝ} (hp : 0 < p) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p
        ∂truncatedMeasure G (m - ℓ) (m + ℓ))
      atTop (𝓝 (1 / (2 : ℝ) ^ p)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ℓ z ↦
    z ^ (p - 1) * truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))
  let limF : ℝ → ℝ := (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun z : ℝ ↦ z ^ (p - 1))
  have hF_int : Tendsto (fun ℓ ↦ ∫ z, F ℓ z ∂μ) atTop
      (𝓝 ((1 - (1 / (2 : ℝ) ^ p)) / p)) := by
    have h_lim_eq : ∫ z, limF z ∂μ = (1 - (1 / (2 : ℝ) ^ p)) / p := by
      dsimp [limF, μ]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)),
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
        Real.one_rpow, Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
    rw [← h_lim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ z ^ (p - 1)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, _⟩
      have hint := intervalIntegrable_rpow_mul_truncatedCdf G (by linarith : m - ℓ ≤ m + ℓ) hp
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
        |>.aestronglyMeasurable)
    · filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hcdf := truncatedCdf_mem_Icc_of_mem_Icc G (by linarith : m - ℓ ≤ m + ℓ) hG
        ⟨hz.1.le, hz.2⟩
      have hzpow : 0 ≤ z ^ (p - 1) := Real.rpow_nonneg hz.1.le (p - 1)
      change |z ^ (p - 1) *
        truncatedCdf G (m - ℓ) (m + ℓ) ((m - ℓ) + z * ((m + ℓ) - (m - ℓ)))| ≤ z ^ (p - 1)
      rw [abs_mul, abs_of_nonneg hzpow, abs_of_nonneg hcdf.1]
      exact mul_le_of_le_one_right hzpow hcdf.2
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · have hne : ∀ᵐ z ∂μ, z ≠ (1 / 2 : ℝ) := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        have hset : {a : ℝ | ¬a ≠ 1 / 2} ∩ Set.Ioc 0 1 ⊆ {(1 / 2 : ℝ)} := by
          intro z hz
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not,
            Set.mem_singleton_iff] at hz ⊢
          exact hz.1
        exact measure_mono_null hset (measure_singleton (1 / 2 : ℝ))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z hz hzne
      dsimp [F, limF]
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · have hnot : z ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h ↦ h.1.not_gt hlt
        rw [Set.indicator_of_notMem hnot]
        have h := (tendsto_truncatedCdf_atTop_of_lt_half G m h0 h1 hlt).const_mul (z ^ (p - 1))
        rwa [mul_zero] at h
      · have hmem : z ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨hgt, hz.2⟩
        rw [Set.indicator_of_mem hmem]
        have h := (tendsto_truncatedCdf_atTop_of_half_lt G m h0 h1 hgt).const_mul (z ^ (p - 1))
        rwa [mul_one] at h
  have h1_lim : Tendsto (fun ℓ ↦ 1 - p * ∫ z, F ℓ z ∂μ) atTop (𝓝 (1 / (2 : ℝ) ^ p)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hF_int.const_mul p)
    convert h using 2
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  refine h1_lim.congr' ?_
  filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨hℓ, hG⟩
  rw [integral_div_rpow_truncatedMeasure_eq G (by linarith : m - ℓ < m + ℓ) hG hp,
    intervalIntegral.integral_of_le zero_le_one]

/-- Large-interval asymptotic limit of the normalized natural-power moment: as $\ell \to \infty$,
if $G(-\infty) = 0$ and $G(+\infty) = 1$, then
$\mathbb{E}[((X - (m - \ell)) / ((m + \ell) - (m - \ell)))^p] \to 1 / 2^p$ for all
$p \in \mathbb{N}$. -/
theorem tendsto_integral_div_pow_truncatedMeasure_atTop (G : StieltjesFunction ℝ) (m : ℝ)
    (h0 : Tendsto G atBot (𝓝 0)) (h1 : Tendsto G atTop (𝓝 1)) (p : ℕ) :
    Tendsto
      (fun ℓ ↦ ∫ x, ((x - (m - ℓ)) / ((m + ℓ) - (m - ℓ))) ^ p
        ∂truncatedMeasure G (m - ℓ) (m + ℓ))
      atTop (𝓝 (1 / (2 : ℝ) ^ p)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_symm_atTop G m h0 h1] with ℓ ⟨_, hG⟩
    have : IsProbabilityMeasure (truncatedMeasure G (m - ℓ) (m + ℓ)) :=
      isProbabilityMeasure_truncatedMeasure hG
    simp
  · simpa only [Real.rpow_natCast] using
      tendsto_integral_div_rpow_truncatedMeasure_atTop G m h0 h1 (Nat.cast_pos.mpr hp)

end Papers.arxiv_2303_06839
