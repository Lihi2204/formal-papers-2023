module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v1),
   https://arxiv.org/abs/2311.01053v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_01053.Model

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Superconsistency and Non-Existence of Moments of the Ratio Airborne Fraction Estimator

This module formalizes under standard Lean axioms the probability-limit superconsistency and
moment-nonexistence theory of the conventional ratio-based airborne fraction estimator
$\hat{\alpha}_1 = \frac{1}{T} \sum_{t=1}^T \frac{y_t}{z_t}$ under the cointegrated emissions
system $y_t = \alpha z_t + u_t$, $z_t = z_0 + b t + x_t$ in Section S1 of
Bennedsen, Hillebrand, and Koopman (`arXiv:2311.01053v1`).

## Main declarations

- **Superconsistency of $\hat{\alpha}_1$ (Proposition S2, )**:
  `tendstoInMeasure_ratioEstimator_sub`.
- **Stationary-ergodic strong law bridge (Remark S4)**:
  `ae_tendsto_inv_mul_randomWalkLevel_of_isErgodicProcess` and
  `tendstoInMeasure_ratioEstimator_sub_of_isErgodicProcess`.
- **Non-existence of inverse moments and ratio moments (Proposition S3, )**:
  `lintegral_abs_rpow_neg_eq_top_of_continuous_pdf`,
  `not_integrable_abs_rpow_neg_of_continuous_pdf`,
  `not_integrable_rpow_neg_of_continuous_pdf`,
  `not_integrable_rpow_neg_of_hasPDF`,
  `not_integrable_inv_pow_of_continuous_pdf`,
  `not_integrable_div_of_continuous_pdf`, and
  `not_integrable_div_gaussianReal`.
- **Roe–Baker climate sensitivity ratio (Remark S5)**:
  `roeBakerClimateSensitivity`, `climateTemperatureResponse`,
  `not_integrable_roeBakerClimateSensitivity_of_continuous_pdf`,
  `not_integrable_roeBakerClimateSensitivity_of_gaussianReal`,
  `not_integrable_climateTemperatureResponse_of_continuous_pdf`, and
  `not_integrable_climateTemperatureResponse_of_gaussianReal`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v1`, strictly before `\end{document}`):
- Section S1, Proposition S2  (lines 676–741):
  `tendstoInMeasure_ratioEstimator_sub`.
- Section S1, Remark S4 on stationary-ergodic innovations $\xi_t$ (lines 747–749):
  `ae_tendsto_inv_mul_randomWalkLevel_of_isErgodicProcess`,
  `tendstoInMeasure_ratioEstimator_sub_of_isErgodicProcess`.
- Section S1, Proposition S3  and ratio-summand discussion (lines 752–765):
  `lintegral_abs_rpow_neg_eq_top_of_continuous_pdf`,
  `not_integrable_abs_rpow_neg_of_continuous_pdf`,
  `not_integrable_rpow_neg_of_continuous_pdf`,
  `not_integrable_rpow_neg_of_hasPDF`,
  `not_integrable_inv_pow_of_continuous_pdf`,
  `not_integrable_div_of_continuous_pdf`,
  `not_integrable_div_gaussianReal`.
- Section S1, Remark S5 on Roe–Baker climate sensitivity $\Delta T = \lambda \cdot \Delta R_f$ with
  $\lambda = \lambda_0 / (1 - f)$ (lines 767–769):
  `roeBakerClimateSensitivity`, `climateTemperatureResponse`,
  `not_integrable_roeBakerClimateSensitivity_of_continuous_pdf`,
  `not_integrable_roeBakerClimateSensitivity_of_gaussianReal`,
  `not_integrable_climateTemperatureResponse_of_continuous_pdf`,
  `not_integrable_climateTemperatureResponse_of_gaussianReal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Superconsistency of the Ratio Estimator (Proposition S2) -/

section RatioSuperconsistency

private lemma tendsto_rpow_neg_mul_harmonic_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-γ) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ)⁻¹) atTop (𝓝 0) := by
  have h_log_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ γ) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs, div_eq_mul_inv] using
      (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have h_nat_log :
      Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-γ) * (1 + Real.log (T : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
    have hadd := h1.add (h_log_div.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    simp only [Function.comp_apply, Real.rpow_neg hT_pos.le, mul_add, mul_one, inv_mul_eq_div]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h_nat_log
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hharm : ∑ t ∈ Finset.Icc 1 T, (t : ℝ)⁻¹ ≤ 1 + Real.log (T : ℝ) := by
    have hq := harmonic_le_one_add_log T
    rw [harmonic_eq_sum_Icc] at hq
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hq
  exact mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg hT_pos.le _)

private lemma summable_inv_nat_sq : Summable (fun t : ℕ ↦ ((t : ℝ)⁻¹) ^ 2) := by
  simpa only [one_div, inv_pow] using Real.summable_one_div_nat_pow.mpr one_lt_two

private lemma tendsto_rpow_neg_two_mul_sum_inv_sq {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-2 * γ) * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ)⁻¹) ^ 2)
      atTop (𝓝 0) := by
  have h_le (T : ℕ) :
      (T : ℝ) ^ (-2 * γ) * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ)⁻¹) ^ 2 ≤
        (T : ℝ) ^ (-2 * γ) * ∑' t : ℕ, ((t : ℝ)⁻¹) ^ 2 := by
    gcongr
    exact summable_inv_nat_sq.sum_le_tsum _ fun _ _ ↦ by positivity
  refine squeeze_zero (fun _ ↦ by positivity) h_le ?_
  have hlim := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * γ)).comp
    tendsto_natCast_atTop_atTop).mul_const (∑' t : ℕ, ((t : ℝ)⁻¹) ^ 2)
  simpa only [Function.comp_def, neg_mul, zero_mul] using hlim

private lemma variance_abs_le_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) :
    Var[fun ω ↦ |X ω|; P] ≤ Var[X; P] := by
  change Var[|X|; P] ≤ Var[X; P]
  rw [variance_eq_sub hX.abs, variance_eq_sub hX, hmean]
  simp only [Pi.abs_apply, Pi.pow_apply, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero]
  exact sub_le_self _ (sq_nonneg _)

/-- **Proposition S2**: In the cointegrated system
$y_t = \alpha z_t + u_t$, $z_t = z_0 + b t + x_t$ with $b \neq 0$, suppose $u_t$ is i.i.d. with
$\mathbb{E}[u_1] = 0$ and $\mathrm{Var}(u_1) < \infty$,
$t^{-1} x_t \stackrel{\mathrm{a.s.}}{\to} 0$ as $t \to \infty$, and $z_t \neq 0$ almost surely
for every $t \ge 1$. Then for every $\gamma > 0$,
$T^{1 - \gamma} (\hat{\alpha}_1 - \alpha) \to 0$ in probability as $T \to \infty$. -/
theorem tendstoInMeasure_ratioEstimator_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u x : ℕ → Ω → ℝ} {z₀ b α γ : ℝ} (hb : b ≠ 0)
    (hu_indep : iIndepFun u P) (hu_ident : ∀ t, IdentDistrib (u t) (u 1) P P)
    (hu_L2 : MemLp (u 1) 2 P) (hu_mean : ∫ ω, u 1 ω ∂P = 0)
    (hx_meas : ∀ t, AEMeasurable (x t) P)
    (hx_slln : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * x t ω) atTop (𝓝 0))
    (hz : ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂P, z₀ + b * (t : ℝ) + x t ω ≠ 0)
    (hγ : 0 < γ) :
    TendstoInMeasure P
      (fun (T : ℕ) ω ↦
        (T : ℝ) ^ (1 - γ) *
          (ratioEstimator (fun t ↦ α * (z₀ + b * (t : ℝ) + x t ω) + u t ω)
            (fun t ↦ z₀ + b * (t : ℝ) + x t ω) T - α))
      atTop 0 := by
  let z : ℕ → Ω → ℝ := fun t ω ↦ z₀ + b * (t : ℝ) + x t ω
  let y : ℕ → Ω → ℝ := fun t ω ↦ α * z t ω + u t ω
  let Δ : ℕ → Ω → ℝ := fun t ω ↦ y t ω / z t ω - α
  let x' : ℕ → Ω → ℝ := fun t ↦ (hx_meas t).mk (x t)
  have hx'_meas : ∀ t, Measurable (x' t) := fun t ↦ (hx_meas t).measurable_mk
  have hx_eq : ∀ᵐ ω ∂P, ∀ t, x t ω = x' t ω := ae_all_iff.mpr fun t ↦ (hx_meas t).ae_eq_mk
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  let E : ℕ → Set Ω := fun K ↦ ⋂ (t : ℕ) (_ : K ≤ t), {ω | (t : ℝ)⁻¹ * |x' t ω| ≤ |b| / 4}
  have hE_meas : ∀ K, MeasurableSet (E K) := fun K ↦
    MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp (hx'_meas t)))
        measurable_const
  have hEc_anti : Antitone (fun K ↦ (E K)ᶜ) := fun _ _ hK ↦
    compl_subset_compl.mpr fun _ hω ↦
      mem_iInter₂.mpr fun t ht ↦ mem_iInter₂.mp hω t (hK.trans ht)
  have hEc_lim : Tendsto (fun K ↦ P (E K)ᶜ) atTop (𝓝 0) := by
    have hsub : (⋂ K : ℕ, (E K)ᶜ) ⊆
        {ω | ¬ ∀ t, x t ω = x' t ω} ∪
          {ω | ¬ Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * x t ω) atTop (𝓝 0)} := by
      intro ω hω
      by_contra hgood
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hgood
      rcases hgood with ⟨hω_eq, hω_lim⟩
      have h_abs : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * |x' t ω|) atTop (𝓝 0) :=
        (by simpa using hω_lim.abs : Tendsto (fun t : ℕ ↦ |(t : ℝ)⁻¹ * x t ω|) atTop (𝓝 0)).congr
          fun t ↦ by rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t)), hω_eq t]
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h_abs (|b| / 4) (by positivity)
      refine mem_iInter.mp hω K (mem_iInter₂.mpr fun t ht ↦ ?_)
      have hlt := hK t ht
      rw [Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t)), abs_abs] at hlt
      exact hlt.le
    have hnull : P (⋂ K : ℕ, (E K)ᶜ) = 0 :=
      measure_mono_null hsub (measure_union_null (ae_iff.mp hx_eq) (ae_iff.mp hx_slln))
    have h := tendsto_measure_iInter_atTop (fun K ↦ (hE_meas K).compl.nullMeasurableSet)
      hEc_anti ⟨0, measure_ne_top P _⟩
    rwa [hnull] at h
  let W : ℕ → Ω → ℝ :=
    fun T ω ↦ (T : ℝ) ^ (-γ) * ∑ t ∈ Finset.Icc 1 T, (2 / |b| * (t : ℝ)⁻¹) * |u t ω|
  have hu_L2_all : ∀ t, MemLp (u t) 2 P := fun t ↦ (hu_ident t).memLp_iff.mpr hu_L2
  have hu_int_all : ∀ t, Integrable (u t) P := fun t ↦ (hu_L2_all t).integrable one_le_two
  have hu_mean_all : ∀ t, ∫ ω, u t ω ∂P = 0 := fun t ↦ (hu_ident t).integral_eq.trans hu_mean
  have hW_L2 : ∀ T, MemLp (W T) 2 P := fun T ↦ by
    have hW_eq : W T = fun ω ↦ (T : ℝ) ^ (-γ) *
        (∑ t ∈ Finset.Icc 1 T, fun x ↦ (2 / |b| * (t : ℝ)⁻¹) * |u t x|) ω := by ext ω; simp [W]
    rw [hW_eq]
    exact (memLp_finsetSum' (Finset.Icc 1 T) fun t _ ↦
      (hu_L2_all t).abs.const_mul (2 / |b| * (t : ℝ)⁻¹)).const_mul _
  have hW_mean_lim : Tendsto (fun T ↦ ∫ ω, W T ω ∂P) atTop (𝓝 0) := by
    have hmean_eq (T : ℕ) : ∫ ω, W T ω ∂P =
        (2 / |b| * ∫ ω, |u 1 ω| ∂P) * ((T : ℝ) ^ (-γ) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ)⁻¹) := by
      dsimp only [W]
      rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ (hu_int_all t).abs.const_mul _]
      have hterm (t : ℕ) : ∫ ω, (2 / |b| * (t : ℝ)⁻¹) * |u t ω| ∂P =
          (2 / |b| * ∫ ω, |u 1 ω| ∂P) * (t : ℝ)⁻¹ := by
        have habs_eq : ∫ ω, |u t ω| ∂P = ∫ ω, |u 1 ω| ∂P := by
          simpa only [Real.norm_eq_abs] using (hu_ident t).norm.integral_eq
        rw [integral_const_mul, habs_eq]; ring
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.mul_sum]; ring
    simp_rw [hmean_eq]
    simpa using (tendsto_rpow_neg_mul_harmonic_zero hγ).const_mul (2 / |b| * ∫ ω, |u 1 ω| ∂P)
  have hW_var_lim : Tendsto (fun T ↦ Var[W T; P]) atTop (𝓝 0) := by
    have habs_indep : iIndepFun (fun t ω ↦ |u t ω|) P :=
      hu_indep.comp (fun _ s ↦ |s|) fun _ ↦ continuous_abs.measurable
    have hvar_le (T : ℕ) : Var[W T; P] ≤
        ((2 / |b|) ^ 2 * Var[u 1; P]) *
          ((T : ℝ) ^ (-2 * γ) * ∑ t ∈ Finset.Icc 1 T, ((t : ℝ)⁻¹) ^ 2) := by
      have hW_eq : W T = ∑ t ∈ Finset.Icc 1 T, fun ω ↦
          ((T : ℝ) ^ (-γ) * (2 / |b| * (t : ℝ)⁻¹)) * |u t ω| := by
        ext ω; dsimp only [W]; rw [Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hvar_sum :
          Var[∑ t ∈ Finset.Icc 1 T, fun ω ↦ ((T : ℝ) ^ (-γ) * (2 / |b| * (t : ℝ)⁻¹)) * |u t ω|;
              P] =
            ∑ t ∈ Finset.Icc 1 T,
              Var[fun ω ↦ ((T : ℝ) ^ (-γ) * (2 / |b| * (t : ℝ)⁻¹)) * |u t ω|; P] :=
        IndepFun.variance_sum
          (fun t _ ↦ (hu_L2_all t).abs.const_mul _)
          (fun i _ j _ hij ↦ (habs_indep.indepFun hij).comp
            (continuous_const_mul _).measurable (continuous_const_mul _).measurable)
      rw [hW_eq, hvar_sum]
      have hterm_le (t : ℕ) :
          Var[fun ω ↦ ((T : ℝ) ^ (-γ) * (2 / |b| * (t : ℝ)⁻¹)) * |u t ω|; P] ≤
            ((2 / |b|) ^ 2 * Var[u 1; P]) * ((T : ℝ) ^ (-2 * γ) * ((t : ℝ)⁻¹) ^ 2) := by
        rw [variance_const_mul]
        have hvar_t : Var[fun ω ↦ |u t ω|; P] ≤ Var[u 1; P] := by
          rw [← (hu_ident t).variance_eq]
          exact variance_abs_le_of_integral_eq_zero (hu_L2_all t) (hu_mean_all t)
        refine (mul_le_mul_of_nonneg_left hvar_t (sq_nonneg _)).trans_eq ?_
        have hrpow : ((T : ℝ) ^ (-γ)) ^ 2 = (T : ℝ) ^ (-2 * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]; congr 1; ring
        rw [mul_pow, hrpow]; ring
      exact (Finset.sum_le_sum fun t _ ↦ hterm_le t).trans_eq
        (by rw [← Finset.mul_sum, ← Finset.mul_sum])
    refine squeeze_zero (fun _ ↦ variance_nonneg _ _) hvar_le ?_
    simpa using (tendsto_rpow_neg_two_mul_sum_inv_sq hγ).const_mul ((2 / |b|) ^ 2 * Var[u 1; P])
  have hW_sq_lim : Tendsto (fun T ↦ ∫ ω, W T ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hsq_eq (T : ℕ) : ∫ ω, W T ω ^ 2 ∂P = Var[W T; P] + (∫ ω, W T ω ∂P) ^ 2 := by
      have h := variance_eq_sub (hW_L2 T)
      simp only [Pi.pow_apply] at h; linarith
    simp_rw [hsq_eq]
    simpa using hW_var_lim.add (hW_mean_lim.pow 2)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδ_top
  · exact ⟨0, fun _ _ ↦ le_top⟩
  · have hδ_real : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
    obtain ⟨T₁, hT₁⟩ := (ENNReal.tendsto_atTop_zero.mp hEc_lim)
      (ENNReal.ofReal (δ.toReal / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨T₂, hT₂_one, hT₂_bd⟩ : ∃ T₂ : ℕ, 1 ≤ T₂ ∧ |z₀| / (T₂ : ℝ) ≤ |b| / 4 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * |z₀| / |b|)
      refine ⟨max N 1, le_max_right N 1, ?_⟩
      have hN_pos : (0 : ℝ) < max N 1 := Nat.cast_pos.mpr (le_max_right N 1)
      rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [(div_lt_iff₀ hb_pos).mp (hN.trans_le (Nat.cast_le.mpr (le_max_left N 1)))]
    let T₃ : ℕ := max T₁ T₂
    have hE_compl : P (E T₃)ᶜ ≤ ENNReal.ofReal (δ.toReal / 4) := hT₁ T₃ (le_max_left T₁ T₂)
    let F_head : ℕ → Ω → ℝ := fun T ω ↦ (T : ℝ) ^ (-γ) * ∑ t ∈ Finset.Icc 1 T₃, u t ω / z t ω
    have hF_ae_zero : ∀ᵐ ω ∂P, Tendsto (fun T ↦ F_head T ω) atTop (𝓝 0) :=
      ae_of_all P fun ω ↦ by
        simpa using ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).mul_const
          (∑ t ∈ Finset.Icc 1 T₃, u t ω / z t ω)
    have hF_meas : ∀ T, AEStronglyMeasurable (F_head T) P := fun _ ↦
      ((Finset.aemeasurable_fun_sum _ fun t _ ↦
        (hu_ident t).aemeasurable_fst.div
          ((aemeasurable_const.add aemeasurable_const).add (hx_meas t))).const_mul
        _).aestronglyMeasurable
    have hF_inMeas : TendstoInMeasure P F_head atTop 0 :=
      tendstoInMeasure_of_tendsto_ae hF_meas hF_ae_zero
    obtain ⟨T₄, hT₄⟩ := (ENNReal.tendsto_atTop_zero.mp
      ((tendstoInMeasure_iff_norm.mp hF_inMeas) (ε / 2) (half_pos hε)))
      (ENNReal.ofReal (δ.toReal / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨T₅, hT₅⟩ := Metric.tendsto_atTop.mp hW_sq_lim ((δ.toReal / 4) * (ε / 2) ^ 2)
      (by positivity)
    refine ⟨max (max T₃ 1) (max T₄ T₅), fun T hT ↦ ?_⟩
    have hT_T₃ : T₃ ≤ T := (le_max_left T₃ 1).trans ((le_max_left _ _).trans hT)
    have hT_1 : 1 ≤ T := (le_max_right T₃ 1).trans ((le_max_left _ _).trans hT)
    have hT_T₄ : T₄ ≤ T := (le_max_left T₄ T₅).trans ((le_max_right _ _).trans hT)
    have hT_T₅ : T₅ ≤ T := (le_max_right T₄ T₅).trans ((le_max_right _ _).trans hT)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_1
    have h_rpow : (T : ℝ) ^ (1 - γ) * (T : ℝ)⁻¹ = (T : ℝ) ^ (-γ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hT_pos]; congr 1; ring
    have hIcc_eq : Finset.Icc 1 T = Finset.Icc 1 T₃ ∪ Finset.Icc (T₃ + 1) T := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 T₃) (Finset.Icc (T₃ + 1) T) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
    have hnz_head : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T₃, z t ω ≠ 0 :=
      (ae_ball_iff (Finset.Icc 1 T₃).countable_toSet).mpr fun t ht ↦
        hz t (Finset.mem_Icc.mp ht).1
    have h_split_sum (ω : Ω) (hω_z : ∀ t ∈ Finset.Icc 1 T₃, z t ω ≠ 0) :
        (T : ℝ) ^ (1 - γ) * (ratioEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α) =
          F_head T ω + (T : ℝ) ^ (-γ) * ∑ t ∈ Finset.Icc (T₃ + 1) T, Δ t ω := by
      rw [ratioEstimator_def]
      have hsub_sum :
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, y t ω / z t ω - α =
            (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Δ t ω := by
        simp only [Δ, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
      have hhead_eq : ∑ t ∈ Finset.Icc 1 T₃, Δ t ω = ∑ t ∈ Finset.Icc 1 T₃, u t ω / z t ω := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        dsimp only [Δ, y]
        rw [add_div, mul_div_cancel_right₀ α (hω_z t ht), add_sub_cancel_left]
      rw [hsub_sum, ← mul_assoc, h_rpow, hIcc_eq, Finset.sum_union hdisj, hhead_eq, mul_add]
    let S_good : Set Ω :=
      E T₃ ∩ {ω | ∀ t, x t ω = x' t ω} ∩ {ω | ∀ t ∈ Finset.Icc 1 T₃, z t ω ≠ 0}
    have hS_good_compl : P S_goodᶜ ≤ ENNReal.ofReal (δ.toReal / 4) := by
      rw [Set.compl_inter, Set.compl_inter]
      have hnull1 : P {ω | ∀ t, x t ω = x' t ω}ᶜ = 0 := ae_iff.mp hx_eq
      have hnull2 : P {ω | ∀ t ∈ Finset.Icc 1 T₃, z t ω ≠ 0}ᶜ = 0 := ae_iff.mp hnz_head
      exact (measure_union_le _ _).trans
        ((add_le_add ((measure_union_le _ _).trans (by rw [hnull1, add_zero]; exact hE_compl))
          hnull2.le).trans_eq (add_zero _))
    have htail_bound : ∀ ω ∈ S_good,
        |(T : ℝ) ^ (-γ) * ∑ t ∈ Finset.Icc (T₃ + 1) T, Δ t ω| ≤ W T ω := by
      rintro ω ⟨⟨hω_E, hω_x⟩, _⟩
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hT_pos.le _)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (Real.rpow_nonneg hT_pos.le _)
      have hterm_tail : ∀ t ∈ Finset.Icc (T₃ + 1) T,
          |Δ t ω| ≤ (2 / |b| * (t : ℝ)⁻¹) * |u t ω| := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have ht_ge_T₃ : T₃ ≤ t := by omega
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        have hz₀_bd : |z₀| ≤ (|b| / 4) * (t : ℝ) := (div_le_iff₀ ht_pos).mp
          ((div_le_div_of_nonneg_left (abs_nonneg z₀) (Nat.cast_pos.mpr hT₂_one)
            (Nat.cast_le.mpr ((le_max_right T₁ T₂).trans ht_ge_T₃))).trans hT₂_bd)
        have hx_bd : |x t ω| ≤ (|b| / 4) * (t : ℝ) := by
          have h1 : (t : ℝ)⁻¹ * |x t ω| ≤ |b| / 4 := hω_x t ▸ mem_iInter₂.mp hω_E t ht_ge_T₃
          exact (div_le_iff₀ ht_pos).mp (by rwa [inv_mul_eq_div] at h1)
        have hz_low : (|b| / 2) * (t : ℝ) ≤ |z t ω| := by
          have htri : |b| * (t : ℝ) - |z₀ + x t ω| ≤ |b * (t : ℝ) + (z₀ + x t ω)| := by
            simpa only [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add] using
              abs_sub_abs_le_abs_sub (b * (t : ℝ)) (-(z₀ + x t ω))
          rw [show z t ω = b * (t : ℝ) + (z₀ + x t ω) by dsimp only [z]; ring]
          linarith [abs_add_le z₀ (x t ω)]
        have hz_ne : z t ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hz_low)
        have hΔ_eq : Δ t ω = u t ω / z t ω := by
          dsimp only [Δ, y]; rw [add_div, mul_div_cancel_right₀ α hz_ne, add_sub_cancel_left]
        rw [hΔ_eq, abs_div]
        exact (div_le_div_of_nonneg_left (abs_nonneg (u t ω)) (by positivity) hz_low).trans_eq
          (by ring)
      exact (Finset.sum_le_sum hterm_tail).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega) fun _ _ _ ↦ by positivity)
    have hW_meas : P {ω | ε / 2 ≤ W T ω} ≤ ENNReal.ofReal (δ.toReal / 4) := by
      have hint_sq : Integrable (fun ω ↦ W T ω ^ 2) P :=
        (memLp_two_iff_integrable_sq (hW_L2 T).aestronglyMeasurable).mp (hW_L2 T)
      have hcheb : (ε / 2) ^ 2 * P.real {ω | ε / 2 ≤ W T ω} ≤ ∫ ω, W T ω ^ 2 ∂P := by
        calc (ε / 2) ^ 2 * P.real {ω | ε / 2 ≤ W T ω}
            = ∫ _ in {ω | ε / 2 ≤ W T ω}, (ε / 2) ^ 2 ∂P := by
              rw [setIntegral_const]; simp [smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | ε / 2 ≤ W T ω}, W T ω ^ 2 ∂P :=
              setIntegral_mono_on₀ integrableOn_const hint_sq.integrableOn
                (nullMeasurableSet_le aemeasurable_const
                  (hW_L2 T).aestronglyMeasurable.aemeasurable)
                fun _ hω ↦ sq_le_sq' (by linarith [mem_ofPred.mp hω]) (mem_ofPred.mp hω)
          _ ≤ ∫ ω, W T ω ^ 2 ∂P :=
              setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hdist_W := hT₅ T hT_T₅
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist_W
      have hreal_le : P.real {ω | ε / 2 ≤ W T ω} ≤ δ.toReal / 4 :=
        (mul_le_mul_iff_right₀ (by positivity : 0 < (ε / 2) ^ 2)).mp (by linarith)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    let errFn : Ω → ℝ := fun ω ↦
      (T : ℝ) ^ (1 - γ) * (ratioEstimator (fun t ↦ y t ω) (fun t ↦ z t ω) T - α)
    have hcov : {ω | ε ≤ ‖errFn ω‖} ⊆
        S_goodᶜ ∪ ({ω | ε / 2 ≤ ‖F_head T ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε / 2 ≤ W T ω}) := by
      intro ω hω
      simp only [errFn, mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
      by_cases hωS : ω ∈ S_good
      · right
        by_contra hboth
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hboth
        rw [h_split_sum ω hωS.2] at hω
        linarith [(abs_add_le _ _).trans (add_le_add hboth.1.le (htail_bound ω hωS))]
      · exact Or.inl hωS
    have hle_sum : P {ω | ε ≤ ‖errFn ω‖} ≤
        ENNReal.ofReal (δ.toReal / 4) +
          (ENNReal.ofReal (δ.toReal / 4) + ENNReal.ofReal (δ.toReal / 4)) :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add hS_good_compl
        ((measure_union_le _ _).trans (add_le_add (hT₄ T hT_T₄) hW_meas))))
    have hofReal_le :
        ENNReal.ofReal (δ.toReal / 4) +
          (ENNReal.ofReal (δ.toReal / 4) + ENNReal.ofReal (δ.toReal / 4)) ≤ δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_toReal hδ_top]
      exact ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_ofReal hδ_real.le])
    simpa only [errFn, Pi.zero_apply, sub_zero] using hle_sum.trans hofReal_le

end RatioSuperconsistency

/-! ### Stationary-Ergodic Strong Law Bridge (Remark S4) -/

section StationaryErgodicSLLN

private lemma sum_range_succ_eq_randomWalkLevel {Ω : Type*} (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range t, ξ (k + 1) ω = randomWalkLevel ξ t ω := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih, randomWalkLevel_succ]

private lemma aemeasurable_randomWalkLevel_of_isErgodicProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ_erg : ProbabilityTheory.IsErgodicProcess (fun k ω ↦ ξ (k + 1) ω) P) :
    ∀ t, AEMeasurable (randomWalkLevel ξ t) P := by
  intro t
  induction t with
  | zero =>
      rw [show randomWalkLevel ξ 0 = fun _ ↦ (0 : ℝ) from funext (randomWalkLevel_zero ξ)]
      exact aemeasurable_const
  | succ t ih =>
      rw [show randomWalkLevel ξ (t + 1) = fun ω ↦ randomWalkLevel ξ t ω + ξ (t + 1) ω from
        funext (randomWalkLevel_succ ξ t)]
      exact ih.add (hξ_erg.aemeasurable t)

/-- **Remark S4 (Section S1, lines 747–749, Birkhoff strong law for `randomWalkLevel`)**:
if the innovation sequence $(\xi_{k+1})_{k \ge 0}$ is strictly stationary and ergodic with
$\xi_1 \in L^1(P)$ and $\mathbb{E}[\xi_1] = 0$, then the random walk
$x_t = \sum_{\tau=1}^t \xi_\tau$ satisfies $t^{-1} x_t \stackrel{\mathrm{a.s.}}{\to} 0$. -/
theorem ae_tendsto_inv_mul_randomWalkLevel_of_isErgodicProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ}
    (hξ_erg : ProbabilityTheory.IsErgodicProcess (fun k ω ↦ ξ (k + 1) ω) P)
    (hξ_int : Integrable (ξ 1) P) (hξ_mean : ∫ ω, ξ 1 ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * randomWalkLevel ξ t ω) atTop (𝓝 0) := by
  filter_upwards [hξ_erg.ae_tendsto_cesaro_integral (f := id) measurable_id hξ_int] with ω hω
  simp only [id_eq, zero_add, hξ_mean] at hω
  exact hω.congr fun _ ↦ by rw [sum_range_succ_eq_randomWalkLevel]

/-- **Proposition S2 + Remark S4 (Section S1, lines 683–749)**: superconsistency
$T^{1 - \gamma} (\hat{\alpha}_1 - \alpha) \stackrel{p}{\to} 0$ for the random-walk-with-drift
emissions process $z_t = z_0 + b t + \sum_{\tau=1}^t \xi_\tau$ driven by centered integrable
strictly stationary and ergodic innovations $(\xi_{k+1})_{k \ge 0}$ satisfying $z_t \neq 0$
almost surely for every $t \ge 1$. -/
theorem tendstoInMeasure_ratioEstimator_sub_of_isErgodicProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u ξ : ℕ → Ω → ℝ} {z₀ b α γ : ℝ} (hb : b ≠ 0)
    (hu_indep : iIndepFun u P) (hu_ident : ∀ t, IdentDistrib (u t) (u 1) P P)
    (hu_L2 : MemLp (u 1) 2 P) (hu_mean : ∫ ω, u 1 ω ∂P = 0)
    (hξ_erg : ProbabilityTheory.IsErgodicProcess (fun k ω ↦ ξ (k + 1) ω) P)
    (hξ_int : Integrable (ξ 1) P) (hξ_mean : ∫ ω, ξ 1 ω ∂P = 0)
    (hz : ∀ t : ℕ, 1 ≤ t → ∀ᵐ ω ∂P, driftEmissionLevel z₀ b ξ t ω ≠ 0)
    (hγ : 0 < γ) :
    TendstoInMeasure P
      (fun (T : ℕ) ω ↦
        (T : ℝ) ^ (1 - γ) *
          (ratioEstimator (fun t ↦ α * driftEmissionLevel z₀ b ξ t ω + u t ω)
            (fun t ↦ driftEmissionLevel z₀ b ξ t ω) T - α))
      atTop 0 := by
  simp_rw [driftEmissionLevel_def]
  exact tendstoInMeasure_ratioEstimator_sub hb hu_indep hu_ident hu_L2 hu_mean
    (aemeasurable_randomWalkLevel_of_isErgodicProcess hξ_erg)
    (ae_tendsto_inv_mul_randomWalkLevel_of_isErgodicProcess hξ_erg hξ_int hξ_mean)
    (by simpa only [driftEmissionLevel_def] using hz) hγ

end StationaryErgodicSLLN

/-! ### Non-Existence of Inverse Moments (Proposition S3) -/

section NonExistenceOfMoments

private lemma lintegral_Ioo_rpow_neg_eq_top {ε β : ℝ} (hε : 0 < ε) (hβ : 1 ≤ β) :
    ∫⁻ x in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (x ^ (-β)) = ⊤ := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico (ε₀ / 2 ^ (k + 1)) (ε₀ / 2 ^ k)
  have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := by
    have hlt_disj : ∀ ⦃j k : ℕ⦄, j < k → Disjoint (I j) (I k) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hpow' : (2 : ℝ) ^ k ≥ 2 ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hx1.1, hx2.2, div_le_div_of_nonneg_left hε₀_pos.le (by positivity) hpow']
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hlt_disj h
    · exact (hlt_disj h).symm
  have hshell : ∀ k : ℕ,
      ENNReal.ofReal (1 / 2) ≤ ∫⁻ x in I k, ENNReal.ofReal (x ^ (-β)) := by
    intro k
    have hx_bound : ∀ x ∈ I k, ENNReal.ofReal (2 ^ k / ε₀) ≤ ENNReal.ofReal (x ^ (-β)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hx_le_one : x ≤ 1 :=
        hx.2.le.trans ((div_le_self hε₀_pos.le (one_le_pow₀ (by norm_num))).trans hε₀_le_one)
      have hrpow_le : x ^ β ≤ x := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le_one hβ
      rw [Real.rpow_neg hx_pos.le]
      exact ((inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hx_pos β)).mpr
        (hrpow_le.trans hx.2.le)).trans_eq' (inv_div ε₀ (2 ^ k))
    have hg_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (-β)) := by fun_prop
    refine le_trans ?_ (setLIntegral_mono_ae hg_meas.aemeasurable (ae_of_all _ hx_bound))
    rw [setLIntegral_const, Real.volume_Ico,
      show ε₀ / 2 ^ k - ε₀ / 2 ^ (k + 1) = ε₀ / 2 ^ (k + 1) by ring,
      ← ENNReal.ofReal_mul (by positivity), pow_succ']
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  by_contra hne_top
  let L := ∫⁻ x in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (x ^ (-β))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L.toReal)
  have hI_sub : (⋃ k ∈ Finset.range N, I k) ⊆ Set.Ioo 0 ε := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨k, _, hxk⟩
    exact ⟨(by positivity : 0 < ε₀ / 2 ^ (k + 1)).trans_le hxk.1,
      hxk.2.trans_le ((div_le_self hε₀_pos.le (one_le_pow₀ (by norm_num))).trans hε₀_le_ε)⟩
  have hsum_le : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ L := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in I k, ENNReal.ofReal (x ^ (-β)) :=
          Finset.sum_le_sum fun k _ ↦ hshell k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, I k, ENNReal.ofReal (x ^ (-β)) :=
          (lintegral_biUnion_finset (fun j _ k _ hjk ↦ hI_disj hjk)
            (fun _ _ ↦ measurableSet_Ico) _).symm
      _ ≤ L := lintegral_mono_set hI_sub
  have hL_ne_top : L ≠ ⊤ := hne_top
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_toReal hL_ne_top] at hsum_le
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_le]

private lemma lintegral_withDensity_ge_Ioo_eq_top
    {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} (hf_cont : Continuous f) (hf_zero : 0 < f 0)
    (hg_meas : Measurable g) {β : ℝ} (hβ : 1 ≤ β)
    (hg_pos : ∀ x > 0, ENNReal.ofReal (x ^ (-β)) ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (f x) * g x = ⊤ := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f 0 / 2)
    (half_pos hf_zero)
  have hmeas_rpow : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (-β)) := by fun_prop
  have hIoo_le :
      ENNReal.ofReal (f 0 / 2) * ∫⁻ x in Set.Ioo 0 ε, ENNReal.ofReal (x ^ (-β)) ≤
        ∫⁻ x, ENNReal.ofReal (f x) * g x := by
    rw [← lintegral_const_mul _ hmeas_rpow]
    refine le_trans ?_ (setLIntegral_le_lintegral (Set.Ioo 0 ε) _)
    refine setLIntegral_mono_ae (hf_cont.measurable.ennreal_ofReal.mul hg_meas).aemeasurable
      (ae_of_all _ fun x hx ↦ ?_)
    have hx_dist : dist x 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2
    have hfx_ge : f 0 / 2 ≤ f x := by linarith [(abs_lt.mp (hε hx_dist)).1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hfx_ge) (hg_pos x hx.1)
  rw [lintegral_Ioo_rpow_neg_eq_top hε_pos hβ,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hf_zero)).ne'] at hIoo_le
  exact eq_top_iff.mpr hIoo_le

/-- **Proposition S3 (, Lebesgue-integral divergence)**: if $X$ has a
continuous density $f$ with respect to Lebesgue measure satisfying $f(0) > 0$, then for every
$\beta \ge 1$, $\int |X|^{-\beta}\,dP = \infty$. -/
theorem lintegral_abs_rpow_neg_eq_top_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_cont : Continuous f) (hf_zero : 0 < f 0) {β : ℝ} (hβ : 1 ≤ β) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (-β)) ∂P = ⊤ := by
  have hcomp_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (-β)) := by fun_prop
  rw [hX.lintegral_comp hcomp_meas.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul volume hf_cont.measurable.ennreal_ofReal hcomp_meas]
  exact lintegral_withDensity_ge_Ioo_eq_top hf_cont hf_zero hcomp_meas hβ fun x hx ↦ by
    rw [abs_of_pos hx]

/-- **Proposition S3 (, absolute negative moments)**: under a continuous
density $f$ with $f(0) > 0$, $|X|^{-\beta}$ is not Bochner integrable for any $\beta \ge 1$. -/
theorem not_integrable_abs_rpow_neg_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_cont : Continuous f) (hf_zero : 0 < f 0) {β : ℝ} (hβ : 1 ≤ β) :
    ¬ Integrable (fun ω ↦ |X ω| ^ (-β)) P := by
  intro hint
  have hlt := hint.2
  have heq : (∫⁻ ω, ‖|X ω| ^ (-β)‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (-β)) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [HasFiniteIntegral, heq,
    lintegral_abs_rpow_neg_eq_top_of_continuous_pdf hX hf_cont hf_zero hβ] at hlt
  exact lt_irrefl ⊤ hlt

/-- **Proposition S3**: if $X$ has a continuous probability density
function $f$ with $f(0) > 0$, then $X^{-\beta}$ is not integrable for any $\beta \ge 1$. -/
theorem not_integrable_rpow_neg_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_cont : Continuous f) (hf_zero : 0 < f 0) {β : ℝ} (hβ : 1 ≤ β) :
    ¬ Integrable (fun ω ↦ (X ω) ^ (-β)) P := by
  intro hint
  have hcomp_meas : Measurable fun x : ℝ ↦ ‖x ^ (-β)‖ₑ := by fun_prop
  have htop : ∫⁻ ω, ‖(X ω) ^ (-β)‖ₑ ∂P = ⊤ := by
    change ∫⁻ ω, (fun x : ℝ ↦ ‖x ^ (-β)‖ₑ) (X ω) ∂P = ⊤
    rw [hX.lintegral_comp hcomp_meas.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul volume hf_cont.measurable.ennreal_ofReal hcomp_meas]
    exact lintegral_withDensity_ge_Ioo_eq_top hf_cont hf_zero hcomp_meas hβ fun x hx ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hlt := hint.2
  rw [HasFiniteIntegral, htop] at hlt
  exact lt_irrefl ⊤ hlt

/-- Mathlib `HasPDF` specialization of Proposition S3: if `HasPDF X P`
and `pdf X P` agrees almost everywhere with a continuous function $f$ satisfying $f(0) > 0$, then
$X^{-\beta}$ is not integrable for any $\beta \ge 1$. -/
theorem not_integrable_rpow_neg_of_hasPDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX_pdf : HasPDF X P) (hpdf : pdf X P =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x))
    (hf_cont : Continuous f) (hf_zero : 0 < f 0) {β : ℝ} (hβ : 1 ≤ β) :
    ¬ Integrable (fun ω ↦ (X ω) ^ (-β)) P := by
  have hlaw : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P :=
    ⟨@HasPDF.aemeasurable _ _ _ _ X P volume hX_pdf,
      (@map_eq_withDensity_pdf _ _ _ _ X P volume hX_pdf).trans (withDensity_congr_ae hpdf)⟩
  exact not_integrable_rpow_neg_of_continuous_pdf hlaw hf_cont hf_zero hβ

/-- **Proposition S3 (, algebraic integer inverse powers)**: if $X$ has a
continuous density $f$ with $f(0) > 0$, then the algebraic reciprocal power $(X^k)^{-1}$ on all of
$\mathbb{R}$ is not Bochner integrable for any integer $k \ge 1$. -/
theorem not_integrable_inv_pow_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_cont : Continuous f) (hf_zero : 0 < f 0) {k : ℕ} (hk : 1 ≤ k) :
    ¬ Integrable (fun ω ↦ ((X ω) ^ k)⁻¹) P := by
  intro hint
  have hnorm : Integrable (fun ω ↦ |X ω| ^ (-(k : ℝ))) P := by
    refine hint.norm.congr (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_inv, abs_pow]
    by_cases hx : X ω = 0
    · have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
      rw [hx, abs_zero, zero_pow hk_ne, inv_zero,
        Real.zero_rpow (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk_ne))]
    · rw [Real.rpow_neg (abs_pos.mpr hx).le, Real.rpow_natCast]
  exact not_integrable_abs_rpow_neg_of_continuous_pdf hX hf_cont hf_zero
    (by exact_mod_cast hk) hnorm

/-- Ratio-summand corollary of Proposition S3 (Section S1, lines 752–755): if $u_t$ is independent
of $Z_t$ with $0 < \mathbb{E}[|u_t|]$, and $Z_t$ has a continuous density $f$ with $f(0) > 0$,
then $u_t / Z_t$ has no finite first moment. -/
theorem not_integrable_div_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u Z : Ω → ℝ} {f : ℝ → ℝ}
    (hindep : IndepFun u Z P) (hu_meas : AEMeasurable u P) (hu_pos : 0 < ∫ ω, |u ω| ∂P)
    (hZ : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_cont : Continuous f) (hf_zero : 0 < f 0) :
    ¬ Integrable (fun ω ↦ u ω / Z ω) P := by
  intro hint
  have hZ_inv_top : ∫⁻ ω, ‖(Z ω)⁻¹‖ₑ ∂P = ⊤ := by
    have heq : (fun ω ↦ ‖(Z ω)⁻¹‖ₑ) = fun ω ↦ ENNReal.ofReal (|Z ω| ^ (-1 : ℝ)) := by
      ext ω; rw [← ofReal_norm, Real.norm_eq_abs, abs_inv, Real.rpow_neg_one]
    rw [heq]
    exact lintegral_abs_rpow_neg_eq_top_of_continuous_pdf hZ hf_cont hf_zero le_rfl
  have hu_ne_zero : ∫⁻ ω, ‖u ω‖ₑ ∂P ≠ 0 := fun hzero ↦ by
    have hae_zero := (lintegral_eq_zero_iff' hu_meas.eNorm).mp hzero
    have hint_zero : ∫ ω, |u ω| ∂P = 0 :=
      integral_eq_zero_of_ae (hae_zero.mono fun _ hω ↦ by simp [eNorm_eq_zero.mp hω])
    linarith
  have hprod_eq :
      (∫⁻ ω, ‖u ω / Z ω‖ₑ ∂P) = (∫⁻ ω, ‖u ω‖ₑ ∂P) * ∫⁻ ω, ‖(Z ω)⁻¹‖ₑ ∂P := by
    rw [show (fun ω ↦ ‖u ω / Z ω‖ₑ) = fun ω ↦ ‖u ω‖ₑ * ‖(Z ω)⁻¹‖ₑ by
      ext ω; rw [div_eq_mul_inv, eNorm_mul]]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hu_meas.eNorm hZ.aemeasurable.inv.eNorm
      ((hindep.comp measurable_id measurable_inv).comp measurable_eNorm measurable_eNorm)
  have hlt := hint.2
  rw [HasFiniteIntegral, hprod_eq, hZ_inv_top, ENNReal.mul_top hu_ne_zero] at hlt
  exact lt_irrefl ⊤ hlt

private lemma continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]
  fun_prop

/-- Gaussian-emissions corollary of Proposition S3 (Section S1, lines 752–755): if $Z_t$ has a
non-degenerate Gaussian distribution $\mathcal{N}(\mu, v)$ ($v \neq 0$) independent of $u_t$ with
$0 < \mathbb{E}[|u_t|]$, then the ratio summand $u_t / Z_t$ is not integrable. -/
theorem not_integrable_div_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u Z : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hindep : IndepFun u Z P) (hu_meas : AEMeasurable u P) (hu_pos : 0 < ∫ ω, |u ω| ∂P)
    (hZ : HasLaw Z (gaussianReal μ v) P) (hv : v ≠ 0) :
    ¬ Integrable (fun ω ↦ u ω / Z ω) P := by
  have hZ_pdf : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal μ v x)) P := by
    rwa [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def] at hZ
  exact not_integrable_div_of_continuous_pdf hindep hu_meas hu_pos hZ_pdf
    (continuous_gaussianPDFReal μ v) (gaussianPDFReal_pos μ v 0 hv)

end NonExistenceOfMoments

/-! ### Roe–Baker Climate Sensitivity Ratio (Remark S5) -/

section RoeBakerClimateSensitivity

/-- Roe–Baker climate sensitivity parameter $\lambda = \lambda_0 / (1 - f)$ in terms of reference
climate sensitivity $\lambda_0$ and total feedback factor $f$ (Section S1, Remark S5, line 768). -/
noncomputable def roeBakerClimateSensitivity (lam₀ f : ℝ) : ℝ :=
  lam₀ / (1 - f)

/-- Definitional expansion of `roeBakerClimateSensitivity`. -/
theorem roeBakerClimateSensitivity_def (lam₀ f : ℝ) :
    roeBakerClimateSensitivity lam₀ f = lam₀ / (1 - f) := by rfl

/-- Roe–Baker equilibrium temperature response $\Delta T = \lambda \cdot \Delta R_f$ to a doubling
of atmospheric $\mathrm{CO}_2$ with radiative forcing change $\Delta R_f$ (Section S1, Remark S5,
line 768). -/
noncomputable def climateTemperatureResponse (ΔRf lam₀ f : ℝ) : ℝ :=
  roeBakerClimateSensitivity lam₀ f * ΔRf

/-- Definitional expansion of `climateTemperatureResponse`. -/
theorem climateTemperatureResponse_def (ΔRf lam₀ f : ℝ) :
    climateTemperatureResponse ΔRf lam₀ f = roeBakerClimateSensitivity lam₀ f * ΔRf := by rfl

private lemma hasLaw_one_sub_of_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {g : ℝ → ℝ}
    (hF : HasLaw F (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P) :
    HasLaw (fun ω ↦ 1 - F ω) (volume.withDensity fun x ↦ ENNReal.ofReal (g (1 - x))) P := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  refine ⟨aemeasurable_const.sub hF.aemeasurable, ?_⟩
  change P.map (e ∘ F) = _
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hF.aemeasurable,
    hF.map_eq, MeasurableEquiv.map_withDensity,
    show volume.map e = (volume : Measure ℝ) from Measure.map_sub_left_eq_self volume (1 : ℝ)]
  congr 1
  ext y
  simp [e, Homeomorph.subLeft, sub_eq_neg_add]

/-- **Remark S5 (Section S1, lines 767–769, continuous feedback density)**: if $\lambda_0 \neq 0$
and the total feedback factor $F$ has a continuous probability density $g$ with $g(1) > 0$, then
the Roe–Baker climate sensitivity $\lambda_0 / (1 - F)$ has no finite first moment. -/
theorem not_integrable_roeBakerClimateSensitivity_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {g : ℝ → ℝ} {lam₀ : ℝ}
    (hlam₀ : lam₀ ≠ 0) (hF : HasLaw F (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hg_cont : Continuous g) (hg_one : 0 < g 1) :
    ¬ Integrable (fun ω ↦ roeBakerClimateSensitivity lam₀ (F ω)) P := by
  intro hint
  have hinv : Integrable (fun ω ↦ ((1 - F ω) ^ 1)⁻¹) P := by
    refine (hint.const_mul lam₀⁻¹).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [roeBakerClimateSensitivity_def, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hlam₀,
      one_mul, pow_one]
  exact not_integrable_inv_pow_of_continuous_pdf (hasLaw_one_sub_of_withDensity hF)
    (hg_cont.comp (continuous_const.sub continuous_id)) (by simpa using hg_one) le_rfl hinv

/-- **Remark S5 (Section S1, lines 767–769, Gaussian feedback factor)**: if $\lambda_0 \neq 0$ and
the total feedback factor $F \sim \mathcal{N}(\mu, v)$ is non-degenerate Gaussian ($v \neq 0$),
then $\lambda_0 / (1 - F)$ is not integrable. -/
theorem not_integrable_roeBakerClimateSensitivity_of_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {μ lam₀ : ℝ} {v : ℝ≥0}
    (hlam₀ : lam₀ ≠ 0) (hF : HasLaw F (gaussianReal μ v) P) (hv : v ≠ 0) :
    ¬ Integrable (fun ω ↦ roeBakerClimateSensitivity lam₀ (F ω)) P := by
  have hF_pdf : HasLaw F (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal μ v x)) P := by
    rwa [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def] at hF
  exact not_integrable_roeBakerClimateSensitivity_of_continuous_pdf hlam₀ hF_pdf
    (continuous_gaussianPDFReal μ v) (gaussianPDFReal_pos μ v 1 hv)

/-- **Remark S5 (Section S1, line 768, temperature response under continuous feedback PDF)**: for
nonzero radiative forcing $\Delta R_f \neq 0$ and reference sensitivity $\lambda_0 \neq 0$, if $F$
has a continuous density $g$ with $g(1) > 0$, then $\Delta T = \lambda(F) \cdot \Delta R_f$ is not
integrable. -/
theorem not_integrable_climateTemperatureResponse_of_continuous_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {g : ℝ → ℝ} {ΔRf lam₀ : ℝ}
    (hΔRf : ΔRf ≠ 0) (hlam₀ : lam₀ ≠ 0)
    (hF : HasLaw F (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hg_cont : Continuous g) (hg_one : 0 < g 1) :
    ¬ Integrable (fun ω ↦ climateTemperatureResponse ΔRf lam₀ (F ω)) P := by
  intro hint
  refine not_integrable_roeBakerClimateSensitivity_of_continuous_pdf hlam₀ hF hg_cont hg_one ?_
  refine (hint.mul_const ΔRf⁻¹).congr (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [climateTemperatureResponse_def, mul_assoc, mul_inv_cancel₀ hΔRf, mul_one]

/-- **Remark S5 (Section S1, line 768, temperature response under Gaussian feedback)**: for
$\Delta R_f \neq 0$, $\lambda_0 \neq 0$, and $F \sim \mathcal{N}(\mu, v)$ with $v \neq 0$,
$\Delta T = \lambda(F) \cdot \Delta R_f$ has no finite first moment. -/
theorem not_integrable_climateTemperatureResponse_of_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {μ ΔRf lam₀ : ℝ} {v : ℝ≥0}
    (hΔRf : ΔRf ≠ 0) (hlam₀ : lam₀ ≠ 0) (hF : HasLaw F (gaussianReal μ v) P) (hv : v ≠ 0) :
    ¬ Integrable (fun ω ↦ climateTemperatureResponse ΔRf lam₀ (F ω)) P := by
  have hF_pdf : HasLaw F (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal μ v x)) P := by
    rwa [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def] at hF
  exact not_integrable_climateTemperatureResponse_of_continuous_pdf hΔRf hlam₀ hF_pdf
    (continuous_gaussianPDFReal μ v) (gaussianPDFReal_pos μ v 1 hv)

end RoeBakerClimateSensitivity

end Papers.arxiv_2311_01053

end
