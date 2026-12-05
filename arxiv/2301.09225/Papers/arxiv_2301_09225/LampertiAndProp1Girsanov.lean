module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Diffusion.LampertiTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2301_09225.NoiseAndOrnsteinUhlenbeck
public import Papers.arxiv_2301_09225.StationarityReversingOU
public import Papers.arxiv_2301_09225.Theorem1Girsanov

import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.TimeMeasure

/-!
# Section 4.2 Girsanov Bridges: Corollary 4 OU Filtering and Autonomous Lamperti SDEs

Formalizes the continuous-time Girsanov SDE and stochastic-law bridges for Section 4.2
(Corollary 4) and Appendix D, together with the autonomous Lamperti-transform extension of
Proposition 1 (Section 2), of Max-Olivier Hongler and Daniele Rinaldo, *Skew-Normal Diffusions*
(`arXiv:2301.09225 (v4)`, dated 2025-11-19), under standard Lean axioms:

1. **Corollary 4 (Section 4.2, Eqs. (32)–(33), Appendix D Eq. (67)) process-level Girsanov
   SDE and joint/marginal law bridge**:
   `ouNoiseZDrift_eq_timeVarDrift`, `map_stationaryOUProcess_prod_brownian`, and
   `ouNoise_girsanov_sde_and_law`.
2. **Lamperti-transform Itô-SDE and Girsanov bridge (autonomous bounded positive $C^1$
   volatility)**: `lampertiDoobMeasure_eq_timeVarDoobMeasure`,
   `isItoProcess_lampertiBrownianProcess_base`, `lamperti_girsanov_sde_and_law`, and
   `lamperti_const_girsanov_sde_and_law`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2301_09225

/-! ### Corollary 4: Bivariate Gaussian joint law and Girsanov SDE bridge -/

section Corollary4Girsanov

/-- Exact pointwise equality between Corollary 4's noise drift `ouNoiseZDrift` and Proposition 1's
inverse-Mills drift `timeVarDrift`. -/
theorem ouNoiseZDrift_eq_timeVarDrift (sgn T s z : ℝ) :
    ouNoiseZDrift sgn T s z = timeVarDrift sgn T s z := by
  rw [ouNoiseZDrift_def, timeVarDrift_def, timeVarSkewness_def]
  congr 1
  · ring
  · congr 1; ring

private lemma aeEq_intervalIntegral_toL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ⇑(∫ u in (0 : ℝ)..(t : ℝ), f u • hW.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), f u * W u.toNNReal ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hB := hW.toIsPreBrownianReal
  have hW_adap : StronglyAdapted ℱ W := fun r ↦ (hW.adapted r).stronglyMeasurable
  have hW_pred : IsStronglyPredictable ℱ W := hW_adap.isStronglyPredictable_of_continuous hW_cont
  have hF_sm : StronglyMeasurable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ f u * W u.toNNReal ω) :=
    (hf.measurable.comp measurable_fst).stronglyMeasurable.mul
      ((hW_pred.mono ℱ.predictable_le_prod).comp_measurable
        (continuous_real_toNNReal.measurable.prodMap measurable_id))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) t) hf.continuousOn
  let C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  have hF_int : Integrable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ f u * W u.toNNReal ω)
      ((volume.restrict (uIoc (0 : ℝ) (t : ℝ))).prod P) := by
    refine ⟨hF_sm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_sm.aestronglyMeasurable.eNorm]
    have hfin : (∫⁻ _ in uIoc (0 : ℝ) (t : ℝ), ENNReal.ofReal (C * (1 + (t : ℝ)))) < ⊤ := by
      rw [setLIntegral_const, uIoc_of_le t.coe_nonneg, Real.volume_Ioc, sub_zero]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_uIoc fun u hu ↦ ?_) hfin
    rw [uIoc_of_le t.coe_nonneg] at hu
    have hfu : |f u| ≤ C :=
      (by simpa only [Real.norm_eq_abs] using hM u ⟨hu.1.le, hu.2⟩ : |f u| ≤ M).trans
        (le_max_left M 0)
    have hWsq_int : Integrable (fun ω ↦ (W u.toNNReal ω) ^ 2) P :=
      ((Lp.memLp (hB.toL2 u.toNNReal)).ae_eq (hB.coeFn_toL2 u.toNNReal)).integrable_sq
    have hWsq_val : ∫ ω, (W u.toNNReal ω) ^ 2 ∂P = u := by
      have hcomp := (hB.hasLaw_eval u.toNNReal).integral_comp
        (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
      simpa [TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal u hu.1.le] using hcomp
    have hdom_int : Integrable (fun ω ↦ C * (1 + (W u.toNNReal ω) ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add hWsq_int).const_mul C
    calc ∫⁻ ω, ‖f u * W u.toNNReal ω‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (C * (1 + (W u.toNNReal ω) ^ 2)) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul hfu ?_ (abs_nonneg _) hC_nn)
          nlinarith [sq_nonneg (|W u.toNNReal ω| - 1), sq_abs (W u.toNNReal ω)]
      _ = ENNReal.ofReal (∫ ω, C * (1 + (W u.toNNReal ω) ^ 2) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hdom_int (.of_forall fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (C * (1 + u)) := by
          rw [integral_const_mul, integral_add (integrable_const _) hWsq_int, integral_const,
            probReal_univ, smul_eq_mul, one_mul, hWsq_val]
      _ ≤ ENNReal.ofReal (C * (1 + (t : ℝ))) := ENNReal.ofReal_le_ofReal (by gcongr; exact hu.2)
  let Z : Lp ℝ 2 P := ∫ u in (0 : ℝ)..(t : ℝ), f u • hB.toL2 u.toNNReal
  have hZ_int : Integrable (⇑Z) P := (Lp.memLp Z).integrable one_le_two
  have hG_int : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), f u * W u.toNNReal ω) P :=
    hF_int.integral_prod_right.congr (.of_forall fun ω ↦ by
      dsimp only [Function.uncurry]
      rw [uIoc_of_le t.coe_nonneg, ← intervalIntegral.integral_of_le t.coe_nonneg])
  refine MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq (⇑Z) _ hZ_int hG_int
    fun A hA _ ↦ ?_
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℝ))
  have hLZ : L Z = ∫ ω in A, Z ω ∂P := L2.inner_indicatorConstLp_one hA (measure_ne_top P A) Z
  have hL_comm : L Z = ∫ u in (0 : ℝ)..(t : ℝ), L (f u • hB.toL2 u.toNNReal) :=
    (L.intervalIntegral_comp_comm
      ((hf.smul hB.continuous_toL2_toNNReal).intervalIntegrable 0 t)).symm
  have hL_pt (u : ℝ) : L (f u • hB.toL2 u.toNNReal) = ∫ ω in A, f u * W u.toNNReal ω ∂P := by
    rw [map_smul, smul_eq_mul,
      show L (hB.toL2 u.toNNReal) = ∫ ω in A, (hB.toL2 u.toNNReal) ω ∂P from
        L2.inner_indicatorConstLp_one hA (measure_ne_top P A) _,
      setIntegral_congr_ae hA ((hB.coeFn_toL2 u.toNNReal).mono fun _ h _ ↦ h),
      ← integral_const_mul]
  rw [← hLZ, hL_comm]
  simp_rw [hL_pt]
  exact MeasureTheory.intervalIntegral_integral_swap
    (hF_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

private lemma ouBivariateGaussianPDF_eq_mul_gaussianPDFReal {v₁ v₂ rho : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hrho : |rho| < 1) (u z : ℝ) :
    let w : ℝ≥0 := NNReal.mk (v₁ * (1 - rho ^ 2))
      (mul_nonneg hv₁.le (by nlinarith [abs_lt.mp hrho]))
    ouBivariateGaussianPDF v₁ v₂ rho u z =
      gaussianPDFReal 0 (NNReal.mk v₂ hv₂.le) z *
        gaussianPDFReal 0 w (u - rho * √v₁ / √v₂ * z) := by
  intro w
  have h1rho : 0 < 1 - rho ^ 2 := by nlinarith [abs_lt.mp hrho]
  have hs₁ := sqrt_pos.mpr hv₁; have hs₂ := sqrt_pos.mpr hv₂
  have hc := sqrt_pos.mpr h1rho; have hs2π := sqrt_pos.mpr (by positivity : 0 < 2 * π)
  have hpref : (2 * π * √(v₁ * v₂ * (1 - rho ^ 2)))⁻¹ =
      (√(2 * π * v₂))⁻¹ * (√(2 * π * (v₁ * (1 - rho ^ 2))))⁻¹ := by
    rw [sqrt_mul (mul_pos hv₁ hv₂).le (1 - rho ^ 2), sqrt_mul hv₁.le v₂,
      sqrt_mul (by positivity) v₂, sqrt_mul (by positivity) (v₁ * (1 - rho ^ 2)),
      sqrt_mul hv₁.le (1 - rho ^ 2)]
    field_simp [hs₁.ne', hs₂.ne', hc.ne', hs2π.ne', pi_ne_zero]; rw [sq_sqrt (by positivity)]
  have hexp : -(u ^ 2 / v₁ - 2 * rho * u * z / √(v₁ * v₂) + z ^ 2 / v₂) / (2 * (1 - rho ^ 2)) =
      -z ^ 2 / (2 * v₂) + -(u - rho * √v₁ / √v₂ * z) ^ 2 / (2 * (v₁ * (1 - rho ^ 2))) := by
    have hc1 : 2 * rho * u * z / (√v₁ * √v₂) = 2 * rho * u * z * √v₁ * √v₂ / (v₁ * v₂) := by
      field_simp [hs₁.ne', hs₂.ne', hv₁.ne', hv₂.ne']; rw [sq_sqrt hv₁.le, sq_sqrt hv₂.le]
    have hsq : (u - rho * √v₁ / √v₂ * z) ^ 2 =
        u ^ 2 - 2 * rho * u * z * √v₁ / √v₂ + rho ^ 2 * z ^ 2 * v₁ / v₂ := by
      rw [sub_sq, mul_pow, div_pow, mul_pow, sq_sqrt hv₁.le, sq_sqrt hv₂.le]; ring
    have hc2 : 2 * rho * u * z * √v₁ / √v₂ = 2 * rho * u * z * (√v₁ * √v₂) / v₂ := by
      field_simp [hs₂.ne', hv₂.ne']; rw [sq_sqrt hv₂.le]
    rw [sqrt_mul hv₁.le v₂, hc1, hsq, hc2]; field_simp [hv₁.ne', hv₂.ne', h1rho.ne']; ring
  rw [ouBivariateGaussianPDF_def, gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only [w, NNReal.coe_mk]
  rw [sub_zero, sub_zero, hpref, hexp, exp_add]; ring

private lemma map_prod_gaussianReal_shear {w v : ℝ≥0} (hw : w ≠ 0) (hv : v ≠ 0) (m α : ℝ) :
    ((gaussianReal 0 w).prod (gaussianReal 0 v)).map
        (fun q : ℝ × ℝ ↦ (m + α * q.2 + q.1, q.2)) =
      (volume.prod volume).withDensity fun p ↦
        ENNReal.ofReal (gaussianPDFReal 0 v p.2 * gaussianPDFReal 0 w (p.1 - (m + α * p.2))) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (m + α * q.2 + q.1, q.2)
  have hΦ : Measurable Φ :=
    ((measurable_const.add (measurable_const.mul measurable_snd)).add measurable_fst).prodMk
      measurable_snd
  ext A hA
  rw [Measure.map_apply hΦ hA, withDensity_apply _ hA]
  have h1 : ((gaussianReal 0 w).prod (gaussianReal 0 v)) (Φ ⁻¹' A) =
      ∫⁻ q, (Φ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
        ∂((gaussianReal 0 w).prod (gaussianReal 0 v)) :=
    (lintegral_indicator_one (hΦ hA)).symm
  rw [h1, lintegral_prod_symm (fun q ↦ (Φ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) q)
    (measurable_const.indicator (hΦ hA)).aemeasurable]
  have hinner (z : ℝ) :
      (∫⁻ u, (Φ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, z) ∂gaussianReal 0 w) =
        ∫⁻ x, gaussianPDF 0 w (x - (m + α * z)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z) := by
    have hslice : Measurable fun u : ℝ ↦ (Φ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, z) :=
      (measurable_const.indicator (hΦ hA)).comp (measurable_id.prodMk measurable_const)
    rw [gaussianReal_of_var_ne_zero 0 hw,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 w) hslice,
      ← MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun x ↦ gaussianPDF 0 w (x - (m + α * z)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z))
        (m + α * z)]
    refine lintegral_congr fun u ↦ ?_
    simp only [Pi.mul_apply, add_sub_cancel_left]
    by_cases hu : (m + α * z + u, z) ∈ A
    · have hu' : (u, z) ∈ Φ ⁻¹' A := hu
      simp only [indicator_of_mem hu, indicator_of_mem hu']
    · have hu' : (u, z) ∉ Φ ⁻¹' A := hu
      simp only [indicator_of_notMem hu, indicator_of_notMem hu']
  simp_rw [hinner]
  have hshift_meas : Measurable fun p : ℝ × ℝ ↦ p.1 - (m + α * p.2) :=
    measurable_fst.sub (measurable_const.add (measurable_const.mul measurable_snd))
  have hmeas_inner : Measurable fun z : ℝ ↦
      ∫⁻ x, gaussianPDF 0 w (x - (m + α * z)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z) :=
    (((measurable_gaussianPDF 0 w).comp hshift_meas).mul
      (measurable_const.indicator hA)).lintegral_prod_left'
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 v) hmeas_inner]
  simp only [Pi.mul_apply]
  have hpull : (∫⁻ z, gaussianPDF 0 v z *
        ∫⁻ x, gaussianPDF 0 w (x - (m + α * z)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z)) =
      ∫⁻ z, ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 v z * gaussianPDFReal 0 w (x - (m + α * z))) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z) :=
    lintegral_congr fun z ↦ by
      have hm_z : Measurable fun x : ℝ ↦
          gaussianPDF 0 w (x - (m + α * z)) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z) :=
        ((measurable_gaussianPDF 0 w).comp (measurable_id.sub measurable_const)).mul
          ((measurable_const.indicator hA).comp (measurable_id.prodMk measurable_const))
      rw [← lintegral_const_mul _ hm_z]
      exact lintegral_congr fun x ↦ by
        rw [gaussianPDF_def, gaussianPDF_def, ← mul_assoc,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hdens_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal 0 v p.2 * gaussianPDFReal 0 w (p.1 - (m + α * p.2))) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p :=
    ((((measurable_gaussianPDFReal 0 v).comp measurable_snd).mul
      ((measurable_gaussianPDFReal 0 w).comp hshift_meas)).ennreal_ofReal).mul
      (measurable_const.indicator hA)
  rw [hpull, ← lintegral_prod_symm _ hdens_meas.aemeasurable, ← lintegral_indicator hA]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp, mul_one]
  · simp only [indicator_of_notMem hp, mul_zero]

/-- **Base-measure bivariate Gaussian joint law for Corollary 4**: under `P`, at every `t > 0`,
`(stationaryOUProcess lam x₀ W t, W t)` has the exact bivariate Gaussian joint density
`ouBivariateGaussianPDF (ouVarMinus lam t) t (ouNoiseCorr lam t) (x - x₀ e^{-λt}) z` on `ℝ × ℝ`. -/
theorem map_stationaryOUProcess_prod_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω ↦ (stationaryOUProcess lam x₀ W t ω, W t ω)) =
      (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal
        (ouBivariateGaussianPDF (ouVarMinus lam (t : ℝ)) (t : ℝ)
          (ouNoiseCorr lam (t : ℝ)) (p.1 - x₀ * rexp (-lam * (t : ℝ))) p.2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hB := hW.toIsPreBrownianReal
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hv₁ : 0 < ouVarMinus lam (t : ℝ) := ouVarMinus_pos hlam htR
  have hrho : |ouNoiseCorr lam (t : ℝ)| < 1 := abs_ouNoiseCorr_lt_one hlam htR
  have h1rho : 0 < 1 - ouNoiseCorr lam (t : ℝ) ^ 2 := by nlinarith [abs_lt.mp hrho]
  let φ : ℝ → ℝ := fun r ↦ rexp (-lam * ((t : ℝ) - r))
  have hφ_cd : ContDiff ℝ 1 φ := by fun_prop
  have hφ_deriv : deriv φ = fun r ↦ lam * φ r := funext fun r ↦ by
    have hsub : HasDerivAt (fun x ↦ (t : ℝ) - x) (-1) r :=
      ((hasDerivAt_const r (t : ℝ)).sub (hasDerivAt_id' r)).congr_deriv (by simp)
    exact ((hsub.const_mul (-lam)).exp.congr_deriv (by dsimp only [φ]; ring)).deriv
  let kLp : Lp ℝ 2 (timeMeasure t) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure t
      (by fun_prop : Continuous fun r : ℝ≥0 ↦ φ r)).toLp (fun r : ℝ≥0 ↦ φ r)
  have hkLp_ae : ⇑kLp =ᵐ[timeMeasure t] fun r : ℝ≥0 ↦ φ r := MemLp.coeFn_toLp _
  let e₁ : Lp ℝ 2 (timeMeasure t) := Lp.const 2 (timeMeasure t) 1
  have he₁_ae : ⇑e₁ =ᵐ[timeMeasure t] fun _ : ℝ≥0 ↦ (1 : ℝ) := Lp.coeFn_const 2 (timeMeasure t) 1
  let α : ℝ := ouNoiseCov lam (t : ℝ) / (t : ℝ)
  let kPerp : Lp ℝ 2 (timeMeasure t) := kLp - α • e₁
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = (t : ℝ) := by
    rw [L2.inner_def,
      integral_congr_ae (he₁_ae.mono fun s hs ↦ by simp [hs] :
        (fun s ↦ ⟪e₁ s, e₁ s⟫_ℝ) =ᵐ[timeMeasure t] fun _ ↦ (1 : ℝ)),
      integral_const, smul_eq_mul, mul_one, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
  have hk_e₁_inner : ⟪kLp, e₁⟫_ℝ = ouNoiseCov lam (t : ℝ) := by
    rw [L2.inner_def,
      integral_congr_ae (hkLp_ae.mp (he₁_ae.mono fun s h2 h1 ↦ by simp [h1, h2]) :
        (fun s ↦ ⟪kLp s, e₁ s⟫_ℝ) =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ φ (s : ℝ)),
      timeMeasure_def, ← nnvolume_def, integral_nnvolume_Ioc_eq_intervalIntegral φ t]
    have hd : ∀ r ∈ uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun x ↦ rexp (-lam * ((t : ℝ) - x)) / lam) (φ r) r := fun r _ ↦ by
      have hsub : HasDerivAt (fun x ↦ (t : ℝ) - x) (-1) r :=
        ((hasDerivAt_const r (t : ℝ)).sub (hasDerivAt_id' r)).congr_deriv (by simp)
      refine ((hsub.const_mul (-lam)).exp.div_const lam).congr_deriv ?_
      dsimp only [φ]; field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hφ_cd.continuous.intervalIntegrable 0 t),
      sub_self, mul_zero, exp_zero, sub_zero, ← sub_div, ouNoiseCov_def]
  have horth : ⟪kPerp, e₁⟫_ℝ = 0 := by
    dsimp only [kPerp, α]
    rw [inner_sub_left, real_inner_smul_left, hk_e₁_inner, he₁_inner]; field_simp [htR.ne']; ring
  have hk_norm_sq : ‖kLp‖ ^ 2 = ouVarMinus lam (t : ℝ) := by
    rw [← hB.norm_wienerIntegralL2 t kLp,
      hB.norm_wienerIntegralL2_ornsteinUhlenbeck_sq t hlam.ne' hkLp_ae, ouVarMinus_def]
  have hkPerp_norm_sq :
      ‖kPerp‖ ^ 2 = ouVarMinus lam (t : ℝ) * (1 - ouNoiseCorr lam (t : ℝ) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪kPerp, kPerp⟫_ℝ = ⟪kLp, kLp⟫_ℝ - 2 * α * ⟪kLp, e₁⟫_ℝ + α ^ 2 * ⟪e₁, e₁⟫_ℝ := by
      dsimp only [kPerp]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e₁ kLp]
      ring
    have hcorr2 :
        ouNoiseCorr lam (t : ℝ) ^ 2 = ouNoiseCov lam (t : ℝ) ^ 2 / (ouVarMinus lam t * t) := by
      rw [ouNoiseCorr_def, div_pow, sq_sqrt (mul_pos hv₁ htR).le]
    rw [h1, real_inner_self_eq_norm_sq, hk_norm_sq, hk_e₁_inner, he₁_inner, hcorr2]
    dsimp only [α]; field_simp [hv₁.ne', htR.ne']; ring
  let U : Lp ℝ 2 P := hB.wienerIntegralL2 t kPerp
  let V : Lp ℝ 2 P := hB.wienerIntegralL2 t e₁
  have hind : IndepFun (⇑U) (⇑V) P := (hB.indepFun_wienerIntegralL2_iff t kPerp e₁).mpr horth
  have hU_law : HasLaw (⇑U) (gaussianReal 0 (‖kPerp‖₊ ^ 2)) P := hB.hasLaw_wienerIntegralL2 t kPerp
  have hV_ae : ⇑V =ᵐ[P] W t := by
    simpa only [V, e₁, hB.wienerIntegralL2_one t] using hB.coeFn_toL2 t
  have hV_law : HasLaw (⇑V) (gaussianReal 0 t) P := (hB.hasLaw_eval t).congr hV_ae
  have hprod_law : P.map (fun ω ↦ (U ω, V ω)) =
      (gaussianReal 0 (‖kPerp‖₊ ^ 2)).prod (gaussianReal 0 t) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (Lp.stronglyMeasurable U).aemeasurable
      (Lp.stronglyMeasurable V).aemeasurable).mp hind, hU_law.map_eq, hV_law.map_eq]
  let m : ℝ := x₀ * rexp (-lam * (t : ℝ))
  have hIBP := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral t hφ_cd hkLp_ae
  have hW_int_ae := aeEq_intervalIntegral_toL2 hW hW_cont
    (by fun_prop : Continuous fun r ↦ lam * φ r) t
  have hdecomp : hB.wienerIntegralL2 t kLp = U + α • V := by
    conv_lhs => rw [show kLp = kPerp + α • e₁ by simp [kPerp]]
    rw [map_add, map_smul]
  have hpair_ae : (fun ω ↦ (stationaryOUProcess lam x₀ W t ω, W t ω)) =ᵐ[P]
      fun ω ↦ (m + α * V ω + U ω, V ω) := by
    filter_upwards [Lp.coeFn_sub (φ t • hB.toL2 t)
        (∫ u in (0 : ℝ)..(t : ℝ), deriv φ u • hB.toL2 u.toNNReal),
      Lp.coeFn_smul (φ t) (hB.toL2 t), hB.coeFn_toL2 t, hW_int_ae, hV_ae,
      Lp.coeFn_add U (α • V), Lp.coeFn_smul α V] with ω hsub hsm hto hint hV hadd hsmV
    have hX1 : (hB.wienerIntegralL2 t kLp) ω = W t ω -
        lam * ∫ u in (0 : ℝ)..(t : ℝ), φ u * W u.toNNReal ω := by
      rw [hIBP, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hto,
        show φ t = 1 by dsimp only [φ]; simp, one_mul, hφ_deriv, hint,
        ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hX2 : (hB.wienerIntegralL2 t kLp) ω = U ω + α * V ω := by
      rw [hdecomp, hadd, Pi.add_apply, hsmV, Pi.smul_apply, smul_eq_mul]
    exact Prod.ext (by
      rw [stationaryOUProcess_def, ouNoiseXProcess_def, Real.toNNReal_coe]; dsimp only [m]
      linarith [hX1, hX2]) hV.symm
  have hΦ_meas : Measurable fun q : ℝ × ℝ ↦ (m + α * q.2 + q.1, q.2) := by fun_prop
  have hmap_eq : P.map (fun ω ↦ (stationaryOUProcess lam x₀ W t ω, W t ω)) =
      ((gaussianReal 0 (‖kPerp‖₊ ^ 2)).prod (gaussianReal 0 t)).map
        (fun q : ℝ × ℝ ↦ (m + α * q.2 + q.1, q.2)) := by
    rw [Measure.map_congr hpair_ae, ← hprod_law,
      AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
        ((Lp.stronglyMeasurable U).aemeasurable.prodMk (Lp.stronglyMeasurable V).aemeasurable)]
    rfl
  have hw_ne : ‖kPerp‖₊ ^ 2 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_pow, coe_nnNorm, hkPerp_norm_sq]
    exact (mul_pos hv₁ h1rho).ne'
  rw [hmap_eq, map_prod_gaussianReal_shear hw_ne ht.ne' m α]
  congr 1; ext p; congr 1
  have hα_eq : α = ouNoiseCorr lam (t : ℝ) * √(ouVarMinus lam (t : ℝ)) / √(t : ℝ) := by
    dsimp only [α]; rw [ouNoiseCorr_def, sqrt_mul hv₁.le (t : ℝ)]
    field_simp [(sqrt_pos.mpr hv₁).ne', (sqrt_pos.mpr htR).ne']; rw [sq_sqrt htR.le]
  have hw_eq : ‖kPerp‖₊ ^ 2 =
      NNReal.mk (ouVarMinus lam (t : ℝ) * (1 - ouNoiseCorr lam (t : ℝ) ^ 2))
        (mul_nonneg hv₁.le h1rho.le) :=
    NNReal.coe_injective (by
      simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_mk] using hkPerp_norm_sq)
  have hsplit := ouBivariateGaussianPDF_eq_mul_gaussianPDFReal hv₁ htR hrho (p.1 - m) p.2
  rw [show NNReal.mk (t : ℝ) htR.le = t from NNReal.coe_injective rfl, ← hw_eq, ← hα_eq] at hsplit
  rw [hsplit]; congr 2; ring

private lemma lintegral_ouNoiseJointPDF_eq {sgn lam T x₀ : ℝ} {t : ℝ≥0}
    (hsgn : sgn = 1 ∨ sgn = -1) (hlam : 0 < lam) (ht0 : 0 < t) (htT : (t : ℝ) < T) (x : ℝ) :
    ∫⁻ z : ℝ, ENNReal.ofReal (ouNoiseJointPDF sgn lam T x₀ (t : ℝ) x z) =
      ENNReal.ofReal (ouNoiseMarginalPDF sgn lam T x₀ (t : ℝ) x) := by
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have hv₁ := ouVarMinus_pos hlam htR
  have hrho := abs_ouNoiseCorr_lt_one hlam htR
  have h1rho : 0 < 1 - ouNoiseCorr lam (t : ℝ) ^ 2 := by nlinarith [abs_lt.mp hrho]
  let w : ℝ≥0 := NNReal.mk (ouVarMinus lam (t : ℝ) * (1 - ouNoiseCorr lam (t : ℝ) ^ 2))
    (mul_nonneg hv₁.le h1rho.le)
  have hnn : ∀ z : ℝ, 0 ≤ ouNoiseJointPDF sgn lam T x₀ (t : ℝ) x z := fun z ↦ by
    rw [ouNoiseJointPDF_def, ouBivariateGaussianPDF_def]
    exact mul_nonneg (mul_nonneg zero_le_two (stdGaussianCDF_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (by positivity)) (exp_pos _).le)
  have hmeas : Measurable fun z : ℝ ↦ ouNoiseJointPDF sgn lam T x₀ (t : ℝ) x z := by
    simp_rw [ouNoiseJointPDF_def, ouBivariateGaussianPDF_def]
    exact (measurable_const.mul (continuous_stdGaussianCDF.measurable.comp (by fun_prop))).mul
      (measurable_const.mul (Real.measurable_exp.comp (by fun_prop)))
  have hint : Integrable (fun z ↦ ouNoiseJointPDF sgn lam T x₀ (t : ℝ) x z) volume := by
    let K : ℝ := 2 * (√(2 * π * (w : ℝ)))⁻¹
    refine ((integrable_gaussianPDFReal 0 t).const_mul K).mono' hmeas.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn z), ouNoiseJointPDF_def,
      ouBivariateGaussianPDF_eq_mul_gaussianPDFReal hv₁ htR hrho,
      show NNReal.mk (t : ℝ) htR.le = t from NNReal.coe_injective rfl]
    let u := x - x₀ * rexp (-lam * (t : ℝ)) -
      ouNoiseCorr lam (t : ℝ) * √(ouVarMinus lam (t : ℝ)) / √(t : ℝ) * z
    have h1 : stdGaussianCDF (sgn * z / √(T - (t : ℝ))) ≤ 1 := stdGaussianCDF_le_one _
    have h2 : gaussianPDFReal 0 w u ≤ (√(2 * π * (w : ℝ)))⁻¹ := by
      rw [gaussianPDFReal_def]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have h3 : 2 * stdGaussianCDF (sgn * z / √(T - (t : ℝ))) *
          (gaussianPDFReal 0 t z * gaussianPDFReal 0 w u) ≤
        2 * 1 * (gaussianPDFReal 0 t z * (√(2 * π * (w : ℝ)))⁻¹) := by
      have hnn1 := gaussianPDFReal_nonneg 0 t z
      have hnn2 := gaussianPDFReal_nonneg 0 w u
      have hnn3 := stdGaussianCDF_nonneg (sgn * z / √(T - (t : ℝ)))
      nlinarith [mul_le_mul_of_nonneg_left h2 hnn1,
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hnn1 hnn2)]
    exact h3.trans_eq (by dsimp only [K]; ring)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    integral_ouNoiseJointPDF_eq_ouNoiseMarginalPDF hlam htR htT hsgn]

/-- **Corollary 4 process-level Girsanov SDE and joint/marginal law bridge (Eqs. (32)–(33))**:
under `Q = timeVarDoobMeasure P sgn T 0 W T₀` ($0 < \lambda$, $T_0 < T$):
1. `W_tilde = girsanovDrift W (timeVarControlDrift sgn T 0 W T₀) T₀` is a continuous filtered
   Brownian motion on `(ℱ, Q)` with `Q ≪ P` and `P ≪ Q`.
2. For `Q`-a.e. `ω`, `W` solves `SolvesTimeInhomogAdditiveSDE (ouNoiseZDrift sgn T) T₀ 0` driven
   by `W_tilde`, and `X = stationaryOUProcess lam x₀ W` solves the coupled Ornstein–Uhlenbeck SDE
   `SolvesTimeInhomogAdditiveSDE (fun _ x ↦ -lam * x) T₀ x₀` driven by `W`.
3. At every `0 < t ≤ T₀`, `(X_t, W_t)` has joint density `ouBivariateGaussianPDF` under `P` and
   exact joint density `ouNoiseJointPDF` under `Q`, while `X_t` has exact marginal density
   `ouNoiseMarginalPDF` matching Azzalini's `extendedSkewNormalMeasure`. -/
theorem ouNoise_girsanov_sde_and_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hlam : 0 < lam) (x₀ : ℝ)
    {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    let H := timeVarControlDrift sgn T 0 W T₀
    let Q := timeVarDoobMeasure P sgn T 0 W T₀
    let W_tilde := girsanovDrift W H T₀
    let X := stationaryOUProcess lam x₀ W
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
      (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (ouNoiseZDrift sgn T) (T₀ : ℝ) 0
        (fun r ↦ W_tilde r.toNNReal ω) (fun r ↦ W r.toNNReal ω)) ∧
      (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (fun _ x ↦ -lam * x) (T₀ : ℝ) x₀
        (fun r ↦ W r.toNNReal ω) (fun r ↦ X r.toNNReal ω)) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T₀ →
        P.map (fun ω ↦ (X t ω, W t ω)) =
          (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal
            (ouBivariateGaussianPDF (ouVarMinus lam (t : ℝ)) (t : ℝ)
              (ouNoiseCorr lam (t : ℝ)) (p.1 - x₀ * rexp (-lam * (t : ℝ))) p.2)) ∧
        Q.map (fun ω ↦ (X t ω, W t ω)) =
          (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal
            (ouNoiseJointPDF sgn lam T x₀ (t : ℝ) p.1 p.2)) ∧
        Q.map (X t) =
          volume.withDensity (fun x ↦ ENNReal.ofReal
            (ouNoiseMarginalPDF sgn lam T x₀ (t : ℝ) x)) ∧
        Q.map (X t) =
          extendedSkewNormalMeasure (x₀ * rexp (-lam * (t : ℝ))) √(ouVarMinus lam (t : ℝ))
            (sgn * (-ouNoiseH lam (t : ℝ) /
              √(T * ouSkewVarPlus lam (t : ℝ) - ouNoiseH lam (t : ℝ) ^ 2))) 0 := by
  intro H Q W_tilde X
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, hZ_sde_tv, -⟩ :=
    timeVar_girsanov_sde_and_law hW hW_cont hsgn 0 hT₀
  refine ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, ?_, ?_, fun t ht0 htT₀ ↦ ?_⟩
  · filter_upwards [hZ_sde_tv] with ω hω
    have hdrift : ouNoiseZDrift sgn T = timeVarDrift sgn T :=
      funext₂ (ouNoiseZDrift_eq_timeVarDrift sgn T)
    have hproc : (fun r : ℝ ↦ (0 : ℝ) + W r.toNNReal ω) = fun r ↦ W r.toNNReal ω :=
      funext fun _ ↦ zero_add _
    rwa [hdrift, ← hproc]
  · filter_upwards [hQP hW.eval_zero_ae_eq_zero] with ω hW0
    have hZ_cont : ContinuousOn (fun r : ℝ ↦ W r.toNNReal ω) (Icc 0 (T₀ : ℝ)) :=
      ((hW_cont ω).comp continuous_real_toNNReal).continuousOn
    have hX_sde := (existsUnique_ouNoiseXProcess lam x₀ T₀.coe_nonneg hZ_cont
      (by simpa only [Real.toNNReal_zero] using hW0)).1
    have heqOn : EqOn (fun r : ℝ ↦ X r.toNNReal ω)
        (ouNoiseXProcess lam x₀ (fun r ↦ W r.toNNReal ω)) (Icc 0 (T₀ : ℝ)) := fun r hr ↦ by
      dsimp only [X]; rw [stationaryOUProcess_def, Real.coe_toNNReal r hr.1]
    refine ⟨hX_sde.continuousOn.congr heqOn, fun r hr ↦ ?_⟩
    rw [heqOn hr, hX_sde.eq_at hr]; congr 2
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hr.1] at hu; rw [heqOn ⟨hu.1, hu.2.trans hr.2⟩]
  · have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
    have htT : (t : ℝ) < T := lt_of_le_of_lt (NNReal.coe_le_coe.mpr htT₀) hT₀
    have hP_joint := map_stationaryOUProcess_prod_brownian hW hW_cont hlam x₀ ht0
    have hpair_Ft : Measurable[ℱ t] (fun ω ↦ (X t ω, W t ω)) :=
      (stronglyAdapted_stationaryOUProcess lam x₀ hW.adapted hW_cont t).prodMk (hW.adapted t)
    have hpair_meas : Measurable (fun ω ↦ (X t ω, W t ω)) := hpair_Ft.mono (ℱ.le t) le_rfl
    have hmap_restrict : Q.map (fun ω ↦ (X t ω, W t ω)) =
        (timeVarDoobMeasure P sgn T 0 W t).map (fun ω ↦ (X t ω, W t ω)) := by
      ext A hA
      have hpre_Ft : MeasurableSet[ℱ t] ((fun ω ↦ (X t ω, W t ω)) ⁻¹' A) := hpair_Ft hA
      have hpre : MeasurableSet ((fun ω ↦ (X t ω, W t ω)) ⁻¹' A) := ℱ.le t _ hpre_Ft
      have hlint (s : ℝ≥0) : (timeVarDoobMeasure P sgn T 0 W s) ((fun ω ↦ (X t ω, W t ω)) ⁻¹' A) =
          ENNReal.ofReal (∫ ω in (fun ω ↦ (X t ω, W t ω)) ⁻¹' A,
            timeVarDoobH sgn T (s : ℝ) (0 + W s ω) / timeVarDoobH sgn T 0 0 ∂P) := by
        rw [timeVarDoobMeasure_def, withDensity_apply _ hpre,
          ← ofReal_integral_eq_lintegral_ofReal
            (integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T 0 s).integrableOn
            (.of_forall fun _ ↦ div_nonneg (timeVarDoobH_nonneg _ _ _ _)
              (timeVarDoobH_nonneg _ _ _ _))]
      rw [Measure.map_apply hpair_meas hA, Measure.map_apply hpair_meas hA, hlint T₀, hlint t]
      congr 1
      rw [← setIntegral_condExp (ℱ.le t)
        (integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T 0 T₀) hpre_Ft]
      exact setIntegral_congr_ae hpre
        ((condExp_timeVarDoobH_ratio hW hsgn 0 htT₀ hT₀).mono fun _ hω _ ↦ hω)
    let ψ : ℝ × ℝ → ℝ := fun p ↦ 2 * stdGaussianCDF (sgn * p.2 / √(T - (t : ℝ)))
    have hψ_meas : Measurable ψ :=
      measurable_const.mul (continuous_stdGaussianCDF.measurable.comp (by fun_prop))
    have hratio_eq (ω : Ω) :
        timeVarDoobH sgn T (t : ℝ) (0 + W t ω) / timeVarDoobH sgn T 0 0 = ψ (X t ω, W t ω) := by
      dsimp only [ψ]
      rw [zero_add, timeVarDoobH_def, timeVarDoobH_def, mul_zero, stdGaussianCDF_zero,
        timeVarSkewness_def, div_div_eq_mul_div, div_one, mul_comm _ (2 : ℝ)]
      congr 2; ring
    have hQ_joint : Q.map (fun ω ↦ (X t ω, W t ω)) =
        (volume.prod volume).withDensity fun p ↦ ENNReal.ofReal
          (ouNoiseJointPDF sgn lam T x₀ (t : ℝ) p.1 p.2) := by
      rw [hmap_restrict, timeVarDoobMeasure_def]
      have hdens_eq : (fun ω ↦ ENNReal.ofReal
            (timeVarDoobH sgn T (t : ℝ) (0 + W t ω) / timeVarDoobH sgn T 0 0)) =
          (fun p ↦ ENNReal.ofReal (ψ p)) ∘ (fun ω ↦ (X t ω, W t ω)) :=
        funext fun ω ↦ congrArg ENNReal.ofReal (hratio_eq ω)
      rw [hdens_eq, Measure.map_withDensity_comp hpair_meas hψ_meas.ennreal_ofReal, hP_joint]
      have hbiv_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (ouBivariateGaussianPDF (ouVarMinus lam (t : ℝ)) (t : ℝ) (ouNoiseCorr lam (t : ℝ))
            (p.1 - x₀ * rexp (-lam * (t : ℝ))) p.2) := by
        simp_rw [ouBivariateGaussianPDF_def]
        exact (measurable_const.mul (Real.measurable_exp.comp (by fun_prop))).ennreal_ofReal
      rw [← withDensity_mul _ hbiv_meas hψ_meas.ennreal_ofReal]
      congr 1; ext p; simp only [Pi.mul_apply]
      have hbiv_nn : 0 ≤ ouBivariateGaussianPDF (ouVarMinus lam (t : ℝ)) (t : ℝ)
          (ouNoiseCorr lam (t : ℝ)) (p.1 - x₀ * rexp (-lam * (t : ℝ))) p.2 := by
        rw [ouBivariateGaussianPDF_def]
        exact mul_nonneg (inv_nonneg.mpr (by positivity)) (exp_pos _).le
      rw [← ENNReal.ofReal_mul hbiv_nn, mul_comm, ouNoiseJointPDF_def]
    have hQ_marg : Q.map (X t) = volume.withDensity fun x ↦
        ENNReal.ofReal (ouNoiseMarginalPDF sgn lam T x₀ (t : ℝ) x) := by
      have hfst : Q.map (X t) = (Q.map (fun ω ↦ (X t ω, W t ω))).map Prod.fst := by
        rw [Measure.map_map measurable_fst hpair_meas]; rfl
      rw [hfst, hQ_joint]
      have hjoint_meas : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (ouNoiseJointPDF sgn lam T x₀ (t : ℝ) p.1 p.2) := by
        simp_rw [ouNoiseJointPDF_def, ouBivariateGaussianPDF_def]
        exact ((measurable_const.mul (continuous_stdGaussianCDF.measurable.comp (by fun_prop))).mul
          (measurable_const.mul (Real.measurable_exp.comp (by fun_prop)))).ennreal_ofReal
      ext A hA
      rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
        withDensity_apply _ hA, ← lintegral_indicator (measurable_fst hA),
        lintegral_prod _ (hjoint_meas.indicator (measurable_fst hA)).aemeasurable,
        ← lintegral_indicator hA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp only [indicator_of_mem hx]
        simpa [hx] using lintegral_ouNoiseJointPDF_eq hsgn hlam ht0 htT x
      · simp [hx]
    refine ⟨hP_joint, hQ_joint, hQ_marg, ?_⟩
    rw [hQ_marg, extendedSkewNormalMeasure_def]
    congr 1; ext x
    rw [extendedSkewNormalPDF_zero_tau, ouNoiseMarginalPDF_eq_skewNormalPDF hlam htR htT]

end Corollary4Girsanov

/-! ### Lamperti-transform extension: Itô-SDE and Girsanov change-of-measure bridge -/

section LampertiGirsanov

private lemma isItoProcess_lampertiInv_of_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} {B W dr : ℝ≥0 → Ω → ℝ}
    {σ : ℝ → ℝ} {C : ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z)
    (hσ_le : ∀ z, σ z ≤ C) (a z₀ : ℝ)
    (hY : IsItoProcess ℱ B μ (fun t ω ↦ lampertiTransform σ a z₀ + W t ω) dr 1) :
    let Z := lampertiBrownianProcess σ a z₀ W
    IsItoProcess ℱ B μ Z
      (fun t ω ↦ σ (Z t ω) * dr t ω + (1 / 2 : ℝ) * deriv σ (Z t ω) * σ (Z t ω))
      (fun t ω ↦ σ (Z t ω)) := by
  intro Z
  have htop := tendsto_lampertiTransform_atTop hσ.continuous hσ_pos hσ_le a
  have hbot := tendsto_lampertiTransform_atBot hσ.continuous hσ_pos hσ_le a
  have hcomp := hY.comp_contDiff (contDiff_lampertiInv hσ hσ_pos htop hbot)
  have hμ_eq : (fun (t : ℝ≥0) ω ↦
        deriv (lampertiInv σ a) (lampertiTransform σ a z₀ + W t ω) * dr t ω +
        (1 / 2 : ℝ) * deriv (deriv (lampertiInv σ a)) (lampertiTransform σ a z₀ + W t ω) *
          ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) =
      fun t ω ↦ σ (Z t ω) * dr t ω + (1 / 2 : ℝ) * deriv σ (Z t ω) * σ (Z t ω) := by
    ext t ω
    simp only [Pi.one_apply, one_pow, mul_one]
    rw [deriv_lampertiInv hσ hσ_pos htop hbot, deriv_deriv_lampertiInv hσ hσ_pos htop hbot]
    dsimp only [Z]; rw [lampertiBrownianProcess_def]; ring
  have hσ_eq : (fun (t : ℝ≥0) ω ↦
        deriv (lampertiInv σ a) (lampertiTransform σ a z₀ + W t ω) *
          (1 : ℝ≥0 → Ω → ℝ) t ω) = fun t ω ↦ σ (Z t ω) := by
    ext t ω
    simp only [Pi.one_apply, mul_one]
    rw [deriv_lampertiInv hσ hσ_pos htop hbot]
    dsimp only [Z]; rw [lampertiBrownianProcess_def]
  rwa [hμ_eq, hσ_eq] at hcomp

/-- **Lamperti–Doob measure coincidence**: for any autonomous bounded positive $C^1$ volatility
$\sigma$, the Lamperti Doob measure equals `timeVarDoobMeasure` evaluated at the transformed
initial coordinate $\Lambda(z_0)$. -/
theorem lampertiDoobMeasure_eq_timeVarDoobMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {σ : ℝ → ℝ} {C : ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ z, 0 < σ z) (hσ_le : ∀ z, σ z ≤ C)
    (a sgn T z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    lampertiDoobMeasure P σ a sgn T z₀ W t =
      timeVarDoobMeasure P sgn T (lampertiTransform σ a z₀) W t := by
  rw [lampertiDoobMeasure_def, timeVarDoobMeasure_def]
  congr 1; ext ω; congr 1
  rw [lampertiDoobDensity_def, lampertiBrownianProcess_def,
    lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ hσ_pos hσ_le a,
    self_lampertiOrderIsoOfBounded_symm_apply, timeVarDoobH_def, timeVarDoobH_def,
    timeVarSkewness_def, timeVarSkewness_def, sub_zero]
  congr 2 <;> ring

/-- **Base-measure Itô representation for the Lamperti process**: under the base Brownian law `P`,
`Z_t = Λ⁻¹(Λ(z₀) + W_t)` is a continuous Itô process with drift `(1 / 2) * σ'(Z_t) * σ(Z_t)` and
volatility `σ(Z_t)`. -/
theorem isItoProcess_lampertiBrownianProcess_base {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {σ : ℝ → ℝ} {C : ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z)
    (hσ_le : ∀ z, σ z ≤ C) (a z₀ : ℝ) :
    let Z := lampertiBrownianProcess σ a z₀ W
    IsItoProcess ℱ W P Z
      (fun t ω ↦ (1 / 2 : ℝ) * deriv σ (Z t ω) * σ (Z t ω))
      (fun t ω ↦ σ (Z t ω)) := by
  intro Z
  let y₀ : ℝ := lampertiTransform σ a z₀
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hW_pred : IsStronglyPredictable ℱ W := hW_adap.isStronglyPredictable_of_continuous hW_cont
  have hY : IsItoProcess ℱ W P (fun t ω ↦ y₀ + W t ω) 0 1 := by
    have hsum := (IsItoProcess.const hW hc (ξ := fun _ ↦ y₀) stronglyMeasurable_const).add
      (IsItoProcess.of_brownian hW hc hW_pred)
    have h0 : (0 : ℝ≥0 → Ω → ℝ) + 0 = 0 := zero_add 0
    have h1 : (0 : ℝ≥0 → Ω → ℝ) + 1 = 1 := zero_add 1
    rwa [h0, h1] at hsum
  simpa only [Pi.zero_apply, mul_zero, zero_add] using
    isItoProcess_lampertiInv_of_unit hσ hσ_pos hσ_le a z₀ hY

/-- **Lamperti Girsanov SDE and marginal-law bridge**: under
`Q = lampertiDoobMeasure P σ a sgn T z₀ W T₀` ($T_0 < T$) for any autonomous bounded positive $C^1$
volatility $\sigma$:
1. `W_tilde = girsanovDrift W H T₀` is a continuous filtered Brownian motion on `(ℱ, Q)` with
   `Q ≪ P` and `P ≪ Q`, where `H = timeVarControlDrift sgn T (Λ(z₀)) W T₀`.
2. `Z_t = lampertiBrownianProcess σ a z₀ W t` is an `IsItoProcess` driven by `W_tilde` under `Q`
   with drift `σ(Z_t) * H_t + (1 / 2) * σ'(Z_t) * σ(Z_t)` and volatility `σ(Z_t)`, where on
   `[0, T₀]` the control agrees with `timeVarDrift sgn T t (Λ(Z_t))`.
3. At every `0 < t ≤ T₀`, `Q.map (Z t)` equals the pushforward under `Λ⁻¹` of Azzalini's extended
   skew-normal measure in the Lamperti coordinate. -/
theorem lamperti_girsanov_sde_and_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {σ : ℝ → ℝ} {C : ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z)
    (hσ_le : ∀ z, σ z ≤ C) (a z₀ : ℝ) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    let y₀ := lampertiTransform σ a z₀
    let Z := lampertiBrownianProcess σ a z₀ W
    let H := timeVarControlDrift sgn T y₀ W T₀
    let Q := lampertiDoobMeasure P σ a sgn T z₀ W T₀
    let W_tilde := girsanovDrift W H T₀
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
      IsItoProcess ℱ W_tilde Q Z
        (fun t ω ↦ σ (Z t ω) * H t ω + (1 / 2 : ℝ) * deriv σ (Z t ω) * σ (Z t ω))
        (fun t ω ↦ σ (Z t ω)) ∧
      (∀ t ≤ T₀, ∀ ω, H t ω = timeVarDrift sgn T (t : ℝ) (lampertiTransform σ a (Z t ω))) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T₀ →
        Q.map (Z t) =
          (extendedSkewNormalMeasure y₀ (Real.sqrt (t : ℝ))
            (sgn * Real.sqrt ((t : ℝ) / (T - (t : ℝ))))
            (sgn * y₀ / Real.sqrt T)).map (lampertiInv σ a) := by
  intro y₀ Z H Q W_tilde
  have hQ_eq : Q = timeVarDoobMeasure P sgn T y₀ W T₀ :=
    lampertiDoobMeasure_eq_timeVarDoobMeasure P hσ hσ_pos hσ_le a sgn T z₀ W T₀
  obtain ⟨hH_loc, -, -⟩ := timeVarDoobMeasure_eq_girsanovMeasure hW hW_cont hsgn y₀ hT₀
  obtain ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, -, hlaw⟩ :=
    timeVar_girsanov_sde_and_law hW hW_cont hsgn y₀ hT₀
  rw [← hQ_eq] at hQ_prob hQP hPQ hWQ hBQ hlaw
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hW_pred : IsStronglyPredictable ℱ W := hW_adap.isStronglyPredictable_of_continuous hW_cont
  have hY_Q : IsItoProcess ℱ W_tilde Q (fun t ω ↦ y₀ + W t ω) H 1 := by
    refine ⟨hWQ, hBQ.2, stronglyMeasurable_const.add hW_pred,
      .of_forall fun ω ↦ continuous_const.add (hW_cont ω),
      hH_loc.isStronglyPredictable, hQP hH_loc.ae_integrableOn,
      (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hQP hW.eval_zero_ae_eq_zero,
      hWQ.localItoIntegral_one_indist hBQ.2] with ω hW0 h1 t
    rw [hW0, add_zero, h1 t]
    have hcut : ∫ s in Ioc 0 t, H s ω ∂nnvolume = ∫ s in Ioc 0 (min t T₀), H s ω ∂nnvolume := by
      have hfun : (fun s : ℝ≥0 ↦ H s ω) = (Iic T₀).indicator (fun s ↦ H s ω) := by
        ext s; simp only [Set.indicator_apply, mem_Iic, H, timeVarControlDrift_def]
        split_ifs <;> rfl
      rw [hfun, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [hs.2.trans (min_le_right t T₀)]
    rw [hcut]
    change y₀ + W t ω =
      y₀ + (∫ s in Ioc 0 (min t T₀), H s ω ∂nnvolume) + girsanovDrift W H T₀ t ω
    rw [girsanovDrift_apply]; ring
  have hZ_Q := isItoProcess_lampertiInv_of_unit hσ hσ_pos hσ_le a z₀ hY_Q
  have hΨ_cont : Continuous (lampertiInv σ a) :=
    (contDiff_lampertiInv hσ hσ_pos
      (tendsto_lampertiTransform_atTop hσ.continuous hσ_pos hσ_le a)
      (tendsto_lampertiTransform_atBot hσ.continuous hσ_pos hσ_le a)).continuous
  refine ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, hZ_Q, fun t ht ω ↦ ?_, fun t ht0 htT₀ ↦ ?_⟩
  · dsimp only [H, Z]
    rw [timeVarControlDrift_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      lampertiBrownianProcess_def,
      lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ hσ_pos hσ_le a,
      self_lampertiOrderIsoOfBounded_symm_apply]
  · have hYt_meas : Measurable (fun ω ↦ y₀ + W t ω) :=
      measurable_const.add ((hW.adapted t).mono (ℱ.le t) le_rfl)
    have hcomp_eq : Z t = (lampertiInv σ a) ∘ (fun ω ↦ y₀ + W t ω) := rfl
    rw [hcomp_eq, ← Measure.map_map hΨ_cont.measurable hYt_meas, (hlaw t ht0 htT₀).2]

/-- **Constant-volatility specialization of `lamperti_girsanov_sde_and_law`**: for $\sigma \equiv c
> 0$ (where $\sigma' \equiv 0$), `Z_t = c * (x₀ + W_t)` satisfies both the `IsItoProcess`
representation with zero Itô correction and the exact pathwise SDE
$\mathrm{d}Z_t = c\,\mu_{\mathrm{timeVar}}(t, Z_t / c)\,\mathrm{d}t + c\,\mathrm{d}\widetilde{W}_t$,
with scaled extended skew-normal marginal law at every $t \in (0, T_0]$. -/
theorem lamperti_const_girsanov_sde_and_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {c : ℝ} (hc : 0 < c)
    {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    let H := timeVarControlDrift sgn T x₀ W T₀
    let Q := lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W T₀
    let W_tilde := girsanovDrift W H T₀
    let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ c * (x₀ + W t ω)
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
      IsItoProcess ℱ W_tilde Q Z (fun t ω ↦ c * H t ω) (fun _ _ ↦ c) ∧
      (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (fun s z ↦ c * timeVarDrift sgn T s (z / c))
        (T₀ : ℝ) (c * x₀) (fun r ↦ c * W_tilde r.toNNReal ω) (fun r ↦ Z r.toNNReal ω)) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T₀ →
        Q.map (Z t) =
          extendedSkewNormalMeasure (c * x₀) (c * Real.sqrt (t : ℝ))
            (sgn * Real.sqrt ((t : ℝ) / (T - (t : ℝ)))) (sgn * x₀ / Real.sqrt T) := by
  intro H Q W_tilde Z
  have hσ : ContDiff ℝ 1 (fun _ : ℝ ↦ c) := contDiff_const
  have hlam_c (z : ℝ) : lampertiTransform (fun _ ↦ c) 0 z = z / c := by
    rw [lampertiTransform_const, sub_zero]
  have hlam0 : lampertiTransform (fun _ ↦ c) 0 (c * x₀) = x₀ := by
    rw [hlam_c, mul_div_cancel_left₀ _ hc.ne']
  have hinv_c : lampertiInv (fun _ ↦ c) 0 = fun y ↦ c * y := by
    rw [lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ (fun _ ↦ hc) (fun _ ↦ le_rfl) 0]
    ext y
    apply (lampertiOrderIsoOfBounded hσ (fun _ ↦ hc) (fun _ ↦ le_rfl) 0).injective
    rw [OrderIso.apply_symm_apply, lampertiOrderIsoOfBounded_apply, hlam_c,
      mul_div_cancel_left₀ _ hc.ne']
  have hZ_eq : lampertiBrownianProcess (fun _ ↦ c) 0 (c * x₀) W = Z := by
    ext t ω; simp only [lampertiBrownianProcess_def, hinv_c, hlam0, Z]
  obtain ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, hIto_gen, -, -⟩ :=
    lamperti_girsanov_sde_and_law hW hW_cont hσ (fun _ ↦ hc) (fun _ ↦ le_rfl) 0 (c * x₀) hsgn hT₀
  rw [hlam0] at hWQ hBQ hIto_gen
  have hQ_tv (s : ℝ≥0) :
      lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W s =
        timeVarDoobMeasure P sgn T x₀ W s := by
    simpa only [hlam0] using
      lampertiDoobMeasure_eq_timeVarDoobMeasure P hσ (fun _ ↦ hc) (fun _ ↦ le_rfl) 0 sgn T
        (c * x₀) W s
  obtain ⟨-, -, -, -, -, hSDE_tv, hlaw_tv⟩ :=
    timeVar_girsanov_sde_and_law hW hW_cont hsgn x₀ hT₀
  have hIto : IsItoProcess ℱ W_tilde Q Z (fun t ω ↦ c * H t ω) (fun _ _ ↦ c) := by
    rw [hZ_eq] at hIto_gen
    simpa only [deriv_const, mul_zero, zero_mul, add_zero] using hIto_gen
  refine ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, hIto, ?_, fun t ht0 htT₀ ↦ ?_⟩
  · rw [← hQ_tv T₀] at hSDE_tv
    filter_upwards [hSDE_tv] with ω hω
    refine ⟨continuousOn_const.mul hω.continuousOn, fun r hr ↦ ?_⟩
    have h1 := congrArg (c * ·) (hω.eq_at hr)
    dsimp only [Z] at h1 ⊢
    rw [h1, mul_add, mul_add, ← intervalIntegral.integral_const_mul, mul_sub]
    congr 2
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_div_cancel_left₀ _ hc.ne']
  · have htT : (t : ℝ) < T := lt_of_le_of_lt (NNReal.coe_le_coe.mpr htT₀) hT₀
    have hWt_meas : Measurable (W t) := (hW.adapted t).mono (ℱ.le t) le_rfl
    have hXt_meas : Measurable (fun ω ↦ x₀ + W t ω) := measurable_const.add hWt_meas
    have hmap_Z : Q.map (Z t) =
        (lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W t).map (Z t) := by
      change Q.map ((fun y ↦ c * y) ∘ (fun ω ↦ x₀ + W t ω)) =
        (lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W t).map
          ((fun y ↦ c * y) ∘ (fun ω ↦ x₀ + W t ω))
      dsimp only [Q]
      rw [← Measure.map_map (measurable_const_mul c) hXt_meas,
        ← Measure.map_map (measurable_const_mul c) hXt_meas, hQ_tv T₀, hQ_tv t,
        (hlaw_tv t ht0 htT₀).2, (map_timeVarDoobMeasure_eq hW.toIsPreBrownianReal hsgn x₀ ht0 htT
          hWt_meas).2]
    rw [hmap_Z]
    exact map_lampertiDoobMeasure_const_eq hW.toIsPreBrownianReal hsgn x₀ hc ht0 htT

end LampertiGirsanov

end Papers.arxiv_2301_09225

end
