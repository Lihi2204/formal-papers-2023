module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.GreenFunction
public import Papers.arxiv_2305_16010.ExamplesAndHyperbolic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Asymptotics of Green's Function

This module formalizes the stationary limit of the singular amplitude, weighted regular Green's
kernel, pointwise Green's kernel, two-point Green's kernel, and measure Laplace transform of Olga
S. Rozanova, *"On the solution of the Kolmogorov-Feller equation arising in the model of biological
evolution"*, `arXiv:2305.16010v2` (`Vestnik_eng.tex`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2305_16010.tendsto_greenSingAmp_atTop`: exponential decay of `greenSingAmp`.
* `Papers.arxiv_2305_16010.tendsto_mul_greenRegKernel_atTop_uniform`,
  `Papers.arxiv_2305_16010.tendsto_greenRegKernel_atTop`,
  `Papers.arxiv_2305_16010.tendsto_greenReg_atTop`,
  `Papers.arxiv_2305_16010.tendsto_measureLaplaceTransform_greenMeasure_atTop`: convergence of the
  weighted Green's kernel, pointwise kernel, two-point kernel, and measure Laplace transform to
  `stationaryDensity` for all `p : KFRates`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory
open scoped Real ENNReal FourierTransform ContDiff

/-! ### 1. Singular Amplitude Decay -/

/-- Decay of the singular Dirac amplitude `greenSingAmp p t = e^{-λ t} → 0` as `t → ∞`
(`Vestnik_eng.tex`, line 203). -/
theorem tendsto_greenSingAmp_atTop (p : KFRates) : Tendsto (greenSingAmp p) atTop (𝓝 0) := by
  have hfun : greenSingAmp p = fun t ↦ Real.exp (-(p.rate * t)) :=
    funext (greenSingAmp_eq_exp_rate p)
  rw [hfun]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p.rate_pos)

/-! ### 2. Complex Laplace/Fourier Inversion and Convergence to `stationaryDensity` -/

private lemma convex_halfSpace_re_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at *
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show c = a * c + b * c by rw [← add_mul, hab, one_mul]]

private lemma exp_neg_mul_integrableOn_Ioi' {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) :=
  IntegrableOn.congr_fun (exp_neg_integrableOn_Ioi 0 ha)
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

private lemma analyticOnNhd_laplaceTransformℂ {c : ℝ} {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_int : ∀ σ > c, IntegrableOn (fun u : ℝ ↦ Real.exp (-(σ * u)) * ‖g u‖) (Ioi 0)) :
    AnalyticOnNhd ℂ (laplaceTransformℂ g) {z : ℂ | c < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hz₀' : c < z₀.re := hz₀
  set σ : ℝ := (c + z₀.re) / 2
  set σ' : ℝ := (c + σ) / 2
  set δ : ℝ := z₀.re - σ
  have hcσ' : c < σ' := by dsimp [σ', σ]; linarith
  have hσ'σ : σ' < σ := by dsimp [σ', σ]; linarith
  have hσz : σ < z₀.re := by dsimp [σ]; linarith
  have hδ : 0 < δ := by dsimp [δ, σ]; linarith
  let F : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-(z * (u : ℂ))) * g u
  let F' : ℂ → ℝ → ℂ := fun z u ↦ -((u : ℂ) * Complex.exp (-(z * (u : ℂ))) * g u)
  let bound : ℝ → ℝ := fun u ↦ u * Real.exp (-(σ * u)) * ‖g u‖
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun z ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' (hg_int σ (by dsimp [σ]; linarith))
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, show (-(z₀ * (u : ℂ))).re = -(z₀.re * u) by simp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
    ((Continuous.aestronglyMeasurable (by fun_prop :
      Continuous fun u : ℝ ↦ -((u : ℂ) * Complex.exp (-(z₀ * (u : ℂ)))))).mul hg_meas).congr
      (Eventually.of_forall fun u ↦ by dsimp [F']; ring)
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ δ,
      ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hre_dist : |z.re - z₀.re| < δ := by
      have h1 : |z.re - z₀.re| = |(z - z₀).re| := by simp
      exact h1.trans_lt ((Complex.abs_re_le_norm (z - z₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
    have hσz' : σ < z.re := by linarith [(abs_lt.mp hre_dist).1]
    have hu0 : 0 < u := hu
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le,
      Complex.norm_exp, show (-(z * (u : ℂ))).re = -(z.re * u) by simp]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hu0.le) (norm_nonneg _)
  have h_bound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h1 : IntegrableOn (fun u ↦ u ^ 1 • (Real.exp (-(σ * u)) • ‖g u‖)) (Ioi 0) :=
      integrableOn_mul_pow_exp_neg_mul_of_lt hσ'σ 1 (hg_int σ' hcσ')
    exact h1.congr_fun (fun u _ ↦ by simp only [pow_one, smul_eq_mul, bound]; ring)
      measurableSet_Ioi
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (F · u) (F' z u) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ ↦ -(w * (u : ℂ))) (-(u : ℂ)) z :=
      (((hasDerivAt_id z).mul_const (u : ℂ)).neg).congr_deriv (by simp)
    refine ((h1.cexp).mul_const (g u)).congr_deriv ?_
    dsimp [F']; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  have hfun : (fun z ↦ ∫ u in Ioi (0 : ℝ), F z u) = laplaceTransformℂ g := by
    ext z; rw [laplaceTransformℂ_def]
  rw [hfun] at hd
  exact hd.differentiableAt.differentiableWithinAt

private lemma continuous_mul_greenRegKernel (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun u : ℝ ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0 := by
  have hrew : (fun u : ℝ ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0) =
      fun u : ℝ ↦ ((max 0 u * greenRegKernel p t (max 0 u) : ℝ) : ℂ) := by
    ext u
    by_cases hu : 0 < u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), max_eq_right hu.le]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), max_eq_left (not_lt.mp hu), zero_mul,
        Complex.ofReal_zero]
  rw [hrew]
  have hcont_g : Continuous fun u : ℝ ↦ greenRegKernel p t (max 0 u) :=
    (continuousOn_greenRegKernel_space p ht).comp_continuous
      (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
  exact Complex.continuous_ofReal.comp ((continuous_const.max continuous_id).mul hcont_g)

private lemma continuous_mul_stationaryDensity (p : KFRates) :
    Continuous fun u : ℝ ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0 := by
  let c : ℝ := p.k ^ p.α / Real.Gamma p.α
  have hrew : (fun u : ℝ ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0) =
      fun u : ℝ ↦ ((c * (max 0 u) ^ p.α * Real.exp (-(p.k * max 0 u)) : ℝ) : ℂ) := by
    ext u
    by_cases hu : 0 < u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), max_eq_right hu.le, stationaryDensity_def]
      dsimp only [ProbabilityTheory.gammaPDFReal, c]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.le h]
      have hpow : u * u ^ (p.α - 1) = u ^ p.α := by
        calc u * u ^ (p.α - 1) = u ^ (1 : ℝ) * u ^ (p.α - 1) := by rw [Real.rpow_one]
          _ = u ^ (1 + (p.α - 1)) := (Real.rpow_add hu _ _).symm
          _ = u ^ p.α := by congr 1; ring
      rw [← hpow]; congr 1; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), max_eq_left (not_lt.mp hu),
        Real.zero_rpow p.α_pos.ne', mul_zero, zero_mul, Complex.ofReal_zero]
  rw [hrew]
  have hrpow : Continuous fun u : ℝ ↦ (max 0 u) ^ p.α :=
    (continuous_const.max continuous_id).rpow_const (fun _ ↦ Or.inr p.α_pos.le)
  exact Complex.continuous_ofReal.comp ((continuous_const.mul hrpow).mul (by fun_prop))

private lemma integrableOn_mul_greenRegKernel_exp (p : KFRates) {t σ : ℝ} (ht : 0 ≤ t)
    (hσ : -p.k / 2 < σ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(σ * u)) * ‖((u * greenRegKernel p t u : ℝ) : ℂ)‖)
      (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := abs_greenRegKernel_le_exp_half p ht le_rfl
  set σ₀ : ℝ := (σ - p.k / 2) / 2
  have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-((σ₀ + p.k / 2) * u)) • (1 : ℝ)) (Ioi 0) :=
    (exp_neg_mul_integrableOn_Ioi' (a := σ₀ + p.k / 2) (by dsimp [σ₀]; linarith)).congr_fun
      (fun _ _ ↦ by simp only [smul_eq_mul, mul_one]) measurableSet_Ioi
  have hmul : IntegrableOn (fun u : ℝ ↦ u ^ 1 • (Real.exp (-((σ + p.k / 2) * u)) • (1 : ℝ)))
      (Ioi 0) :=
    integrableOn_mul_pow_exp_neg_mul_of_lt (w := σ + p.k / 2) (by dsimp [σ₀]; linarith) 1 hbase
  have hdom : IntegrableOn (fun u : ℝ ↦ C * (u * Real.exp (-((σ + p.k / 2) * u)))) (Ioi 0) :=
    IntegrableOn.congr_fun (hmul.const_mul C)
      (fun _ _ ↦ by simp only [pow_one, smul_eq_mul, mul_one]) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp (-(σ * u)) * ‖((u * greenRegKernel p t u : ℝ) : ℂ)‖)
      (volume.restrict (Ioi 0)) := by
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(σ * u)) *
        ‖if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0‖) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(σ * u))).mul
        (continuous_mul_greenRegKernel p ht).norm
    refine hcont.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  simp only [Real.norm_eq_abs, abs_mul, Complex.norm_real, abs_of_pos (Real.exp_pos _),
    abs_abs, abs_of_pos hu0]
  calc Real.exp (-(σ * u)) * (u * |greenRegKernel p t u|)
      ≤ Real.exp (-(σ * u)) * (u * (C * Real.exp (-(p.k * u / 2)))) := by
        gcongr; exact hbd t ⟨le_rfl, le_rfl⟩ u hu0.le
    _ = C * (u * Real.exp (-((σ + p.k / 2) * u))) := by
        rw [show Real.exp (-(σ * u)) * (u * (C * Real.exp (-(p.k * u / 2)))) =
          C * (u * (Real.exp (-(σ * u)) * Real.exp (-(p.k * u / 2)))) by ring, ← Real.exp_add]
        congr 3; ring

private lemma rpow_one_mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x * x ^ (a - 1) = x ^ a := by
  calc x * x ^ (a - 1) = x ^ (1 : ℝ) * x ^ (a - 1) := by rw [Real.rpow_one]
    _ = x ^ (1 + (a - 1)) := (Real.rpow_add hx _ _).symm
    _ = x ^ a := by congr 1; ring

private lemma integrable_mul_causal_of_exp {f : ℝ → ℝ}
    (hf_cont : Continuous fun u : ℝ ↦ if 0 < u then ((u * f u : ℝ) : ℂ) else 0)
    (hf_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(0 * u)) * ‖((u * f u : ℝ) : ℂ)‖) (Ioi 0)) :
    Integrable fun u : ℝ ↦ if 0 < u then ((u * f u : ℝ) : ℂ) else 0 := by
  rw [show (fun u : ℝ ↦ if 0 < u then ((u * f u : ℝ) : ℂ) else 0) =
      Set.indicator (Ioi 0) (fun u ↦ ((u * f u : ℝ) : ℂ)) from rfl,
    integrable_indicator_iff measurableSet_Ioi]
  refine (integrable_norm_iff ?_).mp (hf_exp.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)
  refine hf_cont.aestronglyMeasurable.restrict.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]

private lemma integrableOn_mul_stationaryDensity_exp (p : KFRates) {σ : ℝ} (hσ : -p.k < σ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(σ * u)) * ‖((u * stationaryDensity p u : ℝ) : ℂ)‖)
      (Ioi 0) := by
  let c : ℝ := p.k ^ p.α / Real.Gamma p.α
  have hdom0 : IntegrableOn (fun u : ℝ ↦ u ^ p.α * Real.exp (-((σ + p.k) * u))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := p.α) (p := 1) (b := σ + p.k)
      (by linarith [p.α_pos]) zero_lt_one (by linarith)).congr_fun
      (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hdom0.const_mul c) (fun u hu ↦ ?_) measurableSet_Ioi
  have hu0 : 0 < u := hu
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu0.le (by
    rw [stationaryDensity_def]; exact gammaPDFReal_nonneg p.α_pos p.k_pos u)),
    stationaryDensity_def]
  dsimp only [ProbabilityTheory.gammaPDFReal, c]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0.le h]
  have hexp : Real.exp (-(σ * u)) * Real.exp (-(p.k * u)) = Real.exp (-((σ + p.k) * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc c * (u ^ p.α * Real.exp (-((σ + p.k) * u)))
      = c * (u ^ p.α * (Real.exp (-(σ * u)) * Real.exp (-(p.k * u)))) := by rw [hexp]
    _ = Real.exp (-(σ * u)) * (u * (c * u ^ (p.α - 1) * Real.exp (-(p.k * u)))) := by
        rw [← rpow_one_mul_rpow_sub_one hu0 p.α]; ring

private lemma mem_slitPlane_add_mul_exp (p : KFRates) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : -p.k / 2 < z.re) :
    (p.k : ℂ) + z ∈ Complex.slitPlane ∧
      (p.k : ℂ) + z * (Real.exp (-(p.β * t)) : ℂ) ∈ Complex.slitPlane := by
  have hk_pos := p.k_pos
  have he_pos : 0 < Real.exp (-(p.β * t)) := Real.exp_pos _
  have he_le1 : Real.exp (-(p.β * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.β_pos])
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl ?_), Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
  · simp only [Complex.add_re, Complex.ofReal_re]; linarith
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rcases le_or_gt 0 z.re with hz0 | hz0 <;> nlinarith

private lemma analytic_eqOn_halfSpace {F G : ℂ → ℂ} {c : ℝ} (hc : c < 1)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | c < z.re}) (hG : AnalyticOnNhd ℂ G {z : ℂ | c < z.re})
    (hreal : ∀ w : ℝ, 0 < w → F (w : ℂ) = G (w : ℂ)) : EqOn F G {z : ℂ | c < z.re} := by
  refine hF.eqOn_of_preconnected_of_frequently_eq hG
    (convex_halfSpace_re_gt c).isPreconnected (show c < (1 : ℂ).re by simpa using hc) ?_
  let u : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hu_tend : Tendsto u atTop (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n h1 ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp)
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).trans (by simp)
    · have h1' : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ = 1 := Complex.ofReal_injective (by simpa [u] using h1)
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hfreq : ∀ᶠ n : ℕ in atTop, F (u n) = G (u n) :=
    Eventually.of_forall fun n ↦ hreal (1 + ((n : ℝ) + 1)⁻¹) (by positivity)
  exact hu_tend.frequently hfreq.frequently

private lemma laplaceTransformℂ_ofReal {f : ℝ → ℝ} (w : ℝ) :
    laplaceTransformℂ (fun u ↦ (f u : ℂ)) (w : ℂ) = ((laplaceTransform f w : ℝ) : ℂ) := by
  rw [laplaceTransformℂ_def, laplaceTransform_def,
    show ((∫ x in Ioi (0 : ℝ), Real.exp (-(w * x)) • f x : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), ((Real.exp (-(w * x)) • f x : ℝ) : ℂ) from integral_ofReal.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp [Complex.ofReal_exp]

private lemma laplaceTransformℂ_mul_greenRegKernel (p : KFRates) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : -p.k / 2 < z.re) :
    laplaceTransformℂ (fun u ↦ ((u * greenRegKernel p t u : ℝ) : ℂ)) z =
      ((p.α * p.k * (1 - Real.exp (-(p.β * t))) : ℝ) : ℂ) *
        (((p.k : ℂ) + z * (Real.exp (-(p.β * t)) : ℂ)) ^ ((p.α - 1 : ℝ) : ℂ)) /
          (((p.k : ℂ) + z) ^ ((p.α + 1 : ℝ) : ℂ)) := by
  let e : ℝ := Real.exp (-(p.β * t))
  let F : ℂ → ℂ := laplaceTransformℂ (fun u ↦ ((u * greenRegKernel p t u : ℝ) : ℂ))
  let G : ℂ → ℂ := fun w ↦ ((p.α * p.k * (1 - e) : ℝ) : ℂ) *
    (((p.k : ℂ) + w * (e : ℂ)) ^ ((p.α - 1 : ℝ) : ℂ)) /
      (((p.k : ℂ) + w) ^ ((p.α + 1 : ℝ) : ℂ))
  have hF_an : AnalyticOnNhd ℂ F {w : ℂ | -p.k / 2 < w.re} := by
    refine analyticOnNhd_laplaceTransformℂ ?_
      (fun σ hσ ↦ integrableOn_mul_greenRegKernel_exp p ht hσ)
    refine (continuous_mul_greenRegKernel p ht).aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
  have hG_an : AnalyticOnNhd ℂ G {w : ℂ | -p.k / 2 < w.re} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    obtain ⟨h1, h2⟩ := mem_slitPlane_add_mul_exp p ht hw
    have hd1 : DifferentiableAt ℂ
        (fun ζ : ℂ ↦ ((p.k : ℂ) + ζ * (e : ℂ)) ^ ((p.α - 1 : ℝ) : ℂ)) w :=
      ((((hasDerivAt_id w).mul_const (e : ℂ)).const_add (p.k : ℂ)).cpow_const h2).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ((p.k : ℂ) + ζ) ^ ((p.α + 1 : ℝ) : ℂ)) w :=
      (((hasDerivAt_id w).const_add (p.k : ℂ)).cpow_const h1).differentiableAt
    have hne : ((p.k : ℂ) + w) ^ ((p.α + 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1)]; exact Complex.exp_ne_zero _
    exact ((hd1.const_mul _).div hd2 hne).differentiableWithinAt
  have hreal : ∀ w : ℝ, 0 < w → F (w : ℂ) = G (w : ℂ) := fun w hw ↦ by
    have hdlap := hasDerivAt_laplaceTransform (f := greenRegKernel p t) (w₀ := -p.k / 4) (w := w)
      (by linarith [p.k_pos]) (integrableOn_greenRegKernel_exp_neg_mul p ht (by linarith [p.k_pos]))
    have heq_nhds : laplaceTransform (greenRegKernel p t) =ᶠ[𝓝 w]
        fun u ↦ laplaceGreenImage p t u 0 - greenSingAmp p t :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hw) fun u (hu : 0 < u) ↦ by
        dsimp only
        rw [laplaceTransform_greenRegKernel p ht (by linarith [p.k_pos]), laplaceGreenImage_def]
        simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    have hd_img := hasDerivAt_laplaceGreenImage_w p ht (w := w) (by linarith [p.k_pos]) 0
    have hwk_pos : 0 < w + p.k := by linarith [p.k_pos]
    have hnum_pos : 0 < w * e + p.k := by dsimp [e]; nlinarith [Real.exp_pos (-(p.β * t)), p.k_pos]
    have hlap_mul : laplaceTransform (fun u ↦ u * greenRegKernel p t u) w =
        p.α * p.k * (1 - e) * (w * e + p.k) ^ (p.α - 1) / (w + p.k) ^ (p.α + 1) := by
      have h1 : laplaceTransform (fun u ↦ u * greenRegKernel p t u) w =
          -deriv (laplaceTransform (greenRegKernel p t)) w := by
        have hd := hdlap.deriv; simp only [smul_eq_mul] at hd; linarith
      rw [h1, heq_nhds.deriv_eq, deriv_sub_const, hd_img.deriv, laplaceGreenImage_def]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, sub_zero]
      rw [Real.div_rpow hnum_pos.le hwk_pos.le,
        show (w * e + p.k) ^ (p.α - 1) = (w * e + p.k) ^ p.α / (w * e + p.k) by
          rw [Real.rpow_sub hnum_pos, Real.rpow_one],
        show (w + p.k) ^ (p.α + 1) = (w + p.k) * (w + p.k) ^ p.α by
          rw [Real.rpow_add hwk_pos, Real.rpow_one, mul_comm]]
      dsimp only [e]; field_simp [hwk_pos.ne', hnum_pos.ne']; ring
    rw [show F (w : ℂ) = ((laplaceTransform (fun u ↦ u * greenRegKernel p t u) w : ℝ) : ℂ) from
      laplaceTransformℂ_ofReal w, hlap_mul]
    simp only [G]; push_cast
    rw [Complex.ofReal_cpow hnum_pos.le (p.α - 1), Complex.ofReal_cpow hwk_pos.le (p.α + 1)]
    push_cast; simp [e, add_comm, mul_comm]
  exact analytic_eqOn_halfSpace (by linarith [p.k_pos] : -p.k / 2 < 1) hF_an hG_an hreal hz

private lemma laplaceTransformℂ_mul_stationaryDensity (p : KFRates) {z : ℂ}
    (hz : -p.k / 2 < z.re) :
    laplaceTransformℂ (fun u ↦ ((u * stationaryDensity p u : ℝ) : ℂ)) z =
      ((p.α * p.k ^ p.α : ℝ) : ℂ) / (((p.k : ℂ) + z) ^ ((p.α + 1 : ℝ) : ℂ)) := by
  let F : ℂ → ℂ := laplaceTransformℂ (fun u ↦ ((u * stationaryDensity p u : ℝ) : ℂ))
  let G : ℂ → ℂ := fun w ↦ ((p.α * p.k ^ p.α : ℝ) : ℂ) / (((p.k : ℂ) + w) ^ ((p.α + 1 : ℝ) : ℂ))
  have hF_an : AnalyticOnNhd ℂ F {w : ℂ | -p.k / 2 < w.re} := by
    refine analyticOnNhd_laplaceTransformℂ ?_
      (fun σ hσ ↦ integrableOn_mul_stationaryDensity_exp p (by linarith [p.k_pos]))
    refine (continuous_mul_stationaryDensity p).aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0 h]
  have hG_an : AnalyticOnNhd ℂ G {w : ℂ | -p.k / 2 < w.re} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have hw' : -p.k / 2 < w.re := hw
    have h1 : (p.k : ℂ) + w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith [p.k_pos]))
    have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ ((p.k : ℂ) + ζ) ^ ((p.α + 1 : ℝ) : ℂ)) w :=
      (((hasDerivAt_id w).const_add (p.k : ℂ)).cpow_const h1).differentiableAt
    have hne : ((p.k : ℂ) + w) ^ ((p.α + 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1)]; exact Complex.exp_ne_zero _
    exact ((differentiableAt_const _).div hd hne).differentiableWithinAt
  have hreal : ∀ w : ℝ, 0 < w → F (w : ℂ) = G (w : ℂ) := fun w hw ↦ by
    have hcongr : EqOn (fun u ↦ u * stationaryDensity p u)
        (fun u ↦ (p.α / p.k) * ProbabilityTheory.gammaPDFReal (p.α + 1) p.k u) (Ioi 0) := by
      intro u hu
      have hu0 : 0 < u := hu
      dsimp only
      rw [stationaryDensity_def]
      dsimp only [ProbabilityTheory.gammaPDFReal]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu0.le h, ite_eq_left_iff.mpr fun h ↦ absurd hu0.le h,
        add_sub_cancel_right, Real.Gamma_add_one p.α_pos.ne', Real.rpow_add p.k_pos, Real.rpow_one]
      rw [show u * (p.k ^ p.α / Real.Gamma p.α * u ^ (p.α - 1) * Real.exp (-(p.k * u))) =
        (p.k ^ p.α / Real.Gamma p.α) * (u * u ^ (p.α - 1)) * Real.exp (-(p.k * u)) by ring,
        rpow_one_mul_rpow_sub_one hu0 p.α]
      field_simp [p.α_pos.ne', p.k_pos.ne', (Real.Gamma_pos_of_pos p.α_pos).ne']
    have hwk_pos : 0 < w + p.k := by linarith [p.k_pos]
    have hlap : laplaceTransform (fun u ↦ u * stationaryDensity p u) w =
        (p.α * p.k ^ p.α) / (w + p.k) ^ (p.α + 1) := by
      rw [laplaceTransform_congr hcongr,
        show (fun u ↦ (p.α / p.k) * ProbabilityTheory.gammaPDFReal (p.α + 1) p.k u) =
          fun u ↦ (p.α / p.k) • ProbabilityTheory.gammaPDFReal (p.α + 1) p.k u from rfl,
        laplaceTransform_smul, laplaceTransform_gammaPDFReal (by linarith [p.α_pos]) p.k_pos
          (by linarith [p.k_pos]), smul_eq_mul, Real.div_rpow p.k_pos.le hwk_pos.le,
        Real.rpow_add p.k_pos, Real.rpow_one]
      field_simp [p.k_pos.ne']
    rw [show F (w : ℂ) = ((laplaceTransform (fun u ↦ u * stationaryDensity p u) w : ℝ) : ℂ) from
      laplaceTransformℂ_ofReal w, hlap]
    simp only [G]; push_cast
    rw [Complex.ofReal_cpow hwk_pos.le (p.α + 1)]; push_cast; simp [add_comm]
  exact analytic_eqOn_halfSpace (by linarith [p.k_pos] : -p.k / 2 < 1) hF_an hG_an hreal hz

private lemma norm_cpow_of_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (r : ℝ) :
    ‖ζ ^ (r : ℂ)‖ = ‖ζ‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp,
    show (Complex.log ζ * (r : ℂ)).re = r * Real.log ‖ζ‖ by
      simp [Complex.mul_re, Complex.log_re, mul_comm],
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ), mul_comm]

private lemma integrable_add_sq_rpow {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    Integrable fun ξ : ℝ ↦ (c ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-q / 2) := by
  let g : ℝ → ℝ := fun ξ ↦ (c ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-q / 2)
  have hg_cont : Continuous g := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hIoi : IntegrableOn g (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show -q < -1 by linarith) zero_lt_one)
      (hg_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ1 : 1 < ξ := hξ
    have hξ0 : 0 < ξ := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h1 : ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h2pi hξ0.le]
    have h2 : (c ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-q / 2) ≤ (ξ ^ (2 : ℝ)) ^ (-q / 2) := by
      simpa [Real.rpow_two] using Real.rpow_le_rpow_of_nonpos (pow_pos hξ0 2)
        (by linarith [sq_nonneg c]) (by linarith)
    exact h2.trans_eq (by rw [← Real.rpow_mul hξ0.le]; congr 1; ring)
  have hIio : IntegrableOn g (Iio (-1)) := by
    have h2 : Integrable (fun ξ ↦ Set.indicator (Ioi (1 : ℝ)) g (-ξ)) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hIoi).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine h2.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hξ : ξ ∈ Iio (-1 : ℝ)
    · have hneg : -ξ ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi]; linarith [show ξ < -1 from hξ]
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hneg]; dsimp [g]; ring_nf
    · have hneg : -ξ ∉ Ioi (1 : ℝ) := by
        simp only [mem_Ioi]; simp only [mem_Iio] at hξ; linarith
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hneg]
  have huniv : (Iio (-1 : ℝ) ∪ Icc (-1) 1) ∪ Ioi 1 = univ := by
    ext ξ; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : ξ < -1
    · left; left; exact h1
    · by_cases h2 : ξ ≤ 1
      · left; right; exact ⟨not_lt.mp h1, h2⟩
      · right; exact lt_of_not_ge h2
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hg_cont.continuousOn.integrableOn_Icc).union hIoi

private lemma re_zero_add_two_pi_I_mul_gt (p : KFRates) (ξ : ℝ) :
    -p.k / 2 < (((0 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re := by
  rw [show ((0 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
      (((2 * Real.pi * ξ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
  linarith [p.k_pos]

private lemma fourier_mul_greenRegKernel_eq (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0) ξ =
      ((p.α * p.k * (1 - Real.exp (-(p.β * t))) : ℝ) : ℂ) *
        (((p.k : ℂ) + (2 * Real.pi * ξ * Real.exp (-(p.β * t)) : ℝ) * Complex.I) ^
          ((p.α - 1 : ℝ) : ℂ)) /
          (((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ)) := by
  have hlap := laplaceTransformℂ_eq_fourier_indicator
    (fun u ↦ ((u * greenRegKernel p t u : ℝ) : ℂ)) 0 ξ
  have h1 : (fun x : ℝ ↦ if 0 < x then ((x * greenRegKernel p t x : ℝ) : ℂ) else 0) =
      Set.indicator (Ioi 0) (fun x ↦ (Real.exp (-(0 * x)) : ℂ) *
        ((x * greenRegKernel p t x : ℝ) : ℂ)) := by ext x; simp [Set.indicator]
  rw [h1, ← hlap, laplaceTransformℂ_mul_greenRegKernel p ht (re_zero_add_two_pi_I_mul_gt p ξ)]
  congr 2 <;> push_cast <;> ring

private lemma fourier_mul_stationaryDensity_eq (p : KFRates) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0) ξ =
      ((p.α * p.k ^ p.α : ℝ) : ℂ) /
        (((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ)) := by
  have hlap := laplaceTransformℂ_eq_fourier_indicator
    (fun u ↦ ((u * stationaryDensity p u : ℝ) : ℂ)) 0 ξ
  have h1 : (fun x : ℝ ↦ if 0 < x then ((x * stationaryDensity p x : ℝ) : ℂ) else 0) =
      Set.indicator (Ioi 0) (fun x ↦ (Real.exp (-(0 * x)) : ℂ) *
        ((x * stationaryDensity p x : ℝ) : ℂ)) := by ext x; simp [Set.indicator]
  rw [h1, ← hlap, laplaceTransformℂ_mul_stationaryDensity p (re_zero_add_two_pi_I_mul_gt p ξ)]
  congr 2; push_cast; ring

private lemma continuousAt_add_mul_I_cpow (c a r : ℝ) (hc : 0 < c) (ξ : ℝ) :
    ContinuousAt (fun η : ℝ ↦ ((c : ℂ) + (a * η : ℝ) * Complex.I) ^ (r : ℂ)) ξ := by
  have h1 : (c : ℂ) + (a * ξ : ℝ) * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact hc))
  have hc_pow : ContinuousAt (fun ζ : ℂ ↦ ζ ^ (r : ℂ)) ((c : ℂ) + (a * ξ : ℝ) * Complex.I) :=
    ((hasDerivAt_id _).cpow_const h1).continuousAt
  have hc_base : ContinuousAt (fun η : ℝ ↦ (c : ℂ) + (a * η : ℝ) * Complex.I) ξ :=
    (by fun_prop : Continuous fun η : ℝ ↦ (c : ℂ) + (a * η : ℝ) * Complex.I).continuousAt
  exact ContinuousAt.comp (g := fun ζ : ℂ ↦ ζ ^ (r : ℂ))
    (f := fun η : ℝ ↦ (c : ℂ) + (a * η : ℝ) * Complex.I) hc_pow hc_base

private lemma continuous_fourier_mul_greenRegKernel (p : KFRates) {t : ℝ} (ht : 0 ≤ t) :
    Continuous
      (𝓕 fun u : ℝ ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0) := by
  rw [funext (fourier_mul_greenRegKernel_eq p ht)]
  refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
  have h1 : (p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact p.k_pos))
  have hne : ((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1)]; exact Complex.exp_ne_zero _
  have hc1 : ContinuousAt (fun η : ℝ ↦
      ((p.k : ℂ) + (2 * Real.pi * η * Real.exp (-(p.β * t)) : ℝ) * Complex.I) ^
        ((p.α - 1 : ℝ) : ℂ)) ξ :=
    (continuousAt_add_mul_I_cpow p.k (2 * Real.pi * Real.exp (-(p.β * t))) (p.α - 1)
      p.k_pos ξ).congr (Eventually.of_forall fun η ↦ by
        simp only [mul_assoc, mul_comm η (Real.exp (-(p.β * t)))])
  have hc2 := continuousAt_add_mul_I_cpow p.k (2 * Real.pi) (p.α + 1) p.k_pos ξ
  exact (hc1.const_mul ((p.α * p.k * (1 - Real.exp (-(p.β * t))) : ℝ) : ℂ)).div hc2 hne

private lemma continuous_fourier_mul_stationaryDensity (p : KFRates) :
    Continuous
      (𝓕 fun u : ℝ ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0) := by
  rw [funext (fourier_mul_stationaryDensity_eq p)]
  refine continuous_iff_continuousAt.mpr fun ξ ↦ ?_
  have h1 : (p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact p.k_pos))
  have hne : ((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1)]; exact Complex.exp_ne_zero _
  exact continuousAt_const.div
    (continuousAt_add_mul_I_cpow p.k (2 * Real.pi) (p.α + 1) p.k_pos ξ) hne

private lemma norm_cpow_add_mul_I (p : KFRates) (y r : ℝ) :
    ‖((p.k : ℂ) + (y : ℂ) * Complex.I) ^ (r : ℂ)‖ = (p.k ^ 2 + y ^ 2) ^ (r / 2) := by
  have hne : (p.k : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    linarith [p.k_pos]
  have hnorm : ‖(p.k : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (p.k ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im]
    ring_nf
  rw [norm_cpow_of_ne_zero hne r, hnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

private noncomputable def fourierHalfBound (p : KFRates) (ξ : ℝ) : ℝ :=
  if p.α ≤ 1 then p.α * p.k ^ p.α * (p.k ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-(p.α + 1) / 2)
  else p.α * p.k * (p.k ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-(2 : ℝ) / 2)

private lemma integrable_fourierHalfBound (p : KFRates) : Integrable (fourierHalfBound p) := by
  by_cases hα : p.α ≤ 1
  · rw [show fourierHalfBound p = fun ξ ↦
        p.α * p.k ^ p.α * (p.k ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-(p.α + 1) / 2) from
      funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hα h]
    exact (integrable_add_sq_rpow p.k_pos (by linarith [p.α_pos] : 1 < p.α + 1)).const_mul _
  · rw [show fourierHalfBound p = fun ξ ↦
        p.α * p.k * (p.k ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ (-(2 : ℝ) / 2) from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα]
    exact (integrable_add_sq_rpow p.k_pos (by norm_num : (1 : ℝ) < 2)).const_mul _

private lemma norm_laplace_ratio_le (p : KFRates) {c e : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (_he0 : 0 ≤ e) (he1 : e ≤ 1) (w : ℝ) :
    p.α * p.k * c * (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) /
        (p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2) ≤
      if p.α ≤ 1 then p.α * p.k ^ p.α * (p.k ^ 2 + w ^ 2) ^ (-(p.α + 1) / 2)
      else p.α * p.k * (p.k ^ 2 + w ^ 2) ^ (-(2 : ℝ) / 2) := by
  have hα_pos := p.α_pos; have hk_pos := p.k_pos
  have hkw_pos : 0 < p.k ^ 2 + w ^ 2 := by positivity
  have hden_pos : 0 < (p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2) := Real.rpow_pos_of_pos hkw_pos _
  by_cases hα : p.α ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h,
      show -(p.α + 1) / 2 = -((p.α + 1) / 2) by ring, Real.rpow_neg hkw_pos.le, div_eq_mul_inv]
    have hnum_le : (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) ≤ p.k ^ (p.α - 1) := by
      have hle : (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) ≤ (p.k ^ 2) ^ ((p.α - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hk_pos 2)
          (by linarith [sq_nonneg (w * e)]) (by linarith)
      refine hle.trans_eq ?_
      rw [← Real.rpow_natCast p.k 2, ← Real.rpow_mul hk_pos.le]; congr 1; ring
    have hmul_num : p.α * p.k * c * (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) ≤
        p.α * p.k * 1 * p.k ^ (p.α - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by positivity)) hnum_le
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    calc p.α * p.k * c * (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) *
          ((p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2))⁻¹
        ≤ (p.α * p.k * 1 * p.k ^ (p.α - 1)) * ((p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul_num (inv_nonneg.mpr hden_pos.le)
      _ = p.α * p.k ^ p.α * ((p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2))⁻¹ := by
          rw [mul_one, mul_assoc p.α p.k, rpow_one_mul_rpow_sub_one hk_pos p.α]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, show -(2 : ℝ) / 2 = -1 by ring,
      Real.rpow_neg_one, ← div_eq_mul_inv]
    have hα_gt : 1 < p.α := lt_of_not_ge hα
    have hwe2 : (w * e) ^ 2 ≤ w ^ 2 := by nlinarith [sq_nonneg w, show e ^ 2 ≤ 1 by nlinarith]
    have hnum_le : (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) ≤
        (p.k ^ 2 + w ^ 2) ^ ((p.α - 1) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hpow_split : (p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2) =
        (p.k ^ 2 + w ^ 2) ^ ((p.α - 1) / 2) * (p.k ^ 2 + w ^ 2) := by
      rw [show (p.α + 1) / 2 = (p.α - 1) / 2 + 1 by ring, Real.rpow_add hkw_pos, Real.rpow_one]
    have hmul_num : p.α * p.k * c * (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) ≤
        p.α * p.k * 1 * (p.k ^ 2 + w ^ 2) ^ ((p.α - 1) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by positivity)) hnum_le
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    calc p.α * p.k * c * (p.k ^ 2 + (w * e) ^ 2) ^ ((p.α - 1) / 2) /
          (p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2)
        ≤ p.α * p.k * 1 * (p.k ^ 2 + w ^ 2) ^ ((p.α - 1) / 2) /
            (p.k ^ 2 + w ^ 2) ^ ((p.α + 1) / 2) := div_le_div_of_nonneg_right hmul_num hden_pos.le
      _ = p.α * p.k / (p.k ^ 2 + w ^ 2) := by
          rw [mul_one, hpow_split]
          field_simp [(Real.rpow_pos_of_pos hkw_pos ((p.α - 1) / 2)).ne']

private lemma norm_fourier_mul_greenRegKernel_le (p : KFRates) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    ‖𝓕 (fun u : ℝ ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0) ξ‖ ≤
      fourierHalfBound p ξ := by
  have hα_pos := p.α_pos; have hk_pos := p.k_pos
  set e : ℝ := Real.exp (-(p.β * t))
  have he_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.β_pos])
  rw [fourier_mul_greenRegKernel_eq p ht ξ, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg hα_pos.le hk_pos.le) (sub_nonneg.mpr he_le1)),
    norm_cpow_add_mul_I p (2 * Real.pi * ξ * e), norm_cpow_add_mul_I p (2 * Real.pi * ξ)]
  exact norm_laplace_ratio_le p (sub_nonneg.mpr he_le1) (by linarith [Real.exp_pos (-(p.β * t))])
    (Real.exp_pos _).le he_le1 (2 * Real.pi * ξ)

private lemma norm_fourier_mul_stationaryDensity_le (p : KFRates) (ξ : ℝ) :
    ‖𝓕 (fun u : ℝ ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0) ξ‖ ≤
      fourierHalfBound p ξ := by
  have hα_pos := p.α_pos; have hk_pos := p.k_pos
  rw [fourier_mul_stationaryDensity_eq p ξ, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hα_pos.le (Real.rpow_nonneg hk_pos.le _)),
    norm_cpow_add_mul_I p (2 * Real.pi * ξ)]
  have hle := norm_laplace_ratio_le p zero_le_one le_rfl le_rfl zero_le_one (2 * Real.pi * ξ)
  have hbase : (p.k ^ 2 + (2 * Real.pi * ξ * 0) ^ 2) ^ ((p.α - 1) / 2) = p.k ^ (p.α - 1) := by
    rw [mul_zero, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast p.k 2,
      ← Real.rpow_mul hk_pos.le]
    congr 1; ring
  rw [hbase, mul_one, mul_assoc p.α p.k, rpow_one_mul_rpow_sub_one hk_pos p.α] at hle
  exact hle

/-- Convergence in `L¹(ℝ)` of the Fourier transform of `u ↦ u * greenRegKernel p t u` (on
`(0, ∞)`) to the Fourier transform of `u ↦ u * stationaryDensity p u` (`Vestnik_eng.tex`, lines
208–214) for all `p : KFRates`. -/
theorem tendsto_mul_greenRegKernel_atTop_uniform (p : KFRates) :
    Tendsto (fun t ↦ ∫ ξ : ℝ,
      ‖𝓕 (fun u : ℝ ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0) ξ -
        𝓕 (fun u : ℝ ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0) ξ‖)
      atTop (𝓝 0) := by
  let f : ℝ → ℝ → ℂ := fun t u ↦ if 0 < u then ((u * greenRegKernel p t u : ℝ) : ℂ) else 0
  let f_st : ℝ → ℂ := fun u ↦ if 0 < u then ((u * stationaryDensity p u : ℝ) : ℂ) else 0
  let bound : ℝ → ℝ := fun ξ ↦ 2 * fourierHalfBound p ξ
  have hmeas : ∀ᶠ t in atTop, AEStronglyMeasurable (fun ξ : ℝ ↦ ‖𝓕 (f t) ξ - 𝓕 f_st ξ‖) volume := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((continuous_fourier_mul_greenRegKernel p ht).sub
      (continuous_fourier_mul_stationaryDensity p)).norm.aestronglyMeasurable
  have hbound_le : ∀ᶠ t in atTop, ∀ᵐ ξ ∂volume, ‖‖𝓕 (f t) ξ - 𝓕 f_st ξ‖‖ ≤ bound ξ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by dsimp [bound]; linarith
      [norm_fourier_mul_greenRegKernel_le p ht ξ, norm_fourier_mul_stationaryDensity_le p ξ])
  have hpt : ∀ᵐ ξ ∂volume, Tendsto (fun t ↦ ‖𝓕 (f t) ξ - 𝓕 f_st ξ‖) atTop (𝓝 0) := by
    filter_upwards with ξ
    have he_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(p.β * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p.β_pos)
    have h1e : Tendsto (fun t : ℝ ↦ ((p.α * p.k * (1 - Real.exp (-(p.β * t))) : ℝ) : ℂ))
        atTop (𝓝 ((p.α * p.k : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp <| by
        simpa using (tendsto_const_nhds (x := p.α * p.k)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub he_tend)
    have h2_base : Tendsto (fun t : ℝ ↦
        (p.k : ℂ) + (2 * Real.pi * ξ * Real.exp (-(p.β * t)) : ℝ) * Complex.I)
        atTop (𝓝 (p.k : ℂ)) := by
      have hr : Tendsto (fun t : ℝ ↦ 2 * Real.pi * ξ * Real.exp (-(p.β * t))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * Real.pi * ξ)).mul he_tend
      simpa using (tendsto_const_nhds (x := (p.k : ℂ))).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul tendsto_const_nhds)
    have h2_cpow : ContinuousAt (fun ζ : ℂ ↦ ζ ^ ((p.α - 1 : ℝ) : ℂ)) (p.k : ℂ) :=
      ((hasDerivAt_id (p.k : ℂ)).cpow_const (Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simpa using p.k_pos)))).continuousAt
    have hlim_val : (((p.α * p.k : ℝ) : ℂ) * ((p.k : ℂ) ^ ((p.α - 1 : ℝ) : ℂ))) /
        (((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ)) =
        𝓕 f_st ξ := by
      rw [fourier_mul_stationaryDensity_eq p ξ, ← Complex.ofReal_cpow p.k_pos.le (p.α - 1),
        ← Complex.ofReal_mul]
      congr 2
      rw [mul_assoc p.α p.k, rpow_one_mul_rpow_sub_one p.k_pos p.α]
    have hlim : Tendsto (fun t : ℝ ↦
        ((p.α * p.k * (1 - Real.exp (-(p.β * t))) : ℝ) : ℂ) *
          (((p.k : ℂ) + (2 * Real.pi * ξ * Real.exp (-(p.β * t)) : ℝ) * Complex.I) ^
            ((p.α - 1 : ℝ) : ℂ)) /
            (((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ)))
        atTop (𝓝 (𝓕 f_st ξ)) := by
      rw [← hlim_val]; exact (h1e.mul (h2_cpow.tendsto.comp h2_base)).div_const _
    have hnorm0 : Tendsto (fun t : ℝ ↦
        ‖((p.α * p.k * (1 - Real.exp (-(p.β * t))) : ℝ) : ℂ) *
            (((p.k : ℂ) + (2 * Real.pi * ξ * Real.exp (-(p.β * t)) : ℝ) * Complex.I) ^
              ((p.α - 1 : ℝ) : ℂ)) /
              (((p.k : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ ((p.α + 1 : ℝ) : ℂ)) -
          𝓕 f_st ξ‖) atTop (𝓝 0) := by
      rw [← norm_zero (E := ℂ), ← sub_self (𝓕 f_st ξ)]; exact (hlim.sub tendsto_const_nhds).norm
    refine hnorm0.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact congrArg (‖· - 𝓕 f_st ξ‖) (fourier_mul_greenRegKernel_eq p ht ξ).symm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence bound hmeas
    hbound_le ((integrable_fourierHalfBound p).const_mul 2) hpt

private lemma abs_mul_greenRegKernel_sub_stationaryDensity_le (p : KFRates) {t : ℝ} (ht : 0 ≤ t)
    {u : ℝ} (hu : 0 < u) :
    |u * greenRegKernel p t u - u * stationaryDensity p u| ≤
      ∫ ξ : ℝ,
        ‖𝓕 (fun v : ℝ ↦ if 0 < v then ((v * greenRegKernel p t v : ℝ) : ℂ) else 0) ξ -
          𝓕 (fun v : ℝ ↦ if 0 < v then ((v * stationaryDensity p v : ℝ) : ℂ) else 0) ξ‖ := by
  let ft : ℝ → ℂ := fun v ↦ if 0 < v then ((v * greenRegKernel p t v : ℝ) : ℂ) else 0
  let fst : ℝ → ℂ := fun v ↦ if 0 < v then ((v * stationaryDensity p v : ℝ) : ℂ) else 0
  have hint1 : Integrable ft volume := integrable_mul_causal_of_exp
    (continuous_mul_greenRegKernel p ht)
    (integrableOn_mul_greenRegKernel_exp p ht (by linarith [p.k_pos]))
  have hint2 : Integrable fst volume := integrable_mul_causal_of_exp
    (continuous_mul_stationaryDensity p)
    (integrableOn_mul_stationaryDensity_exp p (by linarith [p.k_pos]))
  have hF_sub : 𝓕 (ft - fst) = 𝓕 ft - 𝓕 fst := by
    ext ξ
    rw [Pi.sub_apply, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hchar_int : ∀ g : ℝ → ℂ, Continuous g → Integrable g volume →
        Integrable (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v ξ) • g v) volume := fun g hg hgi ↦
      hgi.norm.mono' (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun v : ℝ ↦ Real.fourierChar (-inner ℝ v ξ) • g v))
        (Eventually.of_forall fun _ ↦ by simp [Circle.smul_def])
    simp only [Pi.sub_apply, smul_sub]
    exact integral_sub (hchar_int ft (continuous_mul_greenRegKernel p ht) hint1)
      (hchar_int fst (continuous_mul_stationaryDensity p) hint2)
  have hF_int : Integrable (𝓕 (ft - fst)) volume := by
    rw [hF_sub]
    exact (Integrable.mono' (integrable_fourierHalfBound p)
      (continuous_fourier_mul_greenRegKernel p ht).aestronglyMeasurable
      (Eventually.of_forall (norm_fourier_mul_greenRegKernel_le p ht))).sub
      (Integrable.mono' (integrable_fourierHalfBound p)
      (continuous_fourier_mul_stationaryDensity p).aestronglyMeasurable
      (Eventually.of_forall (norm_fourier_mul_stationaryDensity_le p)))
  have hinv := congrFun (((continuous_mul_greenRegKernel p ht).sub
    (continuous_mul_stationaryDensity p)).fourierInv_fourier_eq (hint1.sub hint2) hF_int) u
  have hlhs : ‖(ft - fst) u‖ = |u * greenRegKernel p t u - u * stationaryDensity p u| := by
    simp only [Pi.sub_apply, ft, fst, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← hlhs, ← hinv, Real.fourierInv_eq, hF_sub]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_))
  dsimp only [Pi.sub_apply]
  simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  rfl

/-- Pointwise convergence of the two-point regular Green's kernel
`greenReg p t x y → stationaryDensity p x` as `t → ∞` for every `p : KFRates`, `x > 0`, and
`y : ℝ` (`Vestnik_eng.tex`, lines 208–214). -/
theorem tendsto_greenReg_atTop (p : KFRates) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Tendsto (fun t ↦ greenReg p t x y) atTop (𝓝 (stationaryDensity p x)) := by
  let u : ℝ → ℝ := fun t ↦ shiftedCoord p.β t x y
  have he_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(p.β * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p.β_pos)
  have hu_tend : Tendsto u atTop (𝓝 x) := by
    simpa [u, shiftedCoord_apply] using
      (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := y)).mul he_tend)
  have hu_pos : ∀ᶠ t in atTop, 0 < u t := hu_tend.eventually (Ioi_mem_nhds hx)
  have hdiff : Tendsto (fun t ↦ u t * greenRegKernel p t (u t) - u t * stationaryDensity p (u t))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_mul_greenRegKernel_atTop_uniform p))
    filter_upwards [eventually_ge_atTop (0 : ℝ), hu_pos] with t ht hut
    rw [Real.norm_eq_abs]
    exact abs_mul_greenRegKernel_sub_stationaryDensity_le p ht hut
  have hst_tend : Tendsto (fun t ↦ u t * stationaryDensity p (u t)) atTop
      (𝓝 (x * stationaryDensity p x)) := by
    have h0 := (Complex.continuous_re.comp
      (continuous_mul_stationaryDensity p)).continuousAt.tendsto.comp hu_tend
    dsimp only [Function.comp_def] at h0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Complex.ofReal_re] at h0
    refine h0.congr' ?_
    filter_upwards [hu_pos] with t hut
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hut h, Complex.ofReal_re]
  have hmul : Tendsto (fun t ↦ u t * greenRegKernel p t (u t)) atTop
      (𝓝 (x * stationaryDensity p x)) := by
    simpa using hdiff.add hst_tend
  have hdiv : Tendsto (fun t ↦ (u t * greenRegKernel p t (u t)) / u t) atTop
      (𝓝 ((x * stationaryDensity p x) / x)) := hmul.div hu_tend hx.ne'
  rw [mul_div_cancel_left₀ _ hx.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hu_pos] with t hut
  rw [greenReg_def]; exact mul_div_cancel_left₀ _ hut.ne'

/-- Pointwise convergence of the regular Green's kernel
`greenRegKernel p t u → stationaryDensity p u` as `t → ∞` for every `p : KFRates` and `u > 0`
(`Vestnik_eng.tex`, lines 208–214). -/
theorem tendsto_greenRegKernel_atTop (p : KFRates) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t ↦ greenRegKernel p t u) atTop (𝓝 (stationaryDensity p u)) := by
  simpa [greenReg_def, shiftedCoord_apply] using tendsto_greenReg_atTop p hu 0

/-- Convergence of the measure Laplace transform of `greenMeasure p t y` to the Laplace transform
of `stationaryDensity p` on `w > -p.k / 2` for all `p : KFRates` and `y ≥ 0`
(`Vestnik_eng.tex`, lines 208–214). -/
theorem tendsto_measureLaplaceTransform_greenMeasure_atTop (p : KFRates) {y w : ℝ} (hy : 0 ≤ y)
    (hw : -p.k / 2 < w) :
    Tendsto (fun t ↦ measureLaplaceTransform (greenMeasure p t y) w) atTop
      (𝓝 (laplaceTransform (stationaryDensity p) w)) := by
  rw [show stationaryDensity p = ProbabilityTheory.gammaPDFReal p.α p.k from
      funext (stationaryDensity_def p),
    laplaceTransform_gammaPDFReal p.α_pos p.k_pos (by linarith [p.k_pos])]
  have he_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(p.β * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p.β_pos)
  have hbase : Tendsto (fun t : ℝ ↦ (w * Real.exp (-(p.β * t)) + p.k) / (w + p.k))
      atTop (𝓝 (p.k / (w + p.k))) := by
    simpa using (((tendsto_const_nhds (x := w)).mul he_tend).add
      (tendsto_const_nhds (x := p.k))).div_const (w + p.k)
  have hpow : Tendsto (fun t : ℝ ↦ ((w * Real.exp (-(p.β * t)) + p.k) / (w + p.k)) ^ p.α)
      atTop (𝓝 ((p.k / (w + p.k)) ^ p.α)) :=
    hbase.rpow_const (Or.inl (div_pos p.k_pos (by linarith [p.k_pos])).ne')
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(y * w * Real.exp (-(p.β * t))))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ -(y * w * Real.exp (-(p.β * t)))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := y * w)).mul he_tend).neg
    exact (Real.continuous_exp.continuousAt.tendsto.comp h0).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.trans (by simp)
  have hlim : Tendsto (fun t ↦ laplaceGreenImage p t w y) atTop (𝓝 ((p.k / (w + p.k)) ^ p.α)) := by
    simpa [laplaceGreenImage_def] using hpow.mul hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (measureLaplaceTransform_greenMeasure p ht hy hw).symm


end Papers.arxiv_2305_16010
