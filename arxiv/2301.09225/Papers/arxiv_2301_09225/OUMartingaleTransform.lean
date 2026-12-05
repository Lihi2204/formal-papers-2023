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
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2301_09225.NoiseAndOrnsteinUhlenbeck
public import Papers.arxiv_2301_09225.StationarityReversingOU
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.CondExp

/-!
# Martingale Property, KL Optimality, Censoring, Superposition, and Repulsive OU Transform

Completes the stationarity-reversing Ornstein–Uhlenbeck Doob $h$-transform theory extending
Section 2 and Section 4.2 / Appendix D of Max-Olivier
Hongler and Daniele Rinaldo, *Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, dated
2025-11-19): the Doob $h$-transform martingale property, Kullback–Leibler variational
optimality, truncated-Gaussian censoring identities, Bernoulli-mixture superposition recovering
the repulsive OU law, and the time-independent harmonic transform of the repulsive OU process.
All proofs hold under standard Lean axioms.

## Main declarations

- **Doob $h$-transform martingale property**: `integrable_ouSkewDoobH_ratio`,
  `integral_ouSkewDoobH_ratio_eq_one`, `condExp_ouSkewDoobH_ratio`,
  `martingale_ouSkewDoobH_ratio`.
- **KL variational optimality**: `ouSkewDoobMeasure`,
  `isProbabilityMeasure_ouSkewDoobMeasure`, `map_ouSkewDoobMeasure_eq`,
  `klDiv_ouSkewDoobMeasure_le`.
- **Truncated-Gaussian censoring identities**:
  `ouSkewDrift_eq_truncatedGaussian_Ioi`, `ouSkewDrift_eq_truncatedGaussian_Iic`,
  `ouSkewDrift_eq_shifted_truncatedGaussian_Iic`,
  `ouSkewDrift_neg_eq_shifted_truncatedGaussian_Ioi`.
- **Superposition and Bernoulli mixture**:
  `ouSkewPDF_superposition`, `ouRepulsiveMeasure`, `ouSkewDoobMeasure_superposition`,
  `map_ouRepulsiveMeasure_eq`, `ouSkewBernoulliMixture`, `ouSkewBernoulliMixture_snd`.
- **Time-independent $h$-transform of repulsive OU**:
  `hRepulsiveOU`, `hRepulsiveOU_eq_integral`, `backwardDiffusionOp_hRepulsiveOU_eq_zero`,
  `hRepulsiveOU_drift_eq_ouSkewDrift`, `ouSkewPDF_eq_repulsive_mul_hRepulsiveOU`,
  `repulsiveOUProcess`, `hasLaw_repulsiveOUProcess`, `stronglyAdapted_repulsiveOUProcess`,
  `martingale_hRepulsiveOU_ratio`.

## Source correspondence

- Extends Section 2 and Section 4.2 / Appendix D of
  `skn_new_version_final.tex` (`arXiv:2301.09225 (v4)`,
  2025-11-19) to the stationarity-reversing OU martingale, KL variational, censoring,
  superposition, and repulsive-OU harmonic transforms.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2301_09225

/-! ### Martingale property of the stationarity-reversing Doob $h$-transform -/

section OUMartingale

private lemma ouSkewDoobH_add_time (sgn lam s Δ x : ℝ) :
    ouSkewDoobH sgn lam (s + Δ) x = rexp (-lam * s) * ouSkewDoobH sgn lam Δ x := by
  rw [ouSkewDoobH_def, ouSkewDoobH_def, mul_add, exp_add]; ring

private lemma ouSkewDoobH_eq_exp_mul_zero (sgn lam s x : ℝ) :
    ouSkewDoobH sgn lam s x = rexp (-lam * s) * ouSkewDoobH sgn lam 0 x := by
  simpa only [add_zero] using ouSkewDoobH_add_time sgn lam s 0 x

private lemma integral_ouSkewDoobH_stationaryOU_transition {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    ∫ y, ouSkewDoobH sgn lam t (rexp (-lam * (t - s)) * x + y)
        ∂gaussianReal 0 (ouVarMinus lam (t - s)).toNNReal =
      ouSkewDoobH sgn lam s x := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [sub_self, ouVarMinus_zero, Real.toNNReal_zero, gaussianReal_zero_var]
  · have hΔ : 0 < t - s := sub_pos.mpr hlt
    have hv : 0 < ouVarMinus lam (t - s) := ouVarMinus_pos hlam hΔ
    have hv_ne : (ouVarMinus lam (t - s)).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv.le]; exact hv.ne'
    have hpt : ∀ y : ℝ, (gaussianPDF 0 (ouVarMinus lam (t - s)).toNNReal y).toReal *
        ouSkewDoobH sgn lam t (rexp (-lam * (t - s)) * x + y) =
        ouSkewDoobH sgn lam s x *
          ouSkewPDF sgn lam x (t - s) (rexp (-lam * (t - s)) * x + y) := fun y ↦ by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
        ouSkewPDF_def, ouStationaryPDF_def]
      have hg : gaussianPDFReal 0 (ouVarMinus lam (t - s)).toNNReal y =
          gaussianPDFReal (x * rexp (-lam * (t - s))) (ouVarMinus lam (t - s)).toNNReal
            (rexp (-lam * (t - s)) * x + y) := by
        simp only [gaussianPDFReal_def]; congr 2; ring
      have hdoob : ouSkewDoobH sgn lam t (rexp (-lam * (t - s)) * x + y) =
          ouSkewDoobH sgn lam s x *
            (ouSkewDoobH sgn lam (t - s) (rexp (-lam * (t - s)) * x + y) /
              ouSkewDoobH sgn lam 0 x) := by
        have hts := ouSkewDoobH_add_time sgn lam s (t - s) (rexp (-lam * (t - s)) * x + y)
        rw [add_sub_cancel] at hts
        rw [hts, ouSkewDoobH_eq_exp_mul_zero sgn lam s x]
        field_simp [ouSkewDoobH_ne_zero sgn lam 0 x]
      rw [hg, hdoob]; ring
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, hpt, integral_const_mul,
      integral_add_left_eq_self (ouSkewPDF sgn lam x (t - s)) (rexp (-lam * (t - s)) * x),
      integral_ouSkewPDF_eq_one hlam hsgn x hΔ, mul_one]

/-- Integrability of the normalized Doob $h$-transform ratio
$h_\pm^\lambda(t, X_t) / h_\pm^\lambda(0, x_0)$ under the stationary OU process $X_t$. -/
theorem integrable_ouSkewDoobH_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
        ouSkewDoobH sgn lam 0 x₀) P := by
  let φ : ℝ → ℝ := fun z ↦ ouSkewDoobH sgn lam (t : ℝ) z / ouSkewDoobH sgn lam 0 x₀
  have hφ_meas : Measurable φ := (measurable_ouSkewDoobH sgn lam (t : ℝ)).div_const _
  have hlaw := hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t
  have hiff := integrable_map_measure hφ_meas.aestronglyMeasurable hlaw.aemeasurable
  rw [hlaw.map_eq] at hiff
  refine hiff.mp ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ouVarMinus_zero, Real.toNNReal_zero, gaussianReal_zero_var, integrable_dirac]
  · have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have hv := ouVarMinus_pos hlam ht
    have hv_ne : (ouVarMinus lam t).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv.le]; exact hv.ne'
    rw [gaussianReal_of_var_ne_zero _ hv_ne,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod : (fun z : ℝ ↦ φ z * (gaussianPDF (x₀ * rexp (-lam * t))
        (ouVarMinus lam t).toNNReal z).toReal) = fun z ↦ ouSkewPDF sgn lam x₀ t z :=
      funext fun z ↦ by
        simp only [φ, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
          ouSkewPDF_def, ouStationaryPDF_def]
        ring
    rw [hprod]
    simp_rw [ouSkewPDF_eq_extendedSkewNormalPDF hlam hsgn x₀ ht]
    exact integrable_extendedSkewNormalPDF _ _ _ _

/-- Exact unit expectation $\mathbb{E}[h_\pm^\lambda(t, X_t) / h_\pm^\lambda(0, x_0)] = 1$
for all $t \ge 0$ under the stationary OU process $X_t$. -/
theorem integral_ouSkewDoobH_ratio_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
        ouSkewDoobH sgn lam 0 x₀ ∂P = 1 := by
  let φ : ℝ → ℝ := fun z ↦ ouSkewDoobH sgn lam (t : ℝ) z / ouSkewDoobH sgn lam 0 x₀
  have hφ_meas : Measurable φ := (measurable_ouSkewDoobH sgn lam (t : ℝ)).div_const _
  have hlaw := hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t
  change ∫ ω, (φ ∘ stationaryOUProcess lam x₀ W t) ω ∂P = 1
  rw [hlaw.integral_comp hφ_meas.aestronglyMeasurable]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [φ, ouVarMinus_zero, Real.toNNReal_zero, gaussianReal_zero_var,
      div_self (ouSkewDoobH_ne_zero sgn lam 0 x₀)]
  · have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have hv := ouVarMinus_pos hlam ht
    have hv_ne : (ouVarMinus lam t).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv.le]; exact hv.ne'
    rw [gaussianReal_of_var_ne_zero _ hv_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun z : ℝ ↦ (gaussianPDF (x₀ * rexp (-lam * t))
        (ouVarMinus lam t).toNNReal z).toReal • φ z) = fun z ↦ ouSkewPDF sgn lam x₀ t z :=
      funext fun z ↦ by
        simp only [φ, smul_eq_mul, gaussianPDF_def,
          ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), ouSkewPDF_def, ouStationaryPDF_def]
    rw [hpt, integral_ouSkewPDF_eq_one hlam hsgn x₀ ht]

/-- Conditional-expectation martingale identity
$P[M_t \mid \mathcal{F}_s] =^{P\text{-a.e.}} M_s$ for
$M_t = h_\pm^\lambda(t, X_t) / h_\pm^\lambda(0, x_0)$ and $0 \le s \le t$. -/
theorem condExp_ouSkewDoobH_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
        ouSkewDoobH sgn lam 0 x₀ | ℱ s] =ᵐ[P]
      fun ω ↦ ouSkewDoobH sgn lam (s : ℝ) (stationaryOUProcess lam x₀ W s ω) /
        ouSkewDoobH sgn lam 0 x₀ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := stationaryOUProcess lam x₀ W
  let Y : Ω → ℝ := fun ω ↦ X t ω - rexp (-lam * ((t : ℝ) - s)) * X s ω
  let f : ℝ × ℝ → ℝ := fun p ↦
    ouSkewDoobH sgn lam (t : ℝ) (rexp (-lam * ((t : ℝ) - s)) * p.1 + p.2) /
      ouSkewDoobH sgn lam 0 x₀
  have hf : StronglyMeasurable f :=
    ((measurable_ouSkewDoobH sgn lam (t : ℝ)).comp
      ((measurable_const.mul measurable_fst).add measurable_snd)).div_const _ |>.stronglyMeasurable
  have hX_adap := stronglyAdapted_stationaryOUProcess lam x₀ hW.adapted hW_cont
  have hY_meas : Measurable Y :=
    ((hX_adap t).mono (ℱ.le t) le_rfl).sub
      (measurable_const.mul ((hX_adap s).mono (ℱ.le s) le_rfl))
  obtain ⟨hY_law, hY_ind⟩ := ouInnovation_hasLaw hW hW_cont hlam x₀ hst
  have hfun : (fun ω ↦ ouSkewDoobH sgn lam (t : ℝ) (X t ω) / ouSkewDoobH sgn lam 0 x₀) =
      fun ω ↦ f (X s ω, Y ω) := funext fun ω ↦ by
    simp only [f, Y, add_sub_cancel]
  have hint := integrable_ouSkewDoobH_ratio hW.toIsPreBrownianReal hW_cont hlam hsgn x₀ t
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le s) (hX_adap s) hY_meas hY_ind hf (hfun ▸ hint)
  rw [hfun]
  filter_upwards [hcond] with ω hω
  rw [hω, hY_law.map_eq]
  have hmul : (fun y : ℝ ↦ f (X s ω, y)) = fun y ↦ (ouSkewDoobH sgn lam 0 x₀)⁻¹ *
      ouSkewDoobH sgn lam (t : ℝ) (rexp (-lam * ((t : ℝ) - s)) * X s ω + y) :=
    funext fun y ↦ by simp only [f, div_eq_inv_mul]
  rw [hmul, integral_const_mul,
    integral_ouSkewDoobH_stationaryOU_transition hlam hsgn (by exact_mod_cast hst) (X s ω),
    inv_mul_eq_div]

/-- Full `Martingale` instance on $\mathbb{R}_{\ge 0}$ for the normalized Doob $h$-transform
$M_t = h_\pm^\lambda(t, X_t) / h_\pm^\lambda(0, x_0)$ along the stationary OU process. -/
theorem martingale_ouSkewDoobH_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
        ouSkewDoobH sgn lam 0 x₀) ℱ P :=
  ⟨fun t ↦ (((measurable_ouSkewDoobH sgn lam (t : ℝ)).comp
        (stronglyAdapted_stationaryOUProcess lam x₀ hW.adapted hW_cont t)).div_const
      _).stronglyMeasurable,
    fun _ _ hst ↦ condExp_ouSkewDoobH_ratio hW hW_cont hlam hsgn x₀ hst⟩

end OUMartingale

/-! ### Doob measure and Kullback–Leibler variational optimality -/

section OUKLOptimality

/-- Stationarity-reversing Doob-tilted probability measure
$Q_\pm^\lambda = P.\mathrm{withDensity}\bigl(h_\pm^\lambda(t, X_t) / h_\pm^\lambda(0, x_0)\bigr)$
on $\Omega$. -/
@[expose] def ouSkewDoobMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) / ouSkewDoobH sgn lam 0 x₀)

/-- Definitional formula for `ouSkewDoobMeasure`. -/
theorem ouSkewDoobMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    ouSkewDoobMeasure P sgn lam x₀ W t = P.withDensity fun ω ↦ ENNReal.ofReal
      (ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
        ouSkewDoobH sgn lam 0 x₀) := rfl

/-- `ouSkewDoobMeasure` is a probability measure for every $\lambda > 0$ and $t \ge 0$. -/
theorem isProbabilityMeasure_ouSkewDoobMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (t : ℝ≥0) :
    IsProbabilityMeasure (ouSkewDoobMeasure P sgn lam x₀ W t) where
  measure_univ := by
    rw [ouSkewDoobMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_ouSkewDoobH_ratio hW hW_cont hlam hsgn x₀ t)
        (ae_of_all _ fun _ ↦ div_nonneg (ouSkewDoobH_nonneg _ _ _ _) (ouSkewDoobH_nonneg _ _ _ _)),
      integral_ouSkewDoobH_ratio_eq_one hW hW_cont hlam hsgn x₀ t, ENNReal.ofReal_one]

/-- Pushforward law of `stationaryOUProcess lam x₀ W t` under `ouSkewDoobMeasure` has density
`ouSkewPDF` and equals Azzalini's `extendedSkewNormalMeasure`. -/
theorem map_ouSkewDoobMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ)
    {t : ℝ≥0} (ht0 : 0 < t) :
    (ouSkewDoobMeasure P sgn lam x₀ W t).map (stationaryOUProcess lam x₀ W t) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (ouSkewPDF sgn lam x₀ (t : ℝ) x)) ∧
      (ouSkewDoobMeasure P sgn lam x₀ W t).map (stationaryOUProcess lam x₀ W t) =
        extendedSkewNormalMeasure (ouSkewMeanPlus lam x₀ t) (ouSkewStdPlus lam t)
          (sgn * √(rexp (2 * lam * t) - 1)) (sgn * √(2 * lam) * x₀) := by
  let X := stationaryOUProcess lam x₀ W t
  let φ : ℝ → ℝ := fun z ↦ ouSkewDoobH sgn lam (t : ℝ) z / ouSkewDoobH sgn lam 0 x₀
  have hlaw := hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t
  have hX_ae : AEMeasurable X P := hlaw.aemeasurable
  let X' : Ω → ℝ := hX_ae.mk X
  have hX'_meas : Measurable X' := hX_ae.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX_ae.ae_eq_mk
  have hφ : Measurable φ := (measurable_ouSkewDoobH sgn lam (t : ℝ)).div_const _
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have hv := ouVarMinus_pos hlam ht
  have hv_ne : (ouVarMinus lam t).toNNReal ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv.le]; exact hv.ne'
  have hQ_eq : ouSkewDoobMeasure P sgn lam x₀ W t =
      P.withDensity (fun ω ↦ ENNReal.ofReal (φ (X' ω))) := by
    rw [ouSkewDoobMeasure_def]
    exact withDensity_congr_ae (hXX'.mono fun ω hω ↦ congrArg ENNReal.ofReal (congrArg φ hω))
  have hQ_ac : ouSkewDoobMeasure P sgn lam x₀ W t ≪ P :=
    hQ_eq ▸ withDensity_absolutelyContinuous P _
  have hmap_Q : (ouSkewDoobMeasure P sgn lam x₀ W t).map X =
      (P.map X').withDensity (fun z ↦ ENNReal.ofReal (φ z)) := by
    rw [Measure.map_congr (hQ_ac.ae_eq hXX'), hQ_eq]
    change (P.withDensity ((fun z ↦ ENNReal.ofReal (φ z)) ∘ X')).map X' = _
    exact Measure.map_withDensity_comp hX'_meas hφ.ennreal_ofReal
  have hmap_P : P.map X' = gaussianReal (x₀ * rexp (-lam * t)) (ouVarMinus lam t).toNNReal := by
    rw [← Measure.map_congr hXX']; exact hlaw.map_eq
  have hdens : (ouSkewDoobMeasure P sgn lam x₀ W t).map X =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouSkewPDF sgn lam x₀ (t : ℝ) x)) := by
    rw [hmap_Q, hmap_P, gaussianReal_of_var_ne_zero _ hv_ne,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) hφ.ennreal_ofReal]
    congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def, ouSkewPDF_def, ouStationaryPDF_def]
    exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm
  refine ⟨hdens, ?_⟩
  rw [hdens, extendedSkewNormalMeasure_def]; congr 1; ext x
  exact congrArg ENNReal.ofReal (ouSkewPDF_eq_extendedSkewNormalPDF hlam hsgn x₀ ht x)

private lemma exp_neg_sq_le_stdGaussianCDF (u : ℝ) :
    (√(2 * π))⁻¹ * rexp (-(|u| + 1) ^ 2 / 2) ≤ stdGaussianCDF u := by
  have h2pi_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  by_cases hu : 0 ≤ u
  · have hhalf : (√(2 * π))⁻¹ * rexp (-(|u| + 1) ^ 2 / 2) ≤ 1 / 2 := by
      have h1 : (√(2 * π))⁻¹ ≤ 1 / 2 := by
        rw [one_div, inv_le_inv₀ h2pi_pos two_pos]
        have hsq : (2 : ℝ) ^ 2 ≤ 2 * π := by linarith [pi_gt_three]
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr hsq
      have h2 : rexp (-(|u| + 1) ^ 2 / 2) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [sq_nonneg (|u| + 1)])
      exact (mul_le_of_le_one_right (inv_nonneg.mpr h2pi_pos.le) h2).trans h1
    exact hhalf.trans (stdGaussianCDF_zero ▸ monotone_stdGaussianCDF hu)
  · push Not at hu
    have hsub : Icc (u - 1) u ⊆ Iic u := fun _ hx ↦ hx.2
    have hle : ∀ s ∈ Icc (u - 1) u, stdGaussianPDF (u - 1) ≤ stdGaussianPDF s := fun s hs ↦ by
      rw [stdGaussianPDF_eq, stdGaussianPDF_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hu]))
        (inv_nonneg.mpr h2pi_pos.le)
    have hint_Icc : IntegrableOn stdGaussianPDF (Icc (u - 1) u) volume :=
      integrable_stdGaussianPDF.integrableOn
    have hint_Iic : IntegrableOn stdGaussianPDF (Iic u) volume :=
      integrable_stdGaussianPDF.integrableOn
    have hmono1 : ∫ _ in Icc (u - 1) u, stdGaussianPDF (u - 1) ≤
        ∫ s in Icc (u - 1) u, stdGaussianPDF s :=
      setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        hint_Icc measurableSet_Icc hle
    have hmono2 : ∫ s in Icc (u - 1) u, stdGaussianPDF s ≤ ∫ s in Iic u, stdGaussianPDF s :=
      setIntegral_mono_set hint_Iic (ae_of_all _ fun _ ↦ stdGaussianPDF_nonneg _)
        (Eventually.of_forall hsub)
    have hconst : ∫ _ in Icc (u - 1) u, stdGaussianPDF (u - 1) = stdGaussianPDF (u - 1) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, show u - (u - 1) = 1 by ring,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    have habs : (u - 1) ^ 2 = (|u| + 1) ^ 2 := by rw [abs_of_neg hu]; ring
    calc (√(2 * π))⁻¹ * rexp (-(|u| + 1) ^ 2 / 2)
        = stdGaussianPDF (u - 1) := by rw [stdGaussianPDF_eq, habs]
      _ ≤ ∫ s in Iic u, stdGaussianPDF s := hconst ▸ hmono1.trans hmono2
      _ = stdGaussianCDF u := (stdGaussianCDF_eq_integral_Iic u).symm

private lemma abs_log_stdGaussianCDF_le (u : ℝ) :
    |Real.log (stdGaussianCDF u)| ≤ Real.log (√(2 * π)) + (|u| + 1) ^ 2 / 2 := by
  have hpos := stdGaussianCDF_pos u
  have hle1 := (stdGaussianCDF_lt_one u).le
  have hlog_nonpos : Real.log (stdGaussianCDF u) ≤ 0 := Real.log_nonpos hpos.le hle1
  rw [abs_of_nonpos hlog_nonpos]
  have h2pi_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hlb := exp_neg_sq_le_stdGaussianCDF u
  have hlog_lb : Real.log ((√(2 * π))⁻¹ * rexp (-(|u| + 1) ^ 2 / 2)) ≤
      Real.log (stdGaussianCDF u) :=
    Real.log_le_log (mul_pos (inv_pos.mpr h2pi_pos) (exp_pos _)) hlb
  rw [Real.log_mul (inv_ne_zero h2pi_pos.ne') (exp_ne_zero _), Real.log_inv,
    Real.log_exp] at hlog_lb
  linarith

private lemma integrable_log_mul_ouSkewDoobH_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦
      Real.log (ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
          ouSkewDoobH sgn lam 0 x₀) *
        (ouSkewDoobH sgn lam (t : ℝ) (stationaryOUProcess lam x₀ W t ω) /
          ouSkewDoobH sgn lam 0 x₀)) P := by
  let φ : ℝ → ℝ := fun z ↦ ouSkewDoobH sgn lam (t : ℝ) z / ouSkewDoobH sgn lam 0 x₀
  have hφ : Measurable φ := (measurable_ouSkewDoobH sgn lam (t : ℝ)).div_const _
  have hlaw := hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t
  have hmeas_g : Measurable (fun z : ℝ ↦ Real.log (φ z) * φ z) := hφ.log.mul hφ
  have hiff := integrable_map_measure hmeas_g.aestronglyMeasurable hlaw.aemeasurable
  rw [hlaw.map_eq] at hiff
  refine hiff.mp ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [NNReal.coe_zero, mul_zero, exp_zero, mul_one, ouVarMinus_zero, Real.toNNReal_zero,
      gaussianReal_zero_var]
    exact integrable_dirac (f := fun z : ℝ ↦ Real.log (φ z) * φ z) eNorm_lt_top
  · have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have hv_m := ouVarMinus_pos hlam ht
    have hv_m_ne : (ouVarMinus lam t).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv_m.le]; exact hv_m.ne'
    have hv_p := ouSkewVarPlus_pos hlam ht
    have hv_p_ne : (ouSkewVarPlus lam t).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv_p.le]; exact hv_p.ne'
    rw [gaussianReal_of_var_ne_zero _ hv_m_ne,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let c₀ : ℝ := (stdGaussianCDF (sgn * √(2 * lam) * x₀))⁻¹
    let A : ℝ := |-lam * (t : ℝ) - Real.log (ouSkewDoobH sgn lam 0 x₀)| +
      Real.log (√(2 * π)) + 1
    let B : ℝ := 3 * lam
    have hdom_int : Integrable (fun z : ℝ ↦ c₀ * (A + B * z ^ 2) *
        ouRepulsivePDF lam x₀ (t : ℝ) z) volume := by
      have hpoly : Integrable (fun z : ℝ ↦ c₀ * (A + B * z ^ 2))
          (gaussianReal (ouSkewMeanPlus lam x₀ t) (ouSkewVarPlus lam t).toNNReal) :=
        ((integrable_const A).add
          ((TauCeti.integrable_pow_gaussianReal (ouSkewMeanPlus lam x₀ t)
            (ouSkewVarPlus lam t).toNNReal 2).const_mul B)).const_mul c₀
      rw [gaussianReal_of_var_ne_zero _ hv_p_ne,
        integrable_withDensity_iff (measurable_gaussianPDF _ _)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hpoly
      exact hpoly.congr (ae_of_all _ fun z ↦ by
        dsimp only
        rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
          ouRepulsivePDF_def])
    refine hdom_int.mono'
      (hmeas_g.mul (measurable_gaussianPDF _ _).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hprod_eq : φ z * (gaussianPDF (x₀ * rexp (-lam * t))
        (ouVarMinus lam t).toNNReal z).toReal = ouSkewPDF sgn lam x₀ t z := by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
        ouSkewPDF_def, ouStationaryPDF_def]; ring
    have hq_nn : 0 ≤ ouSkewPDF sgn lam x₀ t z := by
      rw [ouSkewPDF_def]
      exact mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (div_nonneg (ouSkewDoobH_nonneg _ _ _ _) (ouSkewDoobH_nonneg _ _ _ _))
    have hskew_le : ouSkewPDF sgn lam x₀ t z ≤ c₀ * ouRepulsivePDF lam x₀ t z := by
      rw [ouSkewPDF_def, ouSkewDoobH_def, ouSkewDoobH_def, mul_zero, exp_zero, one_mul,
        ouRepulsivePDF_eq_exp_mul_ouStationaryPDF hlam ht x₀ z, mul_sub, exp_sub]
      have hcdf_le : stdGaussianCDF (sgn * √(2 * lam) * z) ≤ 1 := (stdGaussianCDF_lt_one _).le
      have hst_nn : 0 ≤ ouStationaryPDF lam x₀ t z := gaussianPDFReal_nonneg _ _ _
      have he1 : 0 < rexp (-lam * t) := exp_pos _
      have he2 : 0 < rexp (lam * z ^ 2) := exp_pos _
      have he3 : 0 < rexp (lam * x₀ ^ 2) := exp_pos _
      have hcdf0 : 0 < stdGaussianCDF (sgn * √(2 * lam) * x₀) := stdGaussianCDF_pos _
      have hrw : ouStationaryPDF lam x₀ t z *
          (rexp (-lam * t) * rexp (lam * z ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * z) /
            (rexp (lam * x₀ ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * x₀))) =
          (stdGaussianCDF (sgn * √(2 * lam) * z)) *
            (c₀ * (rexp (-lam * t) * (rexp (lam * z ^ 2) / rexp (lam * x₀ ^ 2)) *
              ouStationaryPDF lam x₀ t z)) := by
        dsimp only [c₀]; field_simp [he3.ne', hcdf0.ne']
      rw [hrw]
      exact mul_le_of_le_one_left (by positivity) hcdf_le
    have hlog_le : |Real.log (φ z)| ≤ A + B * z ^ 2 := by
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hlog_eq : Real.log (φ z) =
          (-lam * (t : ℝ) - Real.log (ouSkewDoobH sgn lam 0 x₀)) + lam * z ^ 2 +
            Real.log (stdGaussianCDF (sgn * √(2 * lam) * z)) := by
        dsimp only [φ]
        rw [ouSkewDoobH_def,
          Real.log_div (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
            (stdGaussianCDF_ne_zero _)) (ouSkewDoobH_ne_zero _ _ _ _),
          Real.log_mul (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (stdGaussianCDF_ne_zero _),
          Real.log_mul (exp_ne_zero _) (exp_ne_zero _), Real.log_exp, Real.log_exp]
        ring
      have hcdf_bd := abs_log_stdGaussianCDF_le (sgn * √(2 * lam) * z)
      have hu_sq : (|sgn * √(2 * lam) * z| + 1) ^ 2 / 2 ≤ 2 * lam * z ^ 2 + 1 := by
        have habs_u : |sgn * √(2 * lam) * z| = √(2 * lam) * |z| := by
          rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (sqrt_pos.mpr (by positivity))]
        rw [habs_u]
        have hsq1 : (√(2 * lam) * |z| - 1) ^ 2 ≥ 0 := sq_nonneg _
        have hsq2 : (√(2 * lam) * |z|) ^ 2 = 2 * lam * z ^ 2 := by
          rw [mul_pow, sq_sqrt (by positivity), sq_abs]
        nlinarith
      rw [hlog_eq]
      calc |(-lam * (t : ℝ) - Real.log (ouSkewDoobH sgn lam 0 x₀)) + lam * z ^ 2 +
            Real.log (stdGaussianCDF (sgn * √(2 * lam) * z))|
          ≤ |(-lam * (t : ℝ) - Real.log (ouSkewDoobH sgn lam 0 x₀)) + lam * z ^ 2| +
            |Real.log (stdGaussianCDF (sgn * √(2 * lam) * z))| := abs_add_le _ _
        _ ≤ |-lam * (t : ℝ) - Real.log (ouSkewDoobH sgn lam 0 x₀)| + |lam * z ^ 2| +
            (Real.log (√(2 * π)) + (|sgn * √(2 * lam) * z| + 1) ^ 2 / 2) := by
            gcongr; exact abs_add_le _ _
        _ = |-lam * (t : ℝ) - Real.log (ouSkewDoobH sgn lam 0 x₀)| + lam * z ^ 2 +
            (Real.log (√(2 * π)) + (|sgn * √(2 * lam) * z| + 1) ^ 2 / 2) := by
            rw [abs_of_nonneg (mul_nonneg hlam.le (sq_nonneg z))]
        _ ≤ A + B * z ^ 2 := by dsimp only [A, B]; linarith
    rw [Real.norm_eq_abs, mul_assoc, hprod_eq, abs_mul, abs_of_nonneg hq_nn]
    calc |Real.log (φ z)| * ouSkewPDF sgn lam x₀ t z
        ≤ (A + B * z ^ 2) * (c₀ * ouRepulsivePDF lam x₀ t z) :=
          mul_le_mul hlog_le hskew_le hq_nn (le_trans (abs_nonneg _) hlog_le)
      _ = c₀ * (A + B * z ^ 2) * ouRepulsivePDF lam x₀ t z := by ring

/-- **KL variational optimality**: for every $\lambda > 0$ and $t \ge 0$,
`ouSkewDoobMeasure` uniquely minimizes `klDiv Q' P` among all probability measures $Q'$ sharing
the pushforward law of `stationaryOUProcess lam x₀ W t`. -/
theorem klDiv_ouSkewDoobMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q' : Measure Ω} [IsProbabilityMeasure Q'] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (t : ℝ≥0)
    (hmap : Q'.map (stationaryOUProcess lam x₀ W t) =
      (ouSkewDoobMeasure P sgn lam x₀ W t).map (stationaryOUProcess lam x₀ W t))
    (hkl : klDiv Q' P ≠ ⊤) :
    klDiv (ouSkewDoobMeasure P sgn lam x₀ W t) P =
        ENNReal.ofReal (∫ ω, Real.log (ouSkewDoobH sgn lam (t : ℝ)
          (stationaryOUProcess lam x₀ W t ω) / ouSkewDoobH sgn lam 0 x₀)
          ∂(ouSkewDoobMeasure P sgn lam x₀ W t)) ∧
      klDiv (ouSkewDoobMeasure P sgn lam x₀ W t) P ≤ klDiv Q' P ∧
      (klDiv (ouSkewDoobMeasure P sgn lam x₀ W t) P = klDiv Q' P ↔
        Q' = ouSkewDoobMeasure P sgn lam x₀ W t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := stationaryOUProcess lam x₀ W t
  let φ : ℝ → ℝ := fun z ↦ ouSkewDoobH sgn lam (t : ℝ) z / ouSkewDoobH sgn lam 0 x₀
  have hX : AEMeasurable X P := (hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t).aemeasurable
  have hφ : Measurable φ := (measurable_ouSkewDoobH sgn lam (t : ℝ)).div_const _
  have hφ_pos : ∀ z : ℝ, 0 < φ z := fun z ↦
    div_pos (ouSkewDoobH_pos _ _ _ _) (ouSkewDoobH_pos _ _ _ _)
  have hmap' : Q'.map X = (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))).map X := by
    simpa only [ouSkewDoobMeasure_def, X, φ] using hmap
  have hres := klDiv_withDensity_le_of_map_eq_ae hX hφ hφ_pos
    (integrable_ouSkewDoobH_ratio hW hW_cont hlam hsgn x₀ t)
    (integral_ouSkewDoobH_ratio_eq_one hW hW_cont hlam hsgn x₀ t)
    (integrable_log_mul_ouSkewDoobH_ratio hW hW_cont hlam hsgn x₀ t) hmap' hkl
  have hmeas_eq : (P.withDensity fun ω ↦ ENNReal.ofReal (φ (X ω))) =
      ouSkewDoobMeasure P sgn lam x₀ W t := rfl
  rw [hmeas_eq] at hres
  exact hres

end OUKLOptimality

/-! ### Truncated-Gaussian censoring representation of `ouSkewDrift` -/

section OUCensoring

private lemma invTwoLam_ne_zero {lam : ℝ} (hlam : 0 < lam) :
    NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity)) ≠ 0 := by
  rw [← NNReal.coe_ne_zero]; exact (inv_pos.mpr (by positivity : 0 < 2 * lam)).ne'

private lemma halfLam_ne_zero {lam : ℝ} (hlam : 0 < lam) :
    NNReal.mk (lam / 2) (by positivity) ≠ 0 := by
  rw [← NNReal.coe_ne_zero]; exact (by positivity : 0 < lam / 2).ne'

/-- Upper truncated-Gaussian censoring representation of `ouSkewDrift` using a centered Gaussian
variable of variance $1 / (2\lambda)$ truncated above $-\mathrm{sgn}\,x$. -/
theorem ouSkewDrift_eq_truncatedGaussian_Ioi {lam : ℝ} (hlam : 0 < lam) (sgn x : ℝ) :
    ouSkewDrift sgn lam x =
      lam * x + sgn * (2 * lam) *
        ((∫ z in Set.Ioi (-(sgn * x)),
            z * gaussianPDFReal 0 (NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity))) z) /
          (1 - cdf (gaussianReal 0 (NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity))))
            (-(sgn * x)))) := by
  have h := setIntegral_id_mul_gaussianPDFReal_Ioi_div_one_sub_cdf 0 (invTwoLam_ne_zero hlam)
    (-(sgn * x))
  have hsq : √((NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity)) : ℝ≥0) : ℝ) =
      (√(2 * lam))⁻¹ := by rw [NNReal.coe_mk, Real.sqrt_inv]
  have h2l : (2 * lam) * (√(2 * lam))⁻¹ = √(2 * lam) := by
    rw [mul_inv_eq_iff_eq_mul₀ (sqrt_pos.mpr (by positivity)).ne', mul_self_sqrt (by positivity)]
  rw [h, hsq, zero_sub, neg_neg, div_inv_eq_mul, zero_add, ouSkewDrift_def,
    show sgn * x * √(2 * lam) = sgn * √(2 * lam) * x by ring]
  linear_combination -sgn * inverseMillsRatio (sgn * √(2 * lam) * x) * h2l

/-- Lower truncated-Gaussian censoring representation of `ouSkewDrift` using a centered Gaussian
variable of variance $1 / (2\lambda)$ truncated below $\mathrm{sgn}\,x$. -/
theorem ouSkewDrift_eq_truncatedGaussian_Iic {lam : ℝ} (hlam : 0 < lam) (sgn x : ℝ) :
    ouSkewDrift sgn lam x =
      lam * x - sgn * (2 * lam) *
        ((∫ z in Set.Iic (sgn * x),
            z * gaussianPDFReal 0 (NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity))) z) /
          cdf (gaussianReal 0 (NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity))))
            (sgn * x)) := by
  have h := setIntegral_id_mul_gaussianPDFReal_Iic_div_cdf 0 (invTwoLam_ne_zero hlam) (sgn * x)
  have hsq : √((NNReal.mk (2 * lam)⁻¹ (inv_nonneg.mpr (by positivity)) : ℝ≥0) : ℝ) =
      (√(2 * lam))⁻¹ := by rw [NNReal.coe_mk, Real.sqrt_inv]
  have h2l : (2 * lam) * (√(2 * lam))⁻¹ = √(2 * lam) := by
    rw [mul_inv_eq_iff_eq_mul₀ (sqrt_pos.mpr (by positivity)).ne', mul_self_sqrt (by positivity)]
  rw [h, hsq, sub_zero, div_inv_eq_mul, zero_sub, ouSkewDrift_def,
    show sgn * x * √(2 * lam) = sgn * √(2 * lam) * x by ring]
  linear_combination -sgn * inverseMillsRatio (sgn * √(2 * lam) * x) * h2l

/-- Exact relation between `ouSkewDrift 1 lam x` and the lower-truncated expectation of the
shifted Gaussian $Z \sim \mathcal{N}(-\lambda x, \lambda / 2)$:
$\mu_+^\lambda(x) = -2\,\mathbb{E}[Z \mid Z \le 0] - \lambda x$. -/
theorem ouSkewDrift_eq_shifted_truncatedGaussian_Iic {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ouSkewDrift 1 lam x =
      -2 * ((∫ z in Set.Iic (0 : ℝ),
          z * gaussianPDFReal (-lam * x) (NNReal.mk (lam / 2) (by positivity)) z) /
        cdf (gaussianReal (-lam * x) (NNReal.mk (lam / 2) (by positivity))) 0) - lam * x := by
  have h := setIntegral_id_mul_gaussianPDFReal_Iic_div_cdf (-lam * x) (halfLam_ne_zero hlam) 0
  have harg : (0 - -lam * x) / √(lam / 2) = √(2 * lam) * x := by
    rw [zero_sub, neg_mul, neg_neg, sqrt_div hlam.le, sqrt_mul zero_le_two lam]
    field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hlam).ne']
    rw [sq_sqrt hlam.le]; ring
  have hcoef : 2 * √(lam / 2) = √(2 * lam) := by
    rw [sqrt_div hlam.le, sqrt_mul zero_le_two lam]
    field_simp [(sqrt_pos.mpr two_pos).ne']
    rw [sq_sqrt zero_le_two]
  rw [h, NNReal.coe_mk, harg, ouSkewDrift_def]
  simp only [one_mul]
  linear_combination -hcoef * inverseMillsRatio (√(2 * lam) * x)

/-- Exact relation between `ouSkewDrift (-1) lam x` and the upper-truncated expectation of the
shifted Gaussian $Z \sim \mathcal{N}(-\lambda x, \lambda / 2)$:
$\mu_-^\lambda(x) = -2\,\mathbb{E}[Z \mid Z > 0] - \lambda x$. -/
theorem ouSkewDrift_neg_eq_shifted_truncatedGaussian_Ioi {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ouSkewDrift (-1) lam x =
      -2 * ((∫ z in Set.Ioi (0 : ℝ),
          z * gaussianPDFReal (-lam * x) (NNReal.mk (lam / 2) (by positivity)) z) /
        (1 - cdf (gaussianReal (-lam * x) (NNReal.mk (lam / 2) (by positivity))) 0)) - lam * x := by
  have h := setIntegral_id_mul_gaussianPDFReal_Ioi_div_one_sub_cdf (-lam * x)
    (halfLam_ne_zero hlam) 0
  have harg : (-lam * x - 0) / √(lam / 2) = -√(2 * lam) * x := by
    rw [sub_zero, sqrt_div hlam.le, sqrt_mul zero_le_two lam]
    field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hlam).ne']
    rw [sq_sqrt hlam.le]; ring
  have hcoef : 2 * √(lam / 2) = √(2 * lam) := by
    rw [sqrt_div hlam.le, sqrt_mul zero_le_two lam]
    field_simp [(sqrt_pos.mpr two_pos).ne']
    rw [sq_sqrt zero_le_two]
  rw [h, NNReal.coe_mk, harg, ouSkewDrift_def,
    show (-1 : ℝ) * √(2 * lam) * x = -√(2 * lam) * x by ring]
  simp only [neg_one_mul]
  linear_combination hcoef * inverseMillsRatio (-√(2 * lam) * x)

end OUCensoring

/-! ### Superposition and Bernoulli mixture recovering the repulsive OU law -/

section OUSuperposition

/-- Density-level superposition: mixing $Q_-^\lambda$ and $Q_+^\lambda$ with the Bernoulli weights
$p_\pm(\lambda, x_0)$ recovers the repulsive OU transition density $P^{(+\lambda)}$. -/
theorem ouSkewPDF_superposition {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x₀ x : ℝ) :
    ouSkewBernoulliWeight (-1) lam x₀ * ouSkewPDF (-1) lam x₀ t x +
        ouSkewBernoulliWeight 1 lam x₀ * ouSkewPDF 1 lam x₀ t x =
      ouRepulsivePDF lam x₀ t x := by
  rw [ouSkewPDF_def, ouSkewPDF_def, ouSkewDoobH_def, ouSkewDoobH_def, ouSkewDoobH_def,
    ouSkewDoobH_def, ouSkewBernoulliWeight_def, ouSkewBernoulliWeight_def,
    ouRepulsivePDF_eq_exp_mul_ouStationaryPDF hlam ht x₀ x, mul_zero, exp_zero, one_mul,
    mul_sub, exp_sub]
  have h1 : stdGaussianCDF (-1 * √(2 * lam) * x₀) ≠ 0 := stdGaussianCDF_ne_zero _
  have h2 : stdGaussianCDF (1 * √(2 * lam) * x₀) ≠ 0 := stdGaussianCDF_ne_zero _
  have hsum_x : stdGaussianCDF (-1 * √(2 * lam) * x) + stdGaussianCDF (1 * √(2 * lam) * x) = 1 :=
    ouSkewBernoulliWeight_neg_add_pos lam x
  simp only [one_mul, neg_mul] at h1 h2 hsum_x ⊢
  field_simp [h1, h2, (exp_pos (lam * x₀ ^ 2)).ne']
  linear_combination ouStationaryPDF lam x₀ t x * hsum_x

/-- Path-space repulsive OU tilted measure
$P^{(+\lambda)} = P.\mathrm{withDensity}\bigl(e^{-\lambda t} e^{\lambda(X_t^2 - x_0^2)}\bigr)$. -/
@[expose] def ouRepulsiveMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (rexp (-lam * (t : ℝ)) * rexp (lam * ((stationaryOUProcess lam x₀ W t ω) ^ 2 - x₀ ^ 2)))

/-- Definitional formula for `ouRepulsiveMeasure`. -/
theorem ouRepulsiveMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    ouRepulsiveMeasure P lam x₀ W t = P.withDensity fun ω ↦ ENNReal.ofReal
      (rexp (-lam * (t : ℝ)) *
        rexp (lam * ((stationaryOUProcess lam x₀ W t ω) ^ 2 - x₀ ^ 2))) := rfl

/-- Path-space superposition: mixing `ouSkewDoobMeasure` for $\mathrm{sgn} = -1, +1$ with the
Bernoulli weights $p_\pm(\lambda, x_0)$ recovers `ouRepulsiveMeasure`. -/
theorem ouSkewDoobMeasure_superposition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω)) {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ)
    (t : ℝ≥0) :
    ENNReal.ofReal (ouSkewBernoulliWeight (-1) lam x₀) • ouSkewDoobMeasure P (-1) lam x₀ W t +
        ENNReal.ofReal (ouSkewBernoulliWeight 1 lam x₀) • ouSkewDoobMeasure P 1 lam x₀ W t =
      ouRepulsiveMeasure P lam x₀ W t := by
  let X := stationaryOUProcess lam x₀ W t
  have hX_ae : AEMeasurable X P := (hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t).aemeasurable
  let X' : Ω → ℝ := hX_ae.mk X
  have hX'_meas : Measurable X' := hX_ae.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX_ae.ae_eq_mk
  let f (s : ℝ) : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (ouSkewDoobH s lam (t : ℝ) (X' ω) / ouSkewDoobH s lam 0 x₀)
  have hf (s : ℝ) : Measurable (f s) :=
    (((measurable_ouSkewDoobH s lam (t : ℝ)).comp hX'_meas).div_const _).ennreal_ofReal
  have hQ_eq (s : ℝ) : ouSkewDoobMeasure P s lam x₀ W t = P.withDensity (f s) := by
    rw [ouSkewDoobMeasure_def]
    exact withDensity_congr_ae (hXX'.mono fun ω hω ↦ by
      dsimp only [f]; dsimp only [X] at hω; rw [hω])
  have hR_eq : ouRepulsiveMeasure P lam x₀ W t = P.withDensity fun ω ↦ ENNReal.ofReal
      (rexp (-lam * (t : ℝ)) * rexp (lam * ((X' ω) ^ 2 - x₀ ^ 2))) := by
    rw [ouRepulsiveMeasure_def]
    exact withDensity_congr_ae (hXX'.mono fun ω hω ↦ by
      dsimp only [X] at hω; dsimp only; rw [hω])
  have hpNeg := (ouSkewBernoulliWeight_mem_Ioo (-1) lam x₀).1.le
  have hpPos := (ouSkewBernoulliWeight_mem_Ioo 1 lam x₀).1.le
  rw [hQ_eq (-1), hQ_eq 1, hR_eq, ← withDensity_smul _ (hf (-1)), ← withDensity_smul _ (hf 1),
    ← withDensity_add_left ((hf (-1)).const_smul _)]
  congr 1; ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f]
  rw [← ENNReal.ofReal_mul hpNeg, ← ENNReal.ofReal_mul hpPos,
    ← ENNReal.ofReal_add (mul_nonneg hpNeg (div_nonneg (ouSkewDoobH_nonneg _ _ _ _)
      (ouSkewDoobH_nonneg _ _ _ _))) (mul_nonneg hpPos (div_nonneg
      (ouSkewDoobH_nonneg _ _ _ _) (ouSkewDoobH_nonneg _ _ _ _)))]
  congr 1
  set y := X' ω
  rw [ouSkewBernoulliWeight_def, ouSkewBernoulliWeight_def, ouSkewDoobH_def, ouSkewDoobH_def,
    ouSkewDoobH_def, ouSkewDoobH_def, mul_zero, exp_zero, one_mul, mul_sub, exp_sub]
  have h1 := stdGaussianCDF_ne_zero (-1 * √(2 * lam) * x₀)
  have h2 := stdGaussianCDF_ne_zero (1 * √(2 * lam) * x₀)
  have hsum_y : stdGaussianCDF (-1 * √(2 * lam) * y) + stdGaussianCDF (1 * √(2 * lam) * y) = 1 :=
    ouSkewBernoulliWeight_neg_add_pos lam y
  simp only [one_mul, neg_mul] at h1 h2 hsum_y ⊢
  field_simp [h1, h2, (exp_pos (lam * x₀ ^ 2)).ne']
  exact hsum_y

/-- The pushforward law of `stationaryOUProcess lam x₀ W t` under `ouRepulsiveMeasure` is the
repulsive OU Gaussian law $\mathcal{N}(x_0 e^{\lambda t}, (e^{2\lambda t} - 1)/(2\lambda))$. -/
theorem map_ouRepulsiveMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {t : ℝ≥0} (ht0 : 0 < t) :
    (ouRepulsiveMeasure P lam x₀ W t).map (stationaryOUProcess lam x₀ W t) =
      gaussianReal (ouSkewMeanPlus lam x₀ t) (ouSkewVarPlus lam t).toNNReal := by
  let X := stationaryOUProcess lam x₀ W t
  let ψ : ℝ → ℝ := fun z ↦ rexp (-lam * (t : ℝ)) * rexp (lam * (z ^ 2 - x₀ ^ 2))
  have hlaw := hasLaw_stationaryOUProcess hW hW_cont hlam x₀ t
  have hX_ae : AEMeasurable X P := hlaw.aemeasurable
  let X' : Ω → ℝ := hX_ae.mk X
  have hX'_meas : Measurable X' := hX_ae.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX_ae.ae_eq_mk
  have hψ : Measurable ψ := by fun_prop
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have hv_m := ouVarMinus_pos hlam ht
  have hv_m_ne : (ouVarMinus lam t).toNNReal ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv_m.le]; exact hv_m.ne'
  have hv_p := ouSkewVarPlus_pos hlam ht
  have hv_p_ne : (ouSkewVarPlus lam t).toNNReal ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv_p.le]; exact hv_p.ne'
  have hR_eq : ouRepulsiveMeasure P lam x₀ W t =
      P.withDensity (fun ω ↦ ENNReal.ofReal (ψ (X' ω))) := by
    rw [ouRepulsiveMeasure_def]
    exact withDensity_congr_ae (hXX'.mono fun ω hω ↦ congrArg ENNReal.ofReal (congrArg ψ hω))
  have hR_ac : ouRepulsiveMeasure P lam x₀ W t ≪ P := hR_eq ▸ withDensity_absolutelyContinuous P _
  have hmap_Q : (ouRepulsiveMeasure P lam x₀ W t).map X =
      (P.map X').withDensity (fun z ↦ ENNReal.ofReal (ψ z)) := by
    rw [Measure.map_congr (hR_ac.ae_eq hXX'), hR_eq]
    change (P.withDensity ((fun z ↦ ENNReal.ofReal (ψ z)) ∘ X')).map X' = _
    exact Measure.map_withDensity_comp hX'_meas hψ.ennreal_ofReal
  have hmap_P : P.map X' = gaussianReal (x₀ * rexp (-lam * t)) (ouVarMinus lam t).toNNReal := by
    rw [← Measure.map_congr hXX']; exact hlaw.map_eq
  rw [hmap_Q, hmap_P, gaussianReal_of_var_ne_zero _ hv_m_ne, gaussianReal_of_var_ne_zero _ hv_p_ne,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hψ.ennreal_ofReal]
  congr 1; ext z; simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hrep := ouRepulsivePDF_eq_exp_mul_ouStationaryPDF hlam ht x₀ z
  rw [ouRepulsivePDF_def, ouStationaryPDF_def] at hrep
  dsimp only [ψ]; linarith [mul_comm (rexp (-lam * (t : ℝ)) * rexp (lam * (z ^ 2 - x₀ ^ 2)))
    (gaussianPDFReal (x₀ * rexp (-lam * (t : ℝ))) (ouVarMinus lam (t : ℝ)).toNNReal z)]

/-- Extended-space Bernoulli mixture on $\mathrm{Bool} \times \Omega$ coupling the sign
$\mathcal{B}$ with `ouSkewDoobMeasure`. -/
@[expose] def ouSkewBernoulliMixture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure (Bool × Ω) :=
  (ENNReal.ofReal (ouSkewBernoulliWeight (-1) lam x₀) • Measure.dirac false).prod
      (ouSkewDoobMeasure P (-1) lam x₀ W t) +
    (ENNReal.ofReal (ouSkewBernoulliWeight 1 lam x₀) • Measure.dirac true).prod
      (ouSkewDoobMeasure P 1 lam x₀ W t)

/-- Definitional formula for `ouSkewBernoulliMixture`. -/
theorem ouSkewBernoulliMixture_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    ouSkewBernoulliMixture P lam x₀ W t =
      (ENNReal.ofReal (ouSkewBernoulliWeight (-1) lam x₀) • Measure.dirac false).prod
          (ouSkewDoobMeasure P (-1) lam x₀ W t) +
        (ENNReal.ofReal (ouSkewBernoulliWeight 1 lam x₀) • Measure.dirac true).prod
          (ouSkewDoobMeasure P 1 lam x₀ W t) := rfl

/-- The $\Omega$-marginal of `ouSkewBernoulliMixture` equals `ouRepulsiveMeasure`, whose
pushforward law at $t > 0$ is the repulsive OU Gaussian law. -/
theorem ouSkewBernoulliMixture_snd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {t : ℝ≥0} (ht0 : 0 < t) :
    (ouSkewBernoulliMixture P lam x₀ W t).map Prod.snd = ouRepulsiveMeasure P lam x₀ W t ∧
      ((ouSkewBernoulliMixture P lam x₀ W t).map Prod.snd).map (stationaryOUProcess lam x₀ W t) =
        gaussianReal (ouSkewMeanPlus lam x₀ t) (ouSkewVarPlus lam t).toNNReal := by
  have := isProbabilityMeasure_ouSkewDoobMeasure hW hW_cont hlam (Or.inr rfl) x₀ t
  have := isProbabilityMeasure_ouSkewDoobMeasure hW hW_cont hlam (Or.inl rfl) x₀ t
  have hsnd : (ouSkewBernoulliMixture P lam x₀ W t).map Prod.snd =
      ouRepulsiveMeasure P lam x₀ W t := by
    rw [ouSkewBernoulliMixture_def, Measure.map_add _ _ measurable_snd, Measure.map_snd_prod,
      Measure.map_snd_prod, smul_apply, Measure.dirac_apply_of_mem (mem_univ false), smul_apply,
      Measure.dirac_apply_of_mem (mem_univ true), smul_eq_mul, mul_one, smul_eq_mul, mul_one]
    exact ouSkewDoobMeasure_superposition hW hW_cont hlam x₀ t
  refine ⟨hsnd, ?_⟩
  rw [hsnd]
  exact map_ouRepulsiveMeasure_eq hW hW_cont hlam x₀ ht0

end OUSuperposition

/-! ### Time-independent $h$-transform of the repulsive OU process -/

section RepulsiveOUHarmonic

/-- Time-independent harmonic function $h_{\mathrm{rep}}(x) = \Phi(\mathrm{sgn}\sqrt{2\lambda}\,x)$
for the repulsive OU process $dX_t = \lambda X_t\,dt + dW_t$. -/
@[expose] def hRepulsiveOU (sgn lam x : ℝ) : ℝ := stdGaussianCDF (sgn * √(2 * lam) * x)

/-- Definitional formula for `hRepulsiveOU`. -/
theorem hRepulsiveOU_def (sgn lam x : ℝ) :
    hRepulsiveOU sgn lam x = stdGaussianCDF (sgn * √(2 * lam) * x) := rfl

/-- Integral form of `hRepulsiveOU` matching $\int_{-\infty}^{\mathrm{sgn}\,x} e^{-\lambda s^2}\,ds$
up to the normalizing constant $\sqrt{\lambda / \pi}$. -/
theorem hRepulsiveOU_eq_integral {lam : ℝ} (hlam : 0 < lam) (sgn x : ℝ) :
    hRepulsiveOU sgn lam x = (√lam / √π) * ∫ s in Iic (sgn * x), rexp (-lam * s ^ 2) :=
  ouSkewBernoulliWeight_eq_integral hlam sgn x

/-- `hRepulsiveOU` is harmonic for the repulsive OU generator
$(\partial_t + \lambda x \partial_x + \frac{1}{2}\partial_{xx}) h_{\mathrm{rep}} = 0$. -/
theorem backwardDiffusionOp_hRepulsiveOU_eq_zero {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (t x : ℝ) :
    backwardDiffusionOp (fun _ y ↦ lam * y) (fun _ _ ↦ 1)
      (fun _ y ↦ hRepulsiveOU sgn lam y) t x = 0 := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun z ↦ hRepulsiveOU sgn lam z)
      (sgn * √(2 * lam) * stdGaussianPDF (sgn * √(2 * lam) * y)) y := fun y ↦ by
    change HasDerivAt (fun z ↦ stdGaussianCDF (sgn * √(2 * lam) * z)) _ y
    exact ((hasDerivAt_stdGaussianCDF (sgn * √(2 * lam) * y)).comp y
      ((hasDerivAt_id' y).const_mul (sgn * √(2 * lam)))).congr_deriv (by ring)
  have hderiv : deriv (fun z ↦ hRepulsiveOU sgn lam z) = fun y ↦
      sgn * √(2 * lam) * stdGaussianPDF (sgn * √(2 * lam) * y) := funext fun y ↦ (h1 y).deriv
  have h2 : HasDerivAt (deriv (fun z ↦ hRepulsiveOU sgn lam z))
      (-sgn ^ 3 * (√(2 * lam)) ^ 3 * x * stdGaussianPDF (sgn * √(2 * lam) * x)) x := by
    rw [hderiv]
    exact (((hasDerivAt_stdGaussianPDF (sgn * √(2 * lam) * x)).comp x
      (((hasDerivAt_id' x).const_mul (sgn * √(2 * lam))).congr_deriv (mul_one _))).const_mul
      (sgn * √(2 * lam))).congr_deriv (by ring)
  have hsq : (√(2 * lam)) ^ 3 = 2 * lam * √(2 * lam) := by
    rw [pow_succ, sq_sqrt (by positivity)]
  have hsgn3 : sgn ^ 3 = sgn := by rcases hsgn with rfl | rfl <;> norm_num
  rw [backwardDiffusionOp_apply, deriv_const, zero_add, (h1 x).deriv, h2.deriv, mul_one,
    hsgn3, hsq]
  ring

/-- The Doob $h$-transform drift $\lambda x + \partial_x \log h_{\mathrm{rep}}(x)$ coincides
identically with `ouSkewDrift sgn lam x`. -/
theorem hRepulsiveOU_drift_eq_ouSkewDrift (sgn lam x : ℝ) :
    lam * x + deriv (fun y ↦ Real.log (hRepulsiveOU sgn lam y)) x = ouSkewDrift sgn lam x := by
  have h1 : HasDerivAt (fun z ↦ hRepulsiveOU sgn lam z)
      (sgn * √(2 * lam) * stdGaussianPDF (sgn * √(2 * lam) * x)) x := by
    change HasDerivAt (fun z ↦ stdGaussianCDF (sgn * √(2 * lam) * z)) _ x
    exact ((hasDerivAt_stdGaussianCDF (sgn * √(2 * lam) * x)).comp x
      ((hasDerivAt_id' x).const_mul (sgn * √(2 * lam)))).congr_deriv (by ring)
  have hlog := (h1.log (stdGaussianCDF_ne_zero _)).deriv
  rw [hlog, hRepulsiveOU_def, ouSkewDrift_def, inverseMillsRatio_def]; ring

/-- Density factorization $Q_\pm^\lambda(x, t \mid x_0, 0) = P^{(+\lambda)}(x, t \mid x_0, 0)\,
h_{\mathrm{rep}}(x) / h_{\mathrm{rep}}(x_0)$. -/
theorem ouSkewPDF_eq_repulsive_mul_hRepulsiveOU {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (sgn x₀ x : ℝ) :
    ouSkewPDF sgn lam x₀ t x =
      ouRepulsivePDF lam x₀ t x * (hRepulsiveOU sgn lam x / hRepulsiveOU sgn lam x₀) := by
  rw [ouSkewPDF_def, ouSkewDoobH_def, ouSkewDoobH_def, hRepulsiveOU_def, hRepulsiveOU_def,
    ouRepulsivePDF_eq_exp_mul_ouStationaryPDF hlam ht x₀ x, mul_zero, exp_zero, one_mul,
    mul_sub, exp_sub]
  field_simp [(exp_pos (lam * x₀ ^ 2)).ne', (stdGaussianCDF_pos _).ne']

/-- Pathwise repulsive OU process solving $dX_t = \lambda X_t\,dt + dW_t$, $X_0 = x_0$. -/
@[expose] def repulsiveOUProcess {Ω : Type*} (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ouNoiseXProcess (-lam) x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ)

/-- Definitional formula for `repulsiveOUProcess`. -/
theorem repulsiveOUProcess_def {Ω : Type*} (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    repulsiveOUProcess lam x₀ W t ω =
      ouNoiseXProcess (-lam) x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) := rfl

/-- Exact marginal Gaussian law $\mathcal{N}(x_0 e^{\lambda t}, (e^{2\lambda t}-1)/(2\lambda))$
of `repulsiveOUProcess`, requiring only `IsPreBrownianReal` and sample-path continuity. -/
theorem hasLaw_repulsiveOUProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) (t : ℝ≥0) :
    HasLaw (repulsiveOUProcess lam x₀ W t)
      (gaussianReal (ouSkewMeanPlus lam x₀ t) (ouSkewVarPlus lam t).toNNReal) P := by
  have h0 : repulsiveOUProcess lam x₀ W 0 =ᵐ[P] fun _ ↦ x₀ := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    rw [repulsiveOUProcess_def, ouNoiseXProcess_def, NNReal.coe_zero, mul_zero, exp_zero,
      mul_one, Real.toNNReal_zero, hω, add_zero, intervalIntegral.integral_same, mul_zero,
      sub_zero]
  have hi := ouInnovation_hasLaw_of_isPreBrownianReal hW hW_cont (neg_ne_zero.mpr hlam.ne')
    x₀ (by positivity : (0 : ℝ≥0) ≤ t)
  simp only [NNReal.coe_zero, sub_zero, neg_neg] at hi
  have hvar : (1 - rexp (-2 * -lam * (t : ℝ))) / (2 * -lam) = ouSkewVarPlus lam t := by
    rw [ouSkewVarPlus_def]; field_simp [hlam.ne']; ring_nf
  rw [hvar] at hi
  have hae : (fun ω ↦ repulsiveOUProcess lam x₀ W t ω -
      rexp (lam * (t : ℝ)) * repulsiveOUProcess lam x₀ W 0 ω) =ᵐ[P]
      fun ω ↦ repulsiveOUProcess lam x₀ W t ω - ouSkewMeanPlus lam x₀ t := by
    filter_upwards [h0] with ω hω
    rw [hω, ouSkewMeanPlus_def, mul_comm x₀]
  have hi' : HasLaw (fun ω ↦ repulsiveOUProcess lam x₀ W t ω -
      rexp (lam * (t : ℝ)) * repulsiveOUProcess lam x₀ W 0 ω)
      (gaussianReal 0 (ouSkewVarPlus lam t).toNNReal) P := by
    simpa only [repulsiveOUProcess_def, NNReal.coe_zero] using hi
  simpa only [zero_add, sub_add_cancel] using
    gaussianReal_add_const (hi'.congr hae.symm) (ouSkewMeanPlus lam x₀ t)

/-- Filtration adaptedness of `repulsiveOUProcess`. -/
theorem stronglyAdapted_repulsiveOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (lam x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW_adap : Adapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω)) :
    Adapted ℱ (repulsiveOUProcess lam x₀ W) :=
  stronglyAdapted_stationaryOUProcess (-lam) x₀ hW_adap hW_cont

private lemma integral_hRepulsiveOU_transition {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    ∫ y, hRepulsiveOU sgn lam (rexp (lam * (t - s)) * x + y)
        ∂gaussianReal 0 (ouSkewVarPlus lam (t - s)).toNNReal =
      hRepulsiveOU sgn lam x := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [sub_self, ouSkewVarPlus_def, Real.toNNReal_zero, gaussianReal_zero_var]
  · have hΔ : 0 < t - s := sub_pos.mpr hlt
    have hv := ouSkewVarPlus_pos hlam hΔ
    have hv_ne : (ouSkewVarPlus lam (t - s)).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv.le]; exact hv.ne'
    have hpt : ∀ y : ℝ, (gaussianPDF 0 (ouSkewVarPlus lam (t - s)).toNNReal y).toReal *
        hRepulsiveOU sgn lam (rexp (lam * (t - s)) * x + y) =
        hRepulsiveOU sgn lam x *
          ouSkewPDF sgn lam x (t - s) (rexp (lam * (t - s)) * x + y) := fun y ↦ by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
        ouSkewPDF_eq_repulsive_mul_hRepulsiveOU hlam hΔ sgn x, ouRepulsivePDF_def,
        ouSkewMeanPlus_def]
      have hg : gaussianPDFReal 0 (ouSkewVarPlus lam (t - s)).toNNReal y =
          gaussianPDFReal (x * rexp (lam * (t - s))) (ouSkewVarPlus lam (t - s)).toNNReal
            (rexp (lam * (t - s)) * x + y) := by
        simp only [gaussianPDFReal_def]; congr 2; ring
      rw [hg, hRepulsiveOU_def, hRepulsiveOU_def]
      field_simp [(stdGaussianCDF_pos _).ne']
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, hpt, integral_const_mul,
      integral_add_left_eq_self (ouSkewPDF sgn lam x (t - s)) (rexp (lam * (t - s)) * x),
      integral_ouSkewPDF_eq_one hlam hsgn x hΔ, mul_one]

/-- Full `Martingale` property of the bounded time-independent harmonic ratio
$h_{\mathrm{rep}}(X_t^{\mathrm{rep}}) / h_{\mathrm{rep}}(x_0)$ along the repulsive OU process. -/
theorem martingale_hRepulsiveOU_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) :
    Martingale (fun t ω ↦ hRepulsiveOU sgn lam (repulsiveOUProcess lam x₀ W t ω) /
        hRepulsiveOU sgn lam x₀) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX_adap := stronglyAdapted_repulsiveOUProcess lam x₀ hW.adapted hW_cont
  have hH_meas : Measurable (hRepulsiveOU sgn lam) :=
    continuous_stdGaussianCDF.measurable.comp (by fun_prop)
  refine ⟨fun t ↦ ((hH_meas.comp (hX_adap t)).div_const _).stronglyMeasurable, fun s t hst ↦ ?_⟩
  let X := repulsiveOUProcess lam x₀ W
  let Y : Ω → ℝ := fun ω ↦ X t ω - rexp (lam * ((t : ℝ) - s)) * X s ω
  let f : ℝ × ℝ → ℝ := fun p ↦
    hRepulsiveOU sgn lam (rexp (lam * ((t : ℝ) - s)) * p.1 + p.2) / hRepulsiveOU sgn lam x₀
  have hf : StronglyMeasurable f :=
    (hH_meas.comp ((measurable_const.mul measurable_fst).add measurable_snd)).div_const _
      |>.stronglyMeasurable
  have hY_meas : Measurable Y :=
    ((hX_adap t).mono (ℱ.le t) le_rfl).sub
      (measurable_const.mul ((hX_adap s).mono (ℱ.le s) le_rfl))
  obtain ⟨hY_law, hY_ind⟩ := ouInnovation_hasLaw_and_indep hW hW_cont
    (neg_ne_zero.mpr hlam.ne') x₀ hst
  have hvar : (1 - rexp (-2 * -lam * ((t : ℝ) - s))) / (2 * -lam) =
      ouSkewVarPlus lam ((t : ℝ) - s) := by
    rw [ouSkewVarPlus_def]; field_simp [hlam.ne']; ring_nf
  have hY_law' : HasLaw Y (gaussianReal 0 (ouSkewVarPlus lam ((t : ℝ) - s)).toNNReal) P := by
    simpa only [Y, X, repulsiveOUProcess_def, neg_neg, hvar] using hY_law
  have hY_ind' : Indep (.comap Y inferInstance) (ℱ s) P := by
    simpa only [Y, X, repulsiveOUProcess_def, neg_neg] using hY_ind
  have hfun : (fun ω ↦ hRepulsiveOU sgn lam (X t ω) / hRepulsiveOU sgn lam x₀) =
      fun ω ↦ f (X s ω, Y ω) := funext fun ω ↦ by simp only [f, Y, add_sub_cancel]
  have hint : Integrable (fun ω ↦ hRepulsiveOU sgn lam (X t ω) / hRepulsiveOU sgn lam x₀) P := by
    refine Integrable.of_mem_Icc 0 (hRepulsiveOU sgn lam x₀)⁻¹
      (((hH_meas.comp ((hX_adap t).mono (ℱ.le t) le_rfl)).div_const _).aemeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [div_eq_mul_inv]
    exact ⟨mul_nonneg (stdGaussianCDF_nonneg _) (inv_nonneg.mpr (stdGaussianCDF_nonneg _)),
      mul_le_of_le_one_left (inv_nonneg.mpr (stdGaussianCDF_nonneg _))
        (stdGaussianCDF_lt_one _).le⟩
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le s) (hX_adap s) hY_meas hY_ind' hf (hfun ▸ hint)
  dsimp only
  rw [hfun]
  filter_upwards [hcond] with ω hω
  rw [hω, hY_law'.map_eq]
  have hmul : (fun y : ℝ ↦ f (X s ω, y)) = fun y ↦ (hRepulsiveOU sgn lam x₀)⁻¹ *
      hRepulsiveOU sgn lam (rexp (lam * ((t : ℝ) - s)) * X s ω + y) :=
    funext fun y ↦ by simp only [f, div_eq_inv_mul]
  rw [hmul, integral_const_mul,
    integral_hRepulsiveOU_transition hlam hsgn (by exact_mod_cast hst) (X s ω), inv_mul_eq_div]

end RepulsiveOUHarmonic

end Papers.arxiv_2301_09225

end
