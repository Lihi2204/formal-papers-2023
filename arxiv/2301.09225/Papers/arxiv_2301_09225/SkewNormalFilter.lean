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

public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_09225.TimeVaryingSkew
public import Papers.arxiv_2301_09225.ZakaiFiltering

import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2301_09225.GirsanovEntropy
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Kalman–Bucy Brownian Filter and Skew-Normal Nonlinear Filter (Eqs. (47)–(48))

Formalizes the remainder of Section 5 (Eqs. (47), (48), (40), (38),
and Proposition 4 applications) of Max-Olivier Hongler and Daniele Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225` v4, lines 825–859), together with verified
counterexamples for the v4 typographical discrepancies in Eqs. (41), (47),
and (48) and a non-vacuity witness on Wiener space, under standard Lean axioms.

## Main declarations

- **Kalman–Bucy Brownian filter (Eq. (47))**: `kalmanBrownianVar`,
  `hasDerivAt_kalmanBrownianVar`, `kalmanBrownianPDF`, `integral_kalmanBrownianPDF_eq_one`,
  `tendsto_integral_kalmanBrownianPDF_nhdsGT`, `kalmanBrownianMean`,
  `isItoProcess_kalmanBrownianMean`, `kalmanZakaiDensity`, `isItoProcess_kalmanBrownianPDF`,
  `isScalarZakaiSolution_kalmanZakaiDensity`.
- **Explicit finite-dimensional skew-normal filter (Eq. (48))**:
  `skewFilterUnnormPDF`, `isItoProcess_skewFilterUnnormPDF`, `skewFilterPostPDF`,
  `skewFilterPostPDF_eq_extendedSkewNormalPDF`, `integral_skewFilterPostPDF_eq_one`,
  `skewFilterUnnormPDF_normalized_eq`, `skewFilterUnnormPDF_div_integral_eq`,
  `skewFilterPostPDF_mse_optimal`, `skewFilter_bayes_tilt`.
- **Verified v4 Section 5 counterexamples & Wiener witness**: `literalFilterexPDF`,
  `integral_literalFilterexPDF_ne_one`, `literalKFB1_vol_ne`, `literalZakai_ito_sign_ne`,
  `exists_zakai_skewFilter_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_09225

/-! ### 1. Explicit Kalman–Bucy Brownian Filter (Eq. (47)) -/

section KalmanBucyFilter

/-- Kalman–Bucy posterior variance $S(t) = \tanh(t)$ for 1D Brownian signal observed through
linear unit-gain, unit-noise observations (Eq. (47)). -/
@[expose] def kalmanBrownianVar (t : ℝ) : ℝ := Real.tanh t

/-- Definitional formula for `kalmanBrownianVar`. -/
theorem kalmanBrownianVar_def : kalmanBrownianVar = Real.tanh := rfl

/-- Pointwise evaluation of `kalmanBrownianVar`. -/
@[grind =]
theorem kalmanBrownianVar_apply (t : ℝ) : kalmanBrownianVar t = Real.tanh t := rfl

/-- Strict positivity of `kalmanBrownianVar t` for `t > 0`. -/
theorem kalmanBrownianVar_pos {t : ℝ} (ht : 0 < t) : 0 < kalmanBrownianVar t :=
  Real.tanh_pos_of_pos ht

/-- Upper bound `kalmanBrownianVar t < 1` for all `t : ℝ`. -/
theorem kalmanBrownianVar_lt_one (t : ℝ) : kalmanBrownianVar t < 1 :=
  Real.tanh_lt_one t

/-- Riccati ODE `S'(t) = 1 - S(t)^2` solved by `kalmanBrownianVar t = tanh t`. -/
theorem hasDerivAt_kalmanBrownianVar (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t :=
  Real.hasDerivAt_tanh_one_sub_sq t

/-- Normalized Gaussian Kalman–Bucy posterior density
$\varphi(x, t \mid \mathcal{Z}) = \phi_{\hat{X}_t, \tanh t}(x)$ (Eq. (47)). -/
@[expose] def kalmanBrownianPDF (m t x : ℝ) : ℝ :=
  gaussianPDFReal m (Real.tanh t).toNNReal x

/-- Definitional formula for `kalmanBrownianPDF`. -/
theorem kalmanBrownianPDF_def (m t : ℝ) :
    kalmanBrownianPDF m t = gaussianPDFReal m (Real.tanh t).toNNReal := rfl

/-- Pointwise evaluation of `kalmanBrownianPDF`. -/
@[grind =]
theorem kalmanBrownianPDF_apply (m t x : ℝ) :
    kalmanBrownianPDF m t x = gaussianPDFReal m (Real.tanh t).toNNReal x := rfl

/-- Nonnegativity of `kalmanBrownianPDF`. -/
theorem kalmanBrownianPDF_nonneg (m t x : ℝ) : 0 ≤ kalmanBrownianPDF m t x :=
  gaussianPDFReal_nonneg _ _ _

private lemma tanh_toNNReal_ne_zero {t : ℝ} (ht : 0 < t) : (Real.tanh t).toNNReal ≠ 0 := by
  rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (Real.tanh_pos_of_pos ht).le]
  exact (Real.tanh_pos_of_pos ht).ne'

/-- Strict positivity of `kalmanBrownianPDF` for `t > 0`. -/
theorem kalmanBrownianPDF_pos (m : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < kalmanBrownianPDF m t x :=
  gaussianPDFReal_pos m (Real.tanh t).toNNReal x (tanh_toNNReal_ne_zero ht)

/-- Normalization `∫ x, kalmanBrownianPDF m t x = 1` for `t > 0`. -/
theorem integral_kalmanBrownianPDF_eq_one (m : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, kalmanBrownianPDF m t x = 1 :=
  integral_gaussianPDFReal_eq_one m (tanh_toNNReal_ne_zero ht)

/-- Weak Dirac limit as `t → 0+`: for any `ξ t → m₀` and bounded continuous `f`,
`∫ x, kalmanBrownianPDF (ξ t) t x * f x → f m₀`. -/
theorem tendsto_integral_kalmanBrownianPDF_nhdsGT {ξ : ℝ → ℝ} {m₀ : ℝ}
    (hξ : Tendsto ξ (𝓝[>] 0) (𝓝 m₀)) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t ↦ ∫ x, kalmanBrownianPDF (ξ t) t x * f x) (𝓝[>] 0) (𝓝 (f m₀)) := by
  have hω : Tendsto (fun t ↦ Real.sqrt (Real.tanh t)) (𝓝[>] 0) (𝓝 0) := by
    have hc_at : ContinuousAt (fun t : ℝ ↦ Real.sqrt (Real.tanh t)) 0 :=
      (Real.continuous_sqrt.comp (Real.contDiff_tanh (n := 0)).continuous).continuousAt
    simpa [Real.tanh_zero] using hc_at.tendsto.mono_left nhdsWithin_le_nhds
  have hω_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.sqrt (Real.tanh t) :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ Real.sqrt_pos.mpr (Real.tanh_pos_of_pos ht)
  have ht_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  have hlim := ProbabilityTheory.tendsto_integral_extendedSkewNormalPDF_mul
    (l := 𝓝[>] 0) (ξ := ξ) (ω := fun t ↦ Real.sqrt (Real.tanh t))
    (α := fun _ ↦ 0) (τ := fun _ ↦ 0) hξ hω hω_pos ⟨0, .of_forall fun _ ↦ le_rfl⟩
    hf_cont hf_bdd
  refine hlim.congr' (ht_pos.mono fun t ht ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hsq_pos : 0 < Real.sqrt (Real.tanh t) := Real.sqrt_pos.mpr (Real.tanh_pos_of_pos ht)
  have hvar : NNReal.mk (Real.sqrt (Real.tanh t) ^ 2) (sq_nonneg _) = (Real.tanh t).toNNReal := by
    ext
    rw [NNReal.coe_mk, Real.sq_sqrt (Real.tanh_pos_of_pos ht).le,
      Real.coe_toNNReal _ (Real.tanh_pos_of_pos ht).le]
  have hex := extendedSkewNormalPDF_zero_shape hsq_pos (ξ t) 0 x
  rw [hvar] at hex
  dsimp only
  rw [hex, kalmanBrownianPDF_apply]

private lemma sinh_isStronglyPredictable_and_locallyIntegrable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ Real.sinh (s : ℝ)) ∧
      LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ Real.sinh (s : ℝ)) := by
  have hsa : StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ Real.sinh (s : ℝ)) := fun _ ↦
    stronglyMeasurable_const
  have hc : ∀ ω : Ω, Continuous (fun s : ℝ≥0 ↦ Real.sinh (s : ℝ)) := fun _ ↦
    Real.continuous_sinh.comp NNReal.continuous_coe
  exact ⟨hsa.isStronglyPredictable_of_continuous hc, hsa.locallyBrownianIntegrable_of_continuous hc⟩

/-- Kalman–Bucy posterior mean $\hat{X}_t = (\cosh t)^{-1} \int_0^t \sinh(s)\,dW_s$
(Eq. (47)) driven by `(ℱ, W, P)`. -/
@[expose] def kalmanBrownianMean {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.cosh (t : ℝ))⁻¹ * hW.localItoIntegral (fun s _ ↦ Real.sinh (s : ℝ)) t ω

/-- Definitional formula for `kalmanBrownianMean`. -/
theorem kalmanBrownianMean_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) :
    kalmanBrownianMean hW = fun (t : ℝ≥0) ω ↦
      (Real.cosh (t : ℝ))⁻¹ * hW.localItoIntegral (fun s _ ↦ Real.sinh (s : ℝ)) t ω :=
  rfl

/-- Pointwise evaluation of `kalmanBrownianMean`. -/
@[grind =]
theorem kalmanBrownianMean_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (t : ℝ≥0) (ω : Ω) :
    kalmanBrownianMean hW t ω =
      (Real.cosh (t : ℝ))⁻¹ * hW.localItoIntegral (fun s _ ↦ Real.sinh (s : ℝ)) t ω :=
  rfl

private lemma inv_cosh_contDiff_one : ContDiff ℝ 1 (fun t : ℝ ↦ (Real.cosh t)⁻¹) :=
  Real.contDiff_cosh.inv fun t ↦ (Real.cosh_pos t).ne'

private lemma deriv_inv_cosh (t : ℝ) :
    deriv (fun s : ℝ ↦ (Real.cosh s)⁻¹) t = -Real.tanh t * (Real.cosh t)⁻¹ := by
  have hd : HasDerivAt (fun s : ℝ ↦ (Real.cosh s)⁻¹) (-(Real.sinh t) / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne'
  rw [hd.deriv, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']

/-- **Kalman–Bucy filtering SDE**: the posterior mean
$\hat{X}_t = \mathrm{kalmanBrownianMean}\ h_W\ t$ solves
$d\hat{X}_t = -\tanh(t)\,\hat{X}_t\,dt + \tanh(t)\,dW_t$. -/
theorem isItoProcess_kalmanBrownianMean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsItoProcess ℱ W P (kalmanBrownianMean hW)
      (fun t ω ↦ -Real.tanh (t : ℝ) * kalmanBrownianMean hW t ω)
      (fun t _ ↦ Real.tanh (t : ℝ)) := by
  have hH_loc := (sinh_isStronglyPredictable_and_locallyIntegrable ℱ P).2
  let I := hW.localItoIntegral (fun s _ ↦ Real.sinh (s : ℝ))
  have hI : IsItoProcess ℱ W P I 0 (fun s _ ↦ Real.sinh (s : ℝ)) := by
    refine ⟨hW, hc, hW.isStronglyPredictable_localItoIntegral _,
      hW.ae_continuous_localItoIntegral hc hH_loc, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hH_loc, ?_⟩
    filter_upwards [hW.localItoIntegral_zero_time_ae_eq hc hH_loc] with ω h0 t
    simp [I, h0]
  have hmul := isItoProcess_det_mul hI inv_cosh_contDiff_one
  have hproc : (fun (t : ℝ≥0) ω ↦ (Real.cosh (t : ℝ))⁻¹ * I t ω) = kalmanBrownianMean hW := rfl
  have hdrift :
      (fun (t : ℝ≥0) ω ↦ deriv (fun s : ℝ ↦ (Real.cosh s)⁻¹) (t : ℝ) * I t ω +
        (Real.cosh (t : ℝ))⁻¹ * (0 : ℝ≥0 → Ω → ℝ) t ω) =
      (fun (t : ℝ≥0) ω ↦ -Real.tanh (t : ℝ) * kalmanBrownianMean hW t ω) := by
    ext t ω
    rw [deriv_inv_cosh]
    simp only [Pi.zero_apply, mul_zero, add_zero, kalmanBrownianMean_apply]
    ring
  have hvol :
      (fun (t : ℝ≥0) (_ : Ω) ↦ (Real.cosh (t : ℝ))⁻¹ * Real.sinh (t : ℝ)) =
      (fun (t : ℝ≥0) (_ : Ω) ↦ Real.tanh (t : ℝ)) := by
    ext t _
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  rwa [hproc, hdrift, hvol] at hmul

/-- Stochastic-exponential normalizing likelihood factor
$Z_t = \mathcal{E}(\int \hat{X}\,dW)_t$ (`dZ_t = Z_t \hat{X}_t\,dW_t`) and unnormalized Zakai
density $\psi(s, x) = Z_{t_0 + s}\,\phi_{\hat{X}_{t_0 + s}, \tanh(t_0 + s)}(x)$ on shifted time
`t₀ + s` (`0 < t₀`). -/
@[expose] def kalmanZakaiDensity {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (t₀ s : ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω *
    kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x

/-- Definitional formula for `kalmanZakaiDensity`. -/
theorem kalmanZakaiDensity_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (t₀ s : ℝ≥0) (x : ℝ) (ω : Ω) :
    kalmanZakaiDensity hW t₀ s x ω =
      hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω *
        kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x :=
  rfl

/-- Strict positivity of `kalmanZakaiDensity` when `0 < t₀`. -/
theorem kalmanZakaiDensity_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (s : ℝ≥0) (x : ℝ) (ω : Ω) :
    0 < kalmanZakaiDensity hW t₀ s x ω := by
  have hts : (0 : ℝ) < ((t₀ + s : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
  exact mul_pos (hW.stochasticExp_pos _ _ _) (kalmanBrownianPDF_pos _ hts x)

private lemma isItoProcess_stochasticExp_kalmanBrownianMean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsItoProcess ℱ W P (hW.stochasticExp (kalmanBrownianMean hW)) 0
      (fun t ω ↦ hW.stochasticExp (kalmanBrownianMean hW) t ω * kalmanBrownianMean hW t ω) := by
  have hM := isItoProcess_kalmanBrownianMean hW hc
  have hM_loc : LocallyBrownianIntegrable ℱ P (kalmanBrownianMean hW) :=
    hM.isStronglyPredictable_X.locallyBrownianIntegrable_of_ae_continuous hM.ae_continuous_X
  refine ⟨hW, hc, hW.isStronglyPredictable_stochasticExp hM.isStronglyPredictable_X,
    hW.ae_continuous_stochasticExp hc hM_loc, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero,
    hW.locallyBrownianIntegrable_stochasticExp_mul hc hM_loc, ?_⟩
  filter_upwards [hW.stochasticExp_zero_time_ae_eq hc hM_loc,
    hW.stochasticExp_eq_one_add_localItoIntegral_indist hc hM_loc] with ω h0 heq t
  simp only [Pi.zero_apply, integral_zero, add_zero, h0, Pi.one_apply]
  exact heq t

private lemma smoothClipBelow_pos {t₀ : ℝ} (ht₀ : 0 < t₀) (u : ℝ) :
    t₀ / 2 < if t₀ ≤ u then u else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - u) / t₀) := by
  split_ifs with hu
  · linarith
  · have hlt : Real.tanh (2 * (t₀ - u) / t₀) < 1 := Real.tanh_lt_one _
    nlinarith

private lemma hasDerivAt_smoothClipBelow {t₀ : ℝ} (ht₀ : 0 < t₀) (u : ℝ) :
    HasDerivAt (fun v ↦ if t₀ ≤ v then v else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - v) / t₀))
      (if t₀ ≤ u then 1 else 1 - Real.tanh (2 * (t₀ - u) / t₀) ^ 2) u := by
  let g : ℝ → ℝ := fun v ↦ if t₀ ≤ v then v else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - v) / t₀)
  let b : ℝ → ℝ := fun v ↦ t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - v) / t₀)
  have hb_deriv : ∀ v : ℝ,
      HasDerivAt b (1 - Real.tanh (2 * (t₀ - v) / t₀) ^ 2) v := by
    intro v
    have harg : HasDerivAt (fun w : ℝ ↦ 2 * (t₀ - w) / t₀) (-(2 / t₀)) v := by
      have h1 := ((hasDerivAt_const v t₀).sub (hasDerivAt_id v)).const_mul (2 : ℝ) |>.div_const t₀
      exact h1.congr_deriv (by ring)
    have htanh := (Real.hasDerivAt_tanh_one_sub_sq _).comp v harg
    have hmul := (htanh.const_mul (t₀ / 2)).const_sub t₀
    refine hmul.congr_deriv ?_
    field_simp [ht₀.ne']
  have hb_at : b t₀ = t₀ := by dsimp only [b]; simp [Real.tanh_zero]
  rcases lt_trichotomy u t₀ with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
    refine (hb_deriv u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with v hv
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hv.not_ge
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hleft : HasDerivWithinAt g 1 (Iic u) u := by
      have h1 : (1 : ℝ) = 1 - Real.tanh (2 * (u - u) / u) ^ 2 := by simp [Real.tanh_zero]
      rw [h1]
      refine (hb_deriv u).hasDerivWithinAt.congr ?_ (by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hb_at.symm)
      intro v (hv : v ≤ u)
      rcases eq_or_lt_of_le hv with rfl | hvu
      · dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hb_at.symm
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hvu.not_ge
    have hright : HasDerivWithinAt g 1 (Ici u) u := by
      refine (hasDerivAt_id u).hasDerivWithinAt.congr ?_
        (by dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
      intro v hv
      exact ite_eq_left_iff.mpr fun h ↦ absurd hv h
    simpa [hasDerivWithinAt_univ] using hleft.union hright
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
    refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with v hv
    exact ite_eq_left_iff.mpr fun h ↦ absurd hv.le h

private lemma smoothClipBelow_contDiff_one {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContDiff ℝ 1
      (fun u : ℝ ↦ if t₀ ≤ u then u else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - u) / t₀)) := by
  let g : ℝ → ℝ := fun u ↦ if t₀ ≤ u then u else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - u) / t₀)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_smoothClipBelow ht₀ u).differentiableAt, ?_⟩
  have hderiv_eq : deriv g = fun u ↦ 1 - Real.tanh (2 * max 0 (t₀ - u) / t₀) ^ 2 := by
    ext u
    rw [(hasDerivAt_smoothClipBelow ht₀ u).deriv]
    by_cases hu : t₀ ≤ u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, max_eq_left (sub_nonpos.mpr hu)]
      simp [Real.tanh_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu,
        max_eq_right (sub_pos.mpr (lt_of_not_ge hu)).le]
  rw [hderiv_eq]
  have hc1 : Continuous fun u : ℝ ↦ 2 * max 0 (t₀ - u) / t₀ :=
    (continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))).div_const t₀
  exact continuous_const.sub (((Real.contDiff_tanh (n := 0)).continuous.comp hc1).pow 2)

private lemma smoothClipBelow_eq_self {t₀ u : ℝ} (hu : t₀ ≤ u) :
    (if t₀ ≤ u then u else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - u) / t₀)) = u :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

private lemma hasDerivAt_smoothClipBelow_of_le {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : t₀ ≤ u) :
    HasDerivAt (fun v ↦ if t₀ ≤ v then v else t₀ - (t₀ / 2) * Real.tanh (2 * (t₀ - v) / t₀))
      1 u := by
  have h := hasDerivAt_smoothClipBelow ht₀ u
  rwa [ite_eq_left_iff.mpr fun h1 ↦ absurd hu h1] at h

/-- **Gaussian Kalman–Bucy density Itô process**: on shifted time `s ↦ t₀ + s` (`0 < t₀`),
`kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) (t₀ + s) x` is a continuous Itô process
with respect to `(shiftedFiltration ℱ t₀, shiftedBrownian W (fun _ ↦ t₀), P)` having diffusion
coefficient `(x - M_{t₀ + s}) * kalmanBrownianPDF ...` (exposing why literal Eq. (47)
without `Z_t` fails the Zakai volatility `x * ψ`). -/
theorem isItoProcess_kalmanBrownianPDF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (x : ℝ) :
    IsItoProcess (shiftedFiltration ℱ t₀)
      (shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))) P
      (fun s ω ↦ kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x)
      (fun s ω ↦ (((x - kalmanBrownianMean hW (t₀ + s) ω) ^ 2 /
            (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ) ^ 2) -
          1 / (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ))) -
          (x - kalmanBrownianMean hW (t₀ + s) ω) * kalmanBrownianMean hW (t₀ + s) ω) *
        kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x)
      (fun s ω ↦ (x - kalmanBrownianMean hW (t₀ + s) ω) *
        kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x) := by
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀
  let ℱ' := shiftedFiltration ℱ t₀
  let B := shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))
  let M' : ℝ≥0 → Ω → ℝ := fun s ω ↦ kalmanBrownianMean hW (s + t₀) ω
  have hM'_ito : IsItoProcess ℱ' B P M'
      (fun s ω ↦ -Real.tanh ((s + t₀ : ℝ≥0) : ℝ) * M' s ω)
      (fun s _ ↦ Real.tanh ((s + t₀ : ℝ≥0) : ℝ)) :=
    isItoProcess_shift (isItoProcess_kalmanBrownianMean hW hc) t₀
  let τ : ℝ → ℝ := fun s ↦
    if (t₀ : ℝ) ≤ (t₀ : ℝ) + s then (t₀ : ℝ) + s
    else (t₀ : ℝ) - ((t₀ : ℝ) / 2) * Real.tanh (2 * ((t₀ : ℝ) - ((t₀ : ℝ) + s)) / (t₀ : ℝ))
  have hτ_cd : ContDiff ℝ 1 τ :=
    (smoothClipBelow_contDiff_one ht₀_pos).comp (contDiff_const.add contDiff_id)
  have hτ_pos : ∀ s : ℝ, 0 < τ s := fun s ↦ by
    have h1 := smoothClipBelow_pos ht₀_pos ((t₀ : ℝ) + s)
    dsimp only [τ] at *; linarith
  have hτ_eq : ∀ s : ℝ, 0 ≤ s → τ s = (t₀ : ℝ) + s := fun s hs ↦
    smoothClipBelow_eq_self (by linarith)
  have hτ_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt τ 1 s := fun s hs ↦ by
    have h1 := hasDerivAt_smoothClipBelow_of_le ht₀_pos (by linarith : (t₀ : ℝ) ≤ (t₀ : ℝ) + s)
    have hadd : HasDerivAt (fun v : ℝ ↦ (t₀ : ℝ) + v) 1 s := by
      simpa using (hasDerivAt_id s).const_add (t₀ : ℝ)
    exact (h1.comp s hadd).congr_deriv (one_mul 1)
  let S_ext : ℝ → ℝ := fun s ↦ Real.tanh (τ s)
  have hS_cd : ContDiff ℝ 1 S_ext := Real.contDiff_tanh.comp hτ_cd
  have hS_pos : ∀ s : ℝ, 0 < S_ext s := fun s ↦ Real.tanh_pos_of_pos (hτ_pos s)
  have hS_eq : ∀ s : ℝ, 0 ≤ s → S_ext s = Real.tanh ((t₀ : ℝ) + s) := fun s hs ↦ by
    simp only [S_ext, hτ_eq s hs]
  have hS_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt S_ext (1 - Real.tanh ((t₀ : ℝ) + s) ^ 2) s := fun s hs ↦ by
    have h1 := (Real.hasDerivAt_tanh_one_sub_sq (τ s)).comp s (hτ_deriv s hs)
    rw [hτ_eq s hs] at h1
    exact h1.congr_deriv (by ring)
  let invS : ℝ → ℝ := fun s ↦ (S_ext s)⁻¹
  have hinvS_cd : ContDiff ℝ 1 invS := hS_cd.inv fun s ↦ (hS_pos s).ne'
  have hinvS_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt invS (-(1 - Real.tanh ((t₀ : ℝ) + s) ^ 2) / Real.tanh ((t₀ : ℝ) + s) ^ 2) s :=
    fun s hs ↦ by
    have hne : Real.tanh ((t₀ : ℝ) + s) ≠ 0 := (Real.tanh_pos_of_pos (by linarith)).ne'
    have h1 := (hS_deriv s hs).inv (by rw [hS_eq s hs]; exact hne)
    rw [hS_eq s hs] at h1
    exact h1.congr_deriv (by ring)
  let A : ℝ → ℝ := fun s ↦
    (Real.sqrt (2 * Real.pi * S_ext s))⁻¹ * Real.exp (-x ^ 2 / (2 * S_ext s))
  have hA_cd : ContDiff ℝ 1 A := by
    have h2piS_pos : ∀ s : ℝ, 2 * Real.pi * S_ext s ≠ 0 := fun s ↦
      (mul_pos (by positivity) (hS_pos s)).ne'
    have hsqrt_cd : ContDiff ℝ 1 (fun s ↦ Real.sqrt (2 * Real.pi * S_ext s)) :=
      (contDiff_const.mul hS_cd).sqrt h2piS_pos
    have hsqrt_pos : ∀ s : ℝ, Real.sqrt (2 * Real.pi * S_ext s) ≠ 0 := fun s ↦
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (hS_pos s))).ne'
    have hexp_cd : ContDiff ℝ 1 (fun s ↦ Real.exp (-x ^ 2 / (2 * S_ext s))) := by
      have harg : ContDiff ℝ 1 (fun s ↦ (-x ^ 2 / 2) * invS s) := contDiff_const.mul hinvS_cd
      simpa only [div_eq_mul_inv, mul_assoc, mul_inv] using harg.exp
    exact (hsqrt_cd.inv hsqrt_pos).mul hexp_cd
  have hA_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt A
        ((1 - Real.tanh ((t₀ : ℝ) + s) ^ 2) *
          (-(1 / (2 * Real.tanh ((t₀ : ℝ) + s))) + x ^ 2 / (2 * Real.tanh ((t₀ : ℝ) + s) ^ 2)) *
          A s) s := by
    intro s hs
    have hS0 : 0 < Real.tanh ((t₀ : ℝ) + s) := Real.tanh_pos_of_pos (by linarith)
    have h2piS0 : 0 < 2 * Real.pi * S_ext s := mul_pos (by positivity) (hS_pos s)
    have hlin : HasDerivAt (fun u ↦ 2 * Real.pi * S_ext u)
        (2 * Real.pi * (1 - Real.tanh ((t₀ : ℝ) + s) ^ 2)) s :=
      (hS_deriv s hs).const_mul (2 * Real.pi)
    have hsq : HasDerivAt (fun u ↦ Real.sqrt (2 * Real.pi * S_ext u))
        (2 * Real.pi * (1 - Real.tanh ((t₀ : ℝ) + s) ^ 2) /
          (2 * Real.sqrt (2 * Real.pi * S_ext s))) s :=
      hlin.sqrt h2piS0.ne'
    have hinv_sq : HasDerivAt (fun u ↦ (Real.sqrt (2 * Real.pi * S_ext u))⁻¹)
        (-(1 - Real.tanh ((t₀ : ℝ) + s) ^ 2) / (2 * Real.tanh ((t₀ : ℝ) + s)) *
          (Real.sqrt (2 * Real.pi * S_ext s))⁻¹) s := by
      refine (hsq.inv (Real.sqrt_pos.mpr h2piS0).ne').congr_deriv ?_
      have hsq_eq : Real.sqrt (2 * Real.pi * S_ext s) ^ 2 = 2 * Real.pi * S_ext s :=
        Real.sq_sqrt h2piS0.le
      have hSne : Real.tanh ((t₀ : ℝ) + s) ≠ 0 := hS0.ne'
      have hsne : Real.sqrt (2 * Real.pi * S_ext s) ≠ 0 := (Real.sqrt_pos.mpr h2piS0).ne'
      field_simp [hsne, hSne]
      rw [hsq_eq, hS_eq s hs]
      ring
    have hexp_arg : HasDerivAt (fun u ↦ -x ^ 2 / (2 * S_ext u))
        ((1 - Real.tanh ((t₀ : ℝ) + s) ^ 2) * x ^ 2 / (2 * Real.tanh ((t₀ : ℝ) + s) ^ 2)) s := by
      have heq : (fun u ↦ -x ^ 2 / (2 * S_ext u)) = fun u ↦ (-x ^ 2 / 2) * invS u := by
        ext u; ring
      rw [heq]
      exact ((hinvS_deriv s hs).const_mul (-x ^ 2 / 2)).congr_deriv (by ring)
    have hexp := hexp_arg.exp
    refine (hinv_sq.mul hexp).congr_deriv ?_
    dsimp only [A]
    have hSne : Real.tanh ((t₀ : ℝ) + s) ≠ 0 := hS0.ne'
    field_simp [hSne]
  let F : ℝ → ℝ := fun m ↦ x * m - (1 / 2 : ℝ) * m ^ 2
  have hF_cd : ContDiff ℝ 2 F :=
    (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hFd1 : ∀ m, deriv F m = x - m := fun m ↦ by
    have h1 := ((hasDerivAt_id m).const_mul x).sub
      (((hasDerivAt_pow 2 m).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
    exact (h1.congr_deriv (by ring)).deriv
  have hFd2 : ∀ m, deriv (deriv F) m = -1 := fun m ↦ by
    rw [show deriv F = fun z ↦ x - z from funext hFd1]
    exact (((hasDerivAt_const m x).sub (hasDerivAt_id m)).congr_deriv (by ring)).deriv
  have hP := hM'_ito.comp_contDiff hF_cd
  have hW_ito := isItoProcess_det_mul hP hinvS_cd
  have hE_ito := hW_ito.comp_contDiff (Real.contDiff_exp (n := 2))
  have hg_ito := isItoProcess_det_mul hE_ito hA_cd
  have hproc :
      (fun (s : ℝ≥0) ω ↦ A (s : ℝ) * Real.exp (invS (s : ℝ) * F (M' s ω))) =
      (fun (s : ℝ≥0) ω ↦
        kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x) := by
    ext s ω
    have hts_nn : 0 ≤ (s : ℝ) := s.coe_nonneg
    have hts_pos : 0 < ((t₀ + s : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
    have hS0 : 0 < Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := Real.tanh_pos_of_pos hts_pos
    have hs_eq : S_ext (s : ℝ) = Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := by
      rw [hS_eq (s : ℝ) hts_nn, NNReal.coe_add]
    have hM_eq : M' s ω = kalmanBrownianMean hW (t₀ + s) ω := by
      simp only [M', add_comm]
    simp only [A, invS, F, hs_eq, hM_eq, kalmanBrownianPDF_apply, gaussianPDFReal_def,
      Real.coe_toNNReal _ hS0.le, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hS0.ne']
    ring
  have hdrift :
      (fun (s : ℝ≥0) ω ↦
        deriv A (s : ℝ) * Real.exp (invS (s : ℝ) * F (M' s ω)) +
        A (s : ℝ) *
          (deriv Real.exp (invS (s : ℝ) * F (M' s ω)) *
            (deriv invS (s : ℝ) * F (M' s ω) +
              invS (s : ℝ) *
                (deriv F (M' s ω) * (-Real.tanh ((s + t₀ : ℝ≥0) : ℝ) * M' s ω) +
                  1 / 2 * deriv (deriv F) (M' s ω) *
                    Real.tanh ((s + t₀ : ℝ≥0) : ℝ) ^ 2)) +
            1 / 2 * deriv (deriv Real.exp) (invS (s : ℝ) * F (M' s ω)) *
              (invS (s : ℝ) * (deriv F (M' s ω) * Real.tanh ((s + t₀ : ℝ≥0) : ℝ))) ^ 2)) =
      (fun (s : ℝ≥0) ω ↦
        (((x - kalmanBrownianMean hW (t₀ + s) ω) ^ 2 /
            (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ) ^ 2) -
          1 / (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ))) -
          (x - kalmanBrownianMean hW (t₀ + s) ω) * kalmanBrownianMean hW (t₀ + s) ω) *
        kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x) := by
    ext s ω
    have hts_nn : 0 ≤ (s : ℝ) := s.coe_nonneg
    have hts_pos : 0 < ((t₀ + s : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
    have hS0 : 0 < Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := Real.tanh_pos_of_pos hts_pos
    have hAd := (hA_deriv (s : ℝ) hts_nn).deriv
    have hinvSd := (hinvS_deriv (s : ℝ) hts_nn).deriv
    have hExpd : deriv Real.exp = Real.exp := funext fun z ↦ (Real.hasDerivAt_exp z).deriv
    have hS_at : S_ext (s : ℝ) = Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := by
      rw [hS_eq (s : ℝ) hts_nn, NNReal.coe_add]
    have hM_eq : M' s ω = kalmanBrownianMean hW (t₀ + s) ω := by simp only [M', add_comm]
    have hts_coe : ((s + t₀ : ℝ≥0) : ℝ) = ((t₀ + s : ℝ≥0) : ℝ) := by rw [add_comm]
    have hts_sum : (t₀ : ℝ) + (s : ℝ) = ((t₀ + s : ℝ≥0) : ℝ) := (NNReal.coe_add t₀ s).symm
    have hval := congrArg (fun f : ℝ≥0 → Ω → ℝ ↦ f s ω) hproc
    dsimp only [M'] at hval
    rw [hAd, hinvSd, hFd1, hFd2, hExpd, hExpd, hts_coe, hts_sum, hM_eq]
    calc ((1 - Real.tanh ↑(t₀ + s) ^ 2) *
            (-(1 / (2 * Real.tanh ↑(t₀ + s))) + x ^ 2 / (2 * Real.tanh ↑(t₀ + s) ^ 2)) *
            A ↑s) * Real.exp (invS ↑s * F (kalmanBrownianMean hW (t₀ + s) ω)) +
          A ↑s * (Real.exp (invS ↑s * F (kalmanBrownianMean hW (t₀ + s) ω)) *
            (-(1 - Real.tanh ↑(t₀ + s) ^ 2) / Real.tanh ↑(t₀ + s) ^ 2 *
              F (kalmanBrownianMean hW (t₀ + s) ω) +
              invS ↑s * ((x - kalmanBrownianMean hW (t₀ + s) ω) *
                (-Real.tanh ↑(t₀ + s) * kalmanBrownianMean hW (t₀ + s) ω) +
                1 / 2 * -1 * Real.tanh ↑(t₀ + s) ^ 2)) +
            1 / 2 * Real.exp (invS ↑s * F (kalmanBrownianMean hW (t₀ + s) ω)) *
              (invS ↑s * ((x - kalmanBrownianMean hW (t₀ + s) ω) *
                Real.tanh ↑(t₀ + s))) ^ 2)
        = (((1 - Real.tanh ↑(t₀ + s) ^ 2) *
              (-(1 / (2 * Real.tanh ↑(t₀ + s))) + x ^ 2 / (2 * Real.tanh ↑(t₀ + s) ^ 2)) +
            (-(1 - Real.tanh ↑(t₀ + s) ^ 2) / Real.tanh ↑(t₀ + s) ^ 2 *
              F (kalmanBrownianMean hW (t₀ + s) ω) +
              invS ↑s * ((x - kalmanBrownianMean hW (t₀ + s) ω) *
                (-Real.tanh ↑(t₀ + s) * kalmanBrownianMean hW (t₀ + s) ω) +
                1 / 2 * -1 * Real.tanh ↑(t₀ + s) ^ 2)) +
            1 / 2 * (invS ↑s * ((x - kalmanBrownianMean hW (t₀ + s) ω) *
              Real.tanh ↑(t₀ + s))) ^ 2)) *
            (A ↑s * Real.exp (invS ↑s * F (kalmanBrownianMean hW (t₀ + s) ω))) := by ring
      _ = (((x - kalmanBrownianMean hW (t₀ + s) ω) ^ 2 /
              (2 * Real.tanh ↑(t₀ + s) ^ 2) -
            1 / (2 * Real.tanh ↑(t₀ + s))) -
            (x - kalmanBrownianMean hW (t₀ + s) ω) * kalmanBrownianMean hW (t₀ + s) ω) *
          kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ↑(t₀ + s) x := by
        rw [show s + t₀ = t₀ + s from add_comm s t₀] at hval
        rw [hval]
        dsimp only [invS, F]
        rw [hS_at]
        field_simp [hS0.ne']
        ring
  have hvol :
      (fun (s : ℝ≥0) ω ↦ A (s : ℝ) *
        (deriv Real.exp (invS (s : ℝ) * F (M' s ω)) *
          (invS (s : ℝ) * (deriv F (M' s ω) * Real.tanh ((s + t₀ : ℝ≥0) : ℝ))))) =
      (fun (s : ℝ≥0) ω ↦ (x - kalmanBrownianMean hW (t₀ + s) ω) *
        kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x) := by
    ext s ω
    have hts_pos : 0 < ((t₀ + s : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
    have hS0 : 0 < Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := Real.tanh_pos_of_pos hts_pos
    have hExpd : deriv Real.exp = Real.exp := funext fun z ↦ (Real.hasDerivAt_exp z).deriv
    have hS_at : S_ext (s : ℝ) = Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := by
      rw [hS_eq (s : ℝ) s.coe_nonneg, NNReal.coe_add]
    have hM_eq : M' s ω = kalmanBrownianMean hW (t₀ + s) ω := by simp only [M', add_comm]
    have hts_coe : ((s + t₀ : ℝ≥0) : ℝ) = ((t₀ + s : ℝ≥0) : ℝ) := by rw [add_comm]
    have hval := congrArg (fun f : ℝ≥0 → Ω → ℝ ↦ f s ω) hproc
    dsimp only [M'] at hval
    rw [hExpd, hFd1, hts_coe, hM_eq]
    calc A ↑s * (Real.exp (invS ↑s * F (kalmanBrownianMean hW (t₀ + s) ω)) *
          (invS ↑s * ((x - kalmanBrownianMean hW (t₀ + s) ω) * Real.tanh ↑(t₀ + s))))
        = (invS ↑s * Real.tanh ↑(t₀ + s)) * (x - kalmanBrownianMean hW (t₀ + s) ω) *
            (A ↑s * Real.exp (invS ↑s * F (kalmanBrownianMean hW (t₀ + s) ω))) := by ring
      _ = (x - kalmanBrownianMean hW (t₀ + s) ω) *
            kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ↑(t₀ + s) x := by
        rw [show s + t₀ = t₀ + s from add_comm s t₀] at hval
        rw [hval]
        dsimp only [invS]
        rw [hS_at]
        field_simp [hS0.ne']
  rwa [hproc, hdrift, hvol] at hg_ito

private lemma deriv_deriv_const_mul_gaussianPDFReal (c m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    deriv (deriv (fun y ↦ c * gaussianPDFReal m v y)) x =
      c * (((x - m) ^ 2 / (v : ℝ) ^ 2 - 1 / (v : ℝ)) * gaussianPDFReal m v x) := by
  have hd1 : deriv (fun y ↦ c * gaussianPDFReal m v y) =
      fun y ↦ c * (-((y - m) / (v : ℝ)) * gaussianPDFReal m v y) := by
    ext y
    have hy := (TauCeti.Probability.hasDerivAt_gaussianPDFReal m v y).const_mul c
    exact (hy.congr_deriv (by ring)).deriv
  rw [hd1]
  have hlin : HasDerivAt (fun y ↦ -((y - m) / (v : ℝ))) (-(1 / (v : ℝ))) x :=
    (((hasDerivAt_id x).sub_const m).div_const (v : ℝ)).neg
  have hp : HasDerivAt (gaussianPDFReal m v)
      (-((x - m) / (v : ℝ)) * gaussianPDFReal m v x) x := by
    simpa only [neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal m v x
  have hprod := (hlin.mul hp).const_mul c
  refine hprod.congr_deriv ?_ |>.deriv
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  field_simp [hv_ne]
  ring

/-- **Kalman–Bucy Zakai SPDE theorem (Eq. (47))**: on shifted time `s ↦ t₀ + s` (`0 < t₀`),
`kalmanZakaiDensity hW t₀` solves the exact free (`f = 0`, `ω = σ = 1`, `μZ = 0`) Itô Zakai
SPDE `dψ(s, x) = (1/2) ∂_{xx} ψ(s, x) ds + x ψ(s, x) dB_s`. -/
theorem isScalarZakaiSolution_kalmanZakaiDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    IsScalarZakaiSolution (shiftedFiltration ℱ t₀)
      (shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))) P
      (fun _ _ ↦ 0) 1 1 0 (kalmanZakaiDensity hW t₀) := by
  intro x
  have hZ_shift :
      IsItoProcess (shiftedFiltration ℱ t₀)
        (shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))) P
        (fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω) 0
        (fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω *
          kalmanBrownianMean hW (t₀ + s) ω) := by
    have hZs := isItoProcess_shift (isItoProcess_stochasticExp_kalmanBrownianMean hW hc) t₀
    convert hZs using 2 <;> simp only [add_comm]
  have hPDF := isItoProcess_kalmanBrownianPDF hW hc ht₀ x
  have hprod := isItoProcess_mul hZ_shift hPDF
  have hproc :
      (fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω) *
        (fun s ω ↦ kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω)
          ((t₀ + s : ℝ≥0) : ℝ) x) =
      (fun s ω ↦ kalmanZakaiDensity hW t₀ s x ω) := rfl
  have hdrift :
      ((fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω) *
          (fun s ω ↦ (((x - kalmanBrownianMean hW (t₀ + s) ω) ^ 2 /
                (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ) ^ 2) -
              1 / (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ))) -
              (x - kalmanBrownianMean hW (t₀ + s) ω) * kalmanBrownianMean hW (t₀ + s) ω) *
            kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x) +
        (fun s ω ↦ kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω)
          ((t₀ + s : ℝ≥0) : ℝ) x) * 0 +
        (fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω *
            kalmanBrownianMean hW (t₀ + s) ω) *
          (fun s ω ↦ (x - kalmanBrownianMean hW (t₀ + s) ω) *
            kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x)) =
      (fun s ω ↦ zakaiLinearOp (fun _ ↦ 0) (fun y ↦ kalmanZakaiDensity hW t₀ s y ω) x +
        (1 * x / 1 ^ 2) * (0 : ℝ≥0 → Ω → ℝ) s ω * kalmanZakaiDensity hW t₀ s x ω) := by
    ext s ω
    have hts_pos : 0 < ((t₀ + s : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
    have hS0 : 0 < Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := Real.tanh_pos_of_pos hts_pos
    have hd2 := deriv_deriv_const_mul_gaussianPDFReal
      (hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω)
      (kalmanBrownianMean hW (t₀ + s) ω) (tanh_toNNReal_ne_zero hts_pos) x
    simp only [zakaiLinearOp_apply, zero_mul, deriv_const', neg_zero, zero_add,
      Pi.zero_apply, mul_zero, add_zero, kalmanZakaiDensity_def, kalmanBrownianPDF_apply]
    rw [hd2, Real.coe_toNNReal _ hS0.le]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hvol :
      ((fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω) *
          (fun s ω ↦ (x - kalmanBrownianMean hW (t₀ + s) ω) *
            kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x) +
        (fun s ω ↦ kalmanBrownianPDF (kalmanBrownianMean hW (t₀ + s) ω)
          ((t₀ + s : ℝ≥0) : ℝ) x) *
          (fun s ω ↦ hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω *
            kalmanBrownianMean hW (t₀ + s) ω)) =
      (fun s ω ↦ (1 * x / 1) * kalmanZakaiDensity hW t₀ s x ω) := by
    ext s ω
    simp only [Pi.add_apply, Pi.mul_apply, kalmanZakaiDensity_def]
    ring
  rwa [hproc, hdrift, hvol] at hprod

end KalmanBucyFilter

/-! ### 2. Explicit Finite-Dimensional Skew-Normal Filter (Eq. (48)) -/

section SkewNormalFilter

/-- Unnormalized skew-normal Zakai density $\hat{\psi}_\pm(s, x) = h^\pm(t_0 + s, x) \psi(s, x)$
(Eq. (48)) obtained via Proposition 4 (Eq. (44)). -/
@[expose] def skewFilterUnnormPDF {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (sgn T : ℝ) (t₀ s : ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  timeVarDoobH sgn T ((t₀ + s : ℝ≥0) : ℝ) x * kalmanZakaiDensity hW t₀ s x ω

/-- Definitional formula for `skewFilterUnnormPDF`. -/
theorem skewFilterUnnormPDF_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (sgn T : ℝ) (t₀ s : ℝ≥0) (x : ℝ) (ω : Ω) :
    skewFilterUnnormPDF hW sgn T t₀ s x ω =
      timeVarDoobH sgn T ((t₀ + s : ℝ≥0) : ℝ) x * kalmanZakaiDensity hW t₀ s x ω :=
  rfl

/-- Strict positivity of `skewFilterUnnormPDF` when `0 < t₀`. -/
theorem skewFilterUnnormPDF_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (sgn T : ℝ) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (s : ℝ≥0) (x : ℝ) (ω : Ω) :
    0 < skewFilterUnnormPDF hW sgn T t₀ s x ω :=
  mul_pos (timeVarDoobH_pos _ _ _ _) (kalmanZakaiDensity_pos hW ht₀ s x ω)

private lemma contDiff_kalmanZakaiDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {t₀ : ℝ≥0} (ht₀ : 0 < t₀)
    (s : ℝ≥0) (ω : Ω) :
    ContDiff ℝ 2 (fun y ↦ kalmanZakaiDensity hW t₀ s y ω) := by
  have hts_pos : 0 < ((t₀ + s : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
  have hS0 : 0 < Real.tanh ((t₀ + s : ℝ≥0) : ℝ) := Real.tanh_pos_of_pos hts_pos
  have heq : (fun y ↦ kalmanZakaiDensity hW t₀ s y ω) =
      fun y ↦ (hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω *
        (Real.sqrt (2 * Real.pi * Real.tanh ((t₀ + s : ℝ≥0) : ℝ)))⁻¹) *
        Real.exp (-(y - kalmanBrownianMean hW (t₀ + s) ω) ^ 2 /
          (2 * Real.tanh ((t₀ + s : ℝ≥0) : ℝ))) := by
    ext y
    simp only [kalmanZakaiDensity_def, kalmanBrownianPDF_apply, gaussianPDFReal_def,
      Real.coe_toNNReal _ hS0.le]
    ring
  rw [heq]
  exact contDiff_const.mul
    ((((contDiff_id.sub contDiff_const).pow 2).neg.div_const _).exp)

private lemma contDiffOn_timeVarDoobH_time {sgn T : ℝ} (x : ℝ) :
    ContDiffOn ℝ 1 (fun u ↦ timeVarDoobH sgn T u x) (Iio T) := by
  have hsub : ContDiffOn ℝ 1 (fun u : ℝ ↦ T - u) (Iio T) :=
    (contDiff_const.sub contDiff_id).contDiffOn
  have hne : ∀ u ∈ Iio T, T - u ≠ 0 := fun u hu ↦ (sub_pos.mpr hu).ne'
  have hsqrt : ContDiffOn ℝ 1 (fun u ↦ Real.sqrt (T - u)) (Iio T) := hsub.sqrt hne
  have hsqrt_ne : ∀ u ∈ Iio T, Real.sqrt (T - u) ≠ 0 := fun u hu ↦
    (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne'
  have hsk : ContDiffOn ℝ 1 (fun u ↦ timeVarSkewness T u) (Iio T) :=
    (contDiffOn_const (c := (1 : ℝ))).div hsqrt hsqrt_ne
  exact (contDiff_stdGaussianCDF.comp_contDiffOn
    ((contDiffOn_const.mul hsk).mul contDiffOn_const)).congr fun u _ ↦ rfl

private lemma contDiff_timeVarDoobH_space (sgn T u : ℝ) :
    ContDiff ℝ 2 (fun y ↦ timeVarDoobH sgn T u y) :=
  (contDiff_stdGaussianCDF.comp (contDiff_const.mul contDiff_id))

/-- **Explicit Skew-Normal Zakai SPDE (Eq. (48) + Proposition 4, Eq. (44))**:
for `0 < t₀` and `(t₀ : ℝ) + (T₁ : ℝ) < T`, stopping `skewFilterUnnormPDF` at `T₁` yields an
exact solution to the modified Itô Zakai SPDE with Doob-transformed drift
`timeVarDrift sgn T ((t₀ : ℝ) + s) y`. -/
theorem isItoProcess_skewFilterUnnormPDF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {t₀ T₁ : ℝ≥0} (ht₀ : 0 < t₀)
    (hT₁ : (t₀ : ℝ) + (T₁ : ℝ) < T) (x : ℝ) :
    IsItoProcess (shiftedFiltration ℱ t₀)
      (shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0))) P
      (stoppedProcess (fun s ω ↦ skewFilterUnnormPDF hW sgn T t₀ s x ω)
        (fun _ ↦ (T₁ : WithTop ℝ≥0)))
      (fun s ω ↦ if s ≤ T₁ then
          zakaiLinearOp (fun y ↦ timeVarDrift sgn T ((t₀ : ℝ) + (s : ℝ)) y)
            (fun y ↦ skewFilterUnnormPDF hW sgn T t₀ s y ω) x
        else 0)
      (fun s ω ↦ if s ≤ T₁ then x * skewFilterUnnormPDF hW sgn T t₀ s x ω else 0) := by
  let H : ℝ → ℝ → ℝ := fun u y ↦ timeVarDoobH sgn T ((t₀ : ℝ) + u) y
  have hT₁_lt : (T₁ : ℝ) < T - (t₀ : ℝ) := by linarith
  have hHt : ∀ y : ℝ, ContDiffOn ℝ 1 (fun u ↦ H u y) (Iio (T - (t₀ : ℝ))) := fun y ↦ by
    refine (contDiffOn_timeVarDoobH_time y).comp (contDiff_const.add contDiff_id).contDiffOn ?_
    intro u hu
    change (t₀ : ℝ) + u < T
    linarith [mem_Iio.mp hu]
  have hHx : ∀ u : ℝ, u < T - (t₀ : ℝ) → ContDiff ℝ 2 (fun y ↦ H u y) := fun u _ ↦
    contDiff_timeVarDoobH_space sgn T ((t₀ : ℝ) + u)
  have hH_pos : ∀ u y : ℝ, u < T - (t₀ : ℝ) → 0 < H u y := fun _ _ _ ↦
    timeVarDoobH_pos _ _ _ _
  have hH_bhe : ∀ u y : ℝ, u < T - (t₀ : ℝ) →
      backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1) H u y = 0 := by
    intro u y hu
    have hdt : deriv (fun v ↦ H v y) u =
        deriv (fun v ↦ timeVarDoobH sgn T v y) ((t₀ : ℝ) + u) := by
      have hdiff : DifferentiableAt ℝ (fun v ↦ timeVarDoobH sgn T v y) ((t₀ : ℝ) + u) :=
        ((contDiffOn_timeVarDoobH_time y).differentiableOn (by decide)).differentiableAt
          (Iio_mem_nhds (by linarith : (t₀ : ℝ) + u < T))
      have hadd : HasDerivAt (fun v : ℝ ↦ (t₀ : ℝ) + v) 1 u := by
        simpa using (hasDerivAt_id u).const_add (t₀ : ℝ)
      exact ((hdiff.hasDerivAt.comp u hadd).congr_deriv (mul_one _)).deriv
    have hb := timeVarDoobH_backwardHeat hsgn (by linarith : (t₀ : ℝ) + u < T) y
    simpa only [backwardDiffusionOp_apply, zero_mul, add_zero, mul_one, hdt] using hb
  have hcmz := zakai_intertwining_cmz_stopped hT₁_lt
    (isScalarZakaiSolution_kalmanZakaiDensity hW hc ht₀)
    (fun s ω _ ↦ contDiff_kalmanZakaiDensity hW ht₀ s ω)
    hHt hHx hH_pos hH_bhe x
  have hproc :
      stoppedProcess (fun (s : ℝ≥0) ω ↦ H (s : ℝ) x * kalmanZakaiDensity hW t₀ s x ω)
        (fun _ ↦ (T₁ : WithTop ℝ≥0)) =
      stoppedProcess (fun (s : ℝ≥0) ω ↦ skewFilterUnnormPDF hW sgn T t₀ s x ω)
        (fun _ ↦ (T₁ : WithTop ℝ≥0)) := by
    ext s ω
    simp only [stoppedProcess, H, skewFilterUnnormPDF_def, NNReal.coe_add]
  have hdrift :
      (fun (s : ℝ≥0) ω ↦ if s ≤ T₁ then
          zakaiLinearOp (fun y ↦ deriv (fun z ↦ Real.log (H (s : ℝ) z)) y)
            (fun y ↦ H (s : ℝ) y * kalmanZakaiDensity hW t₀ s y ω) x +
          (1 * x / 1 ^ 2) * (0 : ℝ≥0 → Ω → ℝ) s ω *
            (H (s : ℝ) x * kalmanZakaiDensity hW t₀ s x ω)
        else 0) =
      (fun (s : ℝ≥0) ω ↦ if s ≤ T₁ then
          zakaiLinearOp (fun y ↦ timeVarDrift sgn T ((t₀ : ℝ) + (s : ℝ)) y)
            (fun y ↦ skewFilterUnnormPDF hW sgn T t₀ s y ω) x
        else 0) := by
    ext s ω
    split_ifs with hs
    · simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
      have hlog : (fun y ↦ deriv (fun z ↦ Real.log (H (s : ℝ) z)) y) =
          fun y ↦ timeVarDrift sgn T ((t₀ : ℝ) + (s : ℝ)) y := by
        ext y; exact deriv_log_timeVarDoobH sgn T ((t₀ : ℝ) + (s : ℝ)) y
      have hfun : (fun y ↦ H (s : ℝ) y * kalmanZakaiDensity hW t₀ s y ω) =
          fun y ↦ skewFilterUnnormPDF hW sgn T t₀ s y ω := by
        ext y; simp only [H, skewFilterUnnormPDF_def, NNReal.coe_add]
      rw [hlog, hfun]
    · rfl
  have hvol :
      (fun (s : ℝ≥0) ω ↦ if s ≤ T₁ then
          (1 * x / 1) * (H (s : ℝ) x * kalmanZakaiDensity hW t₀ s x ω) else 0) =
      (fun (s : ℝ≥0) ω ↦ if s ≤ T₁ then x * skewFilterUnnormPDF hW sgn T t₀ s x ω else 0) := by
    ext s ω
    split_ifs <;> simp [H, skewFilterUnnormPDF_def, NNReal.coe_add]
  rwa [hproc, hdrift, hvol] at hcmz

/-- Repaired normalized skew-normal posterior density (Eq. (48), removing the
extraneous $\sqrt{\tanh t}$ factor in the denominator CDF). -/
@[expose] def skewFilterPostPDF (sgn T m t x : ℝ) : ℝ :=
  kalmanBrownianPDF m t x *
    (stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
      stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t))))

/-- Definitional formula for `skewFilterPostPDF`. -/
theorem skewFilterPostPDF_def (sgn T m t : ℝ) :
    skewFilterPostPDF sgn T m t = fun x ↦ kalmanBrownianPDF m t x *
      (stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
        stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))) :=
  rfl

/-- Pointwise evaluation of `skewFilterPostPDF`. -/
@[grind =]
theorem skewFilterPostPDF_apply (sgn T m t x : ℝ) :
    skewFilterPostPDF sgn T m t x = kalmanBrownianPDF m t x *
      (stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
        stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))) :=
  rfl

/-- Nonnegativity of `skewFilterPostPDF`. -/
theorem skewFilterPostPDF_nonneg (sgn T m t x : ℝ) : 0 ≤ skewFilterPostPDF sgn T m t x :=
  mul_nonneg (kalmanBrownianPDF_nonneg _ _ _)
    (div_nonneg (stdGaussianCDF_nonneg _) (stdGaussianCDF_nonneg _))

/-- Strict positivity of `skewFilterPostPDF` when `0 < t`. -/
theorem skewFilterPostPDF_pos (sgn T m : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < skewFilterPostPDF sgn T m t x :=
  mul_pos (kalmanBrownianPDF_pos m ht x)
    (div_pos (stdGaussianCDF_pos _) (stdGaussianCDF_pos _))

/-- **Exact Extended Skew-Normal Identification (Eq. (48))**: for `0 < t < T` and
`sgn = 1 ∨ sgn = -1`, `skewFilterPostPDF sgn T m t x` equals the canonical Azzalini extended
skew-normal density `extendedSkewNormalPDF m √(tanh t) (sgn √(tanh t / (T - t))) (sgn m / √(tanh t +
  T - t)) x`. -/
theorem skewFilterPostPDF_eq_extendedSkewNormalPDF {sgn T m t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (x : ℝ) :
    skewFilterPostPDF sgn T m t x =
      extendedSkewNormalPDF m (Real.sqrt (Real.tanh t))
        (sgn * Real.sqrt (Real.tanh t / (T - t)))
        (sgn * m / Real.sqrt (Real.tanh t + (T - t))) x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hS : 0 < Real.tanh t := Real.tanh_pos_of_pos ht0
  have hR : 0 < T - t := sub_pos.mpr htT
  have hSR : 0 < Real.tanh t + (T - t) := add_pos hS hR
  have hω : 0 < Real.sqrt (Real.tanh t) := Real.sqrt_pos.mpr hS
  rw [skewFilterPostPDF_apply, extendedSkewNormalPDF_of_pos hω, kalmanBrownianPDF_apply,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
    Real.coe_toNNReal _ hS.le, ← stdGaussianPDF_def]
  have h1α : 1 + (sgn * Real.sqrt (Real.tanh t / (T - t))) ^ 2 =
      (Real.tanh t + (T - t)) / (T - t) := by
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (div_nonneg hS.le hR.le)]
    field_simp [hR.ne']
    ring
  have harg : sgn * Real.sqrt (Real.tanh t / (T - t)) * ((x - m) / Real.sqrt (Real.tanh t)) +
      (sgn * m / Real.sqrt (Real.tanh t + (T - t))) *
        Real.sqrt (1 + (sgn * Real.sqrt (Real.tanh t / (T - t))) ^ 2) =
      sgn * x / Real.sqrt (T - t) := by
    rw [h1α, Real.sqrt_div hSR.le, Real.sqrt_div hS.le]
    field_simp [hω.ne', (Real.sqrt_pos.mpr hR).ne', (Real.sqrt_pos.mpr hSR).ne']
    ring
  rw [harg]
  ring

/-- Normalization of `skewFilterPostPDF` (`∫ x, skewFilterPostPDF sgn T m t x = 1`) for
`0 < t < T`. -/
theorem integral_skewFilterPostPDF_eq_one {sgn T m t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) :
    ∫ x : ℝ, skewFilterPostPDF sgn T m t x = 1 := by
  rw [show skewFilterPostPDF sgn T m t = extendedSkewNormalPDF m (Real.sqrt (Real.tanh t))
      (sgn * Real.sqrt (Real.tanh t / (T - t)))
      (sgn * m / Real.sqrt (Real.tanh t + (T - t))) from
    funext (skewFilterPostPDF_eq_extendedSkewNormalPDF hsgn ht0 htT)]
  exact integral_extendedSkewNormalPDF_eq_one (Real.sqrt_pos.mpr (Real.tanh_pos_of_pos ht0))

private lemma timeVarDoobH_mul_kalmanBrownianPDF_eq (sgn T m t x : ℝ) :
    timeVarDoobH sgn T t x * kalmanBrownianPDF m t x =
      stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t))) *
        skewFilterPostPDF sgn T m t x := by
  have hc0 := (stdGaussianCDF_pos (sgn * m / Real.sqrt (Real.tanh t + (T - t)))).ne'
  rw [skewFilterPostPDF_apply, timeVarDoobH_def, timeVarSkewness_def]
  have heq : sgn * (1 / Real.sqrt (T - t)) * x = sgn * x / Real.sqrt (T - t) := by ring
  rw [heq]
  field_simp [hc0]

/-- **Kallianpur–Striebel Normalization (Eqs. (40), (48))**:
normalizing `Z_val * timeVarDoobH sgn T t x * kalmanBrownianPDF m t x` by its `x`-integral
produces `skewFilterPostPDF sgn T m t x`. -/
theorem skewFilterUnnormPDF_normalized_eq {Z_val sgn T m t : ℝ} (hZ : Z_val ≠ 0)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht0 : 0 < t) (htT : t < T) (x : ℝ) :
    (Z_val * timeVarDoobH sgn T t x * kalmanBrownianPDF m t x) /
        ∫ y : ℝ, Z_val * timeVarDoobH sgn T t y * kalmanBrownianPDF m t y =
      skewFilterPostPDF sgn T m t x := by
  let c : ℝ := stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))
  have hc0 : c ≠ 0 := (stdGaussianCDF_pos _).ne'
  have hfun : (fun y ↦ Z_val * timeVarDoobH sgn T t y * kalmanBrownianPDF m t y) =
      fun y ↦ (Z_val * c) * skewFilterPostPDF sgn T m t y := by
    ext y
    rw [mul_assoc, timeVarDoobH_mul_kalmanBrownianPDF_eq, ← mul_assoc]
  rw [hfun, integral_const_mul, integral_skewFilterPostPDF_eq_one hsgn ht0 htT, mul_one,
    mul_assoc, timeVarDoobH_mul_kalmanBrownianPDF_eq]
  field_simp [hZ, hc0]
  ring

/-- Process-level Kallianpur–Striebel normalization for `skewFilterUnnormPDF`. -/
theorem skewFilterUnnormPDF_div_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {t₀ s : ℝ≥0} (ht₀ : 0 < t₀) (hts : ((t₀ + s : ℝ≥0) : ℝ) < T) (x : ℝ) (ω : Ω) :
    skewFilterUnnormPDF hW sgn T t₀ s x ω /
        ∫ y : ℝ, skewFilterUnnormPDF hW sgn T t₀ s y ω =
      skewFilterPostPDF sgn T (kalmanBrownianMean hW (t₀ + s) ω) ((t₀ + s : ℝ≥0) : ℝ) x := by
  have hts_pos : 0 < ((t₀ + s : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (lt_of_lt_of_le ht₀ le_self_add)
  have hZ : hW.stochasticExp (kalmanBrownianMean hW) (t₀ + s) ω ≠ 0 :=
    (hW.stochasticExp_pos _ _ _).ne'
  have h := skewFilterUnnormPDF_normalized_eq hZ hsgn hts_pos hts x
    (m := kalmanBrownianMean hW (t₀ + s) ω)
  simpa only [skewFilterUnnormPDF_def, kalmanZakaiDensity_def, mul_assoc, mul_left_comm] using h

private lemma continuous_skewFilterPostPDF (sgn T m t : ℝ) :
    Continuous (skewFilterPostPDF sgn T m t) := by
  have hg : Continuous (gaussianPDFReal m (Real.tanh t).toNNReal) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal m (Real.tanh t).toNNReal x).continuousAt
  have hc : Continuous fun x : ℝ ↦
      stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
        stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t))) :=
    (continuous_stdGaussianCDF.comp ((continuous_const.mul continuous_id).div_const _)).div_const _
  exact hg.mul hc

private lemma integrable_pow_mul_skewFilterPostPDF (sgn T m : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * skewFilterPostPDF sgn T m t x) volume := by
  have hv_ne := tanh_toNNReal_ne_zero ht
  have hk_gauss : Integrable (fun x : ℝ ↦ kalmanBrownianPDF m t x * x ^ k) volume := by
    have hk := TauCeti.integrable_pow_gaussianReal m (Real.tanh t).toNNReal k
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne] at hk
    simpa [smul_eq_mul, kalmanBrownianPDF_apply] using hk
  let c : ℝ := (stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t))))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (stdGaussianCDF_pos _)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k * skewFilterPostPDF sgn T m t x) volume :=
    ((continuous_pow k).mul (continuous_skewFilterPostPDF sgn T m t)).aestronglyMeasurable
  refine (hk_gauss.abs.const_mul c).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hp_nn : 0 ≤ kalmanBrownianPDF m t x := kalmanBrownianPDF_nonneg m t x
  have hcdf_le : stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
      stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t))) ≤ c := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left hc_pos.le (stdGaussianCDF_lt_one _).le
  have hbound : ‖x ^ k * skewFilterPostPDF sgn T m t x‖ ≤
    c * (kalmanBrownianPDF m t x * |x ^ k|) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (skewFilterPostPDF_nonneg sgn T m t x),
      skewFilterPostPDF_apply]
    calc |x ^ k| * (kalmanBrownianPDF m t x *
            (stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
              stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))))
        ≤ |x ^ k| * (kalmanBrownianPDF m t x * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcdf_le hp_nn) (abs_nonneg _)
      _ = c * (kalmanBrownianPDF m t x * |x ^ k|) := by ring
  refine hbound.trans_eq ?_
  rw [abs_mul, abs_of_nonneg hp_nn]

/-- **Mean-square optimality of the skew-normal posterior mean (Eq. (38))**:
for `0 < t < T` and `sgn = 1 ∨ sgn = -1`, the posterior mean
`m_post := ∫ x, x * skewFilterPostPDF sgn T m t x` satisfies the exact bias-variance decomposition
and uniquely minimizes `∫ x, (x - c)^2 * skewFilterPostPDF sgn T m t x` over `c : ℝ`. -/
theorem skewFilterPostPDF_mse_optimal {sgn T m t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (c : ℝ) :
    let m_post : ℝ := ∫ x : ℝ, x * skewFilterPostPDF sgn T m t x
    (∫ x : ℝ, (x - c) ^ 2 * skewFilterPostPDF sgn T m t x =
      (∫ x : ℝ, (x - m_post) ^ 2 * skewFilterPostPDF sgn T m t x) + (m_post - c) ^ 2) ∧
    (∫ x : ℝ, (x - m_post) ^ 2 * skewFilterPostPDF sgn T m t x ≤
      ∫ x : ℝ, (x - c) ^ 2 * skewFilterPostPDF sgn T m t x) ∧
    (∫ x : ℝ, (x - c) ^ 2 * skewFilterPostPDF sgn T m t x =
      ∫ x : ℝ, (x - m_post) ^ 2 * skewFilterPostPDF sgn T m t x ↔ c = m_post) := by
  intro m_post
  have h0 : Integrable (skewFilterPostPDF sgn T m t) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_skewFilterPostPDF sgn T m ht0 0
  have h1 : Integrable (fun x : ℝ ↦ x * skewFilterPostPDF sgn T m t x) volume := by
    simpa only [pow_one] using integrable_pow_mul_skewFilterPostPDF sgn T m ht0 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * skewFilterPostPDF sgn T m t x) volume :=
    integrable_pow_mul_skewFilterPostPDF sgn T m ht0 2
  have hp_one : ∫ x : ℝ, skewFilterPostPDF sgn T m t x = 1 :=
    integral_skewFilterPostPDF_eq_one hsgn ht0 htT
  have hquad : ∀ a : ℝ,
      ∫ x : ℝ, (x - a) ^ 2 * skewFilterPostPDF sgn T m t x =
        (∫ x : ℝ, x ^ 2 * skewFilterPostPDF sgn T m t x) - 2 * a * m_post + a ^ 2 := by
    intro a
    have h21 : Integrable (fun x : ℝ ↦ x ^ 2 * skewFilterPostPDF sgn T m t x -
        (2 * a) * (x * skewFilterPostPDF sgn T m t x)) volume :=
      h2.sub (h1.const_mul (2 * a))
    have hf : (fun x : ℝ ↦ (x - a) ^ 2 * skewFilterPostPDF sgn T m t x) =
        fun x ↦ (x ^ 2 * skewFilterPostPDF sgn T m t x -
          (2 * a) * (x * skewFilterPostPDF sgn T m t x)) +
          a ^ 2 * skewFilterPostPDF sgn T m t x := by
      ext x; ring
    rw [hf, integral_add h21 (h0.const_mul (a ^ 2)), integral_sub h2 (h1.const_mul (2 * a)),
      integral_const_mul, integral_const_mul, hp_one, mul_one]
  have hdecomp : ∫ x : ℝ, (x - c) ^ 2 * skewFilterPostPDF sgn T m t x =
      (∫ x : ℝ, (x - m_post) ^ 2 * skewFilterPostPDF sgn T m t x) + (m_post - c) ^ 2 := by
    rw [hquad c, hquad m_post]
    ring
  refine ⟨hdecomp, ?_, ?_⟩
  · linarith [sq_nonneg (m_post - c)]
  · rw [hdecomp, add_eq_left, sq_eq_zero_iff, sub_eq_zero]
    exact eq_comm

/-- Integrability of `g * skewFilterPostPDF sgn T m t` for any bounded continuous `g`. -/
theorem integrable_mul_skewFilterPostPDF_of_bdd (sgn T m : ℝ) {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    Integrable (fun x : ℝ ↦ g x * skewFilterPostPDF sgn T m t x) volume := by
  obtain ⟨B, hB⟩ := hg_bdd
  have h0 : Integrable (skewFilterPostPDF sgn T m t) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_skewFilterPostPDF sgn T m ht 0
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ g x * skewFilterPostPDF sgn T m t x) volume :=
    (hg_cont.mul (continuous_skewFilterPostPDF sgn T m t)).aestronglyMeasurable
  refine (h0.const_mul (max B 0)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hp_nn : 0 ≤ skewFilterPostPDF sgn T m t x := skewFilterPostPDF_nonneg sgn T m t x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
  exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) hp_nn

/-- Integrability of `g * timeVarDoobH sgn T t` under `gaussianReal m (Real.tanh t).toNNReal` for
any bounded continuous `g`. -/
theorem integrable_mul_timeVarDoobH_gaussianReal_of_bdd (sgn T m : ℝ) {t : ℝ} (ht : 0 < t)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    Integrable (fun x : ℝ ↦ g x * timeVarDoobH sgn T t x)
      (gaussianReal m (Real.tanh t).toNNReal) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (tanh_toNNReal_ne_zero ht)]
  let c : ℝ := stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))
  have heq : (fun x : ℝ ↦ gaussianPDFReal m (Real.tanh t).toNNReal x •
      (g x * timeVarDoobH sgn T t x)) =
      fun x ↦ c * (g x * skewFilterPostPDF sgn T m t x) := by
    ext x
    rw [smul_eq_mul, ← kalmanBrownianPDF_apply]
    calc kalmanBrownianPDF m t x * (g x * timeVarDoobH sgn T t x)
        = g x * (timeVarDoobH sgn T t x * kalmanBrownianPDF m t x) := by ring
      _ = g x * (c * skewFilterPostPDF sgn T m t x) := by
          rw [timeVarDoobH_mul_kalmanBrownianPDF_eq]
      _ = c * (g x * skewFilterPostPDF sgn T m t x) := by ring
  rw [heq]
  exact (integrable_mul_skewFilterPostPDF_of_bdd sgn T m ht hg_cont hg_bdd).const_mul c

/-- **Bayesian exponential/Doob tilting (Eq. (48))**: reweighting the Gaussian
Kalman–Bucy posterior by `timeVarDoobH sgn T t x` yields the skew-normal posterior expectation
`∫ x, g x * skewFilterPostPDF sgn T m t x` for any test function `g : ℝ → ℝ`. -/
theorem skewFilter_bayes_tilt {sgn T m t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ht0 : 0 < t)
    (htT : t < T) (g : ℝ → ℝ) :
    (∫ x : ℝ, g x * timeVarDoobH sgn T t x ∂gaussianReal m (Real.tanh t).toNNReal) /
        (∫ x : ℝ, timeVarDoobH sgn T t x ∂gaussianReal m (Real.tanh t).toNNReal) =
      ∫ x : ℝ, g x * skewFilterPostPDF sgn T m t x := by
  have hv_ne := tanh_toNNReal_ne_zero ht0
  let c : ℝ := stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))
  have hc0 : c ≠ 0 := (stdGaussianCDF_pos _).ne'
  rw [integral_gaussianReal_eq_integral_smul hv_ne, integral_gaussianReal_eq_integral_smul hv_ne]
  have hnum : (fun x : ℝ ↦ gaussianPDFReal m (Real.tanh t).toNNReal x •
      (g x * timeVarDoobH sgn T t x)) =
      fun x ↦ c * (g x * skewFilterPostPDF sgn T m t x) := by
    ext x
    rw [smul_eq_mul, ← kalmanBrownianPDF_apply]
    calc kalmanBrownianPDF m t x * (g x * timeVarDoobH sgn T t x)
        = g x * (timeVarDoobH sgn T t x * kalmanBrownianPDF m t x) := by ring
      _ = g x * (c * skewFilterPostPDF sgn T m t x) := by
          rw [timeVarDoobH_mul_kalmanBrownianPDF_eq]
      _ = c * (g x * skewFilterPostPDF sgn T m t x) := by ring
  have hden : (fun x : ℝ ↦ gaussianPDFReal m (Real.tanh t).toNNReal x • timeVarDoobH sgn T t x) =
      fun x ↦ c * skewFilterPostPDF sgn T m t x := by
    ext x
    rw [smul_eq_mul, ← kalmanBrownianPDF_apply, mul_comm, timeVarDoobH_mul_kalmanBrownianPDF_eq]
  rw [hnum, hden, integral_const_mul, integral_const_mul,
    integral_skewFilterPostPDF_eq_one hsgn ht0 htT, mul_one]
  field_simp [hc0]

end SkewNormalFilter

/-! ### 3. Verified v4 Section 5 Counterexamples and Wiener-Space Non-Vacuity Witness -/

section CounterexamplesAndWitness

/-- Literal v4 Eq. (48) formula (line 851 of `skn_new_version_final.tex`), which
contains an extraneous `√(tanh t)` factor multiplying `m` in the denominator CDF. -/
@[expose] def literalFilterexPDF (sgn T m t x : ℝ) : ℝ :=
  kalmanBrownianPDF m t x *
    (stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
      stdGaussianCDF (sgn * m * Real.sqrt (Real.tanh t) / Real.sqrt (Real.tanh t + (T - t))))

/-- Definitional formula for `literalFilterexPDF`. -/
theorem literalFilterexPDF_def (sgn T m t x : ℝ) :
    literalFilterexPDF sgn T m t x = kalmanBrownianPDF m t x *
      (stdGaussianCDF (sgn * x / Real.sqrt (T - t)) /
        stdGaussianCDF (sgn * m * Real.sqrt (Real.tanh t) /
          Real.sqrt (Real.tanh t + (T - t)))) :=
  rfl

/-- **Verified counterexample to v4 Eq. (48) (line 851)**: for EVERY `0 < t < T`,
every `m ≠ 0`, and `sgn = 1 ∨ sgn = -1`, the literal Eq. (48) expression fails to
integrate to `1` because `0 < Real.tanh t < 1` forces `√(tanh t) < 1`. -/
theorem integral_literalFilterexPDF_ne_one {sgn T m t : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ht0 : 0 < t) (htT : t < T) (hm : m ≠ 0) :
    ∫ x : ℝ, literalFilterexPDF sgn T m t x ≠ 1 := by
  let a : ℝ := stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t)))
  let b : ℝ := stdGaussianCDF (sgn * m * Real.sqrt (Real.tanh t) /
    Real.sqrt (Real.tanh t + (T - t)))
  have ha0 : a ≠ 0 := (stdGaussianCDF_pos _).ne'
  have hb0 : b ≠ 0 := (stdGaussianCDF_pos _).ne'
  have hfun : literalFilterexPDF sgn T m t = fun x ↦ (a / b) * skewFilterPostPDF sgn T m t x := by
    ext x
    simp only [literalFilterexPDF_def, skewFilterPostPDF_apply]
    dsimp only [a, b]
    have ha' : stdGaussianCDF (sgn * m / Real.sqrt (Real.tanh t + (T - t))) ≠ 0 := ha0
    have hb' : stdGaussianCDF (sgn * m * Real.sqrt (Real.tanh t) /
        Real.sqrt (Real.tanh t + (T - t))) ≠ 0 := hb0
    field_simp [ha', hb']
  rw [hfun, integral_const_mul, integral_skewFilterPostPDF_eq_one hsgn ht0 htT, mul_one]
  intro hdiv
  have hab : a = b := by
    have h1 := congrArg (· * b) hdiv
    rwa [div_mul_cancel₀ _ hb0, one_mul] at h1
  have harg_eq := strictMono_stdGaussianCDF.injective hab
  have hSR : 0 < Real.sqrt (Real.tanh t + (T - t)) :=
    Real.sqrt_pos.mpr (add_pos (Real.tanh_pos_of_pos ht0) (sub_pos.mpr htT))
  have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hmul : sgn * m = sgn * m * Real.sqrt (Real.tanh t) := by
    have h1 := congrArg (· * Real.sqrt (Real.tanh t + (T - t))) harg_eq
    rwa [div_mul_cancel₀ _ hSR.ne', div_mul_cancel₀ _ hSR.ne'] at h1
  have hsqrt1 : Real.sqrt (Real.tanh t) = 1 := by
    have hsm : sgn * m ≠ 0 := mul_ne_zero hsgn0 hm
    exact mul_left_cancel₀ hsm (by linarith)
  have htanh1 : Real.tanh t = 1 := by
    have := congrArg (· ^ 2) hsqrt1
    rwa [Real.sq_sqrt (Real.tanh_pos_of_pos ht0).le, one_pow] at this
  exact (Real.tanh_lt_one t).ne htanh1

/-- **Verified counterexample to v4 Eq. (47) (line 831)**: omitting the stochastic
exponential factor `Z_t` yields Itô volatility `(x - m) * ψ` rather than the Zakai volatility
`x * ψ` whenever `m ≠ 0` and `ψ ≠ 0`. -/
theorem literalKFB1_vol_ne {x m v : ℝ} (hm : m ≠ 0) (hv : v ≠ 0) :
    (x - m) * v ≠ x * v := by
  intro h
  have h1 : (-m) * v = 0 := by linarith
  exact hm (neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hv))

/-- **Verified counterexample to v4 Eq. (41) (lines 741–742)**: the quadratic potential
`-(ω_obs^2 * x^2 / (2 * σ_obs^2)) * ψ` has opposite sign to the Stratonovich-to-Itô correction
`+(ω_obs^2 * x^2 / (2 * σ_obs^2)) * ψ` whenever `ω_obs ≠ 0`, `σ_obs ≠ 0`, `x ≠ 0`, and `ψ ≠ 0`. -/
theorem literalZakai_ito_sign_ne {ω_obs σ_obs x v : ℝ} (hω : ω_obs ≠ 0) (hσ : σ_obs ≠ 0)
    (hx : x ≠ 0) (hv : v ≠ 0) :
    -(ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) * v ≠ (ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) * v := by
  intro h
  have hpos : 0 < (ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) := by
    positivity
  have h2 : 2 * (ω_obs ^ 2 * x ^ 2 / (2 * σ_obs ^ 2)) * v = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h0 | hv0
  · linarith
  · exact hv hv0

/-- **Non-vacuity witness on canonical Wiener space**: inhabits `IsScalarZakaiSolution` for
`kalmanZakaiDensity`, the stopped modified Zakai SPDE `isItoProcess_skewFilterUnnormPDF`, strict
positivity, and a path `ω` with `kalmanBrownianMean hW t₀ ω ≠ 0` (witnessing the `literalKFB1`
volatility mismatch `(x - M_{t₀}) ψ ≠ x ψ`) on a genuine `Nontrivial` probability space under
standard Lean axioms. -/
theorem exists_zakai_skewFilter_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧
        (∀ ω, Continuous fun t ↦ W t ω) ∧
        IsScalarZakaiSolution (shiftedFiltration ℱ (1 / 2 : ℝ≥0))
          (shiftedBrownian W (fun _ ↦ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0))) P
          (fun _ _ ↦ 0) 1 1 0 (kalmanZakaiDensity hW (1 / 2)) ∧
        (∀ x : ℝ, IsItoProcess (shiftedFiltration ℱ (1 / 2 : ℝ≥0))
          (shiftedBrownian W (fun _ ↦ ((1 / 2 : ℝ≥0) : WithTop ℝ≥0))) P
          (stoppedProcess (fun s ω ↦ skewFilterUnnormPDF hW 1 2 (1 / 2) s x ω)
            (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)))
          (fun s ω ↦ if s ≤ (1 : ℝ≥0) then
              zakaiLinearOp (fun y ↦ timeVarDrift 1 2 (((1 / 2 : ℝ≥0) : ℝ) + (s : ℝ)) y)
                (fun y ↦ skewFilterUnnormPDF hW 1 2 (1 / 2) s y ω) x
            else 0)
          (fun s ω ↦ if s ≤ (1 : ℝ≥0) then
              x * skewFilterUnnormPDF hW 1 2 (1 / 2) s x ω
            else 0)) ∧
        (∃ ω : Ω, kalmanBrownianMean hW (1 / 2) ω ≠ 0) ∧
        (∀ s x ω, 0 < skewFilterUnnormPDF hW 1 2 (1 / 2) s x ω) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hc_all, _, _⟩ :=
    ProbabilityTheory.exists_locallyBrownianIntegrable_localItoIntegral_self
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := ae_of_all P hc_all
  have ht0 : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hT1 : (((1 / 2 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ)) < (2 : ℝ) := by norm_num
  have hsgn : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, hNontriv, hc_all,
    isScalarZakaiSolution_kalmanZakaiDensity hW hc ht0,
    fun x ↦ isItoProcess_skewFilterUnnormPDF hW hc hsgn ht0 hT1 x, ?_,
    fun s x ω ↦ skewFilterUnnormPDF_pos hW 1 2 ht0 s x ω⟩
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ Real.sinh (s : ℝ)
  let H_clip : ℝ≥0 → Ω → ℝ := fun s _ ↦ Real.sinh (min (s : ℝ) 1)
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (sinh_isStronglyPredictable_and_locallyIntegrable ℱ P).2
  have hHc_sa : StronglyAdapted ℱ H_clip := fun _ ↦ stronglyMeasurable_const
  have hHc_cont : ∀ ω : Ω, Continuous (fun s : ℝ≥0 ↦ H_clip s ω) := fun _ ↦
    Real.continuous_sinh.comp ((NNReal.continuous_coe).min continuous_const)
  have hHc_pred : IsStronglyPredictable ℱ H_clip :=
    hHc_sa.isStronglyPredictable_of_continuous hHc_cont
  have h1_bi : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hHc_bi : BrownianIntegrable ℱ P H_clip := by
    have hmul := h1_bi.mul_of_bound hHc_pred (Real.sinh 1) fun s _ ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.sinh_nonneg_iff.mpr (le_min s.coe_nonneg zero_le_one))]
      exact Real.sinh_le_sinh.mpr (min_le_right _ _)
    simpa only [one_mul] using hmul
  have hloc_ev := hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH_loc hHc_bi (1 / 2)
  have hloc_ito : hW.localItoIntegral H (1 / 2) =ᵐ[P] hW.itoIntegral H_clip (1 / 2) := by
    filter_upwards [hloc_ev] with ω hω
    apply hω
    intro s hs
    have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2.trans (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    simp only [H, H_clip, min_eq_left hs1]
  have hsq : ∫ ω, (hW.itoIntegral H_clip (1 / 2) ω) ^ 2 ∂P =
      ∫ p : ℝ≥0 × Ω, H_clip p.1 p.2 ^ 2 ∂((timeMeasure (1 / 2)).prod P) :=
    hW.integral_sq_itoIntegral hc hHc_bi (1 / 2)
  have hclip_int : Integrable (fun s : ℝ≥0 ↦ Real.sinh (min (s : ℝ) 1) ^ 2)
      (timeMeasure (1 / 2)) := by
    have hmeas : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.sinh (min (s : ℝ) 1) ^ 2)
        (timeMeasure (1 / 2)) :=
      ((Real.continuous_sinh.comp (NNReal.continuous_coe.min continuous_const)).pow
        2).measurable.aestronglyMeasurable
    refine Integrable.of_bound hmeas (Real.sinh 1 ^ 2) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (le_min s.coe_nonneg zero_le_one))
      (Real.sinh_le_sinh.mpr (min_le_right _ _)) 2
  have hprod_eq : ∫ p : ℝ≥0 × Ω, H_clip p.1 p.2 ^ 2 ∂((timeMeasure (1 / 2)).prod P) =
      ∫ s : ℝ≥0, Real.sinh (min (s : ℝ) 1) ^ 2 ∂(timeMeasure (1 / 2)) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ H_clip p.1 p.2 ^ 2)
        ((timeMeasure (1 / 2)).prod P) :=
      (((Real.continuous_sinh.comp (NNReal.continuous_coe.min continuous_const)).pow
        2).measurable.comp measurable_fst).aestronglyMeasurable
    have hint : Integrable (fun p : ℝ≥0 × Ω ↦ H_clip p.1 p.2 ^ 2)
        ((timeMeasure (1 / 2)).prod P) := by
      refine Integrable.of_bound hmeas (Real.sinh 1 ^ 2) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (le_min p.1.coe_nonneg zero_le_one))
        (Real.sinh_le_sinh.mpr (min_le_right _ _)) 2
    rw [integral_prod _ hint]
    simp [H_clip]
  have hpos_int : 0 < ∫ s : ℝ≥0, Real.sinh (min (s : ℝ) 1) ^ 2 ∂(timeMeasure (1 / 2)) := by
    let S : Set ℝ≥0 := Ioc (1 / 4 : ℝ≥0) (1 / 2 : ℝ≥0)
    let c₀ : ℝ := Real.sinh (1 / 4 : ℝ) ^ 2
    have hc₀_pos : 0 < c₀ := by
      have hspos : 0 < Real.sinh (1 / 4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
      positivity
    have hind_int : Integrable (S.indicator fun _ ↦ c₀) (timeMeasure (1 / 2)) :=
      (integrable_const c₀).indicator measurableSet_Ioc
    have hle : (S.indicator fun _ ↦ c₀) ≤ fun s : ℝ≥0 ↦ Real.sinh (min (s : ℝ) 1) ^ 2 := by
      intro s
      by_cases hs : s ∈ S
      · rw [Set.indicator_of_mem hs]
        have hs_ge : (1 / 4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1.le
        have hs_le : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2.trans (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        dsimp only
        rw [min_eq_left hs_le]
        exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by norm_num))
          (Real.sinh_le_sinh.mpr hs_ge) 2
      · rw [Set.indicator_of_notMem hs]
        exact sq_nonneg _
    have hind_val : ∫ s : ℝ≥0, S.indicator (fun _ ↦ c₀) s ∂(timeMeasure (1 / 2)) =
        (timeMeasure (1 / 2)).real S * c₀ := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
    have hmeas_S : (timeMeasure (1 / 2)).real S = 1 / 4 := by
      rw [measureReal_def, timeMeasure_Ioc]
      simp only [min_self]
      rw [ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hind_pos : 0 < ∫ s : ℝ≥0, S.indicator (fun _ ↦ c₀) s ∂(timeMeasure (1 / 2)) := by
      rw [hind_val, hmeas_S]
      positivity
    exact hind_pos.trans_le (integral_mono hind_int hclip_int hle)
  by_contra hzero
  push Not at hzero
  have hI_zero : (fun ω ↦ hW.itoIntegral H_clip (1 / 2) ω) =ᵐ[P] 0 := by
    filter_upwards [hloc_ito] with ω hω
    have hM0 := hzero ω
    rw [kalmanBrownianMean_apply] at hM0
    have hcosh0 : (Real.cosh ((1 / 2 : ℝ≥0) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.cosh_pos _).ne'
    have hL0 : hW.localItoIntegral H (1 / 2) ω = 0 :=
      (mul_eq_zero.mp hM0).resolve_left hcosh0
    change hW.itoIntegral H_clip (1 / 2) ω = 0
    rw [← hω, hL0]
  have hint0 : ∫ ω, (hW.itoIntegral H_clip (1 / 2) ω) ^ 2 ∂P = 0 := by
    have heq : ∫ ω, (hW.itoIntegral H_clip (1 / 2) ω) ^ 2 ∂P = ∫ _ : Ω, (0 : ℝ) ∂P :=
      integral_congr_ae (hI_zero.mono fun ω hω ↦ by
        have hω0 : hW.itoIntegral H_clip (1 / 2) ω = 0 := hω
        dsimp only
        rw [hω0, zero_pow two_ne_zero])
    rw [heq, integral_zero]
  rw [hsq, hprod_eq] at hint0
  exact hpos_int.ne' hint0

end CounterexamplesAndWitness

end Papers.arxiv_2301_09225
end
