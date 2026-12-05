module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sovit Bhandari, Thang X. Vu, Symeon
   Chatzinotas, "User-centric Flexible Resource Management Framework for LEO Satellites with
   Fully Regenerative Payload", arXiv:2312.11127 (v1), https://arxiv.org/abs/2312.11127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# System Model, Channel Model, and Joint Latency Optimization Formulation

Formalization of the system model, Rician small-scale channel model, AUG user grouping, downlink
SINR and effective multicast rate, caching-aware backhaul and delivery latency, joint optimization
feasibility constraints, and imperfect-CSI SINR penalty for a LEO satellite downlink with a fully
regenerative payload.

## Main declarations

- `SpotBeamParams`, `spotBeamGain`, `largeScaleFading`: spot beam antenna gain, beam area,
  large-scale free-space path loss, positivity, and strict radius monotonicity.
- `ricianSmallScale`, `ricianSmallScaleUnscaled`, `ricianPartMean`, `ricianPartVar`,
  `ricianPartVarNN`, `integral_norm_sq_rician`, `ricianJointLaw_of_indep_gaussian`,
  `hasLaw_ricianSmallScale_parts`, `integral_norm_sq_ricianSmallScale`,
  `integral_norm_sq_ricianSmallScaleUnscaled`, `ricianSmallScaleUnscaled_secondMoment_ne`,
  `exists_ricianSmallScaleUnscaled_secondMoment_ne`: repaired Rician small-scale fading model,
  second-moment identities, and counterexample to unscaled $\alpha_u$ notation.
- `augCount`, `IsAugPartition`, `exists_augPartition`, `AugAssignment`, `IsAugAssignment`: AUG
  counting, finite disjoint partitioning ($\le N$ groups/AUG), and constructive existence.
- `intraBeamInterferenceSignal`, `intraBeamInterferencePower`, `interBeamInterferencePower`,
  `aggInterferenceDensity`, `receivedSignal`, `userSinr`, `effectiveTimeFactor`, `groupMinSinr`,
  `groupEffectiveRate`, `receivedSignal_secondMoment`: downlink signal model, SINR, weakest-user
  multicast rate via `Finset.inf'`, and second-moment power decomposition.
- `csiErrorInterferencePower`, `imperfectCsiSinr`, `imperfectCsiSinr_le_userSinr`,
  `imperfectCsiSinr_lt_userSinr`: imperfect-CSI SINR penalty and strict degradation bound.
- `backhaulDelay`, `groupSlantDistance`, `groupDeliveryLatency`, `LinkConfig`, `BackhaulConfig`,
  `ResourceAllocation`, `IsRegularLinkConfig`, `IsRegularBackhaulConfig`,
  `IsMainProblemFeasible`, `worstCaseDeliveryLatency`, `IsMainProblemFeasible.totalPower_le`,
  `IsMainProblemFeasible.rate_pos`, `IsMainProblemFeasible.worstCaseDeliveryLatency_le`,
  `exists_nontrivial_mainProblemFeasible`: caching/backhaul latency, worst-case delivery latency
  via `Finset.sup'`, full problem feasibility constraints, and a multi-beam multi-AUG witness.

## Source correspondence

Corresponds to `Final_version_Dec17.tex` (arXiv:2312.11127v1):
- Section II (Eq. 1) & Section II-A: `SpotBeamParams`, `spotBeamGain`, `backhaulDelay`.
- Section II-B (User grouping): `augCount`, `IsAugPartition`, `exists_augPartition`,
  `AugAssignment`, `IsAugAssignment`.
- Section II-C (Eqs. 2–6): `largeScaleFading`, `ricianSmallScale`, `receivedSignal`,
  `intraBeamInterferenceSignal`, `interBeamInterferencePower`, `aggInterferenceDensity`,
  `userSinr`, `effectiveTimeFactor`, `groupMinSinr`, `groupEffectiveRate`.
- Section III-A (Problem $\mathcal{P}$, Eqs. 7a–7e, Eq. 8): `LinkConfig`, `BackhaulConfig`,
  `ResourceAllocation`, `IsMainProblemFeasible`, `worstCaseDeliveryLatency`.
- Section VI-F (Imperfect CSI): `csiErrorInterferencePower`, `imperfectCsiSinr`.

## Formalization Notes

- Section II-C (lines 212–214 of `Final_version_Dec17.tex`): the text writes
  $\hat{g}_u = \alpha_u(h_{\mathrm{LoS}}\sqrt{\kappa_u/(\kappa_u+1)} +
  h_{\mathrm{NLoS}}\sqrt{1/(\kappa_u+1)})$ with $\alpha_u = \mathbb{E}[|\hat{g}_u|^2]$ and
  quadrature laws $\mathcal{N}(\sqrt{\kappa_u \alpha_u / (2(\kappa_u+1))},
  \alpha_u / (2(\kappa_u+1)))$. The prefactor should be $\sqrt{\alpha_u}$ (`ricianSmallScale`)
  since $\alpha_u$ (`ricianSmallScaleUnscaled`) yields $\mathbb{E}[|\hat{g}_u|^2] = \alpha_u^2
  \neq \alpha_u$ for $\alpha_u \notin \{0, 1\}$ (`exists_ricianSmallScaleUnscaled_secondMoment_ne`).
-/

@[expose] public section

open scoped InnerProductSpace NNReal ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2312_11127

/-! ### Spot Beam Gain and Large-Scale Path Loss -/

section SpotBeamAndPathLoss

/-- Geometric parameters of a circular spot beam: slant distance $D_m$ and beam radius $r_m$. -/
structure SpotBeamParams where
  /-- Slant distance between the LEO satellite and the spot beam footprint. -/
  slantDistance : ℝ
  /-- Radius of the circular spot beam footprint. -/
  radius : ℝ

/-- Uniform circular spot beam antenna gain $4 D_m^2 / r_m^2$. -/
noncomputable def spotBeamGain (D_m r_m : ℝ) : ℝ := 4 * D_m ^ 2 / r_m ^ 2

/-- Definitional unfolding of `spotBeamGain`. -/
@[simp, grind =] lemma spotBeamGain_def (D_m r_m : ℝ) :
    spotBeamGain D_m r_m = 4 * D_m ^ 2 / r_m ^ 2 := rfl

/-- Spot beam antenna gain of a `SpotBeamParams` record. -/
noncomputable def SpotBeamParams.gain (b : SpotBeamParams) : ℝ :=
  spotBeamGain b.slantDistance b.radius

/-- Circular footprint area $\pi r_m^2$ of a `SpotBeamParams` record. -/
noncomputable def SpotBeamParams.area (b : SpotBeamParams) : ℝ := Real.pi * b.radius ^ 2

/-- Nonnegativity of `spotBeamGain`. -/
lemma spotBeamGain_nonneg (D_m r_m : ℝ) : 0 ≤ spotBeamGain D_m r_m := by
  rw [spotBeamGain_def]; positivity

/-- Positivity of `spotBeamGain` for positive slant distance and radius. -/
lemma spotBeamGain_pos {D_m r_m : ℝ} (hD : 0 < D_m) (hr : 0 < r_m) :
    0 < spotBeamGain D_m r_m := by rw [spotBeamGain_def]; positivity

/-- Conservation identity relating spot beam gain and footprint area to $4 \pi D_m^2$. -/
theorem spotBeamGain_mul_area (D_m : ℝ) {r_m : ℝ} (hr : r_m ≠ 0) :
    spotBeamGain D_m r_m * (Real.pi * r_m ^ 2) = 4 * Real.pi * D_m ^ 2 := by
  rw [spotBeamGain_def]; have hr2 : r_m ^ 2 ≠ 0 := pow_ne_zero 2 hr; field_simp [hr2]

/-- Spot beam gain is strictly increasing in positive slant distance. -/
theorem spotBeamGain_strictMono_slantDistance {D₁ D₂ r_m : ℝ} (hD₁ : 0 ≤ D₁)
    (hD : D₁ < D₂) (hr : 0 < r_m) : spotBeamGain D₁ r_m < spotBeamGain D₂ r_m := by
  rw [spotBeamGain_def, spotBeamGain_def]; gcongr

/-- Spot beam gain is strictly decreasing in positive beam radius. -/
theorem spotBeamGain_strictAnti_radius {D_m r₁ r₂ : ℝ} (hD : 0 < D_m) (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) : spotBeamGain D_m r₂ < spotBeamGain D_m r₁ := by
  rw [spotBeamGain_def, spotBeamGain_def]; gcongr

/-- Large-scale free-space fading coefficient $\beta_u = G_m G_u M \lambda^2 / (4 \pi D_u)^2$. -/
noncomputable def largeScaleFading (G_m G_u : ℝ) (M : ℕ) (wavelength D_u : ℝ) : ℝ :=
  G_m * G_u * (M : ℝ) * wavelength ^ 2 / (4 * Real.pi * D_u) ^ 2

/-- Definitional unfolding of `largeScaleFading`. -/
@[simp, grind =] lemma largeScaleFading_def (G_m G_u : ℝ) (M : ℕ) (wavelength D_u : ℝ) :
    largeScaleFading G_m G_u M wavelength D_u =
      G_m * G_u * (M : ℝ) * wavelength ^ 2 / (4 * Real.pi * D_u) ^ 2 := rfl

/-- Nonnegativity of `largeScaleFading` under nonnegative transmit and receive gains. -/
lemma largeScaleFading_nonneg {G_m G_u : ℝ} (hGm : 0 ≤ G_m) (hGu : 0 ≤ G_u) (M : ℕ)
    (wavelength D_u : ℝ) : 0 ≤ largeScaleFading G_m G_u M wavelength D_u := by
  rw [largeScaleFading_def]; positivity

/-- Positivity of `largeScaleFading` under strictly positive link geometry parameters. -/
lemma largeScaleFading_pos {G_m G_u : ℝ} (hGm : 0 < G_m) (hGu : 0 < G_u) {M : ℕ}
    (hM : 0 < M) {wavelength D_u : ℝ} (hwl : 0 < wavelength) (hDu : 0 < D_u) :
    0 < largeScaleFading G_m G_u M wavelength D_u := by
  rw [largeScaleFading_def]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-- Exact inverse-square scaling of large-scale fading with respect to spot beam radius $r_m$. -/
theorem largeScaleFading_spotBeamGain_eq (D_m r_m G_u : ℝ) (M : ℕ) (wavelength D_u : ℝ) :
    largeScaleFading (spotBeamGain D_m r_m) G_u M wavelength D_u =
      4 * D_m ^ 2 * G_u * (M : ℝ) * wavelength ^ 2 / (r_m ^ 2 * (4 * Real.pi * D_u) ^ 2) := by
  rw [largeScaleFading_def, spotBeamGain_def]; ring

/-- Large-scale fading strictly increases when the spot beam coverage radius shrinks. -/
theorem largeScaleFading_spotBeamGain_strictAnti_radius {D_m r₁ r₂ G_u : ℝ} (hD : 0 < D_m)
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hGu : 0 < G_u) {M : ℕ} (hM : 0 < M) {wavelength D_u : ℝ}
    (hwl : 0 < wavelength) (hDu : 0 < D_u) :
    largeScaleFading (spotBeamGain D_m r₂) G_u M wavelength D_u <
      largeScaleFading (spotBeamGain D_m r₁) G_u M wavelength D_u := by
  rw [largeScaleFading_def, largeScaleFading_def]
  have hgain := spotBeamGain_strictAnti_radius hD hr₁ hr
  have hpi : 0 < Real.pi := Real.pi_pos; gcongr

end SpotBeamAndPathLoss

/-! ### Rician Small-Scale Fading and Scaling Correction -/

section RicianFading

/-- Repaired Rician small-scale fading gain with $\sqrt{\alpha_u}$ scaling so
$\mathbb{E}[|\hat{g}_u|^2] = \alpha_u$. -/
noncomputable def ricianSmallScale (a κ : ℝ) (hLoS hNLoS : ℂ) : ℂ :=
  (Real.sqrt a : ℂ) *
    (hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS * (Real.sqrt (1 / (κ + 1)) : ℂ))

/-- Definitional unfolding of `ricianSmallScale`. -/
@[simp, grind =] lemma ricianSmallScale_def (a κ : ℝ) (hLoS hNLoS : ℂ) :
    ricianSmallScale a κ hLoS hNLoS = (Real.sqrt a : ℂ) *
      (hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS * (Real.sqrt (1 / (κ + 1)) : ℂ)) := rfl

/-- Unscaled Rician small-scale formula with outer prefactor $\alpha_u$ instead of
$\sqrt{\alpha_u}$, giving second moment $\alpha_u^2$. -/
noncomputable def ricianSmallScaleUnscaled (a κ : ℝ) (hLoS hNLoS : ℂ) : ℂ :=
  (a : ℂ) * (hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS * (Real.sqrt (1 / (κ + 1)) : ℂ))

/-- Definitional unfolding of `ricianSmallScaleUnscaled`. -/
@[simp, grind =] lemma ricianSmallScaleUnscaled_def (a κ : ℝ) (hLoS hNLoS : ℂ) :
    ricianSmallScaleUnscaled a κ hLoS hNLoS =
      (a : ℂ) * (hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS * (Real.sqrt (1 / (κ + 1)) : ℂ)) :=
  rfl

/-- Per-quadrature Gaussian mean $\sqrt{\kappa \alpha_u / (2 (\kappa + 1))}$. -/
noncomputable def ricianPartMean (a κ : ℝ) : ℝ := Real.sqrt (κ * a / (2 * (κ + 1)))

/-- Per-quadrature Gaussian variance $\alpha_u / (2 (\kappa + 1))$. -/
noncomputable def ricianPartVar (a κ : ℝ) : ℝ := a / (2 * (κ + 1))

/-- Nonnegativity of `ricianPartVar` for `0 ≤ a` and `0 ≤ κ`. -/
lemma ricianPartVar_nonneg {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) : 0 ≤ ricianPartVar a κ := by
  rw [ricianPartVar]; positivity

/-- Nonnegative real variance parameter `ℝ≥0` of the Rician small-scale quadratures. -/
noncomputable def ricianPartVarNN (a κ : ℝ) : ℝ≥0 := (ricianPartVar a κ).toNNReal

/-- Real coercion of `ricianPartVarNN` for `0 ≤ a` and `0 ≤ κ`. -/
@[simp] lemma coe_ricianPartVarNN {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    (ricianPartVarNN a κ : ℝ) = ricianPartVar a κ :=
  Real.coe_toNNReal _ (ricianPartVar_nonneg ha hκ)

private lemma norm_sq_complex_add_I (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hz : (x : ℂ) + Complex.I * (y : ℂ) = ⟨x, y⟩ := by apply Complex.ext <;> simp
  rw [hz, Complex.sq_norm]; simp [Complex.normSq_apply, sq]

private lemma norm_sq_rician_core (κ : ℝ) (hκ : 0 ≤ κ) (hLoS hNLoS : ℂ) :
    ‖hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS * (Real.sqrt (1 / (κ + 1)) : ℂ)‖ ^ 2 =
      (κ / (κ + 1)) * ‖hLoS‖ ^ 2 + 2 * Real.sqrt (κ / (κ + 1)) * Real.sqrt (1 / (κ + 1)) *
        (hLoS.re * hNLoS.re + hLoS.im * hNLoS.im) + (1 / (κ + 1)) * ‖hNLoS‖ ^ 2 := by
  set c₁ : ℝ := Real.sqrt (κ / (κ + 1)); set c₂ : ℝ := Real.sqrt (1 / (κ + 1))
  have hc₁sq : c₁ ^ 2 = κ / (κ + 1) := Real.sq_sqrt (by positivity)
  have hc₂sq : c₂ ^ 2 = 1 / (κ + 1) := Real.sq_sqrt (by positivity)
  have hre : (hLoS * (c₁ : ℂ) + hNLoS * (c₂ : ℂ)).re = c₁ * hLoS.re + c₂ * hNLoS.re := by
    simp [mul_comm]
  have him : (hLoS * (c₁ : ℂ) + hNLoS * (c₂ : ℂ)).im = c₁ * hLoS.im + c₂ * hNLoS.im := by
    simp [mul_comm]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Complex.sq_norm, Complex.normSq_apply,
    Complex.sq_norm, Complex.normSq_apply]
  calc
    (c₁ * hLoS.re + c₂ * hNLoS.re) * (c₁ * hLoS.re + c₂ * hNLoS.re) +
        (c₁ * hLoS.im + c₂ * hNLoS.im) * (c₁ * hLoS.im + c₂ * hNLoS.im)
      = c₁ ^ 2 * (hLoS.re * hLoS.re + hLoS.im * hLoS.im) + 2 * c₁ * c₂ *
          (hLoS.re * hNLoS.re + hLoS.im * hNLoS.im) +
          c₂ ^ 2 * (hNLoS.re * hNLoS.re + hNLoS.im * hNLoS.im) := by ring
    _ = (κ / (κ + 1)) * (hLoS.re * hLoS.re + hLoS.im * hLoS.im) + 2 * c₁ * c₂ *
          (hLoS.re * hNLoS.re + hLoS.im * hNLoS.im) +
          (1 / (κ + 1)) * (hNLoS.re * hNLoS.re + hNLoS.im * hNLoS.im) := by rw [hc₁sq, hc₂sq]

/-- Second moment of a single real quadrature distributed according to the Rician Gaussian law:
$\mathbb{E}[X^2] = \alpha_u / 2$. -/
theorem integral_sq_of_hasLaw_ricianPart {Ω : Type*} [MeasureSpace Ω]
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω)) :
    ∫ ω, X ω ^ 2 ∂ℙ = a / 2 := by
  have _instProb : IsProbabilityMeasure (ℙ : Measure Ω) := hX.isProbabilityMeasure
  have hVarSub := variance_eq_sub (hX.memLp (memLp_id_gaussianReal 2))
  have hMean : (ℙ : Measure Ω)[X] = ricianPartMean a κ := by
    rw [hX.integral_eq, integral_id_gaussianReal]
  have hVar : Var[X; (ℙ : Measure Ω)] = ricianPartVar a κ := by
    rw [hX.variance_eq, variance_id_gaussianReal, coe_ricianPartVarNN ha hκ]
  have hκ1 : κ + 1 ≠ 0 := by linarith
  have hMeanSq : ricianPartMean a κ ^ 2 = κ * a / (2 * (κ + 1)) := by
    rw [ricianPartMean]; exact Real.sq_sqrt (by positivity)
  have hSum : a / (2 * (κ + 1)) + κ * a / (2 * (κ + 1)) = a / 2 := by field_simp [hκ1]; ring
  rw [hMean, hVar, hMeanSq, show ricianPartVar a κ = a / (2 * (κ + 1)) from rfl] at hVarSub
  change (ℙ : Measure Ω)[X ^ 2] = a / 2; linarith [hVarSub, hSum]

/-- Exact second-moment identity $\mathbb{E}[\|\hat{g}_u\|^2] = \alpha_u$ when the real and
imaginary parts follow $\mathcal{N}(\sqrt{\kappa_u \alpha_u / (2(\kappa_u+1))},
\alpha_u / (2(\kappa_u+1)))$. -/
theorem integral_norm_sq_rician {Ω : Type*} [MeasureSpace Ω]
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {gRe gIm : Ω → ℝ}
    (hRe : HasLaw gRe (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω))
    (hIm : HasLaw gIm (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω)) :
    ∫ ω, ‖(gRe ω : ℂ) + Complex.I * (gIm ω : ℂ)‖ ^ 2 ∂ℙ = a := by
  have hReInt : Integrable (fun ω ↦ gRe ω ^ 2) (ℙ : Measure Ω) :=
    (hRe.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hImInt : Integrable (fun ω ↦ gIm ω ^ 2) (ℙ : Measure Ω) :=
    (hIm.memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hNorm : (fun ω ↦ ‖(gRe ω : ℂ) + Complex.I * (gIm ω : ℂ)‖ ^ 2) =
      fun ω ↦ gRe ω ^ 2 + gIm ω ^ 2 := by ext ω; exact norm_sq_complex_add_I (gRe ω) (gIm ω)
  rw [hNorm, integral_add hReInt hImInt, integral_sq_of_hasLaw_ricianPart ha hκ hRe,
    integral_sq_of_hasLaw_ricianPart ha hκ hIm]; ring

/-- Joint product law and zero covariance of independent Gaussian quadratures of the Rician
channel. -/
theorem ricianJointLaw_of_indep_gaussian {Ω : Type*} [MeasureSpace Ω]
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {gRe gIm : Ω → ℝ}
    (hRe : HasLaw gRe (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω))
    (hIm : HasLaw gIm (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω))
    (hIndep : IndepFun gRe gIm (ℙ : Measure Ω)) :
    HasLaw (fun ω ↦ (gRe ω, gIm ω)) ((gaussianReal (ricianPartMean a κ)
      (ricianPartVarNN a κ)).prod (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)))
      (ℙ : Measure Ω) ∧ cov[gRe, gIm; (ℙ : Measure Ω)] = 0 := by
  have _instProb : IsProbabilityMeasure (ℙ : Measure Ω) := hRe.isProbabilityMeasure
  have _hvar := coe_ricianPartVarNN ha hκ
  exact ⟨(indepFun_iff_hasLaw_prodMk_prod hRe hIm).mp hIndep,
    hIndep.covariance_eq_zero (hRe.memLp (memLp_id_gaussianReal 2))
      (hIm.memLp (memLp_id_gaussianReal 2))⟩

/-- Bridging `ricianSmallScale` to the Gaussian quadrature model when
$h_{\mathrm{LoS}} = (1 + i)/\sqrt{2}$ and $h_{\mathrm{NLoS}}$ has independent
$\mathcal{N}(0, 1/2)$ real and imaginary parts. -/
theorem hasLaw_ricianSmallScale_parts {Ω : Type*} [MeasureSpace Ω]
    {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {nRe nIm : Ω → ℝ}
    (hnRe : HasLaw nRe (gaussianReal 0 (1 / 2 : ℝ≥0)) (ℙ : Measure Ω))
    (hnIm : HasLaw nIm (gaussianReal 0 (1 / 2 : ℝ≥0)) (ℙ : Measure Ω))
    (hnIndep : IndepFun nRe nIm (ℙ : Measure Ω)) :
    let hLoS : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
    let g := fun ω ↦ ricianSmallScale a κ hLoS ((nRe ω : ℂ) + Complex.I * (nIm ω : ℂ))
    HasLaw (fun ω ↦ (g ω).re) (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ))
      (ℙ : Measure Ω) ∧ HasLaw (fun ω ↦ (g ω).im)
      (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω) ∧
      IndepFun (fun ω ↦ (g ω).re) (fun ω ↦ (g ω).im) (ℙ : Measure Ω) := by
  dsimp only
  set hLoS : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  set c : ℝ := Real.sqrt a * Real.sqrt (1 / (κ + 1))
  set m : ℝ := Real.sqrt a * ((1 / Real.sqrt 2) * Real.sqrt (κ / (κ + 1)))
  have hκ1 : κ + 1 ≠ 0 := by linarith
  have hm_eq : m = ricianPartMean a κ := by
    rw [ricianPartMean]; dsimp [m]
    have hinv2 : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hinv2, ← Real.sqrt_mul (by positivity) (κ / (κ + 1)), ← Real.sqrt_mul ha]
    congr 1; field_simp [hκ1]
  have hv_eq : NNReal.mk (c ^ 2) (sq_nonneg c) * (1 / 2 : ℝ≥0) = ricianPartVarNN a κ := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, coe_ricianPartVarNN ha hκ]
    dsimp [c, ricianPartVar]
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (by positivity)]; field_simp [hκ1]
  have hRe_eq : (fun ω ↦ (ricianSmallScale a κ hLoS
      ((nRe ω : ℂ) + Complex.I * (nIm ω : ℂ))).re) = fun ω ↦ c * nRe ω + m := by
    ext ω; simp [ricianSmallScale_def, hLoS, c, m]; ring
  have hIm_eq : (fun ω ↦ (ricianSmallScale a κ hLoS
      ((nRe ω : ℂ) + Complex.I * (nIm ω : ℂ))).im) = fun ω ↦ c * nIm ω + m := by
    ext ω; simp [ricianSmallScale_def, hLoS, c, m]; ring
  have hLawAffine : ∀ {Z : Ω → ℝ}, HasLaw Z (gaussianReal 0 (1 / 2 : ℝ≥0)) (ℙ : Measure Ω) →
      HasLaw (fun ω ↦ c * Z ω + m)
        (gaussianReal (ricianPartMean a κ) (ricianPartVarNN a κ)) (ℙ : Measure Ω) := by
    intro Z hZ
    have h1 := gaussianReal_const_mul hZ c; rw [mul_zero] at h1
    have h2 := gaussianReal_add_const h1 m; rw [zero_add] at h2
    nth_rw 2 [hm_eq] at h2
    rwa [show NNReal.mk (c ^ 2) (sq_nonneg c) * (1 / 2 : ℝ≥0) = ricianPartVarNN a κ from hv_eq]
      at h2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hRe_eq] using hLawAffine hnRe
  · simpa only [hIm_eq] using hLawAffine hnIm
  · rw [hRe_eq, hIm_eq]
    exact hnIndep.comp ((measurable_const.mul measurable_id).add measurable_const)
      ((measurable_const.mul measurable_id).add measurable_const)

private lemma integral_rician_core_unit {Ω : Type*} {_mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ) {hLoS : ℂ} (hNormLoS : ‖hLoS‖ ^ 2 = 1)
    {hNLoS : Ω → ℂ} (hMem : MemLp hNLoS 2 μ) (hMean : ∫ ω, hNLoS ω ∂μ = 0)
    (hVar : ∫ ω, ‖hNLoS ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) +
        hNLoS ω * (Real.sqrt (1 / (κ + 1)) : ℂ)‖ ^ 2 ∂μ = 1 := by
  set c₁ : ℝ := Real.sqrt (κ / (κ + 1)); set c₂ : ℝ := Real.sqrt (1 / (κ + 1))
  have hIntC : Integrable hNLoS μ := hMem.integrable one_le_two
  have hReInt : Integrable (fun ω ↦ (hNLoS ω).re) μ := Complex.reCLM.integrable_comp hIntC
  have hImInt : Integrable (fun ω ↦ (hNLoS ω).im) μ := Complex.imCLM.integrable_comp hIntC
  have hReZero : ∫ ω, (hNLoS ω).re ∂μ = 0 := by
    simpa [hMean] using Complex.reCLM.integral_comp_comm hIntC
  have hImZero : ∫ ω, (hNLoS ω).im ∂μ = 0 := by
    simpa [hMean] using Complex.imCLM.integral_comp_comm hIntC
  have hNormInt : Integrable (fun ω ↦ ‖hNLoS ω‖ ^ 2) μ := hMem.norm.integrable_sq
  have hCrossInt : Integrable (fun ω ↦
      2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re + hLoS.im * (hNLoS ω).im)) μ :=
    ((hReInt.const_mul hLoS.re).add (hImInt.const_mul hLoS.im)).const_mul (2 * c₁ * c₂)
  have hCrossZero : ∫ ω,
      2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re + hLoS.im * (hNLoS ω).im) ∂μ = 0 := by
    rw [integral_const_mul, integral_add (hReInt.const_mul _) (hImInt.const_mul _),
      integral_const_mul, integral_const_mul, hReZero, hImZero]; ring
  have hCore : (fun ω ↦ ‖hLoS * (c₁ : ℂ) + hNLoS ω * (c₂ : ℂ)‖ ^ 2) =
      fun ω ↦ (κ / (κ + 1)) * ‖hLoS‖ ^ 2 +
        2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re + hLoS.im * (hNLoS ω).im) +
        (1 / (κ + 1)) * ‖hNLoS ω‖ ^ 2 := by ext ω; exact norm_sq_rician_core κ hκ hLoS (hNLoS ω)
  have hAdd1 : ∫ ω, ((κ / (κ + 1)) * ‖hLoS‖ ^ 2 + 2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re +
      hLoS.im * (hNLoS ω).im) + (1 / (κ + 1)) * ‖hNLoS ω‖ ^ 2) ∂μ =
      (∫ ω, ((κ / (κ + 1)) * ‖hLoS‖ ^ 2 + 2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re +
        hLoS.im * (hNLoS ω).im)) ∂μ) + ∫ ω, (1 / (κ + 1)) * ‖hNLoS ω‖ ^ 2 ∂μ :=
    integral_add ((integrable_const _).add hCrossInt) (hNormInt.const_mul _)
  have hAdd2 : ∫ ω, ((κ / (κ + 1)) * ‖hLoS‖ ^ 2 + 2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re +
      hLoS.im * (hNLoS ω).im)) ∂μ = (∫ _ω, (κ / (κ + 1)) * ‖hLoS‖ ^ 2 ∂μ) +
      ∫ ω, 2 * c₁ * c₂ * (hLoS.re * (hNLoS ω).re + hLoS.im * (hNLoS ω).im) ∂μ :=
    integral_add (integrable_const _) hCrossInt
  rw [hCore, hAdd1, hAdd2, integral_const, probReal_univ, one_smul, hCrossZero, integral_const_mul,
    hVar, hNormLoS]
  have hκ1 : κ + 1 ≠ 0 := by linarith
  field_simp [hκ1]; ring

/-- Second moment of `ricianSmallScale`: under `0 ≤ a`, `0 ≤ κ`, unit LoS power, and zero-mean
unit-variance NLoS component, $\mathbb{E}[\|\hat{g}\|^2] = a$. -/
theorem integral_norm_sq_ricianSmallScale {Ω : Type*} {_mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) {hLoS : ℂ}
    (hNormLoS : ‖hLoS‖ ^ 2 = 1) {hNLoS : Ω → ℂ} (hMem : MemLp hNLoS 2 μ)
    (hMean : ∫ ω, hNLoS ω ∂μ = 0) (hVar : ∫ ω, ‖hNLoS ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖ricianSmallScale a κ hLoS (hNLoS ω)‖ ^ 2 ∂μ = a := by
  have hEq : (fun ω ↦ ‖ricianSmallScale a κ hLoS (hNLoS ω)‖ ^ 2) = fun ω ↦ a *
      ‖hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS ω * (Real.sqrt (1 / (κ + 1)) : ℂ)‖ ^ 2 := by
    ext ω; rw [ricianSmallScale_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt ha]
  rw [hEq, integral_const_mul, integral_rician_core_unit hκ hNormLoS hMem hMean hVar, mul_one]

/-- Second moment of `ricianSmallScaleUnscaled`: under `0 ≤ κ`, unit LoS power, and zero-mean
unit-variance NLoS component, $\mathbb{E}[\|\hat{g}_{\mathrm{unscaled}}\|^2] = a^2$. -/
theorem integral_norm_sq_ricianSmallScaleUnscaled {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (a : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {hLoS : ℂ}
    (hNormLoS : ‖hLoS‖ ^ 2 = 1) {hNLoS : Ω → ℂ} (hMem : MemLp hNLoS 2 μ)
    (hMean : ∫ ω, hNLoS ω ∂μ = 0) (hVar : ∫ ω, ‖hNLoS ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖ricianSmallScaleUnscaled a κ hLoS (hNLoS ω)‖ ^ 2 ∂μ = a ^ 2 := by
  have hEq : (fun ω ↦ ‖ricianSmallScaleUnscaled a κ hLoS (hNLoS ω)‖ ^ 2) = fun ω ↦ a ^ 2 *
      ‖hLoS * (Real.sqrt (κ / (κ + 1)) : ℂ) + hNLoS ω * (Real.sqrt (1 / (κ + 1)) : ℂ)‖ ^ 2 := by
    ext ω; rw [ricianSmallScaleUnscaled_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [hEq, integral_const_mul, integral_rician_core_unit hκ hNormLoS hMem hMean hVar, mul_one]

/-- Whenever `a ≠ 0` and `a ≠ 1`, the unscaled Rician formula violates $\mathbb{E}[\|\hat{g}\|^2]
= a$. -/
theorem ricianSmallScaleUnscaled_secondMoment_ne {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a κ : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hκ : 0 ≤ κ)
    {hLoS : ℂ} (hNormLoS : ‖hLoS‖ ^ 2 = 1) {hNLoS : Ω → ℂ} (hMem : MemLp hNLoS 2 μ)
    (hMean : ∫ ω, hNLoS ω ∂μ = 0) (hVar : ∫ ω, ‖hNLoS ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖ricianSmallScaleUnscaled a κ hLoS (hNLoS ω)‖ ^ 2 ∂μ ≠ a := by
  rw [integral_norm_sq_ricianSmallScaleUnscaled a hκ hNormLoS hMem hMean hVar]; intro hsq
  rcases mul_eq_zero.mp (by linarith : a * (a - 1) = 0) with rfl | hsub
  · exact ha0 rfl
  · exact ha1 (sub_eq_zero.mp hsub)

/-- Concrete probability-space counterexample exhibiting the scaling discrepancy in the unscaled
Rician formula at $a = 2, \kappa = 1$: the repaired formula has second moment $2$ whereas the
unscaled formula has second moment $4 \neq 2$. -/
theorem exists_ricianSmallScaleUnscaled_secondMoment_ne :
    ∃ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (hLoS : ℂ) (hNLoS : ℂ → ℂ),
      ‖hLoS‖ ^ 2 = 1 ∧ MemLp hNLoS 2 μ ∧ ∫ z, hNLoS z ∂μ = 0 ∧ ∫ z, ‖hNLoS z‖ ^ 2 ∂μ = 1 ∧
        ∫ z, ‖ricianSmallScale 2 1 hLoS (hNLoS z)‖ ^ 2 ∂μ = 2 ∧
        ∫ z, ‖ricianSmallScaleUnscaled 2 1 hLoS (hNLoS z)‖ ^ 2 ∂μ = 4 := by
  let μ : Measure ℂ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hBnd : ∀ᵐ z ∂μ, ‖(id : ℂ → ℂ) z‖ ≤ 1 := by
    rw [ae_iff]; simp only [μ, id_eq, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (by measurability : MeasurableSet {z : ℂ | ¬‖z‖ ≤ 1})]
    simp [Set.indicator_of_notMem]
  have hMem : MemLp (id : ℂ → ℂ) 2 μ := MemLp.of_bound aestronglyMeasurable_id 1 hBnd
  have hHalfNeTop : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hMean : ∫ z, (id : ℂ → ℂ) z ∂μ = 0 := by
    have h1 : Integrable (id : ℂ → ℂ) (Measure.dirac (1 : ℂ)) := integrable_dirac (by simp)
    have h2 : Integrable (id : ℂ → ℂ) (Measure.dirac (-1 : ℂ)) := integrable_dirac (by simp)
    dsimp only [μ]; rw [integral_add_measure (h1.smul_measure hHalfNeTop)
      (h2.smul_measure hHalfNeTop), integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac]; simp
  have hVar : ∫ z, ‖(id : ℂ → ℂ) z‖ ^ 2 ∂μ = 1 := by
    have h1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Measure.dirac (1 : ℂ)) := integrable_dirac (by simp)
    have h2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Measure.dirac (-1 : ℂ)) :=
      integrable_dirac (by simp)
    dsimp only [μ]; rw [show (fun z : ℂ ↦ ‖id z‖ ^ 2) = fun z : ℂ ↦ ‖z‖ ^ 2 from rfl,
      integral_add_measure (h1.smul_measure hHalfNeTop) (h2.smul_measure hHalfNeTop),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp; norm_num
  refine ⟨μ, hμ, (1 : ℂ), id, by simp, hMem, hMean, hVar, ?_, ?_⟩
  · exact @integral_norm_sq_ricianSmallScale ℂ _ μ hμ 2 1 (by positivity) (by positivity)
      (1 : ℂ) (by simp) id hMem hMean hVar
  · have h4 := @integral_norm_sq_ricianSmallScaleUnscaled ℂ _ μ hμ 2 1 (by positivity)
      (1 : ℂ) (by simp) id hMem hMean hVar; linarith

end RicianFading

/-! ### Associated User Group (AUG) Partitioning -/

section AugPartitioning

/-- Number of AUGs $A_m$ required to serve $K_m$ multicast groups with per-AUG capacity $N$. -/
noncomputable def augCount (K_m N : ℕ) : ℕ :=
  if K_m ≤ N then 1 else Nat.ceil ((K_m : ℝ) / (N : ℝ))

/-- Definitional unfolding of `augCount`. -/
lemma augCount_def (K_m N : ℕ) :
    augCount K_m N = if K_m ≤ N then 1 else Nat.ceil ((K_m : ℝ) / (N : ℝ)) := rfl

/-- When $K_m \le N$, all multicast groups fit in a single AUG (`augCount K_m N = 1`). -/
@[simp, grind =] lemma augCount_of_le {K_m N : ℕ} (h : K_m ≤ N) :
    augCount K_m N = 1 := by simp [augCount_def, h]

/-- When $N < K_m$, `augCount K_m N` equals $\lceil K_m / N \rceil$. -/
@[simp, grind =] lemma augCount_of_lt {K_m N : ℕ} (h : N < K_m) :
    augCount K_m N = Nat.ceil ((K_m : ℝ) / (N : ℝ)) := by
  rw [augCount_def, ite_eq_right]; exact Nat.not_le_of_lt h

/-- For positive $K_m$ and $N$, `augCount K_m N` always equals $\lceil K_m / N \rceil$. -/
theorem augCount_eq_ceil {K_m N : ℕ} (hK : 0 < K_m) (hN : 0 < N) :
    augCount K_m N = Nat.ceil ((K_m : ℝ) / (N : ℝ)) := by
  by_cases hle : K_m ≤ N
  · rw [augCount_of_le hle, eq_comm, Nat.ceil_eq_iff (by decide)]
    have hK' : (0 : ℝ) < K_m := Nat.cast_pos.mpr hK
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact ⟨by simp [div_pos hK' hN'], by simpa using (div_le_one hN').mpr (Nat.cast_le.mpr hle)⟩
  · exact augCount_of_lt (Nat.lt_of_not_le hle)

/-- Integer arithmetic formula for `augCount`: `(K_m + N - 1) / N` when $0 < K_m$ and $0 < N$. -/
theorem augCount_eq_div {K_m N : ℕ} (hK : 0 < K_m) (hN : 0 < N) :
    augCount K_m N = (K_m + N - 1) / N := by
  rw [augCount_eq_ceil hK hN]
  have hPos : 0 < (K_m + N - 1) / N := by rw [Nat.div_pos_iff]; exact ⟨hN, by omega⟩
  rw [Nat.ceil_eq_iff hPos.ne']; have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLo : ((K_m + N - 1) / N - 1 : ℕ) * N < K_m := by
    have h1 : (K_m + N - 1) / N * N ≤ K_m + N - 1 := Nat.div_mul_le_self (K_m + N - 1) N
    rw [Nat.sub_mul, one_mul]; omega
  have hHi : K_m ≤ (K_m + N - 1) / N * N := by
    have h2 := Nat.lt_div_mul_add (a := K_m + N - 1) hN; omega
  exact ⟨by rw [lt_div_iff₀ hN']; exact_mod_cast hLo,
    by rw [div_le_iff₀ hN']; exact_mod_cast hHi⟩

/-- Positivity lower bound `1 ≤ augCount K_m N` whenever `0 < N`. -/
lemma one_le_augCount (K_m : ℕ) {N : ℕ} (hN : 0 < N) : 1 ≤ augCount K_m N := by
  by_cases hle : K_m ≤ N
  · rw [augCount_of_le hle]
  · have hK : 0 < K_m := hN.trans (Nat.lt_of_not_le hle)
    rw [augCount_eq_div hK hN, Nat.le_div_iff_mul_le hN]; omega

/-- Characterization of the single-AUG regime: `augCount K_m N = 1 ↔ K_m ≤ N` for `0 < N`. -/
theorem augCount_eq_one_iff (K_m : ℕ) {N : ℕ} (hN : 0 < N) : augCount K_m N = 1 ↔ K_m ≤ N := by
  constructor
  · intro h1; by_contra hlt
    have hgt : N < K_m := Nat.lt_of_not_le hlt; rw [augCount_of_lt hgt] at h1
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hgt' : (1 : ℝ) < (K_m : ℝ) / N := (one_lt_div hN').mpr (Nat.cast_lt.mpr hgt)
    have hceil : (1 : ℕ) < Nat.ceil ((K_m : ℝ) / N) := Nat.lt_ceil.mpr (by simpa using hgt'); omega
  · exact augCount_of_le

/-- Capacity bound: `augCount K_m N` AUGs of size `N` cover all `K_m` groups. -/
theorem le_augCount_mul (K_m : ℕ) {N : ℕ} (hN : 0 < N) : K_m ≤ augCount K_m N * N := by
  by_cases hle : K_m ≤ N
  · rw [augCount_of_le hle, one_mul]; exact hle
  · have hK : 0 < K_m := hN.trans (Nat.lt_of_not_le hle)
    rw [augCount_eq_div hK hN]; have h := Nat.lt_div_mul_add (a := K_m + N - 1) hN; omega

/-- Worked example: 6 distinct multicast groups with $N = 4$ require exactly 2 AUGs. -/
theorem augCount_six_four : augCount 6 4 = 2 := by rw [augCount_eq_div (by decide) (by decide)]

/-- Predicate asserting that `augGroups : α → Finset κ` partitions `beamGroups` across `augs` into
pairwise disjoint AUGs of size at most `N`. -/
def IsAugPartition {κ α : Type*} [DecidableEq κ] (N : ℕ) (beamGroups : Finset κ)
    (augs : Finset α) (augGroups : α → Finset κ) : Prop :=
  augs.biUnion augGroups = beamGroups ∧ (augs : Set α).PairwiseDisjoint augGroups ∧
    (∀ a ∈ augs, (augGroups a).card ≤ N)

/-- Characterization of `IsAugPartition`. -/
@[simp, grind =] lemma isAugPartition_iff {κ α : Type*} [DecidableEq κ] (N : ℕ)
    (beamGroups : Finset κ) (augs : Finset α) (augGroups : α → Finset κ) :
    IsAugPartition N beamGroups augs augGroups ↔ augs.biUnion augGroups = beamGroups ∧
      (augs : Set α).PairwiseDisjoint augGroups ∧ (∀ a ∈ augs, (augGroups a).card ≤ N) := Iff.rfl

/-- Union equality of an AUG partition. -/
lemma IsAugPartition.biUnion_eq {κ α : Type*} [DecidableEq κ] {N : ℕ}
    {beamGroups : Finset κ} {augs : Finset α} {augGroups : α → Finset κ}
    (h : IsAugPartition N beamGroups augs augGroups) : augs.biUnion augGroups = beamGroups := h.1

/-- Pairwise disjointness of an AUG partition. -/
lemma IsAugPartition.pairwiseDisjoint {κ α : Type*} [DecidableEq κ] {N : ℕ}
    {beamGroups : Finset κ} {augs : Finset α} {augGroups : α → Finset κ}
    (h : IsAugPartition N beamGroups augs augGroups) :
    (augs : Set α).PairwiseDisjoint augGroups := h.2.1

/-- Per-AUG stream capacity bound `(augGroups a).card ≤ N`. -/
lemma IsAugPartition.card_le {κ α : Type*} [DecidableEq κ] {N : ℕ}
    {beamGroups : Finset κ} {augs : Finset α} {augGroups : α → Finset κ}
    (h : IsAugPartition N beamGroups augs augGroups) {a : α} (ha : a ∈ augs) :
    (augGroups a).card ≤ N := h.2.2 a ha

/-- Group counts across all AUGs sum to `beamGroups.card`. -/
theorem IsAugPartition.card_sum {κ α : Type*} [DecidableEq κ] {N : ℕ}
    {beamGroups : Finset κ} {augs : Finset α} {augGroups : α → Finset κ}
    (h : IsAugPartition N beamGroups augs augGroups) :
    ∑ a ∈ augs, (augGroups a).card = beamGroups.card := by
  rw [← Finset.card_biUnion h.pairwiseDisjoint, h.biUnion_eq]

/-- Total multicast groups in a beam are bounded by `augs.card * N`. -/
theorem IsAugPartition.card_le_mul {κ α : Type*} [DecidableEq κ] {N : ℕ}
    {beamGroups : Finset κ} {augs : Finset α} {augGroups : α → Finset κ}
    (h : IsAugPartition N beamGroups augs augGroups) : beamGroups.card ≤ augs.card * N := by
  rw [← h.card_sum]; simpa using Finset.sum_le_sum fun a ha ↦ h.card_le ha

/-- Any valid AUG partition of a nonempty group set uses at least `augCount beamGroups.card N`
AUGs. -/
theorem IsAugPartition.augCount_le_card {κ α : Type*} [DecidableEq κ] {N : ℕ} (hN : 0 < N)
    {beamGroups : Finset κ} (hb : beamGroups.Nonempty) {augs : Finset α}
    {augGroups : α → Finset κ} (h : IsAugPartition N beamGroups augs augGroups) :
    augCount beamGroups.card N ≤ augs.card := by
  have hmul := h.card_le_mul; rw [augCount_eq_div hb.card_pos hN]
  have h1 : beamGroups.card + N - 1 ≤ augs.card * N + (N - 1) := by omega
  calc (beamGroups.card + N - 1) / N ≤ (augs.card * N + (N - 1)) / N := Nat.div_le_div_right h1
    _ = augs.card + (N - 1) / N := by rw [mul_comm, Nat.mul_add_div hN]
    _ = augs.card := by rw [Nat.div_eq_of_lt (Nat.sub_lt hN zero_lt_one), add_zero]

/-- Constructive existence of an AUG partition of `beamGroups` into `augCount beamGroups.card N`
AUGs whenever `0 < N`. -/
theorem exists_augPartition {κ : Type*} [DecidableEq κ] {N : ℕ} (hN : 0 < N)
    (beamGroups : Finset κ) : ∃ augGroups : Fin (augCount beamGroups.card N) → Finset κ,
      IsAugPartition N beamGroups Finset.univ augGroups := by
  classical
  let e : Fin beamGroups.card ≃ beamGroups := (beamGroups.equivFin).symm
  let A : ℕ := augCount beamGroups.card N
  let augGroups : Fin A → Finset κ := fun a ↦
    (Finset.univ.filter fun i : Fin beamGroups.card ↦ i.val / N = a.val).image fun i ↦ (e i).1
  refine ⟨augGroups, ?_, ?_, ?_⟩
  · ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, augGroups, Finset.mem_image,
      Finset.mem_filter]
    refine ⟨fun ⟨a, ⟨i, _, hEq⟩⟩ ↦ hEq ▸ (e i).2, fun hk ↦ ?_⟩
    let i : Fin beamGroups.card := e.symm ⟨k, hk⟩
    have hi : i.val / N < A := by
      rw [Nat.div_lt_iff_lt_mul hN]; exact lt_of_lt_of_le i.isLt (le_augCount_mul _ hN)
    refine ⟨⟨i.val / N, hi⟩, i, rfl, ?_⟩; simp [i]
  · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [augGroups, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      at hk₁ hk₂
    rcases hk₁ with ⟨i₁, hdiv₁, hk₁⟩; rcases hk₂ with ⟨i₂, hdiv₂, hk₂⟩
    have heq : i₁ = i₂ := e.injective (Subtype.ext (hk₁.trans hk₂.symm))
    apply hne; ext; rw [← hdiv₁, ← hdiv₂, heq]
  · intro a _
    calc (augGroups a).card
          ≤ (Finset.univ.filter fun i : Fin beamGroups.card ↦ i.val / N = a.val).card :=
        Finset.card_image_le
      _ ≤ (Finset.Ico (a.val * N) (a.val * N + N)).card := by
        refine Finset.card_le_card_of_injOn (fun i ↦ i.val) ?_ fun _ _ _ _ h ↦ Fin.ext h
        intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_Ico, Set.mem_Ico]
        have hrem := Nat.div_add_mod i.val N; have hlt := Nat.mod_lt i.val hN
        rw [hi, mul_comm N a.val] at hrem; constructor <;> omega
      _ = N := by simp

/-- Grouping hierarchy of a multi-beam LEO downlink pass: spot beams, per-beam multicast groups,
AUG indices per beam, multicast groups per AUG, and UEs per group. -/
structure AugAssignment (β α κ ι : Type*) where
  /-- Active spot beam indices $\mathcal{M}$. -/
  beams : Finset β
  /-- Set of multicast groups served in each spot beam $m$. -/
  beamGroups : β → Finset κ
  /-- Set of associated user groups (AUGs) $\mathcal{A}_m$ in spot beam $m$. -/
  augs : β → Finset α
  /-- Set of multicast groups $\mathcal{K}_{a,m}$ assigned to AUG $a$ of spot beam $m$. -/
  augGroups : β → α → Finset κ
  /-- Set of single-antenna UEs belonging to group $k$ in AUG $a$ of spot beam $m$. -/
  groupUsers : β → α → κ → Finset ι

/-- Total number of multicast groups across all active spot beams $K = \sum_m K_m$. -/
def totalBeamGroupCount {β α κ ι : Type*} (cfg : AugAssignment β α κ ι) : ℕ :=
  ∑ m ∈ cfg.beams, (cfg.beamGroups m).card

/-- Definitional unfolding of `totalBeamGroupCount`. -/
lemma totalBeamGroupCount_def {β α κ ι : Type*} (cfg : AugAssignment β α κ ι) :
    totalBeamGroupCount cfg = ∑ m ∈ cfg.beams, (cfg.beamGroups m).card := rfl

/-- Finite set of active `(m, a, k)` tuples in an `AugAssignment`. -/
def activeGroupTriples {β α κ ι : Type*} [DecidableEq β] [DecidableEq α] [DecidableEq κ]
    (cfg : AugAssignment β α κ ι) : Finset (β × α × κ) :=
  cfg.beams.biUnion fun m ↦ (cfg.augs m).biUnion fun a ↦ (cfg.augGroups m a).image fun k ↦
    (m, a, k)

/-- Membership characterization for `activeGroupTriples`. -/
@[simp, grind =] lemma mem_activeGroupTriples_iff {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] (cfg : AugAssignment β α κ ι) (x : β × α × κ) :
    x ∈ activeGroupTriples cfg ↔
      x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 := by
  rcases x with ⟨m, a, k⟩
  simp only [activeGroupTriples, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  refine ⟨fun ⟨m', hm', a', ha', k', hk', heq⟩ ↦ ?_,
    fun ⟨hm, ha, hk⟩ ↦ ⟨m, hm, a, ha, k, hk, rfl, rfl, rfl⟩⟩
  rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨hm', ha', hk'⟩

/-- Validity predicate for an AUG assignment with spatial multiplexing capacity `N`. -/
def IsAugAssignment {β α κ ι : Type*} [DecidableEq κ] (N : ℕ)
    (cfg : AugAssignment β α κ ι) : Prop :=
  0 < N ∧ cfg.beams.Nonempty ∧ (∃ m ∈ cfg.beams, (cfg.beamGroups m).Nonempty) ∧
    (∀ m ∈ cfg.beams, IsAugPartition N (cfg.beamGroups m) (cfg.augs m) (cfg.augGroups m)) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      (cfg.groupUsers m a k).Nonempty)

/-- Characterization of `IsAugAssignment`. -/
@[simp, grind =] lemma isAugAssignment_iff {β α κ ι : Type*} [DecidableEq κ] (N : ℕ)
    (cfg : AugAssignment β α κ ι) :
    IsAugAssignment N cfg ↔ 0 < N ∧ cfg.beams.Nonempty ∧
      (∃ m ∈ cfg.beams, (cfg.beamGroups m).Nonempty) ∧
      (∀ m ∈ cfg.beams, IsAugPartition N (cfg.beamGroups m) (cfg.augs m) (cfg.augGroups m)) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        (cfg.groupUsers m a k).Nonempty) := Iff.rfl

/-- Every valid AUG assignment has at least one active `(m, a, k)` triple. -/
theorem IsAugAssignment.activeGroupTriples_nonempty {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι}
    (h : IsAugAssignment N cfg) : (activeGroupTriples cfg).Nonempty := by
  rcases h.2.2.1 with ⟨m, hm, k, hk⟩; have hpart := h.2.2.2.1 m hm
  rw [← hpart.biUnion_eq, Finset.mem_biUnion] at hk; rcases hk with ⟨a, ha, hka⟩
  exact ⟨(m, a, k), (mem_activeGroupTriples_iff cfg (m, a, k)).mpr ⟨hm, ha, hka⟩⟩

/-- Every valid AUG assignment has strictly positive total group count $K > 0$. -/
theorem IsAugAssignment.totalBeamGroupCount_pos {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} (h : IsAugAssignment N cfg) : 0 < totalBeamGroupCount cfg := by
  rcases h.2.2.1 with ⟨m, hm, hmne⟩; rw [totalBeamGroupCount_def]
  exact lt_of_lt_of_le hmne.card_pos
    (Finset.single_le_sum (fun m _ ↦ Nat.zero_le (cfg.beamGroups m).card) hm)

end AugPartitioning

/-! ### Downlink Signal, Interference, SINR, Effective Rate, and Imperfect CSI -/

section DownlinkSinrAndRate

/-- Intra-beam interference signal $\check{I}_m$ experienced by a user in group $k$. -/
noncomputable def intraBeamInterferenceSignal {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) : ℂ :=
  ∑ k' ∈ groups.erase k, ⟪h, w k'⟫_ℂ * s k'

/-- Definitional unfolding of `intraBeamInterferenceSignal`. -/
@[simp, grind =] lemma intraBeamInterferenceSignal_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) :
    intraBeamInterferenceSignal groups k h w s = ∑ k' ∈ groups.erase k, ⟪h, w k'⟫_ℂ * s k' := rfl

/-- Intra-beam interference power $\sum_{k' \in \mathcal{K}_{a,m} \setminus \{k\}}
|\boldsymbol{h}^H \boldsymbol{w}_{k',a,m}|^2$. -/
noncomputable def intraBeamInterferencePower {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k' ∈ groups.erase k, ‖⟪h, w k'⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `intraBeamInterferencePower`. -/
@[simp, grind =] lemma intraBeamInterferencePower_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) :
    intraBeamInterferencePower groups k h w = ∑ k' ∈ groups.erase k, ‖⟪h, w k'⟫_ℂ‖ ^ 2 := rfl

/-- Nonnegativity of `intraBeamInterferencePower`. -/
lemma intraBeamInterferencePower_nonneg {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) : 0 ≤ intraBeamInterferencePower groups k h w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Single-group AUGs experience zero intra-beam interference power. -/
lemma intraBeamInterferencePower_singleton {κ : Type*} [DecidableEq κ] {N : ℕ}
    (k : κ) (h : EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) :
    intraBeamInterferencePower {k} k h w = 0 := by simp [intraBeamInterferencePower_def]

/-- Inter-beam interference power $\hat{I}_m = \eta_m (P_{\sum_{m'}} / B) b_{a,m}$. -/
noncomputable def interBeamInterferencePower (eta pAdj B b : ℝ) : ℝ := eta * (pAdj / B) * b

/-- Definitional unfolding of `interBeamInterferencePower`. -/
@[simp, grind =] lemma interBeamInterferencePower_def (eta pAdj B b : ℝ) :
    interBeamInterferencePower eta pAdj B b = eta * (pAdj / B) * b := rfl

/-- Aggregated inter-beam interference plus noise spectral density
$\hat{I}_{agg} = \eta_m (P_{\sum_{m'}} / B) + N_0$. -/
noncomputable def aggInterferenceDensity (eta pAdj B N0 : ℝ) : ℝ := eta * (pAdj / B) + N0

/-- Definitional unfolding of `aggInterferenceDensity`. -/
@[simp, grind =] lemma aggInterferenceDensity_def (eta pAdj B N0 : ℝ) :
    aggInterferenceDensity eta pAdj B N0 = eta * (pAdj / B) + N0 := rfl

/-- Baseband signal $y_{u,k,a,m}$ received by UE $u$ in group $k$ of AUG $a$. -/
noncomputable def receivedSignal {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) (iInter noise : ℂ) : ℂ :=
  ⟪h, w k⟫_ℂ * s k + intraBeamInterferenceSignal groups k h w s + iInter + noise

/-- Definitional unfolding of `receivedSignal`. -/
@[simp, grind =] lemma receivedSignal_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (s : κ → ℂ) (iInter noise : ℂ) :
    receivedSignal groups k h w s iInter noise =
      ⟪h, w k⟫_ℂ * s k + intraBeamInterferenceSignal groups k h w s + iInter + noise := rfl

private lemma integral_norm_sq_finsetSum_of_indep {Ω α : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Finset α} {f : α → Ω → ℂ}
    (hMem : ∀ i ∈ t, MemLp (f i) 2 μ) (hMean : ∀ i ∈ t, ∫ ω, f i ω ∂μ = 0)
    (hIndep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IndepFun (f i) (f j) μ) :
    ∫ ω, ‖∑ i ∈ t, f i ω‖ ^ 2 ∂μ = ∑ i ∈ t, ∫ ω, ‖f i ω‖ ^ 2 ∂μ := by
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  have hExp : (fun ω ↦ ‖∑ i ∈ t, f i ω‖ ^ 2) =
      fun ω ↦ ∑ i ∈ t, ∑ j ∈ t, (star (f i ω) * f j ω).re := by
    ext ω; rw [hnorm_re, star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum, Complex.re_sum]
  have hOffInt : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Integrable (fun ω ↦ star (f i ω) * f j ω) μ :=
    fun i hi j hj hij ↦ IndepFun.integrable_mul
      ((hIndep i hi j hj hij).comp continuous_star.measurable measurable_id)
      ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hMem i hi)).integrable one_le_two)
      ((hMem j hj).integrable one_le_two)
  have hTermInt : ∀ i ∈ t, ∀ j ∈ t, Integrable (fun ω ↦ (star (f i ω) * f j ω).re) μ :=
    fun i hi j hj ↦ by
      by_cases hij : i = j
      · subst hij
        have hsq : (fun ω ↦ (star (f i ω) * f i ω).re) = fun ω ↦ ‖f i ω‖ ^ 2 := by
          ext ω; exact (hnorm_re (f i ω)).symm
        rw [hsq]; exact (hMem i hi).norm.integrable_sq
      · exact Complex.reCLM.integrable_comp (hOffInt i hi j hj hij)
  have hCrossZero : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∫ ω, (star (f i ω) * f j ω).re ∂μ = 0 := by
    intro i hi j hj hij
    have hStarMem := Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hMem i hi)
    have hProdInd := (hIndep i hi j hj hij).comp continuous_star.measurable measurable_id
    have hProdMean : ∫ ω, star (f i ω) * f j ω ∂μ = 0 := by
      have hmul : μ[(fun ω ↦ star (f i ω)) * f j] = μ[fun ω ↦ star (f i ω)] * μ[f j] :=
        IndepFun.integral_mul_eq_mul_integral hProdInd hStarMem.aestronglyMeasurable
          (hMem j hj).aestronglyMeasurable
      simpa [Pi.mul_apply, hMean j hj] using hmul
    have hre := Complex.reCLM.integral_comp_comm (hOffInt i hi j hj hij)
    change ∫ ω, (star (f i ω) * f j ω).re ∂μ = (∫ ω, star (f i ω) * f j ω ∂μ).re at hre
    rw [hre, hProdMean, Complex.zero_re]
  rw [hExp, integral_finsetSum t fun i hi ↦ integrable_finsetSum t (hTermInt i hi)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum t (hTermInt i hi), Finset.sum_eq_single_of_mem i hi]
  · simp_rw [← hnorm_re]
  · intro j hj hij; exact hCrossZero i hi j hj hij.symm

/-- Second-moment power decomposition of `receivedSignal`: under pairwise independent, zero-mean
unit-power symbols $s_{k'}$, zero-mean inter-beam interference of power $\hat{I}_m$, and zero-mean
AWGN of power $N_0 b_{a,m}$, total received power equals desired signal power plus intra-beam,
inter-beam, and noise powers. -/
theorem receivedSignal_secondMoment {Ω κ : Type*} [DecidableEq κ] {N : ℕ}
    {_mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {groups : Finset κ} {k : κ}
    (hk : k ∈ groups) (h : EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N))
    (eta pAdj B N0 b : ℝ) {s : κ → Ω → ℂ} {iInter noise : Ω → ℂ}
    (hsMem : ∀ k' ∈ groups, MemLp (s k') 2 μ) (hsMean : ∀ k' ∈ groups, ∫ ω, s k' ω ∂μ = 0)
    (hsPow : ∀ k' ∈ groups, ∫ ω, ‖s k' ω‖ ^ 2 ∂μ = 1)
    (hsIndep : (groups : Set κ).Pairwise fun k₁ k₂ ↦ IndepFun (s k₁) (s k₂) μ)
    (hiMem : MemLp iInter 2 μ) (hiMean : ∫ ω, iInter ω ∂μ = 0)
    (hiPow : ∫ ω, ‖iInter ω‖ ^ 2 ∂μ = interBeamInterferencePower eta pAdj B b)
    (hnMem : MemLp noise 2 μ) (hnMean : ∫ ω, noise ω ∂μ = 0)
    (hnPow : ∫ ω, ‖noise ω‖ ^ 2 ∂μ = N0 * b)
    (hsi : ∀ k' ∈ groups, IndepFun (s k') iInter μ)
    (hsn : ∀ k' ∈ groups, IndepFun (s k') noise μ) (hin : IndepFun iInter noise μ) :
    ∫ ω, ‖receivedSignal groups k h w (fun k' ↦ s k' ω) (iInter ω) (noise ω)‖ ^ 2 ∂μ =
      ‖⟪h, w k⟫_ℂ‖ ^ 2 +
        (intraBeamInterferencePower groups k h w + aggInterferenceDensity eta pAdj B N0 * b) := by
  classical
  let terms : Finset (Sum κ Bool) :=
    insert (Sum.inr true) (insert (Sum.inr false) (groups.map ⟨Sum.inl, Sum.inl_injective⟩))
  let g : Sum κ Bool → Ω → ℂ := fun x ω ↦ match x with
    | Sum.inl k' => ⟪h, w k'⟫_ℂ * s k' ω
    | Sum.inr true => iInter ω
    | Sum.inr false => noise ω
  have hMemInl : Sum.inr true ∉ insert (Sum.inr false)
      (groups.map ⟨Sum.inl, Sum.inl_injective⟩) := by simp
  have hMemInr : Sum.inr false ∉ groups.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  have hSumEq : ∀ ω, receivedSignal groups k h w (fun k' ↦ s k' ω) (iInter ω) (noise ω) =
      ∑ x ∈ terms, g x ω := fun ω ↦ by
    rw [Finset.sum_insert hMemInl, Finset.sum_insert hMemInr, Finset.sum_map]
    simp only [g, Function.Embedding.coeFn_mk]
    have hSplit : ∑ k' ∈ groups, ⟪h, w k'⟫_ℂ * s k' ω =
        ⟪h, w k⟫_ℂ * s k ω + ∑ k' ∈ groups.erase k, ⟪h, w k'⟫_ℂ * s k' ω :=
      (Finset.add_sum_erase groups (fun k' ↦ ⟪h, w k'⟫_ℂ * s k' ω) hk).symm
    rw [receivedSignal_def, intraBeamInterferenceSignal_def, hSplit]; ring
  have hgMem : ∀ x ∈ terms, MemLp (g x) 2 μ := by
    rintro (k' | _ | _) hx
    · exact (hsMem k' (by simpa [terms] using hx)).const_mul ⟪h, w k'⟫_ℂ
    · exact hnMem
    · exact hiMem
  have hgMean : ∀ x ∈ terms, ∫ ω, g x ω ∂μ = 0 := by
    rintro (k' | _ | _) hx
    · simp [g, integral_const_mul, hsMean k' (by simpa [terms] using hx)]
    · exact hnMean
    · exact hiMean
  have hgIndep : ∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → IndepFun (g x) (g y) μ := by
    rintro (k₁ | _ | _) hx (k₂ | _ | _) hy hne
    · exact (hsIndep (by simpa [terms] using hx) (by simpa [terms] using hy)
        (fun hEq ↦ hne (congrArg Sum.inl hEq))).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)
    · exact (hsn k₁ (by simpa [terms] using hx)).comp (measurable_const.mul measurable_id)
        measurable_id
    · exact (hsi k₁ (by simpa [terms] using hx)).comp (measurable_const.mul measurable_id)
        measurable_id
    · exact (hsn k₂ (by simpa [terms] using hy)).symm.comp measurable_id
        (measurable_const.mul measurable_id)
    · exact absurd rfl hne
    · exact hin.symm
    · exact (hsi k₂ (by simpa [terms] using hy)).symm.comp measurable_id
        (measurable_const.mul measurable_id)
    · exact hin
    · exact absurd rfl hne
  have hTotal := integral_norm_sq_finsetSum_of_indep hgMem hgMean hgIndep
  simp_rw [← hSumEq] at hTotal
  rw [hTotal, Finset.sum_insert hMemInl, Finset.sum_insert hMemInr, Finset.sum_map]
  simp only [g, Function.Embedding.coeFn_mk]
  have hPowInl : ∑ k' ∈ groups, ∫ ω, ‖⟪h, w k'⟫_ℂ * s k' ω‖ ^ 2 ∂μ =
      ∑ k' ∈ groups, ‖⟪h, w k'⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun k' hk' ↦ by
    simp_rw [norm_mul, mul_pow, integral_const_mul, hsPow k' hk', mul_one]
  rw [hPowInl, hiPow, hnPow, ← Finset.add_sum_erase groups (fun k' ↦ ‖⟪h, w k'⟫_ℂ‖ ^ 2) hk,
    ← intraBeamInterferencePower_def, interBeamInterferencePower_def, aggInterferenceDensity_def]
  ring

/-- Downlink SINR $\gamma_{u,k,a,m}$ of UE $u$ in group $k$ of AUG $a$ under perfect CSI. -/
noncomputable def userSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (iAgg b : ℝ) : ℝ :=
  ‖⟪h, w k⟫_ℂ‖ ^ 2 / (intraBeamInterferencePower groups k h w + iAgg * b)

/-- Definitional unfolding of `userSinr`. -/
@[simp, grind =] lemma userSinr_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (iAgg b : ℝ) :
    userSinr groups k h w iAgg b =
      ‖⟪h, w k⟫_ℂ‖ ^ 2 / (intraBeamInterferencePower groups k h w + iAgg * b) := rfl

/-- Nonnegativity of `userSinr` whenever `0 ≤ iAgg` and `0 ≤ b`. -/
lemma userSinr_nonneg {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) {iAgg b : ℝ} (hi : 0 ≤ iAgg) (hb : 0 ≤ b) :
    0 ≤ userSinr groups k h w iAgg b := by
  rw [userSinr_def]; have hintra := intraBeamInterferencePower_nonneg groups k h w; positivity

/-- For a single-group AUG, intra-beam interference vanishes. -/
theorem userSinr_singleton {κ : Type*} [DecidableEq κ] {N : ℕ}
    (k : κ) (h : EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) (iAgg b : ℝ) :
    userSinr {k} k h w iAgg b = ‖⟪h, w k⟫_ℂ‖ ^ 2 / (iAgg * b) := by simp [userSinr_def]

/-- Effective transmission time fraction $\Phi = 1 - (\tau_{\mathrm{csi}} + \tau_{\mathrm{pro}})
/ \tau_{\mathrm{slot}}$. -/
noncomputable def effectiveTimeFactor (tauCsi tauPro tauSlot : ℝ) : ℝ :=
  1 - (tauCsi + tauPro) / tauSlot

/-- Definitional unfolding of `effectiveTimeFactor`. -/
@[simp, grind =] lemma effectiveTimeFactor_def (tauCsi tauPro tauSlot : ℝ) :
    effectiveTimeFactor tauCsi tauPro tauSlot = 1 - (tauCsi + tauPro) / tauSlot := rfl

/-- Bottleneck SINR $\min_{u \in \mathcal{U}_{k,a,m}} \gamma_{u,k,a,m}$ of multicast group $k$
via `Finset.inf'`. -/
noncomputable def groupMinSinr {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) (iAgg b : ℝ) : ℝ :=
  users.inf' hu fun u ↦ userSinr groups k (h u) w iAgg b

/-- Definitional unfolding of `groupMinSinr`. -/
lemma groupMinSinr_def {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) (iAgg b : ℝ) :
    groupMinSinr users hu groups k h w iAgg b =
      users.inf' hu (fun u ↦ userSinr groups k (h u) w iAgg b) := rfl

/-- Every user's SINR bounds `groupMinSinr` from above. -/
lemma groupMinSinr_le {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    {users : Finset ι} (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N))
    (iAgg b : ℝ) {u : ι} (hmem : u ∈ users) :
    groupMinSinr users hu groups k h w iAgg b ≤ userSinr groups k (h u) w iAgg b :=
  Finset.inf'_le (fun v ↦ userSinr groups k (h v) w iAgg b) hmem

/-- Universal lower bound characterization for `groupMinSinr`. -/
theorem le_groupMinSinr_iff {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    {users : Finset ι} (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) (iAgg b γ : ℝ) :
    γ ≤ groupMinSinr users hu groups k h w iAgg b ↔
      ∀ u ∈ users, γ ≤ userSinr groups k (h u) w iAgg b :=
  Finset.le_inf'_iff hu (fun u ↦ userSinr groups k (h u) w iAgg b)

/-- Nonnegativity of `groupMinSinr` whenever `0 ≤ iAgg` and `0 ≤ b`. -/
lemma groupMinSinr_nonneg {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N))
    {iAgg b : ℝ} (hi : 0 ≤ iAgg) (hb : 0 ≤ b) :
    0 ≤ groupMinSinr users hu groups k h w iAgg b :=
  (le_groupMinSinr_iff hu groups k h w iAgg b 0).mpr fun u _ ↦
    userSinr_nonneg groups k (h u) w hi hb

/-- Effective multicast transmission rate $R_{k,a,m} = \Phi b_{a,m} \log_2(1 + \min_u
\gamma_{u,k,a,m})$. -/
noncomputable def groupEffectiveRate {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) (phi iAgg b : ℝ) : ℝ :=
  phi * b * Real.logb 2 (1 + groupMinSinr users hu groups k h w iAgg b)

/-- Definitional unfolding of `groupEffectiveRate`. -/
lemma groupEffectiveRate_def {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N)) (phi iAgg b : ℝ) :
    groupEffectiveRate users hu groups k h w phi iAgg b =
      phi * b * Real.logb 2 (1 + groupMinSinr users hu groups k h w iAgg b) := rfl

/-- Nonnegativity of `groupEffectiveRate` under nonnegative parameters. -/
lemma groupEffectiveRate_nonneg {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N))
    {phi iAgg b : ℝ} (hphi : 0 ≤ phi) (hi : 0 ≤ iAgg) (hb : 0 ≤ b) :
    0 ≤ groupEffectiveRate users hu groups k h w phi iAgg b := by
  rw [groupEffectiveRate_def]; have hmin := groupMinSinr_nonneg users hu groups k h w hi hb
  exact mul_nonneg (mul_nonneg hphi hb) (Real.logb_nonneg one_lt_two (by linarith))

/-- Positivity of `groupEffectiveRate` when `0 < phi`, `0 < b`, and `0 < groupMinSinr`. -/
theorem groupEffectiveRate_pos {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (hu : users.Nonempty) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (w : κ → EuclideanSpace ℂ (Fin N))
    {phi iAgg b : ℝ} (hphi : 0 < phi) (hb : 0 < b)
    (hmin : 0 < groupMinSinr users hu groups k h w iAgg b) :
    0 < groupEffectiveRate users hu groups k h w phi iAgg b := by
  rw [groupEffectiveRate_def]
  exact mul_pos (mul_pos hphi hb) (Real.logb_pos one_lt_two (by linarith))

/-- Strict monotonicity of `phi * b * log₂(1 + γ)` in bandwidth `b` for fixed `γ > 0`. -/
theorem rate_strictMono_bandwidth_of_fixed_sinr {phi γ b₁ b₂ : ℝ}
    (hphi : 0 < phi) (hγ : 0 < γ) (hb : b₁ < b₂) :
    phi * b₁ * Real.logb 2 (1 + γ) < phi * b₂ * Real.logb 2 (1 + γ) := by
  have hpl : 0 < phi * Real.logb 2 (1 + γ) := mul_pos hphi (Real.logb_pos one_lt_two (by linarith))
  nlinarith

/-- Monotonicity of `phi * b * log₂(1 + γ)` in the nonnegative SINR argument `γ`. -/
theorem rate_mono_sinr {phi b γ₁ γ₂ : ℝ} (hphi : 0 ≤ phi) (hb : 0 ≤ b)
    (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    phi * b * Real.logb 2 (1 + γ₁) ≤ phi * b * Real.logb 2 (1 + γ₂) :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith))
    (mul_nonneg hphi hb)

/-- Estimation-error interference power $\sum_{k' \in \mathcal{K}_{a,m}} \sigma_e^2
\|\boldsymbol{w}_{k',a,m}\|^2$ under imperfect CSI. -/
noncomputable def csiErrorInterferencePower {κ : Type*} {N : ℕ}
    (groups : Finset κ) (w : κ → EuclideanSpace ℂ (Fin N)) (sigmaESq : ℝ) : ℝ :=
  ∑ k' ∈ groups, sigmaESq * ‖w k'‖ ^ 2

/-- Definitional unfolding of `csiErrorInterferencePower`. -/
@[simp, grind =] lemma csiErrorInterferencePower_def {κ : Type*} {N : ℕ}
    (groups : Finset κ) (w : κ → EuclideanSpace ℂ (Fin N)) (sigmaESq : ℝ) :
    csiErrorInterferencePower groups w sigmaESq = ∑ k' ∈ groups, sigmaESq * ‖w k'‖ ^ 2 := rfl

/-- Nonnegativity of `csiErrorInterferencePower` when `0 ≤ sigmaESq`. -/
lemma csiErrorInterferencePower_nonneg {κ : Type*} {N : ℕ}
    (groups : Finset κ) (w : κ → EuclideanSpace ℂ (Fin N)) {sigmaESq : ℝ} (hσ : 0 ≤ sigmaESq) :
    0 ≤ csiErrorInterferencePower groups w sigmaESq :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg hσ (sq_nonneg _)

/-- Downlink SINR under imperfect CSI with channel estimation error variance `sigmaESq`. -/
noncomputable def imperfectCsiSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (sigmaESq iAgg b : ℝ) : ℝ :=
  ‖⟪h, w k⟫_ℂ‖ ^ 2 / (intraBeamInterferencePower groups k h w +
    csiErrorInterferencePower groups w sigmaESq + iAgg * b)

/-- Definitional unfolding of `imperfectCsiSinr`. -/
@[simp, grind =] lemma imperfectCsiSinr_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) (sigmaESq iAgg b : ℝ) :
    imperfectCsiSinr groups k h w sigmaESq iAgg b = ‖⟪h, w k⟫_ℂ‖ ^ 2 /
      (intraBeamInterferencePower groups k h w +
        csiErrorInterferencePower groups w sigmaESq + iAgg * b) := rfl

/-- Imperfect-CSI SINR never exceeds perfect-CSI SINR when `0 ≤ sigmaESq` and `0 < iAgg * b`. -/
theorem imperfectCsiSinr_le_userSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) {sigmaESq iAgg b : ℝ}
    (hσ : 0 ≤ sigmaESq) (hib : 0 < iAgg * b) :
    imperfectCsiSinr groups k h w sigmaESq iAgg b ≤ userSinr groups k h w iAgg b := by
  rw [imperfectCsiSinr_def, userSinr_def]
  have hintra := intraBeamInterferencePower_nonneg groups k h w
  have herr := csiErrorInterferencePower_nonneg groups w hσ
  have hden : 0 < intraBeamInterferencePower groups k h w + iAgg * b := by linarith
  gcongr; linarith

/-- Strict SINR degradation under positive CSI estimation error, nonzero signal gain, and
nonzero precoder in the group. -/
theorem imperfectCsiSinr_lt_userSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    {groups : Finset κ} {k : κ} (hk : k ∈ groups) (h : EuclideanSpace ℂ (Fin N))
    (w : κ → EuclideanSpace ℂ (Fin N)) {sigmaESq iAgg b : ℝ}
    (hσ : 0 < sigmaESq) (hib : 0 < iAgg * b) (hSig : ⟪h, w k⟫_ℂ ≠ 0) (hw : w k ≠ 0) :
    imperfectCsiSinr groups k h w sigmaESq iAgg b < userSinr groups k h w iAgg b := by
  rw [imperfectCsiSinr_def, userSinr_def]
  have hintra := intraBeamInterferencePower_nonneg groups k h w
  have herrTerm : 0 < sigmaESq * ‖w k‖ ^ 2 := mul_pos hσ (pow_pos (norm_pos_iff.mpr hw) 2)
  have herr : 0 < csiErrorInterferencePower groups w sigmaESq := by
    rw [csiErrorInterferencePower_def]
    exact lt_of_lt_of_le herrTerm (Finset.single_le_sum (f := fun k' ↦ sigmaESq * ‖w k'‖ ^ 2)
      (fun _ _ ↦ mul_nonneg hσ.le (sq_nonneg _)) hk)
  have hnum : 0 < ‖⟪h, w k⟫_ℂ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hSig) 2
  have hden : 0 < intraBeamInterferencePower groups k h w + iAgg * b := by linarith
  gcongr; linarith

end DownlinkSinrAndRate

/-! ### Caching, Backhaul Delay, Delivery Latency, and Problem $\mathcal{P}$ -/

section LatencyAndProblemFormulation

/-- Backhaul transmission and propagation delay $\Pi_k = (1 - \mu_k) q_k / R_{BH} + D_0 / c$. -/
noncomputable def backhaulDelay (mu q rBH d0 c : ℝ) : ℝ := (1 - mu) * q / rBH + d0 / c

/-- Definitional unfolding of `backhaulDelay`. -/
@[simp, grind =] lemma backhaulDelay_def (mu q rBH d0 c : ℝ) :
    backhaulDelay mu q rBH d0 c = (1 - mu) * q / rBH + d0 / c := rfl

/-- Full caching (`μ = 1`) eliminates backhaul transmission delay, leaving $D_0 / c$. -/
lemma backhaulDelay_one (q rBH d0 c : ℝ) :
    backhaulDelay 1 q rBH d0 c = d0 / c := by simp

/-- Zero caching (`μ = 0`) incurs full backhaul transmission plus propagation delay. -/
lemma backhaulDelay_zero (q rBH d0 c : ℝ) :
    backhaulDelay 0 q rBH d0 c = q / rBH + d0 / c := by simp

/-- Nonnegativity of `backhaulDelay` for `μ ≤ 1` and nonnegative parameters. -/
lemma backhaulDelay_nonneg {mu q rBH d0 c : ℝ} (hmu : mu ≤ 1) (hq : 0 ≤ q) (hr : 0 ≤ rBH)
    (hd : 0 ≤ d0) (hc : 0 ≤ c) : 0 ≤ backhaulDelay mu q rBH d0 c := by
  rw [backhaulDelay_def]; have h1 : 0 ≤ 1 - mu := sub_nonneg.mpr hmu; positivity

/-- Increasing the cached fraction reduces or preserves backhaul delay. -/
theorem backhaulDelay_antitone_cache {mu₁ mu₂ q rBH d0 c : ℝ} (hq : 0 ≤ q) (hr : 0 < rBH)
    (hle : mu₁ ≤ mu₂) : backhaulDelay mu₂ q rBH d0 c ≤ backhaulDelay mu₁ q rBH d0 c := by
  rw [backhaulDelay_def, backhaulDelay_def]; gcongr

/-- Increasing the cached fraction strictly reduces backhaul delay when file size is positive. -/
theorem backhaulDelay_strictAnti_cache {mu₁ mu₂ q rBH d0 c : ℝ} (hq : 0 < q) (hr : 0 < rBH)
    (hlt : mu₁ < mu₂) : backhaulDelay mu₂ q rBH d0 c < backhaulDelay mu₁ q rBH d0 c := by
  rw [backhaulDelay_def, backhaulDelay_def]; gcongr

/-- Increasing the backhaul transmission rate reduces or preserves backhaul delay. -/
theorem backhaulDelay_antitone_rate {mu q rBH₁ rBH₂ d0 c : ℝ} (hmu : mu ≤ 1) (hq : 0 ≤ q)
    (hr₁ : 0 < rBH₁) (hle : rBH₁ ≤ rBH₂) :
    backhaulDelay mu q rBH₂ d0 c ≤ backhaulDelay mu q rBH₁ d0 c := by
  rw [backhaulDelay_def, backhaulDelay_def]
  have hnum : 0 ≤ (1 - mu) * q := mul_nonneg (sub_nonneg.mpr hmu) hq; gcongr

/-- Maximum slant distance $D_k = \max_{u \in \mathcal{U}_{k,a,m}} D_u$ via `Finset.sup'`. -/
noncomputable def groupSlantDistance {ι : Type*} (users : Finset ι) (hu : users.Nonempty)
    (D : ι → ℝ) : ℝ := users.sup' hu D

/-- Each user's slant distance is at most `groupSlantDistance`. -/
lemma le_groupSlantDistance {ι : Type*} {users : Finset ι} (hu : users.Nonempty)
    (D : ι → ℝ) {u : ι} (hmem : u ∈ users) : D u ≤ groupSlantDistance users hu D :=
  Finset.le_sup' D hmem

/-- End-to-end delivery latency $\max(q_k / R_{k,a,m} + D_k / c, \Pi_k)$ for a group. -/
noncomputable def groupDeliveryLatency (q R dK c piK : ℝ) : ℝ := max (q / R + dK / c) piK

/-- Definitional unfolding of `groupDeliveryLatency`. -/
@[simp, grind =] lemma groupDeliveryLatency_def (q R dK c piK : ℝ) :
    groupDeliveryLatency q R dK c piK = max (q / R + dK / c) piK := rfl

/-- Access-link delay bounds `groupDeliveryLatency` from below. -/
lemma accessDelay_le_groupDeliveryLatency (q R dK c piK : ℝ) :
    q / R + dK / c ≤ groupDeliveryLatency q R dK c piK := le_max_left _ _

/-- Backhaul delay bounds `groupDeliveryLatency` from below. -/
lemma backhaulDelay_le_groupDeliveryLatency (q R dK c piK : ℝ) :
    piK ≤ groupDeliveryLatency q R dK c piK := le_max_right _ _

/-- Higher effective multicast rate reduces or preserves group delivery latency. -/
theorem groupDeliveryLatency_antitone_rate {q R₁ R₂ dK c piK : ℝ} (hq : 0 ≤ q) (hR₁ : 0 < R₁)
    (hle : R₁ ≤ R₂) : groupDeliveryLatency q R₂ dK c piK ≤ groupDeliveryLatency q R₁ dK c piK := by
  rw [groupDeliveryLatency_def, groupDeliveryLatency_def]
  exact max_le_max_right piK (add_le_add_left (div_le_div_of_nonneg_left hq hR₁ hle) (dK / c))

/-- Downlink channel state, interference/noise density, effective time factor, and global radio
budgets for Problem $\mathcal{P}$. -/
structure LinkConfig (β α κ ι : Type*) (N : ℕ) where
  /-- Downlink channel vector $\boldsymbol{h}_{u,k,a,m} \in \mathbb{C}^N$. -/
  channel : β → α → κ → ι → EuclideanSpace ℂ (Fin N)
  /-- Aggregate inter-beam interference and noise density $\hat{I}_{agg, m}$. -/
  iAgg : β → ℝ
  /-- Effective transmission time fraction $\Phi$. -/
  phi : ℝ
  /-- Available frequency bandwidth $B$ per spot beam. -/
  totalBandwidth : ℝ
  /-- Total satellite transmit power budget $P_{\sum}$. -/
  totalPower : ℝ
  /-- Total service coverage area $A_{\sum}$. -/
  totalArea : ℝ
  /-- Minimum per-group QoS data rate $R_{\mathrm{req}}$. -/
  minRateReq : ℝ

/-- Caching, file-size, slant-distance, and backhaul parameters for Problem $\mathcal{P}$. -/
structure BackhaulConfig (κ ι : Type*) where
  /-- Content file size $q_k$. -/
  fileSize : κ → ℝ
  /-- Fraction $\mu_k \in [0, 1]$ of file $k$ cached onboard the LEO satellite. -/
  cacheFraction : κ → ℝ
  /-- Slant distance $D_u$ between the LEO satellite and UE $u$. -/
  userSlantDist : ι → ℝ
  /-- Slant distance $D_0$ between the gateway and the LEO satellite. -/
  gwSlantDist : ℝ
  /-- Backhaul transmission rate $R_{BH}$. -/
  backhaulRate : ℝ
  /-- Speed of light $c$. -/
  speedOfLight : ℝ

/-- Decision variables $(\boldsymbol{w}, \boldsymbol{b}, \boldsymbol{r})$ of Problem
$\mathcal{P}$: multicast precoding vectors, AUG bandwidth allocations, and spot beam radii. -/
structure ResourceAllocation (β α κ : Type*) (N : ℕ) where
  /-- Multicast precoding vector $\boldsymbol{w}_{k,a,m} \in \mathbb{C}^N$. -/
  precoder : β → α → κ → EuclideanSpace ℂ (Fin N)
  /-- Frequency bandwidth $b_{a,m}$ allocated to AUG $a$ in spot beam $m$. -/
  bandwidth : β → α → ℝ
  /-- Coverage radius $r_m$ of circular spot beam $m$. -/
  beamRadius : β → ℝ

/-- Positivity and physical regularity conditions on `LinkConfig`. -/
def IsRegularLinkConfig {β α κ ι : Type*} {N : ℕ} (cfg : AugAssignment β α κ ι)
    (link : LinkConfig β α κ ι N) : Prop :=
  (∀ m ∈ cfg.beams, 0 < link.iAgg m) ∧ 0 < link.phi ∧ link.phi ≤ 1 ∧ 0 < link.totalBandwidth ∧
    0 < link.totalPower ∧ 0 < link.totalArea ∧ 0 < link.minRateReq

/-- Characterization of `IsRegularLinkConfig`. -/
@[simp, grind =] lemma isRegularLinkConfig_iff {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N) :
    IsRegularLinkConfig cfg link ↔ (∀ m ∈ cfg.beams, 0 < link.iAgg m) ∧ 0 < link.phi ∧
      link.phi ≤ 1 ∧ 0 < link.totalBandwidth ∧ 0 < link.totalPower ∧ 0 < link.totalArea ∧
      0 < link.minRateReq := Iff.rfl

/-- Positivity and cache-fraction interval conditions on `BackhaulConfig`. -/
def IsRegularBackhaulConfig {β α κ ι : Type*} (cfg : AugAssignment β α κ ι)
    (bh : BackhaulConfig κ ι) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < bh.fileSize k) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      bh.cacheFraction k ∈ Set.Icc 0 1) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
      0 < bh.userSlantDist u) ∧ 0 < bh.gwSlantDist ∧ 0 < bh.backhaulRate ∧ 0 < bh.speedOfLight

/-- Characterization of `IsRegularBackhaulConfig`. -/
@[simp, grind =] lemma isRegularBackhaulConfig_iff {β α κ ι : Type*}
    (cfg : AugAssignment β α κ ι) (bh : BackhaulConfig κ ι) :
    IsRegularBackhaulConfig cfg bh ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < bh.fileSize k) ∧
        (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
          bh.cacheFraction k ∈ Set.Icc 0 1) ∧
        (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
          0 < bh.userSlantDist u) ∧ 0 < bh.gwSlantDist ∧ 0 < bh.backhaulRate ∧
          0 < bh.speedOfLight := Iff.rfl

/-- Feasibility of a resource allocation $(\boldsymbol{w}, \boldsymbol{b}, \boldsymbol{r})$ for
Problem $\mathcal{P}$. -/
def IsMainProblemFeasible {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alloc : ResourceAllocation β α κ N) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < alloc.bandwidth m a) ∧
    (∀ m ∈ cfg.beams, 0 < alloc.beamRadius m) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      ∃ hu : (cfg.groupUsers m a k).Nonempty,
        link.minRateReq ≤ groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
          (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m)
          (alloc.bandwidth m a)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖alloc.precoder m a k‖ ^ 2) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, alloc.bandwidth m a) ≤ link.totalBandwidth) ∧
    link.totalArea ≤ ∑ m ∈ cfg.beams, Real.pi * alloc.beamRadius m ^ 2

/-- Characterization of `IsMainProblemFeasible`. -/
@[simp, grind =] lemma isMainProblemFeasible_iff {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alloc : ResourceAllocation β α κ N) :
    IsMainProblemFeasible cfg link alloc ↔ (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      0 < alloc.bandwidth m a) ∧ (∀ m ∈ cfg.beams, 0 < alloc.beamRadius m) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        ∃ hu : (cfg.groupUsers m a k).Nonempty, link.minRateReq ≤
          groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
            (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m)
            (alloc.bandwidth m a)) ∧ (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m,
          ∑ k ∈ cfg.augGroups m a, ‖alloc.precoder m a k‖ ^ 2) ≤ link.totalPower *
          ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, alloc.bandwidth m a) ≤ link.totalBandwidth) ∧
      link.totalArea ≤ ∑ m ∈ cfg.beams, Real.pi * alloc.beamRadius m ^ 2 := Iff.rfl

/-- Total precoding transmit power summed over all active spot beams, AUGs, and groups never
exceeds the satellite total power budget $P_{\sum}$. -/
theorem IsMainProblemFeasible.totalPower_le {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} (hAssign : IsAugAssignment N cfg)
    {link : LinkConfig β α κ ι N} {alloc : ResourceAllocation β α κ N}
    (hFeas : IsMainProblemFeasible cfg link alloc) :
    (∑ m ∈ cfg.beams, ∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖alloc.precoder m a k‖ ^ 2) ≤
      link.totalPower := by
  have hKpos : (0 : ℝ) < totalBeamGroupCount cfg :=
    Nat.cast_pos.mpr hAssign.totalBeamGroupCount_pos
  calc ∑ m ∈ cfg.beams, ∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, ‖alloc.precoder m a k‖ ^ 2
      ≤ ∑ m ∈ cfg.beams, link.totalPower * ((cfg.beamGroups m).card : ℝ) /
          (totalBeamGroupCount cfg : ℝ) := Finset.sum_le_sum fun m hm ↦ hFeas.2.2.2.1 m hm
    _ = link.totalPower * (∑ m ∈ cfg.beams, ((cfg.beamGroups m).card : ℝ)) /
          (totalBeamGroupCount cfg : ℝ) := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, Finset.sum_div]
    _ = link.totalPower := by
        rw [← Nat.cast_sum, ← totalBeamGroupCount_def, mul_div_cancel_right₀ _ hKpos.ne']

/-- Every active multicast group in a feasible regular allocation attains strictly positive
effective rate. -/
theorem IsMainProblemFeasible.rate_pos {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {alloc : ResourceAllocation β α κ N} (hLink : IsRegularLinkConfig cfg link)
    (hFeas : IsMainProblemFeasible cfg link alloc) {m : β} (hm : m ∈ cfg.beams)
    {a : α} (ha : a ∈ cfg.augs m) {k : κ} (hk : k ∈ cfg.augGroups m a)
    (hu : (cfg.groupUsers m a k).Nonempty) :
    0 < groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m) (alloc.bandwidth m a) := by
  obtain ⟨_, hRate⟩ := hFeas.2.2.1 m hm a ha k hk; exact lt_of_lt_of_le hLink.2.2.2.2.2.2 hRate

/-- Delivery latency of an active `(m, a, k)` group triple. -/
noncomputable def activeTripleLatency {β α κ ι : Type*} [DecidableEq κ] {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N) (bh : BackhaulConfig κ ι)
    (alloc : ResourceAllocation β α κ N) (m : β) (a : α) (k : κ)
    (hu : (cfg.groupUsers m a k).Nonempty) : ℝ :=
  groupDeliveryLatency (bh.fileSize k)
    (groupEffectiveRate (cfg.groupUsers m a k) hu (cfg.augGroups m a) k
      (link.channel m a k) (alloc.precoder m a) link.phi (link.iAgg m) (alloc.bandwidth m a))
    (groupSlantDistance (cfg.groupUsers m a k) hu bh.userSlantDist) bh.speedOfLight
    (backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
      bh.backhaulRate bh.gwSlantDist bh.speedOfLight)

/-- Worst-case end-to-end content delivery latency $t(\boldsymbol{w}, \boldsymbol{b},
\boldsymbol{r}, \boldsymbol{K})$ over all active triples via `Finset.sup'`. -/
noncomputable def worstCaseDeliveryLatency {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (bh : BackhaulConfig κ ι) (alloc : ResourceAllocation β α κ N)
    (hActive : (activeGroupTriples cfg).Nonempty) (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) : ℝ :=
  (activeGroupTriples cfg).sup' hActive fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      activeTripleLatency cfg link bh alloc x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0

/-- Every active group's delivery latency is bounded above by `worstCaseDeliveryLatency`. -/
theorem groupDeliveryLatency_le_worstCaseDeliveryLatency {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι)
    (link : LinkConfig β α κ ι N) (bh : BackhaulConfig κ ι) (alloc : ResourceAllocation β α κ N)
    (hActive : (activeGroupTriples cfg).Nonempty) (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    {m : β} (hm : m ∈ cfg.beams) {a : α} (ha : a ∈ cfg.augs m)
    {k : κ} (hk : k ∈ cfg.augGroups m a) :
    activeTripleLatency cfg link bh alloc m a k (hUsers m hm a ha k hk) ≤
      worstCaseDeliveryLatency cfg link bh alloc hActive hUsers := by
  rw [worstCaseDeliveryLatency]
  have hle := Finset.le_sup' (f := fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      activeTripleLatency cfg link bh alloc x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0)
    ((mem_activeGroupTriples_iff cfg (m, a, k)).mpr ⟨hm, ha, hk⟩)
  dsimp only at hle; split_ifs at hle with hmem'
  · exact hle
  · exact absurd ⟨hm, ha, hk⟩ hmem'

/-- Universal upper bound on `worstCaseDeliveryLatency`. -/
theorem worstCaseDeliveryLatency_le_of_forall {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (bh : BackhaulConfig κ ι) (alloc : ResourceAllocation β α κ N)
    (hActive : (activeGroupTriples cfg).Nonempty) (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty) {T : ℝ}
    (hBound : ∀ (m : β) (hm : m ∈ cfg.beams) (a : α) (ha : a ∈ cfg.augs m)
      (k : κ) (hk : k ∈ cfg.augGroups m a),
      activeTripleLatency cfg link bh alloc m a k (hUsers m hm a ha k hk) ≤ T) :
    worstCaseDeliveryLatency cfg link bh alloc hActive hUsers ≤ T := by
  rw [worstCaseDeliveryLatency, Finset.sup'_le_iff]
  rintro ⟨m, a, k⟩ hmak
  have hmem := (mem_activeGroupTriples_iff cfg (m, a, k)).mp hmak
  dsimp only; split_ifs with hmem'
  · exact hBound m hmem.1 a hmem.2.1 k hmem.2.2
  · exact absurd hmem hmem'

/-- Strict positivity of `worstCaseDeliveryLatency` under regular backhaul parameters. -/
theorem worstCaseDeliveryLatency_pos {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (bh : BackhaulConfig κ ι) (alloc : ResourceAllocation β α κ N)
    (hActive : (activeGroupTriples cfg).Nonempty) (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hBh : IsRegularBackhaulConfig cfg bh) :
    0 < worstCaseDeliveryLatency cfg link bh alloc hActive hUsers := by
  have hActive' := hActive; obtain ⟨⟨m, a, k⟩, hmak⟩ := hActive'
  have hmem := (mem_activeGroupTriples_iff cfg (m, a, k)).mp hmak
  have hmu := hBh.2.1 m hmem.1 a hmem.2.1 k hmem.2.2
  have hq := hBh.1 m hmem.1 a hmem.2.1 k hmem.2.2
  have hpi : 0 < backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
      bh.backhaulRate bh.gwSlantDist bh.speedOfLight := by
    rw [backhaulDelay_def]
    have h1 : 0 ≤ (1 - bh.cacheFraction k) * bh.fileSize k / bh.backhaulRate :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hmu.2) hq.le) hBh.2.2.2.2.1.le
    have h2 : 0 < bh.gwSlantDist / bh.speedOfLight := div_pos hBh.2.2.2.1 hBh.2.2.2.2.2; linarith
  exact lt_of_lt_of_le (lt_of_lt_of_le hpi (backhaulDelay_le_groupDeliveryLatency _ _ _ _ _))
    (groupDeliveryLatency_le_worstCaseDeliveryLatency cfg link bh alloc hActive hUsers
      hmem.1 hmem.2.1 hmem.2.2)

/-- Feasibility upper bound on `worstCaseDeliveryLatency` whenever file sizes, slant distances,
and backhaul delays are uniformly bounded by `qMax`, `dMax`, and `piMax`. -/
theorem IsMainProblemFeasible.worstCaseDeliveryLatency_le {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι}
    {link : LinkConfig β α κ ι N} {bh : BackhaulConfig κ ι} {alloc : ResourceAllocation β α κ N}
    (hActive : (activeGroupTriples cfg).Nonempty) (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m,
      ∀ k ∈ cfg.augGroups m a, (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hFeas : IsMainProblemFeasible cfg link alloc) {qMax dMax piMax : ℝ}
    (hq : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, bh.fileSize k ≤ qMax)
    (hd : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, ∀ u ∈ cfg.groupUsers m a k,
      bh.userSlantDist u ≤ dMax)
    (hpi : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
        bh.backhaulRate bh.gwSlantDist bh.speedOfLight ≤ piMax) :
    worstCaseDeliveryLatency cfg link bh alloc hActive hUsers ≤
      max (qMax / link.minRateReq + dMax / bh.speedOfLight) piMax := by
  refine worstCaseDeliveryLatency_le_of_forall cfg link bh alloc hActive hUsers
    fun m hm a ha k hk ↦ ?_
  obtain ⟨_, hRate⟩ := hFeas.2.2.1 m hm a ha k hk
  have hReqPos := hLink.2.2.2.2.2.2; have hcPos := hBh.2.2.2.2.2
  have hqPos := hBh.1 m hm a ha k hk; have hqLe := hq m hm a ha k hk
  have hdLe : groupSlantDistance (cfg.groupUsers m a k) (hUsers m hm a ha k hk)
      bh.userSlantDist ≤ dMax := Finset.sup'_le _ _ fun u huMem ↦ hd m hm a ha k hk u huMem
  have hRpos := hFeas.rate_pos hLink hm ha hk (hUsers m hm a ha k hk)
  rw [activeTripleLatency, groupDeliveryLatency_def]
  refine max_le_max (add_le_add ?_ (div_le_div_of_nonneg_right hdLe hcPos.le))
    (hpi m hm a ha k hk)
  exact le_trans (div_le_div_of_nonneg_right hqLe hRpos.le)
    (div_le_div_of_nonneg_left (hqPos.le.trans hqLe) hReqPos hRate)

/-- Non-vacuity witness: an explicit 2-beam, 2-stream, 5-group, 3-AUG, multi-user configuration
jointly satisfying `IsAugAssignment`, `IsRegularLinkConfig`, `IsRegularBackhaulConfig`, and
`IsMainProblemFeasible` with orthogonal precoders and bounded delivery latency. -/
theorem exists_nontrivial_mainProblemFeasible :
    ∃ (cfg : AugAssignment (Fin 2) (Fin 2) (Fin 5) (Fin 6))
      (link : LinkConfig (Fin 2) (Fin 2) (Fin 5) (Fin 6) 2)
      (bh : BackhaulConfig (Fin 5) (Fin 6)) (alloc : ResourceAllocation (Fin 2) (Fin 2) (Fin 5) 2),
      IsAugAssignment 2 cfg ∧ IsRegularLinkConfig cfg link ∧
      IsRegularBackhaulConfig cfg bh ∧ IsMainProblemFeasible cfg link alloc ∧
      totalBeamGroupCount cfg = 5 := by
  let cfg : AugAssignment (Fin 2) (Fin 2) (Fin 5) (Fin 6) :=
    { beams := Finset.univ, beamGroups := fun m ↦ if m = 0 then {0, 1} else {2, 3, 4},
      augs := fun m ↦ if m = 0 then {0} else Finset.univ,
      augGroups := fun m a ↦ if m = 0 then {0, 1} else if a = 0 then {2, 3} else {4},
      groupUsers := fun _ _ k ↦ if k = 0 then {0, 1} else {⟨k.val + 1, by omega⟩} }
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let chVec : Fin 5 → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k.val % 2 = 0 then b 0 else b 1
  let link : LinkConfig (Fin 2) (Fin 2) (Fin 5) (Fin 6) 2 :=
    { channel := fun _ _ k _ ↦ chVec k, iAgg := fun _ ↦ 1, phi := 1,
      totalBandwidth := 4, totalPower := 10, totalArea := 100, minRateReq := 1 / 2 }
  let bh : BackhaulConfig (Fin 5) (Fin 6) :=
    { fileSize := fun _ ↦ 10, cacheFraction := fun k ↦ if k = 0 then 1 else 1 / 2,
      userSlantDist := fun _ ↦ 600, gwSlantDist := 700, backhaulRate := 5, speedOfLight := 300 }
  let alloc : ResourceAllocation (Fin 2) (Fin 2) (Fin 5) 2 :=
    { precoder := fun _ _ k ↦ chVec k, bandwidth := fun _ _ ↦ 1, beamRadius := fun _ ↦ 10 }
  have hAssign : IsAugAssignment 2 cfg := by
    refine ⟨by decide, Finset.univ_nonempty, ⟨0, Finset.mem_univ 0, ⟨0, by decide⟩⟩, ?_, ?_⟩
    · intro m _; fin_cases m
      · refine ⟨by ext k; simp [cfg], ?_, fun a ha ↦ ?_⟩
        · intro a₁ ha₁ a₂ ha₂ hne
          have h1 : a₁ = 0 := by simpa [cfg] using ha₁
          have h2 : a₂ = 0 := by simpa [cfg] using ha₂
          exact absurd (h1.trans h2.symm) hne
        · have ha0 : a = 0 := by simpa [cfg] using ha
          subst ha0; simp [cfg]
      · refine ⟨by ext k; fin_cases k <;> simp [cfg], ?_, fun a _ ↦ ?_⟩
        · intro a₁ _ a₂ _ hne; fin_cases a₁ <;> fin_cases a₂ <;>
            first | exact absurd rfl hne | (dsimp only [cfg]; decide)
        · fin_cases a <;> simp [cfg]
    · intro m _ a _ k _; fin_cases k <;> simp [cfg]
  have hRegLink : IsRegularLinkConfig cfg link := by
    refine ⟨fun _ _ ↦ by norm_num [link], by norm_num [link], by norm_num [link],
      by norm_num [link], by norm_num [link], by norm_num [link], by norm_num [link]⟩
  have hRegBh : IsRegularBackhaulConfig cfg bh := by
    refine ⟨fun _ _ _ _ _ _ ↦ by norm_num [bh], fun _ _ _ _ k _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ ↦ by norm_num [bh], by norm_num [bh], by norm_num [bh],
      by norm_num [bh]⟩
    fin_cases k <;> simp [bh] <;> norm_num
  have hb_orth := orthonormal_iff_ite.mp b.orthonormal
  have hch_norm : ∀ k : Fin 5, ‖chVec k‖ ^ 2 = 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0 <;> simp [chVec, hk, b.orthonormal.1]
  have hch_inner : ∀ k : Fin 5, ‖⟪chVec k, chVec k⟫_ℂ‖ ^ 2 = 1 := fun k ↦ by
    by_cases hk : k.val % 2 = 0 <;> simp [chVec, hk]
  have hch_orth : ∀ k₁ k₂ : Fin 5, k₁.val % 2 ≠ k₂.val % 2 →
      ‖⟪chVec k₁, chVec k₂⟫_ℂ‖ ^ 2 = 0 := by
    intro k₁ k₂ hmod; by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0
    · exact absurd (h1.trans h2.symm) hmod
    · simp [chVec, h1, h2, hb_orth]
    · simp [chVec, h1, h2, hb_orth]
    · omega
  have hAugMod : ∀ m a k k', k ∈ cfg.augGroups m a → k' ∈ cfg.augGroups m a → k' ≠ k →
      k.val % 2 ≠ k'.val % 2 := by dsimp only [cfg]; decide
  have hFeas : IsMainProblemFeasible cfg link alloc := by
    refine ⟨fun _ _ _ _ ↦ by norm_num [alloc], fun _ _ ↦ by norm_num [alloc], ?_, ?_, ?_, ?_⟩
    · intro m hm a ha k hk; refine ⟨hAssign.2.2.2.2 m hm a ha k hk, ?_⟩
      have hsinr : ∀ u, userSinr (cfg.augGroups m a) k (link.channel m a k u)
          (alloc.precoder m a) (link.iAgg m) (alloc.bandwidth m a) = 1 := by
        intro u; rw [userSinr_def]
        have hintra : intraBeamInterferencePower (cfg.augGroups m a) k
            (link.channel m a k u) (alloc.precoder m a) = 0 := by
          rw [intraBeamInterferencePower_def]; refine Finset.sum_eq_zero fun k' hk' ↦ hch_orth k k'
            (hAugMod m a k k' hk (Finset.mem_of_mem_erase hk') (Finset.ne_of_mem_erase hk'))
        rw [hch_inner k, hintra]; norm_num [link, alloc]
      have hmin : groupMinSinr (cfg.groupUsers m a k)
          (hAssign.2.2.2.2 m hm a ha k hk) (cfg.augGroups m a) k
          (link.channel m a k) (alloc.precoder m a) (link.iAgg m) (alloc.bandwidth m a) = 1 := by
        rw [groupMinSinr_def]
        have hfn : (fun u ↦ userSinr (cfg.augGroups m a) k (link.channel m a k u)
            (alloc.precoder m a) (link.iAgg m) (alloc.bandwidth m a)) = fun _ ↦ 1 := by
          ext u; exact hsinr u
        rw [hfn]; exact Finset.inf'_const _ _
      rw [groupEffectiveRate_def, hmin]; norm_num [link, alloc]
    · intro m _; fin_cases m
      · simp [cfg, alloc, totalBeamGroupCount, hch_norm]; norm_num [link]
      · simp [cfg, alloc, totalBeamGroupCount, hch_norm, Fin.sum_univ_two]; norm_num [link]
    · intro m _; fin_cases m <;> simp [cfg, alloc] <;> norm_num [link]
    · have hpi3 : 3 < Real.pi := Real.pi_gt_three; simp [cfg, alloc]; nlinarith [hpi3]
  exact ⟨cfg, link, bh, alloc, hAssign, hRegLink, hRegBh, hFeas,
    by simp [totalBeamGroupCount, cfg, Fin.sum_univ_two]⟩

end LatencyAndProblemFormulation

end Papers.arxiv_2312_11127
