module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic
   Systems", arXiv:2303.01628 (v1), https://arxiv.org/abs/2303.01628. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TrigCharFun
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Section 7.1: One-Dimensional Nonlinear Stochastic Dynamics and Optimal Feedback

This module formalizes Section 7.1 (`section/7exp/exp1.tex`, lines 1–26) of Weiqiao Han, Ashkan
Jasour, and Brian Williams, *Non-Gaussian Uncertainty Minimization Based Control of Stochastic
Nonlinear Robotic Systems* (`arXiv:2303.01628v1`).

## Main declarations

- `Papers.arxiv_2303_01628.exp1DeltaT`, `Papers.arxiv_2303_01628.exp1Alpha`,
  `Papers.arxiv_2303_01628.exp1NoiseVar`, `Papers.arxiv_2303_01628.exp1TubeHalfWidth`,
  `Papers.arxiv_2303_01628.exp1Horizon`: standing Section 7.1 parameters (`ΔT = 0.1`, `α = 0.1`,
  `σ² = 0.01`, tube half-width `0.5`, horizon `N = 10`).
- `Papers.arxiv_2303_01628.exp1StateMeasure`, `Papers.arxiv_2303_01628.exp1NoiseMeasure`,
  `Papers.arxiv_2303_01628.exp1ProdMeasure`: uniform state tube distribution `Uniform(x* - 1/2,
  x* + 1/2)`, Gaussian noise distribution `𝒩(0, 1/100)`, and their canonical product space.
- `Papers.arxiv_2303_01628.exp1Step`, `Papers.arxiv_2303_01628.exp1LinearControl`,
  `Papers.arxiv_2303_01628.exp1ClosedLoop`: 1D nonlinear stochastic dynamics and closed-loop
  linear state feedback.
- `Papers.arxiv_2303_01628.exp1_first_moment`,
  `Papers.arxiv_2303_01628.exp1_first_moment_uniform_gaussian`: exact first-moment identity
  and proof that `𝔼[x(k+1)]` is independent of the linear feedback gain `g(k)`.
- `Papers.arxiv_2303_01628.exp1MixedMomentSymm`, `Papers.arxiv_2303_01628.exp1MixedMoment`,
  `Papers.arxiv_2303_01628.exp1_mixed_moments_symm_table`,
  `Papers.arxiv_2303_01628.exp1_mixed_moments_shifted`: closed-form mixed moments
  `𝔼[x(k)^i cos^j(x(k))]` for `0 ≤ i ≤ 4` and `0 ≤ j ≤ 2`.
- `Papers.arxiv_2303_01628.exp1_second_moment_uniform_gaussian`,
  `Papers.arxiv_2303_01628.exp1_variance_quadratic`,
  `Papers.arxiv_2303_01628.exp1OptimalLinearGain`,
  `Papers.arxiv_2303_01628.exp1_linear_optimal_gain_iff`,
  `Papers.arxiv_2303_01628.exp1_linear_optimal_gain_zero`: exact second moment, convex quadratic
  variance in `g`, and unique variance-minimizing linear gain `g*(x*)` (`g*(0) = -10`).
- `Papers.arxiv_2303_01628.exp1QuadControl`, `Papers.arxiv_2303_01628.exp1QuadClosedLoop`,
  `Papers.arxiv_2303_01628.exp1_quad_gain_zero_not_optimal`,
  `Papers.arxiv_2303_01628.exp1_quad_optimal_gains_iff`: quadratic state-feedback controller,
  counterexample refuting `g₂*(k) = 0` at `x*(0) = 0`, and sharp characterization of `(g₁*, g₂*)`.

## Source correspondence

- `section/7exp/exp1.tex:1-15`: `exp1Step`, `exp1LinearControl`,
  `exp1ClosedLoop`, `exp1ClosedLoop_apply`.
- `section/7exp/exp1.tex:16-20`: `exp1_first_moment`, `exp1_first_moment_uniform_gaussian`.
- `section/7exp/exp1.tex:21-25`: `exp1_mixed_moments_symm_table`, `exp1_mixed_moments_shifted`,
  `exp1_second_moment_uniform_gaussian`, `exp1_variance_quadratic`, `exp1_linear_optimal_gain_iff`,
  `exp1_linear_optimal_gain_zero`.
- `section/7exp/exp1.tex:26`: `exp1QuadControl`, `exp1QuadClosedLoop`,
  `exp1_quad_gain_zero_not_optimal`, `exp1_quad_optimal_gains_iff`.

## Formalization Notes

In `section/7exp/exp1.tex:26`, the authors state that for the quadratic feedback controller
`u(k) = g₁(k)(x(k) - x*(k)) + g₂(k)(x(k) - x*(k))² + u*(k)`, the variance-minimizing controller
always has zero quadratic gain `g₂(k) = 0`. Under the standing parameters `ΔT = 0.1`, `α = 0.1`,
`x*(0) = 0`, `x(0) ~ Uniform(-0.5, 0.5)`, and `w(0) ~ 𝒩(0, 0.01)`, `X` and `X²` are uncorrelated
(`Cov(X, X²) = 0`), while `Cov(cos X, X²) = 2 cos(1/2) - (11/3) sin(1/2) < 0`. Consequently, the
unique variance-minimizing quadratic gain at `x*(0) = 0` is
`g₂*(0) = -180 Cov(cos X, X²) = 660 sin(1/2) - 360 cos(1/2) > 0`
(`exp1_quad_gain_zero_not_optimal`), strictly reducing `Var[x(1)]` below every controller with
`g₂ = 0`. More generally, `g₂*(k) = 0` holds if and only if `Cov(cos X, (X - x*(k))²) = 0`
(`exp1_quad_optimal_gains_iff`), as occurs at `x*(k) = π / 2`
(`exp1_quad_optimal_gains_pi_div_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_01628

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### Standing Parameters, Distributions, and Canonical Product Space -/

/-- Sampling period `ΔT = 0.1` (`section/7exp/exp1.tex:6`). -/
def exp1DeltaT : ℝ := 1 / 10

theorem exp1DeltaT_def : exp1DeltaT = 1 / 10 := by rfl

/-- Multiplicative noise coefficient `α = 0.1` (`section/7exp/exp1.tex:6`). -/
def exp1Alpha : ℝ := 1 / 10

theorem exp1Alpha_def : exp1Alpha = 1 / 10 := by rfl

/-- Disturbance variance `σ² = 0.01` (`section/7exp/exp1.tex:7`). -/
def exp1NoiseVar : ℝ≥0 := 1 / 100

theorem exp1NoiseVar_def : exp1NoiseVar = 1 / 100 := by rfl

/-- Half-width `0.5` of the uniform state tube `𝒯(k) = {x : |x - x*(k)| ≤ 0.5}`
(`section/7exp/exp1.tex:7, 23`). -/
def exp1TubeHalfWidth : ℝ := 1 / 2

theorem exp1TubeHalfWidth_def : exp1TubeHalfWidth = 1 / 2 := by rfl

/-- Time horizon `N = 10` (`section/7exp/exp1.tex:8`). -/
def exp1Horizon : ℕ := 10

theorem exp1Horizon_def : exp1Horizon = 10 := by rfl

/-- Uniform state distribution `Uniform(x* - 1/2, x* + 1/2)` over the tube around `x*`
(`section/7exp/exp1.tex:7, 23`). -/
def exp1StateMeasure (xStar : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (xStar - 1 / 2) (xStar + 1 / 2)

/-- Gaussian disturbance distribution `𝒩(0, 1/100)` (`section/7exp/exp1.tex:7`). -/
def exp1NoiseMeasure : Measure ℝ :=
  gaussianReal 0 exp1NoiseVar

/-- Canonical product probability space `(ℝ × ℝ, exp1StateMeasure xStar ×ₘ exp1NoiseMeasure)`
realizing independent `x(k) ~ Uniform(x* - 1/2, x* + 1/2)` and `w(k) ~ 𝒩(0, 1/100)`. -/
def exp1ProdMeasure (xStar : ℝ) : Measure (ℝ × ℝ) :=
  (exp1StateMeasure xStar).prod exp1NoiseMeasure

/-- State coordinate projection `p ↦ p.1` on `ℝ × ℝ`. -/
def exp1StateRV (p : ℝ × ℝ) : ℝ := p.1

/-- Noise coordinate projection `p ↦ p.2` on `ℝ × ℝ`. -/
def exp1NoiseRV (p : ℝ × ℝ) : ℝ := p.2

theorem exp1StateMeasure_def (xStar : ℝ) :
    exp1StateMeasure xStar =
      TauCeti.Probability.uniformMeasure (xStar - 1 / 2) (xStar + 1 / 2) := by
  rfl

@[simp]
theorem exp1StateMeasure_zero :
    exp1StateMeasure 0 = TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) := by
  simp [exp1StateMeasure]

theorem exp1NoiseMeasure_def : exp1NoiseMeasure = gaussianReal 0 exp1NoiseVar := by
  rfl

theorem exp1ProdMeasure_def (xStar : ℝ) :
    exp1ProdMeasure xStar = (exp1StateMeasure xStar).prod exp1NoiseMeasure := by
  rfl

@[simp]
theorem exp1StateRV_apply (p : ℝ × ℝ) : exp1StateRV p = p.1 := by
  rfl

@[simp]
theorem exp1NoiseRV_apply (p : ℝ × ℝ) : exp1NoiseRV p = p.2 := by
  rfl

instance isProbabilityMeasure_exp1StateMeasure (xStar : ℝ) :
    IsProbabilityMeasure (exp1StateMeasure xStar) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

instance isProbabilityMeasure_exp1NoiseMeasure :
    IsProbabilityMeasure exp1NoiseMeasure := by
  rw [exp1NoiseMeasure_def]
  infer_instance

instance isProbabilityMeasure_exp1ProdMeasure (xStar : ℝ) :
    IsProbabilityMeasure (exp1ProdMeasure xStar) := by
  rw [exp1ProdMeasure_def]
  infer_instance

@[simp]
theorem map_fst_exp1ProdMeasure (xStar : ℝ) :
    (exp1ProdMeasure xStar).map exp1StateRV = exp1StateMeasure xStar := by
  rw [exp1ProdMeasure_def]
  have hfun : exp1StateRV = Prod.fst := by
    ext p; rw [exp1StateRV_apply]
  rw [hfun, Measure.map_fst_prod, measure_univ, one_smul]

@[simp]
theorem map_snd_exp1ProdMeasure (xStar : ℝ) :
    (exp1ProdMeasure xStar).map exp1NoiseRV = exp1NoiseMeasure := by
  rw [exp1ProdMeasure_def]
  have hfun : exp1NoiseRV = Prod.snd := by
    ext p; rw [exp1NoiseRV_apply]
  rw [hfun, Measure.map_snd_prod, measure_univ, one_smul]

theorem indepFun_exp1ProdMeasure (xStar : ℝ) :
    exp1StateRV ⟂ᵢ[exp1ProdMeasure xStar] exp1NoiseRV := by
  rw [exp1ProdMeasure_def]
  have hfun1 : exp1StateRV = Prod.fst := by
    ext p; rw [exp1StateRV_apply]
  have hfun2 : exp1NoiseRV = Prod.snd := by
    ext p; rw [exp1NoiseRV_apply]
  rw [hfun1, hfun2]
  exact indepFun_prod measurable_id measurable_id

/-! ### 1D Nonlinear Stochastic Dynamics and Closed-Loop Linear Feedback -/

/-- One-step open-loop transition of the 1D nonlinear stochastic system (`section/7exp/exp1.tex:4`):
`x(k+1) = x(k) + cos(x(k)) * ΔT + u(k) * ΔT + α * x(k)^2 * w(k)`. -/
def exp1Step (ΔT α x u w : ℝ) : ℝ :=
  x + Real.cos x * ΔT + u * ΔT + α * x ^ 2 * w

theorem exp1Step_def :
    exp1Step = fun ΔT α x u w ↦ x + Real.cos x * ΔT + u * ΔT + α * x ^ 2 * w := by
  rfl

@[simp]
theorem exp1Step_apply (ΔT α x u w : ℝ) :
    exp1Step ΔT α x u w = x + Real.cos x * ΔT + u * ΔT + α * x ^ 2 * w := by
  rfl

/-- Linear state-feedback controller `u(k) = g(k)(x(k) - x*(k)) + u*(k)`
(`section/7exp/exp1.tex:10`). -/
def exp1LinearControl (g xStar uStar x : ℝ) : ℝ :=
  g * (x - xStar) + uStar

theorem exp1LinearControl_def :
    exp1LinearControl = fun g xStar uStar x ↦ g * (x - xStar) + uStar := by
  rfl

@[simp]
theorem exp1LinearControl_apply (g xStar uStar x : ℝ) :
    exp1LinearControl g xStar uStar x = g * (x - xStar) + uStar := by
  rfl

/-- Closed-loop one-step transition under linear state feedback (`\label{eq:exp1_dyn2}`,
`section/7exp/exp1.tex:12-15`). -/
def exp1ClosedLoop (ΔT α g xStar uStar x w : ℝ) : ℝ :=
  exp1Step ΔT α x (exp1LinearControl g xStar uStar x) w

theorem exp1ClosedLoop_def :
    exp1ClosedLoop =
      fun ΔT α g xStar uStar x w ↦ exp1Step ΔT α x (exp1LinearControl g xStar uStar x) w := by
  rfl

@[simp]
theorem exp1ClosedLoop_apply (ΔT α g xStar uStar x w : ℝ) :
    exp1ClosedLoop ΔT α g xStar uStar x w =
      x + Real.cos x * ΔT + (g * (x - xStar) + uStar) * ΔT + α * x ^ 2 * w := by
  rfl

theorem exp1ClosedLoop_decompose (ΔT α g xStar uStar x w : ℝ) :
    exp1ClosedLoop ΔT α g xStar uStar x w =
      ((1 + g * ΔT) * x + ΔT * Real.cos x + (-g * xStar + uStar) * ΔT) +
        α * x ^ 2 * w := by
  simp only [exp1ClosedLoop_apply]
  ring

/-! ### Integrability and Moment Helpers on Uniform and Gaussian Laws -/

private lemma aemeasurable_of_map_exp1StateMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {xStar : ℝ}
    (hX : P.map X = exp1StateMeasure xStar) : AEMeasurable X P := by
  by_contra hnot
  have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
  rw [hX] at hmap
  let c : ℝ := Classical.ofNonempty
  have hc1 : (Measure.dirac c) {c} = 1 := by simp
  rw [← hmap, exp1StateMeasure_def, TauCeti.Probability.uniformMeasure_apply] at hc1
  have hvol : volume ({c} ∩ Set.Ioc (xStar - 1 / 2) (xStar + 1 / 2)) = 0 :=
    measure_mono_null Set.inter_subset_left (by simp)
  rw [hvol, mul_zero] at hc1
  exact zero_ne_one hc1

private lemma aemeasurable_of_map_exp1NoiseMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : P.map W = exp1NoiseMeasure) : AEMeasurable W P := by
  by_contra hnot
  have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
  rw [hW] at hmap
  let c : ℝ := Classical.ofNonempty
  have hc1 : (Measure.dirac c) {c} = 1 := by simp
  have hv : exp1NoiseVar ≠ 0 := by rw [exp1NoiseVar_def]; norm_num
  have : NullSingletonClass exp1NoiseMeasure := by
    rw [exp1NoiseMeasure_def]
    exact ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hc0 : exp1NoiseMeasure {c} = 0 := measure_singleton c
  rw [← hmap, hc0] at hc1
  exact zero_ne_one hc1

private lemma integral_comp_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hXm : AEMeasurable X P) (hX : P.map X = μ)
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ ω, f (X ω) ∂P = ∫ y, f y ∂μ := by
  rw [← hX]
  exact (integral_map hXm (hX ▸ hf)).symm

private lemma integral_eq_zero_of_map_exp1NoiseMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : P.map W = exp1NoiseMeasure) : ∫ ω, W ω ∂P = 0 := by
  have hWm := aemeasurable_of_map_exp1NoiseMeasure hW
  have h := integral_comp_map_eq hWm hW (f := fun w ↦ w) aestronglyMeasurable_id
  rw [h, exp1NoiseMeasure_def, integral_id_gaussianReal]

private lemma memLp_id_exp1StateMeasure (xStar : ℝ) (p : ℝ≥0) :
    MemLp (id : ℝ → ℝ) p (exp1StateMeasure xStar) := by
  refine MemLp.of_bound aestronglyMeasurable_id (|xStar| + 1 / 2) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  have h1 := neg_abs_le xStar
  have h2 := le_abs_self xStar
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma memLp_of_map_exp1StateMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {xStar : ℝ}
    (hX : P.map X = exp1StateMeasure xStar) (p : ℝ≥0) :
    MemLp X p P := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  exact (memLp_map_measure_iff aestronglyMeasurable_id hXm).mp
    (hX ▸ memLp_id_exp1StateMeasure xStar p)

private lemma memLp_of_map_exp1NoiseMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : P.map W = exp1NoiseMeasure) (p : ℝ≥0) :
    MemLp W p P := by
  have hWm := aemeasurable_of_map_exp1NoiseMeasure hW
  have hgauss : MemLp (id : ℝ → ℝ) p exp1NoiseMeasure := by
    rw [exp1NoiseMeasure_def]
    exact memLp_id_gaussianReal p
  exact (memLp_map_measure_iff aestronglyMeasurable_id hWm).mp (hW ▸ hgauss)

private lemma memLp_pow_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 4 P) :
    MemLp (fun ω ↦ X ω ^ 2) 2 P := by
  have hXm : AEStronglyMeasurable (fun ω ↦ X ω ^ 2) P :=
    (continuous_pow 2).comp_aestronglyMeasurable hX.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hXm]
  have h4 : Integrable (fun ω ↦ ‖X ω‖ ^ ((4 : ℝ≥0) : ℝ)) P :=
    hX.integrable_norm_rpow (by norm_num) ENNReal.coe_ne_top
  refine h4.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [show ((4 : ℝ≥0) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
  calc
    |X ω| ^ 4 = (|X ω| ^ 2) ^ 2 := by ring
    _ = (X ω ^ 2) ^ 2 := by rw [sq_abs]

private lemma memLp_cos_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    MemLp (fun ω ↦ Real.cos (X ω)) 2 P := by
  refine MemLp.of_bound
    (Real.continuous_cos.comp_aestronglyMeasurable hX.aestronglyMeasurable) 1 ?_
  exact ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one (X ω)

private lemma integral_cos_mul_indep_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X W : Ω → ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hW : Integrable W P) (hW0 : ∫ ω, W ω ∂P = 0)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω) * X ω ^ 2) P) :
    ∫ ω, φ (X ω) * (X ω ^ 2 * W ω) ∂P = 0 := by
  have hcomp : ((fun x ↦ φ x * x ^ 2) ∘ X) ⟂ᵢ[P] W :=
    hIndep.comp (hφ_meas.mul (measurable_id.pow_const 2)) measurable_id
  have hrearr : (fun ω ↦ φ (X ω) * (X ω ^ 2 * W ω)) =
      ((fun x ↦ φ x * x ^ 2) ∘ X) * W := by
    ext ω; simp [Function.comp_apply, mul_assoc]
  rw [hrearr,
    hcomp.integral_mul_eq_mul_integral hφ_int.aestronglyMeasurable hW.aestronglyMeasurable,
    hW0, mul_zero]

/-! ### First Moment of the Linear Closed-Loop State (`exp1.tex:18-20`) -/

/-- General first-moment identity for the closed-loop 1D nonlinear dynamics (`exp1.tex:18-20`):
`𝔼[x(k+1)] = (1 + g(k) ΔT) 𝔼[x(k)] + ΔT 𝔼[cos(x(k))] + α 𝔼[x(k)²] 𝔼[w(k)]
+ (-g(k)x*(k) + u*(k)) ΔT`. -/
theorem exp1_first_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : MemLp X 2 P) (hW : Integrable W P)
    (ΔT α g xStar uStar : ℝ) :
    ∫ ω, exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω) ∂P =
      (1 + g * ΔT) * (∫ ω, X ω ∂P) + ΔT * (∫ ω, Real.cos (X ω) ∂P) +
        α * (∫ ω, X ω ^ 2 ∂P) * (∫ ω, W ω ∂P) + (-g * xStar + uStar) * ΔT := by
  have hX1 : Integrable X P := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hcos : Integrable (fun ω ↦ Real.cos (X ω)) P :=
    (memLp_cos_comp hX.aemeasurable).integrable one_le_two
  have hIndep2 : ((fun x : ℝ ↦ x ^ 2) ∘ X) ⟂ᵢ[P] W :=
    hIndep.comp (measurable_id.pow_const 2) measurable_id
  have hX2W_int : Integrable (fun ω ↦ X ω ^ 2 * W ω) P :=
    hIndep2.integrable_mul hX2 hW
  have hX2W_eq : ∫ ω, X ω ^ 2 * W ω ∂P = (∫ ω, X ω ^ 2 ∂P) * (∫ ω, W ω ∂P) := by
    rw [show (fun ω ↦ X ω ^ 2 * W ω) = ((fun x : ℝ ↦ x ^ 2) ∘ X) * W from rfl]
    exact hIndep2.integral_mul_eq_mul_integral hX2.aestronglyMeasurable hW.aestronglyMeasurable
  simp_rw [exp1ClosedLoop_decompose]
  have h1 : Integrable (fun ω ↦ (1 + g * ΔT) * X ω) P := hX1.const_mul _
  have h2 : Integrable (fun ω ↦ ΔT * Real.cos (X ω)) P := hcos.const_mul _
  have h3 : Integrable (fun _ : Ω ↦ (-g * xStar + uStar) * ΔT) P := integrable_const _
  have h4 : Integrable (fun ω ↦ α * (X ω ^ 2 * W ω)) P := hX2W_int.const_mul _
  have h12 : Integrable (fun ω ↦ (1 + g * ΔT) * X ω + ΔT * Real.cos (X ω)) P := h1.add h2
  have h123 : Integrable (fun ω ↦ (1 + g * ΔT) * X ω + ΔT * Real.cos (X ω) +
      (-g * xStar + uStar) * ΔT) P := h12.add h3
  have hrearr : (fun ω ↦ ((1 + g * ΔT) * X ω + ΔT * Real.cos (X ω) +
      (-g * xStar + uStar) * ΔT) + α * X ω ^ 2 * W ω) =
      fun ω ↦ ((1 + g * ΔT) * X ω + ΔT * Real.cos (X ω) +
      (-g * xStar + uStar) * ΔT) + α * (X ω ^ 2 * W ω) := by
    ext ω; ring
  rw [hrearr, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_const_mul, hX2W_eq]
  ring

/-- Specialization of `exp1_first_moment` when `x(k) ~ Uniform(x* - 1/2, x* + 1/2)` and
`w(k) ~ 𝒩(0, 1/100)`: the mean next state equals `x* + 2 ΔT sin(1/2) cos(x*) + u* ΔT`,
independent of the linear feedback gain `g`. -/
theorem exp1_first_moment_uniform_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) (ΔT α g uStar : ℝ) :
    ∫ ω, exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω) ∂P =
      xStar + 2 * ΔT * Real.sin (1 / 2) * Real.cos xStar + uStar * ΔT := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hX_lp := memLp_of_map_exp1StateMeasure hX 2
  have hW_int : Integrable W P := (memLp_of_map_exp1NoiseMeasure hW 1).integrable le_rfl
  rw [exp1_first_moment hIndep hX_lp hW_int]
  have hEX : ∫ ω, X ω ∂P = xStar := by
    rw [integral_comp_map_eq hXm hX (f := fun x ↦ x) aestronglyMeasurable_id,
      exp1StateMeasure_def, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
    ring
  have hEW : ∫ ω, W ω ∂P = 0 := integral_eq_zero_of_map_exp1NoiseMeasure hW
  have hEcos : ∫ ω, Real.cos (X ω) ∂P = 2 * Real.sin (1 / 2) * Real.cos xStar := by
    rw [integral_comp_map_eq hXm hX Real.continuous_cos.aestronglyMeasurable,
      exp1StateMeasure_def]
    have hcalc := integral_cos_uniformMeasure (a := xStar - 1 / 2) (b := xStar + 1 / 2)
      (by linarith) one_ne_zero 0
    simp only [one_mul, add_zero] at hcalc
    have hsub : (xStar + 1 / 2) - (xStar - 1 / 2) = 1 := by ring
    rw [hsub, div_one, Real.sin_sub_sin] at hcalc
    have h1 : (xStar + 1 / 2 + (xStar - 1 / 2)) / 2 = xStar := by ring
    have h2 : (xStar + 1 / 2 - (xStar - 1 / 2)) / 2 = 1 / 2 := by ring
    rw [h1, h2] at hcalc
    linarith
  rw [hEX, hEW, hEcos]
  ring

/-! ### Closed-Form Mixed Moments `𝔼[X^i cos^j(X)]` (`0 ≤ i ≤ 4`, `0 ≤ j ≤ 2`) -/

/-- Closed-form mixed polynomial–trigonometric moment on the symmetric tube `Uniform(-1/2, 1/2)`:
`𝔼[Z^i cos^j(Z)]`. -/
def exp1MixedMomentSymm (i j : ℕ) : ℝ :=
  ∫ z, z ^ i * Real.cos z ^ j ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2)

theorem exp1MixedMomentSymm_def (i j : ℕ) :
    exp1MixedMomentSymm i j =
      ∫ z, z ^ i * Real.cos z ^ j ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) := by
  rfl

/-- Closed-form mixed polynomial–trigonometric moment on the shifted tube
`Uniform(x* - 1/2, x* + 1/2)`: `𝔼[X^i cos^j(X)]`. -/
def exp1MixedMoment (xStar : ℝ) (i j : ℕ) : ℝ :=
  ∫ x, x ^ i * Real.cos x ^ j ∂exp1StateMeasure xStar

theorem exp1MixedMoment_def (xStar : ℝ) (i j : ℕ) :
    exp1MixedMoment xStar i j = ∫ x, x ^ i * Real.cos x ^ j ∂exp1StateMeasure xStar := by
  rfl

/-- Translation identity reducing any expectation on `Uniform(x* - 1/2, x* + 1/2)` to
the symmetric uniform measure `Uniform(-1/2, 1/2)`. -/
theorem integral_exp1StateMeasure_eq_symm (xStar : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂exp1StateMeasure xStar =
      ∫ z, f (xStar + z) ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [exp1StateMeasure_def, TauCeti.Probability.integral_uniformMeasure (by linarith),
    TauCeti.Probability.integral_uniformMeasure (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  have h1 : (xStar + 1 / 2) - (xStar - 1 / 2) = 1 := by ring
  have h2 : (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 := by ring
  rw [h1, h2, inv_one, one_smul, one_smul]
  have hshift :=
    intervalIntegral.integral_comp_add_right f xStar (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  have ha : -(1 / 2 : ℝ) + xStar = xStar - 1 / 2 := by ring
  have hb : (1 / 2 : ℝ) + xStar = xStar + 1 / 2 := by ring
  rw [ha, hb] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  ring_nf

private lemma integral_symm_of_odd {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := 1 / 2) f
  simp only [neg_neg] at hcomp
  have hneg : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f (-x) =
      -(∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  have hint0 : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x = 0 := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    hint0, smul_zero]

private lemma integral_symm_eq_sub_of_hasDerivAt {f F : ℝ → ℝ}
    (hF : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (f x) x) (hf : Continuous f) :
    ∫ x, f x ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) =
      F (1 / 2) - F (-(1 / 2)) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable _ _)]
  have hlen : ((1 / 2 : ℝ) - -(1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [hlen, one_smul]

private lemma exp1MixedMomentSymm_four_one :
    exp1MixedMomentSymm 4 1 = (337 / 8) * Real.sin (1 / 2) - 23 * Real.cos (1 / 2) := by
  rw [exp1MixedMomentSymm_def]
  simp only [pow_one]
  let F : ℝ → ℝ :=
    fun y ↦ (y ^ 4 - 12 * y ^ 2 + 24) * Real.sin y + (4 * y ^ 3 - 24 * y) * Real.cos y
  have hF : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (x ^ 4 * Real.cos x) x := by
    intro x _
    have h1a : HasDerivAt (fun y : ℝ ↦ y ^ 4 - 12 * y ^ 2 + 24)
        ((4 : ℝ) * x ^ (4 - 1) - 12 * ((2 : ℝ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 12)).add_const 24
    have h2a : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3 - 24 * y)
        (4 * ((3 : ℝ) * x ^ (3 - 1)) - 24 * 1) x :=
      ((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_id x).const_mul 24)
    convert (h1a.mul (Real.hasDerivAt_sin x)).add (h2a.mul (Real.hasDerivAt_cos x)) using 1
    ring
  rw [integral_symm_eq_sub_of_hasDerivAt hF ((continuous_pow 4).mul Real.continuous_cos)]
  simp only [F, Real.sin_neg, Real.cos_neg]
  ring

private lemma exp1MixedMomentSymm_two_two :
    exp1MixedMomentSymm 2 2 = 1 / 24 - (1 / 8) * Real.sin 1 + (1 / 4) * Real.cos 1 := by
  rw [exp1MixedMomentSymm_def]
  let F : ℝ → ℝ := fun y ↦ y ^ 3 / 6 + (y ^ 2 / 4 - 1 / 8) * Real.sin (2 * y) +
    (y / 4) * Real.cos (2 * y)
  have hF : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (x ^ 2 * Real.cos x ^ 2) x := by
    intro x _
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hsin2 := (Real.hasDerivAt_sin (2 * x)).comp x h2x
    have hcos2 := (Real.hasDerivAt_cos (2 * x)).comp x h2x
    have ha := (hasDerivAt_pow 3 x).div_const 6
    have hb := (((hasDerivAt_pow 2 x).div_const 4).sub_const (1 / 8)).mul hsin2
    have hc := ((hasDerivAt_id x).div_const 4).mul hcos2
    convert (ha.add hb).add hc using 1
    · funext y; simp [F]
    · simp only [Function.comp_apply, id_eq]
      have hcos_sq : Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
        linarith [Real.cos_two_mul x]
      rw [hcos_sq]
      ring
  rw [integral_symm_eq_sub_of_hasDerivAt hF ((continuous_pow 2).mul (Real.continuous_cos.pow 2))]
  simp only [F]
  have h1 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have h2 : 2 * -(1 / 2 : ℝ) = -1 := by norm_num
  rw [h1, h2, Real.sin_neg, Real.cos_neg]
  ring

private lemma exp1MixedMomentSymm_four_two :
    exp1MixedMomentSymm 4 2 = 1 / 160 + (13 / 32) * Real.sin 1 - (5 / 8) * Real.cos 1 := by
  rw [exp1MixedMomentSymm_def]
  let F : ℝ → ℝ := fun y ↦ y ^ 5 / 10 + (y ^ 4 / 4 - 3 * y ^ 2 / 4 + 3 / 8) * Real.sin (2 * y) +
    (y ^ 3 / 2 - 3 * y / 4) * Real.cos (2 * y)
  have hF : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (x ^ 4 * Real.cos x ^ 2) x := by
    intro x _
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hsin2 := (Real.hasDerivAt_sin (2 * x)).comp x h2x
    have hcos2 := (Real.hasDerivAt_cos (2 * x)).comp x h2x
    have ha := (hasDerivAt_pow 5 x).div_const 10
    have hb := ((((hasDerivAt_pow 4 x).div_const 4).sub
      (((hasDerivAt_pow 2 x).const_mul 3).div_const 4)).add_const (3 / 8)).mul hsin2
    have hc := (((hasDerivAt_pow 3 x).div_const 2).sub
      (((hasDerivAt_id x).const_mul 3).div_const 4)).mul hcos2
    convert (ha.add hb).add hc using 1
    · funext y; simp [F]
    · simp only [Function.comp_apply, id_eq, Pi.sub_apply]
      have hcos_sq : Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
        linarith [Real.cos_two_mul x]
      rw [hcos_sq]
      ring
  rw [integral_symm_eq_sub_of_hasDerivAt hF ((continuous_pow 4).mul (Real.continuous_cos.pow 2))]
  simp only [F]
  have h1 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have h2 : 2 * -(1 / 2 : ℝ) = -1 := by norm_num
  rw [h1, h2, Real.sin_neg, Real.cos_neg]
  ring

/-- Complete closed-form table of all 15 mixed moments `𝔼[Z^i cos^j(Z)]` (`0 ≤ i ≤ 4`, `0 ≤ j ≤ 2`)
on `Uniform(-1/2, 1/2)` (`section/7exp/exp1.tex:22-24`). -/
theorem exp1_mixed_moments_symm_table :
    (exp1MixedMomentSymm 0 0 = 1 ∧
      exp1MixedMomentSymm 1 0 = 0 ∧
      exp1MixedMomentSymm 2 0 = 1 / 12 ∧
      exp1MixedMomentSymm 3 0 = 0 ∧
      exp1MixedMomentSymm 4 0 = 1 / 80) ∧
    (exp1MixedMomentSymm 0 1 = 2 * Real.sin (1 / 2) ∧
      exp1MixedMomentSymm 1 1 = 0 ∧
      exp1MixedMomentSymm 2 1 = -(7 / 2) * Real.sin (1 / 2) + 2 * Real.cos (1 / 2) ∧
      exp1MixedMomentSymm 3 1 = 0 ∧
      exp1MixedMomentSymm 4 1 = (337 / 8) * Real.sin (1 / 2) - 23 * Real.cos (1 / 2)) ∧
    (exp1MixedMomentSymm 0 2 = (1 + Real.sin 1) / 2 ∧
      exp1MixedMomentSymm 1 2 = 0 ∧
      exp1MixedMomentSymm 2 2 = 1 / 24 - (1 / 8) * Real.sin 1 + (1 / 4) * Real.cos 1 ∧
      exp1MixedMomentSymm 3 2 = 0 ∧
      exp1MixedMomentSymm 4 2 = 1 / 160 + (13 / 32) * Real.sin 1 - (5 / 8) * Real.cos 1) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, exp1MixedMomentSymm_four_one⟩,
    ⟨?_, ?_, exp1MixedMomentSymm_two_two, ?_, exp1MixedMomentSymm_four_two⟩⟩
  · rw [exp1MixedMomentSymm_def, ← exp1StateMeasure_zero]
    simp only [pow_zero, mul_one, integral_const, probReal_univ, one_smul]
  · rw [exp1MixedMomentSymm_def]
    simpa using integral_pow_odd_uniformMeasure_symm hr 0
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_zero, mul_one]
    rw [integral_sq_uniformMeasure_symm hr]
    norm_num
  · rw [exp1MixedMomentSymm_def]
    simpa using integral_pow_odd_uniformMeasure_symm hr 1
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_zero, mul_one]
    rw [integral_pow_four_uniformMeasure_symm hr]
    norm_num
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_zero, one_mul, pow_one]
    rw [integral_cos_uniformMeasure_symm hr]
    ring
  · rw [exp1MixedMomentSymm_def]
    simpa using integral_mul_cos_uniformMeasure_symm hr
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_one]
    rw [integral_sq_mul_cos_uniformMeasure_symm hr]
    ring
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_one]
    exact integral_symm_of_odd fun x ↦ by
      rw [Odd.neg_pow (by decide : Odd 3), Real.cos_neg, neg_mul]
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_zero, one_mul]
    rw [integral_cos_sq_uniformMeasure_symm hr]
    norm_num
  · rw [exp1MixedMomentSymm_def]
    simp only [pow_one]
    exact integral_symm_of_odd fun x ↦ by rw [Real.cos_neg, neg_mul]
  · rw [exp1MixedMomentSymm_def]
    exact integral_symm_of_odd fun x ↦ by
      rw [Odd.neg_pow (by decide : Odd 3), Real.cos_neg, neg_mul]

/-- Closed-form noise moments `𝔼[w^s]` for `s ≤ 2` under `w(k) ~ 𝒩(0, 1/100)`
(`section/7exp/exp1.tex:22`). -/
theorem exp1_noise_moments :
    (∫ w, w ^ 0 ∂exp1NoiseMeasure = 1) ∧
      (∫ w, w ^ 1 ∂exp1NoiseMeasure = 0) ∧
      (∫ w, w ^ 2 ∂exp1NoiseMeasure = 1 / 100) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · rw [exp1NoiseMeasure_def]
    simp [integral_id_gaussianReal]
  · rw [exp1NoiseMeasure_def, TauCeti.Probability.integral_sq_gaussianReal, exp1NoiseVar_def]
    norm_num

/-- Expansion of shifted mixed moments `𝔼[X^i cos^j(X)]` on `Uniform(x* - 1/2, x* + 1/2)`
in terms of the symmetric uniform measure (`section/7exp/exp1.tex:22-24`). -/
theorem exp1_mixed_moments_shifted (xStar : ℝ) (i j : ℕ) :
    exp1MixedMoment xStar i j =
      ∫ z, (xStar + z) ^ i * Real.cos (xStar + z) ^ j
        ∂TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [exp1MixedMoment_def]
  exact integral_exp1StateMeasure_eq_symm xStar fun x ↦ x ^ i * Real.cos x ^ j

/-! ### Variance Quadratic in `g` and Optimal Linear Gain `g*(x*)` (`exp1.tex:21-25`) -/

/-- Exact second moment `𝔼[x(k+1)²]` under linear feedback on `Uniform(x* - 1/2, x* + 1/2)` and
`𝒩(0, 1/100)` (`section/7exp/exp1.tex:21-24`). -/
theorem exp1_second_moment_uniform_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) (ΔT α g uStar : ℝ) :
    ∫ ω, exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω) ^ 2 ∂P =
      (∫ x, ((1 + g * ΔT) * x + ΔT * Real.cos x + (-g * xStar + uStar) * ΔT) ^ 2
        ∂exp1StateMeasure xStar) +
        α ^ 2 * exp1MixedMoment xStar 4 0 * (1 / 100) := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hWm := aemeasurable_of_map_exp1NoiseMeasure hW
  have hX4 := memLp_of_map_exp1StateMeasure hX 4
  have hW2 := memLp_of_map_exp1NoiseMeasure hW 2
  have hW1 : Integrable W P := hW2.integrable one_le_two
  have hEW0 : ∫ ω, W ω ∂P = 0 := integral_eq_zero_of_map_exp1NoiseMeasure hW
  let A : Ω → ℝ := fun ω ↦
    (1 + g * ΔT) * X ω + ΔT * Real.cos (X ω) + (-g * xStar + uStar) * ΔT
  have hA_lp : MemLp A 2 P :=
    (((memLp_of_map_exp1StateMeasure hX 2).const_mul _).add
      ((memLp_cos_comp hXm).const_mul _)).add (memLp_const _)
  have hX2_lp : MemLp (fun ω ↦ X ω ^ 2) 2 P := memLp_pow_of_memLp_four hX4
  have hX4_int : Integrable (fun ω ↦ X ω ^ 4) P :=
    hX2_lp.integrable_sq.congr (ae_of_all _ fun ω ↦ by ring)
  have hW2_int : Integrable (fun ω ↦ W ω ^ 2) P := hW2.integrable_sq
  have hIndep4 : ((fun x : ℝ ↦ x ^ 4) ∘ X) ⟂ᵢ[P] ((fun w : ℝ ↦ w ^ 2) ∘ W) :=
    hIndep.comp (measurable_id.pow_const 4) (measurable_id.pow_const 2)
  have hAW_int : Integrable (fun ω ↦ A ω * X ω ^ 2) P := hA_lp.integrable_mul hX2_lp
  have hIndepAW : ((fun x : ℝ ↦ ((1 + g * ΔT) * x + ΔT * Real.cos x +
      (-g * xStar + uStar) * ΔT) * x ^ 2) ∘ X) ⟂ᵢ[P] W :=
    hIndep.comp (((((measurable_id.const_mul _).add (Real.measurable_cos.const_mul _)).add
      measurable_const).mul (measurable_id.pow_const 2))) measurable_id
  have hcross_int : Integrable (fun ω ↦ 2 * α * (A ω * X ω ^ 2 * W ω)) P :=
    (hIndepAW.integrable_mul hAW_int hW1).const_mul _
  have hsplit : (fun ω ↦ exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω) ^ 2) =
      fun ω ↦ (A ω ^ 2 + 2 * α * (A ω * X ω ^ 2 * W ω)) + α ^ 2 * (X ω ^ 4 * W ω ^ 2) := by
    ext ω; dsimp only [A]; rw [exp1ClosedLoop_decompose]; ring
  rw [hsplit,
    integral_add (f := fun ω ↦ A ω ^ 2 + 2 * α * (A ω * X ω ^ 2 * W ω))
      (g := fun ω ↦ α ^ 2 * (X ω ^ 4 * W ω ^ 2))
      (hA_lp.integrable_sq.add hcross_int)
      ((hIndep4.integrable_mul hX4_int hW2_int).const_mul _),
    integral_add (f := fun ω ↦ A ω ^ 2) (g := fun ω ↦ 2 * α * (A ω * X ω ^ 2 * W ω))
      hA_lp.integrable_sq hcross_int,
    integral_const_mul, integral_const_mul]
  have hcross0 : ∫ ω, A ω * X ω ^ 2 * W ω ∂P = 0 := by
    have hrearr : (fun ω ↦ A ω * X ω ^ 2 * W ω) =
        fun ω ↦ ((1 + g * ΔT) * X ω + ΔT * Real.cos (X ω) + (-g * xStar + uStar) * ΔT) *
          (X ω ^ 2 * W ω) := by
      ext ω; dsimp only [A]; ring
    rw [hrearr]
    exact integral_cos_mul_indep_eq_zero hIndep hW1 hEW0
      (fun x ↦ (1 + g * ΔT) * x + ΔT * Real.cos x + (-g * xStar + uStar) * ΔT)
      (((measurable_id.const_mul _).add (Real.measurable_cos.const_mul _)).add measurable_const)
      hAW_int
  have hX4W2_eq : ∫ ω, X ω ^ 4 * W ω ^ 2 ∂P = (∫ ω, X ω ^ 4 ∂P) * (∫ ω, W ω ^ 2 ∂P) := by
    rw [show (fun ω ↦ X ω ^ 4 * W ω ^ 2) = ((fun x : ℝ ↦ x ^ 4) ∘ X) * ((fun w : ℝ ↦ w ^ 2) ∘ W)
      from rfl]
    exact hIndep4.integral_mul_eq_mul_integral
      hX4_int.aestronglyMeasurable hW2_int.aestronglyMeasurable
  have hA_map : ∫ ω, A ω ^ 2 ∂P =
      ∫ x, ((1 + g * ΔT) * x + ΔT * Real.cos x + (-g * xStar + uStar) * ΔT) ^ 2
        ∂exp1StateMeasure xStar :=
    integral_comp_map_eq hXm hX (by fun_prop : Continuous fun x : ℝ ↦
      ((1 + g * ΔT) * x + ΔT * Real.cos x + (-g * xStar + uStar) * ΔT) ^ 2).aestronglyMeasurable
  have hX4_map : ∫ ω, X ω ^ 4 ∂P = exp1MixedMoment xStar 4 0 := by
    rw [integral_comp_map_eq hXm hX (continuous_pow 4).aestronglyMeasurable, exp1MixedMoment_def]
    simp
  have hW2_map : ∫ ω, W ω ^ 2 ∂P = 1 / 100 := by
    rw [integral_comp_map_eq hWm hW (continuous_pow 2).aestronglyMeasurable]
    exact exp1_noise_moments.2.2
  rw [hcross0, mul_zero, add_zero, hA_map, hX4W2_eq, hX4_map, hW2_map]
  ring

/-- Variance decoupling on `(Ω, P)` when `X ⟂ᵢ[P] W`, `MemLp X 4 P`, `MemLp W 2 P`, `𝔼[W] = 0`:
for any measurable `ψ : ℝ → ℝ` with `MemLp (fun ω ↦ ψ (X ω)) 2 P`,
`Var[ψ(X) + α X² W; P] = Var[ψ(X); P] + Var[α X² W; P]`. -/
private theorem variance_add_state_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : MemLp X 4 P) (hW : MemLp W 2 P) (hEW0 : ∫ ω, W ω ∂P = 0)
    (α : ℝ) (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (hψ_lp : MemLp (fun ω ↦ ψ (X ω)) 2 P) :
    Var[fun ω ↦ ψ (X ω) + α * X ω ^ 2 * W ω; P] =
      Var[fun ω ↦ ψ (X ω); P] + Var[fun ω ↦ α * X ω ^ 2 * W ω; P] := by
  have hW1 : Integrable W P := hW.integrable one_le_two
  have hX2_lp : MemLp (fun ω ↦ X ω ^ 2) 2 P := memLp_pow_of_memLp_four hX
  have hX4_int : Integrable (fun ω ↦ X ω ^ 4) P :=
    hX2_lp.integrable_sq.congr (ae_of_all _ fun ω ↦ by ring)
  have hW2_int : Integrable (fun ω ↦ W ω ^ 2) P := hW.integrable_sq
  have hIndep4 : ((fun x : ℝ ↦ x ^ 4) ∘ X) ⟂ᵢ[P] ((fun w : ℝ ↦ w ^ 2) ∘ W) :=
    hIndep.comp (measurable_id.pow_const 4) (measurable_id.pow_const 2)
  have hN_lp : MemLp (fun ω ↦ α * X ω ^ 2 * W ω) 2 P := by
    have hNm : AEStronglyMeasurable (fun ω ↦ α * X ω ^ 2 * W ω) P :=
      ((hX2_lp.const_mul α).aestronglyMeasurable).mul hW.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hNm]
    have hsq : (fun ω ↦ (α * X ω ^ 2 * W ω) ^ 2) = fun ω ↦ α ^ 2 * (X ω ^ 4 * W ω ^ 2) := by
      ext ω; ring
    rw [hsq]
    exact (hIndep4.integrable_mul hX4_int hW2_int).const_mul _
  rw [ProbabilityTheory.variance_fun_add hψ_lp hN_lp]
  have hcov0 : cov[fun ω ↦ ψ (X ω), fun ω ↦ α * X ω ^ 2 * W ω; P] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hψ_lp hN_lp]
    have hEN0 : ∫ ω, α * X ω ^ 2 * W ω ∂P = 0 := by
      rw [show (fun ω ↦ α * X ω ^ 2 * W ω) = fun ω ↦ α * (X ω ^ 2 * W ω) by ext ω; ring,
        integral_const_mul,
        show (fun ω ↦ X ω ^ 2 * W ω) = ((fun x : ℝ ↦ x ^ 2) ∘ X) * W from rfl]
      have hIndep2 : ((fun x : ℝ ↦ x ^ 2) ∘ X) ⟂ᵢ[P] W :=
        hIndep.comp (measurable_id.pow_const 2) measurable_id
      rw [hIndep2.integral_mul_eq_mul_integral
        hX2_lp.aestronglyMeasurable hW1.aestronglyMeasurable, hEW0, mul_zero, mul_zero]
    have hprod0 : ∫ ω, ψ (X ω) * (α * X ω ^ 2 * W ω) ∂P = 0 := by
      rw [show (fun ω ↦ ψ (X ω) * (α * X ω ^ 2 * W ω)) =
        fun ω ↦ α * (ψ (X ω) * (X ω ^ 2 * W ω)) by ext ω; ring, integral_const_mul,
        integral_cos_mul_indep_eq_zero hIndep hW1 hEW0 ψ hψ_meas (hψ_lp.integrable_mul hX2_lp),
        mul_zero]
    change (∫ ω, ψ (X ω) * (α * X ω ^ 2 * W ω) ∂P) -
      (∫ ω, ψ (X ω) ∂P) * (∫ ω, α * X ω ^ 2 * W ω ∂P) = 0
    rw [hprod0, hEN0, mul_zero, sub_zero]
  rw [hcov0, mul_zero, add_zero]

/-- Exact variance of `x(k+1)` under linear feedback `u(k) = g (x(k) - x*) + u*` as a strictly
convex quadratic polynomial in `g` with leading coefficient `(ΔT² / 12) g²`
(`section/7exp/exp1.tex:21-25`). -/
theorem exp1_variance_quadratic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) (ΔT α g uStar : ℝ) :
    Var[fun ω ↦ exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω); P] =
      (ΔT ^ 2 / 12) * g ^ 2 +
        2 * ΔT * (1 / 12 + ΔT * cov[fun ω ↦ X ω - xStar, fun ω ↦ Real.cos (X ω); P]) * g +
        Var[fun ω ↦ X ω + ΔT * Real.cos (X ω); P] +
        Var[fun ω ↦ α * X ω ^ 2 * W ω; P] := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hX4 := memLp_of_map_exp1StateMeasure hX 4
  have hX2 := memLp_of_map_exp1StateMeasure hX 2
  have hW2 := memLp_of_map_exp1NoiseMeasure hW 2
  have hEW0 : ∫ ω, W ω ∂P = 0 := integral_eq_zero_of_map_exp1NoiseMeasure hW
  let ψ : ℝ → ℝ := fun x ↦ (x + ΔT * Real.cos x + uStar * ΔT) + (g * ΔT) * (x - xStar)
  have hcos_lp : MemLp (fun ω ↦ Real.cos (X ω)) 2 P := memLp_cos_comp hXm
  have hA0_lp : MemLp (fun ω ↦ X ω + ΔT * Real.cos (X ω)) 2 P := hX2.add (hcos_lp.const_mul ΔT)
  have hA_lp : MemLp (fun ω ↦ X ω + ΔT * Real.cos (X ω) + uStar * ΔT) 2 P :=
    hA0_lp.add (memLp_const _)
  have hZ_lp : MemLp (fun ω ↦ X ω - xStar) 2 P := hX2.sub (memLp_const _)
  have hψ_lp : MemLp (fun ω ↦ ψ (X ω)) 2 P := hA_lp.add (hZ_lp.const_mul (g * ΔT))
  have hrew : (fun ω ↦ exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω)) =
      fun ω ↦ ψ (X ω) + α * X ω ^ 2 * W ω := by
    ext ω; dsimp only [ψ]; simp only [exp1ClosedLoop_apply]; ring
  rw [hrew, variance_add_state_noise hIndep hX4 hW2 hEW0 α ψ (by fun_prop) hψ_lp]
  have hψ_var : Var[fun ω ↦ ψ (X ω); P] =
      Var[fun ω ↦ X ω + ΔT * Real.cos (X ω); P] +
        2 * (g * ΔT) * cov[fun ω ↦ X ω + ΔT * Real.cos (X ω), fun ω ↦ X ω - xStar; P] +
        (g * ΔT) ^ 2 * Var[fun ω ↦ X ω - xStar; P] := by
    dsimp only [ψ]
    rw [ProbabilityTheory.variance_fun_add hA_lp (hZ_lp.const_mul (g * ΔT)),
      ProbabilityTheory.variance_const_mul, ProbabilityTheory.covariance_const_mul_right,
      ProbabilityTheory.variance_add_const hA0_lp.aestronglyMeasurable,
      ProbabilityTheory.covariance_add_const_left (hA0_lp.integrable one_le_two)]
    ring
  have hvarZ : Var[fun ω ↦ X ω - xStar; P] = 1 / 12 := by
    rw [ProbabilityTheory.variance_sub_const hX2.aestronglyMeasurable,
      ← ProbabilityTheory.variance_id_map hXm, hX, exp1StateMeasure_def,
      TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
    norm_num
  have hcovAZ : cov[fun ω ↦ X ω + ΔT * Real.cos (X ω), fun ω ↦ X ω - xStar; P] =
      1 / 12 + ΔT * cov[fun ω ↦ X ω - xStar, fun ω ↦ Real.cos (X ω); P] := by
    rw [show (fun ω ↦ X ω + ΔT * Real.cos (X ω)) = X + (fun ω ↦ ΔT * Real.cos (X ω)) from rfl,
      ProbabilityTheory.covariance_add_left hX2 (hcos_lp.const_mul ΔT) hZ_lp]
    change cov[X, fun ω ↦ X ω - xStar; P] +
        cov[fun ω ↦ ΔT * Real.cos (X ω), fun ω ↦ X ω - xStar; P] = _
    rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_sub_const_right (hX2.integrable one_le_two),
      ProbabilityTheory.covariance_self hXm,
      ← ProbabilityTheory.variance_id_map hXm, hX, exp1StateMeasure_def,
      TauCeti.Probability.variance_id_uniformMeasure (by linarith),
      ProbabilityTheory.covariance_comm]
    norm_num
  rw [hψ_var, hvarZ, hcovAZ]
  ring

/-- Unique variance-minimizing linear feedback gain `g*(x*)` for step size `ΔT ≠ 0`
(`section/7exp/exp1.tex:24-25`):
`g*(x*) = -(1 / ΔT + 12 Cov(X - x*, cos X))`. -/
def exp1OptimalLinearGain (ΔT xStar : ℝ) : ℝ :=
  -(1 / ΔT +
    12 * cov[fun x : ℝ ↦ x - xStar, fun x : ℝ ↦ Real.cos x; exp1StateMeasure xStar])

theorem exp1OptimalLinearGain_def (ΔT xStar : ℝ) :
    exp1OptimalLinearGain ΔT xStar =
      -(1 / ΔT +
        12 * cov[fun x : ℝ ↦ x - xStar, fun x : ℝ ↦ Real.cos x; exp1StateMeasure xStar]) := by
  rfl

/-- Necessary and sufficient optimality characterization for the linear feedback gain `g`
(`section/7exp/exp1.tex:25`): for `ΔT ≠ 0`, `g` globally minimizes `Var[x(k+1)]` if and only if
`g = exp1OptimalLinearGain ΔT xStar`. -/
theorem exp1_linear_optimal_gain_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) {ΔT : ℝ} (hΔT : ΔT ≠ 0) (α uStar g : ℝ) :
    (∀ g' : ℝ,
      Var[fun ω ↦ exp1ClosedLoop ΔT α g xStar uStar (X ω) (W ω); P] ≤
        Var[fun ω ↦ exp1ClosedLoop ΔT α g' xStar uStar (X ω) (W ω); P]) ↔
      g = exp1OptimalLinearGain ΔT xStar := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hcov_map : cov[fun ω ↦ X ω - xStar, fun ω ↦ Real.cos (X ω); P] =
      cov[fun x : ℝ ↦ x - xStar, fun x : ℝ ↦ Real.cos x; exp1StateMeasure xStar] := by
    rw [← hX]
    exact (ProbabilityTheory.covariance_map_fun
      (continuous_id.sub continuous_const).aestronglyMeasurable
      Real.continuous_cos.aestronglyMeasurable hXm).symm
  let gStar : ℝ := exp1OptimalLinearGain ΔT xStar
  have hquad : ∀ h : ℝ,
      Var[fun ω ↦ exp1ClosedLoop ΔT α h xStar uStar (X ω) (W ω); P] -
        Var[fun ω ↦ exp1ClosedLoop ΔT α gStar xStar uStar (X ω) (W ω); P] =
        (ΔT ^ 2 / 12) * (h - gStar) ^ 2 := by
    intro h
    rw [exp1_variance_quadratic hIndep hX hW ΔT α h uStar,
      exp1_variance_quadratic hIndep hX hW ΔT α gStar uStar, hcov_map]
    dsimp only [gStar]
    rw [exp1OptimalLinearGain_def]
    generalize cov[fun x : ℝ ↦ x - xStar, fun x : ℝ ↦ Real.cos x; exp1StateMeasure xStar] = c
    field_simp [hΔT]
    ring
  have ha_pos : 0 < ΔT ^ 2 / 12 := div_pos (sq_pos_of_ne_zero hΔT) (by norm_num)
  constructor
  · intro hmin
    have hle := hmin gStar
    have hdiff := hquad g
    have hsq_le : (ΔT ^ 2 / 12) * (g - gStar) ^ 2 ≤ 0 := by linarith
    have hsq0 : (g - gStar) ^ 2 = 0 := by nlinarith [sq_nonneg (g - gStar)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl g'
    have hdiff := hquad g'
    have hnonneg : 0 ≤ (ΔT ^ 2 / 12) * (g' - gStar) ^ 2 :=
      mul_nonneg ha_pos.le (sq_nonneg _)
    linarith

/-- At `x* = 0` and `ΔT = 1/10`, `α = 1/10`, the unique optimal linear feedback gain is
`g*(0) = -10`, achieving exact minimum variance
`((1 + sin 1) / 2 - 4 sin(1/2)²) / 100 + 1 / 800000`. -/
theorem exp1_linear_optimal_gain_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure 0)
    (hW : P.map W = exp1NoiseMeasure) (uStar : ℝ) :
    exp1OptimalLinearGain exp1DeltaT 0 = -10 ∧
      Var[fun ω ↦ exp1ClosedLoop exp1DeltaT exp1Alpha (-10) 0 uStar (X ω) (W ω); P] =
        ((1 + Real.sin 1) / 2 - 4 * Real.sin (1 / 2) ^ 2) / 100 + 1 / 800000 := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hcov0 : cov[fun x : ℝ ↦ x - 0, fun x : ℝ ↦ Real.cos x; exp1StateMeasure 0] = 0 := by
    have hmem1 : MemLp (fun x : ℝ ↦ x) 2 (exp1StateMeasure 0) :=
      memLp_id_exp1StateMeasure 0 2
    have hmem2 : MemLp (fun x : ℝ ↦ Real.cos x) 2 (exp1StateMeasure 0) :=
      memLp_cos_comp aemeasurable_id
    simp only [sub_zero]
    rw [ProbabilityTheory.covariance_eq_sub hmem1 hmem2]
    change (∫ x, x * Real.cos x ∂exp1StateMeasure 0) -
      (∫ x, x ∂exp1StateMeasure 0) * (∫ x, Real.cos x ∂exp1StateMeasure 0) = 0
    rw [exp1StateMeasure_zero, integral_mul_cos_uniformMeasure_symm hr,
      TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
    norm_num
  have hg : exp1OptimalLinearGain exp1DeltaT 0 = -10 := by
    rw [exp1OptimalLinearGain_def, hcov0, exp1DeltaT_def]
    norm_num
  refine ⟨hg, ?_⟩
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hWm := aemeasurable_of_map_exp1NoiseMeasure hW
  have hX4 := memLp_of_map_exp1StateMeasure hX 4
  have hW2 := memLp_of_map_exp1NoiseMeasure hW 2
  have hEW0 : ∫ ω, W ω ∂P = 0 := integral_eq_zero_of_map_exp1NoiseMeasure hW
  let ψ : ℝ → ℝ := fun x ↦ (1 / 10 : ℝ) * Real.cos x + uStar * (1 / 10)
  have hψ_lp : MemLp (fun ω ↦ ψ (X ω)) 2 P :=
    ((memLp_cos_comp hXm).const_mul (1 / 10 : ℝ)).add (memLp_const _)
  have hrew : (fun ω ↦ exp1ClosedLoop exp1DeltaT exp1Alpha (-10) 0 uStar (X ω) (W ω)) =
      fun ω ↦ ψ (X ω) + (1 / 10 : ℝ) * X ω ^ 2 * W ω := by
    ext ω; dsimp only [ψ]; simp only [exp1ClosedLoop_apply, exp1DeltaT_def, exp1Alpha_def]; ring
  rw [hrew, variance_add_state_noise hIndep hX4 hW2 hEW0 (1 / 10 : ℝ) ψ (by fun_prop) hψ_lp]
  have hvar_ψ : Var[fun ω ↦ ψ (X ω); P] =
      ((1 + Real.sin 1) / 2 - 4 * Real.sin (1 / 2) ^ 2) / 100 := by
    dsimp only [ψ]
    rw [ProbabilityTheory.variance_add_const
        ((memLp_cos_comp hXm).const_mul (1 / 10 : ℝ)).aestronglyMeasurable,
      ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_eq_sub (memLp_cos_comp hXm)]
    have hcos_map : (∫ ω, Real.cos (X ω) ^ 2 ∂P) = (1 + Real.sin 1) / 2 := by
      rw [integral_comp_map_eq hXm hX (f := fun x ↦ Real.cos x ^ 2)
          (Real.continuous_cos.pow 2).aestronglyMeasurable,
        exp1StateMeasure_zero]
      have htbl := exp1_mixed_moments_symm_table.2.2.1
      rw [exp1MixedMomentSymm_def] at htbl
      simpa using htbl
    have hcos1_map : (∫ ω, Real.cos (X ω) ∂P) = 2 * Real.sin (1 / 2) := by
      rw [integral_comp_map_eq hXm hX Real.continuous_cos.aestronglyMeasurable,
        exp1StateMeasure_zero]
      have htbl := exp1_mixed_moments_symm_table.2.1.1
      rw [exp1MixedMomentSymm_def] at htbl
      simpa using htbl
    change (1 / 10 : ℝ) ^ 2 * ((∫ ω, Real.cos (X ω) ^ 2 ∂P) - (∫ ω, Real.cos (X ω) ∂P) ^ 2) = _
    rw [hcos_map, hcos1_map]
    ring
  have hvar_N : Var[fun ω ↦ (1 / 10 : ℝ) * X ω ^ 2 * W ω; P] = 1 / 800000 := by
    have hX2_lp : MemLp (fun ω ↦ X ω ^ 2) 2 P := memLp_pow_of_memLp_four hX4
    have hX4_int : Integrable (fun ω ↦ X ω ^ 4) P :=
      hX2_lp.integrable_sq.congr (ae_of_all _ fun ω ↦ by ring)
    have hW2_int : Integrable (fun ω ↦ W ω ^ 2) P := hW2.integrable_sq
    have hIndep4 : ((fun x : ℝ ↦ x ^ 4) ∘ X) ⟂ᵢ[P] ((fun w : ℝ ↦ w ^ 2) ∘ W) :=
      hIndep.comp (measurable_id.pow_const 4) (measurable_id.pow_const 2)
    have hN_meas : AEMeasurable (fun ω ↦ (1 / 10 : ℝ) * X ω ^ 2 * W ω) P :=
      (((hX2_lp.const_mul (1 / 10 : ℝ)).aestronglyMeasurable).mul
        hW2.aestronglyMeasurable).aemeasurable
    have hEN0 : P[fun ω ↦ (1 / 10 : ℝ) * X ω ^ 2 * W ω] = 0 := by
      rw [show (fun ω ↦ (1 / 10 : ℝ) * X ω ^ 2 * W ω) =
        fun ω ↦ (1 / 10 : ℝ) * (X ω ^ 2 * W ω) by ext ω; ring, integral_const_mul,
        show (fun ω ↦ X ω ^ 2 * W ω) = ((fun x : ℝ ↦ x ^ 2) ∘ X) * W from rfl]
      have hIndep2 : ((fun x : ℝ ↦ x ^ 2) ∘ X) ⟂ᵢ[P] W :=
        hIndep.comp (measurable_id.pow_const 2) measurable_id
      rw [hIndep2.integral_mul_eq_mul_integral
        hX2_lp.aestronglyMeasurable (hW2.integrable one_le_two).aestronglyMeasurable,
        hEW0, mul_zero, mul_zero]
    rw [ProbabilityTheory.variance_of_integral_eq_zero hN_meas hEN0]
    have hsq : (fun ω ↦ ((1 / 10 : ℝ) * X ω ^ 2 * W ω) ^ 2) =
        fun ω ↦ (1 / 100 : ℝ) * (X ω ^ 4 * W ω ^ 2) := by
      ext ω; ring
    rw [hsq, integral_const_mul,
      show (fun ω ↦ X ω ^ 4 * W ω ^ 2) =
        ((fun x : ℝ ↦ x ^ 4) ∘ X) * ((fun w : ℝ ↦ w ^ 2) ∘ W) from rfl,
      hIndep4.integral_mul_eq_mul_integral
        hX4_int.aestronglyMeasurable hW2_int.aestronglyMeasurable]
    change (1 / 100 : ℝ) * ((∫ ω, X ω ^ 4 ∂P) * (∫ ω, W ω ^ 2 ∂P)) = 1 / 800000
    have hX4_map : ∫ ω, X ω ^ 4 ∂P = 1 / 80 := by
      rw [integral_comp_map_eq hXm hX (f := fun x ↦ x ^ 4) (continuous_pow 4).aestronglyMeasurable,
        exp1StateMeasure_zero]
      have htbl := exp1_mixed_moments_symm_table.1.2.2.2.2
      rw [exp1MixedMomentSymm_def] at htbl
      simpa using htbl
    have hW2_map : ∫ ω, W ω ^ 2 ∂P = 1 / 100 := by
      rw [integral_comp_map_eq hWm hW (f := fun w ↦ w ^ 2) (continuous_pow 2).aestronglyMeasurable]
      exact exp1_noise_moments.2.2
    rw [hX4_map, hW2_map]
    norm_num
  rw [hvar_ψ, hvar_N]

/-! ### Quadratic State Feedback: Erratum Counterexample and Sharp Repair (`exp1.tex:26`) -/

/-- Nonlinear quadratic state-feedback controller (`section/7exp/exp1.tex:26`):
`u(k) = g₁(k)(x(k) - x*(k)) + g₂(k)(x(k) - x*(k))² + u*(k)`. -/
def exp1QuadControl (g₁ g₂ xStar uStar x : ℝ) : ℝ :=
  g₁ * (x - xStar) + g₂ * (x - xStar) ^ 2 + uStar

theorem exp1QuadControl_def :
    exp1QuadControl = fun g₁ g₂ xStar uStar x ↦
      g₁ * (x - xStar) + g₂ * (x - xStar) ^ 2 + uStar := by
  rfl

@[simp]
theorem exp1QuadControl_apply (g₁ g₂ xStar uStar x : ℝ) :
    exp1QuadControl g₁ g₂ xStar uStar x =
      g₁ * (x - xStar) + g₂ * (x - xStar) ^ 2 + uStar := by
  rfl

/-- At `g₂ = 0`, the quadratic state-feedback controller reduces to `exp1LinearControl`. -/
theorem exp1QuadControl_zero_right (g₁ xStar uStar x : ℝ) :
    exp1QuadControl g₁ 0 xStar uStar x = exp1LinearControl g₁ xStar uStar x := by
  simp

/-- Closed-loop one-step transition under quadratic state feedback (`section/7exp/exp1.tex:26`). -/
def exp1QuadClosedLoop (ΔT α g₁ g₂ xStar uStar x w : ℝ) : ℝ :=
  exp1Step ΔT α x (exp1QuadControl g₁ g₂ xStar uStar x) w

theorem exp1QuadClosedLoop_def :
    exp1QuadClosedLoop = fun ΔT α g₁ g₂ xStar uStar x w ↦
      exp1Step ΔT α x (exp1QuadControl g₁ g₂ xStar uStar x) w := by
  rfl

@[simp]
theorem exp1QuadClosedLoop_apply (ΔT α g₁ g₂ xStar uStar x w : ℝ) :
    exp1QuadClosedLoop ΔT α g₁ g₂ xStar uStar x w =
      x + Real.cos x * ΔT + (g₁ * (x - xStar) + g₂ * (x - xStar) ^ 2 + uStar) * ΔT +
        α * x ^ 2 * w := by
  rfl

/-- At `g₂ = 0`, the quadratic closed-loop transition reduces to `exp1ClosedLoop`. -/
theorem exp1QuadClosedLoop_zero_right (ΔT α g₁ xStar uStar x w : ℝ) :
    exp1QuadClosedLoop ΔT α g₁ 0 xStar uStar x w = exp1ClosedLoop ΔT α g₁ xStar uStar x w := by
  simp

/-- Exact additive decoupling of `Var[x(k+1)]` under quadratic feedback on `Uniform(x* - 1/2,
x* + 1/2)`: because `Cov(X - x*, (X - x*)²) = 0` by oddness around `x*`, the linear and quadratic
gain contributions separate cleanly with `Var((X - x*)²) = 1 / 180`. -/
theorem exp1_quad_variance_decoupled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) (ΔT α g₁ g₂ uStar : ℝ) :
    Var[fun ω ↦ exp1QuadClosedLoop ΔT α g₁ g₂ xStar uStar (X ω) (W ω); P] =
      Var[fun ω ↦ exp1ClosedLoop ΔT α g₁ xStar uStar (X ω) (W ω); P] +
        (ΔT ^ 2 / 180) * g₂ ^ 2 +
        2 * ΔT ^ 2 * cov[fun ω ↦ Real.cos (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] * g₂ := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hX4 := memLp_of_map_exp1StateMeasure hX 4
  have hX2 := memLp_of_map_exp1StateMeasure hX 2
  have hW2 := memLp_of_map_exp1NoiseMeasure hW 2
  have hEW0 : ∫ ω, W ω ∂P = 0 := integral_eq_zero_of_map_exp1NoiseMeasure hW
  let ψ₁ : ℝ → ℝ := fun x ↦ (x + ΔT * Real.cos x + uStar * ΔT) + (g₁ * ΔT) * (x - xStar)
  let ψ₂ : ℝ → ℝ := fun x ↦ ψ₁ x + (g₂ * ΔT) * (x - xStar) ^ 2
  have hcos_lp : MemLp (fun ω ↦ Real.cos (X ω)) 2 P := memLp_cos_comp hXm
  have hA0_lp : MemLp (fun ω ↦ X ω + ΔT * Real.cos (X ω)) 2 P := hX2.add (hcos_lp.const_mul ΔT)
  have hA_lp : MemLp (fun ω ↦ X ω + ΔT * Real.cos (X ω) + uStar * ΔT) 2 P :=
    hA0_lp.add (memLp_const _)
  have hZ_lp : MemLp (fun ω ↦ X ω - xStar) 2 P := hX2.sub (memLp_const _)
  have hZ2_lp : MemLp (fun ω ↦ (X ω - xStar) ^ 2) 2 P :=
    memLp_pow_of_memLp_four (hX4.sub (memLp_const _))
  have hψ₁_lp : MemLp (fun ω ↦ ψ₁ (X ω)) 2 P := hA_lp.add (hZ_lp.const_mul (g₁ * ΔT))
  have hψ₂_lp : MemLp (fun ω ↦ ψ₂ (X ω)) 2 P := hψ₁_lp.add (hZ2_lp.const_mul (g₂ * ΔT))
  have hrew1 : (fun ω ↦ exp1ClosedLoop ΔT α g₁ xStar uStar (X ω) (W ω)) =
      fun ω ↦ ψ₁ (X ω) + α * X ω ^ 2 * W ω := by
    ext ω; dsimp only [ψ₁]; simp only [exp1ClosedLoop_apply]; ring
  have hrew2 : (fun ω ↦ exp1QuadClosedLoop ΔT α g₁ g₂ xStar uStar (X ω) (W ω)) =
      fun ω ↦ ψ₂ (X ω) + α * X ω ^ 2 * W ω := by
    ext ω; dsimp only [ψ₂, ψ₁]; simp only [exp1QuadClosedLoop_apply]; ring
  rw [hrew2, hrew1,
    variance_add_state_noise hIndep hX4 hW2 hEW0 α ψ₂ (by fun_prop) hψ₂_lp,
    variance_add_state_noise hIndep hX4 hW2 hEW0 α ψ₁ (by fun_prop) hψ₁_lp]
  have hsplit_ψ₂ : Var[fun ω ↦ ψ₂ (X ω); P] =
      Var[fun ω ↦ ψ₁ (X ω); P] +
        2 * (g₂ * ΔT) * cov[fun ω ↦ ψ₁ (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] +
        (g₂ * ΔT) ^ 2 * Var[fun ω ↦ (X ω - xStar) ^ 2; P] := by
    dsimp only [ψ₂]
    rw [ProbabilityTheory.variance_fun_add hψ₁_lp (hZ2_lp.const_mul (g₂ * ΔT)),
      ProbabilityTheory.variance_const_mul, ProbabilityTheory.covariance_const_mul_right]
    ring
  have hlawZ : MemLp (fun x : ℝ ↦ x - xStar) 2 (exp1StateMeasure xStar) :=
    (memLp_id_exp1StateMeasure xStar 2).sub (memLp_const _)
  have hlawZ2 : MemLp (fun x : ℝ ↦ (x - xStar) ^ 2) 2 (exp1StateMeasure xStar) :=
    memLp_pow_of_memLp_four ((memLp_id_exp1StateMeasure xStar 4).sub (memLp_const _))
  have hvarZ2 : Var[fun ω ↦ (X ω - xStar) ^ 2; P] = 1 / 180 := by
    have hcontZ2 : Continuous (fun x : ℝ ↦ (x - xStar) ^ 2) := by fun_prop
    have hmap := ProbabilityTheory.variance_map (X := fun x : ℝ ↦ (x - xStar) ^ 2)
      hcontZ2.aestronglyMeasurable.aemeasurable hXm
    rw [hX, ProbabilityTheory.variance_eq_sub hlawZ2] at hmap
    have h4 : ∫ x, ((x - xStar) ^ 2) ^ 2 ∂exp1StateMeasure xStar = 1 / 80 := by
      rw [integral_exp1StateMeasure_eq_symm xStar,
        show (fun z : ℝ ↦ ((xStar + z - xStar) ^ 2) ^ 2) = fun z : ℝ ↦ z ^ 4 * Real.cos z ^ 0
          by ext z; ring]
      exact exp1_mixed_moments_symm_table.1.2.2.2.2
    have h2 : ∫ x, (x - xStar) ^ 2 ∂exp1StateMeasure xStar = 1 / 12 := by
      rw [integral_exp1StateMeasure_eq_symm xStar,
        show (fun z : ℝ ↦ (xStar + z - xStar) ^ 2) = fun z : ℝ ↦ z ^ 2 * Real.cos z ^ 0
          by ext z; ring]
      exact exp1_mixed_moments_symm_table.1.2.2.1
    change Var[(fun x : ℝ ↦ (x - xStar) ^ 2) ∘ X; P] = 1 / 180
    rw [← hmap]
    change (∫ x, ((x - xStar) ^ 2) ^ 2 ∂exp1StateMeasure xStar) -
      (∫ x, (x - xStar) ^ 2 ∂exp1StateMeasure xStar) ^ 2 = 1 / 180
    rw [h4, h2]
    norm_num
  have hcovZZ2 : cov[fun ω ↦ X ω - xStar, fun ω ↦ (X ω - xStar) ^ 2; P] = 0 := by
    have hcontZ : Continuous (fun x : ℝ ↦ x - xStar) := by fun_prop
    have hcontZ2 : Continuous (fun x : ℝ ↦ (x - xStar) ^ 2) := by fun_prop
    have hmap := ProbabilityTheory.covariance_map_fun
      hcontZ.aestronglyMeasurable hcontZ2.aestronglyMeasurable hXm
    rw [hX, ProbabilityTheory.covariance_eq_sub hlawZ hlawZ2] at hmap
    have h3 : ∫ x, (x - xStar) * (x - xStar) ^ 2 ∂exp1StateMeasure xStar = 0 := by
      rw [integral_exp1StateMeasure_eq_symm xStar,
        show (fun z : ℝ ↦ (xStar + z - xStar) * (xStar + z - xStar) ^ 2) =
          fun z : ℝ ↦ z ^ 3 * Real.cos z ^ 0 by ext z; ring]
      exact exp1_mixed_moments_symm_table.1.2.2.2.1
    have h1 : ∫ x, (x - xStar) ∂exp1StateMeasure xStar = 0 := by
      rw [integral_exp1StateMeasure_eq_symm xStar,
        show (fun z : ℝ ↦ xStar + z - xStar) = fun z : ℝ ↦ z ^ 1 * Real.cos z ^ 0 by ext z; ring]
      exact exp1_mixed_moments_symm_table.1.2.1
    rw [← hmap]
    change (∫ x, (x - xStar) * (x - xStar) ^ 2 ∂exp1StateMeasure xStar) -
      (∫ x, (x - xStar) ∂exp1StateMeasure xStar) *
        (∫ x, (x - xStar) ^ 2 ∂exp1StateMeasure xStar) = 0
    rw [h3, h1]
    norm_num
  have hcovψZ2 : cov[fun ω ↦ ψ₁ (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] =
      ΔT * cov[fun ω ↦ Real.cos (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] := by
    have hrew_ψ : (fun ω ↦ ψ₁ (X ω)) =
        fun ω ↦ ((1 + g₁ * ΔT) * (X ω - xStar) + ΔT * Real.cos (X ω)) +
          (xStar + uStar * ΔT) := by
      ext ω; dsimp only [ψ₁]; ring
    have hint_lin : Integrable
        (fun ω ↦ (1 + g₁ * ΔT) * (X ω - xStar) + ΔT * Real.cos (X ω)) P :=
      ((hZ_lp.const_mul (1 + g₁ * ΔT)).integrable one_le_two).add
        ((hcos_lp.const_mul ΔT).integrable one_le_two)
    rw [hrew_ψ, ProbabilityTheory.covariance_add_const_left hint_lin,
      show (fun ω ↦ (1 + g₁ * ΔT) * (X ω - xStar) + ΔT * Real.cos (X ω)) =
        (fun ω ↦ (1 + g₁ * ΔT) * (X ω - xStar)) + (fun ω ↦ ΔT * Real.cos (X ω)) from rfl,
      ProbabilityTheory.covariance_add_left
        (hZ_lp.const_mul _) (hcos_lp.const_mul ΔT) hZ2_lp]
    change cov[fun ω ↦ (1 + g₁ * ΔT) * (X ω - xStar), fun ω ↦ (X ω - xStar) ^ 2; P] +
        cov[fun ω ↦ ΔT * Real.cos (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] = _
    rw [ProbabilityTheory.covariance_const_mul_left,
      ProbabilityTheory.covariance_const_mul_left, hcovZZ2]
    ring
  rw [hsplit_ψ₂, hvarZ2, hcovψZ2]
  ring

/-- Exact covariance `Cov(cos X, X²) = 2 cos(1/2) - (11/3) sin(1/2)` under `Uniform(-1/2, 1/2)`. -/
theorem cov_cos_sq_exp1StateMeasure_zero :
    cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] =
      2 * Real.cos (1 / 2) - (11 / 3) * Real.sin (1 / 2) := by
  have hcos_lp : MemLp Real.cos 2 (exp1StateMeasure 0) :=
    memLp_cos_comp aemeasurable_id
  have hsq_lp : MemLp (fun x : ℝ ↦ x ^ 2) 2 (exp1StateMeasure 0) :=
    memLp_pow_of_memLp_four (memLp_id_exp1StateMeasure 0 4)
  rw [ProbabilityTheory.covariance_eq_sub hcos_lp hsq_lp]
  change (∫ x, Real.cos x * x ^ 2 ∂exp1StateMeasure 0) -
    (∫ x, Real.cos x ∂exp1StateMeasure 0) * (∫ x, x ^ 2 ∂exp1StateMeasure 0) = _
  have hprod : (∫ x, Real.cos x * x ^ 2 ∂exp1StateMeasure 0) = exp1MixedMomentSymm 2 1 := by
    rw [exp1StateMeasure_zero, exp1MixedMomentSymm_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hcos : (∫ x, Real.cos x ∂exp1StateMeasure 0) = exp1MixedMomentSymm 0 1 := by
    rw [exp1StateMeasure_zero, exp1MixedMomentSymm_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hsq : (∫ x, x ^ 2 ∂exp1StateMeasure 0) = exp1MixedMomentSymm 2 0 := by
    rw [exp1StateMeasure_zero, exp1MixedMomentSymm_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hprod, hcos, hsq, exp1_mixed_moments_symm_table.2.1.2.2.1,
    exp1_mixed_moments_symm_table.2.1.1, exp1_mixed_moments_symm_table.1.2.2.1]
  ring

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2))
        (-Real.sin t - (0 - (2 : ℝ) * t ^ (2 - 1) / 2)) t :=
      (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
    rw [hd.deriv]
    norm_num
    linarith [Real.sin_le ht0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6))
        (Real.cos t - (1 - (3 : ℝ) * t ^ (3 - 1) / 6)) t :=
      (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
    rw [hd.deriv]
    norm_num
    linarith [one_sub_sq_div_two_le_cos ht0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

private lemma cos_le_one_sub_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono :
      MonotoneOn (fun t : ℝ ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
        (0 - (2 : ℝ) * t ^ (2 - 1) / 2 + (4 : ℝ) * t ^ (4 - 1) / 24 - (-Real.sin t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
    rw [hd.deriv]
    norm_num
    linarith [sub_cube_div_six_le_sin ht0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self] at h0
  linarith

/-- Strict negativity of `Cov(cos X, X²)` on `Uniform(-1/2, 1/2)`:
`2 cos(1/2) - (11/3) sin(1/2) ≤ -1 / 576 < 0`. -/
theorem cov_cos_sq_exp1StateMeasure_zero_neg :
    cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] < 0 := by
  rw [cov_cos_sq_exp1StateMeasure_zero]
  have hcos := cos_le_one_sub_sq_add_fourth (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsin := sub_cube_div_six_le_sin (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- Unique variance-minimizing quadratic feedback gain `g₂*(x*)` (`section/7exp/exp1.tex:26`):
`g₂*(x*) = -180 Cov(cos X, (X - x*)²)`. -/
def exp1OptimalQuadGain₂ (xStar : ℝ) : ℝ :=
  -180 * cov[Real.cos, fun x : ℝ ↦ (x - xStar) ^ 2; exp1StateMeasure xStar]

theorem exp1OptimalQuadGain₂_def (xStar : ℝ) :
    exp1OptimalQuadGain₂ xStar =
      -180 * cov[Real.cos, fun x : ℝ ↦ (x - xStar) ^ 2; exp1StateMeasure xStar] := by
  rfl

/-- At `x*(0) = 0`, `g₂*(0) = 660 sin(1/2) - 360 cos(1/2) > 0` (and in particular `g₂*(0) ≠ 0`). -/
theorem exp1OptimalQuadGain₂_zero_spec :
    exp1OptimalQuadGain₂ 0 = 660 * Real.sin (1 / 2) - 360 * Real.cos (1 / 2) ∧
      0 < exp1OptimalQuadGain₂ 0 ∧
      exp1OptimalQuadGain₂ 0 ≠ 0 := by
  have heq : exp1OptimalQuadGain₂ 0 = 660 * Real.sin (1 / 2) - 360 * Real.cos (1 / 2) := by
    rw [exp1OptimalQuadGain₂_def]
    simp only [sub_zero]
    rw [cov_cos_sq_exp1StateMeasure_zero]
    ring
  have hpos : 0 < exp1OptimalQuadGain₂ 0 := by
    rw [exp1OptimalQuadGain₂_def]
    simp only [sub_zero]
    linarith [cov_cos_sq_exp1StateMeasure_zero_neg]
  exact ⟨heq, hpos, hpos.ne'⟩

/-- **Erratum Counterexample (`section/7exp/exp1.tex:26`)**:
Under all standing parameters (`ΔT = 0.1`, `α = 0.1`, `x*(0) = 0`, `x(0) ~ Uniform(-0.5, 0.5)`,
`w(0) ~ 𝒩(0, 0.01)`), there exists a quadratic controller `(g₁, g₂)` with `g₂ ≠ 0` (specifically
`g₁ = -10` and `g₂ = 660 sin(1/2) - 360 cos(1/2) > 0`) that achieves strictly smaller variance
`Var[x(1)]` than every controller `(g₁', 0)` with zero quadratic gain. -/
theorem exp1_quad_gain_zero_not_optimal (uStar : ℝ) :
    ∃ g₁ g₂ : ℝ, g₂ ≠ 0 ∧
      ∀ g₁' : ℝ,
        Var[fun p ↦ exp1QuadClosedLoop exp1DeltaT exp1Alpha g₁ g₂ 0 uStar
            (exp1StateRV p) (exp1NoiseRV p); exp1ProdMeasure 0] <
          Var[fun p ↦ exp1QuadClosedLoop exp1DeltaT exp1Alpha g₁' 0 0 uStar
            (exp1StateRV p) (exp1NoiseRV p); exp1ProdMeasure 0] := by
  refine ⟨-10, exp1OptimalQuadGain₂ 0, exp1OptimalQuadGain₂_zero_spec.2.2, fun g₁' ↦ ?_⟩
  have hIndep := indepFun_exp1ProdMeasure 0
  have hX := map_fst_exp1ProdMeasure 0
  have hW := map_snd_exp1ProdMeasure 0
  have hΔT : exp1DeltaT ≠ 0 := by norm_num [exp1DeltaT_def]
  have hlin_min :
      Var[fun p ↦ exp1ClosedLoop exp1DeltaT exp1Alpha (-10) 0 uStar
          (exp1StateRV p) (exp1NoiseRV p); exp1ProdMeasure 0] ≤
        Var[fun p ↦ exp1ClosedLoop exp1DeltaT exp1Alpha g₁' 0 uStar
          (exp1StateRV p) (exp1NoiseRV p); exp1ProdMeasure 0] := by
    rw [← (exp1_linear_optimal_gain_zero hIndep hX hW uStar).1]
    exact ((exp1_linear_optimal_gain_iff hIndep hX hW hΔT exp1Alpha uStar _).mpr rfl) g₁'
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hcov_map :
      cov[fun p ↦ Real.cos (exp1StateRV p), fun p ↦ (exp1StateRV p - 0) ^ 2; exp1ProdMeasure 0] =
        cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] := by
    simp only [sub_zero]
    rw [← hX]
    exact (ProbabilityTheory.covariance_map_fun
      Real.continuous_cos.aestronglyMeasurable
      (continuous_pow 2).aestronglyMeasurable hXm).symm
  rw [exp1_quad_variance_decoupled hIndep hX hW exp1DeltaT exp1Alpha (-10) (exp1OptimalQuadGain₂ 0),
    exp1_quad_variance_decoupled hIndep hX hW exp1DeltaT exp1Alpha g₁' 0,
    hcov_map]
  have hquad_neg :
      (exp1DeltaT ^ 2 / 180) * (exp1OptimalQuadGain₂ 0) ^ 2 +
        2 * exp1DeltaT ^ 2 * cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] *
          exp1OptimalQuadGain₂ 0 < 0 := by
    have h1 : exp1OptimalQuadGain₂ 0 =
        -180 * cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] := by
      simp [exp1OptimalQuadGain₂_def]
    have hne : cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] ≠ 0 :=
      cov_cos_sq_exp1StateMeasure_zero_neg.ne
    have hcalc : (exp1DeltaT ^ 2 / 180) * (exp1OptimalQuadGain₂ 0) ^ 2 +
        2 * exp1DeltaT ^ 2 * cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] *
          exp1OptimalQuadGain₂ 0 =
        -(180 * exp1DeltaT ^ 2 * cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] ^ 2) := by
      rw [h1]
      ring
    rw [hcalc]
    have hpos :
        0 < 180 * exp1DeltaT ^ 2 * cov[Real.cos, fun x : ℝ ↦ x ^ 2; exp1StateMeasure 0] ^ 2 := by
      positivity
    linarith
  linarith

/-- **Sharp Repair (`section/7exp/exp1.tex:26`)**:
For any nominal state `x*`, step size `ΔT ≠ 0`, and quadratic controller `(g₁, g₂)`, `(g₁, g₂)`
globally minimizes `Var[x(k+1)]` if and only if `g₁ = exp1OptimalLinearGain ΔT xStar` and
`g₂ = exp1OptimalQuadGain₂ xStar`. -/
theorem exp1_quad_optimal_gains_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) {ΔT : ℝ} (hΔT : ΔT ≠ 0) (α uStar g₁ g₂ : ℝ) :
    (∀ g₁' g₂' : ℝ,
      Var[fun ω ↦ exp1QuadClosedLoop ΔT α g₁ g₂ xStar uStar (X ω) (W ω); P] ≤
        Var[fun ω ↦ exp1QuadClosedLoop ΔT α g₁' g₂' xStar uStar (X ω) (W ω); P]) ↔
      g₁ = exp1OptimalLinearGain ΔT xStar ∧ g₂ = exp1OptimalQuadGain₂ xStar := by
  have hXm := aemeasurable_of_map_exp1StateMeasure hX
  have hcov2_map :
      cov[fun ω ↦ Real.cos (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] =
        cov[Real.cos, fun x : ℝ ↦ (x - xStar) ^ 2; exp1StateMeasure xStar] := by
    rw [← hX]
    exact (ProbabilityTheory.covariance_map_fun
      Real.continuous_cos.aestronglyMeasurable
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable hXm).symm
  let g₁Star := exp1OptimalLinearGain ΔT xStar
  let g₂Star := exp1OptimalQuadGain₂ xStar
  have hq2 : ∀ h₂ : ℝ,
      ((ΔT ^ 2 / 180) * h₂ ^ 2 +
          2 * ΔT ^ 2 * cov[fun ω ↦ Real.cos (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] * h₂) -
        ((ΔT ^ 2 / 180) * g₂Star ^ 2 +
          2 * ΔT ^ 2 * cov[fun ω ↦ Real.cos (X ω), fun ω ↦ (X ω - xStar) ^ 2; P] * g₂Star) =
        (ΔT ^ 2 / 180) * (h₂ - g₂Star) ^ 2 := by
    intro h₂
    rw [hcov2_map]
    dsimp only [g₂Star]
    rw [exp1OptimalQuadGain₂_def]
    ring
  have hb_pos : 0 < ΔT ^ 2 / 180 := div_pos (sq_pos_of_ne_zero hΔT) (by norm_num)
  constructor
  · intro hmin
    have hg₁ : g₁ = g₁Star := by
      rw [← exp1_linear_optimal_gain_iff hIndep hX hW hΔT α uStar g₁]
      intro g₁'
      have hle := hmin g₁' g₂
      rw [exp1_quad_variance_decoupled hIndep hX hW ΔT α g₁ g₂,
        exp1_quad_variance_decoupled hIndep hX hW ΔT α g₁' g₂] at hle
      linarith
    have hg₂ : g₂ = g₂Star := by
      have hle := hmin g₁ g₂Star
      rw [exp1_quad_variance_decoupled hIndep hX hW ΔT α g₁ g₂,
        exp1_quad_variance_decoupled hIndep hX hW ΔT α g₁ g₂Star] at hle
      have hdiff := hq2 g₂
      have hsq_le : (ΔT ^ 2 / 180) * (g₂ - g₂Star) ^ 2 ≤ 0 := by linarith
      have hsq0 : (g₂ - g₂Star) ^ 2 = 0 := by nlinarith [sq_nonneg (g₂ - g₂Star)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact ⟨hg₁, hg₂⟩
  · rintro ⟨rfl, rfl⟩ g₁' g₂'
    have hlin_le :=
      ((exp1_linear_optimal_gain_iff hIndep hX hW hΔT α uStar g₁Star).mpr rfl) g₁'
    rw [exp1_quad_variance_decoupled hIndep hX hW ΔT α g₁Star g₂Star,
      exp1_quad_variance_decoupled hIndep hX hW ΔT α g₁' g₂']
    have hdiff := hq2 g₂'
    have hnonneg : 0 ≤ (ΔT ^ 2 / 180) * (g₂' - g₂Star) ^ 2 :=
      mul_nonneg hb_pos.le (sq_nonneg _)
    linarith

/-- Necessary and sufficient criterion for `g₂ = 0` to be variance-optimal at nominal state `x*`:
`g₂ = 0` is optimal if and only if `Cov(cos X, (X - x*)²) = 0`. -/
theorem exp1_quad_gain_zero_optimal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {xStar : ℝ}
    (hIndep : X ⟂ᵢ[P] W) (hX : P.map X = exp1StateMeasure xStar)
    (hW : P.map W = exp1NoiseMeasure) {ΔT : ℝ} (hΔT : ΔT ≠ 0) (α uStar : ℝ) :
    (∃ g₁ : ℝ, ∀ g₁' g₂' : ℝ,
      Var[fun ω ↦ exp1QuadClosedLoop ΔT α g₁ 0 xStar uStar (X ω) (W ω); P] ≤
        Var[fun ω ↦ exp1QuadClosedLoop ΔT α g₁' g₂' xStar uStar (X ω) (W ω); P]) ↔
      cov[Real.cos, fun x : ℝ ↦ (x - xStar) ^ 2; exp1StateMeasure xStar] = 0 := by
  constructor
  · rintro ⟨g₁, hmin⟩
    have hg₂ := ((exp1_quad_optimal_gains_iff hIndep hX hW hΔT α uStar g₁ 0).mp hmin).2
    rw [exp1OptimalQuadGain₂_def] at hg₂
    linarith
  · intro hcov0
    refine ⟨exp1OptimalLinearGain ΔT xStar, ?_⟩
    rw [exp1_quad_optimal_gains_iff hIndep hX hW hΔT α uStar]
    refine ⟨rfl, ?_⟩
    rw [exp1OptimalQuadGain₂_def, hcov0, mul_zero]

/-- At `x* = π / 2` and `ΔT = 1/10`, `cos(π/2 + z) = -sin z` is odd in `z = x - π/2`, so
`Cov(cos X, (X - π/2)²) = 0` and the unique optimal quadratic gains are
`g₁*(π/2) = -10 + 12 (2 sin(1/2) - cos(1/2))` and `g₂*(π/2) = 0`. -/
theorem exp1_quad_optimal_gains_pi_div_two :
    exp1OptimalLinearGain exp1DeltaT (Real.pi / 2) =
      -10 + 12 * (2 * Real.sin (1 / 2) - Real.cos (1 / 2)) ∧
    exp1OptimalQuadGain₂ (Real.pi / 2) = 0 := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hcos_shift : ∀ z : ℝ, Real.cos (Real.pi / 2 + z) = -Real.sin z := by
    intro z
    rw [add_comm, Real.cos_add_pi_div_two]
  have hEcos : ∫ x, Real.cos x ∂exp1StateMeasure (Real.pi / 2) = 0 := by
    rw [integral_exp1StateMeasure_eq_symm (Real.pi / 2)]
    simp_rw [hcos_shift]
    exact integral_symm_of_odd fun z ↦ by rw [Real.sin_neg, neg_neg]
  have hmemZ : MemLp (fun x : ℝ ↦ x - Real.pi / 2) 2 (exp1StateMeasure (Real.pi / 2)) :=
    (memLp_id_exp1StateMeasure (Real.pi / 2) 2).sub (memLp_const _)
  have hmemZ2 : MemLp (fun x : ℝ ↦ (x - Real.pi / 2) ^ 2) 2 (exp1StateMeasure (Real.pi / 2)) :=
    memLp_pow_of_memLp_four ((memLp_id_exp1StateMeasure (Real.pi / 2) 4).sub (memLp_const _))
  have hmemCos : MemLp Real.cos 2 (exp1StateMeasure (Real.pi / 2)) :=
    memLp_cos_comp aemeasurable_id
  have hcov1 :
      cov[fun x : ℝ ↦ x - Real.pi / 2, fun x : ℝ ↦ Real.cos x;
        exp1StateMeasure (Real.pi / 2)] =
        -(2 * Real.sin (1 / 2) - Real.cos (1 / 2)) := by
    rw [ProbabilityTheory.covariance_eq_sub hmemZ hmemCos]
    change (∫ x, (x - Real.pi / 2) * Real.cos x ∂exp1StateMeasure (Real.pi / 2)) -
      (∫ x, x - Real.pi / 2 ∂exp1StateMeasure (Real.pi / 2)) *
        (∫ x, Real.cos x ∂exp1StateMeasure (Real.pi / 2)) = _
    rw [hEcos, mul_zero, sub_zero, integral_exp1StateMeasure_eq_symm (Real.pi / 2)]
    have hsim : (fun z : ℝ ↦ (Real.pi / 2 + z - Real.pi / 2) * Real.cos (Real.pi / 2 + z)) =
        fun z : ℝ ↦ -(z * Real.sin z) := by
      ext z; rw [hcos_shift]; ring
    simp_rw [hsim]
    rw [integral_neg, integral_mul_sin_uniformMeasure_symm hr]
    ring
  have hcov2 :
      cov[Real.cos, fun x : ℝ ↦ (x - Real.pi / 2) ^ 2;
        exp1StateMeasure (Real.pi / 2)] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hmemCos hmemZ2]
    change (∫ x, Real.cos x * (x - Real.pi / 2) ^ 2 ∂exp1StateMeasure (Real.pi / 2)) -
      (∫ x, Real.cos x ∂exp1StateMeasure (Real.pi / 2)) *
        (∫ x, (x - Real.pi / 2) ^ 2 ∂exp1StateMeasure (Real.pi / 2)) = 0
    rw [hEcos, zero_mul, sub_zero, integral_exp1StateMeasure_eq_symm (Real.pi / 2)]
    exact integral_symm_of_odd fun z ↦ by
      rw [hcos_shift, hcos_shift, Real.sin_neg]
      ring
  refine ⟨?_, ?_⟩
  · rw [exp1OptimalLinearGain_def, hcov1, exp1DeltaT_def]
    norm_num
    ring
  · rw [exp1OptimalQuadGain₂_def, hcov2, mul_zero]

end Papers.arxiv_2303_01628
