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
public import Papers.arxiv_2303_01628.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Experiment 3: Inverted Pendulum Dynamics, Covariance Optimization, and Joint Non-Vacuity

This module formalizes Section 7.3 (`section/7exp/exp3.tex`) of Weiqiao Han, Ashkan Jasour, and
Brian Williams, *Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear
Robotic Systems* (`arXiv:2303.01628v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_01628.exp3DeltaT`, `Papers.arxiv_2303_01628.exp3Alpha`,
  `Papers.arxiv_2303_01628.exp3TubeEps`, `Papers.arxiv_2303_01628.exp3Horizon`,
  `Papers.arxiv_2303_01628.exp3SwingUpStart`, `Papers.arxiv_2303_01628.exp3SwingUpGoal`:
  time discretization `ΔT = 0.1`, control-dependent noise scale `α = 0.04`, hypercube tube
  half-width `ε = 0.1`, horizon `N = 10`, and swing-up boundary states `(-π, 0)` and `(0, 0)`.
- `Papers.arxiv_2303_01628.exp3Step`, `Papers.arxiv_2303_01628.exp3GainMatrix`,
  `Papers.arxiv_2303_01628.exp3ClosedLoop`,
  `Papers.arxiv_2303_01628.exp3ClosedLoop_eq_closedLoopStep`: discrete-time inverted pendulum
  dynamics with multiplicative control noise `α * u(k) * w` and linear state feedback
  `u(k) = [g₁(k), g₂(k)] (x(k) - x*(k)) + u*(k)`.
- `Papers.arxiv_2303_01628.exp3SinBoxCrossCov`, `Papers.arxiv_2303_01628.exp3SinBoxVar`,
  `Papers.arxiv_2303_01628.exp3NextCovMatrix`,
  `Papers.arxiv_2303_01628.exp3_closedLoop_moments_and_covMatrix`: exact closed-form first
  moments and `2 × 2` next-step covariance matrix `C(g₁, g₂)` under uniform state tube
  uncertainty `Uniform([x* - ε, x* + ε] × [y* - ε, y* + ε])` and standard normal disturbance
  `w ~ N(0, 1)`.
- `Papers.arxiv_2303_01628.exp3OptimalGain₁`, `Papers.arxiv_2303_01628.exp3OptimalGain₁_def`,
  `Papers.arxiv_2303_01628.exp3OptimalGain₂`, `Papers.arxiv_2303_01628.exp3OptimalGain₂_def`,
  `Papers.arxiv_2303_01628.exp3_trace_strict_convex_unique_min`,
  `Papers.arxiv_2303_01628.exp3_swingup_endpoints_strict_reduction`: exact global trace
  minimizer `(g₁*, g₂*)` and strict reduction of both `tr(C)` and `det(C)` at both swing-up
  endpoints `(-π, 0)` and `(0, 0)` compared to open-loop `g₁ = g₂ = 0`.
- `Papers.arxiv_2303_01628.exp3WitnessMeasure`,
  `Papers.arxiv_2303_01628.witness_exp3_swingup_reduction`: joint non-vacuity witness on
  `Ω = ℝ × ℝ × ℝ` verifying probability measure, mutual independence `iIndepFun`, square
  integrability `MemLp`, gain box feasibility `GainInBox`, and strict reduction of
  `stateUncertaintyObj 1 1`.

## Source correspondence

- `section/7exp/exp3.tex:1-17`: `exp3DeltaT`, `exp3Alpha`, `exp3TubeEps`, `exp3Horizon`,
  `exp3SwingUpStart`, `exp3SwingUpGoal`, `exp3Step`, `exp3GainMatrix`, `exp3ClosedLoop`,
  `exp3ClosedLoop_eq_closedLoopStep`.
- `section/7exp/exp3.tex:18-20`: `exp3SinBoxCrossCov`, `exp3SinBoxVar`, `exp3NextCovMatrix`,
  `exp3_closedLoop_moments_and_covMatrix`, `exp3OptimalGain₁`, `exp3OptimalGain₂`,
  `exp3_trace_strict_convex_unique_min`, `exp3_swingup_endpoints_strict_reduction`.
- `section/7exp/exp3.tex:8-22`: `exp3WitnessMeasure`, `witness_exp3_swingup_reduction`.

## Formalization Notes

None in Section 7.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_01628

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal ProbabilityTheory

/-! ### Inverted Pendulum Constants, Dynamics, and Linear State Feedback -/

/-- Time discretization `ΔT = 0.1` in Section 7.3 (`section/7exp/exp3.tex:7`). -/
def exp3DeltaT : ℝ := 1 / 10

theorem exp3DeltaT_def : exp3DeltaT = 1 / 10 := by rfl

/-- Control-dependent noise scaling parameter `α = 0.04` (`section/7exp/exp3.tex:7`). -/
def exp3Alpha : ℝ := 1 / 25

theorem exp3Alpha_def : exp3Alpha = 1 / 25 := by rfl

/-- Hypercube tube half-width `ε = 0.1` for `𝒯(k) = {|x - x*(k)| ≤ 0.1, |y - y*(k)| ≤ 0.1}`
(`section/7exp/exp3.tex:8, 18`). -/
def exp3TubeEps : ℝ := 1 / 10

theorem exp3TubeEps_def : exp3TubeEps = 1 / 10 := by rfl

/-- Planning horizon `N = 10` in Section 7.3 (`section/7exp/exp3.tex:7`). -/
def exp3Horizon : ℕ := 10

theorem exp3Horizon_def : exp3Horizon = 10 := by rfl

/-- Initial swing-up nominal state `(-π, 0)` corresponding to `θ = -180°`
(`section/7exp/exp3.tex:9`). -/
def exp3SwingUpStart : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.pi, 0]

@[simp]
lemma exp3SwingUpStart_zero : exp3SwingUpStart 0 = -Real.pi := by rfl

@[simp]
lemma exp3SwingUpStart_one : exp3SwingUpStart 1 = 0 := by rfl

/-- Target upright nominal state `(0, 0)` corresponding to `θ = 0°`
(`section/7exp/exp3.tex:9`). -/
def exp3SwingUpGoal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 0]

@[simp]
lemma exp3SwingUpGoal_zero : exp3SwingUpGoal 0 = 0 := by rfl

@[simp]
lemma exp3SwingUpGoal_one : exp3SwingUpGoal 1 = 0 := by rfl

/-- Discrete-time inverted pendulum dynamics (`section/7exp/exp3.tex:3-6`):
`x(k+1) = x(k) + y(k) * ΔT`,
`y(k+1) = y(k) + 4 * sin(x(k)) * ΔT + u(k) * ΔT + α * u(k) * w(k)`. -/
def exp3Step (ΔT α : ℝ) (state : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![state 0 + state 1 * ΔT,
      state 1 + 4 * Real.sin (state 0) * ΔT + u 0 * ΔT + α * u 0 * w 0]

theorem exp3Step_def (ΔT α : ℝ) (state : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
    exp3Step ΔT α state u w =
      WithLp.toLp 2
        ![state 0 + state 1 * ΔT,
          state 1 + 4 * Real.sin (state 0) * ΔT + u 0 * ΔT + α * u 0 * w 0] := by
  rfl

@[simp]
lemma exp3Step_zero (ΔT α : ℝ) (state : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
    exp3Step ΔT α state u w 0 = state 0 + state 1 * ΔT := by
  rfl

@[simp]
lemma exp3Step_one (ΔT α : ℝ) (state : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
    exp3Step ΔT α state u w 1 =
      state 1 + 4 * Real.sin (state 0) * ΔT + u 0 * ΔT + α * u 0 * w 0 := by
  rfl

/-- Construct the `1 × 2` feedback gain matrix `G = [g₁, g₂]` (`section/7exp/exp3.tex:12`). -/
def exp3GainMatrix (g₁ g₂ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![g₁, g₂]

@[simp]
lemma exp3GainMatrix_zero_zero (g₁ g₂ : ℝ) : exp3GainMatrix g₁ g₂ 0 0 = g₁ := by rfl

@[simp]
lemma exp3GainMatrix_zero_one (g₁ g₂ : ℝ) : exp3GainMatrix g₁ g₂ 0 1 = g₂ := by rfl

/-- Closed-loop one-step transition of the inverted pendulum under linear state feedback
`u = g₁ (x - x*) + g₂ (y - y*) + u*` (`section/7exp/exp3.tex:11-16`). -/
def exp3ClosedLoop (ΔT α g₁ g₂ xStar yStar uStar x y w : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  closedLoopStep (exp3Step ΔT α)
    (WithLp.toLp 2 ![xStar, yStar])
    (WithLp.toLp 2 ![uStar])
    (exp3GainMatrix g₁ g₂)
    (WithLp.toLp 2 ![x, y])
    (WithLp.toLp 2 ![w])

/-- Exact agreement between `exp3ClosedLoop` and `closedLoopStep` from Section 3. -/
theorem exp3ClosedLoop_eq_closedLoopStep (ΔT α g₁ g₂ xStar yStar uStar x y w : ℝ) :
    exp3ClosedLoop ΔT α g₁ g₂ xStar yStar uStar x y w =
      closedLoopStep (exp3Step ΔT α)
        (WithLp.toLp 2 ![xStar, yStar])
        (WithLp.toLp 2 ![uStar])
        (exp3GainMatrix g₁ g₂)
        (WithLp.toLp 2 ![x, y])
        (WithLp.toLp 2 ![w]) := by
  rfl

@[simp]
lemma exp3ClosedLoop_zero (ΔT α g₁ g₂ xStar yStar uStar x y w : ℝ) :
    exp3ClosedLoop ΔT α g₁ g₂ xStar yStar uStar x y w 0 = x + y * ΔT := by
  simp only [exp3ClosedLoop, closedLoopStep_apply, exp3Step_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp]
lemma exp3ClosedLoop_one (ΔT α g₁ g₂ xStar yStar uStar x y w : ℝ) :
    exp3ClosedLoop ΔT α g₁ g₂ xStar yStar uStar x y w 1 =
      y + 4 * Real.sin x * ΔT +
        (g₁ * (x - xStar) + g₂ * (y - yStar) + uStar) * ΔT +
        α * (g₁ * (x - xStar) + g₂ * (y - yStar) + uStar) * w := by
  simp only [exp3ClosedLoop, closedLoopStep_apply, exp3Step_one, linearFeedback_apply,
    Fin.sum_univ_two, exp3GainMatrix_zero_zero, exp3GainMatrix_zero_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### Exact Uniform Trigonometric Moments & 2×2 Next-Step Covariance Matrix -/

/-- Closed-form cross-covariance `Cov(X - x*, sin X) = cos(x*) * (sin ε - ε cos ε) / ε`
for `X ~ Uniform(x* - ε, x* + ε)`. -/
def exp3SinBoxCrossCov (xStar ε : ℝ) : ℝ :=
  Real.cos xStar * ((Real.sin ε - ε * Real.cos ε) / ε)

theorem exp3SinBoxCrossCov_def (xStar ε : ℝ) :
    exp3SinBoxCrossCov xStar ε = Real.cos xStar * ((Real.sin ε - ε * Real.cos ε) / ε) := by
  rfl

/-- Closed-form variance `Var(sin X) = (1 - cos(2 x*) sin(2 ε) / (2 ε)) / 2 -
((sin ε / ε) sin x*)²` for `X ~ Uniform(x* - ε, x* + ε)`. -/
def exp3SinBoxVar (xStar ε : ℝ) : ℝ :=
  (1 - Real.cos (2 * xStar) * (Real.sin (2 * ε) / (2 * ε))) / 2 -
    ((Real.sin ε / ε) * Real.sin xStar) ^ 2

theorem exp3SinBoxVar_def (xStar ε : ℝ) :
    exp3SinBoxVar xStar ε =
      (1 - Real.cos (2 * xStar) * (Real.sin (2 * ε) / (2 * ε))) / 2 -
        ((Real.sin ε / ε) * Real.sin xStar) ^ 2 := by
  rfl

/-- Exact closed-form `2 × 2` covariance matrix `C(g₁, g₂)` of the inverted pendulum state
`(x(k+1), y(k+1))` under `X ~ Uniform(x* - ε, x* + ε)`, `Y ~ Uniform(y* - ε, y* + ε)`,
and `w ~ N(0, 1)` (`section/7exp/exp3.tex:18-20`). -/
def exp3NextCovMatrix (ΔT α ε xStar uStar g₁ g₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(ε ^ 2 / 3) * (1 + ΔT ^ 2),
     (ε ^ 2 / 3) * (ΔT * g₁ + ΔT * (1 + ΔT * g₂)) + 4 * ΔT * exp3SinBoxCrossCov xStar ε;
     (ε ^ 2 / 3) * (ΔT * g₁ + ΔT * (1 + ΔT * g₂)) + 4 * ΔT * exp3SinBoxCrossCov xStar ε,
     (ε ^ 2 / 3) * ((ΔT ^ 2 + α ^ 2) * g₁ ^ 2 + (ΔT ^ 2 + α ^ 2) * g₂ ^ 2 + 2 * ΔT * g₂ + 1) +
       8 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε * g₁ +
       16 * ΔT ^ 2 * exp3SinBoxVar xStar ε + α ^ 2 * uStar ^ 2]

@[simp]
lemma exp3NextCovMatrix_zero_zero (ΔT α ε xStar uStar g₁ g₂ : ℝ) :
    exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂ 0 0 = (ε ^ 2 / 3) * (1 + ΔT ^ 2) := by
  rfl

@[simp]
lemma exp3NextCovMatrix_zero_one (ΔT α ε xStar uStar g₁ g₂ : ℝ) :
    exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂ 0 1 =
      (ε ^ 2 / 3) * (ΔT * g₁ + ΔT * (1 + ΔT * g₂)) + 4 * ΔT * exp3SinBoxCrossCov xStar ε := by
  rfl

@[simp]
lemma exp3NextCovMatrix_one_zero (ΔT α ε xStar uStar g₁ g₂ : ℝ) :
    exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂ 1 0 =
      (ε ^ 2 / 3) * (ΔT * g₁ + ΔT * (1 + ΔT * g₂)) + 4 * ΔT * exp3SinBoxCrossCov xStar ε := by
  rfl

@[simp]
lemma exp3NextCovMatrix_one_one (ΔT α ε xStar uStar g₁ g₂ : ℝ) :
    exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂ 1 1 =
      (ε ^ 2 / 3) * ((ΔT ^ 2 + α ^ 2) * g₁ ^ 2 + (ΔT ^ 2 + α ^ 2) * g₂ ^ 2 + 2 * ΔT * g₂ + 1) +
        8 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε * g₁ +
        16 * ΔT ^ 2 * exp3SinBoxVar xStar ε + α ^ 2 * uStar ^ 2 := by
  rfl

private lemma integral_cos_two_mul_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, Real.cos (2 * x) ∂TauCeti.Probability.uniformMeasure (-r) r =
      Real.sin (2 * r) / (2 * r) := by
  have h := integral_cos_uniformMeasure (a := -r) (b := r) (by linarith)
    (two_ne_zero : (2 : ℝ) ≠ 0) 0
  simp only [add_zero] at h
  rw [h, show 2 * -r = -(2 * r) by ring, Real.sin_neg]
  field_simp [hr.ne']

private lemma integral_sin_two_mul_uniformMeasure_symm {r : ℝ} (hr : 0 < r) :
    ∫ x, Real.sin (2 * x) ∂TauCeti.Probability.uniformMeasure (-r) r = 0 := by
  have h := integral_sin_uniformMeasure (a := -r) (b := r) (by linarith)
    (two_ne_zero : (2 : ℝ) ≠ 0) 0
  simp only [add_zero] at h
  rw [h, show 2 * -r = -(2 * r) by ring, Real.cos_neg, sub_self, zero_div]

private lemma shifted_uniform_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {xStar ε : ℝ} (hε : 0 < ε)
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure (xStar - ε) (xStar + ε)) P) :
    let δX : Ω → ℝ := fun ω ↦ X ω - xStar
    HasLaw δX (TauCeti.Probability.uniformMeasure (-ε) ε) P ∧
      MemLp δX 2 P ∧
      (∫ ω, δX ω ∂P = 0) ∧
      (∫ ω, δX ω ^ 2 ∂P = ε ^ 2 / 3) ∧
      (∫ ω, Real.sin (X ω) ∂P = (Real.sin ε / ε) * Real.sin xStar) ∧
      (∫ ω, δX ω * Real.sin (X ω) ∂P = exp3SinBoxCrossCov xStar ε) ∧
      (∫ ω, Real.sin (X ω) ^ 2 ∂P =
        (1 - Real.cos (2 * xStar) * (Real.sin (2 * ε) / (2 * ε))) / 2) := by
  intro δX
  have hab : xStar - ε < xStar + ε := by linarith
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hmap1 : (TauCeti.Probability.uniformMeasure 0 1).map
      (fun u : ℝ ↦ (xStar - ε) + ((xStar + ε) - (xStar - ε)) * u) =
      TauCeti.Probability.uniformMeasure (xStar - ε) (xStar + ε) :=
    TauCeti.Probability.map_uniformMeasure_affine hab
  have hmap2 : (TauCeti.Probability.uniformMeasure 0 1).map
      (fun u : ℝ ↦ (-ε) + (ε - (-ε)) * u) =
      TauCeti.Probability.uniformMeasure (-ε) ε :=
    TauCeti.Probability.map_uniformMeasure_affine (by linarith)
  have hδX_law : HasLaw δX (TauCeti.Probability.uniformMeasure (-ε) ε) P := by
    have hf : Measurable (fun x : ℝ ↦ x - xStar) := by fun_prop
    have hg : Measurable (fun u : ℝ ↦ xStar - ε + (xStar + ε - (xStar - ε)) * u) := by fun_prop
    refine ⟨hf.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hmk := hX.aemeasurable.ae_eq_mk
    have hcomp : P.map δX = (P.map X).map (fun x ↦ x - xStar) := by
      calc P.map δX = P.map ((fun x ↦ x - xStar) ∘ hX.aemeasurable.mk X) :=
            Measure.map_congr (hmk.fun_comp (fun x ↦ x - xStar))
        _ = (P.map (hX.aemeasurable.mk X)).map (fun x ↦ x - xStar) :=
            (Measure.map_map hf hX.aemeasurable.measurable_mk).symm
        _ = (P.map X).map (fun x ↦ x - xStar) := by rw [Measure.map_congr hmk]
    rw [hcomp, hX.map_eq, ← hmap1, ← hmap2, Measure.map_map hf hg]
    congr 1; ext u; dsimp only [Function.comp_def]; ring
  have hMem_δX : MemLp δX 2 P := by
    refine MemLp.of_bound hδX_law.aemeasurable.aestronglyMeasurable ε ?_
    have hae : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-ε) ε, x ∈ Set.Ioc (-ε) ε :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [ae_of_ae_map hδX_law.aemeasurable (hδX_law.map_eq.symm ▸ hae)] with ω hω
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hω.1], hω.2⟩
  have h1 : ∫ ω, δX ω ∂P = 0 := by
    have h := hδX_law.integral_comp continuous_id.aestronglyMeasurable
    simpa [Function.comp_def] using h.trans
      (by simpa using integral_pow_odd_uniformMeasure_symm hε 0)
  have h2 : ∫ ω, δX ω ^ 2 ∂P = ε ^ 2 / 3 := by
    have h := hδX_law.integral_comp ((continuous_pow 2).aestronglyMeasurable)
    simpa [Function.comp_def] using h.trans (integral_sq_uniformMeasure_symm hε)
  have hsin_eq : ∀ ω, Real.sin (X ω) =
      Real.sin xStar * Real.cos (δX ω) + Real.cos xStar * Real.sin (δX ω) := by
    intro ω; rw [show X ω = xStar + δX ω by dsimp only [δX]; ring, Real.sin_add]
  have hcos_int : ∫ ω, Real.cos (δX ω) ∂P = Real.sin ε / ε := by
    have h := hδX_law.integral_comp Real.continuous_cos.aestronglyMeasurable
    simpa [Function.comp_def] using h.trans (integral_cos_uniformMeasure_symm hε)
  have hsin_int : ∫ ω, Real.sin (δX ω) ∂P = 0 := by
    have h := hδX_law.integral_comp Real.continuous_sin.aestronglyMeasurable
    simpa [Function.comp_def] using h.trans (integral_sin_uniformMeasure_symm hε)
  have h3 : ∫ ω, Real.sin (X ω) ∂P = (Real.sin ε / ε) * Real.sin xStar := by
    simp_rw [hsin_eq]
    have hc : Integrable (fun ω ↦ Real.cos (δX ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_cos.measurable.comp_aemeasurable hδX_law.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one _)
    have hs : Integrable (fun ω ↦ Real.sin (δX ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_sin.measurable.comp_aemeasurable hδX_law.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa using Real.abs_sin_le_one _)
    rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, hcos_int, hsin_int]; ring
  have h4 : ∫ ω, δX ω * Real.sin (X ω) ∂P = exp3SinBoxCrossCov xStar ε := by
    have hpt : ∀ ω, δX ω * Real.sin (X ω) =
        Real.sin xStar * (δX ω * Real.cos (δX ω)) +
          Real.cos xStar * (δX ω * Real.sin (δX ω)) := by
      intro ω; rw [hsin_eq ω]; ring
    simp_rw [hpt]
    have hc : Integrable (fun ω ↦ δX ω * Real.cos (δX ω)) P := by
      refine (hMem_δX.integrable one_le_two).norm.mono'
        ((continuous_id.mul Real.continuous_cos).measurable.comp_aemeasurable
          hδX_law.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hs : Integrable (fun ω ↦ δX ω * Real.sin (δX ω)) P := by
      refine (hMem_δX.integrable one_le_two).norm.mono'
        ((continuous_id.mul Real.continuous_sin).measurable.comp_aemeasurable
          hδX_law.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hmc : ∫ ω, δX ω * Real.cos (δX ω) ∂P = 0 := by
      have h := hδX_law.integral_comp (continuous_id.mul Real.continuous_cos).aestronglyMeasurable
      simpa [Function.comp_def] using h.trans (integral_mul_cos_uniformMeasure_symm hε)
    have hms : ∫ ω, δX ω * Real.sin (δX ω) ∂P = (Real.sin ε - ε * Real.cos ε) / ε := by
      have h := hδX_law.integral_comp (continuous_id.mul Real.continuous_sin).aestronglyMeasurable
      simpa [Function.comp_def] using h.trans (integral_mul_sin_uniformMeasure_symm hε)
    rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, hmc, hms, exp3SinBoxCrossCov_def]; ring
  have h5 : ∫ ω, Real.sin (X ω) ^ 2 ∂P =
      (1 - Real.cos (2 * xStar) * (Real.sin (2 * ε) / (2 * ε))) / 2 := by
    let subTerm : Ω → ℝ := fun ω ↦
      Real.cos (2 * xStar) * Real.cos (2 * δX ω) - Real.sin (2 * xStar) * Real.sin (2 * δX ω)
    have hpt : ∀ ω, Real.sin (X ω) ^ 2 = (1 - subTerm ω) / 2 := by
      intro ω; dsimp only [subTerm]
      have h2 := Real.cos_two_mul_eq_one_sub (X ω)
      have hadd : 2 * X ω = 2 * xStar + 2 * δX ω := by dsimp only [δX]; ring
      rw [hadd, Real.cos_add] at h2; linarith
    simp_rw [hpt]
    have hc2 : Integrable (fun ω ↦ Real.cos (2 * δX ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * x)).measurable.comp_aemeasurable
          hδX_law.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa using Real.abs_cos_le_one _)
    have hs2 : Integrable (fun ω ↦ Real.sin (2 * δX ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (2 * x)).measurable.comp_aemeasurable
          hδX_law.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simpa using Real.abs_sin_le_one _)
    have hic2 : ∫ ω, Real.cos (2 * δX ω) ∂P = Real.sin (2 * ε) / (2 * ε) := by
      have h := hδX_law.integral_comp
        (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (2 * x)).aestronglyMeasurable
      simpa [Function.comp_def] using h.trans (integral_cos_two_mul_uniformMeasure_symm hε)
    have his2 : ∫ ω, Real.sin (2 * δX ω) ∂P = 0 := by
      have h := hδX_law.integral_comp
        (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (2 * x)).aestronglyMeasurable
      simpa [Function.comp_def] using h.trans (integral_sin_two_mul_uniformMeasure_symm hε)
    have hsub_int : ∫ ω, subTerm ω ∂P = Real.cos (2 * xStar) * (Real.sin (2 * ε) / (2 * ε)) := by
      dsimp only [subTerm]
      rw [integral_sub (hc2.const_mul _) (hs2.const_mul _), integral_const_mul,
        integral_const_mul, hic2, his2]; ring
    rw [integral_div,
      integral_sub (f := fun _ : Ω ↦ (1 : ℝ)) (g := subTerm)
        (integrable_const 1) ((hc2.const_mul _).sub (hs2.const_mul _)),
      integral_const, probReal_univ, smul_eq_mul, mul_one, hsub_int]
  exact ⟨hδX_law, hMem_δX, h1, h2, h3, h4, h5⟩

/-- **Exact Closed-Loop Moments and 2×2 Covariance Matrix (`section/7exp/exp3.tex:18-20`)**:
For independent `X ~ Uniform(x* - ε, x* + ε)`, `Y ~ Uniform(y* - ε, y* + ε)`, and `W ~ N(0, 1)`
(`0 < ε`), the next-step inverted pendulum state `next ω = exp3ClosedLoop ΔT α g₁ g₂ xStar yStar
uStar (X ω) (Y ω) (W ω)` is square-integrable (`MemLp next 2 P`), has exact mean
`(x* + y* ΔT, y* + 4 ΔT (sin ε / ε) sin x* + u* ΔT)`, and has exact covariance matrix
`stateCovMatrix P next = exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂`. -/
theorem exp3_closedLoop_moments_and_covMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ΔT α g₁ g₂ xStar yStar uStar : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X Y W : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure (xStar - ε) (xStar + ε)) P)
    (hY : HasLaw Y (TauCeti.Probability.uniformMeasure (yStar - ε) (yStar + ε)) P)
    (hW : HasLaw W (gaussianReal 0 1) P)
    (hind_XY : IndepFun X Y P)
    (hind_XY_W : IndepFun (fun ω ↦ (X ω, Y ω)) W P) :
    let next : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp3ClosedLoop ΔT α g₁ g₂ xStar yStar uStar (X ω) (Y ω) (W ω)
    MemLp next 2 P ∧
      (∫ ω, next ω 0 ∂P = xStar + yStar * ΔT) ∧
      (∫ ω, next ω 1 ∂P = yStar + 4 * ΔT * (Real.sin ε / ε) * Real.sin xStar + uStar * ΔT) ∧
      stateCovMatrix P next = exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂ := by
  intro next
  obtain ⟨hδX_law, hMem_δX, hδX1, hδX2, hsin1, hδXsin, hsin2⟩ := shifted_uniform_moments hε hX
  obtain ⟨hδY_law, hMem_δY, hδY1, hδY2, _, _, _⟩ := shifted_uniform_moments hε hY
  let δX : Ω → ℝ := fun ω ↦ X ω - xStar
  let δY : Ω → ℝ := fun ω ↦ Y ω - yStar
  let sinX : Ω → ℝ := fun ω ↦ Real.sin (X ω)
  let U : Ω → ℝ := fun ω ↦ g₁ * δX ω + g₂ * δY ω + uStar
  have hae_box : ∀ᵐ ω ∂P, |δX ω| ≤ ε ∧ |δY ω| ≤ ε := by
    have hae : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-ε) ε, x ∈ Set.Ioc (-ε) ε :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [ae_of_ae_map hδX_law.aemeasurable (hδX_law.map_eq.symm ▸ hae),
      ae_of_ae_map hδY_law.aemeasurable (hδY_law.map_eq.symm ▸ hae)] with ω hx hy
    exact ⟨abs_le.mpr ⟨by linarith [hx.1], hx.2⟩, abs_le.mpr ⟨by linarith [hy.1], hy.2⟩⟩
  have hMem_W : MemLp W 2 P := hW.memLp (by simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have hW1 : ∫ ω, W ω ∂P = 0 := by
    have h := hW.integral_comp continuous_id.aestronglyMeasurable
    simpa [Function.comp_def] using h.trans integral_id_gaussianReal
  have hW2 : ∫ ω, W ω ^ 2 ∂P = 1 := by
    have h := hW.integral_comp ((continuous_pow 2).aestronglyMeasurable)
    simpa [Function.comp_def] using h.trans
      (by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1)
  have hMem_sinX : MemLp sinX 2 P := by
    refine MemLp.of_bound
      (Real.continuous_sin.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun ω ↦ by simpa using Real.abs_sin_le_one _
  have hMem_U : MemLp U 2 P :=
    ((hMem_δX.const_mul g₁).add (hMem_δY.const_mul g₂)).add (memLp_const uStar)
  have hind_δX_δY : IndepFun δX δY P :=
    hind_XY.comp (measurable_id.sub_const xStar) (measurable_id.sub_const yStar)
  have hind_U_W : IndepFun U W P := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ g₁ * (p.1 - xStar) + g₂ * (p.2 - yStar) + uStar) := by
      fun_prop
    exact hind_XY_W.comp hmeas measurable_id
  have hMem_UW : MemLp (fun ω ↦ U ω * W ω) 2 P := by
    have hsq : Integrable (fun ω ↦ (U ω * W ω) ^ 2) P := by
      have hpt : ∀ ω, (U ω * W ω) ^ 2 = U ω ^ 2 * W ω ^ 2 := fun ω ↦ by ring
      simp_rw [hpt]
      have hU2 : Integrable (fun ω ↦ U ω ^ 2) P := by
        simpa using hMem_U.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hW2_int : Integrable (fun ω ↦ W ω ^ 2) P := by
        simpa using hMem_W.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      exact (hind_U_W.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
        hU2 hW2_int
    have hm : AEStronglyMeasurable (fun ω ↦ U ω * W ω) P :=
      hMem_U.aestronglyMeasurable.mul hMem_W.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]; exact hsq
  have hMem_next0 : MemLp (fun ω ↦ next ω 0) 2 P := by
    have hpt : (fun ω ↦ next ω 0) = fun ω ↦ δX ω + ΔT * δY ω + (xStar + yStar * ΔT) := by
      ext ω; simp only [next, exp3ClosedLoop_zero, δX, δY]; ring
    rw [hpt]; exact (hMem_δX.add (hMem_δY.const_mul ΔT)).add (memLp_const _)
  have hMem_next1 : MemLp (fun ω ↦ next ω 1) 2 P := by
    have hpt : (fun ω ↦ next ω 1) = fun ω ↦
        (ΔT * g₁) * δX ω + (1 + ΔT * g₂) * δY ω + (4 * ΔT) * sinX ω +
          α * (U ω * W ω) + (yStar + uStar * ΔT) := by
      ext ω; simp only [next, exp3ClosedLoop_one, δX, δY, sinX, U]; ring
    rw [hpt]
    exact ((((hMem_δX.const_mul _).add (hMem_δY.const_mul _)).add (hMem_sinX.const_mul _)).add
      (hMem_UW.const_mul α)).add (memLp_const _)
  have hMem_next : MemLp next 2 P := by
    have hm : AEStronglyMeasurable next P := by
      refine ((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable
        ?_).aestronglyMeasurable
      rw [aemeasurable_pi_iff]; intro i; fin_cases i
      · exact hMem_next0.aestronglyMeasurable.aemeasurable
      · exact hMem_next1.aestronglyMeasurable.aemeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hnorm : ∀ ω, ‖next ω‖ ^ 2 = next ω 0 ^ 2 + next ω 1 ^ 2 := by
      intro ω; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp_rw [hnorm]
    have h0 : Integrable (fun ω ↦ next ω 0 ^ 2) P := by
      simpa using hMem_next0.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have h1 : Integrable (fun ω ↦ next ω 1 ^ 2) P := by
      simpa using hMem_next1.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    exact h0.add h1
  -- First moments
  have hUW_int : ∫ ω, U ω * W ω ∂P = 0 := by
    have hm := hind_U_W.integral_fun_comp_mul_comp hMem_U.aestronglyMeasurable.aemeasurable
      hW.aemeasurable continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
    simpa [Function.comp_def, hW1] using hm
  have hMean0 : ∫ ω, next ω 0 ∂P = xStar + yStar * ΔT := by
    have hpt : ∀ ω, next ω 0 = (δX ω + ΔT * δY ω) + (xStar + yStar * ΔT) := by
      intro ω; simp only [next, exp3ClosedLoop_zero, δX, δY]; ring
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ δX ω + ΔT * δY ω) (g := fun _ ↦ xStar + yStar * ΔT)
          ((hMem_δX.integrable one_le_two).add ((hMem_δY.integrable one_le_two).const_mul ΔT))
          (integrable_const _),
      integral_add (f := δX) (g := fun ω ↦ ΔT * δY ω)
          (hMem_δX.integrable one_le_two) ((hMem_δY.integrable one_le_two).const_mul ΔT),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hδX1, hδY1]; ring
  have hMean1 : ∫ ω, next ω 1 ∂P =
      yStar + 4 * ΔT * (Real.sin ε / ε) * Real.sin xStar + uStar * ΔT := by
    let t1 : Ω → ℝ := fun ω ↦ (ΔT * g₁) * δX ω
    let t2 : Ω → ℝ := fun ω ↦ (1 + ΔT * g₂) * δY ω
    let t3 : Ω → ℝ := fun ω ↦ (4 * ΔT) * sinX ω
    let t4 : Ω → ℝ := fun ω ↦ α * (U ω * W ω)
    have hpt : ∀ ω, next ω 1 = (((t1 ω + t2 ω) + t3 ω) + t4 ω) + (yStar + uStar * ΔT) := by
      intro ω; simp only [next, exp3ClosedLoop_one, δX, δY, sinX, U, t1, t2, t3, t4]
      ring
    have i1 : Integrable t1 P := (hMem_δX.integrable one_le_two).const_mul _
    have i2 : Integrable t2 P := (hMem_δY.integrable one_le_two).const_mul _
    have i3 : Integrable t3 P := (hMem_sinX.integrable one_le_two).const_mul _
    have i4 : Integrable t4 P := (hMem_UW.integrable one_le_two).const_mul _
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ ((t1 ω + t2 ω) + t3 ω) + t4 ω) (g := fun _ ↦ yStar + uStar * ΔT)
          (((i1.add i2).add i3).add i4) (integrable_const _),
      integral_add (f := fun ω ↦ (t1 ω + t2 ω) + t3 ω) (g := t4) ((i1.add i2).add i3) i4,
      integral_add (f := fun ω ↦ t1 ω + t2 ω) (g := t3) (i1.add i2) i3,
      integral_add (f := t1) (g := t2) i1 i2]
    dsimp only [t1, t2, t3, t4]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hδX1, hδY1, hsin1, hUW_int]; ring
  -- Elementary covariances and variances of δX, δY, sinX, U * W
  have hVar_δX : Var[δX; P] = ε ^ 2 / 3 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero
      hMem_δX.aestronglyMeasurable.aemeasurable hδX1]
    exact hδX2
  have hVar_δY : Var[δY; P] = ε ^ 2 / 3 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero
      hMem_δY.aestronglyMeasurable.aemeasurable hδY1]
    exact hδY2
  have hCov_δX_δY : cov[δX, δY; P] = 0 := hind_δX_δY.covariance_eq_zero hMem_δX hMem_δY
  have hCov_δY_δX : cov[δY, δX; P] = 0 := by rw [ProbabilityTheory.covariance_comm, hCov_δX_δY]
  have hCov_δX_sinX : cov[δX, sinX; P] = exp3SinBoxCrossCov xStar ε := by
    rw [ProbabilityTheory.covariance_eq_sub hMem_δX hMem_sinX]
    simp only [Pi.mul_apply, hδX1, zero_mul, sub_zero]; exact hδXsin
  have hCov_δY_sinX : cov[δY, sinX; P] = 0 :=
    (hind_XY.symm.comp (measurable_id.sub_const yStar) Real.measurable_sin).covariance_eq_zero
      hMem_δY hMem_sinX
  have hVar_sinX : Var[sinX; P] = exp3SinBoxVar xStar ε := by
    rw [ProbabilityTheory.variance_eq_sub hMem_sinX]
    simp only [Pi.pow_apply]
    rw [hsin2, hsin1, exp3SinBoxVar_def]
  have hu_bound : ∀ {ω}, |δX ω| ≤ ε → |δY ω| ≤ ε → |U ω| ≤ |g₁| * ε + |g₂| * ε + |uStar| := by
    intro ω hax hay
    calc |g₁ * δX ω + g₂ * δY ω + uStar| ≤ |g₁ * δX ω + g₂ * δY ω| + |uStar| := abs_add_le _ _
      _ ≤ |g₁| * |δX ω| + |g₂| * |δY ω| + |uStar| := by
          linarith [abs_add_le (g₁ * δX ω) (g₂ * δY ω), abs_mul g₁ (δX ω), abs_mul g₂ (δY ω)]
      _ ≤ |g₁| * ε + |g₂| * ε + |uStar| := by nlinarith [abs_nonneg g₁, abs_nonneg g₂]
  have hCov_δX_UW : cov[δX, fun ω ↦ U ω * W ω; P] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hMem_δX hMem_UW]
    simp only [Pi.mul_apply, hδX1, zero_mul, sub_zero]
    have hind_δXU_W : IndepFun (fun ω ↦ δX ω * U ω) W P := by
      have hm : Measurable (fun p : ℝ × ℝ ↦
          (p.1 - xStar) * (g₁ * (p.1 - xStar) + g₂ * (p.2 - yStar) + uStar)) := by fun_prop
      exact hind_XY_W.comp hm measurable_id
    have hMem_δXU : MemLp (fun ω ↦ δX ω * U ω) 2 P := by
      refine MemLp.of_bound (hMem_δX.aestronglyMeasurable.mul hMem_U.aestronglyMeasurable)
        (ε * (|g₁| * ε + |g₂| * ε + |uStar|)) ?_
      filter_upwards [hae_box] with ω ⟨hax, hay⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hax (hu_bound hax hay) (abs_nonneg _) hε.le
    simp_rw [← mul_assoc]
    have hm := hind_δXU_W.integral_fun_comp_mul_comp hMem_δXU.aestronglyMeasurable.aemeasurable
      hW.aemeasurable continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
    simpa [Function.comp_def, hW1] using hm
  have hCov_δY_UW : cov[δY, fun ω ↦ U ω * W ω; P] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hMem_δY hMem_UW]
    simp only [Pi.mul_apply, hδY1, zero_mul, sub_zero]
    have hind_δYU_W : IndepFun (fun ω ↦ δY ω * U ω) W P := by
      have hm : Measurable (fun p : ℝ × ℝ ↦
          (p.2 - yStar) * (g₁ * (p.1 - xStar) + g₂ * (p.2 - yStar) + uStar)) := by fun_prop
      exact hind_XY_W.comp hm measurable_id
    have hMem_δYU : MemLp (fun ω ↦ δY ω * U ω) 2 P := by
      refine MemLp.of_bound (hMem_δY.aestronglyMeasurable.mul hMem_U.aestronglyMeasurable)
        (ε * (|g₁| * ε + |g₂| * ε + |uStar|)) ?_
      filter_upwards [hae_box] with ω ⟨hax, hay⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hay (hu_bound hax hay) (abs_nonneg _) hε.le
    simp_rw [← mul_assoc]
    have hm := hind_δYU_W.integral_fun_comp_mul_comp hMem_δYU.aestronglyMeasurable.aemeasurable
      hW.aemeasurable continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
    simpa [Function.comp_def, hW1] using hm
  have hVar_UW : Var[fun ω ↦ U ω * W ω; P] =
      (ε ^ 2 / 3) * (g₁ ^ 2 + g₂ ^ 2) + uStar ^ 2 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero
      hMem_UW.aestronglyMeasurable.aemeasurable hUW_int]
    simp_rw [show ∀ ω, (U ω * W ω) ^ 2 = U ω ^ 2 * W ω ^ 2 from fun ω ↦ by ring]
    have hm := (hind_U_W.comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)).integral_fun_comp_mul_comp
      (hMem_U.aestronglyMeasurable.aemeasurable.pow_const 2) (hW.aemeasurable.pow_const 2)
      continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
    have hmul_eq : ∫ ω, U ω ^ 2 * W ω ^ 2 ∂P = ∫ ω, U ω ^ 2 ∂P := by
      simpa [Function.comp_def, hW2] using hm
    rw [hmul_eq]
    let u1 : Ω → ℝ := fun ω ↦ g₁ * δX ω
    let u2 : Ω → ℝ := fun ω ↦ g₂ * δY ω
    have hU_eq : U = fun ω ↦ (u1 + u2) ω + uStar := by ext ω; rfl
    have hU_pt : ∀ ω, U ω = (u1 ω + u2 ω) + uStar := fun _ ↦ rfl
    have hU_mean : ∫ ω, U ω ∂P = uStar := by
      simp_rw [hU_pt]
      rw [integral_add (f := fun ω ↦ u1 ω + u2 ω) (g := fun _ ↦ uStar)
            (((hMem_δX.integrable one_le_two).const_mul g₁).add
              ((hMem_δY.integrable one_le_two).const_mul g₂)) (integrable_const uStar),
        integral_add (f := u1) (g := u2)
            ((hMem_δX.integrable one_le_two).const_mul g₁)
            ((hMem_δY.integrable one_le_two).const_mul g₂)]
      dsimp only [u1, u2]
      rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ,
        smul_eq_mul, one_mul, hδX1, hδY1]; ring
    have hU_var : Var[U; P] = (ε ^ 2 / 3) * (g₁ ^ 2 + g₂ ^ 2) := by
      have hv_add := ProbabilityTheory.variance_fun_add
        (hMem_δX.const_mul g₁) (hMem_δY.const_mul g₂)
      rw [hU_eq, ProbabilityTheory.variance_add_const
        ((hMem_δX.const_mul g₁).add (hMem_δY.const_mul g₂)).aestronglyMeasurable uStar]
      exact hv_add.trans (by
        rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_const_mul,
          ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
          hVar_δX, hVar_δY, hCov_δX_δY]; ring)
    have hv := ProbabilityTheory.variance_eq_sub hMem_U
    simp only [Pi.pow_apply] at hv; rw [hU_var, hU_mean] at hv; linarith
  -- Assemble the 2x2 covariance matrix entries
  let Z0 : Ω → ℝ := fun ω ↦ δX ω + ΔT * δY ω
  let Z_det : Ω → ℝ := fun ω ↦ (ΔT * g₁) * δX ω + (1 + ΔT * g₂) * δY ω + (4 * ΔT) * sinX ω
  let Z_noise : Ω → ℝ := fun ω ↦ α * (U ω * W ω)
  have hMem_Z0 : MemLp Z0 2 P := hMem_δX.add (hMem_δY.const_mul ΔT)
  have hMem_Zdet : MemLp Z_det 2 P :=
    ((hMem_δX.const_mul _).add (hMem_δY.const_mul _)).add (hMem_sinX.const_mul _)
  have hMem_Znoise : MemLp Z_noise 2 P := hMem_UW.const_mul α
  have hC00 : cov[fun ω ↦ next ω 0, fun ω ↦ next ω 0; P] = (ε ^ 2 / 3) * (1 + ΔT ^ 2) := by
    have hpt : (fun ω ↦ next ω 0) = fun ω ↦ Z0 ω + (xStar + yStar * ΔT) := by
      ext ω; simp only [next, exp3ClosedLoop_zero, Z0, δX, δY]; ring
    rw [hpt, ProbabilityTheory.covariance_self
      (hMem_Z0.aestronglyMeasurable.add_const _).aemeasurable,
      ProbabilityTheory.variance_add_const hMem_Z0.aestronglyMeasurable _,
      ProbabilityTheory.variance_fun_add hMem_δX (hMem_δY.const_mul ΔT),
      ProbabilityTheory.variance_const_mul, ProbabilityTheory.covariance_const_mul_right,
      hVar_δX, hVar_δY, hCov_δX_δY]; ring
  have hC01 : cov[fun ω ↦ next ω 0, fun ω ↦ next ω 1; P] =
      (ε ^ 2 / 3) * (ΔT * g₁ + ΔT * (1 + ΔT * g₂)) + 4 * ΔT * exp3SinBoxCrossCov xStar ε := by
    have hpt0 : (fun ω ↦ next ω 0) = fun ω ↦ Z0 ω + (xStar + yStar * ΔT) := by
      ext ω; simp only [next, exp3ClosedLoop_zero, Z0, δX, δY]; ring
    have hpt1 : (fun ω ↦ next ω 1) = fun ω ↦ (Z_det + Z_noise) ω + (yStar + uStar * ΔT) := by
      ext ω; simp only [next, exp3ClosedLoop_one, Pi.add_apply, Z_det, Z_noise, δX, δY, sinX, U]
      ring
    rw [hpt0, hpt1, ProbabilityTheory.covariance_add_const_left (hMem_Z0.integrable one_le_two) _,
      ProbabilityTheory.covariance_add_const_right
        ((hMem_Zdet.add hMem_Znoise).integrable one_le_two) _,
      ProbabilityTheory.covariance_add_right hMem_Z0 hMem_Zdet hMem_Znoise]
    have h1 : cov[Z0, Z_det; P] =
        (ε ^ 2 / 3) * (ΔT * g₁ + ΔT * (1 + ΔT * g₂)) + 4 * ΔT * exp3SinBoxCrossCov xStar ε := by
      have hZ0_eq : Z0 = δX + fun ω ↦ ΔT * δY ω := rfl
      have hZdet_eq : Z_det = ((fun ω ↦ (ΔT * g₁) * δX ω) + fun ω ↦ (1 + ΔT * g₂) * δY ω) +
          fun ω ↦ (4 * ΔT) * sinX ω := rfl
      rw [hZ0_eq, ProbabilityTheory.covariance_add_left hMem_δX (hMem_δY.const_mul ΔT) hMem_Zdet,
        hZdet_eq,
        ProbabilityTheory.covariance_add_right hMem_δX
          ((hMem_δX.const_mul _).add (hMem_δY.const_mul _)) (hMem_sinX.const_mul _),
        ProbabilityTheory.covariance_add_right hMem_δX (hMem_δX.const_mul _) (hMem_δY.const_mul _),
        ProbabilityTheory.covariance_add_right (hMem_δY.const_mul ΔT)
          ((hMem_δX.const_mul _).add (hMem_δY.const_mul _)) (hMem_sinX.const_mul _),
        ProbabilityTheory.covariance_add_right (hMem_δY.const_mul ΔT)
          (hMem_δX.const_mul _) (hMem_δY.const_mul _),
        ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_const_mul_right, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_const_mul_right, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_self hMem_δX.aestronglyMeasurable.aemeasurable,
        ProbabilityTheory.covariance_self hMem_δY.aestronglyMeasurable.aemeasurable,
        hVar_δX, hVar_δY, hCov_δX_δY, hCov_δY_δX, hCov_δX_sinX, hCov_δY_sinX]; ring
    have h2 : cov[Z0, Z_noise; P] = 0 := by
      have hZ0_eq : Z0 = δX + fun ω ↦ ΔT * δY ω := rfl
      have hZnoise_eq : Z_noise = fun ω ↦ α * (U ω * W ω) := rfl
      rw [hZ0_eq, hZnoise_eq, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_add_left hMem_δX (hMem_δY.const_mul ΔT) hMem_UW,
        ProbabilityTheory.covariance_const_mul_left, hCov_δX_UW, hCov_δY_UW]; ring
    rw [h1, h2, add_zero]
  have hC11 : cov[fun ω ↦ next ω 1, fun ω ↦ next ω 1; P] =
      (ε ^ 2 / 3) * ((ΔT ^ 2 + α ^ 2) * g₁ ^ 2 + (ΔT ^ 2 + α ^ 2) * g₂ ^ 2 + 2 * ΔT * g₂ + 1) +
        8 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε * g₁ +
        16 * ΔT ^ 2 * exp3SinBoxVar xStar ε + α ^ 2 * uStar ^ 2 := by
    have hpt1 : (fun ω ↦ next ω 1) = fun ω ↦ (Z_det + Z_noise) ω + (yStar + uStar * ΔT) := by
      ext ω; simp only [next, exp3ClosedLoop_one, Pi.add_apply, Z_det, Z_noise, δX, δY, sinX, U]
      ring
    rw [hpt1, ProbabilityTheory.covariance_self
      ((hMem_Zdet.add hMem_Znoise).aestronglyMeasurable.add_const _).aemeasurable,
      ProbabilityTheory.variance_add_const (hMem_Zdet.add hMem_Znoise).aestronglyMeasurable _]
    change Var[fun ω ↦ Z_det ω + Z_noise ω; P] = _
    rw [ProbabilityTheory.variance_fun_add hMem_Zdet hMem_Znoise]
    have hCov_det_noise : cov[Z_det, Z_noise; P] = 0 := by
      have hZdet_eq : Z_det = ((fun ω ↦ (ΔT * g₁) * δX ω) + fun ω ↦ (1 + ΔT * g₂) * δY ω) +
          fun ω ↦ (4 * ΔT) * sinX ω := rfl
      have hZnoise_eq : Z_noise = fun ω ↦ α * (U ω * W ω) := rfl
      rw [hZdet_eq, hZnoise_eq, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_add_left
          ((hMem_δX.const_mul _).add (hMem_δY.const_mul _)) (hMem_sinX.const_mul _) hMem_UW,
        ProbabilityTheory.covariance_add_left (hMem_δX.const_mul _) (hMem_δY.const_mul _) hMem_UW,
        ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_left, hCov_δX_UW, hCov_δY_UW]
      have hCov_sin_UW : cov[sinX, fun ω ↦ U ω * W ω; P] = 0 := by
        rw [ProbabilityTheory.covariance_eq_sub hMem_sinX hMem_UW]
        simp only [Pi.mul_apply, hUW_int, mul_zero, sub_zero]
        have hind_sinU_W : IndepFun (fun ω ↦ sinX ω * U ω) W P := by
          have hm : Measurable (fun p : ℝ × ℝ ↦
              Real.sin p.1 * (g₁ * (p.1 - xStar) + g₂ * (p.2 - yStar) + uStar)) := by fun_prop
          exact hind_XY_W.comp hm measurable_id
        have hMem_sinU : MemLp (fun ω ↦ sinX ω * U ω) 2 P := by
          refine MemLp.of_bound (hMem_sinX.aestronglyMeasurable.mul hMem_U.aestronglyMeasurable)
            (1 * (|g₁| * ε + |g₂| * ε + |uStar|)) ?_
          filter_upwards [hae_box] with ω ⟨hax, hay⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (Real.abs_sin_le_one _) (hu_bound hax hay) (abs_nonneg _) zero_le_one
        simp_rw [show ∀ ω, sinX ω * (U ω * W ω) = (sinX ω * U ω) * W ω from fun ω ↦ by ring]
        have hm := hind_sinU_W.integral_fun_comp_mul_comp
          hMem_sinU.aestronglyMeasurable.aemeasurable
          hW.aemeasurable continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
        simpa [Function.comp_def, hW1] using hm
      rw [hCov_sin_UW]; ring
    have hVar_det : Var[Z_det; P] =
        (ε ^ 2 / 3) * (ΔT ^ 2 * g₁ ^ 2 + (1 + ΔT * g₂) ^ 2) +
          8 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε * g₁ +
          16 * ΔT ^ 2 * exp3SinBoxVar xStar ε := by
      let A : Ω → ℝ := fun ω ↦ (ΔT * g₁) * δX ω + (4 * ΔT) * sinX ω
      let B : Ω → ℝ := fun ω ↦ (1 + ΔT * g₂) * δY ω
      have hMem_A : MemLp A 2 P := (hMem_δX.const_mul _).add (hMem_sinX.const_mul _)
      have hMem_B : MemLp B 2 P := hMem_δY.const_mul _
      have hind_AB : IndepFun A B P := by
        have hmA : Measurable (fun x : ℝ ↦
            (ΔT * g₁) * (x - xStar) + (4 * ΔT) * Real.sin x) := by fun_prop
        have hmB : Measurable (fun y : ℝ ↦ (1 + ΔT * g₂) * (y - yStar)) := by fun_prop
        exact hind_XY.comp hmA hmB
      have hZdet_eq : Z_det = fun ω ↦ A ω + B ω := by ext ω; dsimp only [Z_det, A, B]; ring
      rw [hZdet_eq, hind_AB.variance_fun_add hMem_A hMem_B]
      have hVarA : Var[A; P] =
          (ΔT * g₁) ^ 2 * (ε ^ 2 / 3) + 8 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε * g₁ +
            16 * ΔT ^ 2 * exp3SinBoxVar xStar ε := by
        dsimp only [A]
        rw [ProbabilityTheory.variance_fun_add (hMem_δX.const_mul _) (hMem_sinX.const_mul _),
          ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_const_mul,
          ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
          hVar_δX, hVar_sinX, hCov_δX_sinX]; ring
      have hVarB : Var[B; P] = (1 + ΔT * g₂) ^ 2 * (ε ^ 2 / 3) := by
        dsimp only [B]; rw [ProbabilityTheory.variance_const_mul, hVar_δY]
      rw [hVarA, hVarB]; ring
    have hVar_noise : Var[Z_noise; P] =
        α ^ 2 * ((ε ^ 2 / 3) * (g₁ ^ 2 + g₂ ^ 2) + uStar ^ 2) := by
      dsimp only [Z_noise]; rw [ProbabilityTheory.variance_const_mul, hVar_UW]
    rw [hVar_det, hCov_det_noise, hVar_noise]; ring
  have hcov_eq : stateCovMatrix P next = exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂ := by
    ext i j
    rw [stateCovMatrix_apply P hMem_next.aestronglyMeasurable.aemeasurable]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact hC00
    · exact hC01
    · rw [ProbabilityTheory.covariance_comm, hC01]; rfl
    · exact hC11
  exact ⟨hMem_next, hMean0, hMean1, hcov_eq⟩

/-! ### Closed-Form Optimal Gains & Swing-Up Uncertainty Reduction -/

/-- Closed-form optimal position gain `g₁* = -12 ΔT² Cov(δX, sin X) / (ε² (ΔT² + α²))`
minimizing the trace of the next-step covariance matrix (`section/7exp/exp3.tex:19-20`). -/
def exp3OptimalGain₁ (ΔT α ε xStar : ℝ) : ℝ :=
  -(12 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε) / (ε ^ 2 * (ΔT ^ 2 + α ^ 2))

theorem exp3OptimalGain₁_def (ΔT α ε xStar : ℝ) :
    exp3OptimalGain₁ ΔT α ε xStar =
      -(12 * ΔT ^ 2 * exp3SinBoxCrossCov xStar ε) / (ε ^ 2 * (ΔT ^ 2 + α ^ 2)) := by
  rfl

/-- Closed-form optimal velocity gain `g₂* = -ΔT / (ΔT² + α²)` minimizing the trace of the
next-step covariance matrix (`section/7exp/exp3.tex:19-20`). -/
def exp3OptimalGain₂ (ΔT α : ℝ) : ℝ :=
  -ΔT / (ΔT ^ 2 + α ^ 2)

theorem exp3OptimalGain₂_def (ΔT α : ℝ) :
    exp3OptimalGain₂ ΔT α = -ΔT / (ΔT ^ 2 + α ^ 2) := by
  rfl

/-- Strict quadratic convexity and unique global trace optimality of
`(exp3OptimalGain₁ ΔT α ε xStar, exp3OptimalGain₂ ΔT α)` (`section/7exp/exp3.tex:19`). -/
theorem exp3_trace_strict_convex_unique_min (ΔT α ε xStar uStar g₁ g₂ : ℝ)
    (hε : ε ≠ 0) (hΔα : ΔT ^ 2 + α ^ 2 ≠ 0) :
    (exp3NextCovMatrix ΔT α ε xStar uStar g₁ g₂).trace -
      (exp3NextCovMatrix ΔT α ε xStar uStar
        (exp3OptimalGain₁ ΔT α ε xStar) (exp3OptimalGain₂ ΔT α)).trace =
      ((ε ^ 2 / 3) * (ΔT ^ 2 + α ^ 2)) *
        ((g₁ - exp3OptimalGain₁ ΔT α ε xStar) ^ 2 + (g₂ - exp3OptimalGain₂ ΔT α) ^ 2) := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two,
    exp3NextCovMatrix_zero_zero, exp3NextCovMatrix_one_one,
    exp3NextCovMatrix_zero_zero, exp3NextCovMatrix_one_one,
    exp3OptimalGain₁_def, exp3OptimalGain₂_def]
  field_simp [hε, hΔα]
  ring

private lemma sin_sub_mul_cos_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ Real.sin ε - ε * Real.cos ε ∧ Real.sin ε - ε * Real.cos ε ≤ ε ^ 3 / 3 := by
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hmem : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, hε1⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hderiv1 : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
    intro x
    have hm : HasDerivAt (fun t : ℝ ↦ t * Real.cos t) (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    convert (Real.hasDerivAt_sin x).sub hm using 1
    ring
  have hmono1 : MonotoneOn (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg hconv (by fun_prop)
      (fun x _ ↦ (hderiv1 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv1 x).deriv]
    have hsin_nn : 0 ≤ Real.sin x := by
      have hx2 : x < 1 := hx.2
      exact Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx2, Real.two_le_pi])
    exact mul_nonneg hx.1.le hsin_nn
  have hlow : 0 ≤ Real.sin ε - ε * Real.cos ε := by
    have h := hmono1 h0 hmem hε0
    simpa using h
  have hderiv2 : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - (Real.sin t - t * Real.cos t))
        (x * (x - Real.sin x)) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1
      ring
    convert hp.sub (hderiv1 x) using 1
    ring
  have hmono2 : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 3 - (Real.sin t - t * Real.cos t))
      (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg hconv (by fun_prop)
      (fun x _ ↦ (hderiv2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv2 x).deriv]
    exact mul_nonneg hx.1.le (sub_nonneg.mpr (Real.sin_le hx.1.le))
  have hhigh : Real.sin ε - ε * Real.cos ε ≤ ε ^ 3 / 3 := by
    have h := hmono2 h0 hmem hε0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.sin_zero, zero_mul, sub_self] at h
    linarith
  exact ⟨hlow, hhigh⟩

/-- At both swing-up boundary states `(-π, 0)` and `(0, 0)` with `u* = 0` (`section/7exp/exp3.tex:9,
18-20`), the closed-loop optimal gains `(g₁*, g₂*)` lie inside the gain box `[-20, 20]`, and
strictly reduce the trace, the determinant, and the weighted objective `J(C) = w₁ tr(C) + w₂ det(C)`
for every `w₁, w₂ > 0` compared to open-loop `g₁ = g₂ = 0`. -/
theorem exp3_swingup_endpoints_strict_reduction {xStar : ℝ}
    (hxStar : xStar = -Real.pi ∨ xStar = 0) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let g₁Star := exp3OptimalGain₁ exp3DeltaT exp3Alpha exp3TubeEps xStar
    let g₂Star := exp3OptimalGain₂ exp3DeltaT exp3Alpha
    let C_opt := exp3NextCovMatrix exp3DeltaT exp3Alpha exp3TubeEps xStar 0 g₁Star g₂Star
    let C_open := exp3NextCovMatrix exp3DeltaT exp3Alpha exp3TubeEps xStar 0 0 0
    GainInBox (Matrix.of fun _ _ ↦ (-20 : ℝ)) (Matrix.of fun _ _ ↦ (20 : ℝ))
        (exp3GainMatrix g₁Star g₂Star) ∧
      C_opt.trace < C_open.trace ∧
      C_opt.det < C_open.det ∧
      uncertaintyObj w₁ w₂ C_opt < uncertaintyObj w₁ w₂ C_open := by
  intro g₁Star g₂Star C_opt C_open
  have hε0 : (0 : ℝ) < exp3TubeEps := by rw [exp3TubeEps_def]; norm_num
  have hε1 : exp3TubeEps ≤ 1 := by rw [exp3TubeEps_def]; norm_num
  obtain ⟨hb_low, hb_high⟩ := sin_sub_mul_cos_bounds hε0.le hε1
  have hcos_abs : |Real.cos xStar| = 1 := by
    rcases hxStar with rfl | rfl <;> simp
  have hs1_abs : |exp3SinBoxCrossCov xStar exp3TubeEps| ≤ exp3TubeEps ^ 2 / 3 := by
    rw [exp3SinBoxCrossCov_def, abs_mul, hcos_abs, one_mul,
      abs_div, abs_of_nonneg hb_low, abs_of_pos hε0,
      div_le_div_iff₀ hε0 (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hg₁_abs : |g₁Star| ≤ 20 := by
    dsimp only [g₁Star]
    rw [exp3OptimalGain₁_def, abs_div, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_sq]
    have hden : 0 < exp3TubeEps ^ 2 * (exp3DeltaT ^ 2 + exp3Alpha ^ 2) := by
      rw [exp3TubeEps_def, exp3DeltaT_def, exp3Alpha_def]
      norm_num
    have habs_den : |exp3TubeEps ^ 2 * (exp3DeltaT ^ 2 + exp3Alpha ^ 2)| =
        exp3TubeEps ^ 2 * (exp3DeltaT ^ 2 + exp3Alpha ^ 2) := abs_of_pos hden
    rw [habs_den, div_le_iff₀ hden]
    have hnum : 12 * exp3DeltaT ^ 2 * |exp3SinBoxCrossCov xStar exp3TubeEps| ≤
        12 * exp3DeltaT ^ 2 * (exp3TubeEps ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left hs1_abs (by positivity)
    rw [exp3TubeEps_def, exp3DeltaT_def] at hnum
    rw [exp3TubeEps_def, exp3DeltaT_def, exp3Alpha_def]
    linarith
  have hg₂_val : g₂Star = -(250 / 29 : ℝ) := by
    dsimp only [g₂Star]
    rw [exp3OptimalGain₂_def, exp3DeltaT_def, exp3Alpha_def]
    norm_num
  have hbox : GainInBox (Matrix.of fun _ _ ↦ (-20 : ℝ)) (Matrix.of fun _ _ ↦ (20 : ℝ))
      (exp3GainMatrix g₁Star g₂Star) := by
    rw [gainInBox_iff]
    intro i j
    fin_cases i; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, exp3GainMatrix_zero_zero]
      exact ⟨by linarith [(abs_le.mp hg₁_abs).1], (abs_le.mp hg₁_abs).2⟩
    · simp only [Matrix.of_apply, exp3GainMatrix_zero_one, hg₂_val]
      constructor <;> norm_num
  have htr_diff : C_open.trace - C_opt.trace =
      ((exp3TubeEps ^ 2 / 3) * (exp3DeltaT ^ 2 + exp3Alpha ^ 2)) *
        (g₁Star ^ 2 + g₂Star ^ 2) := by
    have h := exp3_trace_strict_convex_unique_min exp3DeltaT exp3Alpha exp3TubeEps xStar 0 0 0
      (by rw [exp3TubeEps_def]; norm_num)
      (by rw [exp3DeltaT_def, exp3Alpha_def]; norm_num)
    simpa [C_open, C_opt, g₁Star, g₂Star] using h
  have htr_lt : C_opt.trace < C_open.trace := by
    have hpos : 0 < ((exp3TubeEps ^ 2 / 3) * (exp3DeltaT ^ 2 + exp3Alpha ^ 2)) *
        (g₁Star ^ 2 + g₂Star ^ 2) := by
      have ha : 0 < (exp3TubeEps ^ 2 / 3) * (exp3DeltaT ^ 2 + exp3Alpha ^ 2) := by
        rw [exp3TubeEps_def, exp3DeltaT_def, exp3Alpha_def]; norm_num
      have hg2_pos : 0 < g₁Star ^ 2 + g₂Star ^ 2 := by
        rw [hg₂_val]; nlinarith [sq_nonneg g₁Star]
      exact mul_pos ha hg2_pos
    linarith
  have hC11_diff : C_open 1 1 - C_opt 1 1 = C_open.trace - C_opt.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    dsimp only [C_open, C_opt]
    rw [exp3NextCovMatrix_zero_zero, exp3NextCovMatrix_zero_zero]
    ring
  have hdet_lt : C_opt.det < C_open.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    have h00_opt : C_opt 0 0 = (exp3TubeEps ^ 2 / 3) * (1 + exp3DeltaT ^ 2) := rfl
    have h00_open : C_open 0 0 = (exp3TubeEps ^ 2 / 3) * (1 + exp3DeltaT ^ 2) := rfl
    have h10_opt : C_opt 1 0 = C_opt 0 1 := rfl
    have h10_open : C_open 1 0 = C_open 0 1 := rfl
    have hC01_open_bound : C_open 0 1 ^ 2 ≤ (1 / 4 : ℝ) * (exp3TubeEps ^ 2 / 3) ^ 2 := by
      have h01 : C_open 0 1 =
          (exp3TubeEps ^ 2 / 3) * exp3DeltaT +
            4 * exp3DeltaT * exp3SinBoxCrossCov xStar exp3TubeEps := by
        dsimp only [C_open]
        rw [exp3NextCovMatrix_zero_one]
        ring
      have habs : |C_open 0 1| ≤ (1 / 2 : ℝ) * (exp3TubeEps ^ 2 / 3) := by
        rw [h01]
        calc
          |(exp3TubeEps ^ 2 / 3) * exp3DeltaT +
              4 * exp3DeltaT * exp3SinBoxCrossCov xStar exp3TubeEps| ≤
            |(exp3TubeEps ^ 2 / 3) * exp3DeltaT| +
              |4 * exp3DeltaT * exp3SinBoxCrossCov xStar exp3TubeEps| := abs_add_le _ _
          _ = (exp3TubeEps ^ 2 / 3) * exp3DeltaT +
              4 * exp3DeltaT * |exp3SinBoxCrossCov xStar exp3TubeEps| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
              abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos (by rw [exp3DeltaT_def]; norm_num)]
          _ ≤ (exp3TubeEps ^ 2 / 3) * exp3DeltaT +
              4 * exp3DeltaT * (exp3TubeEps ^ 2 / 3) := by
            have h4dt : 0 < 4 * exp3DeltaT := by rw [exp3DeltaT_def]; norm_num
            nlinarith
          _ = (1 / 2 : ℝ) * (exp3TubeEps ^ 2 / 3) := by
            rw [exp3DeltaT_def]; ring
      calc
        C_open 0 1 ^ 2 = |C_open 0 1| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / 2 : ℝ) * (exp3TubeEps ^ 2 / 3)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (1 / 4 : ℝ) * (exp3TubeEps ^ 2 / 3) ^ 2 := by ring
    have hgain_drop : (25 / 29 : ℝ) * (exp3TubeEps ^ 2 / 3) ≤ C_open 1 1 - C_opt 1 1 := by
      rw [hC11_diff, htr_diff, hg₂_val]
      have ha : 0 < (exp3TubeEps ^ 2 / 3) * (exp3DeltaT ^ 2 + exp3Alpha ^ 2) := by
        rw [exp3TubeEps_def, exp3DeltaT_def, exp3Alpha_def]; norm_num
      have hge : (-(250 / 29 : ℝ)) ^ 2 ≤ g₁Star ^ 2 + (-(250 / 29 : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg g₁Star]
      have hmul : ((exp3TubeEps ^ 2 / 3) * (exp3DeltaT ^ 2 + exp3Alpha ^ 2)) *
          (-(250 / 29 : ℝ)) ^ 2 ≤
          ((exp3TubeEps ^ 2 / 3) * (exp3DeltaT ^ 2 + exp3Alpha ^ 2)) *
          (g₁Star ^ 2 + (-(250 / 29 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hge ha.le
      rw [exp3DeltaT_def, exp3Alpha_def] at hmul ⊢
      linarith [sq_nonneg exp3TubeEps]
    have h00_pos : 0 < C_opt 0 0 := by
      rw [h00_opt, exp3TubeEps_def, exp3DeltaT_def]; norm_num
    have hprod_drop : C_open 0 1 ^ 2 < C_opt 0 0 * (C_open 1 1 - C_opt 1 1) := by
      have h1 : C_opt 0 0 * ((25 / 29 : ℝ) * (exp3TubeEps ^ 2 / 3)) ≤
          C_opt 0 0 * (C_open 1 1 - C_opt 1 1) :=
        mul_le_mul_of_nonneg_left hgain_drop h00_pos.le
      have h2 : (1 / 4 : ℝ) * (exp3TubeEps ^ 2 / 3) ^ 2 <
          C_opt 0 0 * ((25 / 29 : ℝ) * (exp3TubeEps ^ 2 / 3)) := by
        rw [h00_opt, exp3TubeEps_def, exp3DeltaT_def]
        norm_num
      linarith
    rw [h10_opt, h10_open, h00_open, ← h00_opt]
    nlinarith [sq_nonneg (C_opt 0 1), sq_nonneg (C_open 0 1)]
  have hobj_lt : uncertaintyObj w₁ w₂ C_opt < uncertaintyObj w₁ w₂ C_open := by
    rw [uncertaintyObj_apply, uncertaintyObj_apply]
    nlinarith
  exact ⟨hbox, htr_lt, hdet_lt, hobj_lt⟩

/-! ### Joint Non-Vacuity Witness on `Ω = ℝ × ℝ × ℝ` -/

/-- Canonical product probability measure on `Ω = ℝ × ℝ × ℝ` modeling independent uniform
tube states `X, Y ~ Uniform(-0.1, 0.1)` and standard normal disturbance `W ~ N(0, 1)`
(`section/7exp/exp3.tex:7-8, 18`). -/
def exp3WitnessMeasure : Measure (ℝ × ℝ × ℝ) :=
  (TauCeti.Probability.uniformMeasure (-exp3TubeEps) exp3TubeEps).prod
    ((TauCeti.Probability.uniformMeasure (-exp3TubeEps) exp3TubeEps).prod (gaussianReal 0 1))

theorem exp3WitnessMeasure_def :
    exp3WitnessMeasure =
      (TauCeti.Probability.uniformMeasure (-exp3TubeEps) exp3TubeEps).prod
        ((TauCeti.Probability.uniformMeasure (-exp3TubeEps) exp3TubeEps).prod
          (gaussianReal 0 1)) := by
  rfl

instance : IsProbabilityMeasure exp3WitnessMeasure := by
  have hε : -exp3TubeEps < exp3TubeEps := by rw [exp3TubeEps_def]; norm_num
  have instU : IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-exp3TubeEps) exp3TubeEps) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hε
  rw [exp3WitnessMeasure_def]
  infer_instance

/-- **Joint Non-Vacuity Witness Theorem (`section/7exp/exp3.tex:8-22`)**:
On the canonical product probability space `(ℝ × ℝ × ℝ, exp3WitnessMeasure)`, the state
coordinates `X ω = ω.1`, `Y ω = ω.2.1` and disturbance `W ω = ω.2.2` are mutually independent
(`iIndepFun`), the optimal feedback gains `(g₁*, g₂*)` satisfy the gain box constraint
`GainInBox [-20, 20]`, both closed-loop and open-loop next-step states are square-integrable
(`MemLp 2`), and the closed-loop controller strictly reduces the covariance objective
`uncertaintyObj 1 1 (stateCovMatrix ...)` at both swing-up boundary states `(-π, 0)` and
`(0, 0)` while `stateUncertaintyObj 1 1` remains nonnegative. -/
theorem witness_exp3_swingup_reduction :
    let X : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1
    let XStart : ℝ × ℝ × ℝ → ℝ := fun ω ↦ -Real.pi + ω.1
    let Y : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1
    let W : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
    let g₁Start := exp3OptimalGain₁ exp3DeltaT exp3Alpha exp3TubeEps (-Real.pi)
    let g₁Goal := exp3OptimalGain₁ exp3DeltaT exp3Alpha exp3TubeEps 0
    let g₂Opt := exp3OptimalGain₂ exp3DeltaT exp3Alpha
    let nextStartOpt : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp3ClosedLoop exp3DeltaT exp3Alpha g₁Start g₂Opt (-Real.pi) 0 0 (XStart ω) (Y ω) (W ω)
    let nextStartOpen : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp3ClosedLoop exp3DeltaT exp3Alpha 0 0 (-Real.pi) 0 0 (XStart ω) (Y ω) (W ω)
    let nextGoalOpt : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp3ClosedLoop exp3DeltaT exp3Alpha g₁Goal g₂Opt 0 0 0 (X ω) (Y ω) (W ω)
    let nextGoalOpen : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp3ClosedLoop exp3DeltaT exp3Alpha 0 0 0 0 0 (X ω) (Y ω) (W ω)
    IsProbabilityMeasure exp3WitnessMeasure ∧
      iIndepFun ![X, Y, W] exp3WitnessMeasure ∧
      GainInBox (Matrix.of fun _ _ ↦ (-20 : ℝ)) (Matrix.of fun _ _ ↦ (20 : ℝ))
        (exp3GainMatrix g₁Start g₂Opt) ∧
      GainInBox (Matrix.of fun _ _ ↦ (-20 : ℝ)) (Matrix.of fun _ _ ↦ (20 : ℝ))
        (exp3GainMatrix g₁Goal g₂Opt) ∧
      MemLp nextStartOpt 2 exp3WitnessMeasure ∧
      MemLp nextStartOpen 2 exp3WitnessMeasure ∧
      MemLp nextGoalOpt 2 exp3WitnessMeasure ∧
      MemLp nextGoalOpen 2 exp3WitnessMeasure ∧
      0 ≤ stateUncertaintyObj 1 1 exp3WitnessMeasure nextStartOpt ∧
      0 ≤ stateUncertaintyObj 1 1 exp3WitnessMeasure nextGoalOpt ∧
      uncertaintyObj 1 1 (stateCovMatrix exp3WitnessMeasure nextStartOpt) <
        uncertaintyObj 1 1 (stateCovMatrix exp3WitnessMeasure nextStartOpen) ∧
      uncertaintyObj 1 1 (stateCovMatrix exp3WitnessMeasure nextGoalOpt) <
        uncertaintyObj 1 1 (stateCovMatrix exp3WitnessMeasure nextGoalOpen) := by
  intro X XStart Y W g₁Start g₁Goal g₂Opt nextStartOpt nextStartOpen nextGoalOpt nextGoalOpen
  have hε : 0 < exp3TubeEps := by rw [exp3TubeEps_def]; norm_num
  have hε_lt : -exp3TubeEps < exp3TubeEps := by linarith
  let μU := TauCeti.Probability.uniformMeasure (-exp3TubeEps) exp3TubeEps
  let μG := gaussianReal 0 1
  have instU : IsProbabilityMeasure μU :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hε_lt
  have hX_law : HasLaw X μU exp3WitnessMeasure :=
    (measurePreserving_fst (μ := μU) (ν := μU.prod μG)).hasLaw
  have hY_law : HasLaw Y μU exp3WitnessMeasure :=
    ((measurePreserving_fst (μ := μU) (ν := μG)).comp
      (measurePreserving_snd (μ := μU) (ν := μU.prod μG))).hasLaw
  have hW_law : HasLaw W μG exp3WitnessMeasure :=
    ((measurePreserving_snd (μ := μU) (ν := μG)).comp
      (measurePreserving_snd (μ := μU) (ν := μU.prod μG))).hasLaw
  have hiIndep : iIndepFun ![X, Y, W] exp3WitnessMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let T : Fin 3 → Set ℝ := fun i ↦ if i ∈ S then sets i else Set.univ
    have hinter : (⋂ i ∈ S, ![X, Y, W] i ⁻¹' sets i) = T 0 ×ˢ (T 1 ×ˢ T 2) := by
      ext ⟨x, y, w⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, T]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · split_ifs with h0
          · exact h 0 h0
          · trivial
        · split_ifs with h1
          · exact h 1 h1
          · trivial
        · split_ifs with h2
          · exact h 2 h2
          · trivial
      · rintro ⟨h0, h1, h2⟩ ⟨_ | _ | _ | _, hi⟩ hmem
        · have h0S : (0 : Fin 3) ∈ S := hmem
          dsimp only [X]; simp only [h0S, ↓reduceIte] at h0; exact h0
        · have h1S : (1 : Fin 3) ∈ S := hmem
          dsimp only [Y]; simp only [h1S, ↓reduceIte] at h1; exact h1
        · have h2S : (2 : Fin 3) ∈ S := hmem
          dsimp only [W]; simp only [h2S, ↓reduceIte] at h2; exact h2
        · omega
    have hmeas_prod : exp3WitnessMeasure (T 0 ×ˢ (T 1 ×ˢ T 2)) =
        μU (T 0) * (μU (T 1) * μG (T 2)) := by
      rw [exp3WitnessMeasure_def, Measure.prod_prod, Measure.prod_prod]
    have hf0 : (if (0 : Fin 3) ∈ S then exp3WitnessMeasure (![X, Y, W] 0 ⁻¹' sets 0) else 1) =
        μU (T 0) := by
      dsimp only [T]
      split_ifs with h0
      · exact hX_law.measure_eq (hsets 0 h0)
      · simp
    have hf1 : (if (1 : Fin 3) ∈ S then exp3WitnessMeasure (![X, Y, W] 1 ⁻¹' sets 1) else 1) =
        μU (T 1) := by
      dsimp only [T]
      split_ifs with h1
      · exact hY_law.measure_eq (hsets 1 h1)
      · simp
    have hf2 : (if (2 : Fin 3) ∈ S then exp3WitnessMeasure (![X, Y, W] 2 ⁻¹' sets 2) else 1) =
        μG (T 2) := by
      dsimp only [T]
      split_ifs with h2
      · exact hW_law.measure_eq (hsets 2 h2)
      · simp
    have hprod3 : ∏ i ∈ S, exp3WitnessMeasure (![X, Y, W] i ⁻¹' sets i) =
        (if (0 : Fin 3) ∈ S then exp3WitnessMeasure (![X, Y, W] 0 ⁻¹' sets 0) else 1) *
          ((if (1 : Fin 3) ∈ S then exp3WitnessMeasure (![X, Y, W] 1 ⁻¹' sets 1) else 1) *
            (if (2 : Fin 3) ∈ S then exp3WitnessMeasure (![X, Y, W] 2 ⁻¹' sets 2) else 1)) := by
      have h1 : ∏ i ∈ Finset.univ,
          (if i ∈ S then exp3WitnessMeasure (![X, Y, W] i ⁻¹' sets i) else 1) =
          ∏ i ∈ S, exp3WitnessMeasure (![X, Y, W] i ⁻¹' sets i) := by
        rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]
      rw [← h1, Fin.prod_univ_three]
      ring
    rw [hinter, hmeas_prod, hprod3, hf0, hf1, hf2]
  have hind_XY : IndepFun X Y exp3WitnessMeasure := by
    simpa using hiIndep.indepFun (i := (0 : Fin 3)) (j := 1) (by decide)
  have hind_XY_W : IndepFun (fun ω ↦ (X ω, Y ω)) W exp3WitnessMeasure := by
    simpa using hiIndep.indepFun_prodMk
      (fun i ↦ by fin_cases i <;> measurability) 0 1 2 (by decide) (by decide)
  have hXStart_law : HasLaw XStart
      (TauCeti.Probability.uniformMeasure (-Real.pi - exp3TubeEps) (-Real.pi + exp3TubeEps))
      exp3WitnessMeasure := by
    have ha := TauCeti.Probability.map_uniformMeasure_affine hε_lt
    have hb := TauCeti.Probability.map_uniformMeasure_affine
      (a := -Real.pi - exp3TubeEps) (b := -Real.pi + exp3TubeEps) (by linarith)
    have hf : Measurable (fun x : ℝ ↦ -Real.pi + x) := by fun_prop
    have hg : Measurable (fun x : ℝ ↦ -exp3TubeEps + (exp3TubeEps - -exp3TubeEps) * x) := by
      fun_prop
    refine ⟨hf.comp_aemeasurable hX_law.aemeasurable, ?_⟩
    have hcomp : exp3WitnessMeasure.map XStart =
        (exp3WitnessMeasure.map X).map (fun x : ℝ ↦ -Real.pi + x) :=
      (Measure.map_map hf measurable_fst).symm
    rw [hcomp, hX_law.map_eq]
    dsimp only [μU]
    rw [← ha, ← hb, Measure.map_map hf hg]
    congr 1
    ext u
    dsimp only [Function.comp_def]
    ring
  have hind_XStart_Y : IndepFun XStart Y exp3WitnessMeasure := by
    change IndepFun ((fun x : ℝ ↦ -Real.pi + x) ∘ X) (id ∘ Y) exp3WitnessMeasure
    exact hind_XY.comp (by fun_prop) measurable_id
  have hind_XStartY_W : IndepFun (fun ω ↦ (XStart ω, Y ω)) W exp3WitnessMeasure := by
    change IndepFun ((fun p : ℝ × ℝ ↦ (-Real.pi + p.1, p.2)) ∘ fun ω ↦ (X ω, Y ω))
      (id ∘ W) exp3WitnessMeasure
    exact hind_XY_W.comp (by fun_prop) measurable_id
  have hXGoal_law : HasLaw X
      (TauCeti.Probability.uniformMeasure (0 - exp3TubeEps) (0 + exp3TubeEps))
      exp3WitnessMeasure := by
    simpa using hX_law
  have hY0_law : HasLaw Y
      (TauCeti.Probability.uniformMeasure (0 - exp3TubeEps) (0 + exp3TubeEps))
      exp3WitnessMeasure := by
    simpa using hY_law
  obtain ⟨hMem_startOpt, _, _, hCov_startOpt⟩ :=
    exp3_closedLoop_moments_and_covMatrix exp3DeltaT exp3Alpha g₁Start g₂Opt (-Real.pi) 0 0 hε
      hXStart_law hY0_law hW_law hind_XStart_Y hind_XStartY_W
  obtain ⟨hMem_startOpen, _, _, hCov_startOpen⟩ :=
    exp3_closedLoop_moments_and_covMatrix exp3DeltaT exp3Alpha 0 0 (-Real.pi) 0 0 hε
      hXStart_law hY0_law hW_law hind_XStart_Y hind_XStartY_W
  obtain ⟨hMem_goalOpt, _, _, hCov_goalOpt⟩ :=
    exp3_closedLoop_moments_and_covMatrix exp3DeltaT exp3Alpha g₁Goal g₂Opt 0 0 0 hε
      hXGoal_law hY0_law hW_law hind_XY hind_XY_W
  obtain ⟨hMem_goalOpen, _, _, hCov_goalOpen⟩ :=
    exp3_closedLoop_moments_and_covMatrix exp3DeltaT exp3Alpha 0 0 0 0 0 hε
      hXGoal_law hY0_law hW_law hind_XY hind_XY_W
  obtain ⟨hboxStart, _, _, hredStart⟩ :=
    exp3_swingup_endpoints_strict_reduction (Or.inl rfl) zero_lt_one zero_lt_one
  obtain ⟨hboxGoal, _, _, hredGoal⟩ :=
    exp3_swingup_endpoints_strict_reduction (Or.inr rfl) zero_lt_one zero_lt_one
  refine ⟨inferInstance, hiIndep, hboxStart, hboxGoal, hMem_startOpt, hMem_startOpen,
    hMem_goalOpt, hMem_goalOpen,
    stateUncertaintyObj_nonneg zero_le_one zero_le_one hMem_startOpt,
    stateUncertaintyObj_nonneg zero_le_one zero_le_one hMem_goalOpt, ?_, ?_⟩
  · rw [hCov_startOpt, hCov_startOpen]; exact hredStart
  · rw [hCov_goalOpt, hCov_goalOpen]; exact hredGoal

end Papers.arxiv_2303_01628
