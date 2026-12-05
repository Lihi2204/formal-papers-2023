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

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Experiment 2: Two-Dimensional Vehicle Dynamics, Moment Basis, and Eigenvalue Relations

Formalizes Section 7.2 (`section/7exp/exp2.tex`) of Weiqiao Han, Ashkan Jasour, and Brian
Williams, *Non-Gaussian Uncertainty Minimization Based Control of Stochastic Nonlinear Robotic
Systems* (`arXiv:2303.01628v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_01628.exp2DeltaT`, `exp2NoiseVar`, `exp2TubeEps`, `exp2Horizon`,
  `exp2InitNominal`, `exp2GoalNominal`, `exp2Step`, `exp2GainMatrix`, `exp2ClosedLoop`:
  2D vehicle parameters, nonlinear kinematics (`\eqref{eq:exp2_dyn}`), and linear state feedback
  (`\eqref{eq:exp2_contr}`).
- `Papers.arxiv_2303_01628.integral_cos_add_gaussianReal_zero`,
  `integral_sin_add_gaussianReal_zero`, `integral_cos_add_sq_gaussianReal_zero`,
  `integral_sin_add_sq_gaussianReal_zero`, `integral_cos_add_mul_sin_add_gaussianReal_zero`,
  `exp2_noise_elim_pointwise`: closed-form elimination of centered Gaussian disturbances.
- `Papers.arxiv_2303_01628.exp2BasisTerm`, `Exp2BasisIdx`, `card_exp2BasisIdx`,
  `exp2_integral_noise_elim`, `exp2_moments_in_bounded_basis`: Fubini noise elimination,
  bounded `324`-element monomial–trigonometric basis, and exact moment propagation closure.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_01628

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal ProbabilityTheory

/-! ### 2D Vehicle Constants, Dynamics, and Linear State Feedback -/

/-- Time discretization `ΔT = 0.1` in Section 7.2 (`section/7exp/exp2.tex:9`). -/
def exp2DeltaT : ℝ := 1 / 10

theorem exp2DeltaT_def : exp2DeltaT = 1 / 10 := by rfl

/-- Variance `σ² = 0.01` of the i.i.d. Gaussian noise variables `w_v(k), w_θ(k) ~ N(0, 0.01)`
(`section/7exp/exp2.tex:9`). -/
def exp2NoiseVar : ℝ≥0 := 1 / 100

theorem exp2NoiseVar_def : exp2NoiseVar = 1 / 100 := by rfl

/-- Hypercube tube half-width `ε = 0.1` for `𝒯(k) = {|x - x*(k)| ≤ 0.1, |y - y*(k)| ≤ 0.1}`
(`section/7exp/exp2.tex:11, 27`). -/
def exp2TubeEps : ℝ := 1 / 10

theorem exp2TubeEps_def : exp2TubeEps = 1 / 10 := by rfl

/-- Planning horizon `N = 10` in Section 7.2 (`section/7exp/exp2.tex:10`). -/
def exp2Horizon : ℕ := 10

theorem exp2Horizon_def : exp2Horizon = 10 := by rfl

/-- Initial nominal position `(x*(0), y*(0)) = (0, 0)` (`section/7exp/exp2.tex:10`). -/
def exp2InitNominal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 0]

@[simp]
lemma exp2InitNominal_zero : exp2InitNominal 0 = 0 := by rfl

@[simp]
lemma exp2InitNominal_one : exp2InitNominal 1 = 0 := by rfl

/-- Terminal nominal position `(x*(10), y*(10)) = (0.7624, 0.2488)`
(`section/7exp/exp2.tex:10`). -/
def exp2GoalNominal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![7624 / 10000, 2488 / 10000]

@[simp]
lemma exp2GoalNominal_zero : exp2GoalNominal 0 = 7624 / 10000 := by rfl

@[simp]
lemma exp2GoalNominal_one : exp2GoalNominal 1 = 2488 / 10000 := by rfl

/-- Discrete-time two-dimensional vehicle dynamics (`\label{eq:exp2_dyn}`,
`section/7exp/exp2.tex:5-8`):
`x(k+1) = x(k) + ΔT * (v(k) + w_v(k)) * cos(θ(k) + w_θ(k))`,
`y(k+1) = y(k) + ΔT * (v(k) + w_v(k)) * sin(θ(k) + w_θ(k))`. -/
def exp2Step (ΔT : ℝ) (pos ctrl noise : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![pos 0 + ΔT * (ctrl 0 + noise 0) * Real.cos (ctrl 1 + noise 1),
      pos 1 + ΔT * (ctrl 0 + noise 0) * Real.sin (ctrl 1 + noise 1)]

theorem exp2Step_def (ΔT : ℝ) (pos ctrl noise : EuclideanSpace ℝ (Fin 2)) :
    exp2Step ΔT pos ctrl noise = WithLp.toLp 2
      ![pos 0 + ΔT * (ctrl 0 + noise 0) * Real.cos (ctrl 1 + noise 1),
        pos 1 + ΔT * (ctrl 0 + noise 0) * Real.sin (ctrl 1 + noise 1)] := by rfl

@[simp] lemma exp2Step_zero (ΔT : ℝ) (pos ctrl noise : EuclideanSpace ℝ (Fin 2)) :
    exp2Step ΔT pos ctrl noise 0 =
      pos 0 + ΔT * (ctrl 0 + noise 0) * Real.cos (ctrl 1 + noise 1) := by rfl

@[simp] lemma exp2Step_one (ΔT : ℝ) (pos ctrl noise : EuclideanSpace ℝ (Fin 2)) :
    exp2Step ΔT pos ctrl noise 1 =
      pos 1 + ΔT * (ctrl 0 + noise 0) * Real.sin (ctrl 1 + noise 1) := by rfl

/-- Agreement between `exp2Step` and `mobileRobotKinematicStep` from Section 2. -/
theorem exp2Step_eq_mobileRobotKinematicStep (ΔT : ℝ)
    (pos ctrl noise : EuclideanSpace ℝ (Fin 2)) :
    exp2Step ΔT pos ctrl noise =
      mobileRobotKinematicStep pos (ΔT * (ctrl 0 + noise 0)) (ctrl 1 + noise 1) := by
  ext i; fin_cases i <;> simp [exp2Step_zero, exp2Step_one]

/-- Construct the `2 × 2` feedback gain matrix `G = [[g₁₁, g₁₂], [g₂₁, g₂₂]]`
(`section/7exp/exp2.tex:17`). -/
def exp2GainMatrix (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![g₁₁, g₁₂; g₂₁, g₂₂]

@[simp] lemma exp2GainMatrix_zero_zero (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) :
    exp2GainMatrix g₁₁ g₁₂ g₂₁ g₂₂ 0 0 = g₁₁ := by rfl

@[simp] lemma exp2GainMatrix_zero_one (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) :
    exp2GainMatrix g₁₁ g₁₂ g₂₁ g₂₂ 0 1 = g₁₂ := by rfl

@[simp] lemma exp2GainMatrix_one_zero (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) :
    exp2GainMatrix g₁₁ g₁₂ g₂₁ g₂₂ 1 0 = g₂₁ := by rfl

@[simp] lemma exp2GainMatrix_one_one (g₁₁ g₁₂ g₂₁ g₂₂ : ℝ) :
    exp2GainMatrix g₁₁ g₁₂ g₂₁ g₂₂ 1 1 = g₂₂ := by rfl

/-- Closed-loop one-step transition of the 2D vehicle under linear state feedback
`\eqref{eq:exp2_contr}` (`section/7exp/exp2.tex:15-21`). -/
def exp2ClosedLoop (ΔT : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (posStar ctrlStar pos noise : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  closedLoopStep (exp2Step ΔT) posStar ctrlStar G pos noise

theorem exp2ClosedLoop_def (ΔT : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (posStar ctrlStar pos noise : EuclideanSpace ℝ (Fin 2)) :
    exp2ClosedLoop ΔT G posStar ctrlStar pos noise =
      closedLoopStep (exp2Step ΔT) posStar ctrlStar G pos noise := by rfl

@[simp] lemma exp2ClosedLoop_zero (ΔT : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (posStar ctrlStar pos noise : EuclideanSpace ℝ (Fin 2)) :
    exp2ClosedLoop ΔT G posStar ctrlStar pos noise 0 =
      pos 0 + ΔT * (G 0 0 * (pos 0 - posStar 0) + G 0 1 * (pos 1 - posStar 1) +
        ctrlStar 0 + noise 0) * Real.cos (G 1 0 * (pos 0 - posStar 0) +
        G 1 1 * (pos 1 - posStar 1) + ctrlStar 1 + noise 1) := by
  simp only [exp2ClosedLoop, closedLoopStep_apply, exp2Step_zero, linearFeedback_apply,
    Fin.sum_univ_two]

@[simp] lemma exp2ClosedLoop_one (ΔT : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (posStar ctrlStar pos noise : EuclideanSpace ℝ (Fin 2)) :
    exp2ClosedLoop ΔT G posStar ctrlStar pos noise 1 =
      pos 1 + ΔT * (G 0 0 * (pos 0 - posStar 0) + G 0 1 * (pos 1 - posStar 1) +
        ctrlStar 0 + noise 0) * Real.sin (G 1 0 * (pos 0 - posStar 0) +
        G 1 1 * (pos 1 - posStar 1) + ctrlStar 1 + noise 1) := by
  simp only [exp2ClosedLoop, closedLoopStep_apply, exp2Step_one, linearFeedback_apply,
    Fin.sum_univ_two]

/-! ### Exact Elimination of Independent Gaussian Noise Moments -/

/-- Centered Gaussian noise has zero first moment `𝔼[w] = 0`. -/
theorem integral_id_gaussianReal_zero (v : ℝ≥0) : ∫ w, w ∂gaussianReal 0 v = 0 :=
  integral_id_gaussianReal

private lemma integrable_id_gaussianReal (v : ℝ≥0) :
    Integrable (fun w : ℝ ↦ w) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl

private lemma integrable_sq_gaussianReal (v : ℝ≥0) :
    Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 v) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_cos_mul_gaussianReal (v : ℝ≥0) (c : ℝ) :
    Integrable (fun w : ℝ ↦ Real.cos (c * w)) (gaussianReal 0 v) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun _ ↦ by simpa using Real.abs_cos_le_one _)

private lemma integrable_sin_mul_gaussianReal (v : ℝ≥0) (c : ℝ) :
    Integrable (fun w : ℝ ↦ Real.sin (c * w)) (gaussianReal 0 v) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun _ ↦ by simpa using Real.abs_sin_le_one _)

private lemma integral_quad_gaussianReal (v : ℝ≥0) (a b c : ℝ) :
    ∫ w, (a + b * w + c * w ^ 2) ∂gaussianReal 0 v = a + c * (v : ℝ) := by
  have h1 := integrable_id_gaussianReal v
  have h2 := integrable_sq_gaussianReal v
  have hsq : ∫ w, w ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  rw [integral_add (f := fun w : ℝ ↦ a + b * w) (g := fun w : ℝ ↦ c * w ^ 2)
        ((integrable_const a).add (h1.const_mul b)) (h2.const_mul c),
    integral_add (f := fun _ : ℝ ↦ a) (g := fun w : ℝ ↦ b * w)
        (integrable_const a) (h1.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_id_gaussianReal_zero, hsq]; ring

private lemma integral_trig_comb_gaussianReal (v : ℝ≥0) (a b c k : ℝ) :
    ∫ w, (a + b * Real.cos (k * w) + c * Real.sin (k * w)) ∂gaussianReal 0 v =
      a + b * Real.exp (-k ^ 2 * (v : ℝ) / 2) := by
  have hc := (integrable_cos_mul_gaussianReal v k).const_mul b
  have hs := (integrable_sin_mul_gaussianReal v k).const_mul c
  rw [integral_add (f := fun w : ℝ ↦ a + b * Real.cos (k * w))
        (g := fun w : ℝ ↦ c * Real.sin (k * w)) ((integrable_const a).add hc) hs,
    integral_add (f := fun _ : ℝ ↦ a) (g := fun w : ℝ ↦ b * Real.cos (k * w))
        (integrable_const a) hc,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_cos_gaussianReal, integral_sin_gaussianReal]; ring_nf

/-- Shifted velocity expectation `𝔼[vel + w_v] = vel` under `w_v ~ N(0, v)`. -/
theorem integral_add_gaussianReal_zero (v : ℝ≥0) (vel : ℝ) :
    ∫ w, (vel + w) ∂gaussianReal 0 v = vel := by
  rw [integral_congr_ae (ae_of_all _ fun w : ℝ ↦ show vel + w = vel + 1 * w + 0 * w ^ 2 by ring),
    integral_quad_gaussianReal]; ring

/-- Second moment of noisy velocity `𝔼[(vel + w_v)²] = vel² + v` under `w_v ~ N(0, v)`. -/
theorem integral_add_sq_gaussianReal_zero (v : ℝ≥0) (vel : ℝ) :
    ∫ w, (vel + w) ^ 2 ∂gaussianReal 0 v = vel ^ 2 + (v : ℝ) := by
  rw [integral_congr_ae (ae_of_all _ fun w : ℝ ↦
      show (vel + w) ^ 2 = vel ^ 2 + (2 * vel) * w + 1 * w ^ 2 by ring),
    integral_quad_gaussianReal]; ring

/-- Exact cosine expectation `𝔼[cos(θ + w_θ)] = exp(-v / 2) * cos θ` under `w_θ ~ N(0, v)`
(`section/7exp/exp2.tex:25`). -/
theorem integral_cos_add_gaussianReal_zero (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.cos (θ + w) ∂gaussianReal 0 v = Real.exp (-(v : ℝ) / 2) * Real.cos θ := by
  rw [integral_congr_ae (ae_of_all _ fun w : ℝ ↦
      show Real.cos (θ + w) =
          0 + Real.cos θ * Real.cos (1 * w) + (-Real.sin θ) * Real.sin (1 * w) by
        rw [one_mul, Real.cos_add]; ring),
    integral_trig_comb_gaussianReal]; ring_nf

/-- Exact sine expectation `𝔼[sin(θ + w_θ)] = exp(-v / 2) * sin θ` under `w_θ ~ N(0, v)`
(`section/7exp/exp2.tex:25`). -/
theorem integral_sin_add_gaussianReal_zero (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.sin (θ + w) ∂gaussianReal 0 v = Real.exp (-(v : ℝ) / 2) * Real.sin θ := by
  rw [integral_congr_ae (ae_of_all _ fun w : ℝ ↦
      show Real.sin (θ + w) = 0 + Real.sin θ * Real.cos (1 * w) + Real.cos θ * Real.sin (1 * w) by
        rw [one_mul, Real.sin_add]; ring),
    integral_trig_comb_gaussianReal]; ring_nf

/-- Exact squared cosine expectation
`𝔼[cos²(θ + w_θ)] = (1 + exp(-2 v) * cos(2 θ)) / 2` under `w_θ ~ N(0, v)`. -/
theorem integral_cos_add_sq_gaussianReal_zero (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.cos (θ + w) ^ 2 ∂gaussianReal 0 v =
      (1 + Real.exp (-2 * (v : ℝ)) * Real.cos (2 * θ)) / 2 := by
  have hpt : ∀ w : ℝ, Real.cos (θ + w) ^ 2 =
      (1 / 2) + (Real.cos (2 * θ) / 2) * Real.cos (2 * w) +
        (-Real.sin (2 * θ) / 2) * Real.sin (2 * w) := by
    intro w; have h2 := Real.cos_two_mul (θ + w)
    rw [show 2 * (θ + w) = 2 * θ + 2 * w by ring, Real.cos_add] at h2; linarith
  rw [integral_congr_ae (ae_of_all _ hpt), integral_trig_comb_gaussianReal]; ring_nf

private lemma integral_cos_add_sq_gaussianReal_zero_eq (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.cos (θ + w) ^ 2 ∂gaussianReal 0 v =
      (1 - Real.exp (-2 * (v : ℝ))) / 2 + Real.exp (-2 * (v : ℝ)) * Real.cos θ ^ 2 := by
  rw [integral_cos_add_sq_gaussianReal_zero, Real.cos_two_mul]; ring

/-- Exact squared sine expectation
`𝔼[sin²(θ + w_θ)] = (1 - exp(-2 v) * cos(2 θ)) / 2` under `w_θ ~ N(0, v)`. -/
theorem integral_sin_add_sq_gaussianReal_zero (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.sin (θ + w) ^ 2 ∂gaussianReal 0 v =
      (1 - Real.exp (-2 * (v : ℝ)) * Real.cos (2 * θ)) / 2 := by
  have hpt : ∀ w : ℝ, Real.sin (θ + w) ^ 2 =
      (1 / 2) + (-Real.cos (2 * θ) / 2) * Real.cos (2 * w) +
        (Real.sin (2 * θ) / 2) * Real.sin (2 * w) := by
    intro w; have h2 := Real.cos_two_mul_eq_one_sub (θ + w)
    rw [show 2 * (θ + w) = 2 * θ + 2 * w by ring, Real.cos_add] at h2; linarith
  rw [integral_congr_ae (ae_of_all _ hpt), integral_trig_comb_gaussianReal]; ring_nf

private lemma integral_sin_add_sq_gaussianReal_zero_eq (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.sin (θ + w) ^ 2 ∂gaussianReal 0 v =
      (1 - Real.exp (-2 * (v : ℝ))) / 2 + Real.exp (-2 * (v : ℝ)) * Real.sin θ ^ 2 := by
  rw [integral_sin_add_sq_gaussianReal_zero, Real.cos_two_mul_eq_one_sub]; ring

/-- Exact cross expectation `𝔼[cos(θ + w_θ) sin(θ + w_θ)] = exp(-2 v) * cos θ * sin θ`
under `w_θ ~ N(0, v)` (`section/7exp/exp2.tex:25`). -/
theorem integral_cos_add_mul_sin_add_gaussianReal_zero (v : ℝ≥0) (θ : ℝ) :
    ∫ w, Real.cos (θ + w) * Real.sin (θ + w) ∂gaussianReal 0 v =
      Real.exp (-2 * (v : ℝ)) * Real.cos θ * Real.sin θ := by
  have hpt : ∀ w : ℝ, Real.cos (θ + w) * Real.sin (θ + w) =
      0 + (Real.sin (2 * θ) / 2) * Real.cos (2 * w) +
        (Real.cos (2 * θ) / 2) * Real.sin (2 * w) := by
    intro w; have h2 := Real.sin_two_mul (θ + w)
    rw [show 2 * (θ + w) = 2 * θ + 2 * w by ring, Real.sin_add] at h2; linarith
  rw [integral_congr_ae (ae_of_all _ hpt), integral_trig_comb_gaussianReal, Real.sin_two_mul]
  ring_nf

/-- Exact pointwise elimination of independent Gaussian noises `(w_v, w_θ)` for all five
order-1 and order-2 next-step state moments (`section/7exp/exp2.tex:24-25`). -/
theorem exp2_noise_elim_pointwise (ΔT : ℝ) (v : ℝ≥0)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (posStar ctrlStar pos : EuclideanSpace ℝ (Fin 2)) :
    let vel := G 0 0 * (pos 0 - posStar 0) + G 0 1 * (pos 1 - posStar 1) + ctrlStar 0
    let ang := G 1 0 * (pos 0 - posStar 0) + G 1 1 * (pos 1 - posStar 1) + ctrlStar 1
    (∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0
      ∂gaussianReal 0 v ∂gaussianReal 0 v =
      pos 0 + (ΔT * Real.exp (-(v : ℝ) / 2)) * (vel * Real.cos ang)) ∧
    (∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1
      ∂gaussianReal 0 v ∂gaussianReal 0 v =
      pos 1 + (ΔT * Real.exp (-(v : ℝ) / 2)) * (vel * Real.sin ang)) ∧
    (∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0 ^ 2
      ∂gaussianReal 0 v ∂gaussianReal 0 v =
      pos 0 ^ 2 + (2 * ΔT * Real.exp (-(v : ℝ) / 2)) * (pos 0 * (vel * Real.cos ang)) +
        ΔT ^ 2 * ((vel ^ 2 + (v : ℝ)) *
          ((1 - Real.exp (-2 * (v : ℝ))) / 2 + Real.exp (-2 * (v : ℝ)) * Real.cos ang ^ 2))) ∧
    (∫ wv, ∫ wθ,
      exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0 *
        exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1
      ∂gaussianReal 0 v ∂gaussianReal 0 v =
      pos 0 * pos 1 +
        (ΔT * Real.exp (-(v : ℝ) / 2)) * (pos 0 * (vel * Real.sin ang)) +
        (ΔT * Real.exp (-(v : ℝ) / 2)) * (pos 1 * (vel * Real.cos ang)) +
        (ΔT ^ 2 * Real.exp (-2 * (v : ℝ))) *
          ((vel ^ 2 + (v : ℝ)) * (Real.cos ang * Real.sin ang))) ∧
    (∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1 ^ 2
      ∂gaussianReal 0 v ∂gaussianReal 0 v =
      pos 1 ^ 2 + (2 * ΔT * Real.exp (-(v : ℝ) / 2)) * (pos 1 * (vel * Real.sin ang)) +
        ΔT ^ 2 * ((vel ^ 2 + (v : ℝ)) *
          ((1 - Real.exp (-2 * (v : ℝ))) / 2 + Real.exp (-2 * (v : ℝ)) * Real.sin ang ^ 2))) := by
  intro vel ang
  have hint_wv1 : ∀ a b : ℝ, ∫ wv, (a + b * (vel + wv)) ∂gaussianReal 0 v = a + b * vel := by
    intro a b
    rw [integral_congr_ae (ae_of_all _ fun wv : ℝ ↦
        show a + b * (vel + wv) = (a + b * vel) + b * wv + 0 * wv ^ 2 by ring),
      integral_quad_gaussianReal]; ring
  have hint_wv2 : ∀ a b c : ℝ,
      ∫ wv, (a + b * (vel + wv) + c * (vel + wv) ^ 2) ∂gaussianReal 0 v =
        a + b * vel + c * (vel ^ 2 + (v : ℝ)) := by
    intro a b c
    rw [integral_congr_ae (ae_of_all _ fun wv : ℝ ↦
        show a + b * (vel + wv) + c * (vel + wv) ^ 2 =
          (a + b * vel + c * vel ^ 2) + (b + 2 * c * vel) * wv + c * wv ^ 2 by ring),
      integral_quad_gaussianReal]; ring
  have hint_th1 : ∀ a b c : ℝ,
      ∫ wθ, (a + b * Real.cos (ang + wθ) + c * Real.sin (ang + wθ)) ∂gaussianReal 0 v =
        a + b * (Real.exp (-(v : ℝ) / 2) * Real.cos ang) +
          c * (Real.exp (-(v : ℝ) / 2) * Real.sin ang) := by
    intro a b c
    have hpt : ∀ wθ : ℝ, a + b * Real.cos (ang + wθ) + c * Real.sin (ang + wθ) =
        a + (b * Real.cos ang + c * Real.sin ang) * Real.cos (1 * wθ) +
          (c * Real.cos ang - b * Real.sin ang) * Real.sin (1 * wθ) := by
      intro wθ; rw [one_mul, Real.cos_add ang wθ, Real.sin_add ang wθ]; ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_trig_comb_gaussianReal]; ring_nf
  have hint_th2 : ∀ a b c d e : ℝ,
      ∫ wθ, (a + b * Real.cos (ang + wθ) + c * Real.sin (ang + wθ) +
          d * Real.cos (ang + wθ) ^ 2 + e * (Real.cos (ang + wθ) * Real.sin (ang + wθ)))
        ∂gaussianReal 0 v =
        a + b * (Real.exp (-(v : ℝ) / 2) * Real.cos ang) +
          c * (Real.exp (-(v : ℝ) / 2) * Real.sin ang) +
          d * ((1 + Real.exp (-2 * (v : ℝ)) * Real.cos (2 * ang)) / 2) +
          e * (Real.exp (-2 * (v : ℝ)) * Real.cos ang * Real.sin ang) := by
    intro a b c d e
    have hpt : ∀ wθ : ℝ, a + b * Real.cos (ang + wθ) + c * Real.sin (ang + wθ) +
          d * Real.cos (ang + wθ) ^ 2 + e * (Real.cos (ang + wθ) * Real.sin (ang + wθ)) =
        ((a + d / 2) +
          (b * Real.cos ang + c * Real.sin ang) * Real.cos (1 * wθ) +
          (c * Real.cos ang - b * Real.sin ang) * Real.sin (1 * wθ)) +
        (0 + ((d * Real.cos (2 * ang) + e * Real.sin (2 * ang)) / 2) * Real.cos (2 * wθ) +
          ((e * Real.cos (2 * ang) - d * Real.sin (2 * ang)) / 2) * Real.sin (2 * wθ)) := by
      intro wθ
      have hc2 := Real.cos_two_mul (ang + wθ)
      have hs2 := Real.sin_two_mul (ang + wθ)
      rw [show 2 * (ang + wθ) = 2 * ang + 2 * wθ by ring, Real.cos_add (2 * ang) (2 * wθ)] at hc2
      rw [show 2 * (ang + wθ) = 2 * ang + 2 * wθ by ring, Real.sin_add (2 * ang) (2 * wθ)] at hs2
      rw [show d * Real.cos (ang + wθ) ^ 2 =
            (d / 2) * (1 + (Real.cos (2 * ang) * Real.cos (2 * wθ) -
              Real.sin (2 * ang) * Real.sin (2 * wθ))) by linear_combination -(d / 2) * hc2,
        show e * (Real.cos (ang + wθ) * Real.sin (ang + wθ)) =
            (e / 2) * (Real.sin (2 * ang) * Real.cos (2 * wθ) +
              Real.cos (2 * ang) * Real.sin (2 * wθ)) by linear_combination -(e / 2) * hs2,
        one_mul, Real.cos_add ang wθ, Real.sin_add ang wθ]; ring
    have hi1 : Integrable (fun wθ : ℝ ↦ (a + d / 2) +
        (b * Real.cos ang + c * Real.sin ang) * Real.cos (1 * wθ) +
        (c * Real.cos ang - b * Real.sin ang) * Real.sin (1 * wθ)) (gaussianReal 0 v) :=
      ((integrable_const _).add ((integrable_cos_mul_gaussianReal v 1).const_mul _)).add
        ((integrable_sin_mul_gaussianReal v 1).const_mul _)
    have hi2 : Integrable (fun wθ : ℝ ↦
        0 + ((d * Real.cos (2 * ang) + e * Real.sin (2 * ang)) / 2) * Real.cos (2 * wθ) +
        ((e * Real.cos (2 * ang) - d * Real.sin (2 * ang)) / 2) * Real.sin (2 * wθ))
        (gaussianReal 0 v) :=
      ((integrable_const _).add ((integrable_cos_mul_gaussianReal v 2).const_mul _)).add
        ((integrable_sin_mul_gaussianReal v 2).const_mul _)
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_add
        (f := fun wθ : ℝ ↦ (a + d / 2) +
          (b * Real.cos ang + c * Real.sin ang) * Real.cos (1 * wθ) +
          (c * Real.cos ang - b * Real.sin ang) * Real.sin (1 * wθ))
        (g := fun wθ : ℝ ↦
          0 + ((d * Real.cos (2 * ang) + e * Real.sin (2 * ang)) / 2) * Real.cos (2 * wθ) +
          ((e * Real.cos (2 * ang) - d * Real.sin (2 * ang)) / 2) * Real.sin (2 * wθ))
        hi1 hi2,
      integral_trig_comb_gaussianReal, integral_trig_comb_gaussianReal, Real.sin_two_mul]
    ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∀ wv : ℝ,
        (∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0
          ∂gaussianReal 0 v) =
        pos 0 + (ΔT * Real.exp (-(v : ℝ) / 2) * Real.cos ang) * (vel + wv) := by
      intro wv
      simp only [exp2ClosedLoop_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpt : ∀ wθ : ℝ, pos 0 + ΔT * (vel + wv) * Real.cos (ang + wθ) =
          pos 0 + (ΔT * (vel + wv)) * Real.cos (ang + wθ) +
            0 * Real.sin (ang + wθ) := fun _ ↦ by ring
      rw [integral_congr_ae (ae_of_all _ hpt), hint_th1]; ring
    rw [integral_congr_ae (ae_of_all _ h1), hint_wv1]; ring
  · have h2 : ∀ wv : ℝ,
        (∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1
          ∂gaussianReal 0 v) =
        pos 1 + (ΔT * Real.exp (-(v : ℝ) / 2) * Real.sin ang) * (vel + wv) := by
      intro wv
      simp only [exp2ClosedLoop_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpt : ∀ wθ : ℝ, pos 1 + ΔT * (vel + wv) * Real.sin (ang + wθ) =
          pos 1 + 0 * Real.cos (ang + wθ) +
            (ΔT * (vel + wv)) * Real.sin (ang + wθ) := fun _ ↦ by ring
      rw [integral_congr_ae (ae_of_all _ hpt), hint_th1]; ring
    rw [integral_congr_ae (ae_of_all _ h2), hint_wv1]; ring
  · have h3 : ∀ wv : ℝ,
        (∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0 ^ 2
          ∂gaussianReal 0 v) =
      pos 0 ^ 2 + (2 * pos 0 * ΔT * Real.exp (-(v : ℝ) / 2) * Real.cos ang) * (vel + wv) +
        (ΔT ^ 2 * ((1 - Real.exp (-2 * (v : ℝ))) / 2 +
          Real.exp (-2 * (v : ℝ)) * Real.cos ang ^ 2)) * (vel + wv) ^ 2 := by
      intro wv
      simp only [exp2ClosedLoop_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpt : ∀ wθ : ℝ, (pos 0 + ΔT * (vel + wv) * Real.cos (ang + wθ)) ^ 2 =
          pos 0 ^ 2 + (2 * pos 0 * ΔT * (vel + wv)) * Real.cos (ang + wθ) +
            0 * Real.sin (ang + wθ) +
            (ΔT ^ 2 * (vel + wv) ^ 2) * Real.cos (ang + wθ) ^ 2 +
            0 * (Real.cos (ang + wθ) * Real.sin (ang + wθ)) := fun _ ↦ by ring
      rw [integral_congr_ae (ae_of_all _ hpt), hint_th2, Real.cos_two_mul]; ring
    rw [integral_congr_ae (ae_of_all _ h3), hint_wv2]; ring
  · have h4 : ∀ wv : ℝ,
        (∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0 *
          exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1 ∂gaussianReal 0 v) =
      pos 0 * pos 1 + (ΔT * Real.exp (-(v : ℝ) / 2) *
        (pos 0 * Real.sin ang + pos 1 * Real.cos ang)) * (vel + wv) +
        (ΔT ^ 2 * Real.exp (-2 * (v : ℝ)) * Real.cos ang * Real.sin ang) * (vel + wv) ^ 2 := by
      intro wv
      simp only [exp2ClosedLoop_zero, exp2ClosedLoop_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpt : ∀ wθ : ℝ, (pos 0 + ΔT * (vel + wv) * Real.cos (ang + wθ)) *
            (pos 1 + ΔT * (vel + wv) * Real.sin (ang + wθ)) =
          pos 0 * pos 1 + (pos 1 * ΔT * (vel + wv)) * Real.cos (ang + wθ) +
            (pos 0 * ΔT * (vel + wv)) * Real.sin (ang + wθ) + 0 * Real.cos (ang + wθ) ^ 2 +
            (ΔT ^ 2 * (vel + wv) ^ 2) *
              (Real.cos (ang + wθ) * Real.sin (ang + wθ)) := fun _ ↦ by ring
      rw [integral_congr_ae (ae_of_all _ hpt), hint_th2]; ring
    rw [integral_congr_ae (ae_of_all _ h4), hint_wv2]; ring
  · have h5 : ∀ wv : ℝ,
        (∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1 ^ 2
          ∂gaussianReal 0 v) =
      pos 1 ^ 2 + (2 * pos 1 * ΔT * Real.exp (-(v : ℝ) / 2) * Real.sin ang) * (vel + wv) +
        (ΔT ^ 2 * ((1 - Real.exp (-2 * (v : ℝ))) / 2 +
          Real.exp (-2 * (v : ℝ)) * Real.sin ang ^ 2)) * (vel + wv) ^ 2 := by
      intro wv
      simp only [exp2ClosedLoop_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpt : ∀ wθ : ℝ, (pos 1 + ΔT * (vel + wv) * Real.sin (ang + wθ)) ^ 2 =
          (pos 1 ^ 2 + ΔT ^ 2 * (vel + wv) ^ 2) + 0 * Real.cos (ang + wθ) +
            (2 * pos 1 * ΔT * (vel + wv)) * Real.sin (ang + wθ) +
            (-(ΔT ^ 2 * (vel + wv) ^ 2)) * Real.cos (ang + wθ) ^ 2 +
            0 * (Real.cos (ang + wθ) * Real.sin (ang + wθ)) := fun wθ ↦ by
        rw [Real.cos_sq']; ring
      rw [integral_congr_ae (ae_of_all _ hpt), hint_th2, Real.cos_two_mul_eq_one_sub]; ring
    rw [integral_congr_ae (ae_of_all _ h5), hint_wv2]; ring

/-! ### Bounded Monomial–Trigonometric Moment Basis (`exp2.tex:24-28`) -/

/-- Monomial–trigonometric basis function
`h(x, y) = x^p y^q cos(g₂₁ x)^{r₁} sin(g₂₁ x)^{r₂} cos(g₂₂ y)^{s₁} sin(g₂₂ y)^{s₂}`
appearing in the 2D vehicle moment propagation (`section/7exp/exp2.tex:24, 26`). -/
def exp2BasisTerm (g₂₁ g₂₂ : ℝ) (p q r₁ r₂ s₁ s₂ : ℕ)
    (pos : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pos 0 ^ p * pos 1 ^ q * Real.cos (g₂₁ * pos 0) ^ r₁ * Real.sin (g₂₁ * pos 0) ^ r₂ *
    Real.cos (g₂₂ * pos 1) ^ s₁ * Real.sin (g₂₂ * pos 1) ^ s₂

theorem exp2BasisTerm_def (g₂₁ g₂₂ : ℝ) (p q r₁ r₂ s₁ s₂ : ℕ) :
    exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ = fun pos ↦
      pos 0 ^ p * pos 1 ^ q * Real.cos (g₂₁ * pos 0) ^ r₁ * Real.sin (g₂₁ * pos 0) ^ r₂ *
        Real.cos (g₂₂ * pos 1) ^ s₁ * Real.sin (g₂₂ * pos 1) ^ s₂ := by rfl

@[simp] lemma exp2BasisTerm_apply (g₂₁ g₂₂ : ℝ) (p q r₁ r₂ s₁ s₂ : ℕ)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ pos =
      pos 0 ^ p * pos 1 ^ q * Real.cos (g₂₁ * pos 0) ^ r₁ * Real.sin (g₂₁ * pos 0) ^ r₂ *
        Real.cos (g₂₂ * pos 1) ^ s₁ * Real.sin (g₂₂ * pos 1) ^ s₂ := by rfl

/-- Bounded multi-exponent index `(p, q, r₁, r₂, s₁, s₂)` satisfying `p ≤ 2`, `q ≤ 2`,
`r₁ + r₂ ≤ 2`, and `s₁ + s₂ ≤ 2` (`section/7exp/exp2.tex:26`). -/
@[ext]
structure Exp2BasisIdx where
  /-- Exponent `p ≤ 2` on `x(k)`. -/
  p : ℕ
  /-- Exponent `q ≤ 2` on `y(k)`. -/
  q : ℕ
  /-- Exponent `r₁` on `cos(g₂₁ x(k))`. -/
  r₁ : ℕ
  /-- Exponent `r₂` on `sin(g₂₁ x(k))` with `r₁ + r₂ ≤ 2`. -/
  r₂ : ℕ
  /-- Exponent `s₁` on `cos(g₂₂ y(k))`. -/
  s₁ : ℕ
  /-- Exponent `s₂` on `sin(g₂₂ y(k))` with `s₁ + s₂ ≤ 2`. -/
  s₂ : ℕ
  /-- Degree bound `p ≤ 2`. -/
  hp : p ≤ 2
  /-- Degree bound `q ≤ 2`. -/
  hq : q ≤ 2
  /-- Trigonometric degree bound `r₁ + r₂ ≤ 2`. -/
  hr : r₁ + r₂ ≤ 2
  /-- Trigonometric degree bound `s₁ + s₂ ≤ 2`. -/
  hs : s₁ + s₂ ≤ 2
  deriving DecidableEq

/-- Explicit equivalence between `Exp2BasisIdx` and the finite product
`Fin 3 × Fin 3 × {ab : Fin 3 × Fin 3 // ab.1 + ab.2 ≤ 2}²` of cardinality `3 * 3 * 6 * 6 = 324`. -/
def exp2BasisIdxEquiv :
    Exp2BasisIdx ≃ Fin 3 × Fin 3 ×
      {ab : Fin 3 × Fin 3 // ab.1.1 + ab.2.1 ≤ 2} ×
      {ab : Fin 3 × Fin 3 // ab.1.1 + ab.2.1 ≤ 2} where
  toFun idx :=
    have hr := idx.hr
    have hs := idx.hs
    (⟨idx.p, Nat.lt_succ_of_le idx.hp⟩,
     ⟨idx.q, Nat.lt_succ_of_le idx.hq⟩,
     ⟨(⟨idx.r₁, Nat.lt_succ_of_le (by omega)⟩,
       ⟨idx.r₂, Nat.lt_succ_of_le (by omega)⟩), hr⟩,
     ⟨(⟨idx.s₁, Nat.lt_succ_of_le (by omega)⟩,
       ⟨idx.s₂, Nat.lt_succ_of_le (by omega)⟩), hs⟩)
  invFun t :=
    ⟨t.1.1, t.2.1.1, t.2.2.1.1.1.1, t.2.2.1.1.2.1, t.2.2.2.1.1.1, t.2.2.2.1.2.1,
      Nat.le_of_lt_succ t.1.2, Nat.le_of_lt_succ t.2.1.2, t.2.2.1.2, t.2.2.2.2⟩
  left_inv idx := by cases idx; rfl
  right_inv t := by
    rcases t with ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩, hr⟩,
      ⟨⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩, hs⟩⟩
    rfl

instance : Fintype Exp2BasisIdx :=
  Fintype.ofEquiv _ exp2BasisIdxEquiv.symm

/-- Explicit finite cardinality bound: the bounded monomial–trigonometric index set
`Exp2BasisIdx` has exact cardinality `3 * 3 * 6 * 6 = 324` (`section/7exp/exp2.tex:26`). -/
theorem card_exp2BasisIdx : Fintype.card Exp2BasisIdx = 324 := by
  rw [Fintype.card_congr exp2BasisIdxEquiv]
  have htp : Fintype.card {ab : Fin 3 × Fin 3 // ab.1.1 + ab.2.1 ≤ 2} = 6 := by
    rw [Fintype.card_subtype]; decide
  simp [Fintype.card_prod, htp]

/-! ### Algebraic Degree-Graded Basis Closure & Fubini Reduction -/

private def InBasisGrade (g₂₁ g₂₂ : ℝ) (P Q D R S : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (s : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (c : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ),
    (∀ m ∈ s, m.1 ≤ P ∧ m.2.1 ≤ Q ∧ m.1 + m.2.1 ≤ D ∧ m.2.2.1 + m.2.2.2.1 ≤ R ∧
      m.2.2.2.2.1 + m.2.2.2.2.2 ≤ S) ∧
    ∀ pos, f pos = ∑ m ∈ s,
      c m * exp2BasisTerm g₂₁ g₂₂ m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 pos

private lemma inBasisGrade_term {g₂₁ g₂₂ : ℝ} {P Q D R S p q r₁ r₂ s₁ s₂ : ℕ}
    (hp : p ≤ P) (hq : q ≤ Q) (hD : p + q ≤ D) (hr : r₁ + r₂ ≤ R) (hs : s₁ + s₂ ≤ S) :
    InBasisGrade g₂₁ g₂₂ P Q D R S (exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂) := by
  refine ⟨{(p, q, r₁, r₂, s₁, s₂)}, fun _ ↦ 1, fun m hm ↦ ?_, fun pos ↦ by simp⟩
  rcases Finset.mem_singleton.mp hm with rfl; exact ⟨hp, hq, hD, hr, hs⟩

private lemma inBasisGrade_const {g₂₁ g₂₂ : ℝ} {P Q D R S : ℕ} (a : ℝ) :
    InBasisGrade g₂₁ g₂₂ P Q D R S (fun _ ↦ a) := by
  refine ⟨{(0, 0, 0, 0, 0, 0)}, fun _ ↦ a, fun m hm ↦ ?_, fun pos ↦ by simp⟩
  rcases Finset.mem_singleton.mp hm with rfl
  exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private lemma inBasisGrade_add {g₂₁ g₂₂ : ℝ} {P Q D R S : ℕ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : InBasisGrade g₂₁ g₂₂ P Q D R S f) (hg : InBasisGrade g₂₁ g₂₂ P Q D R S g) :
    InBasisGrade g₂₁ g₂₂ P Q D R S (fun pos ↦ f pos + g pos) := by
  classical
  rcases hf with ⟨sf, cf, hsf, heqf⟩; rcases hg with ⟨sg, cg, hsg, heqg⟩
  refine ⟨sf ∪ sg, fun m ↦ (if m ∈ sf then cf m else 0) + (if m ∈ sg then cg m else 0),
    fun m hm ↦ (Finset.mem_union.mp hm).elim (hsf m) (hsg m), fun pos ↦ ?_⟩
  dsimp only; rw [heqf pos, heqg pos]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [← Finset.sum_subset Finset.subset_union_left (fun m _ h ↦ by simp [h]),
    ← Finset.sum_subset Finset.subset_union_right (fun m _ h ↦ by simp [h])]
  simp

private lemma inBasisGrade_smul {g₂₁ g₂₂ : ℝ} {P Q D R S : ℕ} (a : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : InBasisGrade g₂₁ g₂₂ P Q D R S f) :
    InBasisGrade g₂₁ g₂₂ P Q D R S (fun pos ↦ a * f pos) := by
  rcases hf with ⟨sf, cf, hsf, heqf⟩
  exact ⟨sf, fun m ↦ a * cf m, hsf, fun pos ↦ by
    dsimp only; rw [heqf pos, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring⟩

private lemma exp2BasisTerm_mul (g₂₁ g₂₂ : ℝ)
    (p₁ q₁ r₁ r₂ s₁ s₂ p₂ q₂ r₁' r₂' s₁' s₂' : ℕ) (pos : EuclideanSpace ℝ (Fin 2)) :
    exp2BasisTerm g₂₁ g₂₂ p₁ q₁ r₁ r₂ s₁ s₂ pos *
      exp2BasisTerm g₂₁ g₂₂ p₂ q₂ r₁' r₂' s₁' s₂' pos =
    exp2BasisTerm g₂₁ g₂₂ (p₁ + p₂) (q₁ + q₂) (r₁ + r₁') (r₂ + r₂') (s₁ + s₁') (s₂ + s₂') pos := by
  simp only [exp2BasisTerm_apply, pow_add]; ring

private lemma inBasisGrade_mul {g₂₁ g₂₂ : ℝ} {P₁ Q₁ D₁ R₁ S₁ P₂ Q₂ D₂ R₂ S₂ : ℕ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : InBasisGrade g₂₁ g₂₂ P₁ Q₁ D₁ R₁ S₁ f)
    (hg : InBasisGrade g₂₁ g₂₂ P₂ Q₂ D₂ R₂ S₂ g) :
    InBasisGrade g₂₁ g₂₂ (P₁ + P₂) (Q₁ + Q₂) (D₁ + D₂) (R₁ + R₂) (S₁ + S₂)
      (fun pos ↦ f pos * g pos) := by
  classical
  rcases hf with ⟨sf, cf, hsf, heqf⟩; rcases hg with ⟨sg, cg, hsg, heqg⟩
  let addIdx : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) →
      (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    fun a b ↦ (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
      a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)
  refine ⟨(sf ×ˢ sg).image fun ab ↦ addIdx ab.1 ab.2,
    fun m ↦ ∑ ab ∈ sf ×ˢ sg, if addIdx ab.1 ab.2 = m then cf ab.1 * cg ab.2 else 0, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have ha' := hsf a ha; have hb' := hsg b hb; dsimp only [addIdx]; omega
  · intro pos
    dsimp only; rw [heqf pos, heqg pos, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hswap : ∀ m ∈ (sf ×ˢ sg).image (fun ab ↦ addIdx ab.1 ab.2),
        (∑ ab ∈ sf ×ˢ sg, if addIdx ab.1 ab.2 = m then cf ab.1 * cg ab.2 else 0) *
          exp2BasisTerm g₂₁ g₂₂ m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 pos =
        ∑ ab ∈ sf ×ˢ sg, if addIdx ab.1 ab.2 = m then
          cf ab.1 * cg ab.2 * exp2BasisTerm g₂₁ g₂₂ (addIdx ab.1 ab.2).1
            (addIdx ab.1 ab.2).2.1 (addIdx ab.1 ab.2).2.2.1 (addIdx ab.1 ab.2).2.2.2.1
            (addIdx ab.1 ab.2).2.2.2.2.1 (addIdx ab.1 ab.2).2.2.2.2.2 pos else 0 := by
      intro m _; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      split_ifs with heq
      · subst heq; rfl
      · simp
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.sum_ite_eq _ (addIdx ab.1 ab.2),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_image.mpr ⟨ab, hab, rfl⟩) h]
    dsimp only [addIdx]; rw [← exp2BasisTerm_mul]; ring

private lemma inBasisGrade_mono {g₂₁ g₂₂ : ℝ} {P₁ Q₁ D₁ R₁ S₁ P₂ Q₂ D₂ R₂ S₂ : ℕ}
    (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) (hD : D₁ ≤ D₂) (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : InBasisGrade g₂₁ g₂₂ P₁ Q₁ D₁ R₁ S₁ f) :
    InBasisGrade g₂₁ g₂₂ P₂ Q₂ D₂ R₂ S₂ f := by
  rcases hf with ⟨sf, cf, hsf, heqf⟩
  exact ⟨sf, cf, fun m hm ↦ by have h := hsf m hm; omega, heqf⟩

private lemma inBasisGrade_coord_x (g₂₁ g₂₂ : ℝ) :
    InBasisGrade g₂₁ g₂₂ 1 0 1 0 0 (fun pos ↦ pos 0) := by
  rcases inBasisGrade_term (g₂₁ := g₂₁) (g₂₂ := g₂₂) (P := 1) (Q := 0) (D := 1) (R := 0) (S := 0)
    (p := 1) (q := 0) (r₁ := 0) (r₂ := 0) (s₁ := 0) (s₂ := 0)
    le_rfl le_rfl le_rfl le_rfl le_rfl with ⟨s, c, hs, heq⟩
  exact ⟨s, c, hs, fun pos ↦ by simpa using heq pos⟩

private lemma inBasisGrade_coord_y (g₂₁ g₂₂ : ℝ) :
    InBasisGrade g₂₁ g₂₂ 0 1 1 0 0 (fun pos ↦ pos 1) := by
  rcases inBasisGrade_term (g₂₁ := g₂₁) (g₂₂ := g₂₂) (P := 0) (Q := 1) (D := 1) (R := 0) (S := 0)
    (p := 0) (q := 1) (r₁ := 0) (r₂ := 0) (s₁ := 0) (s₂ := 0)
    le_rfl le_rfl le_rfl le_rfl le_rfl with ⟨s, c, hs, heq⟩
  exact ⟨s, c, hs, fun pos ↦ by simpa using heq pos⟩

private lemma inBasisGrade_trig_basis (g₂₁ g₂₂ a b c d : ℝ) :
    InBasisGrade g₂₁ g₂₂ 0 0 0 1 1 (fun pos ↦
      a * (Real.cos (g₂₁ * pos 0) * Real.cos (g₂₂ * pos 1)) +
      b * (Real.sin (g₂₁ * pos 0) * Real.sin (g₂₂ * pos 1)) +
      c * (Real.sin (g₂₁ * pos 0) * Real.cos (g₂₂ * pos 1)) +
      d * (Real.cos (g₂₁ * pos 0) * Real.sin (g₂₂ * pos 1))) := by
  have mk := fun r₁ r₂ s₁ s₂ (hr : r₁ + r₂ ≤ 1) (hs : s₁ + s₂ ≤ 1) ↦
    inBasisGrade_term (g₂₁ := g₂₁) (g₂₂ := g₂₂) (P := 0) (Q := 0) (D := 0) (R := 1) (S := 1)
      (p := 0) (q := 0) (r₁ := r₁) (r₂ := r₂) (s₁ := s₁) (s₂ := s₂)
      le_rfl le_rfl le_rfl hr hs
  rcases inBasisGrade_add (inBasisGrade_add (inBasisGrade_add
    (inBasisGrade_smul a (mk 1 0 1 0 (by omega) (by omega)))
    (inBasisGrade_smul b (mk 0 1 0 1 (by omega) (by omega))))
    (inBasisGrade_smul c (mk 0 1 1 0 (by omega) (by omega))))
    (inBasisGrade_smul d (mk 1 0 0 1 (by omega) (by omega))) with ⟨sf, cf, hsf, heq⟩
  refine ⟨sf, cf, hsf, fun pos ↦ ?_⟩
  rw [← heq pos]; simp only [exp2BasisTerm_apply, pow_zero, pow_one]; ring

private lemma inBasisGrade_cos_theta (g₂₁ g₂₂ θ₀ : ℝ) :
    InBasisGrade g₂₁ g₂₂ 0 0 0 1 1
      (fun pos ↦ Real.cos (g₂₁ * pos 0 + g₂₂ * pos 1 + θ₀)) := by
  rcases inBasisGrade_trig_basis g₂₁ g₂₂ (Real.cos θ₀) (-Real.cos θ₀)
    (-Real.sin θ₀) (-Real.sin θ₀) with ⟨sf, cf, hsf, heq⟩
  refine ⟨sf, cf, hsf, fun pos ↦ ?_⟩
  dsimp only; rw [Real.cos_add, Real.cos_add, Real.sin_add, ← heq pos]; ring

private lemma inBasisGrade_sin_theta (g₂₁ g₂₂ θ₀ : ℝ) :
    InBasisGrade g₂₁ g₂₂ 0 0 0 1 1
      (fun pos ↦ Real.sin (g₂₁ * pos 0 + g₂₂ * pos 1 + θ₀)) := by
  rcases inBasisGrade_trig_basis g₂₁ g₂₂ (Real.sin θ₀) (-Real.sin θ₀)
    (Real.cos θ₀) (Real.cos θ₀) with ⟨sf, cf, hsf, heq⟩
  refine ⟨sf, cf, hsf, fun pos ↦ ?_⟩
  dsimp only; rw [Real.sin_add, Real.cos_add, Real.sin_add, ← heq pos]; ring

private lemma trig_prod_abs_le_one (a b : ℝ) (r₁ r₂ s₁ s₂ : ℕ) :
    |Real.cos a| ^ r₁ * |Real.sin a| ^ r₂ * |Real.cos b| ^ s₁ * |Real.sin b| ^ s₂ ≤ 1 := by
  have h1 : |Real.cos a| ^ r₁ ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.sin a| ^ r₂ ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |Real.cos b| ^ s₁ ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h4 : |Real.sin b| ^ s₂ ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  calc |Real.cos a| ^ r₁ * |Real.sin a| ^ r₂ * |Real.cos b| ^ s₁ * |Real.sin b| ^ s₂
      ≤ |Real.cos a| ^ r₁ * |Real.sin a| ^ r₂ * |Real.cos b| ^ s₁ :=
        mul_le_of_le_one_right (by positivity) h4
    _ ≤ |Real.cos a| ^ r₁ * |Real.sin a| ^ r₂ := mul_le_of_le_one_right (by positivity) h3
    _ ≤ |Real.cos a| ^ r₁ := mul_le_of_le_one_right (by positivity) h2
    _ ≤ 1 := h1

private lemma integrable_exp2BasisTerm_of_sum_le_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {pos : Ω → EuclideanSpace ℝ (Fin 2)}
    (hx2 : MemLp (fun ω ↦ pos ω 0) 2 P) (hy2 : MemLp (fun ω ↦ pos ω 1) 2 P)
    (g₂₁ g₂₂ : ℝ) (p q r₁ r₂ s₁ s₂ : ℕ) (hpq : p + q ≤ 2) :
    Integrable (fun ω ↦ exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ (pos ω)) P := by
  have hx1 : Integrable (fun ω ↦ pos ω 0) P := hx2.integrable one_le_two
  have hy1 : Integrable (fun ω ↦ pos ω 1) P := hy2.integrable one_le_two
  have hxx : Integrable (fun ω ↦ pos ω 0 ^ 2) P := by
    simpa using hx2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hyy : Integrable (fun ω ↦ pos ω 1 ^ 2) P := by
    simpa using hy2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hxy : Integrable (fun ω ↦ pos ω 0 * pos ω 1) P := hx2.integrable_mul hy2
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ (pos ω)) P := by
    have hx_m : AEMeasurable (fun ω ↦ pos ω 0) P := hx2.aestronglyMeasurable.aemeasurable
    have hy_m : AEMeasurable (fun ω ↦ pos ω 1) P := hy2.aestronglyMeasurable.aemeasurable
    refine ((((((hx_m.pow_const p).mul (hy_m.pow_const q)).mul
      ((hx_m.const_mul g₂₁).cos.pow_const r₁)).mul
      ((hx_m.const_mul g₂₁).sin.pow_const r₂)).mul
      ((hy_m.const_mul g₂₂).cos.pow_const s₁)).mul
      ((hy_m.const_mul g₂₂).sin.pow_const s₂)).aestronglyMeasurable
  have hdom : Integrable
      (fun ω ↦ 1 + |pos ω 0| + |pos ω 1| + pos ω 0 ^ 2 + |pos ω 0 * pos ω 1| + pos ω 1 ^ 2) P :=
    (((((integrable_const (1 : ℝ)).add hx1.abs).add hy1.abs).add hxx).add hxy.abs).add hyy
  refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, exp2BasisTerm_apply, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_pow, abs_pow, abs_pow, abs_pow, abs_pow, abs_pow]
  have hpoly : |pos ω 0| ^ p * |pos ω 1| ^ q ≤
      1 + |pos ω 0| + |pos ω 1| + pos ω 0 ^ 2 + |pos ω 0 * pos ω 1| + pos ω 1 ^ 2 := by
    have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl <;>
      simp only [pow_zero, pow_one, one_mul, mul_one, sq_abs, abs_mul] <;>
      nlinarith [abs_nonneg (pos ω 0), abs_nonneg (pos ω 1),
        sq_nonneg (pos ω 0), sq_nonneg (pos ω 1)]
  calc
    |pos ω 0| ^ p * |pos ω 1| ^ q * |Real.cos (g₂₁ * pos ω 0)| ^ r₁ *
        |Real.sin (g₂₁ * pos ω 0)| ^ r₂ * |Real.cos (g₂₂ * pos ω 1)| ^ s₁ *
        |Real.sin (g₂₂ * pos ω 1)| ^ s₂ =
        (|pos ω 0| ^ p * |pos ω 1| ^ q) *
          (|Real.cos (g₂₁ * pos ω 0)| ^ r₁ * |Real.sin (g₂₁ * pos ω 0)| ^ r₂ *
            |Real.cos (g₂₂ * pos ω 1)| ^ s₁ * |Real.sin (g₂₂ * pos ω 1)| ^ s₂) := by ring
    _ ≤ (|pos ω 0| ^ p * |pos ω 1| ^ q) * 1 :=
        mul_le_mul_of_nonneg_left (trig_prod_abs_le_one _ _ _ _ _ _)
          (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))
    _ = |pos ω 0| ^ p * |pos ω 1| ^ q := mul_one _
    _ ≤ 1 + |pos ω 0| + |pos ω 1| + pos ω 0 ^ 2 + |pos ω 0 * pos ω 1| + pos ω 1 ^ 2 := hpoly

private lemma inBasisGrade_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {pos : Ω → EuclideanSpace ℝ (Fin 2)}
    (hx2 : MemLp (fun ω ↦ pos ω 0) 2 P) (hy2 : MemLp (fun ω ↦ pos ω 1) 2 P)
    {g₂₁ g₂₂ : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : InBasisGrade g₂₁ g₂₂ 2 2 2 2 2 f) :
    ∃ coeff : Exp2BasisIdx → ℝ,
      ∫ ω, f (pos ω) ∂P = ∑ idx : Exp2BasisIdx, coeff idx *
        ∫ ω, exp2BasisTerm g₂₁ g₂₂ idx.p idx.q idx.r₁ idx.r₂ idx.s₁ idx.s₂ (pos ω) ∂P := by
  classical
  rcases hf with ⟨sf, cf, hsf, heqf⟩
  let toIdx : (m : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → m ∈ sf → Exp2BasisIdx :=
    fun m hm ↦ ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2,
      (hsf m hm).1, (hsf m hm).2.1, (hsf m hm).2.2.2.1, (hsf m hm).2.2.2.2⟩
  let coeff : Exp2BasisIdx → ℝ := fun idx ↦
    if h : (idx.p, idx.q, idx.r₁, idx.r₂, idx.s₁, idx.s₂) ∈ sf then
      cf (idx.p, idx.q, idx.r₁, idx.r₂, idx.s₁, idx.s₂)
    else 0
  refine ⟨coeff, ?_⟩
  let term : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Ω → ℝ := fun m ω ↦ cf m *
    exp2BasisTerm g₂₁ g₂₂ m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 (pos ω)
  have hint_m : ∀ m ∈ sf, Integrable (term m) P := fun m hm ↦
    (integrable_exp2BasisTerm_of_sum_le_two hx2 hy2 g₂₁ g₂₂
      _ _ _ _ _ _ (hsf m hm).2.2.1).const_mul _
  have hsum_int : ∀ t : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), (∀ m ∈ t, Integrable (term m) P) →
      Integrable (fun ω ↦ ∑ m ∈ t, term m ω) P ∧
        ∫ ω, ∑ m ∈ t, term m ω ∂P = ∑ m ∈ t, ∫ ω, term m ω ∂P := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a t ha ih =>
      intro ht; obtain ⟨hi_t, heq_t⟩ := ih fun m hm ↦ ht m (Finset.mem_insert_of_mem hm)
      have ha_int := ht a (Finset.mem_insert_self a t)
      have hpt : ∀ ω, ∑ m ∈ insert a t, term m ω = term a ω + ∑ m ∈ t, term m ω :=
        fun ω ↦ Finset.sum_insert ha
      exact ⟨(integrable_congr (ae_of_all _ hpt)).2 (ha_int.add hi_t), by
        rw [integral_congr_ae (ae_of_all _ hpt),
          integral_add (f := term a) (g := fun ω ↦ ∑ m ∈ t, term m ω) ha_int hi_t, heq_t,
          Finset.sum_insert ha]⟩
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ heqf (pos ω)), (hsum_int sf hint_m).2]
  dsimp only [term]
  simp_rw [integral_const_mul]
  symm
  have hinj : Set.InjOn (fun x : {m // m ∈ sf} ↦ toIdx x.1 x.2)
      (sf.attach : Set {m // m ∈ sf}) := by
    intro x _ y _ hxy
    ext
    · exact congrArg Exp2BasisIdx.p hxy
    · exact congrArg Exp2BasisIdx.q hxy
    · exact congrArg Exp2BasisIdx.r₁ hxy
    · exact congrArg Exp2BasisIdx.r₂ hxy
    · exact congrArg Exp2BasisIdx.s₁ hxy
    · exact congrArg Exp2BasisIdx.s₂ hxy
  refine (Finset.sum_subset
      (Finset.subset_univ (sf.attach.image fun x ↦ toIdx x.1 x.2)) ?_).symm.trans ?_
  · intro idx _ hnot
    have hnotin : (idx.p, idx.q, idx.r₁, idx.r₂, idx.s₁, idx.s₂) ∉ sf := by
      intro hmem; apply hnot
      refine Finset.mem_image.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, ?_⟩
      cases idx; rfl
    simp [coeff, hnotin]
  · rw [Finset.sum_image hinj, ← Finset.sum_attach sf (fun m ↦ cf m *
        ∫ ω, exp2BasisTerm g₂₁ g₂₂ m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 (pos ω) ∂P)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : ((toIdx x.1 x.2).p, (toIdx x.1 x.2).q, (toIdx x.1 x.2).r₁,
        (toIdx x.1 x.2).r₂, (toIdx x.1 x.2).s₁, (toIdx x.1 x.2).s₂) ∈ sf := x.2
    simp only [coeff, dite_eq_left hx]; rfl

private lemma exp2_pointwise_noise_elim_in_basis (ΔT : ℝ) (v : ℝ≥0)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (posStar ctrlStar : EuclideanSpace ℝ (Fin 2)) :
    InBasisGrade (G 1 0) (G 1 1) 2 2 2 2 2 (fun pos ↦
      ∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0
        ∂gaussianReal 0 v ∂gaussianReal 0 v) ∧
    InBasisGrade (G 1 0) (G 1 1) 2 2 2 2 2 (fun pos ↦
      ∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1
        ∂gaussianReal 0 v ∂gaussianReal 0 v) ∧
    InBasisGrade (G 1 0) (G 1 1) 2 2 2 2 2 (fun pos ↦
      ∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0 ^ 2
        ∂gaussianReal 0 v ∂gaussianReal 0 v) ∧
    InBasisGrade (G 1 0) (G 1 1) 2 2 2 2 2 (fun pos ↦
      ∫ wv, ∫ wθ,
        exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 0 *
          exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1
        ∂gaussianReal 0 v ∂gaussianReal 0 v) ∧
    InBasisGrade (G 1 0) (G 1 1) 2 2 2 2 2 (fun pos ↦
      ∫ wv, ∫ wθ, exp2ClosedLoop ΔT G posStar ctrlStar pos (WithLp.toLp 2 ![wv, wθ]) 1 ^ 2
        ∂gaussianReal 0 v ∂gaussianReal 0 v) := by
  let g₂₁ := G 1 0
  let g₂₂ := G 1 1
  let vel : EuclideanSpace ℝ (Fin 2) → ℝ := fun pos ↦
    G 0 0 * (pos 0 - posStar 0) + G 0 1 * (pos 1 - posStar 1) + ctrlStar 0
  let θ₀ : ℝ := ctrlStar 1 - G 1 0 * posStar 0 - G 1 1 * posStar 1
  let ang : EuclideanSpace ℝ (Fin 2) → ℝ := fun pos ↦ g₂₁ * pos 0 + g₂₂ * pos 1 + θ₀
  have hang_eq : ∀ pos : EuclideanSpace ℝ (Fin 2),
      G 1 0 * (pos 0 - posStar 0) + G 1 1 * (pos 1 - posStar 1) + ctrlStar 1 = ang pos := by
    intro pos; dsimp only [ang, θ₀, g₂₁, g₂₂]; ring
  have hvel_grade : InBasisGrade g₂₁ g₂₂ 1 1 1 0 0 vel := by
    rcases inBasisGrade_add
      (inBasisGrade_add
        (inBasisGrade_smul (G 0 0) (inBasisGrade_mono (P₁ := 1) (Q₁ := 0) (D₁ := 1)
          (R₁ := 0) (S₁ := 0) le_rfl (by omega) le_rfl le_rfl le_rfl
          (inBasisGrade_coord_x g₂₁ g₂₂)))
        (inBasisGrade_smul (G 0 1) (inBasisGrade_mono (P₁ := 0) (Q₁ := 1) (D₁ := 1)
          (R₁ := 0) (S₁ := 0) (by omega) le_rfl le_rfl le_rfl le_rfl
          (inBasisGrade_coord_y g₂₁ g₂₂))))
      (inBasisGrade_const (ctrlStar 0 - G 0 0 * posStar 0 - G 0 1 * posStar 1))
      with ⟨sf, cf, hsf, heq⟩
    refine ⟨sf, cf, hsf, fun pos ↦ ?_⟩
    rw [← heq pos]; dsimp only [vel]; ring
  have hvel2_grade : InBasisGrade g₂₁ g₂₂ 2 2 2 0 0 (fun pos ↦ vel pos ^ 2 + (v : ℝ)) := by
    rcases inBasisGrade_add (inBasisGrade_mul hvel_grade hvel_grade) (inBasisGrade_const (v : ℝ))
      with ⟨sf, cf, hsf, heq⟩
    exact ⟨sf, cf, hsf, fun pos ↦ by dsimp only; rw [sq, ← heq pos]⟩
  have hx_grade := inBasisGrade_coord_x g₂₁ g₂₂
  have hy_grade := inBasisGrade_coord_y g₂₁ g₂₂
  have hcos_grade := inBasisGrade_cos_theta g₂₁ g₂₂ θ₀
  have hsin_grade := inBasisGrade_sin_theta g₂₁ g₂₂ θ₀
  have hcos2_grade : InBasisGrade g₂₁ g₂₂ 0 0 0 2 2 (fun pos ↦ Real.cos (ang pos) ^ 2) := by
    rcases inBasisGrade_mul hcos_grade hcos_grade with ⟨sf, cf, hsf, heq⟩
    exact ⟨sf, cf, hsf, fun pos ↦ by dsimp only; rw [sq, ← heq pos]⟩
  have hsin2_grade : InBasisGrade g₂₁ g₂₂ 0 0 0 2 2 (fun pos ↦ Real.sin (ang pos) ^ 2) := by
    rcases inBasisGrade_mul hsin_grade hsin_grade with ⟨sf, cf, hsf, heq⟩
    exact ⟨sf, cf, hsf, fun pos ↦ by dsimp only; rw [sq, ← heq pos]⟩
  have hx2_grade : InBasisGrade g₂₁ g₂₂ 2 0 2 0 0 (fun pos ↦ pos 0 ^ 2) := by
    rcases inBasisGrade_mul hx_grade hx_grade with ⟨sf, cf, hsf, heq⟩
    exact ⟨sf, cf, hsf, fun pos ↦ by dsimp only; rw [sq, ← heq pos]⟩
  have hy2_grade : InBasisGrade g₂₁ g₂₂ 0 2 2 0 0 (fun pos ↦ pos 1 ^ 2) := by
    rcases inBasisGrade_mul hy_grade hy_grade with ⟨sf, cf, hsf, heq⟩
    exact ⟨sf, cf, hsf, fun pos ↦ by dsimp only; rw [sq, ← heq pos]⟩
  have transfer : ∀ {F : EuclideanSpace ℝ (Fin 2) → ℝ} (G' : EuclideanSpace ℝ (Fin 2) → ℝ),
      InBasisGrade g₂₁ g₂₂ 2 2 2 2 2 G' → (∀ pos, F pos = G' pos) →
      InBasisGrade g₂₁ g₂₂ 2 2 2 2 2 F := by
    rintro F G' ⟨sf, cf, hsf, heq⟩ hFG
    exact ⟨sf, cf, hsf, fun pos ↦ (hFG pos).trans (heq pos)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine transfer _ (inBasisGrade_add
      (inBasisGrade_mono (P₁ := 1) (Q₁ := 0) (D₁ := 1) (R₁ := 0) (S₁ := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx_grade)
      (inBasisGrade_mono (P₁ := 1) (Q₁ := 1) (D₁ := 1) (R₁ := 1) (S₁ := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (inBasisGrade_smul (ΔT * Real.exp (-(v : ℝ) / 2))
          (inBasisGrade_mul hvel_grade hcos_grade)))) fun pos ↦ ?_
    rw [(exp2_noise_elim_pointwise ΔT v G posStar ctrlStar pos).1, hang_eq pos]
  · refine transfer _ (inBasisGrade_add
      (inBasisGrade_mono (P₁ := 0) (Q₁ := 1) (D₁ := 1) (R₁ := 0) (S₁ := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) hy_grade)
      (inBasisGrade_mono (P₁ := 1) (Q₁ := 1) (D₁ := 1) (R₁ := 1) (S₁ := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (inBasisGrade_smul (ΔT * Real.exp (-(v : ℝ) / 2))
          (inBasisGrade_mul hvel_grade hsin_grade)))) fun pos ↦ ?_
    rw [(exp2_noise_elim_pointwise ΔT v G posStar ctrlStar pos).2.1, hang_eq pos]
  · refine transfer _ (inBasisGrade_add (inBasisGrade_add
      (inBasisGrade_mono (P₁ := 2) (Q₁ := 0) (D₁ := 2) (R₁ := 0) (S₁ := 0)
        le_rfl (by omega) le_rfl (by omega) (by omega) hx2_grade)
      (inBasisGrade_mono (P₁ := 2) (Q₁ := 1) (D₁ := 2) (R₁ := 1) (S₁ := 1)
        le_rfl (by omega) le_rfl (by omega) (by omega)
        (inBasisGrade_smul (2 * ΔT * Real.exp (-(v : ℝ) / 2))
          (inBasisGrade_mul hx_grade (inBasisGrade_mul hvel_grade hcos_grade)))))
      (inBasisGrade_smul (ΔT ^ 2) (inBasisGrade_mul hvel2_grade
        (inBasisGrade_add (inBasisGrade_const ((1 - Real.exp (-2 * (v : ℝ))) / 2))
          (inBasisGrade_smul (Real.exp (-2 * (v : ℝ))) hcos2_grade))))) fun pos ↦ ?_
    rw [(exp2_noise_elim_pointwise ΔT v G posStar ctrlStar pos).2.2.1, hang_eq pos]
  · refine transfer _ (inBasisGrade_add (inBasisGrade_add (inBasisGrade_add
      (inBasisGrade_mono (P₁ := 1) (Q₁ := 1) (D₁ := 2) (R₁ := 0) (S₁ := 0)
        (by omega) (by omega) le_rfl (by omega) (by omega) (inBasisGrade_mul hx_grade hy_grade))
      (inBasisGrade_mono (P₁ := 2) (Q₁ := 1) (D₁ := 2) (R₁ := 1) (S₁ := 1)
        le_rfl (by omega) le_rfl (by omega) (by omega)
        (inBasisGrade_smul (ΔT * Real.exp (-(v : ℝ) / 2))
          (inBasisGrade_mul hx_grade (inBasisGrade_mul hvel_grade hsin_grade)))))
      (inBasisGrade_mono (P₁ := 1) (Q₁ := 2) (D₁ := 2) (R₁ := 1) (S₁ := 1)
        (by omega) le_rfl le_rfl (by omega) (by omega)
        (inBasisGrade_smul (ΔT * Real.exp (-(v : ℝ) / 2))
          (inBasisGrade_mul hy_grade (inBasisGrade_mul hvel_grade hcos_grade)))))
      (inBasisGrade_smul (ΔT ^ 2 * Real.exp (-2 * (v : ℝ))) (inBasisGrade_mul hvel2_grade
        (inBasisGrade_mul hcos_grade hsin_grade)))) fun pos ↦ ?_
    rw [(exp2_noise_elim_pointwise ΔT v G posStar ctrlStar pos).2.2.2.1, hang_eq pos]
  · refine transfer _ (inBasisGrade_add (inBasisGrade_add
      (inBasisGrade_mono (P₁ := 0) (Q₁ := 2) (D₁ := 2) (R₁ := 0) (S₁ := 0)
        (by omega) le_rfl le_rfl (by omega) (by omega) hy2_grade)
      (inBasisGrade_mono (P₁ := 1) (Q₁ := 2) (D₁ := 2) (R₁ := 1) (S₁ := 1)
        (by omega) le_rfl le_rfl (by omega) (by omega)
        (inBasisGrade_smul (2 * ΔT * Real.exp (-(v : ℝ) / 2))
          (inBasisGrade_mul hy_grade (inBasisGrade_mul hvel_grade hsin_grade)))))
      (inBasisGrade_smul (ΔT ^ 2) (inBasisGrade_mul hvel2_grade
        (inBasisGrade_add (inBasisGrade_const ((1 - Real.exp (-2 * (v : ℝ))) / 2))
          (inBasisGrade_smul (Real.exp (-2 * (v : ℝ))) hsin2_grade))))) fun pos ↦ ?_
    rw [(exp2_noise_elim_pointwise ΔT v G posStar ctrlStar pos).2.2.2.2, hang_eq pos]

private lemma continuous_exp2ClosedLoop (ΔT : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (posStar ctrlStar : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      exp2ClosedLoop ΔT G posStar ctrlStar z.1 (WithLp.toLp 2 ![z.2.1, z.2.2])) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      exp2ClosedLoop ΔT G posStar ctrlStar z.1 (WithLp.toLp 2 ![z.2.1, z.2.2])) =
      fun z ↦ WithLp.toLp 2 ![
        z.1 0 + ΔT * (G 0 0 * (z.1 0 - posStar 0) + G 0 1 * (z.1 1 - posStar 1) +
          ctrlStar 0 + z.2.1) * Real.cos (G 1 0 * (z.1 0 - posStar 0) +
          G 1 1 * (z.1 1 - posStar 1) + ctrlStar 1 + z.2.2),
        z.1 1 + ΔT * (G 0 0 * (z.1 0 - posStar 0) + G 0 1 * (z.1 1 - posStar 1) +
          ctrlStar 0 + z.2.1) * Real.sin (G 1 0 * (z.1 0 - posStar 0) +
          G 1 1 * (z.1 1 - posStar 1) + ctrlStar 1 + z.2.2)] := by
    ext z i
    fin_cases i <;> simp [exp2ClosedLoop_zero, exp2ClosedLoop_one]
  rw [heq]
  refine Continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma exp2_step_sq_bound (ΔT : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (posStar ctrlStar p : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    let v₀ : ℝ := ctrlStar 0 - G 0 0 * posStar 0 - G 0 1 * posStar 1
    let K : ℝ := max (|G 0 0| + |G 0 1| + |v₀| + 1) 1
    let B : ℝ := (2 + 12 * ΔT ^ 2 * K ^ 2) * (1 + p 0 ^ 2 + p 1 ^ 2) * (1 + a ^ 2)
    exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0 ^ 2 ≤ B ∧
      exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1 ^ 2 ≤ B ∧
      |exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0| ≤ B ∧
      |exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1| ≤ B ∧
      |exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0 *
        exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1| ≤ B := by
  intro v₀ K B
  have h1K : 1 ≤ K := le_max_right _ _
  have hG00 : |G 0 0| ≤ K := le_trans (by linarith [abs_nonneg (G 0 1), abs_nonneg v₀])
    (le_max_left _ _)
  have hG01 : |G 0 1| ≤ K := le_trans (by linarith [abs_nonneg (G 0 0), abs_nonneg v₀])
    (le_max_left _ _)
  have hv0 : |v₀| ≤ K := le_trans (by linarith [abs_nonneg (G 0 0), abs_nonneg (G 0 1)])
    (le_max_left _ _)
  let vel : ℝ := G 0 0 * (p 0 - posStar 0) + G 0 1 * (p 1 - posStar 1) + ctrlStar 0
  have hv_eq : vel = G 0 0 * p 0 + G 0 1 * p 1 + v₀ := by dsimp only [vel, v₀]; ring
  let P : ℝ := 1 + p 0 ^ 2 + p 1 ^ 2
  let A : ℝ := 1 + a ^ 2
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hA1 : 1 ≤ A := by dsimp only [A]; nlinarith [sq_nonneg a]
  have h1 : |vel| ≤ K * (1 + |p 0| + |p 1|) := by
    rw [hv_eq]
    calc |G 0 0 * p 0 + G 0 1 * p 1 + v₀| ≤ |G 0 0| * |p 0| + |G 0 1| * |p 1| + |v₀| := by
          linarith [abs_add_le (G 0 0 * p 0 + G 0 1 * p 1) v₀,
            abs_add_le (G 0 0 * p 0) (G 0 1 * p 1), abs_mul (G 0 0) (p 0), abs_mul (G 0 1) (p 1)]
      _ ≤ K * (1 + |p 0| + |p 1|) := by nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  have h2 : vel ^ 2 ≤ 3 * K ^ 2 * P := by
    have hsq : (1 + |p 0| + |p 1|) ^ 2 ≤ 3 * P := by
      dsimp only [P]; nlinarith [sq_abs (p 0), sq_abs (p 1), sq_nonneg (|p 0| - 1),
        sq_nonneg (|p 1| - 1), sq_nonneg (|p 0| - |p 1|)]
    calc vel ^ 2 = |vel| ^ 2 := (sq_abs _).symm
      _ ≤ (K * (1 + |p 0| + |p 1|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 3 * K ^ 2 * P := by nlinarith [sq_nonneg K]
  have hvel_a : (vel + a) ^ 2 ≤ 6 * K ^ 2 * P * A := by
    have h1KP : 1 ≤ K ^ 2 * P := by nlinarith [sq_nonneg K]
    have ha2 : a ^ 2 ≤ A := by dsimp only [A]; linarith
    nlinarith [sq_nonneg (vel - a), sq_nonneg a]
  have hB_eq : B = (2 + 12 * ΔT ^ 2 * K ^ 2) * P * A := rfl
  have hcoord : ∀ x t : ℝ, x ^ 2 ≤ P → t ^ 2 ≤ 1 → (x + ΔT * (vel + a) * t) ^ 2 ≤ B := by
    intro x t hx ht
    have hinc : (ΔT * (vel + a) * t) ^ 2 ≤ ΔT ^ 2 * (vel + a) ^ 2 := by
      rw [show (ΔT * (vel + a) * t) ^ 2 = (ΔT ^ 2 * (vel + a) ^ 2) * t ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) ht
    have hsq2 : (x + ΔT * (vel + a) * t) ^ 2 ≤ 2 * (x ^ 2 + (ΔT * (vel + a) * t) ^ 2) := by
      linarith [sq_nonneg (x - ΔT * (vel + a) * t)]
    have hinc2 : ΔT ^ 2 * (vel + a) ^ 2 ≤ 6 * (ΔT ^ 2 * K ^ 2) * P * A := by
      calc ΔT ^ 2 * (vel + a) ^ 2 ≤ ΔT ^ 2 * (6 * K ^ 2 * P * A) :=
            mul_le_mul_of_nonneg_left hvel_a (sq_nonneg ΔT)
        _ = 6 * (ΔT ^ 2 * K ^ 2) * P * A := by ring
    have hPA : 2 * P ≤ 2 * P * A := by
      calc 2 * P = (2 * P) * 1 := (mul_one _).symm
        _ ≤ (2 * P) * A := mul_le_mul_of_nonneg_left hA1 (by linarith)
    rw [hB_eq]
    calc (x + ΔT * (vel + a) * t) ^ 2
        ≤ 2 * (x ^ 2 + (ΔT * (vel + a) * t) ^ 2) := hsq2
      _ ≤ 2 * (P + 6 * (ΔT ^ 2 * K ^ 2) * P * A) := by linarith
      _ = 2 * P + 12 * (ΔT ^ 2 * K ^ 2) * P * A := by ring
      _ ≤ 2 * P * A + 12 * (ΔT ^ 2 * K ^ 2) * P * A := by linarith
      _ = (2 + 12 * ΔT ^ 2 * K ^ 2) * P * A := by ring
  let ang_p := G 1 0 * (p 0 - posStar 0) + G 1 1 * (p 1 - posStar 1) + ctrlStar 1 + b
  have h0_sq : exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0 ^ 2 ≤ B := by
    simp only [exp2ClosedLoop_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hcoord (p 0) (Real.cos ang_p) (by dsimp only [P]; linarith [sq_nonneg (p 1)])
      (Real.cos_sq_le_one _)
  have h1_sq : exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1 ^ 2 ≤ B := by
    simp only [exp2ClosedLoop_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hcoord (p 1) (Real.sin ang_p) (by dsimp only [P]; linarith [sq_nonneg (p 0)])
      (Real.sin_sq_le_one _)
  have hB1 : 1 ≤ B := by
    rw [hB_eq]
    have hDK : 0 ≤ ΔT ^ 2 * K ^ 2 := by positivity
    have hPA1 : 1 ≤ P * A := one_le_mul_of_one_le_of_one_le hP1 hA1
    linarith [mul_nonneg (show 0 ≤ 12 * ΔT ^ 2 * K ^ 2 by linarith)
      (mul_nonneg (show 0 ≤ P by linarith) (show 0 ≤ A by linarith))]
  have habs_of_sq : ∀ z : ℝ, z ^ 2 ≤ B → |z| ≤ B := fun z hz ↦ by
    have h := sq_nonneg (|z| - 1); rw [sub_sq, sq_abs] at h; linarith
  refine ⟨h0_sq, h1_sq, habs_of_sq _ h0_sq, habs_of_sq _ h1_sq, ?_⟩
  rw [abs_mul]
  let z0 := exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0
  let z1 := exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1
  have hamgm : 2 * (|z0| * |z1|) ≤ z0 ^ 2 + z1 ^ 2 := by
    have h := sq_nonneg (|z0| - |z1|); rw [sub_sq, sq_abs, sq_abs] at h; linarith
  change |z0| * |z1| ≤ B
  linarith

/-- Fubini elimination of independent Gaussian disturbances `(w_v, w_θ)` inside expectations
of order-1 and order-2 next-step state coordinates (`section/7exp/exp2.tex:25`). -/
theorem exp2_integral_noise_elim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ΔT : ℝ) (v : ℝ≥0)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (posStar ctrlStar : EuclideanSpace ℝ (Fin 2))
    {pos : Ω → EuclideanSpace ℝ (Fin 2)} {wv wθ : Ω → ℝ}
    (hx2 : MemLp (fun ω ↦ pos ω 0) 2 P) (hy2 : MemLp (fun ω ↦ pos ω 1) 2 P)
    (hpos_m : AEMeasurable pos P)
    (hwv : HasLaw wv (gaussianReal 0 v) P) (hwθ : HasLaw wθ (gaussianReal 0 v) P)
    (hind_pos : IndepFun pos (fun ω ↦ (wv ω, wθ ω)) P)
    (hind_w : IndepFun wv wθ P) :
    let next : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv ω, wθ ω])
    (∫ ω, next ω 0 ∂P = ∫ ω, (∫ wv', ∫ wθ',
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv', wθ']) 0
      ∂gaussianReal 0 v ∂gaussianReal 0 v) ∂P) ∧
    (∫ ω, next ω 1 ∂P = ∫ ω, (∫ wv', ∫ wθ',
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv', wθ']) 1
      ∂gaussianReal 0 v ∂gaussianReal 0 v) ∂P) ∧
    (∫ ω, next ω 0 ^ 2 ∂P = ∫ ω, (∫ wv', ∫ wθ',
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv', wθ']) 0 ^ 2
      ∂gaussianReal 0 v ∂gaussianReal 0 v) ∂P) ∧
    (∫ ω, next ω 0 * next ω 1 ∂P = ∫ ω, (∫ wv', ∫ wθ',
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv', wθ']) 0 *
        exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv', wθ']) 1
      ∂gaussianReal 0 v ∂gaussianReal 0 v) ∂P) ∧
    (∫ ω, next ω 1 ^ 2 ∂P = ∫ ω, (∫ wv', ∫ wθ',
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv', wθ']) 1 ^ 2
      ∂gaussianReal 0 v ∂gaussianReal 0 v) ∂P) := by
  intro next
  have hw_pair_law : HasLaw (fun ω ↦ (wv ω, wθ ω))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hwv hwθ).mp hind_w
  have hjoint_law : HasLaw (fun ω ↦ (pos ω, (wv ω, wθ ω)))
      ((P.map pos).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hpos_m) hw_pair_law).mp hind_pos
  have hpos_law : HasLaw pos (P.map pos) P := hasLaw_map hpos_m
  have hx2_map : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) 2 (P.map pos) :=
    (memLp_map_measure_iff
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).aestronglyMeasurable hpos_m).2 hx2
  have hy2_map : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) 2 (P.map pos) :=
    (memLp_map_measure_iff
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).aestronglyMeasurable hpos_m).2 hy2
  have hf_dom : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 + p 0 ^ 2 + p 1 ^ 2)
      (P.map pos) := by
    have hxx : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2) (P.map pos) := by
      simpa using hx2_map.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hyy : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 ^ 2) (P.map pos) := by
      simpa using hy2_map.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    exact ((integrable_const (1 : ℝ)).add hxx).add hyy
  have hg_dom : Integrable (fun ab : ℝ × ℝ ↦ (1 + ab.1 ^ 2) * (1 : ℝ))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    have hsq : Integrable (fun a : ℝ ↦ a ^ 2) (gaussianReal 0 v) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
    exact ((integrable_const (1 : ℝ)).add hsq).mul_prod (integrable_const (1 : ℝ))
  have hprod_dom : ∀ C : ℝ, Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
        C * ((1 + z.1 0 ^ 2 + z.1 1 ^ 2) * ((1 + z.2.1 ^ 2) * 1)))
      ((P.map pos).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) :=
    fun C ↦ (hf_dom.mul_prod hg_dom).const_mul C
  let v₀ : ℝ := ctrlStar 0 - G 0 0 * posStar 0 - G 0 1 * posStar 1
  let K : ℝ := max (|G 0 0| + |G 0 1| + |v₀| + 1) 1
  have hfubini : ∀ Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ,
      Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ Φ z.1 z.2.1 z.2.2) →
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
        |Φ p a b| ≤ (2 + 12 * ΔT ^ 2 * K ^ 2) * (1 + p 0 ^ 2 + p 1 ^ 2) * (1 + a ^ 2)) →
      ∫ ω, Φ (pos ω) (wv ω) (wθ ω) ∂P =
        ∫ p, (∫ a, ∫ b, Φ p a b ∂gaussianReal 0 v ∂gaussianReal 0 v) ∂(P.map pos) := by
    intro Φ hcont hbound
    have hint_joint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ Φ z.1 z.2.1 z.2.2)
        ((P.map pos).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) := by
      refine (hprod_dom (2 + 12 * ΔT ^ 2 * K ^ 2)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, mul_one, ← mul_assoc]; exact hbound z.1 z.2.1 z.2.2
    have hcomp : ∫ ω, Φ (pos ω) (wv ω) (wθ ω) ∂P = ∫ z, Φ z.1 z.2.1 z.2.2
        ∂((P.map pos).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) := by
      simpa [Function.comp_def] using hjoint_law.integral_comp hcont.aestronglyMeasurable
    rw [hcomp, integral_prod _ hint_joint]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hcont_p : Continuous (fun ab : ℝ × ℝ ↦ Φ p ab.1 ab.2) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hint_inner : Integrable (fun ab : ℝ × ℝ ↦ Φ p ab.1 ab.2)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
      refine (hg_dom.const_mul ((2 + 12 * ΔT ^ 2 * K ^ 2) * (1 + p 0 ^ 2 + p 1 ^ 2))).mono'
        hcont_p.aestronglyMeasurable (ae_of_all _ fun ab ↦ ?_)
      rw [Real.norm_eq_abs, mul_one]; exact hbound p ab.1 ab.2
    exact integral_prod (fun ab : ℝ × ℝ ↦ Φ p ab.1 ab.2) hint_inner
  have hcont_step := continuous_exp2ClosedLoop ΔT G posStar ctrlStar
  obtain ⟨g1, g2, g3, g4, g5⟩ := exp2_pointwise_noise_elim_in_basis ΔT v G posStar ctrlStar
  have hcont_of_grade : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ},
      InBasisGrade (G 1 0) (G 1 1) 2 2 2 2 2 f → Continuous f := by
    rintro f ⟨sf, cf, _, heq⟩; rw [funext heq]
    refine Finset.induction_on sf (by simpa using continuous_const) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    refine Continuous.add (Continuous.mul continuous_const ?_) ih
    unfold exp2BasisTerm; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfubini (fun p a b ↦ exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0)
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hcont_step)
      (fun p a b ↦ (exp2_step_sq_bound ΔT G posStar ctrlStar p a b).2.2.1)]
    exact (hpos_law.integral_comp (hcont_of_grade g1).aestronglyMeasurable).symm
  · rw [hfubini (fun p a b ↦ exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1)
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hcont_step)
      (fun p a b ↦ (exp2_step_sq_bound ΔT G posStar ctrlStar p a b).2.2.2.1)]
    exact (hpos_law.integral_comp (hcont_of_grade g2).aestronglyMeasurable).symm
  · rw [hfubini (fun p a b ↦ exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0 ^ 2)
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hcont_step).pow 2)
      (fun p a b ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (exp2_step_sq_bound ΔT G posStar ctrlStar p a b).1)]
    exact (hpos_law.integral_comp (hcont_of_grade g3).aestronglyMeasurable).symm
  · rw [hfubini (fun p a b ↦
        exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 0 *
          exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1)
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hcont_step).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hcont_step))
      (fun p a b ↦ (exp2_step_sq_bound ΔT G posStar ctrlStar p a b).2.2.2.2)]
    exact (hpos_law.integral_comp (hcont_of_grade g4).aestronglyMeasurable).symm
  · rw [hfubini (fun p a b ↦ exp2ClosedLoop ΔT G posStar ctrlStar p (WithLp.toLp 2 ![a, b]) 1 ^ 2)
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hcont_step).pow 2)
      (fun p a b ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact (exp2_step_sq_bound ΔT G posStar ctrlStar p a b).2.1)]
    exact (hpos_law.integral_comp (hcont_of_grade g5).aestronglyMeasurable).symm

/-- **Bounded Basis Expansion Theorem (`section/7exp/exp2.tex:24-28`)**:
After substituting `\eqref{eq:exp2_contr}` and integrating out the independent Gaussian noises
`w_v(k), w_θ(k) ~ N(0, v)`, all five order-1 and order-2 next-step state moments
`𝔼[x(k+1)]`, `𝔼[y(k+1)]`, `𝔼[x(k+1)²]`, `𝔼[x(k+1) y(k+1)]`, `𝔼[y(k+1)²]` are exact finite
linear combinations of the `324` bounded monomial–trigonometric basis expectations
`𝔼[exp2BasisTerm g₂₁ g₂₂ p q r₁ r₂ s₁ s₂ (x(k), y(k))]` with `p ≤ 2, q ≤ 2, r₁ + r₂ ≤ 2,
s₁ + s₂ ≤ 2`. -/
theorem exp2_moments_in_bounded_basis {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ΔT : ℝ) (v : ℝ≥0)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (posStar ctrlStar : EuclideanSpace ℝ (Fin 2))
    {pos : Ω → EuclideanSpace ℝ (Fin 2)} {wv wθ : Ω → ℝ}
    (hx2 : MemLp (fun ω ↦ pos ω 0) 2 P) (hy2 : MemLp (fun ω ↦ pos ω 1) 2 P)
    (hpos_m : AEMeasurable pos P)
    (hwv : HasLaw wv (gaussianReal 0 v) P) (hwθ : HasLaw wθ (gaussianReal 0 v) P)
    (hind_pos : IndepFun pos (fun ω ↦ (wv ω, wθ ω)) P)
    (hind_w : IndepFun wv wθ P) :
    let next : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      exp2ClosedLoop ΔT G posStar ctrlStar (pos ω) (WithLp.toLp 2 ![wv ω, wθ ω])
    ∃ c_x c_y c_xx c_xy c_yy : Exp2BasisIdx → ℝ,
      (∫ ω, next ω 0 ∂P = ∑ idx : Exp2BasisIdx, c_x idx *
        ∫ ω, exp2BasisTerm (G 1 0) (G 1 1) idx.p idx.q idx.r₁ idx.r₂ idx.s₁ idx.s₂ (pos ω) ∂P) ∧
      (∫ ω, next ω 1 ∂P = ∑ idx : Exp2BasisIdx, c_y idx *
        ∫ ω, exp2BasisTerm (G 1 0) (G 1 1) idx.p idx.q idx.r₁ idx.r₂ idx.s₁ idx.s₂ (pos ω) ∂P) ∧
      (∫ ω, next ω 0 ^ 2 ∂P = ∑ idx : Exp2BasisIdx, c_xx idx *
        ∫ ω, exp2BasisTerm (G 1 0) (G 1 1) idx.p idx.q idx.r₁ idx.r₂ idx.s₁ idx.s₂ (pos ω) ∂P) ∧
      (∫ ω, next ω 0 * next ω 1 ∂P = ∑ idx : Exp2BasisIdx, c_xy idx *
        ∫ ω, exp2BasisTerm (G 1 0) (G 1 1) idx.p idx.q idx.r₁ idx.r₂ idx.s₁ idx.s₂ (pos ω) ∂P) ∧
      (∫ ω, next ω 1 ^ 2 ∂P = ∑ idx : Exp2BasisIdx, c_yy idx *
        ∫ ω, exp2BasisTerm (G 1 0) (G 1 1) idx.p idx.q idx.r₁ idx.r₂ idx.s₁ idx.s₂ (pos ω) ∂P) := by
  obtain ⟨he1, he2, he3, he4, he5⟩ := exp2_integral_noise_elim ΔT v G posStar ctrlStar
    hx2 hy2 hpos_m hwv hwθ hind_pos hind_w
  obtain ⟨g1, g2, g3, g4, g5⟩ := exp2_pointwise_noise_elim_in_basis ΔT v G posStar ctrlStar
  obtain ⟨cx, hcx⟩ := inBasisGrade_integral_eq hx2 hy2 g1
  obtain ⟨cy, hcy⟩ := inBasisGrade_integral_eq hx2 hy2 g2
  obtain ⟨cxx, hcxx⟩ := inBasisGrade_integral_eq hx2 hy2 g3
  obtain ⟨cxy, hcxy⟩ := inBasisGrade_integral_eq hx2 hy2 g4
  obtain ⟨cyy, hcyy⟩ := inBasisGrade_integral_eq hx2 hy2 g5
  exact ⟨cx, cy, cxx, cxy, cyy, he1.trans hcx, he2.trans hcy, he3.trans hcxx,
    he4.trans hcxy, he5.trans hcyy⟩

end Papers.arxiv_2303_01628
