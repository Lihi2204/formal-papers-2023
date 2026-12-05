module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Initial Profiles and Periodic Learning Signals for NNLIF Numerical Benchmarks

Analytical initial profiles, heterogeneous synaptic input signals, time-periodic switching laws,
and discrimination indicators from Section 5 of Pei Zhang, Yanli Wang, and Zhennan Zhou,
*A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
networks with learning rules* (`arXiv:2305.00275v1`), proved under standard Lean axioms:

- Truncated normalized Gaussian profile `normalizedGaussian` and its interval normalization
  identity, together with the weight-localized initial profiles `learningInitProfile` and
  `oscillatingInitProfile`.
- Heterogeneous input signals `inputSignalOne` and `inputSignalTwo` centered at `w = -1 / 2`,
  including strict positivity and exact odd-symmetry `L²` orthogonality of their centered parts
  `(inputSignalOne w - 2)` and `(inputSignalTwo w - 2)` on all intervals `[-1 / 2 - R, -1 / 2 + R]`
  (in particular `[-1, 0]`) and across `ℝ`.
- Time-periodic learning weights `periodicWeightA`, `periodicWeightB`, the switching input
  `periodicLearningInput`, periodicity, endpoint evaluations at `t = 0` and `t = D / 2`, the
  one-period time-averaging law `(I₁ + I₂) / 2`, and the testing discrimination indicator
  `discriminationIndicator`.

## Main declarations

- `Papers.arxiv_2305_00275.normalizedGaussian`,
  `Papers.arxiv_2305_00275.integral_normalizedGaussian_eq_one`,
  `Papers.arxiv_2305_00275.learningInitProfile`,
  `Papers.arxiv_2305_00275.oscillatingInitProfile`.
- `Papers.arxiv_2305_00275.inputSignalOne`, `Papers.arxiv_2305_00275.inputSignalTwo`,
  `Papers.arxiv_2305_00275.inputSignalOne_symm`,
  `Papers.arxiv_2305_00275.inputSignalTwo_antisymm`,
  `Papers.arxiv_2305_00275.integrable_centered_inputSignal_mul`,
  `Papers.arxiv_2305_00275.integral_centered_inputSignal_mul_symm`,
  `Papers.arxiv_2305_00275.integral_centered_inputSignal_mul_active`,
  `Papers.arxiv_2305_00275.integral_centered_inputSignal_mul_univ`.
- `Papers.arxiv_2305_00275.periodicWeightA`, `Papers.arxiv_2305_00275.periodicWeightB`,
  `Papers.arxiv_2305_00275.periodicLearningInput`,
  `Papers.arxiv_2305_00275.periodicLearningInput_periodic`,
  `Papers.arxiv_2305_00275.integral_periodicLearningInput_eq_average`,
  `Papers.arxiv_2305_00275.discriminationIndicator`.

## Source correspondence

- `numerical_test.tex`:
  - Eqs. (5.1)–(5.2) (`numerical_test.tex:15, 19`): `normalizedGaussian`,
    `normalizedGaussian_nonneg`, `normalizedGaussian_pos`, `continuous_normalizedGaussian`,
    `integral_normalizedGaussian_eq_one`.
  - Eq. (5.3) (`numerical_test.tex:58`): `learningInitProfile`, `learningInitProfile_of_mem_Ioo`,
    `learningInitProfile_of_not_mem_Ioo`, `learningInitProfile_nonneg`,
    `learningInitProfile_apply_zero`, `learningInitProfile_apply_neg_one`.
  - Eq. (5.10) (`numerical_test.tex:295–297`): `inputSignalOne`, `inputSignalTwo`,
    `two_lt_inputSignalOne`, `inputSignalOne_pos`, `inputSignalTwo_apply_neg_half`,
    `inputSignalTwo_pos`, `inputSignalOne_symm`, `inputSignalTwo_antisymm`,
    `integrable_centered_inputSignal_mul`, `integral_centered_inputSignal_mul_symm`,
    `integral_centered_inputSignal_mul_active`, `integral_centered_inputSignal_mul_univ`.
  - Eqs. (5.11)–(5.12) (`\label{input}`, `numerical_test.tex:301–311`):
    `periodicWeightA`, `periodicWeightB`, `periodicLearningInput`,
    `periodicWeightA_add_periodicWeightB`, `periodicWeightA_nonneg`, `periodicWeightA_le_one`,
    `periodicWeightB_nonneg`, `periodicWeightB_le_one`, `periodicLearningInput_periodic`,
    `periodicLearningInput_at_zero`, `periodicLearningInput_at_half_period`,
    `integral_periodicLearningInput_eq_average`.
  - Eq. (5.13) (`numerical_test.tex:315`): `oscillatingInitProfile`,
    `oscillatingInitProfile_of_mem`, `oscillatingInitProfile_of_not_mem`,
    `oscillatingInitProfile_nonneg`, `oscillatingInitProfile_le_one`.
  - Eq. (5.14) (`\label{judge_tool}`, `numerical_test.tex:433`): `discriminationIndicator`,
    `discriminationIndicator_nonneg`, `discriminationIndicator_symm`,
    `discriminationIndicator_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set

/-! ### Truncated Normalized Gaussian and Initial Profiles -/

/-- Normalized Gaussian initial density profile
`p_G(v) = (1 / (sqrt(2 * π) * σ₀ * M₀)) * exp(-((v - v₀)^2) / (2 * σ₀^2))`. -/
def normalizedGaussian (v₀ σ₀ M₀ v : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ₀ * M₀)) * Real.exp (-((v - v₀) ^ 2) / (2 * σ₀ ^ 2))

/-- Definitional unfolding of `normalizedGaussian`. -/
lemma normalizedGaussian_def (v₀ σ₀ M₀ v : ℝ) :
    normalizedGaussian v₀ σ₀ M₀ v =
      (1 / (Real.sqrt (2 * Real.pi) * σ₀ * M₀)) * Real.exp (-((v - v₀) ^ 2) / (2 * σ₀ ^ 2)) := by
  rfl

/-- Nonnegativity of `normalizedGaussian` for `σ₀ ≥ 0` and `M₀ ≥ 0`. -/
lemma normalizedGaussian_nonneg {v₀ σ₀ M₀ v : ℝ} (hσ : 0 ≤ σ₀) (hM : 0 ≤ M₀) :
    0 ≤ normalizedGaussian v₀ σ₀ M₀ v := by
  rw [normalizedGaussian_def]
  have hsqrt : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (mul_nonneg hsqrt hσ) hM)) (Real.exp_pos _).le

/-- Strict positivity of `normalizedGaussian` for `σ₀ > 0` and `M₀ > 0`. -/
lemma normalizedGaussian_pos {v₀ σ₀ M₀ v : ℝ} (hσ : 0 < σ₀) (hM : 0 < M₀) :
    0 < normalizedGaussian v₀ σ₀ M₀ v := by
  rw [normalizedGaussian_def]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (one_div_pos.mpr (mul_pos (mul_pos hsqrt hσ) hM)) (Real.exp_pos _)

/-- Continuity of `normalizedGaussian` in the membrane potential `v`. -/
lemma continuous_normalizedGaussian (v₀ σ₀ M₀ : ℝ) :
    Continuous (normalizedGaussian v₀ σ₀ M₀) := by
  unfold normalizedGaussian
  fun_prop

/-- Normalization identity `∫ v in V_min..V_F, normalizedGaussian v₀ σ₀ M₀ v = 1` when
`V_min < V_F`, `σ₀ > 0`, and `M₀` is the integral of the unnormalized Gaussian on
`[V_min, V_F]`. -/
theorem integral_normalizedGaussian_eq_one {V_min V_F v₀ σ₀ : ℝ}
    (hV : V_min < V_F) (hσ : 0 < σ₀) :
    let M₀ : ℝ := ∫ v in V_min..V_F, normalizedGaussian v₀ σ₀ 1 v
    0 < M₀ ∧ ∫ v in V_min..V_F, normalizedGaussian v₀ σ₀ M₀ v = 1 := by
  intro M₀
  have hM₀ : 0 < M₀ := by
    refine intervalIntegral.integral_pos hV
      (continuous_normalizedGaussian v₀ σ₀ 1).continuousOn
      (fun _ _ ↦ (normalizedGaussian_pos hσ zero_lt_one).le)
      ⟨V_F, right_mem_Icc.mpr hV.le, normalizedGaussian_pos hσ zero_lt_one⟩
  refine ⟨hM₀, ?_⟩
  have h_eq : (fun v ↦ normalizedGaussian v₀ σ₀ M₀ v) =
      fun v ↦ M₀⁻¹ * normalizedGaussian v₀ σ₀ 1 v := by
    ext v
    simp only [normalizedGaussian_def, mul_one]
    field_simp [hM₀.ne']
  rw [h_eq, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hM₀.ne'

/-- Initial profile `p_init(v, w)` for the NNLIF model with learning rules:
`normalizedGaussian v₀ σ₀ 1 v * sin^2(π * w)` on `-1 < w < 0`, and `0` otherwise. -/
def learningInitProfile (v₀ σ₀ v w : ℝ) : ℝ :=
  if -1 < w ∧ w < 0 then
    normalizedGaussian v₀ σ₀ 1 v * Real.sin (Real.pi * w) ^ 2
  else 0

/-- Definitional unfolding of `learningInitProfile`. -/
lemma learningInitProfile_def (v₀ σ₀ v w : ℝ) :
    learningInitProfile v₀ σ₀ v w =
      if -1 < w ∧ w < 0 then
        normalizedGaussian v₀ σ₀ 1 v * Real.sin (Real.pi * w) ^ 2
      else 0 := by
  rfl

/-- Evaluation of `learningInitProfile` inside the active weight strip `-1 < w < 0`. -/
lemma learningInitProfile_of_mem_Ioo {v₀ σ₀ v w : ℝ} (hw : -1 < w ∧ w < 0) :
    learningInitProfile v₀ σ₀ v w =
      normalizedGaussian v₀ σ₀ 1 v * Real.sin (Real.pi * w) ^ 2 := by
  simp [learningInitProfile_def, hw]

/-- Vanishing of `learningInitProfile` outside the active weight strip `-1 < w < 0`. -/
lemma learningInitProfile_of_not_mem_Ioo {v₀ σ₀ v w : ℝ} (hw : ¬(-1 < w ∧ w < 0)) :
    learningInitProfile v₀ σ₀ v w = 0 := by
  simp [learningInitProfile_def, hw]

/-- Nonnegativity of `learningInitProfile` for `σ₀ ≥ 0`. -/
lemma learningInitProfile_nonneg {v₀ σ₀ v w : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ learningInitProfile v₀ σ₀ v w := by
  rw [learningInitProfile_def]
  split_ifs
  · exact mul_nonneg (normalizedGaussian_nonneg hσ zero_le_one) (sq_nonneg _)
  · exact le_rfl

/-- Vanishing of `learningInitProfile` at `w = 0`. -/
@[simp]
lemma learningInitProfile_apply_zero (v₀ σ₀ v : ℝ) :
    learningInitProfile v₀ σ₀ v 0 = 0 := by
  exact learningInitProfile_of_not_mem_Ioo (by norm_num)

/-- Vanishing of `learningInitProfile` at `w = -1`. -/
@[simp]
lemma learningInitProfile_apply_neg_one (v₀ σ₀ v : ℝ) :
    learningInitProfile v₀ σ₀ v (-1) = 0 := by
  exact learningInitProfile_of_not_mem_Ioo (by norm_num)

/-- Oscillating initial profile `p_init(v, w) = sin^2(π * v) * sin^2(π * w)` on
`(-1, 1) × (-1, 0)` and `0` otherwise. -/
def oscillatingInitProfile (v w : ℝ) : ℝ :=
  if (-1 < w ∧ w < 0) ∧ (-1 < v ∧ v < 1) then
    Real.sin (Real.pi * v) ^ 2 * Real.sin (Real.pi * w) ^ 2
  else 0

/-- Definitional unfolding of `oscillatingInitProfile`. -/
lemma oscillatingInitProfile_def (v w : ℝ) :
    oscillatingInitProfile v w =
      if (-1 < w ∧ w < 0) ∧ (-1 < v ∧ v < 1) then
        Real.sin (Real.pi * v) ^ 2 * Real.sin (Real.pi * w) ^ 2
      else 0 := by
  rfl

/-- Evaluation of `oscillatingInitProfile` on its open support rectangle. -/
lemma oscillatingInitProfile_of_mem {v w : ℝ} (hw : -1 < w ∧ w < 0) (hv : -1 < v ∧ v < 1) :
    oscillatingInitProfile v w = Real.sin (Real.pi * v) ^ 2 * Real.sin (Real.pi * w) ^ 2 := by
  simp [oscillatingInitProfile_def, hw, hv]

/-- Vanishing of `oscillatingInitProfile` outside its support rectangle. -/
lemma oscillatingInitProfile_of_not_mem {v w : ℝ}
    (h : ¬((-1 < w ∧ w < 0) ∧ (-1 < v ∧ v < 1))) :
    oscillatingInitProfile v w = 0 := by
  simp [oscillatingInitProfile_def, h]

/-- Nonnegativity of `oscillatingInitProfile`. -/
lemma oscillatingInitProfile_nonneg (v w : ℝ) : 0 ≤ oscillatingInitProfile v w := by
  rw [oscillatingInitProfile_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Upper bound `oscillatingInitProfile v w ≤ 1`. -/
lemma oscillatingInitProfile_le_one (v w : ℝ) : oscillatingInitProfile v w ≤ 1 := by
  rw [oscillatingInitProfile_def]
  split_ifs
  · have hv : Real.sin (Real.pi * v) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hw : Real.sin (Real.pi * w) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    nlinarith [sq_nonneg (Real.sin (Real.pi * v)), sq_nonneg (Real.sin (Real.pi * w))]
  · norm_num

/-! ### Heterogeneous Input Signals and Symmetry Orthogonality -/

/-- First heterogeneous testing/learning input signal
`I₁(w) = π^(-1/4) * exp(-(10 * w + 5)^2 / 2) + 2`. -/
def inputSignalOne (w : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-((10 * w + 5) ^ 2) / 2) + 2

/-- Definitional unfolding of `inputSignalOne`. -/
lemma inputSignalOne_def (w : ℝ) :
    inputSignalOne w = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-((10 * w + 5) ^ 2) / 2) + 2 := by
  rfl

/-- Strict lower bound `2 < inputSignalOne w`. -/
lemma two_lt_inputSignalOne (w : ℝ) : 2 < inputSignalOne w := by
  rw [inputSignalOne_def]
  have hr : 0 < Real.pi ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
  linarith [mul_pos hr (Real.exp_pos (-((10 * w + 5) ^ 2) / 2))]

/-- Strict positivity of `inputSignalOne`. -/
lemma inputSignalOne_pos (w : ℝ) : 0 < inputSignalOne w := by
  exact lt_trans zero_lt_two (two_lt_inputSignalOne w)

/-- Even reflection symmetry of `inputSignalOne` across `w = -1 / 2` (`w ↦ -1 - w`). -/
theorem inputSignalOne_symm (w : ℝ) : inputSignalOne (-1 - w) = inputSignalOne w := by
  simp only [inputSignalOne_def]
  have hsq : (10 * (-1 - w) + 5) ^ 2 = (10 * w + 5) ^ 2 := by ring
  rw [hsq]

/-- Second heterogeneous testing/learning input signal
`I₂(w) = π^(-1/4) * √2 * (10 * w + 5) * exp(-(10 * w + 5)^2 / 2) + 2`. -/
def inputSignalTwo (w : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 * (10 * w + 5) *
    Real.exp (-((10 * w + 5) ^ 2) / 2) + 2

/-- Definitional unfolding of `inputSignalTwo`. -/
lemma inputSignalTwo_def (w : ℝ) :
    inputSignalTwo w =
      Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 * (10 * w + 5) *
        Real.exp (-((10 * w + 5) ^ 2) / 2) + 2 := by
  rfl

/-- Evaluation of `inputSignalTwo` at the symmetry center `w = -2⁻¹`. -/
@[simp]
lemma inputSignalTwo_apply_neg_half : inputSignalTwo (-2⁻¹) = 2 := by
  rw [inputSignalTwo_def]
  norm_num

private lemma abs_mul_exp_neg_half_sq_le_one (x : ℝ) :
    |x| * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
  have hx_bound : |x| ≤ 1 + x ^ 2 / 2 := by
    have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs x]
  have hexp_ge : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  have hle : |x| ≤ Real.exp (x ^ 2 / 2) := hx_bound.trans hexp_ge
  have hneg : -(x ^ 2) / 2 = -(x ^ 2 / 2) := by ring
  rw [hneg, Real.exp_neg]
  calc
    |x| * (Real.exp (x ^ 2 / 2))⁻¹ ≤ Real.exp (x ^ 2 / 2) * (Real.exp (x ^ 2 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

/-- Strict positivity of `inputSignalTwo`. -/
lemma inputSignalTwo_pos (w : ℝ) : 0 < inputSignalTwo w := by
  rw [inputSignalTwo_def]
  set x : ℝ := 10 * w + 5
  have hx_exp : |x| * Real.exp (-(x ^ 2) / 2) ≤ 1 := abs_mul_exp_neg_half_sq_le_one x
  have hpi_le : Real.pi ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have hpi_pos : 0 < Real.pi ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have habs :
      |Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 * x * Real.exp (-(x ^ 2) / 2)| < 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpi_pos, abs_of_pos hsqrt_pos,
      abs_of_pos (Real.exp_pos _)]
    calc
      Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 * |x| * Real.exp (-(x ^ 2) / 2)
          = (Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2) * (|x| * Real.exp (-(x ^ 2) / 2)) := by
            ring
      _ ≤ (Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2) * 1 :=
          mul_le_mul_of_nonneg_left hx_exp (mul_pos hpi_pos hsqrt_pos).le
      _ = Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 := mul_one _
      _ ≤ 1 * Real.sqrt 2 := mul_le_mul_of_nonneg_right hpi_le hsqrt_pos.le
      _ = Real.sqrt 2 := one_mul _
      _ < 2 := hsqrt_lt
  linarith [(abs_lt.mp habs).1]

/-- Odd reflection antisymmetry of `inputSignalTwo w - 2` across `w = -1 / 2` (`w ↦ -1 - w`). -/
theorem inputSignalTwo_antisymm (w : ℝ) :
    inputSignalTwo (-1 - w) - 2 = -(inputSignalTwo w - 2) := by
  simp only [inputSignalTwo_def]
  have hlin : 10 * (-1 - w) + 5 = -(10 * w + 5) := by ring
  rw [hlin, neg_sq]
  ring

private lemma centered_inputSignal_mul_antisymm (w : ℝ) :
    (inputSignalOne (-1 - w) - 2) * (inputSignalTwo (-1 - w) - 2) =
      -((inputSignalOne w - 2) * (inputSignalTwo w - 2)) := by
  rw [inputSignalOne_symm, inputSignalTwo_antisymm, mul_neg]

/-- Global Lebesgue integrability on `ℝ` of the centered product
`(inputSignalOne w - 2) * (inputSignalTwo w - 2)`. -/
theorem integrable_centered_inputSignal_mul :
    Integrable (fun w : ℝ ↦ (inputSignalOne w - 2) * (inputSignalTwo w - 2)) := by
  have hg₀ : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hg₁ : Integrable (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (10 * w + 5) ^ 2)) :=
    (hg₀.comp_add_right 5).comp_mul_left' (by norm_num)
  have hg : Integrable (fun w : ℝ ↦ Real.exp (-((10 * w + 5) ^ 2) / 2)) := by
    refine hg₁.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    ring_nf
  set C : ℝ := Real.pi ^ (-(1 / 4 : ℝ)) * (Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2)
  have hC_pos : 0 < C := by
    have hpi : 0 < Real.pi ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hcont : Continuous (fun w : ℝ ↦ (inputSignalOne w - 2) * (inputSignalTwo w - 2)) := by
    unfold inputSignalOne inputSignalTwo
    fun_prop
  refine (hg.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  set x : ℝ := 10 * w + 5
  have hprod :
      (inputSignalOne w - 2) * (inputSignalTwo w - 2) =
        (C * Real.exp (-(x ^ 2) / 2)) * (x * Real.exp (-(x ^ 2) / 2)) := by
    simp only [inputSignalOne_def, inputSignalTwo_def, C, x]
    ring
  rw [Real.norm_eq_abs, hprod, abs_mul, abs_mul, abs_of_pos hC_pos,
    abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    (C * Real.exp (-(x ^ 2) / 2)) * (|x| * Real.exp (-(x ^ 2) / 2))
        ≤ (C * Real.exp (-(x ^ 2) / 2)) * 1 :=
      mul_le_mul_of_nonneg_left (abs_mul_exp_neg_half_sq_le_one x)
        (mul_pos hC_pos (Real.exp_pos _)).le
    _ = C * Real.exp (-(x ^ 2) / 2) := mul_one _

/-- Odd-symmetry orthogonality of `(inputSignalOne w - 2)` and `(inputSignalTwo w - 2)` over any
interval `[-1 / 2 - R, -1 / 2 + R]` symmetric around `w = -1 / 2`. -/
theorem integral_centered_inputSignal_mul_symm (R : ℝ) :
    (∫ w in (-1 / 2 - R)..(-1 / 2 + R),
      (inputSignalOne w - 2) * (inputSignalTwo w - 2)) = 0 := by
  let f : ℝ → ℝ := fun w ↦ (inputSignalOne w - 2) * (inputSignalTwo w - 2)
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (a := -1 / 2 - R) (b := -1 / 2 + R) f (-1)
  have ha : -1 - (-1 / 2 + R) = -1 / 2 - R := by ring
  have hb : -1 - (-1 / 2 - R) = -1 / 2 + R := by ring
  rw [ha, hb] at hcomp
  have hneg : (fun w ↦ f (-1 - w)) = fun w ↦ -f w := by
    ext w
    exact centered_inputSignal_mul_antisymm w
  rw [hneg, intervalIntegral.integral_neg] at hcomp
  change ∫ w in (-1 / 2 - R)..(-1 / 2 + R), f w = 0
  linarith

/-- Orthogonality of `(inputSignalOne w - 2)` and `(inputSignalTwo w - 2)` over the active
inhibitory weight interval `[-1, 0]`. -/
theorem integral_centered_inputSignal_mul_active :
    (∫ w in (-1 : ℝ)..0, (inputSignalOne w - 2) * (inputSignalTwo w - 2)) = 0 := by
  have h := integral_centered_inputSignal_mul_symm (1 / 2)
  norm_num at h
  exact h

/-- Whole-line orthogonality `∫ w : ℝ, (inputSignalOne w - 2) * (inputSignalTwo w - 2) = 0`. -/
theorem integral_centered_inputSignal_mul_univ :
    (∫ w : ℝ, (inputSignalOne w - 2) * (inputSignalTwo w - 2)) = 0 := by
  let f : ℝ → ℝ := fun w ↦ (inputSignalOne w - 2) * (inputSignalTwo w - 2)
  have hcomp : (∫ w : ℝ, f (-1 - w)) = ∫ w : ℝ, f w :=
    integral_sub_left_eq_self f volume (-1)
  have hneg : (fun w ↦ f (-1 - w)) = fun w ↦ -f w := by
    ext w
    exact centered_inputSignal_mul_antisymm w
  rw [hneg, integral_neg] at hcomp
  change ∫ w : ℝ, f w = 0
  linarith

/-! ### Periodic Switching Weights, Learning Input, and Discrimination Indicator -/

/-- Periodic switching weight `a(t) = (1 + cos(2 * π * t / D)) / 2`. -/
def periodicWeightA (D t : ℝ) : ℝ :=
  (1 + Real.cos (2 * Real.pi * t / D)) / 2

/-- Definitional unfolding of `periodicWeightA`. -/
lemma periodicWeightA_def (D t : ℝ) :
    periodicWeightA D t = (1 + Real.cos (2 * Real.pi * t / D)) / 2 := by
  rfl

/-- Complementary periodic switching weight `b(t) = 1 - a(t)`. -/
def periodicWeightB (D t : ℝ) : ℝ :=
  1 - periodicWeightA D t

/-- Definitional unfolding of `periodicWeightB`. -/
lemma periodicWeightB_def (D t : ℝ) :
    periodicWeightB D t = 1 - periodicWeightA D t := by
  rfl

/-- Convex combination identity `a(t) + b(t) = 1`. -/
@[simp]
lemma periodicWeightA_add_periodicWeightB (D t : ℝ) :
    periodicWeightA D t + periodicWeightB D t = 1 := by
  rw [periodicWeightB_def]
  ring

/-- Nonnegativity `0 ≤ a(t)` of `periodicWeightA`. -/
lemma periodicWeightA_nonneg (D t : ℝ) : 0 ≤ periodicWeightA D t := by
  rw [periodicWeightA_def]
  linarith [Real.neg_one_le_cos (2 * Real.pi * t / D)]

/-- Upper bound `a(t) ≤ 1` of `periodicWeightA`. -/
lemma periodicWeightA_le_one (D t : ℝ) : periodicWeightA D t ≤ 1 := by
  rw [periodicWeightA_def]
  linarith [Real.cos_le_one (2 * Real.pi * t / D)]

/-- Nonnegativity `0 ≤ b(t)` of `periodicWeightB`. -/
lemma periodicWeightB_nonneg (D t : ℝ) : 0 ≤ periodicWeightB D t := by
  rw [periodicWeightB_def]
  linarith [periodicWeightA_le_one D t]

/-- Upper bound `b(t) ≤ 1` of `periodicWeightB`. -/
lemma periodicWeightB_le_one (D t : ℝ) : periodicWeightB D t ≤ 1 := by
  rw [periodicWeightB_def]
  linarith [periodicWeightA_nonneg D t]

/-- Time-periodic learning input `I(w, t) = a(t) * I₁(w) + b(t) * I₂(w)` switching between
`inputSignalOne` and `inputSignalTwo` with period `D`. -/
def periodicLearningInput (D w t : ℝ) : ℝ :=
  periodicWeightA D t * inputSignalOne w + periodicWeightB D t * inputSignalTwo w

/-- Definitional unfolding of `periodicLearningInput`. -/
lemma periodicLearningInput_def (D w t : ℝ) :
    periodicLearningInput D w t =
      periodicWeightA D t * inputSignalOne w + periodicWeightB D t * inputSignalTwo w := by
  rfl

/-- Periodicity of `periodicLearningInput D w` with period `D`. -/
theorem periodicLearningInput_periodic (D w : ℝ) :
    Function.Periodic (periodicLearningInput D w) D := by
  intro t
  by_cases hD : D = 0
  · simp [hD]
  · have hcos : Real.cos (2 * Real.pi * (t + D) / D) = Real.cos (2 * Real.pi * t / D) := by
      have harg : 2 * Real.pi * (t + D) / D = 2 * Real.pi * t / D + 2 * Real.pi := by
        field_simp [hD]
      rw [harg, Real.cos_add_two_pi]
    simp only [periodicLearningInput_def, periodicWeightB_def, periodicWeightA_def, hcos]

/-- At `t = 0`, `periodicLearningInput D w 0 = inputSignalOne w`. -/
@[simp]
theorem periodicLearningInput_at_zero (D w : ℝ) :
    periodicLearningInput D w 0 = inputSignalOne w := by
  simp [periodicLearningInput_def, periodicWeightB_def, periodicWeightA_def]

/-- At the half-period `t = D / 2` (for `D ≠ 0`),
`periodicLearningInput D w (D / 2) = inputSignalTwo w`. -/
theorem periodicLearningInput_at_half_period {D : ℝ} (hD : D ≠ 0) (w : ℝ) :
    periodicLearningInput D w (D / 2) = inputSignalTwo w := by
  have harg : 2 * Real.pi * (D / 2) / D = Real.pi := by
    field_simp [hD]
  simp [periodicLearningInput_def, periodicWeightB_def, periodicWeightA_def, harg, Real.cos_pi]

/-- Time-average identity: for `0 < D`, the average over one period `[0, D]` of
`periodicLearningInput D w` equals `(inputSignalOne w + inputSignalTwo w) / 2`. -/
theorem integral_periodicLearningInput_eq_average {D : ℝ} (hD : 0 < D) (w : ℝ) :
    (1 / D) * ∫ t in (0 : ℝ)..D, periodicLearningInput D w t =
      (inputSignalOne w + inputSignalTwo w) / 2 := by
  set c : ℝ := 2 * Real.pi / D
  have hc : c ≠ 0 := div_ne_zero (by positivity) hD.ne'
  have hcos_int : (∫ t in (0 : ℝ)..D, Real.cos (2 * Real.pi * t / D)) = 0 := by
    have h_eq : (fun t : ℝ ↦ Real.cos (2 * Real.pi * t / D)) = fun t : ℝ ↦ Real.cos (c * t) := by
      ext t
      simp only [c]
      ring_nf
    rw [h_eq]
    have h_mul := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := D) (f := Real.cos) c
    have h_inv : (∫ t in (0 : ℝ)..D, Real.cos (c * t)) =
        c⁻¹ * ∫ x in c * 0..c * D, Real.cos x := by
      rw [← h_mul, inv_mul_cancel_left₀ hc]
    rw [h_inv, integral_cos, mul_zero, Real.sin_zero, sub_zero]
    have hcD : c * D = 2 * Real.pi := by
      simp only [c]
      exact div_mul_cancel₀ _ hD.ne'
    rw [hcD, Real.sin_two_pi, mul_zero]
  have hint_cos : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t / D)) volume 0 D :=
    Continuous.intervalIntegrable (by fun_prop) 0 D
  have hA_int : (∫ t in (0 : ℝ)..D, periodicWeightA D t) = D / 2 := by
    have h_eq : (fun t : ℝ ↦ periodicWeightA D t) =
        fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t / D) := by
      ext t
      rw [periodicWeightA_def]
      ring
    rw [h_eq, intervalIntegral.integral_add intervalIntegrable_const (hint_cos.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos_int,
      mul_zero, add_zero, sub_zero, smul_eq_mul]
    ring
  have hint_A : IntervalIntegrable (periodicWeightA D) volume 0 D :=
    Continuous.intervalIntegrable (by unfold periodicWeightA; fun_prop) 0 D
  have hB_int : (∫ t in (0 : ℝ)..D, periodicWeightB D t) = D / 2 := by
    have h_eq : (fun t : ℝ ↦ periodicWeightB D t) = fun t : ℝ ↦ 1 - periodicWeightA D t := by
      ext t
      rw [periodicWeightB_def]
    rw [h_eq, intervalIntegral.integral_sub intervalIntegrable_const hint_A,
      intervalIntegral.integral_const, hA_int, sub_zero, smul_eq_mul, mul_one]
    ring
  have hint_B : IntervalIntegrable (periodicWeightB D) volume 0 D :=
    Continuous.intervalIntegrable (by unfold periodicWeightB periodicWeightA; fun_prop) 0 D
  have hI_int : (∫ t in (0 : ℝ)..D, periodicLearningInput D w t) =
      (D / 2) * inputSignalOne w + (D / 2) * inputSignalTwo w := by
    have h_eq : (fun t : ℝ ↦ periodicLearningInput D w t) =
        fun t : ℝ ↦ periodicWeightA D t * inputSignalOne w +
          periodicWeightB D t * inputSignalTwo w := by
      ext t
      exact periodicLearningInput_def D w t
    rw [h_eq, intervalIntegral.integral_add (hint_A.mul_const _) (hint_B.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      hA_int, hB_int]
  rw [hI_int]
  field_simp [hD.ne']

/-- Discrimination indicator `E^{ε,D}_J = |N_learned - N_ref|` comparing total network
activities after the testing phase. -/
def discriminationIndicator (N_learned N_ref : ℝ) : ℝ :=
  |N_learned - N_ref|

/-- Definitional unfolding of `discriminationIndicator`. -/
lemma discriminationIndicator_def (N_learned N_ref : ℝ) :
    discriminationIndicator N_learned N_ref = |N_learned - N_ref| := by
  rfl

/-- Nonnegativity of `discriminationIndicator`. -/
@[simp]
lemma discriminationIndicator_nonneg (N_learned N_ref : ℝ) :
    0 ≤ discriminationIndicator N_learned N_ref := by
  rw [discriminationIndicator_def]
  exact abs_nonneg _

/-- Symmetry of `discriminationIndicator`. -/
lemma discriminationIndicator_symm (N_learned N_ref : ℝ) :
    discriminationIndicator N_learned N_ref = discriminationIndicator N_ref N_learned := by
  rw [discriminationIndicator_def, discriminationIndicator_def]
  exact abs_sub_comm _ _

/-- Vanishing characterization of `discriminationIndicator`. -/
@[simp]
lemma discriminationIndicator_eq_zero_iff (N_learned N_ref : ℝ) :
    discriminationIndicator N_learned N_ref = 0 ↔ N_learned = N_ref := by
  rw [discriminationIndicator_def, abs_eq_zero, sub_eq_zero]

end Papers.arxiv_2305_00275

end
