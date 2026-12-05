module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_04686.CounterexampleHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04686.Defs
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moment and Tail Bounds for the Corollary 1 Counterexample (`arXiv:2311.04686`)

This module supplies the Gaussian moment bounds on `cosDiff δ₁ x = cos (δ₁ x) - cos (2 δ₁ x)`
and the tail-vs-expectation separation bounds on the Thue–Morse sine sum `tmSinSum k (δ₂ y)` used
by `CounterexampleCoro1.lean` to refute literal Corollary 1 (`coro:RF_TCA_concentration`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2311_04686

section MomentBounds

/-- Cosine difference `cos (δ₁ x) - cos (2 δ₁ x)` arising from the 4-point `x₁`-axis gadget. -/
def cosDiff (δ₁ x : ℝ) : ℝ := Real.cos (δ₁ * x) - Real.cos (2 * δ₁ * x)

/-- Defining formula for `cosDiff`. -/
theorem cosDiff_eq (δ₁ x : ℝ) : cosDiff δ₁ x = Real.cos (δ₁ * x) - Real.cos (2 * δ₁ * x) := by
  rfl

/-- `cosDiff δ₁` is continuous. -/
@[fun_prop] theorem continuous_cosDiff (δ₁ : ℝ) : Continuous (cosDiff δ₁) := by
  unfold cosDiff; fun_prop

/-- Pointwise bound `|cosDiff δ₁ x| ≤ 2`. -/
theorem abs_cosDiff_le_two (δ₁ x : ℝ) : |cosDiff δ₁ x| ≤ 2 := by
  unfold cosDiff
  linarith [abs_sub (Real.cos (δ₁ * x)) (Real.cos (2 * δ₁ * x)),
    Real.abs_cos_le_one (δ₁ * x), Real.abs_cos_le_one (2 * δ₁ * x)]

/-- Quadratic small-angle upper bound `|cosDiff δ₁ x| ≤ (3/2) δ₁² x²`. -/
theorem cosDiff_abs_le (δ₁ x : ℝ) : |cosDiff δ₁ x| ≤ (3 / 2 : ℝ) * δ₁ ^ 2 * x ^ 2 := by
  have hid : cosDiff δ₁ x =
      2 * Real.sin ((3 / 2 : ℝ) * δ₁ * x) * Real.sin ((1 / 2 : ℝ) * δ₁ * x) := by
    unfold cosDiff
    rw [Real.cos_sub_cos]
    have ha : (δ₁ * x + 2 * δ₁ * x) / 2 = (3 / 2 : ℝ) * δ₁ * x := by ring
    have hb : (δ₁ * x - 2 * δ₁ * x) / 2 = -((1 / 2 : ℝ) * δ₁ * x) := by ring
    rw [ha, hb, Real.sin_neg]
    ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hs1 := Real.abs_sin_le_abs (x := (3 / 2 : ℝ) * δ₁ * x)
  have hs2 := Real.abs_sin_le_abs (x := (1 / 2 : ℝ) * δ₁ * x)
  have hprod : |Real.sin ((3 / 2 : ℝ) * δ₁ * x)| * |Real.sin ((1 / 2 : ℝ) * δ₁ * x)| ≤
      |(3 / 2 : ℝ) * δ₁ * x| * |(1 / 2 : ℝ) * δ₁ * x| :=
    mul_le_mul hs1 hs2 (abs_nonneg _) (abs_nonneg _)
  calc
    2 * |Real.sin ((3 / 2 : ℝ) * δ₁ * x)| * |Real.sin ((1 / 2 : ℝ) * δ₁ * x)|
        = 2 * (|Real.sin ((3 / 2 : ℝ) * δ₁ * x)| * |Real.sin ((1 / 2 : ℝ) * δ₁ * x)|) := by ring
    _ ≤ 2 * (|(3 / 2 : ℝ) * δ₁ * x| * |(1 / 2 : ℝ) * δ₁ * x|) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = (3 / 2 : ℝ) * δ₁ ^ 2 * x ^ 2 := by
          rw [← abs_mul]
          have hnn : 0 ≤ (3 / 2 : ℝ) * δ₁ * x * ((1 / 2 : ℝ) * δ₁ * x) := by
            have : (3 / 2 : ℝ) * δ₁ * x * ((1 / 2 : ℝ) * δ₁ * x) =
                (3 / 4 : ℝ) * (δ₁ * x) ^ 2 := by ring
            rw [this]; positivity
          rw [abs_of_nonneg hnn]
          ring

/-- Nonnegativity of `cosDiff δ₁ x` for `|δ₁ x| ≤ 1`. -/
theorem cosDiff_nonneg_of_abs_le {δ₁ x : ℝ} (h : |δ₁ * x| ≤ 1) : 0 ≤ cosDiff δ₁ x := by
  have hid : cosDiff δ₁ x =
      2 * Real.sin ((3 / 2 : ℝ) * δ₁ * x) * Real.sin ((1 / 2 : ℝ) * δ₁ * x) := by
    unfold cosDiff
    rw [Real.cos_sub_cos]
    have ha : (δ₁ * x + 2 * δ₁ * x) / 2 = (3 / 2 : ℝ) * δ₁ * x := by ring
    have hb : (δ₁ * x - 2 * δ₁ * x) / 2 = -((1 / 2 : ℝ) * δ₁ * x) := by ring
    rw [ha, hb, Real.sin_neg]
    ring
  rw [hid]
  rcases le_total 0 (δ₁ * x) with hpos | hneg
  · have hle : δ₁ * x ≤ 1 := by rwa [abs_of_nonneg hpos] at h
    have hs1 : 0 ≤ Real.sin ((3 / 2 : ℝ) * δ₁ * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hs2 : 0 ≤ Real.sin ((1 / 2 : ℝ) * δ₁ * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    positivity
  · have hge : -1 ≤ δ₁ * x := by linarith [abs_of_nonpos hneg]
    have hs1 : 0 ≤ Real.sin (-((3 / 2 : ℝ) * δ₁ * x)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hs2 : 0 ≤ Real.sin (-((1 / 2 : ℝ) * δ₁ * x)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [Real.sin_neg] at hs1 hs2
    nlinarith

private lemma integral_cos_gaussianReal_std (a : ℝ) :
    ∫ x : ℝ, Real.cos (a * x) ∂(gaussianReal 0 1) = Real.exp (-a ^ 2 / 2) := by
  have h1 := integral_cos_rffRowMeasure (p := 1) (σ := 1) one_ne_zero (fun _ : Fin 1 ↦ a)
  have hrow : rffRowMeasure 1 1 = Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1 := by
    rw [rffRowMeasure_eq_pi]; simp
  have hmp :
      MeasurePreserving (fun ω : Fin 1 → ℝ ↦ ω 0) (rffRowMeasure 1 1) (gaussianReal 0 1) := by
    rw [hrow]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have h2 : ∫ ω : Fin 1 → ℝ, Real.cos (ω 0 * a) ∂(rffRowMeasure 1 1) =
      ∫ x : ℝ, Real.cos (a * x) ∂(gaussianReal 0 1) := by
    have harg : (fun ω : Fin 1 → ℝ ↦ Real.cos (ω 0 * a)) =
        fun ω ↦ Real.cos (a * ω 0) := by ext ω; rw [mul_comm]
    rw [harg, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [Fin.sum_univ_one] at h1
  rw [← h2, h1]
  ring_nf

/-- Exact Gaussian first moment of `cosDiff δ₁`. -/
theorem integral_cosDiff_eq (δ₁ : ℝ) :
    ∫ x : ℝ, cosDiff δ₁ x ∂(gaussianReal 0 1) =
      Real.exp (-δ₁ ^ 2 / 2) - Real.exp (-2 * δ₁ ^ 2) := by
  have hint1 : Integrable (fun x : ℝ ↦ Real.cos (δ₁ * x)) (gaussianReal 0 1) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hint2 : Integrable (fun x : ℝ ↦ Real.cos (2 * δ₁ * x)) (gaussianReal 0 1) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  unfold cosDiff
  rw [integral_sub hint1 hint2, integral_cos_gaussianReal_std, integral_cos_gaussianReal_std]
  ring_nf

/-- Exact Gaussian second moment of `cosDiff δ₁`. -/
theorem integral_cosDiff_sq_eq (δ₁ : ℝ) :
    ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1) =
      1 + (1 / 2 : ℝ) * Real.exp (-2 * δ₁ ^ 2) + (1 / 2 : ℝ) * Real.exp (-8 * δ₁ ^ 2) -
        Real.exp (-δ₁ ^ 2 / 2) - Real.exp (-9 * δ₁ ^ 2 / 2) := by
  have hrew : ∀ x : ℝ, (cosDiff δ₁ x) ^ 2 =
      1 + (1 / 2 : ℝ) * Real.cos (2 * δ₁ * x) + (1 / 2 : ℝ) * Real.cos (4 * δ₁ * x) -
        Real.cos (δ₁ * x) - Real.cos (3 * δ₁ * x) := fun x ↦ by
    unfold cosDiff
    have h2 : Real.cos (2 * δ₁ * x) = 2 * Real.cos (δ₁ * x) ^ 2 - 1 := by
      rw [show 2 * δ₁ * x = 2 * (δ₁ * x) by ring, Real.cos_two_mul]
    have h4 : Real.cos (4 * δ₁ * x) = 2 * Real.cos (2 * δ₁ * x) ^ 2 - 1 := by
      rw [show 4 * δ₁ * x = 2 * (2 * δ₁ * x) by ring, Real.cos_two_mul]
    have h3 : Real.cos (3 * δ₁ * x) + Real.cos (δ₁ * x) =
        2 * Real.cos (2 * δ₁ * x) * Real.cos (δ₁ * x) := by
      have h3a : Real.cos (3 * δ₁ * x) =
          Real.cos (2 * δ₁ * x) * Real.cos (δ₁ * x) -
            Real.sin (2 * δ₁ * x) * Real.sin (δ₁ * x) := by
        rw [show 3 * δ₁ * x = 2 * δ₁ * x + δ₁ * x by ring, Real.cos_add]
      have h1a : Real.cos (δ₁ * x) =
          Real.cos (2 * δ₁ * x) * Real.cos (δ₁ * x) +
            Real.sin (2 * δ₁ * x) * Real.sin (δ₁ * x) := by
        conv_lhs => rw [show δ₁ * x = 2 * δ₁ * x - δ₁ * x by ring]
        rw [Real.cos_sub]
      linarith
    linarith
  simp_rw [hrew]
  have hc : ∀ a : ℝ, Integrable (fun x : ℝ ↦ Real.cos (a * x)) (gaussianReal 0 1) := fun a ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hi1 : Integrable (fun x : ℝ ↦ (1 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * δ₁ * x))
      (gaussianReal 0 1) := (integrable_const (1 : ℝ)).add ((hc (2 * δ₁)).const_mul (1 / 2))
  have hi2 : Integrable (fun x : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * δ₁ * x) +
      (1 / 2 : ℝ) * Real.cos (4 * δ₁ * x)) (gaussianReal 0 1) :=
    hi1.add ((hc (4 * δ₁)).const_mul (1 / 2))
  have hi3 : Integrable (fun x : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * δ₁ * x) +
      (1 / 2 : ℝ) * Real.cos (4 * δ₁ * x) - Real.cos (δ₁ * x)) (gaussianReal 0 1) :=
    hi2.sub (hc δ₁)
  rw [integral_sub hi3 (hc (3 * δ₁)), integral_sub hi2 (hc δ₁),
    integral_add hi1 ((hc (4 * δ₁)).const_mul (1 / 2)),
    integral_add (integrable_const (1 : ℝ)) ((hc (2 * δ₁)).const_mul (1 / 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_cos_gaussianReal_std, integral_cos_gaussianReal_std,
    integral_cos_gaussianReal_std, integral_cos_gaussianReal_std]
  ring_nf

/-- Quantitative first-, second-, and fourth-moment bounds for `cosDiff δ₁` when `0 ≤ δ₁ ≤ 1/40`. -/
theorem integral_cosDiff_bounds {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (hle : δ₁ ≤ 1 / 40) :
    (149 / 100 : ℝ) * δ₁ ^ 2 ≤ ∫ x : ℝ, cosDiff δ₁ x ∂(gaussianReal 0 1) ∧
    (67 / 10 : ℝ) * δ₁ ^ 4 ≤ ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1) ∧
    ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1) ≤ (27 / 4 : ℝ) * δ₁ ^ 4 ∧
    ∫ x : ℝ, (cosDiff δ₁ x) ^ 4 ∂(gaussianReal 0 1) ≤ 600 * δ₁ ^ 8 := by
  set t := δ₁ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg δ₁
  have htle : t ≤ 1 / 1600 := by
    have : δ₁ ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
    linarith
  have h1 : (149 / 100 : ℝ) * δ₁ ^ 2 ≤ ∫ x : ℝ, cosDiff δ₁ x ∂(gaussianReal 0 1) := by
    rw [integral_cosDiff_eq]
    have ha : 1 - t / 2 ≤ Real.exp (-(t / 2)) := by linarith [Real.add_one_le_exp (-(t / 2))]
    have hb := exp_neg_le_quad (x := 2 * t) (by linarith)
    have harg1 : -δ₁ ^ 2 / 2 = -(t / 2) := by dsimp only [t]; ring
    have harg2 : -2 * δ₁ ^ 2 = -(2 * t) := by dsimp only [t]; ring
    rw [harg1, harg2]
    nlinarith
  have h2 : (67 / 10 : ℝ) * δ₁ ^ 4 ≤ ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1) := by
    rw [integral_cosDiff_sq_eq]
    have ha : 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 ≤ Real.exp (-(2 * t)) := by
      have h := exp_neg_ge_cubic (x := 2 * t) (by linarith)
      linarith [show (2 * t) ^ 2 / 2 = 2 * t ^ 2 by ring,
        show (2 * t) ^ 3 / 6 = (4 / 3 : ℝ) * t ^ 3 by ring]
    have hb : 1 - 8 * t + 32 * t ^ 2 - (256 / 3 : ℝ) * t ^ 3 ≤ Real.exp (-(8 * t)) := by
      have h := exp_neg_ge_cubic (x := 8 * t) (by linarith)
      linarith [show (8 * t) ^ 2 / 2 = 32 * t ^ 2 by ring,
        show (8 * t) ^ 3 / 6 = (256 / 3 : ℝ) * t ^ 3 by ring]
    have hc : Real.exp (-(t / 2)) ≤ 1 - t / 2 + (1 / 8 : ℝ) * t ^ 2 := by
      have h := exp_neg_le_quad (x := t / 2) (by linarith)
      linarith [show (t / 2) ^ 2 / 2 = (1 / 8 : ℝ) * t ^ 2 by ring]
    have hd : Real.exp (-(9 * t / 2)) ≤ 1 - 9 * t / 2 + (81 / 8 : ℝ) * t ^ 2 := by
      have h := exp_neg_le_quad (x := 9 * t / 2) (by linarith)
      linarith [show (9 * t / 2) ^ 2 / 2 = (81 / 8 : ℝ) * t ^ 2 by ring]
    have h2t : -2 * δ₁ ^ 2 = -(2 * t) := by dsimp only [t]; ring
    have h8t : -8 * δ₁ ^ 2 = -(8 * t) := by dsimp only [t]; ring
    have ht2 : -δ₁ ^ 2 / 2 = -(t / 2) := by dsimp only [t]; ring
    have h9t : -9 * δ₁ ^ 2 / 2 = -(9 * t / 2) := by dsimp only [t]; ring
    rw [h2t, h8t, ht2, h9t]
    have hsq : δ₁ ^ 4 = t ^ 2 := by dsimp only [t]; ring
    rw [hsq]
    have ht3 : t ^ 3 ≤ (1 / 1600 : ℝ) * t ^ 2 := by
      have : t ^ 3 = t * t ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right htle (sq_nonneg t)
    linarith [sq_nonneg t]
  have hint_x4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
      (4 : NNReal)).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, show ((4 : NNReal) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Even.pow_abs (by decide : Even 4)] using h
  have hint_x8 : Integrable (fun x : ℝ ↦ x ^ 8) (gaussianReal 0 1) := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
      (8 : NNReal)).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, show ((8 : NNReal) : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Even.pow_abs (by decide : Even 8)] using h
  have h3 : ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1) ≤ (27 / 4 : ℝ) * δ₁ ^ 4 := by
    have hpt : ∀ x : ℝ, (cosDiff δ₁ x) ^ 2 ≤ ((3 / 2 : ℝ) * δ₁ ^ 2) ^ 2 * x ^ 4 := fun x ↦ by
      rw [← sq_abs (cosDiff δ₁ x)]
      have hle' := cosDiff_abs_le δ₁ x
      have hsq := sq_le_sq' (by linarith [abs_nonneg (cosDiff δ₁ x)]) hle'
      linarith [show ((3 / 2 : ℝ) * δ₁ ^ 2 * x ^ 2) ^ 2 =
        ((3 / 2 : ℝ) * δ₁ ^ 2) ^ 2 * x ^ 4 by ring]
    have hcsq_int : Integrable (fun x : ℝ ↦ (cosDiff δ₁ x) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 4
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h2 := abs_cosDiff_le_two δ₁ x
          nlinarith [abs_nonneg (cosDiff δ₁ x)])
    have hm := integral_mono hcsq_int (hint_x4.const_mul (((3 / 2 : ℝ) * δ₁ ^ 2) ^ 2)) hpt
    rw [integral_const_mul] at hm
    have hx4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    rw [hx4] at hm
    linarith
  have h4 : ∫ x : ℝ, (cosDiff δ₁ x) ^ 4 ∂(gaussianReal 0 1) ≤ 600 * δ₁ ^ 8 := by
    have hpt : ∀ x : ℝ, (cosDiff δ₁ x) ^ 4 ≤ ((3 / 2 : ℝ) * δ₁ ^ 2) ^ 4 * x ^ 8 := fun x ↦ by
      have hle' := cosDiff_abs_le δ₁ x
      have hsq : |cosDiff δ₁ x| ^ 4 ≤ ((3 / 2 : ℝ) * δ₁ ^ 2 * x ^ 2) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) hle' 4
      rw [Even.pow_abs (by decide : Even 4)] at hsq
      linarith [show ((3 / 2 : ℝ) * δ₁ ^ 2 * x ^ 2) ^ 4 =
        ((3 / 2 : ℝ) * δ₁ ^ 2) ^ 4 * x ^ 8 by ring]
    have hc4_int : Integrable (fun x : ℝ ↦ (cosDiff δ₁ x) ^ 4) (gaussianReal 0 1) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 16
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h2 := abs_cosDiff_le_two δ₁ x
          have h4' : |cosDiff δ₁ x| ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h2 4
          rw [Even.pow_abs (by decide : Even 4)] at h4'
          linarith)
    have hm := integral_mono hc4_int (hint_x8.const_mul (((3 / 2 : ℝ) * δ₁ ^ 2) ^ 4)) hpt
    rw [integral_const_mul] at hm
    have hx8 : ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 1) = 105 := by
      have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 4
      norm_num [Nat.doubleFactorial] at h
      exact h
    rw [hx8] at hm
    have hcoeff : ((3 / 2 : ℝ) * δ₁ ^ 2) ^ 4 * 105 ≤ 600 * δ₁ ^ 8 := by
      have : ((3 / 2 : ℝ) * δ₁ ^ 2) ^ 4 * 105 = (8505 / 16 : ℝ) * δ₁ ^ 8 := by ring
      rw [this]
      nlinarith [show (0 : ℝ) ≤ δ₁ ^ 8 by positivity]
    exact le_trans hm hcoeff
  exact ⟨h1, h2, h3, h4⟩

/-- Moment upper bound and bulk-vs-tail separation for the odd-order Thue–Morse sine sum
`tmSinSum k (δ₂ y)` under a standard Gaussian draw `y ~ N(0, 1)`. -/
theorem tmSinSum_moment_bounds {k : ℕ} (hk_odd : Odd k) (hk9 : 9 ≤ k) {R : ℝ}
    (hR_le : 36 * R ^ 2 ≤ (k : ℝ) / 2) :
    let M : ℝ := Real.sqrt (2 * (k : ℝ))
    let δ₂ : ℝ := 1 / ((2 : ℝ) ^ k * (M + 1))
    let EB := ∫ y : ℝ, (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)
    0 < EB ∧
      EB ≤ (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) ∧
      (∀ y : ℝ, |y| ≤ R → (tmSinSum k (δ₂ * y)) ^ 2 ≤ (1 / 500 : ℝ) * EB) := by
  dsimp only
  set M : ℝ := Real.sqrt (2 * (k : ℝ))
  set δ₂ : ℝ := 1 / ((2 : ℝ) ^ k * (M + 1))
  set EB := ∫ y : ℝ, (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
  have hδ₂_pos : 0 < δ₂ := by positivity
  set P : ℝ := (2 : ℝ) ^ (2 * k) * ∏ r : Fin k, ((2 : ℝ) ^ (r : ℕ) * δ₂) ^ 2
  have hP_pos : 0 < P :=
    mul_pos (by positivity) (Finset.prod_pos fun r _ ↦ by positivity)
  have htm_int : Integrable (fun y : ℝ ↦ (tmSinSum k (δ₂ * y)) ^ 2) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      (Continuous.aestronglyMeasurable (by fun_prop))
      ((2 : ℝ) ^ (2 * k)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, (tm_trig_prod k _).2 hk_odd |>.2]
    have hprod_le : ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_sin_le_one _)
    have hmul : (2 : ℝ) ^ k * ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))| ≤
        (2 : ℝ) ^ k := mul_le_of_le_one_right (by positivity) hprod_le
    have hnn : 0 ≤ (2 : ℝ) ^ k * ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))| := by
      positivity
    calc
      ((2 : ℝ) ^ k * ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))|) ^ 2
          ≤ ((2 : ℝ) ^ k) ^ 2 := sq_le_sq' (by linarith) hmul
      _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hEB_lb : (1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) * P * (M / 2) ^ (2 * k) ≤ EB := by
    have hset : ∫ y in Set.Icc M (M + 1), (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1) ≤ EB :=
      setIntegral_le_integral htm_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hv : (1 : NNReal) ≠ 0 := one_ne_zero
    have hpdf : ∫ y in Set.Icc M (M + 1), (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1) =
        ∫ y in Set.Icc M (M + 1), gaussianPDFReal 0 1 y * (tmSinSum k (δ₂ * y)) ^ 2 := by
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
        MeasureTheory.restrict_withDensity measurableSet_Icc,
        integral_withDensity_eq_integral_toReal_smul
          (ProbabilityTheory.measurable_gaussianPDF 0 1)
          (Filter.Eventually.of_forall fun y ↦ ProbabilityTheory.gaussianPDF_lt_top)]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      rw [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul]
    have hconst_le : ∀ y ∈ Set.Icc M (M + 1),
        (1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) * P * (M / 2) ^ (2 * k) ≤
          gaussianPDFReal 0 1 y * (tmSinSum k (δ₂ * y)) ^ 2 := fun y hy ↦ by
      have hyM : M ≤ y := hy.1
      have hyM1 : y ≤ M + 1 := hy.2
      have hpdf_lb : (1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) ≤ gaussianPDFReal 0 1 y := by
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hsqrt : Real.sqrt (2 * Real.pi) ≤ 3 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
        have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) hsqrt
        have hexp : Real.exp (-(M + 1) ^ 2 / 2) ≤ Real.exp (-y ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have hsq : y ^ 2 ≤ (M + 1) ^ 2 := sq_le_sq' (by linarith) hyM1
          linarith
        exact mul_le_mul hinv hexp (by positivity) (by positivity)
      have htm_lb : P * (M / 2) ^ (2 * k) ≤ (tmSinSum k (δ₂ * y)) ^ 2 := by
        rw [← sq_abs (tmSinSum k (δ₂ * y)), (tm_trig_prod k _).2 hk_odd |>.2, mul_pow,
          ← pow_mul, mul_comm k 2, ← Finset.prod_pow]
        dsimp only [P]
        have hpow_prod : (M / 2) ^ (2 * k) = ∏ _r : Fin k, (M / 2) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
        rw [mul_assoc, hpow_prod, ← Finset.prod_mul_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun r _ ↦ ?_) (by positivity)
        have harg_nn : 0 ≤ (2 : ℝ) ^ (r : ℕ) * (δ₂ * y) :=
          mul_nonneg (by positivity) (mul_nonneg hδ₂_pos.le (by linarith))
        have harg_le : (2 : ℝ) ^ (r : ℕ) * (δ₂ * y) ≤ Real.pi / 2 := by
          have hr_lt : (r : ℕ) + 1 ≤ k := r.isLt
          have h2r : (2 : ℝ) ^ (r : ℕ) * 2 ≤ (2 : ℝ) ^ k := by
            rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hr_lt
          have h1 : (2 : ℝ) ^ (r : ℕ) * (δ₂ * y) ≤ 1 / 2 := by
            dsimp only [δ₂]
            rw [one_div, mul_inv]
            have hM1_pos : 0 < M + 1 := by linarith
            have hy_div : (M + 1)⁻¹ * y ≤ 1 := by
              rw [inv_mul_le_iff₀ hM1_pos]; linarith
            have h2div : (2 : ℝ) ^ (r : ℕ) * ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            calc
              (2 : ℝ) ^ (r : ℕ) * (((2 : ℝ) ^ k)⁻¹ * (M + 1)⁻¹ * y)
                  = ((2 : ℝ) ^ (r : ℕ) * ((2 : ℝ) ^ k)⁻¹) * ((M + 1)⁻¹ * y) := by ring
              _ ≤ (1 / 2 : ℝ) * 1 :=
                    mul_le_mul h2div hy_div
                      (mul_nonneg (inv_nonneg.mpr hM1_pos.le) (by linarith)) (by norm_num)
              _ = 1 / 2 := mul_one _
          linarith [Real.pi_gt_three]
        have hsin := Real.mul_le_sin harg_nn harg_le
        have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
          linarith [Real.pi_lt_four]
        have hsin_lb : (2 : ℝ) ^ (r : ℕ) * δ₂ * (M / 2) ≤
            |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))| := by
          have h1 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (r : ℕ) * (δ₂ * M)) ≤
              (2 / Real.pi) * ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y)) := by
            have hy' : (2 : ℝ) ^ (r : ℕ) * (δ₂ * M) ≤ (2 : ℝ) ^ (r : ℕ) * (δ₂ * y) := by
              gcongr
            exact mul_le_mul h2pi hy' (by positivity) (by positivity)
          have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (r : ℕ) * (δ₂ * M)) ≤
              Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y)) := le_trans h1 hsin
          linarith [le_abs_self (Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y)))]
        have hlhs_nn : 0 ≤ (2 : ℝ) ^ (r : ℕ) * δ₂ * (M / 2) := by positivity
        calc
          ((2 : ℝ) ^ (r : ℕ) * δ₂) ^ 2 * (M / 2) ^ 2
              = ((2 : ℝ) ^ (r : ℕ) * δ₂ * (M / 2)) ^ 2 := by ring
          _ ≤ |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))| ^ 2 :=
                sq_le_sq' (by linarith [abs_nonneg (Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y)))])
                  hsin_lb
      calc
        (1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) * P * (M / 2) ^ (2 * k)
            = ((1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2)) * (P * (M / 2) ^ (2 * k)) := by ring
        _ ≤ gaussianPDFReal 0 1 y * (tmSinSum k (δ₂ * y)) ^ 2 :=
              mul_le_mul hpdf_lb htm_lb (by positivity)
                (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)
    have hint_rhs : IntegrableOn
        (fun y : ℝ ↦ gaussianPDFReal 0 1 y * (tmSinSum k (δ₂ * y)) ^ 2)
        (Set.Icc M (M + 1)) volume := by
      refine Continuous.integrableOn_Icc ?_
      have hc1 : Continuous (gaussianPDFReal 0 1) := by
        rw [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
      exact hc1.mul (by fun_prop)
    have hmon := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_rhs measurableSet_Icc hconst_le
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      show M + 1 - M = 1 by ring, ENNReal.toReal_ofReal (by norm_num), one_mul] at hmon
    linarith
  have hEB_pos : 0 < EB := lt_of_lt_of_le (by positivity) hEB_lb
  have hpt_ub : ∀ y : ℝ, (tmSinSum k (δ₂ * y)) ^ 2 ≤ P * y ^ (2 * k) := fun y ↦ by
    rw [← sq_abs (tmSinSum k (δ₂ * y)), (tm_trig_prod k _).2 hk_odd |>.2, mul_pow,
      ← pow_mul, mul_comm k 2, ← Finset.prod_pow]
    dsimp only [P]
    have hpow_prod : y ^ (2 * k) = ∏ _r : Fin k, y ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [mul_assoc, hpow_prod, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun r _ ↦ ?_) (by positivity)
    have hs := Real.abs_sin_le_abs (x := (2 : ℝ) ^ (r : ℕ) * (δ₂ * y))
    calc
      |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y))| ^ 2
          ≤ |(2 : ℝ) ^ (r : ℕ) * (δ₂ * y)| ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * y)))]) hs
      _ = ((2 : ℝ) ^ (r : ℕ) * δ₂) ^ 2 * y ^ 2 := by rw [sq_abs]; ring
  have hP_eq : P = (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) * (M + 1) ^ (-(2 * k : ℤ)) := by
    dsimp only [P, δ₂]
    have hprod_split :
        ∏ r : Fin k, ((2 : ℝ) ^ (r : ℕ) * (1 / ((2 : ℝ) ^ k * (M + 1)))) ^ 2 =
          ((2 : ℝ) ^ (∑ r : Fin k, (r : ℕ))) ^ 2 *
            ((2 : ℝ) ^ (k * (k * 2)))⁻¹ * ((M + 1) ^ (2 * k))⁻¹ := by
      have hterm : ∀ r : Fin k,
          ((2 : ℝ) ^ (r : ℕ) * (1 / ((2 : ℝ) ^ k * (M + 1)))) ^ 2 =
            ((2 : ℝ) ^ (r : ℕ)) ^ 2 * (((2 : ℝ) ^ k)⁻¹ ^ 2 * ((M + 1)⁻¹ ^ 2)) := fun r ↦ by
        rw [one_div, mul_inv]; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
        Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
        mul_comm 2 k, ← mul_assoc]
    rw [hprod_split]
    have hsum_r : ∑ r : Fin k, (r : ℕ) = k * (k - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ r) k, Finset.sum_range_id]
    have h2sum : 2 * ∑ r : Fin k, (r : ℕ) = k * (k - 1) := by
      rw [hsum_r]
      obtain ⟨t, ht⟩ := Nat.even_mul_pred_self k
      omega
    have h2pos : (2 : ℝ) ≠ 0 := by norm_num
    have hcast_kk : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
    have hcast_2k : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
    rw [← pow_mul, mul_comm (∑ r : Fin k, (r : ℕ)) 2, h2sum,
      ← hcast_kk, zpow_neg, zpow_natCast, ← hcast_2k, zpow_neg, zpow_natCast]
    have hcancel :
        (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (k * (k - 1)) * ((2 : ℝ) ^ (k * (k * 2)))⁻¹ =
          ((2 : ℝ) ^ (k * (k - 1)))⁻¹ := by
      have hexp : 2 * k + k * (k - 1) + k * (k - 1) = k * (k * 2) := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      rw [← pow_add]
      refine eq_inv_of_mul_eq_one_left ?_
      calc
        (2 : ℝ) ^ (2 * k + k * (k - 1)) * ((2 : ℝ) ^ (k * (k * 2)))⁻¹ *
            (2 : ℝ) ^ (k * (k - 1))
            = (2 : ℝ) ^ (2 * k + k * (k - 1) + k * (k - 1)) *
                ((2 : ℝ) ^ (k * (k * 2)))⁻¹ := by rw [pow_add]; ring
        _ = (2 : ℝ) ^ (k * (k * 2)) * ((2 : ℝ) ^ (k * (k * 2)))⁻¹ := by rw [hexp]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ h2pos)
    rw [← mul_assoc, ← mul_assoc, hcancel]
  have hEB_ub : EB ≤ (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) := by
    have hint_pow : Integrable (fun y : ℝ ↦ y ^ (2 * k)) (gaussianReal 0 1) := by
      have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
        ((2 * k : ℕ) : NNReal)).integrable_norm_rpow (by norm_num; omega) ENNReal.coe_ne_top
      have hfun : (fun x : ℝ ↦ ‖id x‖ ^ ((((2 * k : ℕ) : NNReal) : ENNReal).toReal)) =
          fun y : ℝ ↦ y ^ (2 * k) := by
        ext y
        have hcast : ((((2 * k : ℕ) : NNReal) : ENNReal).toReal) = ((2 * k : ℕ) : ℝ) := by
          norm_cast
        rw [hcast, id_eq, Real.norm_eq_abs, Real.rpow_natCast, Even.pow_abs (even_two_mul k)]
      rwa [hfun] at h
    have hm := integral_mono htm_int (hint_pow.const_mul P) hpt_ub
    rw [integral_const_mul] at hm
    have hmom : ∫ y : ℝ, y ^ (2 * k) ∂(gaussianReal 0 1) = ((2 * k - 1).doubleFactorial : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
    rw [hmom, hP_eq] at hm
    have hdf := doubleFactorial_two_mul_sub_one_le k
    have hMle : (2 * (k : ℝ)) ^ k ≤ (M + 1) ^ (2 * k) := by
      rw [← hM_sq, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (sq_le_sq' (by linarith) (by linarith)) k
    have hcast_2k : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by push_cast; rfl
    have hfac : (M + 1) ^ (-(2 * k : ℤ)) * ((2 * k - 1).doubleFactorial : ℝ) ≤ 1 := by
      rw [← hcast_2k, zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_trans hdf hMle
    calc
      EB ≤ (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) * (M + 1) ^ (-(2 * k : ℤ)) *
          ((2 * k - 1).doubleFactorial : ℝ) := hm
      _ = (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) *
          ((M + 1) ^ (-(2 * k : ℤ)) * ((2 * k - 1).doubleFactorial : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) := mul_one _
  have htail : ∀ y : ℝ, |y| ≤ R → (tmSinSum k (δ₂ * y)) ^ 2 ≤ (1 / 500 : ℝ) * EB := fun y hy ↦ by
    have h1 : (tmSinSum k (δ₂ * y)) ^ 2 ≤ P * R ^ (2 * k) := by
      refine le_trans (hpt_ub y) (mul_le_mul_of_nonneg_left ?_ hP_pos.le)
      rw [← Even.pow_abs (even_two_mul k)]
      exact pow_le_pow_left₀ (abs_nonneg y) hy (2 * k)
    have hexp_ub : Real.exp ((M + 1) ^ 2 / 2) ≤ (9 : ℝ) ^ k := by
      have hM_ge4 : 4 ≤ M := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hk9' : (9 : ℝ) ≤ k := by exact_mod_cast hk9
        linarith
      have harg : (M + 1) ^ 2 / 2 ≤ 2 * (k : ℝ) := by
        have : (M + 1) ^ 2 = 2 * (k : ℝ) + 2 * M + 1 := by linarith [hM_sq]
        have h2M : 2 * M + 1 ≤ M ^ 2 := by nlinarith
        linarith
      have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2_lt9 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      calc
        Real.exp ((M + 1) ^ 2 / 2) ≤ Real.exp (2 * (k : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp 2) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ 9 ^ k := pow_le_pow_left₀ (Real.exp_pos 2).le he2_lt9 k
    have hratio : 3 * Real.exp ((M + 1) ^ 2 / 2) * (2 * R / M) ^ (2 * k) ≤ 1 / 500 := by
      have hsq_eq : (2 * R / M) ^ (2 * k) = (2 * R ^ 2 / (k : ℝ)) ^ k := by
        rw [pow_mul]
        congr 1
        rw [div_pow, mul_pow, hM_sq]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk0]
      rw [hsq_eq]
      have hbase : 9 * (2 * R ^ 2 / (k : ℝ)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      have hpow9 : (9 : ℝ) ^ k * (2 * R ^ 2 / (k : ℝ)) ^ k ≤ (1 / 4 : ℝ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbase k
      have h4k : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ 9 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk9
      calc
        3 * Real.exp ((M + 1) ^ 2 / 2) * (2 * R ^ 2 / (k : ℝ)) ^ k
            ≤ 3 * ((9 : ℝ) ^ k * (2 * R ^ 2 / (k : ℝ)) ^ k) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp_ub (by positivity)) (by norm_num)
        _ ≤ 3 * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow9 (by norm_num)
        _ ≤ 3 * (1 / 4 : ℝ) ^ 9 := mul_le_mul_of_nonneg_left h4k (by norm_num)
        _ ≤ 1 / 500 := by norm_num
    have hcancel :
        P * R ^ (2 * k) =
          (3 * Real.exp ((M + 1) ^ 2 / 2) * (2 * R / M) ^ (2 * k)) *
            ((1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) * P * (M / 2) ^ (2 * k)) := by
      have hexp_c : Real.exp ((M + 1) ^ 2 / 2) * Real.exp (-(M + 1) ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show (M + 1) ^ 2 / 2 + -(M + 1) ^ 2 / 2 = 0 by ring, Real.exp_zero]
      have hM_c : (2 * R / M) ^ (2 * k) * (M / 2) ^ (2 * k) = R ^ (2 * k) := by
        rw [← mul_pow]
        congr 1
        field_simp [hM_pos.ne']
      calc
        P * R ^ (2 * k) = P * ((2 * R / M) ^ (2 * k) * (M / 2) ^ (2 * k)) * 1 := by
          rw [hM_c, mul_one]
        _ = P * ((2 * R / M) ^ (2 * k) * (M / 2) ^ (2 * k)) *
            (Real.exp ((M + 1) ^ 2 / 2) * Real.exp (-(M + 1) ^ 2 / 2)) := by rw [hexp_c]
        _ = (3 * Real.exp ((M + 1) ^ 2 / 2) * (2 * R / M) ^ (2 * k)) *
            ((1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) * P * (M / 2) ^ (2 * k)) := by ring
    calc
      (tmSinSum k (δ₂ * y)) ^ 2 ≤ P * R ^ (2 * k) := h1
      _ = (3 * Real.exp ((M + 1) ^ 2 / 2) * (2 * R / M) ^ (2 * k)) *
            ((1 / 3 : ℝ) * Real.exp (-(M + 1) ^ 2 / 2) * P * (M / 2) ^ (2 * k)) := hcancel
      _ ≤ (1 / 500 : ℝ) * EB := mul_le_mul hratio hEB_lb (by positivity) (by norm_num)
  exact ⟨hEB_pos, hEB_ub, htail⟩

end MomentBounds

end Papers.arxiv_2311_04686
