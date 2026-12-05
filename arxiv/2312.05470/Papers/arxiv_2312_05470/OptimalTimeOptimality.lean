/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_05470.OptimalTime

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimal Reference Time for the RCMC Method: Calculus and Global Optimality

Develops the inverse-function calculus, smoothness, first- and second-derivative stationary-point
characterization, strict global minimality, uniqueness, and concrete witness for the optimal
reference time $t^* = \ln 2 / \sqrt{ab}$ minimizing the minimax objective `optimalErrorObj a b`
defined in `Papers.arxiv_2312_05470.OptimalTime`.

## Main declarations

- **Inverse relation, continuity, and calculus identities**:
  `Papers.arxiv_2312_05470.timeOfLambda`,
  `Papers.arxiv_2312_05470.strictMonoOn_timeOfLambda`,
  `Papers.arxiv_2312_05470.hasDerivAt_timeOfLambda`,
  `Papers.arxiv_2312_05470.strictMonoOn_optimalLambda`,
  `Papers.arxiv_2312_05470.continuousAt_optimalLambda`,
  `Papers.arxiv_2312_05470.continuousOn_optimalLambda`,
  `Papers.arxiv_2312_05470.optimalLambdaDeriv`,
  `Papers.arxiv_2312_05470.hasDerivAt_optimalLambda`,
  `Papers.arxiv_2312_05470.exp_mul_optimalLambda_deriv_eq`,
  `Papers.arxiv_2312_05470.hasDerivAt_optimalErrorObj`,
  `Papers.arxiv_2312_05470.deriv_optimalErrorObj_eq`.
- **Global strict minimality and uniqueness**:
  `Papers.arxiv_2312_05470.optimalLambda_optimalTime`,
  `Papers.arxiv_2312_05470.optimalErrorObj_optimalTime`,
  `Papers.arxiv_2312_05470.optimalErrorObj_sub_optimalTime_eq`,
  `Papers.arxiv_2312_05470.optimalErrorObj_optimalTime_le`,
  `Papers.arxiv_2312_05470.optimalErrorObj_le_optimalTime_iff`,
  `Papers.arxiv_2312_05470.optimalErrorObj_lt_of_ne`,
  `Papers.arxiv_2312_05470.isLeast_optimalErrorObj`.
- **Stationary-point test and concrete witness**:
  `Papers.arxiv_2312_05470.optimalLambdaDeriv_optimalTime`,
  `Papers.arxiv_2312_05470.optimalLambdaDeriv_optimalTime_pos`,
  `Papers.arxiv_2312_05470.deriv_optimalErrorObj_optimalTime`,
  `Papers.arxiv_2312_05470.deriv_optimalErrorObj_eq_zero_iff`,
  `Papers.arxiv_2312_05470.hasDerivAt_deriv_optimalErrorObj_optimalTime`,
  `Papers.arxiv_2312_05470.deriv_deriv_optimalErrorObj_optimalTime_pos`,
  `Papers.arxiv_2312_05470.optimalTime_one_four`,
  `Papers.arxiv_2312_05470.optimalErrorObj_one_four_optimalTime`,
  `Papers.arxiv_2312_05470.one_lt_optimalErrorObj_one_four_zero`,
  `Papers.arxiv_2312_05470.deriv_deriv_optimalErrorObj_one_four_optimalTime`.

## Source correspondence

- `main.tex`:
  - : `Papers.arxiv_2312_05470.optimalErrorObj_optimalTime_le`,
    `Papers.arxiv_2312_05470.optimalErrorObj_le_optimalTime_iff`.
- `supplement.tex`,
  Section :
  -  and `\dot{f}` display:
    `Papers.arxiv_2312_05470.hasDerivAt_optimalErrorObj`,
    `Papers.arxiv_2312_05470.exp_mul_optimalLambda_deriv_eq`,
    `Papers.arxiv_2312_05470.deriv_optimalErrorObj_optimalTime`.
  - : `Papers.arxiv_2312_05470.optimalLambdaDeriv`,
    `Papers.arxiv_2312_05470.hasDerivAt_optimalLambda`,
    `Papers.arxiv_2312_05470.optimalLambdaDeriv_optimalTime`,
    `Papers.arxiv_2312_05470.optimalLambdaDeriv_optimalTime_pos`.
  - Global optimality of $t^*$: `Papers.arxiv_2312_05470.optimalLambda_optimalTime`,
    `Papers.arxiv_2312_05470.optimalErrorObj_optimalTime`,
    `Papers.arxiv_2312_05470.optimalErrorObj_optimalTime_le`,
    `Papers.arxiv_2312_05470.optimalErrorObj_le_optimalTime_iff`,
    `Papers.arxiv_2312_05470.optimalErrorObj_lt_of_ne`,
    `Papers.arxiv_2312_05470.isLeast_optimalErrorObj`.

## Formalization notes

1. In `supplement.tex` (Section ), the prose after
    cites `\eqref{eq:dot-f}` as the equation giving
   $\dot{f}(t^*) = \frac{1}{2}(a / \lambda^*(t^*)^2 - 1 / b)\dot{\lambda}^*(t^*) = 0$, whereas
    is placed on the preceding equation obtained by differentiating
   .
2. In `supplement.tex`, the second-derivative calculation at $t^*$ writes
   $\ddot{f}(t^*) = -a\dot{\lambda}^*(t^*) / \lambda^*(t^*)^3 + \frac{1}{2}(a / \lambda^*(t^*)^2
   - 1 / b)\ddot{\lambda}^*(t^*) = -a\dot{\lambda}^*(t^*) / \lambda^*(t^*)^3$, omitting the
   second factor $\dot{\lambda}^*(t^*)$ from differentiating $\lambda^*(t)^{-2}$. The exact second
   derivative is $-a (\dot{\lambda}^*(t^*))^2 / \lambda^*(t^*)^3 > 0$, formalized in
   `Papers.arxiv_2312_05470.hasDerivAt_deriv_optimalErrorObj_optimalTime` and
   `Papers.arxiv_2312_05470.deriv_deriv_optimalErrorObj_optimalTime_pos`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2312_05470

/-! ### 0. Internal Algebra Helpers -/

private lemma div_lt_div_of_pos_of_neg {a x y : ℝ} (ha : 0 < a) (hx : x < 0) (hy : y < 0)
    (hxy : x < y) : a / y < a / x := by
  have hinv : (-x)⁻¹ < (-y)⁻¹ :=
    (inv_lt_inv₀ (neg_pos.mpr hx) (neg_pos.mpr hy)).2 (neg_lt_neg hxy)
  have hmul : a * (-x)⁻¹ < a * (-y)⁻¹ := mul_lt_mul_of_pos_left hinv ha
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linarith [show a * y⁻¹ = -(a * (-y)⁻¹) by ring, show a * x⁻¹ = -(a * (-x)⁻¹) by ring]

private lemma div_sqrt_mul_eq_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / Real.sqrt (a * b) = Real.sqrt (a / b) := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
  rw [Real.sq_sqrt ha.le]

private lemma sqrt_mul_div_eq_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) / b = Real.sqrt (a / b) := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
  field_simp [(Real.sqrt_pos.mpr hb).ne']
  rw [Real.sq_sqrt hb.le]

/-! ### 4. Inverse Relation `timeOfLambda`, Continuity, and Calculus Identities -/

/-- Inverse time-parameterization $\lambda \mapsto \frac{1}{\lambda}\ln(\frac{1}{2}
(a / \lambda - \lambda / b + 1))$ solving $\alpha_t(\lambda) = \beta_t(\lambda)$ for $t$. -/
noncomputable def timeOfLambda (a b lam : ℝ) : ℝ :=
  Real.log ((1 / 2 : ℝ) * (a / lam - lam / b + 1)) / lam

/-- Defining equation for `Papers.arxiv_2312_05470.timeOfLambda`. -/
theorem timeOfLambda_def (a b lam : ℝ) :
    timeOfLambda a b lam = Real.log ((1 / 2 : ℝ) * (a / lam - lam / b + 1)) / lam := by rfl

/-- Derivative formula $\dot{\lambda}^*(t)$ of `optimalLambda a b` with respect to `t`. -/
noncomputable def optimalLambdaDeriv (a b t : ℝ) : ℝ :=
  -(optimalLambda a b t) ^ 2 /
    (t * optimalLambda a b t +
      (1 / 2 : ℝ) * (a / optimalLambda a b t + optimalLambda a b t / b) *
        Real.exp (-t * optimalLambda a b t))

/-- Defining equation for `Papers.arxiv_2312_05470.optimalLambdaDeriv`. -/
theorem optimalLambdaDeriv_def (a b t : ℝ) :
    optimalLambdaDeriv a b t =
      -(optimalLambda a b t) ^ 2 /
        (t * optimalLambda a b t +
          (1 / 2 : ℝ) * (a / optimalLambda a b t + optimalLambda a b t / b) *
            Real.exp (-t * optimalLambda a b t)) := by rfl

/-- On $\lambda = \lambda^*(t)$, the argument of the logarithm in `timeOfLambda` is positive. -/
theorem expMatch_pos_of_optimalLambda {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    0 < (1 / 2 : ℝ) * (a / optimalLambda a b t - optimalLambda a b t / b + 1) := by
  rw [← exp_optimalTime_mul_optimalLambda_eq ha hb ht]; exact Real.exp_pos _

/-- `timeOfLambda a b` is a left inverse of `optimalLambda a b` on `0 ≤ t`. -/
theorem timeOfLambda_optimalLambda {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    timeOfLambda a b (optimalLambda a b t) = t := by
  rw [timeOfLambda_def, ← exp_optimalTime_mul_optimalLambda_eq ha hb ht, Real.log_exp]
  exact mul_div_cancel_right₀ t (optimalLambda_ne_zero ha hb ht)

/-- When $\lambda < 0$ and $0 < a / \lambda - \lambda / b + 1$, `timeOfLambda a b lam` solves
`errorDiff a b t lam = 0`. -/
theorem errorDiff_timeOfLambda_eq_zero {a b lam : ℝ} (hlam : lam < 0)
    (hpos : 0 < a / lam - lam / b + 1) :
    errorDiff a b (timeOfLambda a b lam) lam = 0 := by
  rw [errorDiff_eq, timeOfLambda_def, div_mul_cancel₀ _ hlam.ne, Real.exp_log (by linarith)]
  ring

/-- When $\lambda < 0$ and $0 < a / \lambda - \lambda / b + 1 \le 2$, `0 ≤ timeOfLambda a b lam`. -/
theorem timeOfLambda_nonneg {a b lam : ℝ} (hlam : lam < 0)
    (hpos : 0 < a / lam - lam / b + 1) (hle : a / lam - lam / b + 1 ≤ 2) :
    0 ≤ timeOfLambda a b lam :=
  div_nonneg_of_nonpos (Real.log_nonpos (by linarith) (by linarith)) hlam.le

/-- When $\lambda < 0$ and $0 < a / \lambda - \lambda / b + 1 < 2$, `0 < timeOfLambda a b lam`. -/
theorem timeOfLambda_pos {a b lam : ℝ} (hlam : lam < 0)
    (hpos : 0 < a / lam - lam / b + 1) (hlt : a / lam - lam / b + 1 < 2) :
    0 < timeOfLambda a b lam :=
  div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hlam

/-- `optimalLambda a b` is a left inverse of `timeOfLambda a b` on the admissible negative
interval `{lam < 0 | 0 < a / lam - lam / b + 1 ≤ 2}`. -/
theorem optimalLambda_timeOfLambda {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam < 0)
    (hpos : 0 < a / lam - lam / b + 1) (hle : a / lam - lam / b + 1 ≤ 2) :
    optimalLambda a b (timeOfLambda a b lam) = lam :=
  (eq_optimalLambda_of_errorDiff_eq_zero ha hb (timeOfLambda_nonneg hlam hpos hle) hlam
    (errorDiff_timeOfLambda_eq_zero hlam hpos)).symm

/-- `timeOfLambda a b` is strictly increasing on
`{lam : ℝ | lam < 0 ∧ 0 < a / lam - lam / b + 1 ∧ a / lam - lam / b + 1 ≤ 2}`. -/
theorem strictMonoOn_timeOfLambda {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (timeOfLambda a b)
      {lam : ℝ | lam < 0 ∧ 0 < a / lam - lam / b + 1 ∧ a / lam - lam / b + 1 ≤ 2} := by
  rintro x ⟨hx_neg, hx_pos, hx_le⟩ y ⟨hy_neg, hy_pos, _⟩ hxy
  rw [timeOfLambda_def, timeOfLambda_def]
  have hpsi_lt : (1 / 2 : ℝ) * (a / y - y / b + 1) < (1 / 2 : ℝ) * (a / x - x / b + 1) := by
    have h1 := div_lt_div_of_pos_of_neg ha hx_neg hy_neg hxy
    have h2 : -(y / b) < -(x / b) := by
      rw [← neg_div, ← neg_div]; exact div_lt_div_of_pos_right (neg_lt_neg hxy) hb
    linarith
  have hlog_lt := Real.log_lt_log (by linarith) hpsi_lt
  have hnlog_nonneg : 0 ≤ -Real.log ((1 / 2 : ℝ) * (a / x - x / b + 1)) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have hinv_le : (-x)⁻¹ < (-y)⁻¹ :=
    (inv_lt_inv₀ (neg_pos.mpr hx_neg) (neg_pos.mpr hy_neg)).2 (neg_lt_neg hxy)
  have hmul :
      (-Real.log ((1 / 2 : ℝ) * (a / x - x / b + 1))) * (-x)⁻¹ <
        (-Real.log ((1 / 2 : ℝ) * (a / y - y / b + 1))) * (-y)⁻¹ :=
    (mul_le_mul_of_nonneg_left hinv_le.le hnlog_nonneg).trans_lt
      (mul_lt_mul_of_pos_right (neg_lt_neg hlog_lt) (inv_pos.mpr (neg_pos.mpr hy_neg)))
  simpa [div_eq_mul_inv, neg_div] using hmul

/-- Derivative of `timeOfLambda a b` at any `lam < 0` with `0 < a / lam - lam / b + 1`. -/
theorem hasDerivAt_timeOfLambda {a b lam : ℝ} (hlam : lam < 0)
    (hpos : 0 < a / lam - lam / b + 1) :
    HasDerivAt (timeOfLambda a b)
      (((1 / 2 : ℝ) * (-a / lam ^ 2 - 1 / b) /
          ((1 / 2 : ℝ) * (a / lam - lam / b + 1)) * lam -
          Real.log ((1 / 2 : ℝ) * (a / lam - lam / b + 1))) / lam ^ 2) lam := by
  have hinv : HasDerivAt (fun x : ℝ ↦ a / x) (-a / lam ^ 2) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hlam.ne).const_mul a
  have hlin : HasDerivAt (fun x : ℝ ↦ x / b) (1 / b) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id lam).div_const b
  have harg : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (a / x - x / b + 1))
      ((1 / 2 : ℝ) * (-a / lam ^ 2 - 1 / b)) lam := by
    simpa using ((hinv.sub hlin).add_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
  have hdiv := (harg.log (by linarith)).div (hasDerivAt_id lam) hlam.ne
  convert hdiv using 1
  · ext x; simp [timeOfLambda_def]
  · simp only [id_eq, mul_one]

/-- Evaluation of `timeOfLambda a b` at `-Real.sqrt (a * b)` yields `optimalTime a b`. -/
theorem timeOfLambda_neg_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    timeOfLambda a b (-Real.sqrt (a * b)) = optimalTime a b := by
  have hsq : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  have harg : a / (-Real.sqrt (a * b)) - (-Real.sqrt (a * b)) / b + 1 = 1 := by
    field_simp [hsq]; rw [Real.sq_sqrt (mul_pos ha hb).le]; ring
  rw [timeOfLambda_def, harg, mul_one, one_div, Real.log_inv, optimalTime_def]
  ring

/-- Derivative of `timeOfLambda a b` at `-Real.sqrt (a * b)`. -/
theorem hasDerivAt_timeOfLambda_neg_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (timeOfLambda a b) ((2 * Real.sqrt (a / b) + Real.log 2) / (a * b))
      (-Real.sqrt (a * b)) := by
  have hsab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have harg : a / (-Real.sqrt (a * b)) - (-Real.sqrt (a * b)) / b + 1 = 1 := by
    field_simp [hsab.ne']; rw [Real.sq_sqrt (mul_pos ha hb).le]; ring
  have hd := hasDerivAt_timeOfLambda (neg_lt_zero.mpr hsab) (by rw [harg]; norm_num)
  rw [harg] at hd
  convert hd using 1
  rw [mul_one, one_div, Real.log_inv, neg_sq, Real.sq_sqrt (mul_pos ha hb).le,
    ← sqrt_mul_div_eq_sqrt_div ha hb]
  field_simp [ha.ne', hb.ne']; ring

/-- The crossing root `optimalLambda a b` is strictly increasing on `Set.Ici 0`. -/
theorem strictMonoOn_optimalLambda {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (optimalLambda a b) (Set.Ici 0) := by
  intro t1 ht1 t2 ht2 hlt
  by_contra hge
  have hle : optimalLambda a b t2 ≤ optimalLambda a b t1 := le_of_not_gt hge
  have hneg1 := optimalLambda_neg ha hb ht1
  have hneg2 := optimalLambda_neg ha hb ht2
  have hpsi :
      (1 / 2 : ℝ) * (a / optimalLambda a b t1 - optimalLambda a b t1 / b + 1) ≤
        (1 / 2 : ℝ) * (a / optimalLambda a b t2 - optimalLambda a b t2 / b + 1) := by
    have h1 : a / optimalLambda a b t1 ≤ a / optimalLambda a b t2 := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]
      · exact (div_lt_div_of_pos_of_neg ha hneg2 hneg1 hlt').le
    have h2 : -(optimalLambda a b t1 / b) ≤ -(optimalLambda a b t2 / b) := by
      rw [← neg_div, ← neg_div]; exact div_le_div_of_nonneg_right (neg_le_neg hle) hb.le
    linarith
  have hexp_lt : Real.exp (t2 * optimalLambda a b t2) < Real.exp (t1 * optimalLambda a b t1) :=
    Real.exp_lt_exp.mpr ((mul_le_mul_of_nonneg_left hle ht2).trans_lt
      (mul_lt_mul_of_neg_right hlt hneg1))
  rw [exp_optimalTime_mul_optimalLambda_eq ha hb ht1,
    exp_optimalTime_mul_optimalLambda_eq ha hb ht2] at hexp_lt
  linarith

private lemma exists_timeOfLambda_gt {a b t ε : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hε : 0 < ε) : ∃ t_hi > t, optimalLambda a b t_hi < optimalLambda a b t + ε := by
  set lam0 := optimalLambda a b t
  have hneg0 : lam0 < 0 := optimalLambda_neg ha hb ht
  have hexp0_eq := exp_optimalTime_mul_optimalLambda_eq ha hb ht
  have hexp_le : Real.exp (t * lam0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hneg0.le)
  have hpsi_cont : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (a / x - x / b + 1)) lam0 := by
    fun_prop (disch := exact hneg0.ne)
  have hev : ∀ᶠ x in 𝓝 lam0, x < 0 ∧ 0 < a / x - x / b + 1 := by
    refine (eventually_lt_nhds hneg0).and ?_
    have h1 : ∀ᶠ x in 𝓝 lam0, 0 < (1 / 2 : ℝ) * (a / x - x / b + 1) :=
      hpsi_cont.eventually (lt_mem_nhds (by dsimp only; rw [← hexp0_eq]; exact Real.exp_pos _))
    filter_upwards [h1] with x hx1; linarith
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp hev
  set η := min ε δ1 / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_δ1 : η < δ1 := (div_lt_self (lt_min hε hδ1_pos) one_lt_two).trans_le (min_le_right _ _)
  have hη_lt_ε : η < ε := (div_lt_self (lt_min hε hδ1_pos) one_lt_two).trans_le (min_le_left _ _)
  set lam_hi := lam0 + η
  have hhi_spec := hδ1 (y := lam_hi)
    (by simpa [lam_hi, Real.dist_eq, abs_of_pos hη_pos] using hη_lt_δ1)
  have hpsi_hi_lt : (1 / 2 : ℝ) * (a / lam_hi - lam_hi / b + 1) < 1 := by
    have h1 := div_lt_div_of_pos_of_neg ha hneg0 hhi_spec.1 (by linarith)
    have h2 : -(lam_hi / b) < -(lam0 / b) := by
      rw [← neg_div, ← neg_div]; exact div_lt_div_of_pos_right (neg_lt_neg (by linarith)) hb
    linarith
  set t_hi := timeOfLambda a b lam_hi
  have ht_hi_pos : 0 < t_hi := timeOfLambda_pos hhi_spec.1 hhi_spec.2 (by linarith)
  have hlam_thi : optimalLambda a b t_hi = lam_hi :=
    optimalLambda_timeOfLambda ha hb hhi_spec.1 hhi_spec.2 (by linarith)
  have ht_hi_gt : t < t_hi := by
    by_contra hle
    have hm := (strictMonoOn_optimalLambda ha hb).monotoneOn ht_hi_pos.le ht (le_of_not_gt hle)
    rw [hlam_thi] at hm; linarith
  exact ⟨t_hi, ht_hi_gt, by rw [hlam_thi]; linarith⟩

private lemma exists_timeOfLambda_lt {a b t ε : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hε : 0 < ε) :
    ∃ t_lo, 0 < t_lo ∧ t_lo < t ∧ optimalLambda a b t - ε < optimalLambda a b t_lo := by
  set lam0 := optimalLambda a b t
  have hneg0 : lam0 < 0 := optimalLambda_neg ha hb ht.le
  have hexp0_eq := exp_optimalTime_mul_optimalLambda_eq ha hb ht.le
  have hexp_lt : Real.exp (t * lam0) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ht hneg0)
  have hpsi_cont : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (a / x - x / b + 1)) lam0 := by
    fun_prop (disch := exact hneg0.ne)
  have hev : ∀ᶠ x in 𝓝 lam0, x < 0 ∧ 0 < a / x - x / b + 1 ∧ a / x - x / b + 1 < 2 := by
    refine (eventually_lt_nhds hneg0).and ?_
    have h1 := hpsi_cont.eventually (lt_mem_nhds
      (by dsimp only; rw [← hexp0_eq]; exact Real.exp_pos _))
    have h2 := hpsi_cont.eventually (gt_mem_nhds (by dsimp only; rw [← hexp0_eq]; exact hexp_lt))
    filter_upwards [h1, h2] with x hx1 hx2; exact ⟨by linarith, by linarith⟩
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp hev
  set η := min ε δ1 / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_δ1 : η < δ1 := (div_lt_self (lt_min hε hδ1_pos) one_lt_two).trans_le (min_le_right _ _)
  have hη_lt_ε : η < ε := (div_lt_self (lt_min hε hδ1_pos) one_lt_two).trans_le (min_le_left _ _)
  set lam_lo := lam0 - η
  have hlo_spec := hδ1 (y := lam_lo)
    (by simpa [lam_lo, Real.dist_eq, abs_neg, abs_of_pos hη_pos] using hη_lt_δ1)
  set t_lo := timeOfLambda a b lam_lo
  have ht_lo_pos : 0 < t_lo := timeOfLambda_pos hlo_spec.1 hlo_spec.2.1 hlo_spec.2.2
  have hlam_tlo : optimalLambda a b t_lo = lam_lo :=
    optimalLambda_timeOfLambda ha hb hlo_spec.1 hlo_spec.2.1 hlo_spec.2.2.le
  have ht_lo_lt : t_lo < t := by
    by_contra hge
    have hm := (strictMonoOn_optimalLambda ha hb).monotoneOn ht.le ht_lo_pos.le (le_of_not_gt hge)
    rw [hlam_tlo] at hm; linarith
  exact ⟨t_lo, ht_lo_pos, ht_lo_lt, by rw [hlam_tlo]; linarith⟩

/-- Continuity of `optimalLambda a b` at every `t > 0`. -/
theorem continuousAt_optimalLambda {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ContinuousAt (optimalLambda a b) t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨t_lo, ht_lo_pos, ht_lo_lt, hlo⟩ := exists_timeOfLambda_lt ha hb ht hε
  obtain ⟨t_hi, ht_hi_gt, hhi⟩ := exists_timeOfLambda_gt ha hb ht.le hε
  refine ⟨min (t - t_lo) (t_hi - t), lt_min (sub_pos.mpr ht_lo_lt) (sub_pos.mpr ht_hi_gt), ?_⟩
  intro s hs
  rw [Real.dist_eq] at hs ⊢
  have hs_gt : t_lo < s := by linarith [(abs_lt.mp (hs.trans_le (min_le_left _ _))).1]
  have hs_lt : s < t_hi := by linarith [(abs_lt.mp (hs.trans_le (min_le_right _ _))).2]
  have hs_pos : 0 < s := ht_lo_pos.trans hs_gt
  have hm1 := strictMonoOn_optimalLambda ha hb ht_lo_pos.le hs_pos.le hs_gt
  have hm2 := strictMonoOn_optimalLambda ha hb hs_pos.le (ht.trans ht_hi_gt).le hs_lt
  rw [abs_lt]; constructor <;> linarith

/-- Continuity of `optimalLambda a b` on `Set.Ici 0`. -/
theorem continuousOn_optimalLambda {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (optimalLambda a b) (Set.Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨t_hi, ht_hi_pos, hhi⟩ := exists_timeOfLambda_gt ha hb le_rfl hε
    refine ⟨t_hi, ht_hi_pos, fun s hs_mem hs_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_mem] at hs_dist
    have hm1 := (strictMonoOn_optimalLambda ha hb).monotoneOn le_rfl hs_mem hs_mem
    have hm2 := strictMonoOn_optimalLambda ha hb hs_mem ht_hi_pos.le hs_dist
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · exact (continuousAt_optimalLambda ha hb ht_pos).continuousWithinAt

/-- The denominator in `optimalLambdaDeriv a b t` is strictly negative for `0 < a`, `0 < b`,
and `0 ≤ t`. -/
theorem optimalLambdaDeriv_denom_neg {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    t * optimalLambda a b t +
      (1 / 2 : ℝ) * (a / optimalLambda a b t + optimalLambda a b t / b) *
        Real.exp (-t * optimalLambda a b t) < 0 := by
  have hneg := optimalLambda_neg ha hb ht
  have h1 : t * optimalLambda a b t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hneg.le
  have h2 : a / optimalLambda a b t < 0 := div_neg_of_pos_of_neg ha hneg
  have h3 : optimalLambda a b t / b < 0 := div_neg_of_neg_of_pos hneg hb
  have hexp : 0 < Real.exp (-t * optimalLambda a b t) := Real.exp_pos _
  have h4 : (1 / 2 : ℝ) * (a / optimalLambda a b t + optimalLambda a b t / b) *
      Real.exp (-t * optimalLambda a b t) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (add_neg h2 h3)) hexp
  linarith

/-- For `0 < a`, `0 < b`, and `0 ≤ t`, `optimalLambdaDeriv a b t` is strictly positive. -/
theorem optimalLambdaDeriv_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    0 < optimalLambdaDeriv a b t := by
  rw [optimalLambdaDeriv_def]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero (optimalLambda_ne_zero ha hb ht)))
    (optimalLambdaDeriv_denom_neg ha hb ht)

/-- Derivative of `optimalLambda a b` at any `0 < t`. -/
theorem hasDerivAt_optimalLambda {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (optimalLambda a b) (optimalLambdaDeriv a b t) t := by
  set lam := optimalLambda a b t
  have hlam : lam < 0 := optimalLambda_neg ha hb ht.le
  have hpsi_eq := exp_optimalTime_mul_optimalLambda_eq ha hb ht.le
  have hpsi_pos : 0 < a / lam - lam / b + 1 := by
    have h := expMatch_pos_of_optimalLambda ha hb ht.le; linarith
  have hd_time := hasDerivAt_timeOfLambda hlam hpsi_pos
  set dT :=
    ((1 / 2 : ℝ) * (-a / lam ^ 2 - 1 / b) /
        ((1 / 2 : ℝ) * (a / lam - lam / b + 1)) * lam -
        Real.log ((1 / 2 : ℝ) * (a / lam - lam / b + 1))) / lam ^ 2
  have hdT_eq :
      dT = -(t * lam + (1 / 2 : ℝ) * (a / lam + lam / b) * Real.exp (-t * lam)) / lam ^ 2 := by
    have hlog : Real.log ((1 / 2 : ℝ) * (a / lam - lam / b + 1)) = t * lam := by
      rw [← hpsi_eq, Real.log_exp]
    have hexp_inv : (Real.exp (t * lam))⁻¹ = Real.exp (-t * lam) := by
      rw [← Real.exp_neg]; ring_nf
    change ((1 / 2 : ℝ) * (-a / lam ^ 2 - 1 / b) /
        ((1 / 2 : ℝ) * (a / lam - lam / b + 1)) * lam -
        Real.log ((1 / 2 : ℝ) * (a / lam - lam / b + 1))) / lam ^ 2 = _
    rw [hlog, ← hpsi_eq, div_eq_mul_inv ((1 / 2 : ℝ) * (-a / lam ^ 2 - 1 / b)), hexp_inv]
    field_simp [hlam.ne, hb.ne']; ring
  have hdT_pos : 0 < dT := by
    rw [hdT_eq]
    exact div_pos (neg_pos.mpr (optimalLambdaDeriv_denom_neg ha hb ht.le))
      (sq_pos_of_ne_zero hlam.ne)
  have hinv_deriv : HasDerivAt (optimalLambda a b) dT⁻¹ t := by
    refine hd_time.of_local_left_inverse (continuousAt_optimalLambda ha hb ht) hdT_pos.ne' ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact timeOfLambda_optimalLambda ha hb hs.le
  rwa [hdT_eq, inv_div, div_neg, ← neg_div, ← optimalLambdaDeriv_def] at hinv_deriv

/-- Differentiated exponential identity at `0 < t`:
$(\lambda^*(t) + t\dot{\lambda}^*(t)) e^{t\lambda^*(t)} =
\frac{1}{2}(-a\dot{\lambda}^*(t)/\lambda^*(t)^2 - \dot{\lambda}^*(t)/b)$. -/
theorem exp_mul_optimalLambda_deriv_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (optimalLambda a b t + t * optimalLambdaDeriv a b t) * Real.exp (t * optimalLambda a b t) =
      (1 / 2 : ℝ) *
        (-a * optimalLambdaDeriv a b t / (optimalLambda a b t) ^ 2 -
          optimalLambdaDeriv a b t / b) := by
  have hne := optimalLambda_ne_zero ha hb ht.le
  have hdenom := (optimalLambdaDeriv_denom_neg ha hb ht.le).ne
  have hexp_inv : Real.exp (t * optimalLambda a b t) * Real.exp (-t * optimalLambda a b t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [optimalLambdaDeriv_def]
  have hexp_ne : Real.exp (-t * optimalLambda a b t) ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (t * optimalLambda a b t) = (Real.exp (-t * optimalLambda a b t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h1]
  field_simp [hne, hdenom, hexp_ne]
  ring

/-- Derivative of `optimalErrorObj a b` at any `0 < t`. -/
theorem hasDerivAt_optimalErrorObj {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (optimalErrorObj a b)
      ((1 / 2 : ℝ) * (a / (optimalLambda a b t) ^ 2 - 1 / b) * optimalLambdaDeriv a b t) t := by
  have hlam := hasDerivAt_optimalLambda ha hb ht
  have hinv : HasDerivAt (fun s ↦ -a / optimalLambda a b s)
      (a * optimalLambdaDeriv a b t / (optimalLambda a b t) ^ 2) t := by
    convert (hlam.inv (optimalLambda_ne_zero ha hb ht.le)).const_mul (-a) using 1
    · ext s; simp [div_eq_mul_inv]
    · ring
  have hcomb : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * (-a / optimalLambda a b s - optimalLambda a b s / b + 1))
      ((1 / 2 : ℝ) * (a / (optimalLambda a b t) ^ 2 - 1 / b) * optimalLambdaDeriv a b t) t := by
    convert ((hinv.sub (hlam.div_const b)).add_const (1 : ℝ)).const_mul (1 / 2 : ℝ) using 1; ring
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs; exact optimalErrorObj_eq_half ha hb hs.le

/-- Exact formula for `deriv (optimalErrorObj a b) t` when `0 < t`. -/
theorem deriv_optimalErrorObj_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    deriv (optimalErrorObj a b) t =
      (1 / 2 : ℝ) * (a / (optimalLambda a b t) ^ 2 - 1 / b) * optimalLambdaDeriv a b t :=
  (hasDerivAt_optimalErrorObj ha hb ht).deriv

/-! ### 5. Global Strict Minimality, Uniqueness, and Exact Evaluation at `optimalTime` -/

/-- Exact value of `optimalLambda a b` at `t = optimalTime a b`. -/
theorem optimalLambda_optimalTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalLambda a b (optimalTime a b) = -Real.sqrt (a * b) := by
  have hsab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hexp : Real.exp (optimalTime a b * (-Real.sqrt (a * b))) = 1 / 2 := by
    rw [optimalTime_def, show Real.log 2 / Real.sqrt (a * b) * (-Real.sqrt (a * b)) = -Real.log 2
      by field_simp [hsab.ne'], Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hdiff : errorDiff a b (optimalTime a b) (-Real.sqrt (a * b)) = 0 := by
    rw [errorDiff_eq, hexp]
    field_simp [hsab.ne', hb.ne']; rw [Real.sq_sqrt (mul_pos ha hb).le]; ring
  exact (eq_optimalLambda_of_errorDiff_eq_zero ha hb (optimalTime_pos ha hb).le
    (neg_lt_zero.mpr hsab) hdiff).symm

/-- Exact minimax value $f(t^*) = \sqrt{a / b} + \frac{1}{2}$ at $t^* = \ln 2 / \sqrt{ab}$. -/
theorem optimalErrorObj_optimalTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalErrorObj a b (optimalTime a b) = Real.sqrt (a / b) + 1 / 2 := by
  rw [optimalErrorObj_eq_half ha hb (optimalTime_pos ha hb).le, optimalLambda_optimalTime ha hb]
  rw [neg_div_neg_eq, div_sqrt_mul_eq_sqrt_div ha hb, neg_div, sqrt_mul_div_eq_sqrt_div ha hb]
  ring

/-- Exact AM–GM excess identity:
$f(t) - f(t^*) = \frac{1}{2}(\sqrt{a / (-\lambda^*(t))} - \sqrt{(-\lambda^*(t)) / b})^2$. -/
theorem optimalErrorObj_sub_optimalTime_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalErrorObj a b t - optimalErrorObj a b (optimalTime a b) =
      (1 / 2 : ℝ) *
        (Real.sqrt (a / -optimalLambda a b t) - Real.sqrt (-optimalLambda a b t / b)) ^ 2 := by
  have hnlam : 0 < -optimalLambda a b t := neg_pos.mpr (optimalLambda_neg ha hb ht)
  have h1 : 0 ≤ a / -optimalLambda a b t := (div_pos ha hnlam).le
  have h2 : 0 ≤ -optimalLambda a b t / b := (div_pos hnlam hb).le
  have hprod : Real.sqrt (a / -optimalLambda a b t) * Real.sqrt (-optimalLambda a b t / b) =
      Real.sqrt (a / b) := by
    rw [← Real.sqrt_mul h1, div_mul_div_cancel₀ hnlam.ne']
  rw [optimalErrorObj_eq_half ha hb ht, optimalErrorObj_optimalTime ha hb,
    sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, hprod,
    show -a / optimalLambda a b t = a / -optimalLambda a b t by rw [neg_div, div_neg]]
  ring

/-- Global minimality: $f(t^*) \le f(t)$ for every $t \ge 0$. -/
theorem optimalErrorObj_optimalTime_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalErrorObj a b (optimalTime a b) ≤ optimalErrorObj a b t := by
  have h := optimalErrorObj_sub_optimalTime_eq ha hb ht
  have hsq : 0 ≤ (1 / 2 : ℝ) *
      (Real.sqrt (a / -optimalLambda a b t) - Real.sqrt (-optimalLambda a b t / b)) ^ 2 := by
    positivity
  linarith

/-- Strict global uniqueness: for $t \ge 0$, $f(t) \le f(t^*)$ holds if and only if
$t = t^*$. -/
theorem optimalErrorObj_le_optimalTime_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalErrorObj a b t ≤ optimalErrorObj a b (optimalTime a b) ↔ t = optimalTime a b := by
  constructor
  · intro hle
    have hsub := optimalErrorObj_sub_optimalTime_eq ha hb ht
    have hsq_nonneg : 0 ≤
        (Real.sqrt (a / -optimalLambda a b t) - Real.sqrt (-optimalLambda a b t / b)) ^ 2 :=
      sq_nonneg _
    have hsqrt_eq :
        Real.sqrt (a / -optimalLambda a b t) = Real.sqrt (-optimalLambda a b t / b) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hnlam : 0 < -optimalLambda a b t := neg_pos.mpr (optimalLambda_neg ha hb ht)
    have hdiv_eq : a / -optimalLambda a b t = -optimalLambda a b t / b := by
      have h := congrArg (fun x ↦ x ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt (div_pos ha hnlam).le, Real.sq_sqrt (div_pos hnlam hb).le] at h
    have hsq_lam : (-optimalLambda a b t) ^ 2 = a * b := by
      rw [div_eq_div_iff hnlam.ne' hb.ne'] at hdiv_eq; rw [sq]; exact hdiv_eq.symm
    have hlam_eq : optimalLambda a b t = -Real.sqrt (a * b) := by
      have hn : -optimalLambda a b t = Real.sqrt (a * b) := by
        rw [← Real.sqrt_sq hnlam.le, hsq_lam]
      linarith
    rw [← timeOfLambda_optimalLambda ha hb ht, hlam_eq, timeOfLambda_neg_sqrt ha hb]
  · rintro rfl; exact le_rfl

/-- Strict global minimality: for any $t \ge 0$ with $t \ne t^*$, $f(t^*) < f(t)$. -/
theorem optimalErrorObj_lt_of_ne {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hne : t ≠ optimalTime a b) :
    optimalErrorObj a b (optimalTime a b) < optimalErrorObj a b t := by
  by_contra hle
  exact hne ((optimalErrorObj_le_optimalTime_iff ha hb ht).mp (le_of_not_gt hle))

/-- `optimalErrorObj a b` attains its least value on `Set.Ici 0` at `optimalTime a b`. -/
theorem isLeast_optimalErrorObj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsLeast (optimalErrorObj a b '' Set.Ici 0) (optimalErrorObj a b (optimalTime a b)) :=
  ⟨⟨optimalTime a b, (optimalTime_pos ha hb).le, rfl⟩,
    fun _ ⟨_, ht, h⟩ ↦ h ▸ optimalErrorObj_optimalTime_le ha hb ht⟩

/-! ### 6. Stationary Point Characterization and Second-Derivative Test at `optimalTime` -/

/-- Exact value of $\dot{\lambda}^*(t^*) = \frac{ab}{2\sqrt{a/b} + \ln 2}$ at `optimalTime a b`. -/
theorem optimalLambdaDeriv_optimalTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalLambdaDeriv a b (optimalTime a b) = a * b / (2 * Real.sqrt (a / b) + Real.log 2) := by
  rw [optimalLambdaDeriv_def, optimalLambda_optimalTime ha hb, optimalTime_def]
  have hsab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hmul : Real.log 2 / Real.sqrt (a * b) * -Real.sqrt (a * b) = -Real.log 2 := by
    field_simp [hsab.ne']
  have hexp : Real.exp (-(Real.log 2 / Real.sqrt (a * b)) * -Real.sqrt (a * b)) = 2 := by
    have harg : -(Real.log 2 / Real.sqrt (a * b)) * -Real.sqrt (a * b) = Real.log 2 := by
      field_simp [hsab.ne']
    rw [harg, Real.exp_log (by norm_num)]
  have h1 : a / -Real.sqrt (a * b) = -Real.sqrt (a / b) := by
    rw [div_neg, div_sqrt_mul_eq_sqrt_div ha hb]
  have h2 : -Real.sqrt (a * b) / b = -Real.sqrt (a / b) := by
    rw [neg_div, sqrt_mul_div_eq_sqrt_div ha hb]
  rw [hmul, hexp, h1, h2, neg_sq, Real.sq_sqrt (mul_pos ha hb).le, neg_div, ← div_neg]
  ring_nf

/-- `optimalLambdaDeriv a b (optimalTime a b)` is strictly positive. -/
theorem optimalLambdaDeriv_optimalTime_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < optimalLambdaDeriv a b (optimalTime a b) :=
  optimalLambdaDeriv_pos ha hb (optimalTime_pos ha hb).le

/-- `optimalLambda a b` has derivative `optimalLambdaDeriv a b (optimalTime a b)` at
`optimalTime a b`. -/
theorem hasDerivAt_optimalLambda_optimalTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (optimalLambda a b) (optimalLambdaDeriv a b (optimalTime a b))
      (optimalTime a b) :=
  hasDerivAt_optimalLambda ha hb (optimalTime_pos ha hb)

/-- The derivative of `optimalErrorObj a b` vanishes at `optimalTime a b`. -/
theorem deriv_optimalErrorObj_optimalTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (optimalErrorObj a b) (optimalTime a b) = 0 := by
  rw [deriv_optimalErrorObj_eq ha hb (optimalTime_pos ha hb), optimalLambda_optimalTime ha hb,
    neg_sq, Real.sq_sqrt (mul_pos ha hb).le,
    show a / (a * b) - 1 / b = 0 by field_simp [ha.ne', hb.ne']; ring, mul_zero, zero_mul]

/-- Unique stationary point characterization on `Set.Ioi 0`: for `t > 0`,
`deriv (optimalErrorObj a b) t = 0 ↔ t = optimalTime a b`. -/
theorem deriv_optimalErrorObj_eq_zero_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    deriv (optimalErrorObj a b) t = 0 ↔ t = optimalTime a b := by
  rw [deriv_optimalErrorObj_eq ha hb ht]
  have hd_pos := optimalLambdaDeriv_pos ha hb ht.le
  have hneg := optimalLambda_neg ha hb ht.le
  constructor
  · intro h
    have h1 : a / (optimalLambda a b t) ^ 2 - 1 / b = 0 := by
      rcases mul_eq_zero.mp h with hleft | hright
      · linarith
      · exact absurd hright hd_pos.ne'
    have hsq : (-optimalLambda a b t) ^ 2 = a * b := by
      field_simp [hneg.ne, hb.ne'] at h1; linarith
    have hlam_eq : optimalLambda a b t = -Real.sqrt (a * b) := by
      have hn : -optimalLambda a b t = Real.sqrt (a * b) := by
        rw [← Real.sqrt_sq (neg_pos.mpr hneg).le, hsq]
      linarith
    rw [← timeOfLambda_optimalLambda ha hb ht.le, hlam_eq, timeOfLambda_neg_sqrt ha hb]
  · rintro rfl
    rw [optimalLambda_optimalTime ha hb, neg_sq, Real.sq_sqrt (mul_pos ha hb).le,
      show a / (a * b) - 1 / b = 0 by field_simp [ha.ne', hb.ne']; ring, mul_zero, zero_mul]

/-- For `0 < t < optimalTime a b`, `deriv (optimalErrorObj a b) t < 0`. -/
theorem deriv_optimalErrorObj_neg_of_lt {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 < t)
    (ht : t < optimalTime a b) :
    deriv (optimalErrorObj a b) t < 0 := by
  rw [deriv_optimalErrorObj_eq ha hb ht0]
  have hlam_lt : optimalLambda a b t < -Real.sqrt (a * b) := by
    rw [← optimalLambda_optimalTime ha hb]
    exact strictMonoOn_optimalLambda ha hb ht0.le (optimalTime_pos ha hb).le ht
  have hsq : a * b < (optimalLambda a b t) ^ 2 := by
    rw [← neg_sq (optimalLambda a b t), ← Real.sq_sqrt (mul_pos ha hb).le]
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (a * b)]) (by linarith)
  have hfrac : a / (optimalLambda a b t) ^ 2 < 1 / b := by
    rw [div_lt_div_iff₀ (sq_pos_of_ne_zero (optimalLambda_ne_zero ha hb ht0.le)) hb]; linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hfrac))
    (optimalLambdaDeriv_pos ha hb ht0.le)

/-- For `optimalTime a b < t`, `0 < deriv (optimalErrorObj a b) t`. -/
theorem deriv_optimalErrorObj_pos_of_gt {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : optimalTime a b < t) :
    0 < deriv (optimalErrorObj a b) t := by
  have ht0 : 0 < t := (optimalTime_pos ha hb).trans ht
  rw [deriv_optimalErrorObj_eq ha hb ht0]
  have hlam_gt : -Real.sqrt (a * b) < optimalLambda a b t := by
    rw [← optimalLambda_optimalTime ha hb]
    exact strictMonoOn_optimalLambda ha hb (optimalTime_pos ha hb).le ht0.le ht
  have hsq : (optimalLambda a b t) ^ 2 < a * b := by
    rw [← neg_sq (optimalLambda a b t), ← Real.sq_sqrt (mul_pos ha hb).le]
    exact sq_lt_sq' (by linarith [neg_pos.mpr (optimalLambda_neg ha hb ht0.le)]) (by linarith)
  have hfrac : 1 / b < a / (optimalLambda a b t) ^ 2 := by
    rw [div_lt_div_iff₀ hb (sq_pos_of_ne_zero (optimalLambda_ne_zero ha hb ht0.le))]; linarith
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hfrac)) (optimalLambdaDeriv_pos ha hb ht0.le)

private theorem hasDerivAt_mul_of_eq_zero {u v : ℝ → ℝ} {u' x : ℝ}
    (hu : HasDerivAt u u' x) (hu0 : u x = 0) (hv : ContinuousAt v x) :
    HasDerivAt (fun t ↦ u t * v t) (u' * v x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope := hu.tendsto_slope.mul (hv.tendsto.mono_left nhdsWithin_le_nhds)
  exact hslope.congr fun y ↦ by simp [slope, hu0, mul_assoc]

/-- Exact second derivative of `optimalErrorObj a b` at `optimalTime a b`:
$\ddot{f}(t^*) = -\frac{a (\dot{\lambda}^*(t^*))^2}{\lambda^*(t^*)^3}$, repairing the missing
square in `supplement.tex:574-575`. -/
theorem hasDerivAt_deriv_optimalErrorObj_optimalTime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (deriv (optimalErrorObj a b))
      (-a * (optimalLambdaDeriv a b (optimalTime a b)) ^ 2 /
        (optimalLambda a b (optimalTime a b)) ^ 3)
      (optimalTime a b) := by
  set t0 := optimalTime a b
  have ht0 : 0 < t0 := optimalTime_pos ha hb
  have hlam_deriv := hasDerivAt_optimalLambda ha hb ht0
  have hne : optimalLambda a b t0 ≠ 0 := optimalLambda_ne_zero ha hb ht0.le
  set u : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (a / (optimalLambda a b t) ^ 2 - 1 / b)
  set v : ℝ → ℝ := optimalLambdaDeriv a b
  have hu_deriv : HasDerivAt u
      (-a * optimalLambdaDeriv a b t0 / (optimalLambda a b t0) ^ 3) t0 := by
    have hsq : HasDerivAt (fun t ↦ (optimalLambda a b t) ^ 2)
        (2 * optimalLambda a b t0 * optimalLambdaDeriv a b t0) t0 := by
      convert hlam_deriv.mul hlam_deriv using 1
      · ext t; simp [sq]
      · ring
    have hinv : HasDerivAt (fun t ↦ a / (optimalLambda a b t) ^ 2)
        (-a * (2 * optimalLambda a b t0 * optimalLambdaDeriv a b t0) /
          ((optimalLambda a b t0) ^ 2) ^ 2) t0 := by
      convert (hsq.inv (pow_ne_zero 2 hne)).const_mul a using 1
      · ext t; simp [div_eq_mul_inv]
      · ring
    convert (hinv.sub_const (1 / b)).const_mul (1 / 2 : ℝ) using 1
    field_simp [hne]
  have hu0 : u t0 = 0 := by
    dsimp [u]; rw [optimalLambda_optimalTime ha hb, neg_sq, Real.sq_sqrt (mul_pos ha hb).le]
    field_simp [ha.ne', hb.ne']; ring
  have hv_cont : ContinuousAt v t0 := by
    have hdenom_ne := (optimalLambdaDeriv_denom_neg ha hb ht0.le).ne
    have hlam_cont := hlam_deriv.continuousAt
    rw [show v = fun t ↦ -(optimalLambda a b t) ^ 2 /
        (t * optimalLambda a b t +
          (1 / 2 : ℝ) * (a / optimalLambda a b t + optimalLambda a b t / b) *
            Real.exp (-t * optimalLambda a b t)) from funext fun t ↦ optimalLambdaDeriv_def a b t]
    fun_prop (disch := first | exact hne | exact hdenom_ne)
  have hprod := hasDerivAt_mul_of_eq_zero hu_deriv hu0 hv_cont
  rw [show -a * optimalLambdaDeriv a b t0 / (optimalLambda a b t0) ^ 3 * v t0 =
      -a * (optimalLambdaDeriv a b t0) ^ 2 / (optimalLambda a b t0) ^ 3 by dsimp [v]; ring] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht0] with t ht; exact deriv_optimalErrorObj_eq ha hb ht

/-- Strict second-derivative positivity $\ddot{f}(t^*) > 0$ at `optimalTime a b`. -/
theorem deriv_deriv_optimalErrorObj_optimalTime_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < deriv (deriv (optimalErrorObj a b)) (optimalTime a b) := by
  rw [(hasDerivAt_deriv_optimalErrorObj_optimalTime ha hb).deriv]
  have hpow : (optimalLambda a b (optimalTime a b)) ^ 3 < 0 :=
    Odd.pow_neg (by decide) (optimalLambda_neg ha hb (optimalTime_pos ha hb).le)
  have hnum : -a * (optimalLambdaDeriv a b (optimalTime a b)) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha)
      (sq_pos_of_ne_zero (optimalLambdaDeriv_optimalTime_pos ha hb).ne')
  exact div_pos_of_neg_of_neg hnum hpow

/-! ### 7. Concrete Positive Numerical Witness (`a = 1`, `b = 4`) -/

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_one_fourth_eq_half : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma neg_one_div_neg_two_sub_two_sqrt_two :
    -1 / (-2 - 2 * Real.sqrt 2) = (Real.sqrt 2 - 1) / 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [div_eq_div_iff (by linarith) two_ne_zero]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- For `a = 1` and `b = 4`, `optimalTime 1 4 = Real.log 2 / 2`. -/
theorem optimalTime_one_four : optimalTime 1 4 = Real.log 2 / 2 := by
  rw [optimalTime_def, one_mul, sqrt_four_eq_two]

/-- For `a = 1` and `b = 4`, `optimalLambda 1 4 (optimalTime 1 4) = -2`. -/
theorem optimalLambda_one_four_optimalTime : optimalLambda 1 4 (optimalTime 1 4) = -2 := by
  rw [optimalLambda_optimalTime one_pos (by norm_num), one_mul, sqrt_four_eq_two]

/-- For `a = 1` and `b = 4`, the optimal minimax error value is `1`. -/
theorem optimalErrorObj_one_four_optimalTime : optimalErrorObj 1 4 (optimalTime 1 4) = 1 := by
  rw [optimalErrorObj_optimalTime one_pos (by norm_num), sqrt_one_fourth_eq_half]; norm_num

/-- Closed-form crossing root at `t = 0` for `a = 1`, `b = 4`. -/
theorem optimalLambda_one_four_zero : optimalLambda 1 4 0 = -2 - 2 * Real.sqrt 2 := by
  symm
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine eq_optimalLambda_of_errorDiff_eq_zero one_pos (by norm_num) le_rfl (by linarith) ?_
  rw [errorDiff_zero_time, neg_one_div_neg_two_sub_two_sqrt_two]; ring

/-- Closed-form objective value at `t = 0` for `a = 1`, `b = 4`: `(Real.sqrt 2 + 1) / 2`. -/
theorem optimalErrorObj_one_four_zero : optimalErrorObj 1 4 0 = (Real.sqrt 2 + 1) / 2 := by
  rw [optimalErrorObj_eq_half one_pos (by norm_num) le_rfl, optimalLambda_one_four_zero,
    neg_one_div_neg_two_sub_two_sqrt_two]
  ring

/-- Strict witness: for `a = 1`, `b = 4`, the optimal minimax error `1` at `optimalTime 1 4`
is strictly smaller than the error at `t = 0`. -/
theorem one_lt_optimalErrorObj_one_four_zero : 1 < optimalErrorObj 1 4 0 := by
  have hlt : optimalErrorObj 1 4 (optimalTime 1 4) < optimalErrorObj 1 4 0 :=
    optimalErrorObj_lt_of_ne one_pos (by norm_num) le_rfl
      (optimalTime_pos one_pos (by norm_num : (0 : ℝ) < 4)).ne
  rwa [optimalErrorObj_one_four_optimalTime] at hlt

/-- Concrete evaluation of `optimalLambdaDeriv` and the second derivative of `optimalErrorObj`
at `t = optimalTime 1 4` (illustrating the repaired second-derivative formula). -/
theorem deriv_deriv_optimalErrorObj_one_four_optimalTime :
    deriv (deriv (optimalErrorObj 1 4)) (optimalTime 1 4) = 2 / (1 + Real.log 2) ^ 2 := by
  rw [(hasDerivAt_deriv_optimalErrorObj_optimalTime one_pos (by norm_num)).deriv,
    optimalLambdaDeriv_optimalTime one_pos (by norm_num), optimalLambda_one_four_optimalTime,
    sqrt_one_fourth_eq_half]
  have h1 : (2 * (1 / 2 : ℝ) + Real.log 2) = 1 + Real.log 2 := by ring
  have hpos : 0 < 1 + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  rw [h1]; field_simp [hpos.ne']; ring

end Papers.arxiv_2312_05470
