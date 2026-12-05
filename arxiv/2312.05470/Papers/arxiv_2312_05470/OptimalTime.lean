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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal Reference Time for the RCMC Method: Minimax Objective and Crossing Root

Formalizes the scalar minimax objective and unique negative crossing point determining the
optimal reference time
$$t^* = \frac{\ln 2}{\sqrt{ab}}$$
for the Type~B error bound of the Rate Constant Matrix Contraction (RCMC) method
(`arXiv:2312.05470`) with parameters $a, b > 0$ (representing $\rho(D)$ and $\sigma(K_{SS})$) and
time $t \ge 0$.

For fixed $a, b > 0$ and $t \ge 0$, we define
$\alpha_t(\lambda) = -a / \lambda + e^{t\lambda}$,
$\beta_t(\lambda) = -\lambda / b + 1 - e^{t\lambda}$, and
$f(t) = \sup_{\lambda < 0} \min\{\alpha_t(\lambda), \beta_t(\lambda)\}$.
On $(-\infty, 0)$, $\alpha_t$ is strictly increasing and $\beta_t$ is strictly decreasing with
matching opposite endpoint limits, giving a unique crossing point $\lambda^*(t) < 0$ at which
$f(t)$ attains its maximum on $(-\infty, 0)$. Inverse calculus identities and global optimality
of $t^*$ are developed in `Papers.arxiv_2312_05470.OptimalTimeOptimality`.

## Main declarations

- **Core definitions and basic API**:
  `Papers.arxiv_2312_05470.errorAlpha`, `Papers.arxiv_2312_05470.errorBeta`,
  `Papers.arxiv_2312_05470.errorDiff`, `Papers.arxiv_2312_05470.optimalErrorObj`,
  `Papers.arxiv_2312_05470.optimalTime`, `Papers.arxiv_2312_05470.optimalTime_pos`.
- **Monotonicity and asymptotic limits on `Set.Iio 0`**:
  `Papers.arxiv_2312_05470.strictMonoOn_errorAlpha`,
  `Papers.arxiv_2312_05470.strictAntiOn_errorBeta`,
  `Papers.arxiv_2312_05470.strictMonoOn_errorDiff`,
  `Papers.arxiv_2312_05470.tendsto_errorAlpha_atBot`,
  `Papers.arxiv_2312_05470.tendsto_errorAlpha_nhdsLT_zero`,
  `Papers.arxiv_2312_05470.tendsto_errorBeta_atBot`,
  `Papers.arxiv_2312_05470.tendsto_errorBeta_nhdsLT_zero`,
  `Papers.arxiv_2312_05470.exists_errorDiff_lt_zero`,
  `Papers.arxiv_2312_05470.exists_errorDiff_gt_zero`.
- **Unique crossing root and minimax representation**:
  `Papers.arxiv_2312_05470.existsUnique_errorDiff_eq_zero`,
  `Papers.arxiv_2312_05470.optimalLambda`,
  `Papers.arxiv_2312_05470.optimalLambda_neg`,
  `Papers.arxiv_2312_05470.errorAlpha_optimalLambda_eq_errorBeta`,
  `Papers.arxiv_2312_05470.eq_optimalLambda_of_errorDiff_eq_zero`,
  `Papers.arxiv_2312_05470.isGreatest_min_errorAlpha_errorBeta`,
  `Papers.arxiv_2312_05470.optimalErrorObj_eq_errorAlpha`,
  `Papers.arxiv_2312_05470.optimalErrorObj_eq_errorBeta`,
  `Papers.arxiv_2312_05470.exp_optimalTime_mul_optimalLambda_eq`,
  `Papers.arxiv_2312_05470.optimalErrorObj_eq_half`.

## Source correspondence

- `main.tex`:
  - : `Papers.arxiv_2312_05470.optimalErrorObj`.
  - : `Papers.arxiv_2312_05470.optimalTime`.
- `supplement.tex`,
  Section :
  - Limits (unnumbered display): `Papers.arxiv_2312_05470.tendsto_errorAlpha_atBot`,
    `Papers.arxiv_2312_05470.tendsto_errorAlpha_nhdsLT_zero`,
    `Papers.arxiv_2312_05470.tendsto_errorBeta_atBot`,
    `Papers.arxiv_2312_05470.tendsto_errorBeta_nhdsLT_zero`.
  - : `Papers.arxiv_2312_05470.optimalLambda`,
    `Papers.arxiv_2312_05470.isGreatest_min_errorAlpha_errorBeta`,
    `Papers.arxiv_2312_05470.optimalErrorObj_eq_errorAlpha`,
    `Papers.arxiv_2312_05470.optimalErrorObj_eq_errorBeta`.
  - : `Papers.arxiv_2312_05470.exp_optimalTime_mul_optimalLambda_eq`.
  - : `Papers.arxiv_2312_05470.optimalErrorObj_eq_half`.

## Formalization notes

None in this module (the derivative and second-derivative notes in `supplement.tex` are
formalized in `Papers.arxiv_2312_05470.OptimalTimeOptimality`).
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

/-! ### 1. Definitions and Basic API -/

/-- Upper error branch $\alpha_t(\lambda) = -a / \lambda + e^{t\lambda}$ for $\lambda < 0$. -/
noncomputable def errorAlpha (a t lam : ℝ) : ℝ := -a / lam + Real.exp (t * lam)

/-- Lower error branch $\beta_t(\lambda) = -\lambda / b + 1 - e^{t\lambda}$ for $\lambda < 0$. -/
noncomputable def errorBeta (b t lam : ℝ) : ℝ := -lam / b + 1 - Real.exp (t * lam)

/-- Difference $\alpha_t(\lambda) - \beta_t(\lambda)$ whose unique negative root is
$\lambda^*(t)$. -/
noncomputable def errorDiff (a b t lam : ℝ) : ℝ := errorAlpha a t lam - errorBeta b t lam

/-- Minimax error objective $f(t) = \sup_{\lambda < 0} \min\{\alpha_t(\lambda), \beta_t(\lambda)\}$
for parameters `a`, `b`, and reference time `t`. -/
noncomputable def optimalErrorObj (a b t : ℝ) : ℝ :=
  sSup ((fun lam ↦ min (errorAlpha a t lam) (errorBeta b t lam)) '' Set.Iio 0)

/-- Optimal reference time $t^* = \ln 2 / \sqrt{ab}$ minimizing `optimalErrorObj a b` over
$t \ge 0$. -/
noncomputable def optimalTime (a b : ℝ) : ℝ := Real.log 2 / Real.sqrt (a * b)

/-- Defining equation for `Papers.arxiv_2312_05470.errorAlpha`. -/
theorem errorAlpha_def (a t lam : ℝ) : errorAlpha a t lam = -a / lam + Real.exp (t * lam) := by
  rfl

/-- Defining equation for `Papers.arxiv_2312_05470.errorBeta`. -/
theorem errorBeta_def (b t lam : ℝ) : errorBeta b t lam = -lam / b + 1 - Real.exp (t * lam) := by
  rfl

/-- Defining equation for `Papers.arxiv_2312_05470.errorDiff`. -/
theorem errorDiff_def (a b t lam : ℝ) :
    errorDiff a b t lam = errorAlpha a t lam - errorBeta b t lam := by rfl

/-- Defining equation for `Papers.arxiv_2312_05470.optimalErrorObj`. -/
theorem optimalErrorObj_def (a b t : ℝ) :
    optimalErrorObj a b t =
      sSup ((fun lam ↦ min (errorAlpha a t lam) (errorBeta b t lam)) '' Set.Iio 0) := by rfl

/-- Defining equation for `Papers.arxiv_2312_05470.optimalTime`. -/
theorem optimalTime_def (a b : ℝ) : optimalTime a b = Real.log 2 / Real.sqrt (a * b) := by rfl

@[simp, grind =]
theorem errorAlpha_zero_time (a lam : ℝ) : errorAlpha a 0 lam = -a / lam + 1 := by
  simp [errorAlpha_def]

@[simp, grind =]
theorem errorAlpha_zero_left (t lam : ℝ) : errorAlpha 0 t lam = Real.exp (t * lam) := by
  simp [errorAlpha_def]

@[simp, grind =]
theorem errorBeta_zero_time (b lam : ℝ) : errorBeta b 0 lam = -lam / b := by
  simp [errorBeta_def]

@[simp, grind =]
theorem errorBeta_zero (b t : ℝ) : errorBeta b t 0 = 0 := by
  simp [errorBeta_def]

@[simp, grind =]
theorem errorDiff_zero_time (a b lam : ℝ) : errorDiff a b 0 lam = -a / lam + lam / b + 1 := by
  rw [errorDiff_def, errorAlpha_zero_time, errorBeta_zero_time]; ring

/-- Expanded formula for `errorDiff a b t lam`. -/
theorem errorDiff_eq (a b t lam : ℝ) :
    errorDiff a b t lam = -a / lam + lam / b - 1 + 2 * Real.exp (t * lam) := by
  rw [errorDiff_def, errorAlpha_def, errorBeta_def]; ring

@[simp, grind =]
theorem optimalTime_zero_left (b : ℝ) : optimalTime 0 b = 0 := by simp [optimalTime_def]

@[simp, grind =]
theorem optimalTime_zero_right (a : ℝ) : optimalTime a 0 = 0 := by simp [optimalTime_def]

@[simp, grind =]
theorem optimalTime_one_one : optimalTime 1 1 = Real.log 2 := by simp [optimalTime_def]

/-- Symmetry of `optimalTime` in `a` and `b`. -/
theorem optimalTime_comm (a b : ℝ) : optimalTime a b = optimalTime b a := by
  rw [optimalTime_def, optimalTime_def, mul_comm]

/-- For any `a`, `b`, `optimalTime a b` is nonnegative. -/
theorem optimalTime_nonneg (a b : ℝ) : 0 ≤ optimalTime a b :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)

/-- For `0 < a` and `0 < b`, `optimalTime a b` is strictly positive. -/
theorem optimalTime_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < optimalTime a b :=
  div_pos (Real.log_pos (by norm_num)) (Real.sqrt_pos.mpr (mul_pos ha hb))

/-- For `0 ≤ a` and `lam < 0`, `errorAlpha a t lam` is strictly positive. -/
theorem errorAlpha_pos {a t lam : ℝ} (ha : 0 ≤ a) (hlam : lam < 0) :
    0 < errorAlpha a t lam := by
  rw [errorAlpha_def]
  have h1 : 0 ≤ -a / lam := div_nonneg_of_nonpos (neg_nonpos.mpr ha) hlam.le
  linarith [Real.exp_pos (t * lam)]

/-- For `0 < b`, `0 ≤ t`, and `lam < 0`, `errorBeta b t lam` is strictly positive. -/
theorem errorBeta_pos {b t lam : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hlam : lam < 0) :
    0 < errorBeta b t lam := by
  rw [errorBeta_def]
  have h1 : 0 < -lam / b := div_pos (neg_pos.mpr hlam) hb
  have h2 : Real.exp (t * lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hlam.le)
  linarith

/-- `errorAlpha a t` is continuous at every nonzero `lam`. -/
theorem continuousAt_errorAlpha {lam : ℝ} (hlam : lam ≠ 0) (a t : ℝ) :
    ContinuousAt (errorAlpha a t) lam := by
  have h : (fun x ↦ -a / x + Real.exp (t * x)) = errorAlpha a t :=
    funext fun x ↦ (errorAlpha_def a t x).symm
  rw [← h]; fun_prop (disch := exact hlam)

/-- `errorAlpha a t` is continuous on `Set.Iio 0`. -/
theorem continuousOn_errorAlpha (a t : ℝ) : ContinuousOn (errorAlpha a t) (Set.Iio 0) :=
  fun _ hx ↦ (continuousAt_errorAlpha (ne_of_lt hx) a t).continuousWithinAt

/-- `errorBeta b t` is globally continuous. -/
theorem continuous_errorBeta (b t : ℝ) : Continuous (errorBeta b t) := by
  have h : (fun x ↦ -x / b + 1 - Real.exp (t * x)) = errorBeta b t :=
    funext fun x ↦ (errorBeta_def b t x).symm
  rw [← h]; fun_prop

/-- `errorDiff a b t` is continuous at every nonzero `lam`. -/
theorem continuousAt_errorDiff {lam : ℝ} (hlam : lam ≠ 0) (a b t : ℝ) :
    ContinuousAt (errorDiff a b t) lam := by
  have h : (fun x ↦ errorAlpha a t x - errorBeta b t x) = errorDiff a b t :=
    funext fun x ↦ (errorDiff_def a b t x).symm
  rw [← h]; exact (continuousAt_errorAlpha hlam a t).sub (continuous_errorBeta b t).continuousAt

/-- `errorDiff a b t` is continuous on `Set.Iio 0`. -/
theorem continuousOn_errorDiff (a b t : ℝ) : ContinuousOn (errorDiff a b t) (Set.Iio 0) :=
  fun _ hx ↦ (continuousAt_errorDiff (ne_of_lt hx) a b t).continuousWithinAt

/-! ### 2. Monotonicity and Asymptotic Limits on `Set.Iio 0` -/

/-- For `0 < a` and `0 ≤ t`, `errorAlpha a t` is strictly increasing on `Set.Iio 0`. -/
theorem strictMonoOn_errorAlpha {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    StrictMonoOn (errorAlpha a t) (Set.Iio 0) := by
  intro x hx y hy hxy
  rw [errorAlpha_def, errorAlpha_def]
  have hinv : -a / x < -a / y := by
    rw [neg_div, neg_div]
    exact neg_lt_neg (div_lt_div_of_pos_of_neg ha hx hy hxy)
  have hexp : Real.exp (t * x) ≤ Real.exp (t * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le ht)
  linarith

/-- For `0 < b` and `0 ≤ t`, `errorBeta b t` is strictly decreasing on `Set.Iio 0`. -/
theorem strictAntiOn_errorBeta {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    StrictAntiOn (errorBeta b t) (Set.Iio 0) := by
  intro x _ y _ hxy
  rw [errorBeta_def, errorBeta_def]
  have hlin : -y / b < -x / b := div_lt_div_of_pos_right (neg_lt_neg hxy) hb
  have hexp : Real.exp (t * x) ≤ Real.exp (t * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le ht)
  linarith

/-- For `0 < a`, `0 < b`, and `0 ≤ t`, `errorDiff a b t` is strictly increasing on `Set.Iio 0`. -/
theorem strictMonoOn_errorDiff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    StrictMonoOn (errorDiff a b t) (Set.Iio 0) := by
  intro x hx y hy hxy
  rw [errorDiff_def, errorDiff_def]
  linarith [strictMonoOn_errorAlpha ha ht hx hy hxy, strictAntiOn_errorBeta hb ht hx hy hxy]

/-- As $\lambda \to -\infty$, $\alpha_t(\lambda) \to 1$ if $t = 0$ and $\to 0$ if $t > 0$. -/
theorem tendsto_errorAlpha_atBot (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (errorAlpha a t) atBot (𝓝 (if t = 0 then (1 : ℝ) else 0)) := by
  have hdiv : Tendsto (fun lam : ℝ ↦ -a / lam) atBot (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ (-a) * lam⁻¹) atBot (𝓝 ((-a) * 0)) :=
      (tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul (-a)
    simpa [div_eq_mul_inv] using h0
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [↓reduceIte]
    have h0 : (fun lam : ℝ ↦ -a / lam + 1) = errorAlpha a 0 :=
      funext fun lam ↦ (errorAlpha_zero_time a lam).symm
    rw [← h0]; simpa using hdiv.add_const (1 : ℝ)
  · simp only [ht_pos.ne', ↓reduceIte]
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (t * lam)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ht_pos)
    have heq : (fun lam : ℝ ↦ -a / lam + Real.exp (t * lam)) = errorAlpha a t :=
      funext fun lam ↦ (errorAlpha_def a t lam).symm
    rw [← heq]; simpa using hdiv.add hexp

/-- As $\lambda \to -\infty$ with $t > 0$, $\alpha_t(\lambda) \to 0$. -/
theorem tendsto_errorAlpha_atBot_of_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (errorAlpha a t) atBot (𝓝 0) := by
  simpa [ht.ne'] using tendsto_errorAlpha_atBot a ht.le

/-- As $\lambda \to 0^-$, $\alpha_t(\lambda) \to +\infty$ for `0 < a`. -/
theorem tendsto_errorAlpha_nhdsLT_zero {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Tendsto (errorAlpha a t) (𝓝[<] 0) atTop := by
  have hinv : Tendsto (fun lam : ℝ ↦ -a / lam) (𝓝[<] 0) atTop := by
    refine ((tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero).const_mul_atTop ha).congr
      fun lam ↦ by dsimp; ring
  have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (t * lam)) (𝓝[<] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ Real.exp (t * lam)) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
  have heq : (fun lam : ℝ ↦ -a / lam + Real.exp (t * lam)) = errorAlpha a t :=
    funext fun lam ↦ (errorAlpha_def a t lam).symm
  rw [← heq]; exact (hexp.add_atTop hinv).congr fun lam ↦ add_comm _ _

/-- As $\lambda \to -\infty$, $\beta_t(\lambda) \to +\infty$ for `0 < b` and `0 ≤ t`. -/
theorem tendsto_errorBeta_atBot {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    Tendsto (errorBeta b t) atBot atTop := by
  have hle : ∀ᶠ lam in atBot, -lam / b ≤ errorBeta b t lam := by
    filter_upwards [eventually_le_atBot 0] with lam hlam
    rw [errorBeta_def]
    linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hlam)]
  have hlin0 : Tendsto (fun lam : ℝ ↦ -lam / b) atBot atTop :=
    (tendsto_neg_atBot_atTop.const_mul_atTop (inv_pos.mpr hb)).congr fun lam ↦ by ring
  exact tendsto_atTop_mono' atBot hle hlin0

/-- As $\lambda \to 0^-$, $\beta_t(\lambda) \to 0$. -/
theorem tendsto_errorBeta_nhdsLT_zero (b t : ℝ) :
    Tendsto (errorBeta b t) (𝓝[<] 0) (𝓝 0) := by
  have hcont : Tendsto (errorBeta b t) (𝓝 0) (𝓝 0) := by
    simpa [errorBeta_def] using (continuous_errorBeta b t).tendsto 0
  exact hcont.mono_left nhdsWithin_le_nhds

/-- As $\lambda \to -\infty$, `errorDiff a b t` diverges to $-\infty$ for `0 < b` and `0 ≤ t`. -/
theorem tendsto_errorDiff_atBot (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    Tendsto (errorDiff a b t) atBot atBot := by
  have h1 := tendsto_errorAlpha_atBot a ht
  have h2 := tendsto_errorBeta_atBot hb ht
  have heq : (fun lam ↦ errorAlpha a t lam - errorBeta b t lam) = errorDiff a b t :=
    funext fun lam ↦ (errorDiff_def a b t lam).symm
  rw [← heq]; simpa [sub_eq_add_neg] using h1.add_atBot (tendsto_neg_atTop_atBot.comp h2)

/-- As $\lambda \to 0^-$, `errorDiff a b t` diverges to $+\infty$ for `0 < a`. -/
theorem tendsto_errorDiff_nhdsLT_zero {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    Tendsto (errorDiff a b t) (𝓝[<] 0) atTop := by
  have h1 := tendsto_errorAlpha_nhdsLT_zero ha t
  have h2 := tendsto_errorBeta_nhdsLT_zero b t
  have heq : (fun lam ↦ errorAlpha a t lam - errorBeta b t lam) = errorDiff a b t :=
    funext fun lam ↦ (errorDiff_def a b t lam).symm
  rw [← heq]; simpa [sub_eq_add_neg] using (h2.neg.add_atTop h1).congr fun lam ↦ add_comm _ _

/-- For `0 < a`, `0 < b`, and `0 ≤ t`, there exists `lam < 0` with `errorDiff a b t lam < 0`. -/
theorem exists_errorDiff_lt_zero {a b t : ℝ} (_ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    ∃ lam < 0, errorDiff a b t lam < 0 :=
  ((eventually_lt_atBot 0).and
    ((tendsto_errorDiff_atBot a hb ht).eventually (eventually_lt_atBot 0))).exists

/-- For `0 < a`, `0 < b`, and `0 ≤ t`, there exists `lam < 0` with `0 < errorDiff a b t lam`. -/
theorem exists_errorDiff_gt_zero {a b t : ℝ} (ha : 0 < a) (_hb : 0 < b) (_ht : 0 ≤ t) :
    ∃ lam < 0, 0 < errorDiff a b t lam := by
  have hev1 : ∀ᶠ lam in 𝓝[<] (0 : ℝ), lam ∈ Set.Iio (0 : ℝ) := self_mem_nhdsWithin
  exact (hev1.and
    ((tendsto_errorDiff_nhdsLT_zero ha b t).eventually (eventually_gt_atTop 0))).exists

/-! ### 3. Unique Crossing Root `optimalLambda` and Minimax Representation -/

/-- For `0 < a`, `0 < b`, and `0 ≤ t`, there exists a unique `lam < 0` with
`errorDiff a b t lam = 0`. -/
theorem existsUnique_errorDiff_eq_zero {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    ∃! lam, lam < 0 ∧ errorDiff a b t lam = 0 := by
  obtain ⟨lam_lo, hlo_neg, hlo⟩ := exists_errorDiff_lt_zero ha hb ht
  obtain ⟨lam_hi, hhi_neg, hhi⟩ := exists_errorDiff_gt_zero ha hb ht
  have hmono := strictMonoOn_errorDiff ha hb ht
  have hle : lam_lo ≤ lam_hi := by
    by_contra hlt
    linarith [hmono hhi_neg hlo_neg (lt_of_not_ge hlt)]
  have hsub : Icc lam_lo lam_hi ⊆ Set.Iio 0 := fun x hx ↦ lt_of_le_of_lt hx.2 hhi_neg
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hle
    ((continuousOn_errorDiff a b t).mono hsub) ⟨hlo.le, hhi.le⟩
  refine ⟨lam, ⟨hsub hlam_mem, hlam_eq⟩, ?_⟩
  rintro x ⟨hx_neg, hx_eq⟩
  exact hmono.injOn hx_neg (hsub hlam_mem) (hx_eq.trans hlam_eq.symm)

/-- Canonical unique negative crossing point $\lambda^*(t)$ solving
$\alpha_t(\lambda) = \beta_t(\lambda)$ for `0 < a`, `0 < b`, `0 ≤ t` (guarded by `0` outside
that domain). -/
noncomputable def optimalLambda (a b t : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 < b ∧ 0 ≤ t then
    Classical.choose (existsUnique_errorDiff_eq_zero h.1 h.2.1 h.2.2).exists
  else 0

/-- Defining specification of `Papers.arxiv_2312_05470.optimalLambda`. -/
theorem optimalLambda_spec {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalLambda a b t < 0 ∧ errorDiff a b t (optimalLambda a b t) = 0 := by
  have h : 0 < a ∧ 0 < b ∧ 0 ≤ t := ⟨ha, hb, ht⟩
  simpa [optimalLambda, h] using
    Classical.choose_spec (existsUnique_errorDiff_eq_zero h.1 h.2.1 h.2.2).exists

/-- `optimalLambda a b t` is strictly negative for `0 < a`, `0 < b`, `0 ≤ t`. -/
theorem optimalLambda_neg {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalLambda a b t < 0 := (optimalLambda_spec ha hb ht).1

/-- `optimalLambda a b t` is nonzero for `0 < a`, `0 < b`, `0 ≤ t`. -/
theorem optimalLambda_ne_zero {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalLambda a b t ≠ 0 := (optimalLambda_neg ha hb ht).ne

/-- `optimalLambda a b t` solves `errorDiff a b t lam = 0`. -/
theorem errorDiff_optimalLambda {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    errorDiff a b t (optimalLambda a b t) = 0 := (optimalLambda_spec ha hb ht).2

/-- At $\lambda^*(t)$, the two branches agree:
$\alpha_t(\lambda^*(t)) = \beta_t(\lambda^*(t))$. -/
theorem errorAlpha_optimalLambda_eq_errorBeta {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) :
    errorAlpha a t (optimalLambda a b t) = errorBeta b t (optimalLambda a b t) := by
  have h := errorDiff_optimalLambda ha hb ht
  rw [errorDiff_def, sub_eq_zero] at h; exact h

/-- Uniqueness characterization of `optimalLambda a b t` via `errorDiff a b t lam = 0`. -/
theorem eq_optimalLambda_of_errorDiff_eq_zero {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hlam : lam < 0) (hdiff : errorDiff a b t lam = 0) :
    lam = optimalLambda a b t := by
  have hspec := optimalLambda_spec ha hb ht
  exact (strictMonoOn_errorDiff ha hb ht).injOn hlam hspec.1 (hdiff.trans hspec.2.symm)

/-- Equivalence characterization of `optimalLambda a b t` on `Set.Iio 0`. -/
theorem optimalLambda_eq_iff {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hlam : lam < 0) :
    lam = optimalLambda a b t ↔ errorDiff a b t lam = 0 :=
  ⟨fun h ↦ h ▸ errorDiff_optimalLambda ha hb ht,
    eq_optimalLambda_of_errorDiff_eq_zero ha hb ht hlam⟩

/-- Uniqueness characterization of `optimalLambda a b t` via
`errorAlpha a t lam = errorBeta b t lam`. -/
theorem eq_optimalLambda_of_errorAlpha_eq_errorBeta {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hlam : lam < 0) (heq : errorAlpha a t lam = errorBeta b t lam) :
    lam = optimalLambda a b t :=
  eq_optimalLambda_of_errorDiff_eq_zero ha hb ht hlam
    (by rw [errorDiff_def, sub_eq_zero]; exact heq)

/-- At every $\lambda < 0$, $\min\{\alpha_t(\lambda), \beta_t(\lambda)\} \le
\alpha_t(\lambda^*(t))$. -/
theorem min_errorAlpha_errorBeta_le {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hlam : lam < 0) :
    min (errorAlpha a t lam) (errorBeta b t lam) ≤ errorAlpha a t (optimalLambda a b t) := by
  have hneg := optimalLambda_neg ha hb ht
  have heq := errorAlpha_optimalLambda_eq_errorBeta ha hb ht
  rcases le_total lam (optimalLambda a b t) with hle | hge
  · exact (min_le_left _ _).trans ((strictMonoOn_errorAlpha ha ht).monotoneOn hlam hneg hle)
  · exact (min_le_right _ _).trans
      (((strictAntiOn_errorBeta hb ht).antitoneOn hneg hlam hge).trans_eq heq.symm)

/-- For $\lambda < 0$ with $\lambda \ne \lambda^*(t)$,
$\min\{\alpha_t(\lambda), \beta_t(\lambda)\} < \alpha_t(\lambda^*(t))$. -/
theorem min_errorAlpha_errorBeta_lt_of_ne {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hlam : lam < 0) (hne : lam ≠ optimalLambda a b t) :
    min (errorAlpha a t lam) (errorBeta b t lam) < errorAlpha a t (optimalLambda a b t) := by
  have hneg := optimalLambda_neg ha hb ht
  have heq := errorAlpha_optimalLambda_eq_errorBeta ha hb ht
  rcases hne.lt_or_gt with hlt | hgt
  · exact (min_le_left _ _).trans_lt (strictMonoOn_errorAlpha ha ht hlam hneg hlt)
  · exact (min_le_right _ _).trans_lt
      ((strictAntiOn_errorBeta hb ht hneg hlam hgt).trans_eq heq.symm)

/-- The minimax objective $\lambda \mapsto \min\{\alpha_t(\lambda), \beta_t(\lambda)\}$ attains
its greatest value on `Set.Iio 0` at `optimalLambda a b t`. -/
theorem isGreatest_min_errorAlpha_errorBeta {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) :
    IsGreatest ((fun lam ↦ min (errorAlpha a t lam) (errorBeta b t lam)) '' Set.Iio 0)
      (errorAlpha a t (optimalLambda a b t)) := by
  refine ⟨⟨optimalLambda a b t, optimalLambda_neg ha hb ht, ?_⟩, ?_⟩
  · dsimp only; rw [errorAlpha_optimalLambda_eq_errorBeta ha hb ht, min_self]
  · rintro _ ⟨lam, hlam, rfl⟩; exact min_errorAlpha_errorBeta_le ha hb ht hlam

/-- `optimalErrorObj a b t` equals `errorAlpha a t (optimalLambda a b t)`. -/
theorem optimalErrorObj_eq_errorAlpha {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalErrorObj a b t = errorAlpha a t (optimalLambda a b t) := by
  rw [optimalErrorObj_def]; exact (isGreatest_min_errorAlpha_errorBeta ha hb ht).csSup_eq

/-- `optimalErrorObj a b t` equals `errorBeta b t (optimalLambda a b t)`. -/
theorem optimalErrorObj_eq_errorBeta {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalErrorObj a b t = errorBeta b t (optimalLambda a b t) :=
  (optimalErrorObj_eq_errorAlpha ha hb ht).trans (errorAlpha_optimalLambda_eq_errorBeta ha hb ht)

/-- For all `lam < 0`, `min (errorAlpha a t lam) (errorBeta b t lam) ≤ optimalErrorObj a b t`. -/
theorem min_errorAlpha_errorBeta_le_optimalErrorObj {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hlam : lam < 0) :
    min (errorAlpha a t lam) (errorBeta b t lam) ≤ optimalErrorObj a b t := by
  rw [optimalErrorObj_eq_errorAlpha ha hb ht]; exact min_errorAlpha_errorBeta_le ha hb ht hlam

/-- `optimalErrorObj a b t` is strictly positive for `0 < a`, `0 < b`, `0 ≤ t`. -/
theorem optimalErrorObj_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    0 < optimalErrorObj a b t := by
  rw [optimalErrorObj_eq_errorAlpha ha hb ht]
  exact errorAlpha_pos ha.le (optimalLambda_neg ha hb ht)

/-- Exponential relation $e^{t\lambda^*(t)} = \frac{1}{2}(a / \lambda^*(t) - \lambda^*(t) / b + 1)$
at the crossing point $\lambda^*(t)$. -/
theorem exp_optimalTime_mul_optimalLambda_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    Real.exp (t * optimalLambda a b t) =
      (1 / 2 : ℝ) * (a / optimalLambda a b t - optimalLambda a b t / b + 1) := by
  have heq := errorAlpha_optimalLambda_eq_errorBeta ha hb ht
  rw [errorAlpha_def, errorBeta_def, neg_div, neg_div] at heq
  linarith

/-- Simplified formula $f(t) = \frac{1}{2}(-a / \lambda^*(t) - \lambda^*(t) / b + 1)$ eliminating
the exponential term. -/
theorem optimalErrorObj_eq_half {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    optimalErrorObj a b t =
      (1 / 2 : ℝ) * (-a / optimalLambda a b t - optimalLambda a b t / b + 1) := by
  rw [optimalErrorObj_eq_errorAlpha ha hb ht, errorAlpha_def,
    exp_optimalTime_mul_optimalLambda_eq ha hb ht]
  ring

end Papers.arxiv_2312_05470
