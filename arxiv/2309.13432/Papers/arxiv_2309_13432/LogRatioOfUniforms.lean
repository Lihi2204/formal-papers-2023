module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aojun Li, Keying Ye, Min Wang, "Objective
   Bayesian analysis for the generalized exponential distribution", arXiv:2309.13432 (v1),
   https://arxiv.org/abs/2309.13432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.RatioOfUniforms
public import Papers.arxiv_2309_13432.Basic
public import Papers.arxiv_2309_13432.RatioOfUniforms

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2309_13432.PosteriorBounds

/-!
# Log-Transformed Generalized Ratio-of-Uniforms Bounds and Change of Variables

This module formalizes the stabilizing logarithmic transformation $Z = \ln \lambda$ from Section 3
of Aojun Li, Keying Ye, and Min Wang, *Objective Bayesian analysis for the generalized exponential
distribution* (`arXiv:2309.13432v1`), proving global boundedness of $p(z \mid \bm{X})$ for all
$b \le 1$, exact finite vs. divergent regimes of the whole-line generalized RoU bounding box
$[0, a(r)] \times [b^-(r), b^+(r)]$ (including the $b = 1$ threshold $r(n - a) \ge 1$ vs.
$r(n - a) < 1$), and the Lebesgue change-of-variables equivalence with $\pi(\lambda \mid \bm{X})$.

## Main declarations

- `Papers.arxiv_2309_13432.logMarginalPosterior`: the transformed density kernel
  $p(z \mid \bm{X}) = \pi(e^z \mid \bm{X}) e^z$.
- `Papers.arxiv_2309_13432.tendsto_logMarginalPosterior_atBot`,
  `Papers.arxiv_2309_13432.tendsto_logMarginalPosterior_atTop`,
  `Papers.arxiv_2309_13432.tendsto_logMarginalPosterior_atTop_of_one_lt`: decay to $0$ as
  $z \to -\infty$ (for all $b \le 1$) and as $z \to +\infty$.
- `Papers.arxiv_2309_13432.tendsto_mul_rpow_logMarginalPosterior_atTop`,
  `Papers.arxiv_2309_13432.tendsto_mul_rpow_logMarginalPosterior_atBot_of_lt_one`: tail limits
  of $z \{p(z \mid \bm{X})\}^{r/(r+1)}$ for $r > 0$.
- `Papers.arxiv_2309_13432.bddAbove_rouBoundAReal_logMarginalPosterior`,
  `Papers.arxiv_2309_13432.bddAbove_rouBoundBPlusReal_logMarginalPosterior`,
  `Papers.arxiv_2309_13432.bddBelow_rouBoundBMinusReal_logMarginalPosterior`,
  `Papers.arxiv_2309_13432.not_bddBelow_rouBoundBMinusReal_logMarginalPosterior_b_one`,
  `Papers.arxiv_2309_13432.rouRegionReal_logMarginalPosterior_subset_Ioc_prod_Icc`:
  boundedness/divergence classification and whole-line RoU box inclusion.
- Change-of-variables integrability and integral identity:
  `Papers.arxiv_2309_13432.integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior`
  and `Papers.arxiv_2309_13432.integral_logMarginalPosterior_eq_integral_marginalPosterior`.

## Source correspondence

- `Version_1.tex` (`arXiv:2309.13432v1`,
  lines 211–225).

## Formalization Notes

- For the whole-line RoU lower vertical endpoint $b^-(r)$ at $b = 1$, finiteness (`BddBelow`) holds
  if and only if $r(n - a) \ge 1$; in particular it holds for the paper's default choice $r = 1$
  under the independence Jeffreys prior $a = 1, b = 1$ and $n \ge 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Log-transformed marginal posterior kernel $p(z \mid \bm{X})$ -/

/-- Log-transformed marginal posterior density kernel under $Z = \ln \lambda$:
$p(z \mid \bm{X}) = \pi(e^z \mid \bm{X}) e^z$. -/
def logMarginalPosterior {n : ℕ} (x : Fin n → ℝ) (a b z : ℝ) : ℝ :=
  marginalPosterior x a b (exp z) * exp z

/-- Definitional unfolding of `logMarginalPosterior`. -/
theorem logMarginalPosterior_def {n : ℕ} (x : Fin n → ℝ) (a b z : ℝ) :
    logMarginalPosterior x a b z = marginalPosterior x a b (exp z) * exp z := (rfl)

/-- Pointwise evaluation of `logMarginalPosterior`. -/
@[simp, grind =]
theorem logMarginalPosterior_apply {n : ℕ} (x : Fin n → ℝ) (a b z : ℝ) :
    logMarginalPosterior x a b z = marginalPosterior x a b (exp z) * exp z := (rfl)

/-- Measurability of `logMarginalPosterior x a b`. -/
@[fun_prop]
theorem measurable_logMarginalPosterior {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    Measurable (logMarginalPosterior x a b) :=
  ((measurable_marginalPosterior x a b).comp measurable_exp).mul measurable_exp

/-- Continuity of `logMarginalPosterior x a b` on $\mathbb{R}$. -/
theorem continuous_logMarginalPosterior {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (a b : ℝ) :
    Continuous (logMarginalPosterior x a b) :=
  ((continuousOn_marginalPosterior_Ioi hx a b).comp_continuous continuous_exp
    (fun _ ↦ exp_pos _)).mul continuous_exp

/-- Strict positivity of `logMarginalPosterior x a b` on $\mathbb{R}$. -/
theorem logMarginalPosterior_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) (z : ℝ) :
    0 < logMarginalPosterior x a b z :=
  mul_pos (marginalPosterior_pos hx hna (exp_pos z)) (exp_pos z)

/-- Factored representation of $p(z \mid \bm{X}) = \pi(e^z \mid \bm{X}) e^z$ separating
$e^{z(1-b)}$ and $\prod_{i=1}^n \frac{e^z}{1 - e^{-e^z x_i}}$. -/
theorem logMarginalPosterior_eq {n : ℕ} (x : Fin n → ℝ) (a b z : ℝ) :
    logMarginalPosterior x a b z =
      exp (z * (1 - b)) * exp (-exp z * ∑ i, x i) *
        (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1)) := by
  rw [logMarginalPosterior_apply, marginalPosterior_eq_rpow_neg_mul x a b (exp_pos z)]
  have h_pow : (exp z) ^ (-b) * exp z = exp (z * (1 - b)) := by
    rw [← exp_mul, ← exp_add]; congr 1; ring
  rw [← h_pow]; ring

/-- Exponent-shift identity $p_{a, b}(z \mid \bm{X}) = \pi_{a, b - 1}(e^z \mid \bm{X})$. -/
theorem logMarginalPosterior_eq_marginalPosterior_sub_one {n : ℕ} (x : Fin n → ℝ) (a b z : ℝ) :
    logMarginalPosterior x a b z = marginalPosterior x a (b - 1) (exp z) := by
  rw [logMarginalPosterior_apply, marginalPosterior_def, marginalPosterior_def]
  have h_pow : (exp z) ^ ((n : ℝ) - b) * exp z = (exp z) ^ ((n : ℝ) - (b - 1)) := by
    rw [show (n : ℝ) - (b - 1) = ((n : ℝ) - b) + 1 by ring, rpow_add (exp_pos z), rpow_one]
  rw [← h_pow]; ring

/-! ### Section 2: Asymptotic behavior as $z \to \pm\infty$ -/

/-- For $c > 0$, $\lim_{z \to -\infty} \frac{e^z}{1 - e^{-e^z c}} = \frac{1}{c}$. -/
theorem tendsto_exp_div_one_sub_exp_neg_mul_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun z : ℝ ↦ exp z / (1 - exp (-exp z * c))) atBot (𝓝 (1 / c)) := by
  have h_exp : Tendsto exp atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_exp_atBot
      (Eventually.of_forall exp_pos)
  exact (tendsto_div_one_sub_exp_neg_mul_nhdsWithin_zero hc).comp h_exp

/-- For $n \ge 1$ and $x_i > 0$, $R(e^z, \bm{X}) \to +\infty$ as $z \to -\infty$. -/
theorem tendsto_posteriorAlphaRate_exp_atBot {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    Tendsto (fun z : ℝ ↦ posteriorAlphaRate x (exp z)) atBot atTop := by
  have h_exp : Tendsto exp atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_exp_atBot
      (Eventually.of_forall exp_pos)
  exact (tendsto_posteriorAlphaRate_nhdsGT_zero hx).comp h_exp

private theorem tendsto_exp_neg_exp_mul_atBot (c : ℝ) :
    Tendsto (fun z : ℝ ↦ exp (-exp z * c)) atBot (𝓝 1) := by
  have h_mul : Tendsto (fun z : ℝ ↦ -exp z * c) atBot (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using tendsto_exp_atBot.neg.mul_const c
  have h_c : Tendsto (exp ∘ fun z : ℝ ↦ -exp z * c) atBot (𝓝 (exp 0)) :=
    (continuous_exp.tendsto 0).comp h_mul
  simpa only [Function.comp_def, exp_zero] using h_c

private theorem tendsto_prod_exp_div_atBot {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Tendsto (fun z : ℝ ↦ ∏ i, (exp z / (1 - exp (-exp z * x i)))) atBot
      (𝓝 (∏ i, (1 / x i))) :=
  tendsto_finsetProd _ fun i _ ↦ tendsto_exp_div_one_sub_exp_neg_mul_atBot (hx i)

private theorem tendsto_gamma_div_rate_atBot {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a : ℝ} (hna : 0 < (n : ℝ) - a + 1) :
    Tendsto (fun z : ℝ ↦
      Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1))
      atBot (𝓝 0) := by
  have h_rate_rpow :
      Tendsto (fun z : ℝ ↦ (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1)) atBot atTop :=
    (tendsto_rpow_atTop hna).comp (tendsto_posteriorAlphaRate_exp_atBot hx)
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h_rate_rpow)

/-- For every $b \le 1$ (including $b = 1$) and $n - a + 1 > 0$, $p(z \mid \bm{X}) \to 0$ as
$z \to -\infty$. -/
theorem tendsto_logMarginalPosterior_atBot {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 1) :
    Tendsto (logMarginalPosterior x a b) atBot (𝓝 0) := by
  rw [show logMarginalPosterior x a b = fun z : ℝ ↦
      exp (z * (1 - b)) * exp (-exp z * ∑ i, x i) *
        (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1)) from
    funext (logMarginalPosterior_eq x a b)]
  have h_core := ((tendsto_exp_neg_exp_mul_atBot (∑ i, x i)).mul
    (tendsto_prod_exp_div_atBot hx)).mul (tendsto_gamma_div_rate_atBot hx hna)
  rcases hb.eq_or_lt with rfl | hb_lt
  · have h_e0 : Tendsto (fun z : ℝ ↦ exp (z * (1 - 1))) atBot (𝓝 1) := by simp
    simpa [mul_assoc] using h_e0.mul h_core
  · have h_elt : Tendsto (fun z : ℝ ↦ exp (z * (1 - b))) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr hb_lt))
    simpa [mul_assoc] using h_elt.mul h_core

/-- As $z \to +\infty$, $p(z \mid \bm{X}) \to 0$ for $n \ge 2$, non-constant $x_i > 0$, $a \ge 1$,
and $n - a + 1 > 0$. -/
theorem tendsto_logMarginalPosterior_atTop {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a : ℝ} (ha : 1 ≤ a)
    (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) :
    Tendsto (logMarginalPosterior x a b) atTop (𝓝 0) := by
  have h_eq : logMarginalPosterior x a b = fun z ↦ marginalPosterior x a (b - 1) (exp z) :=
    funext (logMarginalPosterior_eq_marginalPosterior_sub_one x a b)
  rw [h_eq]
  exact (tendsto_marginalPosterior_atTop hn hx hne ha hna (b - 1)).comp tendsto_exp_atTop

/-- As $z \to +\infty$, $p(z \mid \bm{X}) \to 0$ for $a > 1$ (any $n \ge 1$). -/
theorem tendsto_logMarginalPosterior_atTop_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) :
    Tendsto (logMarginalPosterior x a b) atTop (𝓝 0) := by
  have h_eq : logMarginalPosterior x a b = fun z ↦ marginalPosterior x a (b - 1) (exp z) :=
    funext (logMarginalPosterior_eq_marginalPosterior_sub_one x a b)
  rw [h_eq]
  exact (tendsto_marginalPosterior_atTop_of_one_lt hx ha hna (b - 1)).comp tendsto_exp_atTop

private theorem tendsto_mul_rpow_logMarginalPosterior_atTop_of_base {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hbase : Tendsto (fun lam : ℝ ↦ lam * (marginalPosterior x a (b - 1) lam) ^ (r / (r + 1)))
      atTop (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) atTop (𝓝 0) := by
  have h_top : Tendsto (fun z : ℝ ↦
      exp z * (marginalPosterior x a (b - 1) (exp z)) ^ (r / (r + 1))) atTop (𝓝 0) :=
    hbase.comp tendsto_exp_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_top ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    exact mul_nonneg hz (rpow_nonneg (logMarginalPosterior_pos hx hna z).le _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z _hz
    rw [logMarginalPosterior_eq_marginalPosterior_sub_one]
    have hz_le : z ≤ exp z := by linarith [add_one_le_exp z]
    exact mul_le_mul_of_nonneg_right hz_le
      (rpow_nonneg (marginalPosterior_pos hx hna (exp_pos z)).le _)

/-- For $r > 0$, $z \{p(z \mid \bm{X})\}^{r/(r+1)} \to 0$ as $z \to +\infty$ under $n \ge 2$,
non-constant $x_i > 0$, $a \ge 1$, and $n - a + 1 > 0$. -/
theorem tendsto_mul_rpow_logMarginalPosterior_atTop {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a : ℝ} (ha : 1 ≤ a)
    (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) atTop (𝓝 0) :=
  let : NeZero n := ⟨by omega⟩
  tendsto_mul_rpow_logMarginalPosterior_atTop_of_base hx hna
    (tendsto_mul_rpow_marginalPosterior_atTop hn hx hne ha hna (b - 1) hr)

/-- For $r > 0$, $z \{p(z \mid \bm{X})\}^{r/(r+1)} \to 0$ as $z \to +\infty$ under $a > 1$. -/
theorem tendsto_mul_rpow_logMarginalPosterior_atTop_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) atTop (𝓝 0) :=
  tendsto_mul_rpow_logMarginalPosterior_atTop_of_base hx hna
    (tendsto_mul_rpow_marginalPosterior_atTop_of_one_lt hx ha hna (b - 1) hr)

/-- When $b < 1$ and $r > 0$, $z \{p(z \mid \bm{X})\}^{r/(r+1)} \to 0$ as $z \to -\infty$. -/
theorem tendsto_mul_rpow_logMarginalPosterior_atBot_of_lt_one {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b < 1) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) atBot (𝓝 0) := by
  let q : ℝ := r / (r + 1)
  have hq : 0 < q := div_pos hr (by linarith)
  let c : ℝ := (1 - b) * q
  have hc : 0 < c := mul_pos (sub_pos.mpr hb) hq
  have h_lin_exp : Tendsto (fun z : ℝ ↦ (-z) * exp (-c * (-z))) atBot (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
    refine (h1.comp tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with z _hz
    rw [Function.comp_apply, rpow_one]
  have h_rest : Tendsto (fun z : ℝ ↦
      (exp (-exp z * ∑ i, x i) * (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1))) ^ q)
      atBot (𝓝 ((1 * (∏ i, (1 / x i)) * 0) ^ q)) :=
    (((tendsto_exp_neg_exp_mul_atBot (∑ i, x i)).mul (tendsto_prod_exp_div_atBot hx)).mul
      (tendsto_gamma_div_rate_atBot hx hna)).rpow_const (Or.inr hq.le)
  have h_neg_lim : Tendsto (fun z : ℝ ↦ -((-z) * exp (-c * (-z)) *
      (exp (-exp z * ∑ i, x i) * (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
        (Gamma ((n : ℝ) - a + 1) /
          (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1))) ^ q)) atBot (𝓝 0) := by
    simpa using (h_lin_exp.mul h_rest).neg
  refine h_neg_lim.congr fun z ↦ ?_
  rw [logMarginalPosterior_eq]
  have h1_nonneg : 0 ≤ exp (z * (1 - b)) := (exp_pos _).le
  have h2_nonneg : 0 ≤ exp (-exp z * ∑ i, x i) *
      (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
      (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1)) := by
    have h_prod : 0 ≤ ∏ i, (exp z / (1 - exp (-exp z * x i))) :=
      Finset.prod_nonneg fun i _ ↦
        div_nonneg (exp_pos _).le (one_sub_exp_neg_mul_pos (exp_pos z) (hx i)).le
    have h_rate : 0 ≤ posteriorAlphaRate x (exp z) := (posteriorAlphaRate_pos hx (exp_pos z)).le
    have h_gam : 0 ≤ Gamma ((n : ℝ) - a + 1) := (Gamma_pos_of_pos hna).le
    positivity
  have h_pow_exp : (exp (z * (1 - b))) ^ q = exp (-c * (-z)) := by
    rw [← exp_mul]; congr 1; dsimp [c]; ring
  have h_assoc : exp (z * (1 - b)) * exp (-exp z * ∑ i, x i) *
        (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1)) =
      exp (z * (1 - b)) *
        (exp (-exp z * ∑ i, x i) * (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
          (Gamma ((n : ℝ) - a + 1) /
            (posteriorAlphaRate x (exp z)) ^ ((n : ℝ) - a + 1))) := by ring
  rw [h_assoc, show r / (r + 1) = q from rfl, mul_rpow h1_nonneg h2_nonneg, h_pow_exp]
  ring

/-! ### Section 3: Whole-line generalized RoU bounding box finiteness and $b = 1$ dichotomy -/

private theorem bddAbove_range_of_continuous_of_bounds {f : ℝ → ℝ} (hf : Continuous f)
    {M₁ M₂ K : ℝ} (h_bot : ∀ z ≤ M₁, f z ≤ K) (h_top : ∀ z ≥ M₂, f z ≤ K) :
    BddAbove (Set.range f) := by
  let L : ℝ := min M₁ M₂
  let R : ℝ := max M₁ M₂
  obtain ⟨K_mid, hK_mid⟩ := (isCompact_Icc.image_of_continuousOn hf.continuousOn :
    IsCompact (f '' Icc L R)).bddAbove
  refine ⟨max K K_mid, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases lt_or_ge z L with hzL | hzL
  · exact (h_bot z (hzL.le.trans (min_le_left M₁ M₂))).trans (le_max_left K K_mid)
  · rcases le_or_gt z R with hzR | hzR
    · exact (hK_mid ⟨z, ⟨hzL, hzR⟩, rfl⟩).trans (le_max_right K K_mid)
    · exact (h_top z ((le_max_right M₁ M₂).trans hzR.le)).trans (le_max_left K K_mid)

private theorem bddBelow_range_of_continuous_of_bounds {f : ℝ → ℝ} (hf : Continuous f)
    {M₁ M₂ K : ℝ} (h_bot : ∀ z ≤ M₁, K ≤ f z) (h_top : ∀ z ≥ M₂, K ≤ f z) :
    BddBelow (Set.range f) := by
  let L : ℝ := min M₁ M₂
  let R : ℝ := max M₁ M₂
  obtain ⟨K_mid, hK_mid⟩ := (isCompact_Icc.image_of_continuousOn hf.continuousOn :
    IsCompact (f '' Icc L R)).bddBelow
  refine ⟨min K K_mid, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases lt_or_ge z L with hzL | hzL
  · exact (min_le_left K K_mid).trans (h_bot z (hzL.le.trans (min_le_left M₁ M₂)))
  · rcases le_or_gt z R with hzR | hzR
    · exact (min_le_right K K_mid).trans (hK_mid ⟨z, ⟨hzL, hzR⟩, rfl⟩)
    · exact (min_le_left K K_mid).trans (h_top z ((le_max_right M₁ M₂).trans hzR.le))

private theorem bddAbove_range_of_continuous_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h_bot : Tendsto f atBot (𝓝 0)) (h_top : Tendsto f atTop (𝓝 0)) :
    BddAbove (Set.range f) := by
  rcases eventually_atBot.mp (h_bot.eventually (ge_mem_nhds zero_lt_one)) with ⟨M₁, hM₁⟩
  rcases eventually_atTop.mp (h_top.eventually (ge_mem_nhds zero_lt_one)) with ⟨M₂, hM₂⟩
  exact bddAbove_range_of_continuous_of_bounds hf hM₁ hM₂

private theorem bddAbove_rouBoundAReal_logMarginalPosterior_of_tendsto {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 1) {r : ℝ} (hr : -1 < r)
    (htop : Tendsto (logMarginalPosterior x a b) atTop (𝓝 0)) :
    BddAbove (Set.range fun z : ℝ ↦ (logMarginalPosterior x a b z) ^ (1 / (r + 1))) := by
  have hr1 : 0 < 1 / (r + 1) := one_div_pos.mpr (by linarith)
  have h_cont : Continuous (fun z : ℝ ↦ (logMarginalPosterior x a b z) ^ (1 / (r + 1))) :=
    (continuous_logMarginalPosterior hx a b).rpow_const fun z ↦
      Or.inl (logMarginalPosterior_pos hx hna z).ne'
  have h_bot :
      Tendsto (fun z : ℝ ↦ (logMarginalPosterior x a b z) ^ (1 / (r + 1))) atBot (𝓝 0) := by
    have h := (tendsto_logMarginalPosterior_atBot hx hna hb).rpow_const (Or.inr hr1.le)
    rwa [zero_rpow hr1.ne'] at h
  have h_top :
      Tendsto (fun z : ℝ ↦ (logMarginalPosterior x a b z) ^ (1 / (r + 1))) atTop (𝓝 0) := by
    have h := htop.rpow_const (Or.inr hr1.le)
    rwa [zero_rpow hr1.ne'] at h
  exact bddAbove_range_of_continuous_of_tendsto_zero h_cont h_bot h_top

/-- For $b \le 1$ (including $b = 1$) and $r > -1$, `rouBoundAReal (logMarginalPosterior x a b) r`
is finite (`BddAbove`) under $n \ge 2$, non-constant $x_i > 0$, $a \ge 1$, and $n - a + 1 > 0$. -/
theorem bddAbove_rouBoundAReal_logMarginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a b : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 1) {r : ℝ} (hr : -1 < r) :
    BddAbove (Set.range fun z : ℝ ↦ (logMarginalPosterior x a b z) ^ (1 / (r + 1))) :=
  let : NeZero n := ⟨by omega⟩
  bddAbove_rouBoundAReal_logMarginalPosterior_of_tendsto hx hna hb hr
    (tendsto_logMarginalPosterior_atTop hn hx hne ha hna b)

/-- For $b \le 1$ and $r > -1$ with $a > 1$ (any $n \ge 1$),
`rouBoundAReal (logMarginalPosterior x a b) r` is finite (`BddAbove`). -/
theorem bddAbove_rouBoundAReal_logMarginalPosterior_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 1) {r : ℝ} (hr : -1 < r) :
    BddAbove (Set.range fun z : ℝ ↦ (logMarginalPosterior x a b z) ^ (1 / (r + 1))) :=
  bddAbove_rouBoundAReal_logMarginalPosterior_of_tendsto hx hna hb hr
    (tendsto_logMarginalPosterior_atTop_of_one_lt hx ha hna b)

private theorem bddAbove_rouBoundBPlusReal_logMarginalPosterior_of_tendsto {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    {r : ℝ}
    (htop : Tendsto (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1)))
      atTop (𝓝 0)) :
    BddAbove (Set.range fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) := by
  have h_cont : Continuous (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) :=
    continuous_id.mul ((continuous_logMarginalPosterior hx a b).rpow_const fun z ↦
      Or.inl (logMarginalPosterior_pos hx hna z).ne')
  rcases eventually_atTop.mp (htop.eventually (ge_mem_nhds zero_lt_one)) with ⟨M₂, hM₂⟩
  refine bddAbove_range_of_continuous_of_bounds h_cont (M₁ := 0) (M₂ := M₂) (K := 1) ?_ hM₂
  intro z hz
  have h_nonpos : z * (logMarginalPosterior x a b z) ^ (r / (r + 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hz (rpow_nonneg (logMarginalPosterior_pos hx hna z).le _)
  exact h_nonpos.trans zero_le_one

/-- For any $b \in \mathbb{R}$ and $r > 0$, `rouBoundBPlusReal (logMarginalPosterior x a b) r` is
finite (`BddAbove`) under $n \ge 2$, non-constant $x_i > 0$, $a \ge 1$, and $n - a + 1 > 0$. -/
theorem bddAbove_rouBoundBPlusReal_logMarginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    BddAbove (Set.range fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) :=
  let : NeZero n := ⟨by omega⟩
  bddAbove_rouBoundBPlusReal_logMarginalPosterior_of_tendsto hx hna
    (tendsto_mul_rpow_logMarginalPosterior_atTop hn hx hne ha hna b hr)

/-- For any $b \in \mathbb{R}$, $r > 0$, and $a > 1$ (any $n \ge 1$),
`rouBoundBPlusReal (logMarginalPosterior x a b) r` is finite (`BddAbove`). -/
theorem bddAbove_rouBoundBPlusReal_logMarginalPosterior_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    BddAbove (Set.range fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) :=
  bddAbove_rouBoundBPlusReal_logMarginalPosterior_of_tendsto hx hna
    (tendsto_mul_rpow_logMarginalPosterior_atTop_of_one_lt hx ha hna b hr)

/-- At $r = 0$, $z \{p(z \mid \bm{X})\}^{0/(0+1)} = z$ is unbounded above on $\mathbb{R}$. -/
theorem not_bddAbove_rouBoundBPlusReal_logMarginalPosterior_zero {n : ℕ} (x : Fin n → ℝ)
    (a b : ℝ) :
    ¬ BddAbove (Set.range fun z : ℝ ↦
      z * (logMarginalPosterior x a b z) ^ ((0 : ℝ) / (0 + 1))) := by
  rintro ⟨K, hK⟩
  have h := hK ⟨max K 0 + 1, rfl⟩
  simp only [zero_div, rpow_zero, mul_one] at h
  linarith [le_max_left K 0]

private theorem posteriorAlphaRate_exp_lower {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    ∃ M ≤ (-1 : ℝ), ∀ z ≤ M, ((n : ℝ) / 2) * (-z) ≤ posteriorAlphaRate x (exp z) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let M : ℝ := min (-1) (-(2 * (∑ i, |log (x i)|) / (n : ℝ) + 1))
  refine ⟨M, min_le_left _ _, fun z hz ↦ ?_⟩
  have hM_sum : (∑ i, |log (x i)|) ≤ ((n : ℝ) / 2) * (-z) := by
    have hz' : 2 * (∑ i, |log (x i)|) / (n : ℝ) + 1 ≤ -z := by
      have h1 : M ≤ -(2 * (∑ i, |log (x i)|) / (n : ℝ) + 1) := min_le_right _ _
      linarith
    have hmul := (div_le_iff₀ hn_pos).mp (by linarith : 2 * (∑ i, |log (x i)|) / (n : ℝ) ≤ -z)
    linarith
  have h_sum_lt : (n : ℝ) * (-z) - ∑ i, log (x i) < posteriorAlphaRate x (exp z) := by
    have h_eq : (n : ℝ) * (-z) - ∑ i, log (x i) = ∑ i, -log (exp z * x i) := by
      have h_term : ∀ i, -log (exp z * x i) = -z - log (x i) := fun i ↦ by
        rw [log_mul (exp_pos z).ne' (hx i).ne', log_exp]; ring
      simp_rw [h_term, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h_eq, posteriorAlphaRate_eq_sum_neg_log]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      neg_log_lt_neg_log_one_sub_exp_neg (exp_pos z) (hx i)
  have h_abs : ∑ i, log (x i) ≤ ∑ i, |log (x i)| :=
    Finset.sum_le_sum fun i _ ↦ le_abs_self _
  linarith

/-- For $(b < 1 \land r > 0)$ or $(b = 1 \land r > 0 \land 1 \le r(n - a))$, the whole-line RoU
lower vertical endpoint `rouBoundBMinusReal (logMarginalPosterior x a b) r` is finite (`BddBelow`).
-/
theorem bddBelow_rouBoundBMinusReal_logMarginalPosterior {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (h_cond : (b < 1 ∧ 0 < r) ∨ (b = 1 ∧ 0 < r ∧ 1 ≤ r * ((n : ℝ) - a))) :
    BddBelow (Set.range fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) := by
  have hr : 0 < r := by rcases h_cond with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  have h_cont : Continuous (fun z : ℝ ↦ z * (logMarginalPosterior x a b z) ^ (r / (r + 1))) :=
    continuous_id.mul ((continuous_logMarginalPosterior hx a b).rpow_const fun z ↦
      Or.inl (logMarginalPosterior_pos hx hna z).ne')
  rcases h_cond with ⟨hb, _⟩ | ⟨rfl, _, hrna⟩
  · have h_bot := tendsto_mul_rpow_logMarginalPosterior_atBot_of_lt_one hx hna hb hr
    rcases eventually_atBot.mp (h_bot.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0))) with
      ⟨M₁, hM₁⟩
    refine bddBelow_range_of_continuous_of_bounds h_cont (M₁ := M₁) (M₂ := 0) (K := -1) hM₁ ?_
    intro z hz
    have h_nn : 0 ≤ z * (logMarginalPosterior x a b z) ^ (r / (r + 1)) :=
      mul_nonneg hz (rpow_nonneg (logMarginalPosterior_pos hx hna z).le _)
    linarith
  · set s : ℝ := (n : ℝ) - a + 1
    set q : ℝ := r / (r + 1)
    have hq_pos : 0 < q := div_pos hr (by linarith)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h_prod_lim : Tendsto (fun z : ℝ ↦
        exp (-exp z * ∑ i, x i) * (∏ i, (exp z / (1 - exp (-exp z * x i))))) atBot
        (𝓝 (1 * (∏ i, (1 / x i)))) :=
      (tendsto_exp_neg_exp_mul_atBot (∑ i, x i)).mul (tendsto_prod_exp_div_atBot hx)
    let C : ℝ := 1 * (∏ i, (1 / x i)) + 1
    have hC_pos : 0 < C := by
      have hp : 0 < ∏ i, (1 / x i) := Finset.prod_pos fun i _ ↦ one_div_pos.mpr (hx i)
      dsimp [C]; positivity
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp (h_prod_lim.eventually (ge_mem_nhds (by linarith :
      1 * (∏ i, (1 / x i)) < C)))
    obtain ⟨M_r, hM_r_le, hM_r⟩ := posteriorAlphaRate_exp_lower hx
    let M₁ : ℝ := min M₀ M_r
    let K_c : ℝ := (C * Gamma s * ((n : ℝ) / 2) ^ (-s)) ^ q
    have hK_c_nonneg : 0 ≤ K_c := by positivity
    refine bddBelow_range_of_continuous_of_bounds h_cont (M₁ := M₁) (M₂ := 0) (K := -K_c) ?_ ?_
    · intro z hz
      have hz_M₀ : z ≤ M₀ := hz.trans (min_le_left _ _)
      have hz_Mr : z ≤ M_r := hz.trans (min_le_right _ _)
      have h_neg_z_ge_one : 1 ≤ -z := by linarith
      have h_neg_z_pos : 0 < -z := by linarith
      have h_rate_lb : ((n : ℝ) / 2) * (-z) ≤ posteriorAlphaRate x (exp z) := hM_r z hz_Mr
      have h_rate_lb_pos : 0 < ((n : ℝ) / 2) * (-z) := by positivity
      have h_gamma_inv : Gamma s / (posteriorAlphaRate x (exp z)) ^ s ≤
          Gamma s * ((n : ℝ) / 2) ^ (-s) * (-z) ^ (-s) := by
        have h_rpow_le : (((n : ℝ) / 2) * (-z)) ^ s ≤ (posteriorAlphaRate x (exp z)) ^ s :=
          rpow_le_rpow h_rate_lb_pos.le h_rate_lb hna.le
        have h_div := div_le_div_of_nonneg_left (Gamma_pos_of_pos hna).le
          (rpow_pos_of_pos h_rate_lb_pos s) h_rpow_le
        refine h_div.trans_eq ?_
        rw [mul_rpow (by positivity) h_neg_z_pos.le, div_eq_mul_inv, mul_inv,
          ← rpow_neg (by positivity), ← rpow_neg h_neg_z_pos.le]
        ring
      have h_log_le : logMarginalPosterior x a 1 z ≤
          C * Gamma s * ((n : ℝ) / 2) ^ (-s) * (-z) ^ (-s) := by
        rw [logMarginalPosterior_eq]
        have h_prod_le := hM₀ z hz_M₀
        have h_gam_pos : 0 ≤ Gamma s / (posteriorAlphaRate x (exp z)) ^ s :=
          div_nonneg (Gamma_pos_of_pos hna).le
            (rpow_pos_of_pos (posteriorAlphaRate_pos hx (exp_pos z)) s).le
        have h_c_gam_nonneg : 0 ≤ C * Gamma s * ((n : ℝ) / 2) ^ (-s) * (-z) ^ (-s) := by
          positivity
        calc
          exp (z * (1 - 1)) * exp (-exp z * ∑ i, x i) *
              (∏ i, (exp z / (1 - exp (-exp z * x i)))) *
              (Gamma s / (posteriorAlphaRate x (exp z)) ^ s)
            = (exp (-exp z * ∑ i, x i) * (∏ i, (exp z / (1 - exp (-exp z * x i))))) *
                (Gamma s / (posteriorAlphaRate x (exp z)) ^ s) := by simp
          _ ≤ C * (Gamma s * ((n : ℝ) / 2) ^ (-s) * (-z) ^ (-s)) :=
              mul_le_mul h_prod_le h_gamma_inv h_gam_pos hC_pos.le
          _ = C * Gamma s * ((n : ℝ) / 2) ^ (-s) * (-z) ^ (-s) := by ring
      have h_rpow_q : (logMarginalPosterior x a 1 z) ^ q ≤
          K_c * (-z) ^ (-(s * q)) := by
        have h1 := rpow_le_rpow (logMarginalPosterior_pos hx hna z).le h_log_le hq_pos.le
        refine h1.trans_eq ?_
        rw [mul_rpow (by positivity) (rpow_nonneg h_neg_z_pos.le _), ← rpow_mul h_neg_z_pos.le]
        dsimp [K_c]; ring_nf
      have h_mul_z : (-z) * (logMarginalPosterior x a 1 z) ^ q ≤
          K_c * (-z) ^ (1 - s * q) := by
        calc
          (-z) * (logMarginalPosterior x a 1 z) ^ q
            ≤ (-z) * (K_c * (-z) ^ (-(s * q))) :=
              mul_le_mul_of_nonneg_left h_rpow_q h_neg_z_pos.le
          _ = K_c * ((-z) ^ (1 : ℝ) * (-z) ^ (-(s * q))) := by rw [rpow_one]; ring
          _ = K_c * (-z) ^ (1 - s * q) := by
              rw [← rpow_add h_neg_z_pos, sub_eq_add_neg]
      have h_exp_nonpos : 1 - s * q ≤ 0 := by
        have h_eq : 1 - s * q = (1 - r * ((n : ℝ) - a)) / (r + 1) := by
          dsimp [s, q]; have hr1 : r + 1 ≠ 0 := by linarith
          field_simp [hr1]; ring
        rw [h_eq]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrna) (by linarith)
      have h_z_pow_le_one : (-z) ^ (1 - s * q) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos h_neg_z_ge_one h_exp_nonpos
      have h_bound : (-z) * (logMarginalPosterior x a 1 z) ^ q ≤ K_c :=
        h_mul_z.trans ((mul_le_mul_of_nonneg_left h_z_pow_le_one hK_c_nonneg).trans_eq (mul_one _))
      linarith
    · intro z hz
      have h_nn : 0 ≤ z * (logMarginalPosterior x a 1 z) ^ q :=
        mul_nonneg hz (rpow_nonneg (logMarginalPosterior_pos hx hna z).le _)
      linarith

/-- Sharpness at the $b = 1$ boundary: when $b = 1$, $r \ge 0$, and $r(n - a) < 1$ (for $n \ge 1$,
$x_i > 0$, $n - a + 1 > 0$), `rouBoundBMinusReal (logMarginalPosterior x a 1) r` diverges
(`¬ BddBelow`). -/
theorem not_bddBelow_rouBoundBMinusReal_logMarginalPosterior_b_one {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : 0 ≤ r) (hrna : r * ((n : ℝ) - a) < 1) :
    ¬ BddBelow (Set.range fun z : ℝ ↦ z * (logMarginalPosterior x a 1 z) ^ (r / (r + 1))) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rintro ⟨K, hK⟩
    have h := hK ⟨min K 0 - 1, rfl⟩
    simp only [zero_div, rpow_zero, mul_one] at h
    linarith [min_le_left K 0]
  · set s : ℝ := (n : ℝ) - a + 1
    set q : ℝ := r / (r + 1)
    have hq_pos : 0 < q := div_pos hr_pos (by linarith)
    let M_exp : ℝ := min (-1) (-log (max (∑ i, x i) 1 + 1))
    have h_exp_prod_ge : ∀ z ≤ M_exp,
        exp (-1) ≤ exp (-exp z * ∑ i, x i) := fun z hz ↦ by
      have hz_log : z ≤ -log (max (∑ i, x i) 1 + 1) := hz.trans (min_le_right _ _)
      have h_pos_max : 0 < max (∑ i, x i) 1 + 1 := by positivity
      have h_ez_le : exp z ≤ (max (∑ i, x i) 1 + 1)⁻¹ := by
        have h := exp_le_exp.mpr hz_log
        rwa [exp_neg, exp_log h_pos_max] at h
      have h_sum_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ (hx i).le
      have h_ez_sum : exp z * ∑ i, x i ≤ 1 := by
        calc
          exp z * ∑ i, x i ≤ (max (∑ i, x i) 1 + 1)⁻¹ * (max (∑ i, x i) 1 + 1) :=
            mul_le_mul h_ez_le (by linarith [le_max_left (∑ i, x i) 1]) h_sum_nonneg
              (by positivity)
          _ = 1 := inv_mul_cancel₀ h_pos_max.ne'
      exact exp_le_exp.mpr (by linarith)
    have h_prod_ge : ∀ z : ℝ,
        ∏ i, (1 / x i) ≤ ∏ i, (exp z / (1 - exp (-exp z * x i))) := fun z ↦ by
      refine Finset.prod_le_prod₀ (fun i _ ↦ one_div_nonneg.mpr (hx i).le) fun i _ ↦ ?_
      have h_lt : 1 - exp (-exp z * x i) < exp z * x i := by
        have h := one_sub_exp_neg_lt (mul_pos (exp_pos z) (hx i))
        rwa [← neg_mul] at h
      have h_pos_sub : 0 < 1 - exp (-exp z * x i) := one_sub_exp_neg_mul_pos (exp_pos z) (hx i)
      have h_div := div_le_div_of_nonneg_left (exp_pos z).le h_pos_sub h_lt.le
      refine le_of_eq_of_le ?_ h_div
      field_simp [(exp_pos z).ne', (hx i).ne']
    have h_rate_upper : ∃ M_r ≤ (-1 : ℝ), ∀ z ≤ M_r,
        posteriorAlphaRate x (exp z) ≤ ((n : ℝ) + 1) * (-z) := by
      have h_sum_x_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
      let C_2 : ℝ := ∑ i, |log (2 / x i)|
      let M_r : ℝ := min (-1) (min (-log (2 * ∑ i, x i)) (-(C_2 + 1)))
      refine ⟨M_r, min_le_left _ _, fun z hz ↦ ?_⟩
      have hz_1 : z ≤ -1 := hz.trans (min_le_left _ _)
      have hz_half : z ≤ -log (2 * ∑ i, x i) :=
        hz.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hz_c2 : z ≤ -(C_2 + 1) :=
        hz.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h_ez_le : exp z ≤ (2 * ∑ i, x i)⁻¹ := by
        have h := exp_le_exp.mpr hz_half
        rwa [exp_neg, exp_log (by positivity)] at h
      have h_term_le : ∀ i : Fin n,
          -log (1 - exp (-exp z * x i)) ≤ -z + log (2 / x i) := fun i ↦ by
        have h_xi_le : x i ≤ ∑ j, x j :=
          Finset.single_le_sum (fun j _ ↦ (hx j).le) (Finset.mem_univ i)
        have h_u_le_half : exp z * x i ≤ 1 / 2 := by
          calc
            exp z * x i ≤ (2 * ∑ j, x j)⁻¹ * ∑ j, x j :=
              mul_le_mul h_ez_le h_xi_le (hx i).le (by positivity)
            _ = 1 / 2 := by field_simp [h_sum_x_pos.ne']
        have h_u_pos : 0 < exp z * x i := mul_pos (exp_pos z) (hx i)
        have h_sub_ge : exp z * x i / 2 < 1 - exp (-exp z * x i) := by
          have h1 := sub_half_sq_lt_one_sub_exp_neg h_u_pos
          have h2 : (exp z * x i) ^ 2 / 2 ≤ exp z * x i / 4 := by nlinarith
          rw [← neg_mul] at h1
          linarith
        have h_log := log_lt_log (by positivity) h_sub_ge
        have h_log_eq : log (exp z * x i / 2) = z - log (2 / x i) := by
          rw [div_eq_mul_inv, log_mul h_u_pos.ne' (by norm_num), log_mul (exp_pos z).ne' (hx i).ne',
            log_exp, log_div (by norm_num) (hx i).ne', log_inv]
          ring
        linarith
      rw [posteriorAlphaRate_eq_sum_neg_log]
      calc
        ∑ i : Fin n, -log (1 - exp (-exp z * x i))
          ≤ ∑ i : Fin n, (-z + log (2 / x i)) := Finset.sum_le_sum fun i _ ↦ h_term_le i
        _ = (n : ℝ) * (-z) + ∑ i : Fin n, log (2 / x i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (-z) + C_2 := by
            gcongr; exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ (n : ℝ) * (-z) + (-z) := by linarith
        _ = ((n : ℝ) + 1) * (-z) := by ring
    obtain ⟨M_r, hM_r_le, hM_r⟩ := h_rate_upper
    let M : ℝ := min M_exp M_r
    let c_lo : ℝ := exp (-1) * (∏ i, (1 / x i)) * (Gamma s / ((n : ℝ) + 1) ^ s)
    have hc_lo_pos : 0 < c_lo := by
      have hp : 0 < ∏ i, (1 / x i) := Finset.prod_pos fun i _ ↦ one_div_pos.mpr (hx i)
      have hg : 0 < Gamma s := Gamma_pos_of_pos hna
      have hn1 : 0 < ((n : ℝ) + 1) ^ s := by positivity
      dsimp [c_lo]; positivity
    let α_pow : ℝ := (1 - r * ((n : ℝ) - a)) / (r + 1)
    have hα_pos : 0 < α_pow := div_pos (sub_pos.mpr hrna) (by linarith)
    have h_atBot : Tendsto (fun z : ℝ ↦ z * (logMarginalPosterior x a 1 z) ^ q) atBot atBot := by
      have h_tend_top :
          Tendsto (fun z : ℝ ↦ c_lo ^ q * (-z) ^ α_pow) atBot atTop :=
        ((tendsto_rpow_atTop hα_pos).comp tendsto_neg_atBot_atTop).const_mul_atTop
          (rpow_pos_of_pos hc_lo_pos q)
      have h_tend_bot : Tendsto (fun z : ℝ ↦ -(c_lo ^ q * (-z) ^ α_pow)) atBot atBot :=
        tendsto_neg_atTop_atBot.comp h_tend_top
      refine tendsto_atBot_mono' atBot ?_ h_tend_bot
      filter_upwards [eventually_le_atBot M] with z hz
      have hz_Mexp : z ≤ M_exp := hz.trans (min_le_left _ _)
      have hz_Mr : z ≤ M_r := hz.trans (min_le_right _ _)
      have h_neg_z_pos : 0 < -z := by linarith [hM_r_le]
      have h_rate_pos : 0 < posteriorAlphaRate x (exp z) := posteriorAlphaRate_pos hx (exp_pos z)
      have h_rate_le := hM_r z hz_Mr
      have h_rate_rpow_le : (posteriorAlphaRate x (exp z)) ^ s ≤
          (((n : ℝ) + 1) * (-z)) ^ s :=
        rpow_le_rpow h_rate_pos.le h_rate_le hna.le
      have h_gam_ge : Gamma s / (((n : ℝ) + 1) ^ s * (-z) ^ s) ≤
          Gamma s / (posteriorAlphaRate x (exp z)) ^ s := by
        rw [← mul_rpow (by positivity) h_neg_z_pos.le]
        exact div_le_div_of_nonneg_left (Gamma_pos_of_pos hna).le (rpow_pos_of_pos h_rate_pos s)
          h_rate_rpow_le
      have h_log_ge : c_lo * (-z) ^ (-s) ≤ logMarginalPosterior x a 1 z := by
        rw [logMarginalPosterior_eq]
        have hp_nn : 0 ≤ ∏ i, (1 / x i) :=
          Finset.prod_nonneg fun i _ ↦ one_div_nonneg.mpr (hx i).le
        have h_first_ge : exp (-1) * (∏ i, (1 / x i)) ≤
            exp (z * (1 - 1)) * exp (-exp z * ∑ i, x i) *
              (∏ i, (exp z / (1 - exp (-exp z * x i)))) := by
          simpa using mul_le_mul (h_exp_prod_ge z hz_Mexp) (h_prod_ge z) hp_nn (exp_pos _).le
        have h_rhs : c_lo * (-z) ^ (-s) =
            (exp (-1) * (∏ i, (1 / x i))) * (Gamma s / (((n : ℝ) + 1) ^ s * (-z) ^ s)) := by
          dsimp [c_lo]; rw [rpow_neg h_neg_z_pos.le]; ring
        rw [h_rhs]
        have h_prod_nn : 0 ≤ ∏ i, (exp z / (1 - exp (-exp z * x i))) :=
          Finset.prod_nonneg fun i _ ↦
            div_nonneg (exp_pos _).le (one_sub_exp_neg_mul_pos (exp_pos z) (hx i)).le
        have h_b_nn : 0 ≤ exp (z * (1 - 1)) * exp (-exp z * ∑ i, x i) *
            ∏ i, (exp z / (1 - exp (-exp z * x i))) :=
          mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) h_prod_nn
        have h_c_nn : 0 ≤ Gamma s / (((n : ℝ) + 1) ^ s * (-z) ^ s) :=
          div_nonneg (Gamma_pos_of_pos hna).le (by positivity)
        exact mul_le_mul h_first_ge h_gam_ge h_c_nn h_b_nn
      have h_rpow_ge : c_lo ^ q * (-z) ^ (-(s * q)) ≤ (logMarginalPosterior x a 1 z) ^ q := by
        have h := rpow_le_rpow (mul_nonneg hc_lo_pos.le (rpow_nonneg h_neg_z_pos.le _))
          h_log_ge hq_pos.le
        refine h.trans_eq' ?_
        rw [mul_rpow hc_lo_pos.le (rpow_nonneg h_neg_z_pos.le _), ← rpow_mul h_neg_z_pos.le]
        ring_nf
      have h_mul_ge : c_lo ^ q * (-z) ^ α_pow ≤ (-z) * (logMarginalPosterior x a 1 z) ^ q := by
        have h_exp_eq : α_pow = 1 - s * q := by
          dsimp [α_pow, s, q]; have hr1 : r + 1 ≠ 0 := by linarith
          field_simp [hr1]; ring
        rw [h_exp_eq, sub_eq_add_neg, rpow_add h_neg_z_pos, rpow_one]
        calc
          c_lo ^ q * ((-z) * (-z) ^ (-(s * q)))
            = (-z) * (c_lo ^ q * (-z) ^ (-(s * q))) := by ring
          _ ≤ (-z) * (logMarginalPosterior x a 1 z) ^ q :=
              mul_le_mul_of_nonneg_left h_rpow_ge h_neg_z_pos.le
      linarith
    rintro ⟨K, hK⟩
    rcases (h_atBot.eventually (eventually_lt_atBot K)).exists with ⟨z, hz⟩
    linarith [hK ⟨z, rfl⟩]

/-- For $b \le 1$ and $r > 0$ with either $b < 1$ or $(b = 1 \land 1 \le r(n - a))$, the whole-line
RoU region `rouRegionReal (logMarginalPosterior x a b) r` is contained in the canonical bounding
rectangle `(0, rouBoundAReal] × [rouBoundBMinusReal, rouBoundBPlusReal]` under $n \ge 2$,
non-constant $x_i > 0$, $a \ge 1$, and $n - a + 1 > 0$. -/
theorem rouRegionReal_logMarginalPosterior_subset_Ioc_prod_Icc {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a b : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (h_cond : (b < 1 ∧ 0 < r) ∨ (b = 1 ∧ 0 < r ∧ 1 ≤ r * ((n : ℝ) - a))) :
    rouRegionReal (logMarginalPosterior x a b) r ⊆
      Ioc 0 (rouBoundAReal (logMarginalPosterior x a b) r) ×ˢ
        Icc (rouBoundBMinusReal (logMarginalPosterior x a b) r)
          (rouBoundBPlusReal (logMarginalPosterior x a b) r) := by
  have : NeZero n := ⟨by omega⟩
  have hb : b ≤ 1 := by rcases h_cond with ⟨h, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hr : 0 < r := by rcases h_cond with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  exact rouRegionReal_subset_Ioc_prod_Icc hr.le
    (fun z ↦ (logMarginalPosterior_pos hx hna z).le)
    (bddAbove_rouBoundAReal_logMarginalPosterior hn hx hne ha hna hb (by linarith))
    (bddBelow_rouBoundBMinusReal_logMarginalPosterior hx hna h_cond)
    (bddAbove_rouBoundBPlusReal_logMarginalPosterior hn hx hne ha hna b hr)

/-- For $b \le 1$, $r > 0$, and $a > 1$ (any $n \ge 1$) with $(b < 1) \lor (b = 1 \land 1 \le
r(n - a))$, the whole-line RoU region `rouRegionReal (logMarginalPosterior x a b) r` is contained
in the canonical bounding rectangle. -/
theorem rouRegionReal_logMarginalPosterior_subset_Ioc_prod_Icc_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1)
    {r : ℝ} (h_cond : (b < 1 ∧ 0 < r) ∨ (b = 1 ∧ 0 < r ∧ 1 ≤ r * ((n : ℝ) - a))) :
    rouRegionReal (logMarginalPosterior x a b) r ⊆
      Ioc 0 (rouBoundAReal (logMarginalPosterior x a b) r) ×ˢ
        Icc (rouBoundBMinusReal (logMarginalPosterior x a b) r)
          (rouBoundBPlusReal (logMarginalPosterior x a b) r) := by
  have hb : b ≤ 1 := by rcases h_cond with ⟨h, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hr : 0 < r := by rcases h_cond with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  exact rouRegionReal_subset_Ioc_prod_Icc hr.le
    (fun z ↦ (logMarginalPosterior_pos hx hna z).le)
    (bddAbove_rouBoundAReal_logMarginalPosterior_of_one_lt hx ha hna hb (by linarith))
    (bddBelow_rouBoundBMinusReal_logMarginalPosterior hx hna h_cond)
    (bddAbove_rouBoundBPlusReal_logMarginalPosterior_of_one_lt hx ha hna b hr)

/-! ### Section 4: Change-of-variables integrability and integral identity -/

private theorem image_exp_univ : exp '' Set.univ = Ioi (0 : ℝ) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_Ioi]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ exp_pos z, fun hy ↦ ⟨log y, exp_log hy⟩⟩

/-- Integrability of $\pi(\lambda \mid \bm{X})$ on $(0, \infty)$ is equivalent to integrability of
$p(z \mid \bm{X}) = \pi(e^z \mid \bm{X}) e^z$ on $\mathbb{R}$. -/
theorem integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior {n : ℕ}
    (x : Fin n → ℝ) (a b : ℝ) :
    IntegrableOn (marginalPosterior x a b) (Ioi 0) ↔
      Integrable (logMarginalPosterior x a b) volume := by
  rw [← integrableOn_univ, ← image_exp_univ]
  have h_iff := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun z _ ↦ (hasDerivAt_exp z).hasDerivWithinAt)
    (exp_monotone.monotoneOn _) (marginalPosterior x a b)
  rw [h_iff]
  refine integrableOn_congr_fun (fun z _ ↦ ?_) MeasurableSet.univ
  rw [smul_eq_mul, mul_comm, logMarginalPosterior_apply]

/-- Change-of-variables integral identity under $Z = \ln \lambda$:
$\int_{\mathbb{R}} p(z \mid \bm{X})\,dz = \int_0^\infty \pi(\lambda \mid \bm{X})\,d\lambda$. -/
theorem integral_logMarginalPosterior_eq_integral_marginalPosterior {n : ℕ}
    (x : Fin n → ℝ) (a b : ℝ) :
    (∫ z : ℝ, logMarginalPosterior x a b z) = ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  rw [← image_exp_univ, integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun z _ ↦ (hasDerivAt_exp z).hasDerivWithinAt)
    (exp_monotone.monotoneOn _) (marginalPosterior x a b), Measure.restrict_univ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, logMarginalPosterior_apply]

end Papers.arxiv_2309_13432
