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
public import Papers.arxiv_2309_13432.PosteriorPropriety

import Papers.arxiv_2309_13432.PosteriorBounds

/-!
# Generalized Ratio-of-Uniforms Asymptotics and Positive-Support Rectangle Bounds

This module specializes the canonical positive-support generalized ratio-of-uniforms (RoU)
carriers from `PaperLib.Probability.Distributions.RatioOfUniforms` to the generalized
exponential marginal posterior kernel $\pi(\lambda \mid \bm{X})$ from Section 3 of Aojun Li,
Keying Ye, and Min Wang, *Objective Bayesian analysis for the generalized exponential distribution*
(`arXiv:2309.13432v1`).

## Main declarations

- `Papers.arxiv_2309_13432.measurable_marginalPosterior`,
  `Papers.arxiv_2309_13432.marginalPosterior_eq_rpow_neg_mul`,
  `Papers.arxiv_2309_13432.tendsto_div_one_sub_exp_neg_mul_nhdsWithin_zero`:
  measurability, power-factored form at $\lambda = 0^+$, and small-$\lambda$ limit of
  $\lambda / (1 - e^{-\lambda c})$.
- `Papers.arxiv_2309_13432.tendsto_marginalPosterior_atTop`,
  `Papers.arxiv_2309_13432.tendsto_marginalPosterior_atTop_of_one_lt`,
  `Papers.arxiv_2309_13432.tendsto_mul_rpow_marginalPosterior_atTop`,
  `Papers.arxiv_2309_13432.tendsto_mul_rpow_marginalPosterior_atTop_of_one_lt`:
  tail decay of $\pi(\lambda \mid \bm{X})$ and
  $\lambda \{\pi(\lambda \mid \bm{X})\}^{r/(r+1)}$ ($r > 0$) as $\lambda \to \infty$.
- `Papers.arxiv_2309_13432.tendsto_marginalPosterior_nhdsWithin_zero_atTop`,
  `Papers.arxiv_2309_13432.tendsto_marginalPosterior_nhdsWithin_zero_zero`,
  `Papers.arxiv_2309_13432.tendsto_mul_rpow_marginalPosterior_nhdsWithin_zero`:
  small-$\lambda$ divergence to $+\infty$ when $b > 0$ (in particular $b = 1$) vs. vanishing at
  $0^+$ when $b \le 0$, and vanishing of $\lambda \{\pi(\lambda \mid \bm{X})\}^{r/(r+1)}$ for
  $b \le 1, r \ge 0$.
- `Papers.arxiv_2309_13432.bddAbove_rouBoundA_marginalPosterior`,
  `Papers.arxiv_2309_13432.not_bddAbove_rouBoundA_marginalPosterior`,
  `Papers.arxiv_2309_13432.bddAbove_rouBoundBPlus_marginalPosterior`,
  `Papers.arxiv_2309_13432.not_bddAbove_rouBoundBPlus_marginalPosterior_zero`,
  `Papers.arxiv_2309_13432.rouBoundBMinus_marginalPosterior_eq_zero`,
  `Papers.arxiv_2309_13432.rouRegion_marginalPosterior_subset`:
  exact finiteness vs. divergence across $(b, r)$ for `ProbabilityTheory.rouBoundA`,
  `ProbabilityTheory.rouBoundBMinus`, and `ProbabilityTheory.rouBoundBPlus`, and the enclosing
  rectangle inclusion for `ProbabilityTheory.rouRegion (marginalPosterior x a b) r` ($b \le 0$,
  $r > 0$).

## Source correspondence

- `Version_1.tex` (`arXiv:2309.13432v1`,
  lines 201–241).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for Theorem 2.1 boundary notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Asymptotic behavior of $\pi(\lambda \mid \bm{X})$ as $\lambda \to \infty$ and
$\lambda \to 0^+$ -/

/-- Measurability of the marginal posterior kernel `marginalPosterior x a b`. -/
@[fun_prop]
theorem measurable_marginalPosterior {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    Measurable (marginalPosterior x a b) := by
  rw [show marginalPosterior x a b = fun lam : ℝ ↦
      lam ^ ((n : ℝ) - b) * exp (-lam * ∑ i, x i) *
        (∏ i, (1 - exp (-lam * x i))⁻¹) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)) from
    funext (marginalPosterior_def x a b)]
  rw [show posteriorAlphaRate x = fun lam : ℝ ↦ -∑ i, log (1 - exp (-lam * x i)) from
    funext (posteriorAlphaRate_def x)]
  fun_prop

/-- Factored form of $\pi(\lambda \mid \bm{X})$ separating $\lambda^{-b}$ and
$\prod_{i=1}^n \frac{\lambda}{1 - e^{-\lambda x_i}}$ for $\lambda > 0$. -/
theorem marginalPosterior_eq_rpow_neg_mul {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    marginalPosterior x a b lam =
      lam ^ (-b) * exp (-lam * ∑ i, x i) * (∏ i, (lam / (1 - exp (-lam * x i)))) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)) := by
  rw [marginalPosterior_def]
  have h_prod : (∏ i, (lam / (1 - exp (-lam * x i)))) =
      lam ^ n * ∏ i, (1 - exp (-lam * x i))⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have h_pow : lam ^ (-b) * (lam ^ n : ℝ) = lam ^ ((n : ℝ) - b) := by
    rw [← rpow_natCast lam n, ← rpow_add hlam, neg_add_eq_sub]
  rw [h_prod]
  calc
    lam ^ ((n : ℝ) - b) * exp (-lam * ∑ i, x i) * (∏ i, (1 - exp (-lam * x i))⁻¹) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1))
      = (lam ^ (-b) * (lam ^ n : ℝ)) * exp (-lam * ∑ i, x i) *
          (∏ i, (1 - exp (-lam * x i))⁻¹) *
          (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)) := by
        rw [h_pow]
    _ = lam ^ (-b) * exp (-lam * ∑ i, x i) * (lam ^ n * ∏ i, (1 - exp (-lam * x i))⁻¹) *
          (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)) := by
        ring

/-- For $c > 0$, $\lim_{\lambda \to 0^+} \frac{\lambda}{1 - e^{-\lambda c}} = \frac{1}{c}$. -/
theorem tendsto_div_one_sub_exp_neg_mul_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ lam / (1 - exp (-lam * c))) (𝓝[>] 0) (𝓝 (1 / c)) := by
  have h_deriv : HasDerivAt (fun lam : ℝ ↦ 1 - exp (-lam * c)) c 0 := by
    have h_lin : HasDerivAt (fun lam : ℝ ↦ -lam * c) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const c
    convert h_lin.exp.const_sub 1 using 1
    simp
  have h_slope : Tendsto (fun lam : ℝ ↦ lam⁻¹ * (1 - exp (-lam * c))) (𝓝[≠] 0) (𝓝 c) := by
    simpa [neg_mul] using h_deriv.tendsto_slope_zero
  have h_slope_gt : Tendsto (fun lam : ℝ ↦ lam⁻¹ * (1 - exp (-lam * c))) (𝓝[>] 0) (𝓝 c) :=
    h_slope.mono_left (nhdsWithin_mono 0 fun _ (h : (0 : ℝ) < _) ↦ ne_of_gt h)
  have h_inv : Tendsto (fun lam : ℝ ↦ (lam⁻¹ * (1 - exp (-lam * c)))⁻¹) (𝓝[>] 0) (𝓝 c⁻¹) :=
    h_slope_gt.inv₀ hc.ne'
  rw [one_div]
  refine h_inv.congr fun lam ↦ ?_
  rw [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]

private theorem neg_log_le_inv_mul_rpow_neg {w q : ℝ} (hw : 0 < w) (hq : 0 < q) :
    -log w ≤ q⁻¹ * w ^ (-q) := by
  have h_exp : q * (-log w) ≤ exp (q * (-log w)) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (q * (-log w)))
  have h_rpow : exp (q * (-log w)) = w ^ (-q) := by
    rw [rpow_def_of_pos hw]; congr 1; ring
  rw [h_rpow] at h_exp
  exact (le_inv_mul_iff₀ hq).mpr h_exp

/-- For $n \ge 1$ and $x_i > 0$, $R(\lambda, \bm{X}) \to +\infty$ as $\lambda \to 0^+$. -/
theorem tendsto_posteriorAlphaRate_nhdsGT_zero {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    Tendsto (posteriorAlphaRate x) (𝓝[>] 0) atTop := by
  have h_zero : Tendsto (fun lam : ℝ ↦ -log (1 - exp (-lam * x 0))) (𝓝[>] 0) atTop := by
    have h_inner : Tendsto (fun lam : ℝ ↦ 1 - exp (-lam * x 0)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h_cont : Continuous (fun lam : ℝ ↦ 1 - exp (-lam * x 0)) := by fun_prop
        simpa using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with lam hlam
        exact one_sub_exp_neg_mul_pos hlam (hx 0)
    exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h_inner)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ h_zero
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [posteriorAlphaRate_eq_sum_neg_log]
  exact Finset.single_le_sum (fun i _ ↦ (neg_log_one_sub_exp_neg_mul_pos hlam (hx i)).le)
    (Finset.mem_univ 0)

private theorem tendsto_marginalPosterior_atTop_of_shift {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a : ℝ} (hna : 0 < (n : ℝ) - a + 1) (b : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {i₀ : Fin n}
    (hi₀ : 0 < ((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i₀) :
    Tendsto (marginalPosterior x a b) atTop (𝓝 0) := by
  let C : ℝ := (∏ i, (1 - exp (-1 * x i))⁻¹) * Gamma ((n : ℝ) - a + 1)
  have h_gamma_ker :
      Tendsto (fun lam : ℝ ↦ C * (lam ^ ((n : ℝ) - b) * exp (-(δ * lam)))) atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) - b) δ hδ).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_gamma_ker ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (marginalPosterior_pos hx hna hlam).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam_one
    have hlam : 0 < lam := zero_lt_one.trans_le hlam_one
    rw [marginalPosterior_eq_gamma_kernel_mul_ratio hx hna hlam δ]
    have h_ratio_le_one : (exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) /
          posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1) ≤ 1 := by
      have h_single : -log (1 - exp (-lam * x i₀)) ≤ posteriorAlphaRate x lam := by
        rw [posteriorAlphaRate_eq_sum_neg_log]
        exact Finset.single_le_sum (fun i _ ↦ (neg_log_one_sub_exp_neg_mul_pos hlam (hx i)).le)
          (Finset.mem_univ i₀)
      have h_u : exp (-lam * x i₀) < -log (1 - exp (-lam * x i₀)) := by
        have h1 : 1 - exp (-lam * x i₀) < exp (-exp (-lam * x i₀)) := by
          linarith [one_sub_exp_neg_lt (exp_pos (-lam * x i₀))]
        have h2 := log_lt_log (one_sub_exp_neg_mul_pos hlam (hx i₀)) h1
        rw [log_exp] at h2; linarith
      have h_div_le : exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) /
          posteriorAlphaRate x lam ≤ 1 := by
        refine (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (by linarith)).trans ?_
        rw [← exp_sub]
        exact exp_le_one_iff.mpr (by nlinarith)
      exact rpow_le_one (div_nonneg (exp_pos _).le (posteriorAlphaRate_pos hx hlam).le)
        h_div_le hna.le
    have h_prod_le : (∏ i, (1 - exp (-lam * x i))⁻¹) ≤ ∏ i, (1 - exp (-1 * x i))⁻¹ := by
      gcongr with i
      · intro j _; exact inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam (hx j)).le
      · exact one_sub_exp_neg_mul_pos zero_lt_one (hx i)
      · exact (hx i).le
    have h_c_le : (∏ i, (1 - exp (-lam * x i))⁻¹) * Gamma ((n : ℝ) - a + 1) ≤ C :=
      mul_le_mul_of_nonneg_right h_prod_le (Gamma_pos_of_pos hna).le
    have h_ker_pos : 0 ≤ lam ^ ((n : ℝ) - b) * exp (-lam * δ) := by positivity
    calc
      lam ^ ((n : ℝ) - b) * exp (-lam * δ) * (∏ i, (1 - exp (-lam * x i))⁻¹) *
          Gamma ((n : ℝ) - a + 1) *
          (exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) /
            posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)
        ≤ lam ^ ((n : ℝ) - b) * exp (-lam * δ) * (∏ i, (1 - exp (-lam * x i))⁻¹) *
            Gamma ((n : ℝ) - a + 1) * 1 := by
          have h_g : 0 ≤ Gamma ((n : ℝ) - a + 1) := (Gamma_pos_of_pos hna).le
          have h_p : 0 ≤ ∏ i, (1 - exp (-lam * x i))⁻¹ :=
            Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam (hx i)).le
          exact mul_le_mul_of_nonneg_left h_ratio_le_one (by positivity)
      _ = ((∏ i, (1 - exp (-lam * x i))⁻¹) * Gamma ((n : ℝ) - a + 1)) *
            (lam ^ ((n : ℝ) - b) * exp (-lam * δ)) := by ring
      _ ≤ C * (lam ^ ((n : ℝ) - b) * exp (-lam * δ)) :=
          mul_le_mul_of_nonneg_right h_c_le h_ker_pos
      _ = C * (lam ^ ((n : ℝ) - b) * exp (-(δ * lam))) := by
          rw [show -lam * δ = -(δ * lam) by ring]

/-- As $\lambda \to \infty$, $\pi(\lambda \mid \bm{X}) \to 0$ for any $n \ge 2$, non-constant
positive sample $x_i > 0$, $a \ge 1$ with $n - a + 1 > 0$, and $b \in \mathbb{R}$. -/
theorem tendsto_marginalPosterior_atTop {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) :
    Tendsto (marginalPosterior x a b) atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, hδ, _, hi₀⟩ := lemma_infty hn hx hne ha hna
  exact tendsto_marginalPosterior_atTop_of_shift hx hna b hδ hi₀

/-- As $\lambda \to \infty$, $\pi(\lambda \mid \bm{X}) \to 0$ for any $n \ge 1$, $a > 1$ with
$n - a + 1 > 0$, positive sample $x_i > 0$, and $b \in \mathbb{R}$. -/
theorem tendsto_marginalPosterior_atTop_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 1 < a)
    (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) :
    Tendsto (marginalPosterior x a b) atTop (𝓝 0) := by
  obtain ⟨_, hδ, _, hi₀⟩ := lemma_infty_of_one_lt hx ha hna
  exact tendsto_marginalPosterior_atTop_of_shift hx hna b hδ hi₀

private theorem tendsto_mul_rpow_marginalPosterior_atTop_of_base {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : 0 < r)
    (hbase : Tendsto (marginalPosterior x a (b - (r + 1) / r)) atTop (𝓝 0)) :
    Tendsto (fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) atTop (𝓝 0) := by
  have hr_pos : 0 < r / (r + 1) := div_pos hr (by linarith)
  have h_shifted := hbase.rpow_const (Or.inr hr_pos.le)
  rw [zero_rpow hr_pos.ne'] at h_shifted
  refine h_shifted.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have h_id : marginalPosterior x a (b - (r + 1) / r) lam =
      lam ^ ((r + 1) / r) * marginalPosterior x a b lam := by
    rw [marginalPosterior_def, marginalPosterior_def]
    have h_pow : lam ^ ((n : ℝ) - (b - (r + 1) / r)) =
        lam ^ ((r + 1) / r) * lam ^ ((n : ℝ) - b) := by
      rw [← rpow_add hlam]; congr 1; ring
    rw [h_pow]; ring
  have h_exp_one : (r + 1) / r * (r / (r + 1)) = 1 := by
    have hr1 : r + 1 ≠ 0 := by linarith
    field_simp [hr.ne', hr1]
  rw [h_id, mul_rpow (rpow_pos_of_pos hlam _).le (marginalPosterior_pos hx hna hlam).le,
    ← rpow_mul hlam.le, h_exp_one, rpow_one]

/-- For $r > 0$, $\lambda \{\pi(\lambda \mid \bm{X})\}^{r/(r+1)} \to 0$ as $\lambda \to \infty$
under $n \ge 2$, non-constant $x_i > 0$, $a \ge 1$, and $n - a + 1 > 0$. -/
theorem tendsto_mul_rpow_marginalPosterior_atTop {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) atTop (𝓝 0) :=
  let : NeZero n := ⟨by omega⟩
  tendsto_mul_rpow_marginalPosterior_atTop_of_base hx hna hr
    (tendsto_marginalPosterior_atTop hn hx hne ha hna (b - (r + 1) / r))

/-- For $r > 0$, $\lambda \{\pi(\lambda \mid \bm{X})\}^{r/(r+1)} \to 0$ as $\lambda \to \infty$
for $a > 1$ without requiring $n \ge 2$ or non-constant $x_i$. -/
theorem tendsto_mul_rpow_marginalPosterior_atTop_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) atTop (𝓝 0) :=
  tendsto_mul_rpow_marginalPosterior_atTop_of_base hx hna hr
    (tendsto_marginalPosterior_atTop_of_one_lt hx ha hna (b - (r + 1) / r))

/-- For any $b > 0$ (in particular the independence Jeffreys exponent $b = 1$), $n \ge 1$,
$x_i > 0$, and $n - a + 1 > 0$, $\pi(\lambda \mid \bm{X}) \to +\infty$ as $\lambda \to 0^+$. -/
theorem tendsto_marginalPosterior_nhdsWithin_zero_atTop {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : 0 < b) :
    Tendsto (marginalPosterior x a b) (𝓝[>] 0) atTop := by
  set s : ℝ := (n : ℝ) - a + 1
  set q : ℝ := b / (2 * s)
  have hq : 0 < q := div_pos hb (by positivity)
  have hqs : q * s = b / 2 := by dsimp [q]; field_simp [hna.ne']
  let U : ℝ → ℝ := fun lam ↦ ∑ i, q⁻¹ * (lam / (1 - exp (-lam * x i))) ^ q
  let L : ℝ → ℝ := fun lam ↦
    exp (-lam * ∑ i, x i) * (∏ i, (lam / (1 - exp (-lam * x i)))) * (Gamma s / (U lam) ^ s)
  have h_ineq : ∀ lam > 0, lam ^ (-(b / 2)) * L lam ≤ marginalPosterior x a b lam := by
    intro lam hlam
    have h_rate_pos : 0 < posteriorAlphaRate x lam := posteriorAlphaRate_pos hx hlam
    have h_term : ∀ i : Fin n,
        lam ^ q * (-log (1 - exp (-lam * x i))) ≤
          q⁻¹ * (lam / (1 - exp (-lam * x i))) ^ q := by
      intro i
      have hw : 0 < 1 - exp (-lam * x i) := one_sub_exp_neg_mul_pos hlam (hx i)
      calc
        lam ^ q * (-log (1 - exp (-lam * x i)))
          ≤ lam ^ q * (q⁻¹ * (1 - exp (-lam * x i)) ^ (-q)) :=
            mul_le_mul_of_nonneg_left (neg_log_le_inv_mul_rpow_neg hw hq) (rpow_nonneg hlam.le q)
        _ = q⁻¹ * (lam ^ q * (1 - exp (-lam * x i)) ^ (-q)) := by ring
        _ = q⁻¹ * (lam / (1 - exp (-lam * x i))) ^ q := by
            rw [div_rpow hlam.le hw.le, rpow_neg hw.le, div_eq_mul_inv]
    have h_sum : lam ^ q * posteriorAlphaRate x lam ≤ U lam := by
      rw [posteriorAlphaRate_eq_sum_neg_log, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ h_term i
    have h_lhs_pos : 0 < lam ^ q * posteriorAlphaRate x lam :=
      mul_pos (rpow_pos_of_pos hlam q) h_rate_pos
    have h_rpow_le : (lam ^ q * posteriorAlphaRate x lam) ^ s ≤ (U lam) ^ s :=
      rpow_le_rpow h_lhs_pos.le h_sum hna.le
    have h_rpow_eq : (lam ^ q * posteriorAlphaRate x lam) ^ s =
        lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s := by
      rw [mul_rpow (rpow_nonneg hlam.le q) h_rate_pos.le, ← rpow_mul hlam.le, hqs]
    rw [h_rpow_eq] at h_rpow_le
    have h_div_le : Gamma s / (U lam) ^ s ≤
        Gamma s / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s) :=
      div_le_div_of_nonneg_left (Gamma_pos_of_pos hna).le
        (mul_pos (rpow_pos_of_pos hlam _) (rpow_pos_of_pos h_rate_pos s)) h_rpow_le
    have h_prod_pos : 0 < ∏ i, (lam / (1 - exp (-lam * x i))) :=
      Finset.prod_pos fun i _ ↦ div_pos hlam (one_sub_exp_neg_mul_pos hlam (hx i))
    rw [marginalPosterior_eq_rpow_neg_mul x a b hlam]
    have h_lam_split : lam ^ (-b) / (posteriorAlphaRate x lam) ^ s =
        lam ^ (-(b / 2)) * (1 / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s)) := by
      have h_add : -(b / 2) + -(b / 2) = -b := by ring
      rw [← h_add, rpow_add hlam, rpow_neg hlam.le]; ring
    calc
      lam ^ (-(b / 2)) * L lam
        = lam ^ (-(b / 2)) * exp (-lam * ∑ i, x i) *
            (∏ i, (lam / (1 - exp (-lam * x i)))) * (Gamma s / (U lam) ^ s) := by
          dsimp [L]; ring
      _ ≤ lam ^ (-(b / 2)) * exp (-lam * ∑ i, x i) *
            (∏ i, (lam / (1 - exp (-lam * x i)))) *
            (Gamma s / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s)) := by gcongr
      _ = lam ^ (-b) * exp (-lam * ∑ i, x i) *
            (∏ i, (lam / (1 - exp (-lam * x i)))) *
            (Gamma s / (posteriorAlphaRate x lam) ^ s) := by
          have h_gamma_div :
              Gamma s / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s) =
                Gamma s * (1 / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s)) :=
            div_eq_mul_one_div _ _
          rw [h_gamma_div]
          calc
            lam ^ (-(b / 2)) * exp (-lam * ∑ i, x i) *
                (∏ i, (lam / (1 - exp (-lam * x i)))) *
                (Gamma s * (1 / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s)))
              = exp (-lam * ∑ i, x i) * (∏ i, (lam / (1 - exp (-lam * x i)))) * Gamma s *
                  (lam ^ (-(b / 2)) *
                    (1 / (lam ^ (b / 2) * (posteriorAlphaRate x lam) ^ s))) := by ring
            _ = exp (-lam * ∑ i, x i) * (∏ i, (lam / (1 - exp (-lam * x i)))) * Gamma s *
                  (lam ^ (-b) / (posteriorAlphaRate x lam) ^ s) := by rw [← h_lam_split]
            _ = lam ^ (-b) * exp (-lam * ∑ i, x i) *
                  (∏ i, (lam / (1 - exp (-lam * x i)))) *
                  (Gamma s / (posteriorAlphaRate x lam) ^ s) := by ring
  have h_U_lim : Tendsto U (𝓝[>] 0) (𝓝 (∑ i, q⁻¹ * (1 / x i) ^ q)) :=
    tendsto_finsetSum _ fun i _ ↦
      ((tendsto_div_one_sub_exp_neg_mul_nhdsWithin_zero (hx i)).rpow_const
        (Or.inr hq.le)).const_mul q⁻¹
  have h_U_pos_lim : 0 < ∑ i, q⁻¹ * (1 / x i) ^ q :=
    Finset.sum_pos (fun i _ ↦ by have := hx i; positivity) Finset.univ_nonempty
  have h_exp_lim : Tendsto (fun lam : ℝ ↦ exp (-lam * ∑ i, x i)) (𝓝[>] 0) (𝓝 1) := by
    have h_cont : Continuous (fun lam : ℝ ↦ exp (-lam * ∑ i, x i)) := by fun_prop
    simpa using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_prod_lim : Tendsto (fun lam : ℝ ↦ ∏ i, (lam / (1 - exp (-lam * x i))))
      (𝓝[>] 0) (𝓝 (∏ i, (1 / x i))) :=
    tendsto_finsetProd _ fun i _ ↦ tendsto_div_one_sub_exp_neg_mul_nhdsWithin_zero (hx i)
  have h_L_val_pos :
      0 < (1 : ℝ) * (∏ i, (1 / x i)) * (Gamma s / (∑ i, q⁻¹ * (1 / x i) ^ q) ^ s) := by
    have h_p : 0 < ∏ i, (1 / x i) := Finset.prod_pos fun i _ ↦ one_div_pos.mpr (hx i)
    have h_g : 0 < Gamma s := Gamma_pos_of_pos hna
    positivity
  have h_L_lim :
      Tendsto L (𝓝[>] 0)
        (𝓝 ((1 : ℝ) * (∏ i, (1 / x i)) * (Gamma s / (∑ i, q⁻¹ * (1 / x i) ^ q) ^ s))) :=
    (h_exp_lim.mul h_prod_lim).mul
      (tendsto_const_nhds.div (h_U_lim.rpow_const (Or.inr hna.le))
        (rpow_pos_of_pos h_U_pos_lim s).ne')
  have h_rpow_atTop : Tendsto (fun lam : ℝ ↦ lam ^ (-(b / 2))) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (h_rpow_atTop.atTop_mul_pos h_L_val_pos h_L_lim)
  filter_upwards [self_mem_nhdsWithin] with lam hlam using h_ineq lam hlam

/-- When $b \le 0$, $n \ge 1$, $x_i > 0$, and $n - a + 1 > 0$, the marginal posterior kernel
$\pi(\lambda \mid \bm{X})$ converges to $0$ as $\lambda \to 0^+$. -/
theorem tendsto_marginalPosterior_nhdsWithin_zero_zero {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 0) :
    Tendsto (marginalPosterior x a b) (𝓝[>] 0) (𝓝 0) := by
  have h_eq : Tendsto (fun lam : ℝ ↦
      lam ^ (-b) * exp (-lam * ∑ i, x i) * (∏ i, (lam / (1 - exp (-lam * x i)))) *
        (Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1)))
      (𝓝[>] 0) (𝓝 0) →
      Tendsto (marginalPosterior x a b) (𝓝[>] 0) (𝓝 0) := fun h ↦
    h.congr' (eventually_nhdsWithin_of_forall fun lam hlam ↦
      (marginalPosterior_eq_rpow_neg_mul x a b hlam).symm)
  apply h_eq
  have h_exp : Tendsto (fun lam : ℝ ↦ exp (-lam * ∑ i, x i)) (𝓝[>] 0) (𝓝 1) := by
    have h_cont : Continuous (fun lam : ℝ ↦ exp (-lam * ∑ i, x i)) := by fun_prop
    simpa using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_prod : Tendsto (fun lam : ℝ ↦ ∏ i, (lam / (1 - exp (-lam * x i))))
      (𝓝[>] 0) (𝓝 (∏ i, (1 / x i))) :=
    tendsto_finsetProd _ fun i _ ↦ tendsto_div_one_sub_exp_neg_mul_nhdsWithin_zero (hx i)
  have h_rate_rpow : Tendsto (fun lam : ℝ ↦ (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1))
      (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hna).comp (tendsto_posteriorAlphaRate_nhdsGT_zero hx)
  have h_fourth : Tendsto (fun lam : ℝ ↦
      Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h_rate_rpow)
  rcases hb.eq_or_lt with rfl | hb_lt
  · have h_rpow0 : Tendsto (fun lam : ℝ ↦ lam ^ (-(0 : ℝ))) (𝓝[>] 0) (𝓝 1) := by simp
    simpa using ((h_rpow0.mul h_exp).mul h_prod).mul h_fourth
  · have h_rpow_lt : Tendsto (fun lam : ℝ ↦ lam ^ (-b)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (neg_pos.mpr hb_lt)
    simpa using ((h_rpow_lt.mul h_exp).mul h_prod).mul h_fourth

/-- For any $b \le 1$ and $r \ge 0$, $\lambda \{\pi(\lambda \mid \bm{X})\}^{r/(r+1)} \to 0$ as
$\lambda \to 0^+$. -/
theorem tendsto_mul_rpow_marginalPosterior_nhdsWithin_zero {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) (𝓝[>] 0)
      (𝓝 0) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0))
  · have hr_div : 0 < r / (r + 1) := div_pos hr_pos (by linarith)
    have hb' : b - (r + 1) / r ≤ 0 := by
      have h1 : 1 < (r + 1) / r := (one_lt_div hr_pos).mpr (by linarith)
      linarith
    have h_lim :=
      (tendsto_marginalPosterior_nhdsWithin_zero_zero hx hna hb').rpow_const (Or.inr hr_div.le)
    rw [zero_rpow hr_div.ne'] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have h_id : marginalPosterior x a (b - (r + 1) / r) lam =
        lam ^ ((r + 1) / r) * marginalPosterior x a b lam := by
      rw [marginalPosterior_def, marginalPosterior_def]
      have h_pow : lam ^ ((n : ℝ) - (b - (r + 1) / r)) =
          lam ^ ((r + 1) / r) * lam ^ ((n : ℝ) - b) := by
        rw [← rpow_add hlam]; congr 1; ring
      rw [h_pow]; ring
    have h_exp_one : (r + 1) / r * (r / (r + 1)) = 1 := by
      have hr1 : r + 1 ≠ 0 := by linarith
      field_simp [hr_pos.ne', hr1]
    rw [h_id, mul_rpow (rpow_pos_of_pos hlam _).le (marginalPosterior_pos hx hna hlam).le,
      ← rpow_mul hlam.le, h_exp_one, rpow_one]

/-! ### Section 2: Direct RoU bounding rectangle finiteness and divergence regimes -/

private theorem bddAbove_Ioi_of_continuousOn_of_tendsto_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto f atTop (𝓝 0)) :
    BddAbove (f '' Ioi 0) := by
  have h_ev0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 1 := h0.eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev0
  rcases h_ev0 with ⟨ε, hε_pos, hε_prop⟩
  rcases eventually_atTop.mp (hinf.eventually (gt_mem_nhds zero_lt_one)) with ⟨M, hM_prop⟩
  let δ : ℝ := ε / 2
  let R : ℝ := max δ M
  have hδ_pos : 0 < δ := half_pos hε_pos
  have h_comp : BddAbove (f '' Icc δ R) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.mono (fun x hx ↦ hδ_pos.trans_le hx.1))).bddAbove
  rcases h_comp with ⟨K, hK⟩
  refine ⟨max K 1, ?_⟩
  rintro _ ⟨x, hx : 0 < x, rfl⟩
  rcases lt_or_ge x δ with hx_lt | hx_ge
  · have h_ball : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hx_lt.trans (half_lt_self hε_pos)
    exact ((hε_prop h_ball hx).le).trans (le_max_right K 1)
  · rcases le_or_gt x R with hx_le | hx_gt
    · exact (hK ⟨x, ⟨hx_ge, hx_le⟩, rfl⟩).trans (le_max_left K 1)
    · have hx_M : M ≤ x := (le_max_right δ M).trans hx_gt.le
      exact ((hM_prop x hx_M).le).trans (le_max_right K 1)

private theorem bddAbove_rouBoundA_marginalPosterior_of_tendsto {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 0) {r : ℝ} (hr : -1 < r)
    (htop : Tendsto (marginalPosterior x a b) atTop (𝓝 0)) :
    BddAbove ((fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) '' Ioi 0) := by
  have hr1 : 0 < 1 / (r + 1) := one_div_pos.mpr (by linarith)
  have h_cont : ContinuousOn (fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1)))
      (Ioi 0) :=
    (continuousOn_marginalPosterior_Ioi hx a b).rpow_const fun lam hlam ↦
      Or.inl (marginalPosterior_pos hx hna hlam).ne'
  have h_zero : Tendsto (fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_marginalPosterior_nhdsWithin_zero_zero hx hna hb).rpow_const (Or.inr hr1.le)
    rwa [zero_rpow hr1.ne'] at h
  have h_inf : Tendsto (fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1)))
      atTop (𝓝 0) := by
    have h := htop.rpow_const (Or.inr hr1.le)
    rwa [zero_rpow hr1.ne'] at h
  exact bddAbove_Ioi_of_continuousOn_of_tendsto_zero h_cont h_zero h_inf

/-- When $b \le 0$ and $r > -1$ (under $n \ge 2$, non-constant $x_i > 0$, $a \ge 1$,
$n - a + 1 > 0$), `rouBoundA (marginalPosterior x a b) r` is finite (`BddAbove`). -/
theorem bddAbove_rouBoundA_marginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a b : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 0) {r : ℝ} (hr : -1 < r) :
    BddAbove ((fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) '' Ioi 0) :=
  let : NeZero n := ⟨by omega⟩
  bddAbove_rouBoundA_marginalPosterior_of_tendsto hx hna hb hr
    (tendsto_marginalPosterior_atTop hn hx hne ha hna b)

/-- When $b \le 0$ and $r > -1$ with $a > 1$ (any $n \ge 1$),
`rouBoundA (marginalPosterior x a b) r` is finite (`BddAbove`). -/
theorem bddAbove_rouBoundA_marginalPosterior_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 0) {r : ℝ} (hr : -1 < r) :
    BddAbove ((fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) '' Ioi 0) :=
  bddAbove_rouBoundA_marginalPosterior_of_tendsto hx hna hb hr
    (tendsto_marginalPosterior_atTop_of_one_lt hx ha hna b)

/-- Conversely, when $b > 0$ (including the independence Jeffreys prior $b = 1$) and $r > -1$,
$\{\pi(\lambda \mid \bm{X})\}^{1/(r+1)}$ is unbounded above on $(0, \infty)$. -/
theorem not_bddAbove_rouBoundA_marginalPosterior {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : 0 < b) {r : ℝ} (hr : -1 < r) :
    ¬ BddAbove ((fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) '' Ioi 0) := by
  rintro ⟨K, hK⟩
  have hr1 : 0 < 1 / (r + 1) := one_div_pos.mpr (by linarith)
  have h_atTop :
      Tendsto (fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hr1).comp (tendsto_marginalPosterior_nhdsWithin_zero_atTop hx hna hb)
  have h_ev := h_atTop.eventually (eventually_gt_atTop K)
  rcases (eventually_mem_nhdsWithin.and h_ev).exists with ⟨lam, hlam, hgt⟩
  exact hgt.not_ge (hK ⟨lam, hlam, rfl⟩)

private theorem bddAbove_rouBoundBPlus_marginalPosterior_of_tendsto {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 1) {r : ℝ} (hr : 0 < r)
    (htop : Tendsto (fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1)))
      atTop (𝓝 0)) :
    BddAbove ((fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) '' Ioi 0) := by
  have h_cont :
      ContinuousOn (fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) (Ioi 0) :=
    continuousOn_id.mul ((continuousOn_marginalPosterior_Ioi hx a b).rpow_const fun lam hlam ↦
      Or.inl (marginalPosterior_pos hx hna hlam).ne')
  exact bddAbove_Ioi_of_continuousOn_of_tendsto_zero h_cont
    (tendsto_mul_rpow_marginalPosterior_nhdsWithin_zero hx hna hb hr.le) htop

/-- For $b \le 1$ and $r > 0$ (under $n \ge 2$, non-constant $x_i > 0$, $a \ge 1$,
$n - a + 1 > 0$), `rouBoundBPlus (marginalPosterior x a b) r` is finite (`BddAbove`). -/
theorem bddAbove_rouBoundBPlus_marginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a b : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 1) {r : ℝ} (hr : 0 < r) :
    BddAbove ((fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) '' Ioi 0) :=
  let : NeZero n := ⟨by omega⟩
  bddAbove_rouBoundBPlus_marginalPosterior_of_tendsto hx hna hb hr
    (tendsto_mul_rpow_marginalPosterior_atTop hn hx hne ha hna b hr)

/-- For $b \le 1$ and $r > 0$ with $a > 1$ (any $n \ge 1$),
`rouBoundBPlus (marginalPosterior x a b) r` is finite (`BddAbove`). -/
theorem bddAbove_rouBoundBPlus_marginalPosterior_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 1) {r : ℝ} (hr : 0 < r) :
    BddAbove ((fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) '' Ioi 0) :=
  bddAbove_rouBoundBPlus_marginalPosterior_of_tendsto hx hna hb hr
    (tendsto_mul_rpow_marginalPosterior_atTop_of_one_lt hx ha hna b hr)

/-- At $r = 0$, $\lambda \{\pi(\lambda \mid \bm{X})\}^{0/(0+1)} = \lambda$ is unbounded above on
$(0, \infty)$ for all $a, b \in \mathbb{R}$. -/
theorem not_bddAbove_rouBoundBPlus_marginalPosterior_zero {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    ¬ BddAbove
      ((fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ ((0 : ℝ) / (0 + 1))) '' Ioi 0) := by
  rintro ⟨K, hK⟩
  have hmem : (0 : ℝ) < max K 1 + 1 := by linarith [le_max_right K 1]
  have h1 := hK ⟨max K 1 + 1, hmem, rfl⟩
  dsimp only at h1
  simp only [zero_div, rpow_zero, mul_one] at h1
  linarith [le_max_left K 1]

/-- For $b \le 1$ and $r \ge 0$, the lower positive-support RoU endpoint vanishes:
`rouBoundBMinus (marginalPosterior x a b) r = 0`. -/
theorem rouBoundBMinus_marginalPosterior_eq_zero {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (hb : b ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    rouBoundBMinus (marginalPosterior x a b) r = 0 :=
  rouBoundBMinus_eq_zero_of_tendsto_zero
    (fun _ hlam ↦ (marginalPosterior_pos hx hna hlam).le)
    (tendsto_mul_rpow_marginalPosterior_nhdsWithin_zero hx hna hb hr)

/-- When $b \le 0$ and $r > 0$, the direct positive-support RoU region
`rouRegion (marginalPosterior x a b) r` is enclosed in the canonical bounding rectangle
`(0, rouBoundA] × (0, rouBoundBPlus]`. -/
theorem rouRegion_marginalPosterior_subset {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a b : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 0) {r : ℝ} (hr : 0 < r) :
    rouRegion (marginalPosterior x a b) r ⊆
      Ioc 0 (rouBoundA (marginalPosterior x a b) r) ×ˢ
        Ioc (rouBoundBMinus (marginalPosterior x a b) r)
          (rouBoundBPlus (marginalPosterior x a b) r) :=
  let : NeZero n := ⟨by omega⟩
  rouRegion_subset_Ioc_prod_Ioc hr.le (fun _ hlam ↦ (marginalPosterior_pos hx hna hlam).le)
    (bddAbove_rouBoundA_marginalPosterior hn hx hne ha hna hb (by linarith))
    (bddAbove_rouBoundBPlus_marginalPosterior hn hx hne ha hna (hb.trans zero_le_one) hr)
    (rouBoundBMinus_marginalPosterior_eq_zero hx hna (hb.trans zero_le_one) hr.le)

end Papers.arxiv_2309_13432
