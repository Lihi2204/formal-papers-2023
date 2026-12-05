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

public import Papers.arxiv_2309_13432.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Appendix Bounds and Interval Integrability for the Marginal Posterior

Formalizes the appendix inequalities and local/tail integrability estimates for the marginal
posterior kernel $\pi(\lambda \mid \bm{X})$ from Aojun Li, Keying Ye, and Min Wang,
*Objective Bayesian analysis for the generalized exponential distribution* (`arXiv:2309.13432v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `lemmaBoundAux`, `hasDerivAt_lemmaBoundAux`, `hasDerivAt_lemmaBoundAux_deriv`,
  `one_sub_exp_neg_pos`, `lemmaBoundAux_deriv_pos`, `lemmaBoundAux_pos`,
  `sub_half_sq_lt_one_sub_exp_neg`, `one_sub_exp_neg_lt`, `lemma_bound`,
  `neg_log_lt_neg_log_one_sub_exp_neg`, `mul_sub_half_mul_sq_lt_one_sub_exp_neg`:
  exponential sandwich $x - x^2 / 2 < 1 - e^{-x} < x$ for $x > 0$ and its corollaries.
- `exists_lt_mean_of_exists_ne`, `lemma_infty`, `lemma_infty_of_one_lt`:
  sample separation and shift $\delta > 0$ (both for $a \ge 1$ with $n \ge 2$ and non-constant
  samples, and unconditionally for $a > 1$ with $n \ge 1$).
- `continuousOn_marginalPosterior_Ioi`, `marginalPosterior_eq_gamma_kernel_mul_ratio`,
  `tendsto_exp_div_posteriorAlphaRate_atTop`, `integrableOn_marginalPosterior_Ici`,
  `integrableOn_marginalPosterior_Ici_of_one_lt`:
  Gamma-kernel factorization and integrability on $[c, \infty)$.
- `marginalPosterior_lt_upper_bound`, `hasDerivAt_log_term_antideriv`,
  `integrableOn_marginalPosterior_Ioc`:
  small-$\lambda$ bound and integrability on $(0, c]$.
- `not_forall_log_lt_neg_log_one_sub_exp_neg`:
  counterexample to the unnegated typo on line 404 of `Version_1.tex`.

## Source correspondence (`Version_1.tex`, `arXiv:2309.13432v1`)
- `\label{lemma_bound}`, `\label{lemma_bound_der}` (Lemma A.1, lines 368–376): `lemmaBoundAux`,
  `hasDerivAt_lemmaBoundAux`, `hasDerivAt_lemmaBoundAux_deriv`, `sub_half_sq_lt_one_sub_exp_neg`,
  `one_sub_exp_neg_lt`, `lemma_bound`, `neg_log_lt_neg_log_one_sub_exp_neg`,
  `not_forall_log_lt_neg_log_one_sub_exp_neg`, `mul_sub_half_mul_sq_lt_one_sub_exp_neg`.
- `\label{lemma_infty}` (Lemma A.2, lines 378–386): `exists_lt_mean_of_exists_ne`, `lemma_infty`,
  `lemma_infty_of_one_lt`.
- `\label{eq:mpost_lambda2}` (Eq. (A2), lines 391–401):
  `marginalPosterior_eq_gamma_kernel_mul_ratio`, `tendsto_exp_div_posteriorAlphaRate_atTop`,
  `integrableOn_marginalPosterior_Ici`, `integrableOn_marginalPosterior_Ici_of_one_lt`.
- `\label{Upper_bounds}` (Eq. (A3), lines 402–411): `marginalPosterior_lt_upper_bound`,
  `hasDerivAt_log_term_antideriv`, `integrableOn_marginalPosterior_Ioc`.

## Formalization Notes
- Line 404 writes $-\ln(1 - e^{-\lambda x_i}) > \ln(\lambda x_i)$, omitting the minus sign on the
  right-hand side; Eq. (A3) on line 408 uses $-\ln(1 - e^{-\lambda x_i}) > -\ln(\lambda x_i)$.
  See `not_forall_log_lt_neg_log_one_sub_exp_neg` and `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_13432
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Exponential sandwich inequalities -/
/-- Auxiliary function $g(x) = 1 - e^{-x} - x + \frac{1}{2}x^2$. -/
def lemmaBoundAux (x : ℝ) : ℝ := 1 - exp (-x) - x + x ^ 2 / 2
/-- Definitional unfolding of `lemmaBoundAux`. -/
theorem lemmaBoundAux_def (x : ℝ) : lemmaBoundAux x = 1 - exp (-x) - x + x ^ 2 / 2 := (rfl)
@[simp, grind =]
theorem lemmaBoundAux_zero : lemmaBoundAux 0 = 0 := by simp [lemmaBoundAux_def]
/-- First derivative of `lemmaBoundAux`: $g'(x) = e^{-x} - 1 + x$. -/
theorem hasDerivAt_lemmaBoundAux (x : ℝ) :
    HasDerivAt lemmaBoundAux (exp (-x) - 1 + x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) (exp (-x)) x := by
    convert ((hasDerivAt_neg x).exp.const_sub 1) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
  exact ((h1.sub (hasDerivAt_id' x)).add h2).congr_deriv (by ring)
/-- Second derivative of `lemmaBoundAux`: $g''(x) = 1 - e^{-x}$. -/
theorem hasDerivAt_lemmaBoundAux_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (-t) - 1 + t) (1 - exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ exp (-t) - 1) (-exp (-x)) x := by
    convert ((hasDerivAt_neg x).exp.sub_const 1) using 1; ring
  exact (h1.add (hasDerivAt_id' x)).congr_deriv (by ring)
/-- For $x > 0$, the second derivative $g''(x) = 1 - e^{-x}$ is strictly positive. -/
theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - exp (-x) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
/-- For $x > 0$, the first derivative $g'(x) = e^{-x} - 1 + x$ is strictly positive. -/
theorem lemmaBoundAux_deriv_pos {x : ℝ} (hx : 0 < x) : 0 < exp (-x) - 1 + x := by
  linarith [add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
/-- For $x > 0$, $1 - e^{-x} < x$. -/
theorem one_sub_exp_neg_lt {x : ℝ} (hx : 0 < x) : 1 - exp (-x) < x := by
  linarith [lemmaBoundAux_deriv_pos hx]
/-- For $x > 0$, $g(x) = 1 - e^{-x} - x + \frac{1}{2}x^2 > 0$. -/
theorem lemmaBoundAux_pos {x : ℝ} (hx : 0 < x) : 0 < lemmaBoundAux x := by
  have h_cont : ContinuousOn lemmaBoundAux (Icc 0 x) :=
    fun t _ ↦ (hasDerivAt_lemmaBoundAux t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, h_mvt⟩ := exists_hasDerivAt_eq_slope lemmaBoundAux
    (fun t : ℝ ↦ exp (-t) - 1 + t) hx h_cont fun t _ ↦ hasDerivAt_lemmaBoundAux t
  have hc_pos : 0 < exp (-c) - 1 + c := lemmaBoundAux_deriv_pos hc.1
  rwa [h_mvt, lemmaBoundAux_zero, sub_zero, sub_zero, div_pos_iff_of_pos_right hx] at hc_pos
/-- For $x > 0$, $x - \frac{1}{2}x^2 < 1 - e^{-x}$. -/
theorem sub_half_sq_lt_one_sub_exp_neg {x : ℝ} (hx : 0 < x) :
    x - x ^ 2 / 2 < 1 - exp (-x) := by
  have h := lemmaBoundAux_pos hx; rw [lemmaBoundAux_def] at h; linarith
/-- For $x > 0$, $x - \frac{1}{2}x^2 < 1 - e^{-x} < x$. -/
theorem lemma_bound {x : ℝ} (hx : 0 < x) :
    x - x ^ 2 / 2 < 1 - exp (-x) ∧ 1 - exp (-x) < x :=
  ⟨sub_half_sq_lt_one_sub_exp_neg hx, one_sub_exp_neg_lt hx⟩
/-- For $\lambda > 0$ and $x_i > 0$, $-\ln(\lambda x_i) < -\ln(1 - e^{-\lambda x_i})$. -/
theorem neg_log_lt_neg_log_one_sub_exp_neg {lam x_i : ℝ} (hlam : 0 < lam) (hx : 0 < x_i) :
    -log (lam * x_i) < -log (1 - exp (-lam * x_i)) := by
  have h_lt : 1 - exp (-lam * x_i) < lam * x_i := by
    have h := one_sub_exp_neg_lt (mul_pos hlam hx); rwa [← neg_mul] at h
  exact neg_lt_neg (log_lt_log (one_sub_exp_neg_mul_pos hlam hx) h_lt)
/-- The literal unnegated inequality $\ln(\lambda x_i) < -\ln(1 - e^{-\lambda x_i})$ does not
hold for all $\lambda > 0$ and $x_i > 0$ (counterexample at $\lambda = 2, x_i = 1$). -/
theorem not_forall_log_lt_neg_log_one_sub_exp_neg :
    ¬ (∀ lam x_i : ℝ, 0 < lam → 0 < x_i →
      log (lam * x_i) < -log (1 - exp (-lam * x_i))) := by
  intro h; have h21 := h 2 1 zero_lt_two zero_lt_one; rw [mul_one, mul_one] at h21
  have hexp2 : (2 : ℝ) < exp 2 := by linarith [add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp_neg2 : exp (-2 : ℝ) < 1 / 2 := by
    rw [exp_neg, one_div]; exact (inv_lt_inv₀ (exp_pos 2) zero_lt_two).mpr hexp2
  have h_log : log (1 / 2) < log (1 - exp (-2 : ℝ)) := log_lt_log (by norm_num) (by linarith)
  rw [one_div, log_inv] at h_log; linarith
/-- For $\lambda > 0$ and $x_i > 0$, $\lambda(x_i - \lambda x_i^2 / 2) < 1 - e^{-\lambda x_i}$.
-/
theorem mul_sub_half_mul_sq_lt_one_sub_exp_neg {lam x_i : ℝ} (hlam : 0 < lam) (hx : 0 < x_i) :
    lam * (x_i - lam * x_i ^ 2 / 2) < 1 - exp (-lam * x_i) := by
  have h := sub_half_sq_lt_one_sub_exp_neg (mul_pos hlam hx)
  exact (by ring : lam * (x_i - lam * x_i ^ 2 / 2) = lam * x_i - (lam * x_i) ^ 2 / 2).symm ▸
    (neg_mul lam x_i ▸ h)

/-! ### Section 2: Sample mean separation for non-constant samples and $a > 1$ shift -/
/-- If a sample $x : \mathrm{Fin}\,n \to \mathbb{R}$ is not constant ($\exists i\,j, x_i \neq x_j$),
then at least one observation lies strictly below $\frac{1}{n}\sum_{j=1}^n x_j$. -/
theorem exists_lt_mean_of_exists_ne {n : ℕ} {x : Fin n → ℝ} (hne : ∃ i j : Fin n, x i ≠ x j) :
    ∃ i : Fin n, x i < (∑ j, x j) / (n : ℝ) := by
  by_contra! h_ge; rcases hne with ⟨i₁, i₂, h12⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₁)
  obtain ⟨k, hk⟩ : ∃ k : Fin n, (∑ j, x j) / (n : ℝ) < x k :=
    h12.lt_or_gt.elim (fun h ↦ ⟨i₂, (h_ge i₁).trans_lt h⟩) (fun h ↦ ⟨i₁, (h_ge i₂).trans_lt h⟩)
  have h_sum_lt : ∑ _j : Fin n, ((∑ j, x j) / (n : ℝ)) < ∑ j : Fin n, x j :=
    Finset.sum_lt_sum (fun j _ ↦ h_ge j) ⟨k, Finset.mem_univ k, hk⟩
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at h_sum_lt
  exact lt_irrefl _ h_sum_lt
/-- For $n \ge 2$, $a \ge 1$, $n - a + 1 > 0$, and a non-constant positive sample $x_i > 0$,
there exist $\delta > 0$ (depending only on $\bm{X}$) and $i \in \mathrm{Fin}\,n$ such that
$\frac{\sum_{j=1}^n x_j - \delta}{n - a + 1} - x_i > 0$. -/
theorem lemma_infty {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hne : ∃ i j : Fin n, x i ≠ x j) {a : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) :
    ∃ δ > 0, ∃ i : Fin n, 0 < ((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hn)
  obtain ⟨i₀, hi₀⟩ := exists_lt_mean_of_exists_ne hne
  have h_gap : (n : ℝ) * x i₀ < ∑ j, x j := by have h := (lt_div_iff₀ hn_pos).mp hi₀; linarith
  let δ : ℝ := ((∑ j, x j) - (n : ℝ) * x i₀) / 2
  have h_num_gt : (n : ℝ) * x i₀ < (∑ j, x j) - δ := by dsimp [δ]; linarith
  have h_num_pos : 0 < (∑ j, x j) - δ := (mul_pos hn_pos (hx i₀)).trans h_num_gt
  have h_div_le : ((∑ j, x j) - δ) / (n : ℝ) ≤ ((∑ j, x j) - δ) / ((n : ℝ) - a + 1) :=
    div_le_div_of_nonneg_left h_num_pos.le hna (by linarith)
  have h_xi₀_lt : x i₀ < ((∑ j, x j) - δ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos, mul_comm]; exact h_num_gt
  exact ⟨δ, by dsimp [δ]; linarith, i₀, sub_pos.mpr (h_xi₀_lt.trans_le h_div_le)⟩
/-- For any $n \ge 1$, $a > 1$, $n - a + 1 > 0$, and positive sample $x_i > 0$ (without
requiring $n \ge 2$ or non-constant $x_i$), there exist $\delta > 0$ and $i \in \mathrm{Fin}\,n$
such that $\frac{\sum_{j=1}^n x_j - \delta}{n - a + 1} - x_i > 0$. -/
theorem lemma_infty_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {a : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1) :
    ∃ δ > 0, ∃ i : Fin n, 0 < ((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i := by
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have h_sum_ge : (n : ℝ) * x i₀ ≤ ∑ j, x j := by
    calc
      (n : ℝ) * x i₀ = ∑ _j : Fin n, x i₀ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j, x j := Finset.sum_le_sum fun j _ ↦ hi₀_min j (Finset.mem_univ j)
  have h_diff : 0 < (a - 1) * x i₀ := mul_pos (sub_pos.mpr ha) (hx i₀)
  let δ : ℝ := (a - 1) * x i₀ / 2
  have hδ_pos : 0 < δ := half_pos h_diff
  have h_gap : x i₀ * ((n : ℝ) - a + 1) < (∑ j, x j) - δ := by
    have h_eq : x i₀ * ((n : ℝ) - a + 1) = (n : ℝ) * x i₀ - (a - 1) * x i₀ := by ring
    dsimp [δ]
    linarith
  exact ⟨δ, hδ_pos, i₀, sub_pos.mpr ((lt_div_iff₀ hna).mpr h_gap)⟩

/-! ### Section 3: Gamma-kernel factorization and integrability as $\lambda \to \infty$ -/
/-- Continuity of the marginal posterior kernel $\pi(\lambda \mid \bm{X})$ on $(0, \infty)$. -/
theorem continuousOn_marginalPosterior_Ioi {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (a b : ℝ) : ContinuousOn (marginalPosterior x a b) (Ioi 0) := by
  rw [funext (marginalPosterior_def x a b)]
  have h_one_sub : ∀ i, ContinuousOn (fun lam : ℝ ↦ 1 - exp (-lam * x i)) (Ioi 0) :=
    fun _ ↦ by fun_prop
  have h_inv : ∀ i, ContinuousOn (fun lam : ℝ ↦ (1 - exp (-lam * x i))⁻¹) (Ioi 0) :=
    fun i ↦ (h_one_sub i).inv₀ fun lam hlam ↦ (one_sub_exp_neg_mul_pos hlam (hx i)).ne'
  have h_prod : ContinuousOn (fun lam : ℝ ↦ ∏ i, (1 - exp (-lam * x i))⁻¹) (Ioi 0) := by
    fun_prop
  have h_log : ∀ i, ContinuousOn (fun lam : ℝ ↦ log (1 - exp (-lam * x i))) (Ioi 0) :=
    fun i ↦ (h_one_sub i).log fun lam hlam ↦ (one_sub_exp_neg_mul_pos hlam (hx i)).ne'
  have h_rate : ContinuousOn (posteriorAlphaRate x) (Ioi 0) := by
    rw [funext (posteriorAlphaRate_def x)]; fun_prop
  have h_rate_rpow := h_rate.rpow_const (p := (n : ℝ) - a + 1)
    fun lam hlam ↦ Or.inl (posteriorAlphaRate_pos hx hlam).ne'
  have h_lam_rpow := continuousOn_id.rpow_const (p := (n : ℝ) - b)
    fun _ (hlam : _ ∈ Ioi (0 : ℝ)) ↦ Or.inl (ne_of_gt hlam)
  have h_exp : ContinuousOn (fun lam : ℝ ↦ exp (-lam * ∑ i, x i)) (Ioi 0) := by fun_prop
  exact ((h_lam_rpow.mul h_exp).mul h_prod).mul (continuousOn_const.div h_rate_rpow fun lam hlam ↦
    (rpow_pos_of_pos (posteriorAlphaRate_pos hx hlam) _).ne')
/-- Gamma-kernel factorization of $\pi(\lambda \mid \bm{X})$ for any shift $\delta \in
\mathbb{R}$. -/
theorem marginalPosterior_eq_gamma_kernel_mul_ratio {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b lam : ℝ} (hna : 0 < (n : ℝ) - a + 1) (hlam : 0 < lam) (δ : ℝ) :
    marginalPosterior x a b lam =
      lam ^ ((n : ℝ) - b) * exp (-lam * δ) * (∏ i, (1 - exp (-lam * x i))⁻¹) *
        Gamma ((n : ℝ) - a + 1) *
        (exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) /
          posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1) := by
  rw [marginalPosterior_def, div_rpow (exp_pos _).le (posteriorAlphaRate_pos hx hlam).le,
    ← exp_mul, mul_assoc (-lam), div_mul_cancel₀ _ hna.ne']
  have h_exp_split : exp (-lam * ∑ i, x i) = exp (-lam * δ) * exp (-lam * ((∑ j, x j) - δ)) := by
    rw [← exp_add]; congr 1; ring
  rw [h_exp_split]; ring
/-- Pointwise bound on the exponential-to-rate ratio for $\lambda > 0$. -/
private theorem exp_div_posteriorAlphaRate_le {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (a δ : ℝ) (i₀ : Fin n) {lam : ℝ} (hlam : 0 < lam) :
    exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) / posteriorAlphaRate x lam ≤
      exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i₀)) := by
  have h_u_pos : 0 < exp (-lam * x i₀) := exp_pos _
  have h_one_sub_lt : 1 - exp (-lam * x i₀) < exp (-exp (-lam * x i₀)) := by
    linarith [one_sub_exp_neg_lt h_u_pos]
  have h_log_lt : log (1 - exp (-lam * x i₀)) < -exp (-lam * x i₀) := by
    have h := log_lt_log (one_sub_exp_neg_mul_pos hlam (hx i₀)) h_one_sub_lt; rwa [log_exp] at h
  have h_single_le : -log (1 - exp (-lam * x i₀)) ≤ posteriorAlphaRate x lam := by
    rw [posteriorAlphaRate_eq_sum_neg_log]
    exact Finset.single_le_sum (fun i _ ↦ (neg_log_one_sub_exp_neg_mul_pos hlam (hx i)).le)
      (Finset.mem_univ i₀)
  refine (div_le_div_of_nonneg_left (exp_pos _).le h_u_pos (by linarith)).trans_eq ?_
  rw [← exp_sub]; congr 1; ring
/-- When $\frac{\sum_{j=1}^n x_j - \delta}{n-a+1} - x_{i_0} > 0$, the ratio
$\frac{e^{-\lambda \frac{\sum_{j=1}^n x_j - \delta}{n-a+1}}}
{-\sum_{i=1}^n \ln(1 - e^{-\lambda x_i})}$ tends to $0$ as $\lambda \to \infty$. -/
theorem tendsto_exp_div_posteriorAlphaRate_atTop {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a δ : ℝ} {i₀ : Fin n}
    (hi₀ : 0 < ((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i₀) :
    Tendsto (fun lam : ℝ ↦
      exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) /
        posteriorAlphaRate x lam) atTop (𝓝 0) := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt (Fin.pos i₀)⟩
  have h_lin : Tendsto (fun lam : ℝ ↦ -(((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i₀) * lam)
      atTop atBot := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hi₀) tendsto_id
  have h_exp_zero :
      Tendsto (fun lam : ℝ ↦ exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i₀)))
        atTop (𝓝 0) := by
    refine (tendsto_exp_atBot.comp h_lin).congr fun lam ↦ ?_; dsimp; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact div_nonneg (exp_pos _).le (posteriorAlphaRate_pos hx hlam).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact exp_div_posteriorAlphaRate_le hx a δ i₀ hlam
/-- Tail integrability on $[c, \infty)$ given a positive shift witness $\delta > 0$. -/
private theorem integrableOn_marginalPosterior_Ici_of_shift {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a : ℝ} (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) {c : ℝ} (hc : 0 < c)
    {δ : ℝ} (hδ : 0 < δ) {i₀ : Fin n} (hi₀ : 0 < ((∑ j, x j) - δ) / ((n : ℝ) - a + 1) - x i₀) :
    IntegrableOn (marginalPosterior x a b) (Ici c) := by
  let m : ℝ := max ((n : ℝ) - b) 0
  have hm_pos : 0 < m + 1 := by have : 0 ≤ m := le_max_right _ _; linarith
  have h_gamma_int : IntegrableOn (gammaPDFReal (m + 1) δ) (Ici c) :=
    (integrableOn_gammaPDFReal_Ioi hm_pos hδ).mono_set (Ici_subset_Ioi.mpr hc)
  let K : ℝ := c ^ ((n : ℝ) - b - m) * (∏ i, (1 - exp (-c * x i))⁻¹) *
    Gamma ((n : ℝ) - a + 1) * (Gamma (m + 1) / δ ^ (m + 1))
  refine (h_gamma_int.const_mul K).mono'
    ((continuousOn_marginalPosterior_Ioi hx a b).mono (Ici_subset_Ioi.mpr hc)
      |>.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with lam (hlam_c : c ≤ lam)
  have hlam : 0 < lam := hc.trans_le hlam_c
  rw [Real.norm_of_nonneg (marginalPosterior_pos hx hna hlam).le,
    marginalPosterior_eq_gamma_kernel_mul_ratio hx hna hlam δ]
  have h_ratio_le_one : (exp (-lam * (((∑ j, x j) - δ) / ((n : ℝ) - a + 1))) /
        posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1) ≤ 1 :=
    rpow_le_one (div_nonneg (exp_pos _).le (posteriorAlphaRate_pos hx hlam).le)
      ((exp_div_posteriorAlphaRate_le hx a δ i₀ hlam).trans (exp_le_one_iff.mpr (by nlinarith)))
      hna.le
  have h_prod_le : (∏ i, (1 - exp (-lam * x i))⁻¹) ≤ ∏ i, (1 - exp (-c * x i))⁻¹ := by
    gcongr with i
    · intro j _; exact inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam (hx j)).le
    · exact one_sub_exp_neg_mul_pos hc (hx i)
    · exact (hx i).le
  have h_pow_le : lam ^ ((n : ℝ) - b) ≤ c ^ ((n : ℝ) - b - m) * lam ^ m := by
    have h_rpow_div : (lam / c) ^ ((n : ℝ) - b - m) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos ((one_le_div hc).mpr hlam_c)
        (sub_nonpos.mpr (le_max_left _ _))
    rw [div_rpow hlam.le hc.le] at h_rpow_div
    have h_mul := mul_le_mul_of_nonneg_right
      ((div_le_one (rpow_pos_of_pos hc _)).mp h_rpow_div) (rpow_pos_of_pos hlam m).le
    rwa [← rpow_add hlam, sub_add_cancel] at h_mul
  have h_gamma_eq : (Gamma (m + 1) / δ ^ (m + 1)) * gammaPDFReal (m + 1) δ lam =
      lam ^ m * exp (-lam * δ) := by
    rw [gammaPDFReal, ite_eq_left hlam.le]
    have h_d : δ ^ (m + 1) ≠ 0 := (rpow_pos_of_pos hδ _).ne'
    have h_g : Gamma (m + 1) ≠ 0 := (Gamma_pos_of_pos hm_pos).ne'
    rw [show m + 1 - 1 = m by ring, show -(δ * lam) = -lam * δ by ring]; field_simp [h_d, h_g]
  have h_K_eq : K * gammaPDFReal (m + 1) δ lam =
      ((c ^ ((n : ℝ) - b - m) * lam ^ m) * exp (-lam * δ)) *
        ((∏ i, (1 - exp (-c * x i))⁻¹) * Gamma ((n : ℝ) - a + 1)) * 1 := by
    dsimp [K]; rw [mul_assoc _ (Gamma (m + 1) / δ ^ (m + 1)), h_gamma_eq]; ring
  rw [h_K_eq, show lam ^ ((n : ℝ) - b) * exp (-lam * δ) *
      (∏ i, (1 - exp (-lam * x i))⁻¹) * Gamma ((n : ℝ) - a + 1) =
    (lam ^ ((n : ℝ) - b) * exp (-lam * δ)) *
      ((∏ i, (1 - exp (-lam * x i))⁻¹) * Gamma ((n : ℝ) - a + 1)) by ring]
  have h12 := mul_le_mul (mul_le_mul_of_nonneg_right h_pow_le (exp_pos (-lam * δ)).le)
    (mul_le_mul_of_nonneg_right h_prod_le (Gamma_pos_of_pos hna).le)
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦
      inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam (hx i)).le) (Gamma_pos_of_pos hna).le)
    (by positivity : 0 ≤ (c ^ ((n : ℝ) - b - m) * lam ^ m) * exp (-lam * δ))
  exact mul_le_mul h12 h_ratio_le_one
    (rpow_nonneg (div_nonneg (exp_pos _).le (posteriorAlphaRate_pos hx hlam).le) _)
    (mul_nonneg (by positivity) (mul_nonneg (Finset.prod_nonneg fun i _ ↦
      inv_nonneg.mpr (one_sub_exp_neg_mul_pos hc (hx i)).le) (Gamma_pos_of_pos hna).le))
/-- For any $c > 0$, $n \ge 2$, $a \ge 1$, $n - a + 1 > 0$, non-constant positive sample $x_i >
0$, and any $b \in \mathbb{R}$, $\pi(\lambda \mid \bm{X})$ is integrable on $[c, \infty)$. -/
theorem integrableOn_marginalPosterior_Ici {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (marginalPosterior x a b) (Ici c) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, hδ, _, hi₀⟩ := lemma_infty hn hx hne ha hna
  exact integrableOn_marginalPosterior_Ici_of_shift hx hna b hc hδ hi₀
/-- For any $c > 0$, $n \ge 1$, $a > 1$, $n - a + 1 > 0$, positive sample $x_i > 0$, and any
$b \in \mathbb{R}$, $\pi(\lambda \mid \bm{X})$ is integrable on $[c, \infty)$. -/
theorem integrableOn_marginalPosterior_Ici_of_one_lt {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a : ℝ} (ha : 1 < a) (hna : 0 < (n : ℝ) - a + 1) (b : ℝ) {c : ℝ}
    (hc : 0 < c) : IntegrableOn (marginalPosterior x a b) (Ici c) := by
  obtain ⟨_, hδ, _, hi₀⟩ := lemma_infty_of_one_lt hx ha hna
  exact integrableOn_marginalPosterior_Ici_of_shift hx hna b hc hδ hi₀

/-! ### Section 4: Small-$\lambda$ upper bound and integrability near $0$ -/
/-- Upper bound on $\pi(\lambda \mid \bm{X})$ for $\lambda > 0$ with $\lambda x_i < 1$. -/
theorem marginalPosterior_lt_upper_bound {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b lam : ℝ}
    (hna : 0 < (n : ℝ) - a + 1) (hlam : 0 < lam) (hlam_x : ∀ i, lam * x i < 1) :
    marginalPosterior x a b lam <
      lam ^ (-b) * exp (-lam * ∑ i, x i) * (∏ i, (x i - lam * x i ^ 2 / 2)⁻¹) *
        (Gamma ((n : ℝ) - a + 1) /
          (-(n : ℝ) * log lam - ∑ i, log (x i)) ^ ((n : ℝ) - a + 1)) := by
  rw [marginalPosterior_def]
  have h_quad_pos : ∀ i, 0 < x i - lam * x i ^ 2 / 2 := fun i ↦ by
    have h_mul := mul_lt_mul_of_pos_right (hlam_x i) (hx i)
    rw [sq, ← mul_assoc]; linarith [hx i]
  have h_prod_le : (∏ i, (1 - exp (-lam * x i))⁻¹) ≤
      ∏ i : Fin n, (lam⁻¹ * (x i - lam * x i ^ 2 / 2)⁻¹) := by
    gcongr with i
    · intro j _; exact inv_nonneg.mpr (one_sub_exp_neg_mul_pos hlam (hx j)).le
    · rw [← mul_inv]
      exact (inv_strictAnti₀ (mul_pos hlam (h_quad_pos i))
        (mul_sub_half_mul_sq_lt_one_sub_exp_neg hlam (hx i))).le
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at h_prod_le
  have h_log_sum_eq : -(n : ℝ) * log lam - ∑ i, log (x i) = ∑ i, -log (lam * x i) := by
    have h_split : ∀ i, -log (lam * x i) = -log lam - log (x i) := fun i ↦ by
      rw [log_mul hlam.ne' (hx i).ne']; ring
    simp_rw [h_split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have h_log_pos : 0 < -(n : ℝ) * log lam - ∑ i, log (x i) := by
    rw [h_log_sum_eq]
    exact Finset.sum_pos (fun i _ ↦ neg_pos.mpr (log_neg (mul_pos hlam (hx i)) (hlam_x i)))
      Finset.univ_nonempty
  have h_log_lt : -(n : ℝ) * log lam - ∑ i, log (x i) < posteriorAlphaRate x lam := by
    rw [h_log_sum_eq, posteriorAlphaRate_eq_sum_neg_log]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      neg_log_lt_neg_log_one_sub_exp_neg hlam (hx i)
  have h_gamma_div_lt := div_lt_div_of_pos_left (Gamma_pos_of_pos hna)
    (rpow_pos_of_pos h_log_pos _) (rpow_lt_rpow h_log_pos.le h_log_lt hna)
  have h_lam_pow : lam ^ ((n : ℝ) - b) * (lam⁻¹) ^ n = lam ^ (-b) := by
    rw [inv_pow, ← rpow_natCast lam n, sub_eq_add_neg, rpow_add hlam,
      mul_comm (lam ^ (n : ℝ)), mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hlam _).ne', mul_one]
  have h_first_le :
      lam ^ ((n : ℝ) - b) * exp (-lam * ∑ i, x i) * (∏ i, (1 - exp (-lam * x i))⁻¹) ≤
        lam ^ (-b) * exp (-lam * ∑ i, x i) * (∏ i, (x i - lam * x i ^ 2 / 2)⁻¹) :=
    (mul_le_mul_of_nonneg_left h_prod_le
      (mul_pos (rpow_pos_of_pos hlam ((n : ℝ) - b)) (exp_pos (-lam * ∑ i, x i))).le).trans_eq
      (by rw [← h_lam_pow]; ring)
  have h_first_rhs_pos :
      0 < lam ^ (-b) * exp (-lam * ∑ i, x i) * (∏ i, (x i - lam * x i ^ 2 / 2)⁻¹) :=
    mul_pos (mul_pos (rpow_pos_of_pos hlam _) (exp_pos _))
      (Finset.prod_pos fun i _ ↦ inv_pos.mpr (h_quad_pos i))
  have h_second_lhs_pos :
      0 < Gamma ((n : ℝ) - a + 1) / (posteriorAlphaRate x lam) ^ ((n : ℝ) - a + 1) :=
    div_pos (Gamma_pos_of_pos hna) (rpow_pos_of_pos (posteriorAlphaRate_pos hx hlam) _)
  exact (mul_le_mul_of_nonneg_right h_first_le h_second_lhs_pos.le).trans_lt
    (mul_lt_mul_of_pos_left h_gamma_div_lt h_first_rhs_pos)
/-- Explicit antiderivative identity for the logarithmic boundary term at $b = 1$. -/
theorem hasDerivAt_log_term_antideriv {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {a lam : ℝ} (hna : (n : ℝ) ≠ a) (hlam : 0 < lam)
    (hlog : 0 < -(n : ℝ) * log lam - ∑ i, log (x i)) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / ((n : ℝ) * ((n : ℝ) - a))) *
        (-(n : ℝ) * log t - ∑ i, log (x i)) ^ (-((n : ℝ) - a)))
      (lam⁻¹ * (1 / (-(n : ℝ) * log lam - ∑ i, log (x i)) ^ ((n : ℝ) - a + 1))) lam := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hna_sub : (n : ℝ) - a ≠ 0 := sub_ne_zero.mpr hna
  have h_inner : HasDerivAt (fun t : ℝ ↦ -(n : ℝ) * log t - ∑ i, log (x i))
      (-(n : ℝ) * lam⁻¹) lam := ((hasDerivAt_log hlam.ne').const_mul (-(n : ℝ))).sub_const _
  have h_rpow := h_inner.rpow_const (p := -((n : ℝ) - a)) (Or.inl hlog.ne')
  convert h_rpow.const_mul (1 / ((n : ℝ) * ((n : ℝ) - a))) using 1
  rw [show -((n : ℝ) - a) - 1 = -((n : ℝ) - a + 1) by ring, rpow_neg hlog.le]
  field_simp [hn_ne, hna_sub]
/-- Small-$\lambda$ integrability on $(0, c_0]$ where $c_0 = (2\sum_{i=1}^n x_i)^{-1}$. -/
private theorem integrableOn_marginalPosterior_Ioc_small {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ}
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IntegrableOn (marginalPosterior x a b) (Ioc 0 (1 / (2 * ∑ i, x i))) := by
  let S : ℝ := ∑ i, x i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  let c₀ : ℝ := 1 / (2 * S)
  have hc₀_pos : 0 < c₀ := by positivity
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  have h_lam_x_half : ∀ {lam : ℝ}, lam ∈ Ioc 0 c₀ → ∀ i, lam * x i ≤ 1 / 2 := fun hlam i ↦ by
    have hxi_le : x i ≤ S := Finset.single_le_sum (fun j _ ↦ (hx j).le) (Finset.mem_univ i)
    exact (mul_le_mul hlam.2 hxi_le (hx i).le hc₀_pos.le).trans_eq
      (by dsimp [c₀]; field_simp [hS_pos.ne'])
  have h_quad_ge_half :
      ∀ {lam : ℝ}, lam ∈ Ioc 0 c₀ → ∀ i, x i / 2 ≤ x i - lam * x i ^ 2 / 2 := fun hlam i ↦ by
    have h_mul := mul_le_mul_of_nonneg_right (h_lam_x_half hlam i) (hx i).le
    rw [sq, ← mul_assoc]; linarith [hx i]
  have h_log2_pos : 0 < log 2 := log_pos one_lt_two
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h_log_lower : ∀ {lam : ℝ}, lam ∈ Ioc 0 c₀ →
      (n : ℝ) * log 2 ≤ -(n : ℝ) * log lam - ∑ i, log (x i) := fun {lam} hlam ↦ by
    have h_sum_eq : -(n : ℝ) * log lam - ∑ i, log (x i) = ∑ i, -log (lam * x i) := by
      have h_split : ∀ i, -log (lam * x i) = -log lam - log (x i) := fun i ↦ by
        rw [log_mul hlam.1.ne' (hx i).ne']; ring
      simp_rw [h_split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [h_sum_eq, show (n : ℝ) * log 2 = ∑ _i : Fin n, log 2 by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h_le := log_le_log (mul_pos hlam.1 (hx i)) (h_lam_x_half hlam i)
    rw [one_div, log_inv] at h_le; linarith
  have h_prod_bound : ∀ {lam : ℝ}, lam ∈ Ioc 0 c₀ →
      (∏ i, (x i - lam * x i ^ 2 / 2)⁻¹) ≤ ∏ i, (2 / x i) := fun hlam ↦ by
    gcongr with i
    · intro j _; exact inv_nonneg.mpr ((half_pos (hx j)).le.trans (h_quad_ge_half hlam j))
    · have h_inv := inv_anti₀ (half_pos (hx i)) (h_quad_ge_half hlam i); rwa [inv_div] at h_inv
  let M₀ : ℝ := (∏ i, (2 / x i)) * Gamma ((n : ℝ) - a + 1)
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ by have := hx i; positivity) (Gamma_pos_of_pos hna).le
  have h_common_bound : ∀ {lam : ℝ}, lam ∈ Ioc 0 c₀ →
      marginalPosterior x a b lam ≤
        M₀ * (lam ^ (-b) * (1 / (-(n : ℝ) * log lam - ∑ i, log (x i)) ^ ((n : ℝ) - a + 1))) := by
    intro lam hlam
    have hlam_pos : 0 < lam := hlam.1
    have h_lt_one : ∀ i, lam * x i < 1 := fun i ↦ (h_lam_x_half hlam i).trans_lt (by norm_num)
    refine (marginalPosterior_lt_upper_bound hx hna hlam_pos h_lt_one).le.trans ?_
    have h_exp_le : exp (-lam * ∑ i, x i) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have h_prod_nonneg : 0 ≤ ∏ i, (x i - lam * x i ^ 2 / 2)⁻¹ := Finset.prod_nonneg fun i _ ↦
      inv_nonneg.mpr ((half_pos (hx i)).le.trans (h_quad_ge_half hlam i))
    have h_first : lam ^ (-b) * exp (-lam * ∑ i, x i) * (∏ i, (x i - lam * x i ^ 2 / 2)⁻¹) ≤
        lam ^ (-b) * 1 * (∏ i, (2 / x i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_exp_le (rpow_pos_of_pos hlam_pos _).le)
        (h_prod_bound hlam) h_prod_nonneg (by positivity)
    have h_log_pos : 0 < -(n : ℝ) * log lam - ∑ i, log (x i) :=
      (mul_pos hn_pos h_log2_pos).trans_le (h_log_lower hlam)
    have h_m := mul_le_mul_of_nonneg_right h_first
      (div_nonneg (Gamma_pos_of_pos hna).le (rpow_pos_of_pos h_log_pos ((n : ℝ) - a + 1)).le)
    exact h_m.trans_eq (by dsimp [M₀]; ring)
  have h_meas : AEStronglyMeasurable (marginalPosterior x a b) (volume.restrict (Ioc 0 c₀)) :=
    ((continuousOn_marginalPosterior_Ioi hx a b).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  rcases h_cond with ⟨hb, _⟩ | ⟨rfl, ha_lt⟩
  · let M : ℝ := M₀ / ((n : ℝ) * log 2) ^ ((n : ℝ) - a + 1)
    have h_iv : IntervalIntegrable (fun lam : ℝ ↦ lam ^ (-b)) volume 0 c₀ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h_rpow_int : IntegrableOn (fun lam : ℝ ↦ M * lam ^ (-b)) (Ioc 0 c₀) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc₀_pos.le).mp h_iv).const_mul M
    refine h_rpow_int.mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
    rw [Real.norm_of_nonneg (marginalPosterior_pos hx hna hlam.1).le]
    refine (h_common_bound hlam).trans ?_
    have h_inv_le : 1 / (-(n : ℝ) * log lam - ∑ i, log (x i)) ^ ((n : ℝ) - a + 1) ≤
        1 / ((n : ℝ) * log 2) ^ ((n : ℝ) - a + 1) :=
      one_div_le_one_div_of_le (rpow_pos_of_pos (mul_pos hn_pos h_log2_pos) _)
        (rpow_le_rpow (mul_pos hn_pos h_log2_pos).le (h_log_lower hlam) hna.le)
    have h_m := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h_inv_le (rpow_pos_of_pos hlam.1 (-b)).le) hM₀_nonneg
    exact h_m.trans_eq (by dsimp [M]; ring)
  · let F : ℝ → ℝ := fun t ↦ (1 / ((n : ℝ) * ((n : ℝ) - a))) *
      (-(n : ℝ) * log t - ∑ i, log (x i)) ^ (-((n : ℝ) - a))
    let g : ℝ → ℝ := fun t ↦ t⁻¹ * (1 / (-(n : ℝ) * log t - ∑ i, log (x i)) ^ ((n : ℝ) - a + 1))
    have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr ha_lt
    have h_g_nonneg : ∀ {t : ℝ}, t ∈ Ioc 0 c₀ → 0 ≤ g t := fun {t} ht ↦ by
      have ht_pos : 0 < t := ht.1
      have h_log_pos := (mul_pos hn_pos h_log2_pos).trans_le (h_log_lower ht)
      dsimp [g]; positivity
    have h_g_cont : ContinuousOn g (Ioc 0 c₀) := by
      have h_u : ContinuousOn (fun t : ℝ ↦ -(n : ℝ) * log t - ∑ i, log (x i)) (Ioc 0 c₀) :=
        ((continuousOn_log.mono fun t (ht : t ∈ Ioc 0 c₀) ↦ ht.1.ne').const_mul
          (-(n : ℝ))).sub continuousOn_const
      refine (continuousOn_inv₀.mono fun t (ht : t ∈ Ioc 0 c₀) ↦ ht.1.ne').mul
        (continuousOn_const.div
          (h_u.rpow_const fun t ht ↦
            Or.inl ((mul_pos hn_pos h_log2_pos).trans_le (h_log_lower ht)).ne')
          fun t ht ↦
            (rpow_pos_of_pos ((mul_pos hn_pos h_log2_pos).trans_le (h_log_lower ht)) _).ne')
    let a_seq : ℕ → ℝ := fun k ↦ c₀ / ((k : ℝ) + 2)
    have ha_pos : ∀ k, 0 < a_seq k := fun k ↦ by dsimp [a_seq]; positivity
    have ha_le : ∀ k, a_seq k ≤ c₀ := fun k ↦
      div_le_self hc₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have ha_tendsto : Tendsto a_seq atTop (𝓝 0) := by
      dsimp [a_seq]; simpa using tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h_g_int : IntegrableOn g (Ioc 0 c₀) := by
      refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := F c₀) (a := a_seq)
        (l := atTop) (fun k ↦ (h_g_cont.mono (Icc_subset_Ioc (ha_pos k) le_rfl)).integrableOn_Icc
          |>.mono_set Ioc_subset_Icc_self) ha_tendsto (Eventually.of_forall fun k ↦ ?_)
      have h_Icc_sub : Icc (a_seq k) c₀ ⊆ Ioc 0 c₀ := Icc_subset_Ioc (ha_pos k) le_rfl
      have h_deriv : ∀ t ∈ Icc (a_seq k) c₀, HasDerivAt F (g t) t := fun t ht ↦
        hasDerivAt_log_term_antideriv x ha_lt.ne' (h_Icc_sub ht).1
          ((mul_pos hn_pos h_log2_pos).trans_le (h_log_lower (h_Icc_sub ht)))
      have h_F_cont : ContinuousOn F (Icc (a_seq k) c₀) :=
        fun t ht ↦ (h_deriv t ht).continuousAt.continuousWithinAt
      have h_norm_eq : ∫ t in Ioc (a_seq k) c₀, ‖g t‖ = ∫ t in a_seq k..c₀, g t := by
        rw [intervalIntegral.integral_of_le (ha_le k)]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          Real.norm_of_nonneg (h_g_nonneg (h_Icc_sub (Ioc_subset_Icc_self ht)))
      rw [h_norm_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (ha_le k) h_F_cont
        (fun t ht ↦ h_deriv t (Ioo_subset_Icc_self ht))
        ((h_g_cont.mono h_Icc_sub).intervalIntegrable_of_Icc (ha_le k))]
      have h_Fa_nonneg : 0 ≤ F (a_seq k) := by
        have h_log_pos := (mul_pos hn_pos h_log2_pos).trans_le (h_log_lower ⟨ha_pos k, ha_le k⟩)
        dsimp [F]; positivity
      linarith
    refine (h_g_int.const_mul M₀).mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
    rw [Real.norm_of_nonneg (marginalPosterior_pos hx hna hlam.1).le]
    have h_cb := h_common_bound hlam; rwa [rpow_neg_one] at h_cb
/-- For any $c > 0$, $n \ge 1$, $x_i > 0$, and $(b < 1 \land a - 1 < n) \lor (b = 1 \land a <
n)$, the marginal posterior kernel $\pi(\lambda \mid \bm{X})$ is integrable on $(0, c]$. -/
theorem integrableOn_marginalPosterior_Ioc {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ}
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (marginalPosterior x a b) (Ioc 0 c) := by
  let c₀ : ℝ := 1 / (2 * ∑ i, x i)
  have hS_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  have hc₀_pos : 0 < c₀ := by positivity
  let m : ℝ := min c c₀
  have hm_pos : 0 < m := lt_min hc hc₀_pos
  rw [← Ioc_union_Ioc_eq_Ioc hm_pos.le (min_le_left c c₀)]
  refine ((integrableOn_marginalPosterior_Ioc_small hx h_cond).mono_set
    (Ioc_subset_Ioc_right (min_le_right c c₀))).union ?_
  have h_sub : Icc m c ⊆ Ioi (0 : ℝ) := fun t ht ↦ hm_pos.trans_le ht.1
  exact ((continuousOn_marginalPosterior_Ioi hx a b).mono h_sub).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

end Papers.arxiv_2309_13432
