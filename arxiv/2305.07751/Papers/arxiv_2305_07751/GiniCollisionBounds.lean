module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.GiniCollisionDefs
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Private and Communication-Efficient Gini and Collision Entropy Estimators: Bounds

This module proves the multiplicative Chernoff sample complexity theorems for the $b$-bit
$\alpha$-locally differentially private Gini entropy and collision entropy estimators defined in
`Papers.arxiv_2305_07751.GiniCollisionDefs`, together with counterexamples illustrating two
mathematical discrepancies in the source text and the experimental distribution families.

## Main declarations

- `Papers.arxiv_2305_07751.measureReal_abs_sum_sub_ge_le_two_mul_exp`,
  `Papers.arxiv_2305_07751.gini_estimation_sample_complexity`,
  `Papers.arxiv_2305_07751.abs_log_one_add_le_two_mul`,
  `Papers.arxiv_2305_07751.collisionEst_error_le_of_giniEst_error_le`,
  `Papers.arxiv_2305_07751.collision_estimation_sample_complexity`,
  `Papers.arxiv_2305_07751.collision_estimation_sample_complexity_of_card`: two-sided
  multiplicative Chernoff inequality and high-probability sample complexity bounds for Gini and
  collision entropies.
- `Papers.arxiv_2305_07751.raw_gini_estimator_bias_counterexample`,
  `Papers.arxiv_2305_07751.log_ineq_neg_counterexample`: counterexamples for the un-subtracted
  Gini estimator formula and the logarithmic inequality in the appendix.
- `Papers.arxiv_2305_07751.sectionSevenPairwiseTreeDist`,
  `Papers.arxiv_2305_07751.sectionSevenChainDist`,
  `Papers.arxiv_2305_07751.discreteExpDist`: experimental pairwise/chain distributions on
  $\{0, 1\}$ and discrete exponential distributions $p_i \propto e^{-i}$ on $\mathrm{Fin}\,k$.

## Source correspondence

In `arxiv.tex` (`arXiv:2305.07751v1`):
- Section `\label{sec:ginicollision}`, Theorem `\ref{thm:ginicollision}` and Appendix
  `\label{sec:ginicollisionproof}`: `measureReal_abs_sum_sub_ge_le_two_mul_exp`,
  `gini_estimation_sample_complexity`, `abs_log_one_add_le_two_mul`,
  `collisionEst_error_le_of_giniEst_error_le`, `collision_estimation_sample_complexity`,
  `collision_estimation_sample_complexity_of_card`.
- Section `Experiments`: `sectionSevenPairwiseTreeDist`, `sectionSevenChainDist`,
  `discreteExpDist`.

## Formalization Notes

1. In Algorithm `\ref{alg:ginicollision}`, the server output formula
   $\hat{G}_{\mathrm{raw}} = (2^b \bar{c} - 1) / (\lambda^2 (2^b - 1))$ estimates
   $\bar{G}(p) = 1 - G(p)$ rather than $G(p)$ (and $\hat{C} = -\log(1 - \hat{G})$ can receive a
   nonpositive argument when $\bar{c}$ is small); formalized in
   `raw_gini_estimator_bias_counterexample` and repaired via
   $\hat{G} = 1 - (2^b \bar{c} - 1) / (\lambda^2 (2^b - 1))$ and
   $\hat{C} = -\log(\max(1 - \hat{G}, \eta_0))$.
2. In Appendix `\label{sec:ginicollisionproof}`, the inequality
   $|\log((1 - \hat{G}) / (1 - G(X)))| \le |\hat{G} - G(X)| / (1 - G(X))$ fails when
   $\hat{G} > G(X)$ (formalized in `log_ineq_neg_counterexample` at $G = 1/2, \hat{G} = 3/4$) and
   is repaired via `abs_log_one_add_le_two_mul` on $|u| \le 1/2$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal ProbabilityTheory
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2305_07751

/-! ### 4. Multiplicative Chernoff Bounds and Sample Complexity Theorems -/

section SampleComplexity

/-- **Two-sided multiplicative Chernoff inequality**: for mutually independent $[0, 1]$-valued
random variables $(c_i)_{i \in s}$ with total expectation $\mu = \sum_{i \in s} \mathbb{E}[c_i]$
and any $\epsilon_0 \ge 0$,
$\Pr\left[\left|\sum_{i \in s} c_i - \mu\right| \ge \epsilon_0 \mu\right] \le
2 \exp\left(-\frac{\epsilon_0^2 \mu}{2 + \epsilon_0}\right)$. -/
theorem measureReal_abs_sum_sub_ge_le_two_mul_exp
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {c : ι → Ω → ℝ}
    (h_indep : iIndepFun c P) {s : Finset ι} {ε₀ : ℝ}
    (hc : ∀ i ∈ s, AEMeasurable (c i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, c i ω ∈ Set.Icc (0 : ℝ) 1)
    (hε₀ : 0 ≤ ε₀) :
    P.real {ω | ε₀ * (∑ i ∈ s, P[c i]) ≤ |(∑ i ∈ s, c i ω) - (∑ i ∈ s, P[c i])|} ≤
      2 * Real.exp (-(ε₀ ^ 2 * (∑ i ∈ s, P[c i])) / (2 + ε₀)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ : ℝ := ∑ i ∈ s, P[c i]
  have hμ : 0 ≤ μ :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ h ↦ h.1)
  have hsub : {ω | ε₀ * μ ≤ |(∑ i ∈ s, c i ω) - μ|} ⊆
      {ω | (1 + ε₀) * μ ≤ ∑ i ∈ s, c i ω} ∪ {ω | ∑ i ∈ s, c i ω ≤ (1 - ε₀) * μ} := by
    intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases le_abs.mp hω with h1 | h2 <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hexp_up : Real.exp (-μ * ε₀ ^ 2 / (2 + 2 * ε₀ / 3)) ≤
      Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      show -(ε₀ ^ 2 * μ) * (2 + 2 * ε₀ / 3) = -2 * (ε₀ ^ 2 * μ) - 2 / 3 * (ε₀ ^ 3 * μ) by ring,
      show -μ * ε₀ ^ 2 * (2 + ε₀) = -2 * (ε₀ ^ 2 * μ) - ε₀ ^ 3 * μ by ring]
    linarith [mul_nonneg (pow_nonneg hε₀ 3) hμ]
  have hexp_lo : Real.exp (-μ * ε₀ ^ 2 / 2) ≤ Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity),
      show -(ε₀ ^ 2 * μ) * 2 = -2 * (ε₀ ^ 2 * μ) by ring,
      show -μ * ε₀ ^ 2 * (2 + ε₀) = -2 * (ε₀ ^ 2 * μ) - ε₀ ^ 3 * μ by ring]
    linarith [mul_nonneg (pow_nonneg hε₀ 3) hμ]
  calc P.real {ω | ε₀ * μ ≤ |(∑ i ∈ s, c i ω) - μ|}
      ≤ P.real ({ω | (1 + ε₀) * μ ≤ ∑ i ∈ s, c i ω} ∪
          {ω | ∑ i ∈ s, c i ω ≤ (1 - ε₀) * μ}) := measureReal_mono hsub
    _ ≤ P.real {ω | (1 + ε₀) * μ ≤ ∑ i ∈ s, c i ω} +
          P.real {ω | ∑ i ∈ s, c i ω ≤ (1 - ε₀) * μ} := measureReal_union_le _ _
    _ ≤ Real.exp (-μ * ε₀ ^ 2 / (2 + 2 * ε₀ / 3)) + Real.exp (-μ * ε₀ ^ 2 / 2) :=
        add_le_add (h_indep.measureReal_sum_ge_one_add_mul_le_exp hc h01 hε₀)
          (h_indep.measureReal_sum_le_one_sub_mul_le_exp hc h01 hε₀)
    _ ≤ Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀)) + Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀)) :=
        add_le_add hexp_up hexp_lo
    _ = 2 * Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀)) := by ring

private lemma inv_hashRRParam_le_five_half_div_of_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (hashRRParam 1 α)⁻¹ ≤ 5 / (2 * α) := by
  have hexp_lb : 1 + α + α ^ 2 / 2 + α ^ 3 / 6 ≤ Real.exp α := by
    have hsum := Real.sum_le_exp_of_nonneg hα0.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    norm_num at hsum; linarith
  have hα2 : α ^ 2 < 1 := by nlinarith
  have hα3 : α ^ 3 < 1 := by nlinarith
  have h6pos : 0 < α * (6 + 3 * α - α ^ 2 - 2 * α ^ 3) / 6 :=
    div_pos (mul_pos hα0 (by linarith)) (by norm_num)
  have hexp_ineq : 5 + 2 * α ≤ (5 - 2 * α) * Real.exp α := by
    nlinarith [mul_le_mul_of_nonneg_left hexp_lb (by linarith : 0 ≤ 5 - 2 * α)]
  rw [hashRRParam_def, inv_div,
    div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα0)) (by positivity),
    show (2 : ℝ) ^ 1 = 2 by norm_num]
  linarith

private lemma inv_hashRRParam_le_of_two_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (hashRRParam b α)⁻¹ ≤ 23 / 16 * (2 : ℝ) ^ b / α := by
  have hexp_lt : Real.exp α - 1 < 7 / 4 := by
    linarith [Real.exp_strictMono hα1, Real.exp_one_lt_d9]
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ b :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hb)
  rw [hashRRParam_def, inv_div]
  exact div_le_div₀ (by positivity) (by linarith) hα0 (by linarith [Real.add_one_le_exp α])

private lemma hashRR_complexity_bound {b : ℕ} (hb : 1 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Gbar ε M : ℝ} (hGbar : Gbar ≤ M) (hε : ε ≤ M) (h2b : (2 : ℝ)⁻¹ ^ b ≤ M) :
    (2 * (Gbar + 1 / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1))) + ε) /
        (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) ≤
      24 * (2 : ℝ) ^ (4 * b) * M / α ^ 4 := by
  have hlam_pos : 0 < hashRRParam b α := hashRRParam_pos b hα0
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) h2b
  have hα_inv_le : α⁻¹ ^ 2 ≤ α⁻¹ ^ 4 := by
    have h1le : 1 ≤ α⁻¹ := one_le_inv₀ hα0 |>.mpr hα1.le
    calc α⁻¹ ^ 2 = α⁻¹ ^ 2 * 1 := (mul_one _).symm
      _ ≤ α⁻¹ ^ 2 * α⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1le) (by positivity)
      _ = α⁻¹ ^ 4 := by ring
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have hinv := inv_hashRRParam_le_five_half_div_of_eq_one hα0 hα1
    have hinv2 : (hashRRParam 1 α)⁻¹ ^ 2 ≤ 25 / 4 * α⁻¹ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hinv 2).trans_eq (by ring)
    have hinv4 : (hashRRParam 1 α)⁻¹ ^ 4 ≤ 625 / 16 * α⁻¹ ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hinv 4).trans_eq (by ring)
    have h1le2M : 1 ≤ 2 * M := by linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
    have hnum_le : 2 * (Gbar + 1 / (hashRRParam 1 α ^ 2 * ((2 : ℝ) ^ 1 - 1))) + ε ≤
        M * (3 + 4 * (hashRRParam 1 α)⁻¹ ^ 2) := by
      rw [show 1 / (hashRRParam 1 α ^ 2 * ((2 : ℝ) ^ 1 - 1)) = (hashRRParam 1 α)⁻¹ ^ 2 by ring]
      nlinarith [sq_nonneg (hashRRParam 1 α)⁻¹]
    calc (2 * (Gbar + 1 / (hashRRParam 1 α ^ 2 * ((2 : ℝ) ^ 1 - 1))) + ε) /
          (hashRRParam 1 α ^ 2 * (1 - 1 / (2 : ℝ) ^ 1))
        = 2 * (hashRRParam 1 α)⁻¹ ^ 2 *
            (2 * (Gbar + 1 / (hashRRParam 1 α ^ 2 * ((2 : ℝ) ^ 1 - 1))) + ε) := by ring
      _ ≤ 2 * (hashRRParam 1 α)⁻¹ ^ 2 * (M * (3 + 4 * (hashRRParam 1 α)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = M * (6 * (hashRRParam 1 α)⁻¹ ^ 2 + 8 * (hashRRParam 1 α)⁻¹ ^ 4) := by ring
      _ ≤ M * (6 * (25 / 4 * α⁻¹ ^ 4) + 8 * (625 / 16 * α⁻¹ ^ 4)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hM_pos.le
      _ ≤ 24 * (2 : ℝ) ^ (4 * 1) * M / α ^ 4 := by
          rw [show 24 * (2 : ℝ) ^ (4 * 1) * M / α ^ 4 = 384 * M * α⁻¹ ^ 4 by ring]
          nlinarith [pow_pos (inv_pos.mpr hα0) 4]
  · have hinv := inv_hashRRParam_le_of_two_le hb2 hα0 hα1
    have hinv2 : (hashRRParam b α)⁻¹ ^ 2 ≤ 529 / 256 * (2 : ℝ) ^ (2 * b) * α⁻¹ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hinv 2).trans_eq
        (by rw [div_pow, mul_pow, ← pow_mul, mul_comm b 2]; ring)
    have hinv4 : (hashRRParam b α)⁻¹ ^ 4 ≤ 279841 / 65536 * (2 : ℝ) ^ (4 * b) * α⁻¹ ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hinv 4).trans_eq
        (by rw [div_pow, mul_pow, ← pow_mul, mul_comm b 4]; ring)
    have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ b :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hb2)
    have hrho_le :
        1 / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1)) ≤ 4 / 3 * M * (hashRRParam b α)⁻¹ ^ 2 := by
      have h1 := one_div_le_one_div_of_le
        (by positivity : 0 < hashRRParam b α ^ 2 * (3 / 4 * (2 : ℝ) ^ b))
        (mul_le_mul_of_nonneg_left (by linarith : 3 / 4 * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ b - 1)
          (sq_nonneg _))
      rw [show 1 / (hashRRParam b α ^ 2 * (3 / 4 * (2 : ℝ) ^ b)) =
        4 / 3 * ((2 : ℝ)⁻¹ ^ b) * (hashRRParam b α)⁻¹ ^ 2 by rw [inv_pow]; ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2b (by norm_num)) (sq_nonneg _))
    have h1_sub_ge : (3 / 4 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ b := by
      linarith [one_div_le_one_div_of_le (by norm_num) h4le]
    have hdiv_le :
        (2 * (Gbar + 1 / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1))) + ε) /
            (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) ≤
          M * (4 * (hashRRParam b α)⁻¹ ^ 2 + 32 / 9 * (hashRRParam b α)⁻¹ ^ 4) := by
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (Gbar + 1 / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1))) + ε
          ≤ M * (3 + 8 / 3 * (hashRRParam b α)⁻¹ ^ 2) := by linarith
        _ = (M * (4 * (hashRRParam b α)⁻¹ ^ 2 + 32 / 9 * (hashRRParam b α)⁻¹ ^ 4)) *
              (3 / 4 * hashRRParam b α ^ 2) := by field_simp [hlam_pos.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_pos_of_pos hlam_pos]) (by positivity)
    have h2b_4b : (2 : ℝ) ^ (2 * b) ≤ 1 / 16 * (2 : ℝ) ^ (4 * b) := by
      have h16le : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * b) :=
        (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      have hmul := mul_le_mul_of_nonneg_left h16le (by positivity : 0 ≤ (2 : ℝ) ^ (2 * b))
      rw [← pow_add, show 2 * b + 2 * b = 4 * b by omega] at hmul; linarith
    have ht1 : (hashRRParam b α)⁻¹ ^ 2 ≤ 529 / 4096 * (2 : ℝ) ^ (4 * b) * α⁻¹ ^ 4 := by
      calc (hashRRParam b α)⁻¹ ^ 2 ≤ 529 / 256 * (2 : ℝ) ^ (2 * b) * α⁻¹ ^ 2 := hinv2
        _ ≤ 529 / 256 * (1 / 16 * (2 : ℝ) ^ (4 * b)) * α⁻¹ ^ 4 := by gcongr
        _ = 529 / 4096 * (2 : ℝ) ^ (4 * b) * α⁻¹ ^ 4 := by ring
    refine hdiv_le.trans ?_
    calc M * (4 * (hashRRParam b α)⁻¹ ^ 2 + 32 / 9 * (hashRRParam b α)⁻¹ ^ 4)
        ≤ M * (4 * (529 / 4096 * (2 : ℝ) ^ (4 * b) * α⁻¹ ^ 4) +
            32 / 9 * (279841 / 65536 * (2 : ℝ) ^ (4 * b) * α⁻¹ ^ 4)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hM_pos.le
      _ ≤ 24 * (2 : ℝ) ^ (4 * b) * M / α ^ 4 := by
          rw [show 24 * (2 : ℝ) ^ (4 * b) * M / α ^ 4 =
            24 * ((2 : ℝ) ^ (4 * b) * M * α⁻¹ ^ 4) by ring]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (4 * b) * M * α⁻¹ ^ 4 by positivity]

/-- **Gini entropy sample complexity**: for any finite probability distribution $p$ on $X$,
$b \ge 1$ hash bits, $\alpha, \delta \in (0, 1)$, and $\epsilon > 0$, if
$m \ge \lceil 24 \cdot 2^{4b} \max\{1 - G(p), 2^{-b}, \epsilon\} \log(2 / \delta) /
  (\alpha^4 \epsilon^2) \rceil$,
then $\Pr[|\hat{G} - G(p)| \le \epsilon] \ge 1 - \delta$. -/
theorem gini_estimation_sample_complexity
    {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ} (hp : IsProbDist p)
    {b : ℕ} (hb : 1 ≤ b) {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ}
    (hm : Nat.ceil (24 * (2 : ℝ) ^ (4 * b) *
      max (max (1 - finiteGiniEntropy p) ((2 : ℝ)⁻¹ ^ b)) ε *
      Real.log (2 / δ) / (α ^ 4 * ε ^ 2)) ≤ m) :
    1 - δ ≤ (pairSampleSpace hp b hα0.le m).real
      {ω | |giniEst b α (collisionFreq ω) - finiteGiniEntropy p| ≤ ε} := by
  let M : ℝ := max (max (1 - finiteGiniEntropy p) ((2 : ℝ)⁻¹ ^ b)) ε
  have hGbar_le : 1 - finiteGiniEntropy p ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2b_le : (2 : ℝ)⁻¹ ^ b ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hε_le : ε ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hε0 hε_le
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hm_real_ge : 24 * (2 : ℝ) ^ (4 * b) * M * Real.log (2 / δ) / (α ^ 4 * ε ^ 2) ≤ m :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < 24 * (2 : ℝ) ^ (4 * b) * M * Real.log (2 / δ) / (α ^ 4 * ε ^ 2) := by positivity
    linarith
  let P : Measure (Fin m → PairSample X b) := pairSampleSpace hp b hα0.le m
  have hlam_pos : 0 < hashRRParam b α := hashRRParam_pos b hα0
  have h2b_gt_one : (1 : ℝ) < (2 : ℝ) ^ b :=
    (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 1).trans_le (pow_le_pow_right₀ (by norm_num) hb)
  have h2b_sub_pos : 0 < (2 : ℝ) ^ b - 1 := sub_pos.mpr h2b_gt_one
  have h1_sub_pos : 0 < 1 - 1 / (2 : ℝ) ^ b := by
    rw [sub_pos, div_lt_one (by positivity)]; exact h2b_gt_one
  let Gbar : ℝ := 1 - finiteGiniEntropy p
  let ρ : ℝ := 1 / (hashRRParam b α ^ 2 * ((2 : ℝ) ^ b - 1))
  have hρ_pos : 0 < ρ := by positivity
  have hGbar_rho_pos : 0 < Gbar + ρ := by linarith [one_sub_finiteGiniEntropy_nonneg p]
  let ε₀ : ℝ := ε / (Gbar + ρ)
  have hε₀_pos : 0 < ε₀ := div_pos hε0 hGbar_rho_pos
  let c : Fin m → (Fin m → PairSample X b) → ℝ := collisionInd b m
  have hexp_each : ∀ q : Fin m,
      P[c q] = hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * (Gbar + ρ) := fun q ↦ by
    rw [expected_collision_indicator_eq hp b hα0.le m q]; dsimp only [Gbar, ρ]
    have h2b_ne : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp [h2b_ne, hlam_pos.ne', h2b_sub_pos.ne']
  let μ : ℝ := ∑ q : Fin m, P[c q]
  have hμ_eq : μ = (m : ℝ) * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * (Gbar + ρ)) := by
    simp_rw [μ, hexp_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hscale_pos : 0 < (m : ℝ) * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b)) := by positivity
  have hevent_eq :
      {ω : Fin m → PairSample X b | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|} =
        {ω : Fin m → PairSample X b | ε₀ * μ ≤ |(∑ q : Fin m, c q ω) - μ|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hdiff_eq : ((m : ℝ) * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b))) *
        (giniEst b α (collisionFreq ω) - finiteGiniEntropy p) = μ - ∑ q : Fin m, c q ω := by
      rw [hμ_eq, giniEst_def, collisionFreq_def,
        show finiteGiniEntropy p = 1 - Gbar by dsimp only [Gbar]; ring]
      have h2b_ne : (2 : ℝ) ^ b ≠ 0 := by positivity
      dsimp only [c, ρ]; field_simp [hm_pos.ne', h2b_ne, hlam_pos.ne', h2b_sub_pos.ne']; ring
    rw [← mul_le_mul_iff_right₀ hscale_pos,
      show ((m : ℝ) * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b))) *
          |giniEst b α (collisionFreq ω) - finiteGiniEntropy p| = |(∑ q : Fin m, c q ω) - μ| by
        rw [← abs_of_pos hscale_pos, ← abs_mul, hdiff_eq, abs_sub_comm],
      show ((m : ℝ) * (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b))) * ε = ε₀ * μ by
        rw [hμ_eq]; dsimp only [ε₀]; field_simp [hGbar_rho_pos.ne']]
  have hchernoff := measureReal_abs_sum_sub_ge_le_two_mul_exp
    (iIndepFun_collisionInd hp b hα0.le m) (s := Finset.univ)
    (fun q _ ↦ (measurable_collisionInd b m q).aemeasurable)
    (fun q _ ↦ Filter.Eventually.of_forall fun ω ↦ collisionInd_mem_Icc b m q ω) hε₀_pos.le
  have hexp_simp : ε₀ ^ 2 * μ / (2 + ε₀) =
      (m : ℝ) * ε ^ 2 / ((2 * (Gbar + ρ) + ε) / (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b))) := by
    dsimp only [ε₀]; rw [hμ_eq]
    have hden1 : 2 + ε / (Gbar + ρ) ≠ 0 := by positivity
    have hden2 : hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) ≠ 0 := by positivity
    field_simp [hGbar_rho_pos.ne', hden1, hden2]
  have hconst_le := hashRR_complexity_bound hb hα0 hα1 hGbar_le hε_le h2b_le
  have hexp_ge_log : Real.log (2 / δ) ≤ ε₀ ^ 2 * μ / (2 + ε₀) := by
    rw [hexp_simp]
    calc Real.log (2 / δ)
        = (24 * (2 : ℝ) ^ (4 * b) * M * Real.log (2 / δ) / (α ^ 4 * ε ^ 2)) * ε ^ 2 /
            (24 * (2 : ℝ) ^ (4 * b) * M / α ^ 4) := by
          field_simp [hM_pos.ne', hα0.ne', hε0.ne']
      _ ≤ (m : ℝ) * ε ^ 2 / (24 * (2 : ℝ) ^ (4 * b) * M / α ^ 4) := by gcongr
      _ ≤ (m : ℝ) * ε ^ 2 /
            ((2 * (Gbar + ρ) + ε) / (hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b))) := by gcongr
  have hfail_le : P.real {ω | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|} ≤ δ := by
    rw [hevent_eq]; refine hchernoff.trans ?_
    have hexp_le : Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀)) ≤ δ / 2 := by
      calc Real.exp (-(ε₀ ^ 2 * μ) / (2 + ε₀))
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr
              (by linarith [show -(ε₀ ^ 2 * μ) / (2 + ε₀) = -(ε₀ ^ 2 * μ / (2 + ε₀)) by ring])
        _ = (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / 2 := by rw [inv_div]
    linarith
  have hmeas_fail : MeasurableSet
      {ω : Fin m → PairSample X b | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|} := by
    have hmeas : Measurable (fun ω : Fin m → PairSample X b ↦
        |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|) := by
      refine continuous_abs.measurable.comp ((Measurable.const_sub ?_ _).sub_const _)
      refine ((Measurable.const_mul (Measurable.div_const ?_ _) _).sub_const _).div_const _
      exact Finset.measurable_sum Finset.univ fun q _ ↦ measurable_collisionInd b m q
    exact hmeas measurableSet_Ici
  have hprob_compl : P.real {ω | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|}ᶜ =
      1 - P.real {ω | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|} := by
    rw [measureReal_compl hmeas_fail, probReal_univ]
  calc 1 - δ ≤ 1 - P.real {ω | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|} := by
        linarith
    _ = P.real {ω | ε ≤ |giniEst b α (collisionFreq ω) - finiteGiniEntropy p|}ᶜ := hprob_compl.symm
    _ ≤ P.real {ω | |giniEst b α (collisionFreq ω) - finiteGiniEntropy p| ≤ ε} :=
        measureReal_mono fun ω hω ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω.le

/-- **Logarithmic perturbation bound**: for all $u \in \mathbb{R}$ with $|u| \le 1/2$,
$|\log(1 + u)| \le 2|u|$. -/
theorem abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu_lo : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 / 2 := (abs_le.mp hu).2
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hupper : Real.log (1 + u) ≤ 2 * |u| := by
    linarith [Real.log_le_sub_one_of_pos h1u_pos, le_abs_self u, abs_nonneg u]
  have hlower : -Real.log (1 + u) ≤ 2 * |u| := by
    have hlog_inv : -Real.log (1 + u) ≤ (1 + u)⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [show (1 + u)⁻¹ - 1 = (-u) / (1 + u) by field_simp [h1u_pos.ne']; ring] at hlog_inv
    rcases le_total 0 u with hu0 | hu0
    · linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : -u ≤ 0) h1u_pos.le, abs_nonneg u]
    · rw [← abs_of_nonpos hu0] at hlog_inv
      have hdiv_le : |u| / (1 + u) ≤ |u| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) h1u_ge
      linarith [show |u| / (1 / 2 : ℝ) = 2 * |u| by ring]
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Deterministic error transfer on the Gini concentration event: if $1 / k \le 1 - G(p)$,
$0 < \epsilon < 1$, $k \ge 1$, and $|\hat{G} - G(p)| \le \frac{\epsilon}{2k}$, then
$1 - \hat{G} \ge \frac{1}{2k} > 0$, $\hat{C} = -\log(1 - \hat{G})$ for any floor
$\eta_0 \le \frac{1}{2k}$, and $|\hat{C} - C(p)| \le \epsilon$. -/
theorem collisionEst_error_le_of_giniEst_error_le
    {X : Type*} [Fintype X] {p : X → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hGbar_lb : 1 / (k : ℝ) ≤ 1 - finiteGiniEntropy p)
    {b : ℕ} {α ε cbar : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hG : |giniEst b α cbar - finiteGiniEntropy p| ≤ ε / (2 * (k : ℝ))) :
    1 / (2 * (k : ℝ)) ≤ 1 - giniEst b α cbar ∧
      |-Real.log (1 - giniEst b α cbar) - finiteCollisionEntropy p| ≤ ε ∧
      ∀ {η₀ : ℝ}, η₀ ≤ 1 / (2 * (k : ℝ)) →
        collisionEst b α η₀ cbar = -Real.log (1 - giniEst b α cbar) ∧
        |collisionEst b α η₀ cbar - finiteCollisionEntropy p| ≤ ε := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Gbar : ℝ := 1 - finiteGiniEntropy p
  have hGbar_pos : 0 < Gbar := lt_of_lt_of_le (by positivity) hGbar_lb
  have hGbar_ne : 1 - finiteGiniEntropy p ≠ 0 := hGbar_pos.ne'
  let u : ℝ := (finiteGiniEntropy p - giniEst b α cbar) / Gbar
  have h1u_eq : 1 + u = (1 - giniEst b α cbar) / Gbar := by
    dsimp only [u, Gbar]; field_simp [hGbar_ne]; ring
  have habs_u_le : |u| ≤ ε / 2 := by
    rw [show u = -(giniEst b α cbar - finiteGiniEntropy p) / Gbar by dsimp only [u]; ring,
      abs_div, abs_neg, abs_of_pos hGbar_pos]
    have hinv_le : Gbar⁻¹ ≤ k := by
      rw [inv_le_iff_one_le_mul₀ hGbar_pos]
      have hmul := mul_le_mul_of_nonneg_left hGbar_lb hk_pos.le
      rw [mul_one_div_cancel hk_pos.ne'] at hmul; exact hmul
    calc |giniEst b α cbar - finiteGiniEntropy p| / Gbar
        = |giniEst b α cbar - finiteGiniEntropy p| * Gbar⁻¹ := div_eq_mul_inv _ _
      _ ≤ (ε / (2 * (k : ℝ))) * (k : ℝ) :=
          mul_le_mul hG hinv_le (inv_nonneg.mpr hGbar_pos.le) (by positivity)
      _ = ε / 2 := by field_simp [hk_pos.ne']
  have habs_u_half : |u| ≤ 1 / 2 := habs_u_le.trans (by linarith)
  have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp habs_u_half).1
  have h1_sub_ge : 1 / (2 * (k : ℝ)) ≤ 1 - giniEst b α cbar := by
    rw [show 1 - giniEst b α cbar = Gbar * (1 + u) by
      rw [h1u_eq]; dsimp only [Gbar]; field_simp [hGbar_ne]]
    calc 1 / (2 * (k : ℝ)) = (1 / (k : ℝ)) * (1 / 2) := by ring
      _ ≤ Gbar * (1 + u) := mul_le_mul hGbar_lb (by linarith) (by norm_num) hGbar_pos.le
  have h1_sub_pos : 0 < 1 - giniEst b α cbar := lt_of_lt_of_le (by positivity) h1_sub_ge
  have hlog_err : |-Real.log (1 - giniEst b α cbar) - finiteCollisionEntropy p| ≤ ε := by
    rw [finiteCollisionEntropy_eq_neg_log_one_sub_finiteGiniEntropy]
    have hlog_eq : -Real.log (1 - giniEst b α cbar) - -Real.log Gbar = -Real.log (1 + u) := by
      rw [h1u_eq, Real.log_div h1_sub_pos.ne' hGbar_pos.ne']; ring
    change |-Real.log (1 - giniEst b α cbar) - -Real.log Gbar| ≤ ε
    rw [hlog_eq, abs_neg]
    exact (abs_log_one_add_le_two_mul habs_u_half).trans (by linarith)
  refine ⟨h1_sub_ge, hlog_err, fun {η₀} hη₀ ↦ ?_⟩
  have hc_eq : collisionEst b α η₀ cbar = -Real.log (1 - giniEst b α cbar) := by
    rw [collisionEst_def, max_eq_left (hη₀.trans h1_sub_ge)]
  exact ⟨hc_eq, hc_eq ▸ hlog_err⟩

/-- **Collision entropy sample complexity**: for any finite probability distribution $p$ on $X$
whose active support $\{x \mid p(x) \ne 0\}$ has cardinality at most $k \ge 1$, $b \ge 1$ hash bits,
and $\alpha, \epsilon, \delta \in (0, 1)$, if
$m \ge \left\lceil \frac{96 \cdot 2^{4b} k^2 \log(2 / \delta)}{\alpha^4 \epsilon^2} \right\rceil$,
then with probability at least $1 - \delta$, $1 - \hat{G} \ge \frac{1}{2k} > 0$ and
$|\hat{C} - C(p)| \le \epsilon$. -/
theorem collision_estimation_sample_complexity
    {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ} (hp : IsProbDist p)
    {k : ℕ} (hk : 1 ≤ k) (hsupp : (Finset.univ.filter fun x ↦ p x ≠ 0).card ≤ k)
    {b : ℕ} (hb : 1 ≤ b) {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ}
    (hm : Nat.ceil (96 * (2 : ℝ) ^ (4 * b) * (k : ℝ) ^ 2 *
      Real.log (2 / δ) / (α ^ 4 * ε ^ 2)) ≤ m) :
    1 - δ ≤ (pairSampleSpace hp b hα0.le m).real
      {ω | 1 / (2 * (k : ℝ)) ≤ 1 - giniEst b α (collisionFreq ω) ∧
        |collisionEst b α (1 / (2 * (k : ℝ))) (collisionFreq ω) -
          finiteCollisionEntropy p| ≤ ε} := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  let ε' : ℝ := ε / (2 * (k : ℝ))
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hmax_le : max (max (1 - finiteGiniEntropy p) ((2 : ℝ)⁻¹ ^ b)) ε' ≤ 1 :=
    max_le (max_le (one_sub_finiteGiniEntropy_le_one hp)
      (pow_le_one₀ (by positivity) (by norm_num))) hε'1.le
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hm' : Nat.ceil (24 * (2 : ℝ) ^ (4 * b) *
      max (max (1 - finiteGiniEntropy p) ((2 : ℝ)⁻¹ ^ b)) ε' *
      Real.log (2 / δ) / (α ^ 4 * ε' ^ 2)) ≤ m := by
    refine le_trans (Nat.ceil_mono ?_) hm
    rw [← show 24 * (2 : ℝ) ^ (4 * b) * 1 * Real.log (2 / δ) / (α ^ 4 * ε' ^ 2) =
      96 * (2 : ℝ) ^ (4 * b) * (k : ℝ) ^ 2 * Real.log (2 / δ) / (α ^ 4 * ε ^ 2) by
      dsimp only [ε']; field_simp [hk_pos.ne', hε0.ne']; ring]
    gcongr
  have hgini := gini_estimation_sample_complexity hp hb hα0 hα1 hε'0 hδ0 hδ1 hm'
  have hGbar_lb := one_sub_finiteGiniEntropy_ge_inv_card_support hp hsupp hk
  refine hgini.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨h1, _, h3⟩ := collisionEst_error_le_of_giniEst_error_le hk hGbar_lb hε0 hε1 hω
  exact ⟨h1, (h3 le_rfl).2⟩

/-- **Collision entropy sample complexity in terms of ambient cardinality $|X|$**: if $|X| = k$,
$b \ge 1$, $\alpha, \epsilon, \delta \in (0, 1)$, and
$m \ge \left\lceil \frac{96 \cdot 2^{4b} k^2 \log(2 / \delta)}{\alpha^4 \epsilon^2} \right\rceil$,
then with probability at least $1 - \delta$, $1 - \hat{G} \ge \frac{1}{2k} > 0$,
$\hat{C} = -\log(1 - \hat{G})$, and $|\hat{C} - C(p)| \le \epsilon$. -/
theorem collision_estimation_sample_complexity_of_card
    {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ} (hp : IsProbDist p)
    {k : ℕ} (hcard : Fintype.card X = k)
    {b : ℕ} (hb : 1 ≤ b) {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {m : ℕ}
    (hm : Nat.ceil (96 * (2 : ℝ) ^ (4 * b) * (k : ℝ) ^ 2 *
      Real.log (2 / δ) / (α ^ 4 * ε ^ 2)) ≤ m) :
    1 - δ ≤ (pairSampleSpace hp b hα0.le m).real
      {ω | 1 / (2 * (k : ℝ)) ≤ 1 - giniEst b α (collisionFreq ω) ∧
        |-Real.log (1 - giniEst b α (collisionFreq ω)) - finiteCollisionEntropy p| ≤ ε} := by
  have hk : 1 ≤ k := hcard ▸ (@Fintype.card_pos X _ hp.nonempty)
  have hsupp : (Finset.univ.filter fun x ↦ p x ≠ 0).card ≤ k :=
    (Finset.card_filter_le Finset.univ _).trans_eq hcard
  refine (collision_estimation_sample_complexity hp hk hsupp hb hα0 hα1 hε0 hε1 hδ0 hδ1 hm).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [collisionEst_def, max_eq_left hω.1] at hω; exact hω

end SampleComplexity

/-! ### 5. Counterexamples for Estimator Bias and Logarithmic Bound -/

section Counterexamples

/-- Uniform probability distribution on `Fin 4`. -/
def unifFin4 : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)

/-- Validity of `unifFin4` as a probability distribution on `Fin 4`. -/
lemma isProbDist_unifFin4 : IsProbDist unifFin4 :=
  isProbDist_iff.mpr ⟨fun _ ↦ by simp [unifFin4], by simp [unifFin4]⟩

private lemma finiteGiniEntropy_unifFin4 : finiteGiniEntropy unifFin4 = 3 / 4 := by
  rw [finiteGiniEntropy_eq_one_sub_sum_sq]; simp [unifFin4]; norm_num

private lemma collisionInd_integrable
    {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ} (hp : IsProbDist p)
    (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (q : Fin m) :
    Integrable (collisionInd b m q) (pairSampleSpace hp b hα m) :=
  Integrable.of_mem_Icc 0 1 (measurable_collisionInd b m q).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ collisionInd_mem_Icc b m q ω)

private lemma hasLaw_collisionCount_binomial
    {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ} (hp : IsProbDist p)
    (b : ℕ) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    let pc : ℝ := hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * (1 - finiteGiniEntropy p) +
      1 / (2 : ℝ) ^ b
    have hpc0 : 0 ≤ pc := by
      have := hashRRParam_nonneg b hα; have := one_sub_finiteGiniEntropy_nonneg p
      have : 0 ≤ 1 - 1 / (2 : ℝ) ^ b := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      positivity
    have hpc1 : pc ≤ 1 := by
      have hlam0 := hashRRParam_nonneg b hα; have hG0 := one_sub_finiteGiniEntropy_nonneg p
      have h1b : 0 ≤ 1 - 1 / (2 : ℝ) ^ b := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hprod : hashRRParam b α ^ 2 * (1 - 1 / (2 : ℝ) ^ b) * (1 - finiteGiniEntropy p) ≤
          1 * (1 - 1 / (2 : ℝ) ^ b) * 1 := by
        gcongr
        · exact pow_le_one₀ hlam0 (hashRRParam_lt_one b hα).le
        · exact one_sub_finiteGiniEntropy_le_one hp
      linarith
    HasLaw (fun ω : Fin m → PairSample X b ↦
      ∑ q : Fin m, if (ω q).vhat₁ = (ω q).vhat₂ then (1 : ℕ) else 0)
      Bin(m, ⟨pc, ⟨hpc0, hpc1⟩⟩) (pairSampleSpace hp b hα m) := by
  intro pc hpc0 hpc1
  let P := pairSampleSpace hp b hα m
  let q_ui : unitInterval := ⟨pc, ⟨hpc0, hpc1⟩⟩
  let Y : Fin m → (Fin m → PairSample X b) → ℕ :=
    fun q ω ↦ if (ω q).vhat₁ = (ω q).vhat₂ then 1 else 0
  have hY_indep : iIndepFun Y P :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ (pairPMF hp b hα).toMeasure) fun _ ↦
      aemeasurable_id).comp (fun _ s ↦ if s.vhat₁ = s.vhat₂ then (1 : ℕ) else 0)
      fun _ _ _ ↦ trivial
  have hY_law : ∀ q : Fin m, HasLaw (Y q) Ber((1 : ℕ), 0, q_ui) P := by
    intro q
    have hmeas_Y : Measurable (Y q) :=
      (by intro _ _; trivial : Measurable (fun s : PairSample X b ↦
        if s.vhat₁ = s.vhat₂ then (1 : ℕ) else 0)).comp (measurable_pi_apply q)
    refine ⟨hmeas_Y.aemeasurable, Measure.ext_iff_singleton.mpr fun n ↦ ?_⟩
    rw [Measure.map_apply hmeas_Y (measurableSet_singleton n)]
    have hind_int : (∫ ω, collisionInd b m q ω ∂P) = P.real {ω | Y q ω = 1} := by
      have hcongr : ∀ ω : Fin m → PairSample X b,
          collisionInd b m q ω = (Y q ⁻¹' {1}).indicator 1 ω := fun ω ↦ by
        by_cases h : (ω q).vhat₁ = (ω q).vhat₂ <;> simp [collisionInd_def, Y, h]
      simp_rw [hcongr]
      rw [integral_indicator_one (hmeas_Y (measurableSet_singleton 1)), measureReal_def]; rfl
    have hp1 : P {ω | Y q ω = 1} = ENNReal.ofReal pc := by
      have h1 : P.real {ω | Y q ω = 1} = pc :=
        hind_int.symm.trans (expected_collision_indicator_eq hp b hα m q)
      rw [← h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hadd := measure_union (μ := P)
        (Set.disjoint_left.mpr fun ω h0 h1 ↦ by
          simp only [Set.mem_ofPred_eq] at h0 h1; omega :
          Disjoint {ω : Fin m → PairSample X b | Y q ω = 0}
            {ω : Fin m → PairSample X b | Y q ω = 1})
        (hmeas_Y (measurableSet_singleton 1))
      rw [show {ω : Fin m → PairSample X b | Y q ω = 0} ∪
          {ω : Fin m → PairSample X b | Y q ω = 1} = Set.univ from by
          ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          dsimp [Y]; split_ifs <;> omega,
        measure_univ, hp1] at hadd
      rw [show Y q ⁻¹' {0} = {ω | Y q ω = 0} from rfl,
        ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd.symm,
        bernoulliMeasure_apply_of_notMem_of_mem q_ui (measurableSet_singleton 0) (by decide) rfl,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hpc0, ENNReal.ofReal_eq_coe_nnreal]; rfl
    · rcases eq_or_ne n 1 with rfl | hn1
      · rw [show Y q ⁻¹' {1} = {ω | Y q ω = 1} from rfl, hp1,
          bernoulliMeasure_apply_of_mem_of_notMem q_ui (measurableSet_singleton 1) rfl (by decide),
          ENNReal.ofReal_eq_coe_nnreal hpc0]; rfl
      · have hemp : Y q ⁻¹' {n} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]; dsimp [Y]; split_ifs <;> omega
        rw [hemp, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem q_ui
          (measurableSet_singleton n) (fun h ↦ hn1 h.symm) (fun h ↦ hn0 h.symm)]
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hY_indep hY_law
  rw [Fintype.card_fin] at hsum_law; exact hsum_law

/-- **Counterexample to un-subtracted Gini estimator formula**: on the uniform distribution on
`Fin 4` ($G(p) = 3/4, \bar{G}(p) = 1/4$) with $b = 1, \alpha = 1/2$, the un-subtracted formula
$\hat{G}_{\mathrm{raw}} = \frac{2^b \bar{c} - 1}{\lambda^2 (2^b - 1)}$ satisfies
$\mathbb{E}[\hat{G}_{\mathrm{raw}}] = 1/4$ (bias $1/2 > 1/4$) for every $m \ge 1$, and fails to lie
within $1/4$ of $G(p)$ with probability $> 3/4$ (at $m = 100$ and for all $m \ge 600000$). -/
theorem raw_gini_estimator_bias_counterexample :
    finiteGiniEntropy unifFin4 = 3 / 4 ∧
      (∀ (m : ℕ) (hα : (0 : ℝ) < 1 / 2), 1 ≤ m →
        (∫ ω, giniEstRaw 1 (1 / 2) (collisionFreq ω)
          ∂(pairSampleSpace isProbDist_unifFin4 1 hα.le m)) = 1 / 4 ∧
        1 / 4 < |(∫ ω, giniEstRaw 1 (1 / 2) (collisionFreq ω)
          ∂(pairSampleSpace isProbDist_unifFin4 1 hα.le m)) - finiteGiniEntropy unifFin4|) ∧
      (∀ hα : (0 : ℝ) < 1 / 2,
        (pairSampleSpace isProbDist_unifFin4 1 hα.le 100).real
          {ω | |giniEstRaw 1 (1 / 2) (collisionFreq ω) - finiteGiniEntropy unifFin4| ≤ 1 / 4} <
            1 / 4) ∧
      (∀ (m : ℕ) (hα : (0 : ℝ) < 1 / 2), 600000 ≤ m →
        (pairSampleSpace isProbDist_unifFin4 1 hα.le m).real
          {ω | |giniEstRaw 1 (1 / 2) (collisionFreq ω) - finiteGiniEntropy unifFin4| ≤ 1 / 4} <
            1 / 4) := by
  refine ⟨finiteGiniEntropy_unifFin4, ?_, ?_, ?_⟩
  · intro m hα hm
    have hlam_pos : 0 < hashRRParam 1 (1 / 2) := hashRRParam_pos 1 hα
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let P := pairSampleSpace isProbDist_unifFin4 1 hα.le m
    have hint_sum : Integrable (fun ω : Fin m → PairSample (Fin 4) 1 ↦
        ∑ q : Fin m, collisionInd 1 m q ω) P :=
      integrable_finsetSum Finset.univ fun q _ ↦
        collisionInd_integrable isProbDist_unifFin4 1 hα.le m q
    have hexp_q : ∀ q : Fin m,
        (∫ ω, collisionInd 1 m q ω ∂P) = hashRRParam 1 (1 / 2) ^ 2 / 8 + 1 / 2 := fun q ↦ by
      rw [expected_collision_indicator_eq isProbDist_unifFin4 1 hα.le m q,
        finiteGiniEntropy_unifFin4]; ring
    have hsum_eq : (∫ ω, ∑ q : Fin m, collisionInd 1 m q ω ∂P) =
        (m : ℝ) * (hashRRParam 1 (1 / 2) ^ 2 / 8 + 1 / 2) := by
      rw [integral_finsetSum Finset.univ fun q _ ↦
        collisionInd_integrable isProbDist_unifFin4 1 hα.le m q,
        Finset.sum_congr rfl fun q _ ↦ hexp_q q,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hraw_eq : ∀ ω : Fin m → PairSample (Fin 4) 1,
        giniEstRaw 1 (1 / 2) (collisionFreq ω) =
          (2 / ((m : ℝ) * hashRRParam 1 (1 / 2) ^ 2)) * (∑ q : Fin m, collisionInd 1 m q ω) -
            1 / hashRRParam 1 (1 / 2) ^ 2 := fun ω ↦ by
      rw [giniEstRaw_def, collisionFreq_def, show (2 : ℝ) ^ 1 = 2 by norm_num]
      field_simp [hm_pos.ne', hlam_pos.ne']; ring
    simp_rw [hraw_eq]
    rw [integral_sub (hint_sum.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hsum_eq,
      show (2 / ((m : ℝ) * hashRRParam 1 (1 / 2) ^ 2)) *
          ((m : ℝ) * (hashRRParam 1 (1 / 2) ^ 2 / 8 + 1 / 2)) -
        1 / hashRRParam 1 (1 / 2) ^ 2 = 1 / 4 by field_simp [hm_pos.ne', hlam_pos.ne']; ring,
      finiteGiniEntropy_unifFin4]
    norm_num
  · intro hα
    have hlam_pos : 0 < hashRRParam 1 (1 / 2) := hashRRParam_pos 1 hα
    have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ), show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num]
    have h12_lb : (25 / 16 : ℝ) ≤ Real.exp (1 / 2) := by
      calc (25 / 16 : ℝ) = (5 / 4) ^ 2 := by norm_num
        _ ≤ Real.exp (1 / 4) ^ 2 := pow_le_pow_left₀ (by norm_num) h14 2
        _ = Real.exp (1 / 2) := by rw [← Real.exp_nat_mul]; norm_num
    have h12_ub : Real.exp (1 / 2) < 16488 / 10000 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    have hlam_gt : 1 / 5 < hashRRParam 1 (1 / 2) := by
      rw [hashRRParam_def, show (2 : ℝ) ^ 1 = 2 by norm_num, lt_div_iff₀ (by linarith)]; linarith
    have hlam_ub : hashRRParam 1 (1 / 2) < 6488 / 26488 := by
      rw [hashRRParam_def, show (2 : ℝ) ^ 1 = 2 by norm_num, div_lt_iff₀ (by linarith)]; linarith
    let S : (Fin 100 → PairSample (Fin 4) 1) → ℕ :=
      fun ω ↦ ∑ q : Fin 100, if (ω q).vhat₁ = (ω q).vhat₂ then 1 else 0
    have hsub :
        {ω | |giniEstRaw 1 (1 / 2) (collisionFreq ω) - finiteGiniEntropy unifFin4| ≤ 1 / 4} ⊆
          {ω | S ω = 52} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; rw [finiteGiniEntropy_unifFin4] at hω
      have hlo : 1 / 2 ≤ giniEstRaw 1 (1 / 2) (collisionFreq ω) :=
        (abs_le.mp hω).1 |> fun h ↦ by linarith
      have hhi : giniEstRaw 1 (1 / 2) (collisionFreq ω) ≤ 1 :=
        (abs_le.mp hω).2 |> fun h ↦ by linarith
      have hScast : (S ω : ℝ) = ∑ q : Fin 100, collisionInd 1 100 q ω := by
        dsimp only [S]; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [collisionInd_def]; split_ifs <;> [exact Nat.cast_one; exact Nat.cast_zero]
      have hG_eq : giniEstRaw 1 (1 / 2) (collisionFreq ω) =
          ((S ω : ℝ) / 50 - 1) / hashRRParam 1 (1 / 2) ^ 2 := by
        rw [giniEstRaw_def, collisionFreq_def, ← hScast, show (2 : ℝ) ^ 1 = 2 by norm_num,
          show ((100 : ℕ) : ℝ) = 100 by norm_num]; ring
      rw [hG_eq, le_div_iff₀ (sq_pos_of_pos hlam_pos)] at hlo
      rw [hG_eq, div_le_iff₀ (sq_pos_of_pos hlam_pos)] at hhi
      have hlam_sq_gt : 1 / 25 < hashRRParam 1 (1 / 2) ^ 2 := by nlinarith
      have hlam_sq_lt : hashRRParam 1 (1 / 2) ^ 2 < (6488 / 26488) ^ 2 := by nlinarith
      have h1 : 51 < S ω := Nat.cast_lt.mp (by linarith : (51 : ℝ) < (S ω : ℝ))
      have h2 : S ω < 53 := Nat.cast_lt.mp (by linarith : (S ω : ℝ) < 53)
      omega
    have hlaw := hasLaw_collisionCount_binomial isProbDist_unifFin4 1 hα.le 100
    let pc : ℝ := hashRRParam 1 (1 / 2) ^ 2 * (1 - 1 / (2 : ℝ) ^ 1) *
      (1 - finiteGiniEntropy unifFin4) + 1 / (2 : ℝ) ^ 1
    have hpc_eq : pc = hashRRParam 1 (1 / 2) ^ 2 / 8 + 1 / 2 := by
      dsimp only [pc]; rw [finiteGiniEntropy_unifFin4]; ring
    have hpc_nn : 0 ≤ pc := by rw [hpc_eq]; positivity
    have hpc_ub : pc ≤ 51 / 100 := by rw [hpc_eq]; nlinarith
    have h1pc_nn : 0 ≤ 1 - pc := by linarith
    have h1pc_ub : 1 - pc ≤ 1 / 2 := by rw [hpc_eq]; nlinarith
    have hmeas52 : (pairSampleSpace isProbDist_unifFin4 1 hα.le 100).real {ω | S ω = 52} =
        (Nat.choose 100 52 : ℝ) * pc ^ 52 * (1 - pc) ^ (100 - 52) := by
      have h := hlaw.measureReal_eq (p := fun k : ℕ ↦ k = 52) (measurableSet_singleton 52)
      change (pairSampleSpace isProbDist_unifFin4 1 hα.le 100).real {ω | S ω = 52} =
        Bin(100, _).real {52} at h
      rw [h]; exact binomial_real_singleton 100 52 _
    have hnum_lt : (Nat.choose 100 52 : ℝ) * (51 / 100 : ℝ) ^ 52 * (1 / 2 : ℝ) ^ 48 < 1 / 4 := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]; norm_num
    calc (pairSampleSpace isProbDist_unifFin4 1 hα.le 100).real
          {ω | |giniEstRaw 1 (1 / 2) (collisionFreq ω) - finiteGiniEntropy unifFin4| ≤ 1 / 4}
        ≤ (pairSampleSpace isProbDist_unifFin4 1 hα.le 100).real {ω | S ω = 52} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = (Nat.choose 100 52 : ℝ) * pc ^ 52 * (1 - pc) ^ 48 := hmeas52
      _ ≤ (Nat.choose 100 52 : ℝ) * (51 / 100 : ℝ) ^ 52 * (1 / 2 : ℝ) ^ 48 := by gcongr
      _ < 1 / 4 := hnum_lt
  · intro m hα hm
    have hlam_pos : 0 < hashRRParam 1 (1 / 2) := hashRRParam_pos 1 hα
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h12_lb : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h12_ub : Real.exp (1 / 2) ≤ 2 := by
      have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg; linarith
    have hlam_ge : 1 / 6 ≤ hashRRParam 1 (1 / 2) := by
      rw [hashRRParam_def, show (2 : ℝ) ^ 1 = 2 by norm_num, le_div_iff₀ (by linarith)]; linarith
    let lam : ℝ := hashRRParam 1 (1 / 2)
    let δ₀ : ℝ := lam ^ 2 / (4 + lam ^ 2)
    have hδ₀_pos : 0 < δ₀ := by positivity
    let P := pairSampleSpace isProbDist_unifFin4 1 hα.le m
    let μ : ℝ := ∑ q : Fin m, P[collisionInd 1 m q]
    have hexp_q : ∀ q : Fin m, P[collisionInd 1 m q] = lam ^ 2 / 8 + 1 / 2 := fun q ↦ by
      rw [expected_collision_indicator_eq isProbDist_unifFin4 1 hα.le m q,
        finiteGiniEntropy_unifFin4]; dsimp only [lam]; ring
    have hμ_eq : μ = (m : ℝ) * (lam ^ 2 / 8 + 1 / 2) := by
      dsimp only [μ]
      rw [Finset.sum_congr rfl fun q _ ↦ hexp_q q, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hsub : {ω : Fin m → PairSample (Fin 4) 1 |
          |giniEstRaw 1 (1 / 2) (collisionFreq ω) - finiteGiniEntropy unifFin4| ≤ 1 / 4} ⊆
        {ω : Fin m → PairSample (Fin 4) 1 |
          (1 + δ₀) * μ ≤ ∑ q : Fin m, collisionInd 1 m q ω} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; rw [finiteGiniEntropy_unifFin4] at hω
      have hlo : 1 / 2 ≤ giniEstRaw 1 (1 / 2) (collisionFreq ω) :=
        (abs_le.mp hω).1 |> fun h ↦ by linarith
      rw [show giniEstRaw 1 (1 / 2) (collisionFreq ω) =
          (2 * ((∑ q : Fin m, collisionInd 1 m q ω) / (m : ℝ)) - 1) / lam ^ 2 by
          dsimp only [lam]; rw [giniEstRaw_def, collisionFreq_def,
            show (2 : ℝ) ^ 1 = 2 by norm_num]; ring,
        le_div_iff₀ (sq_pos_of_pos hlam_pos)] at hlo
      have hlo' : (1 / 2 * lam ^ 2 + 1) * (m : ℝ) ≤ 2 * ∑ q : Fin m, collisionInd 1 m q ω := by
        rw [← le_div_iff₀ hm_pos, mul_div_assoc]; dsimp only [lam]; linarith
      rw [show (1 + δ₀) * μ = (m : ℝ) * (1 / 2 + lam ^ 2 / 4) by
        rw [hμ_eq]; dsimp only [δ₀]; have hden : 4 + lam ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring]
      linarith
    have hchernoff :=
      (iIndepFun_collisionInd isProbDist_unifFin4 1 hα.le m).measureReal_sum_ge_one_add_mul_le_exp
        (s := Finset.univ) (fun q _ ↦ (measurable_collisionInd 1 m q).aemeasurable)
        (fun q _ ↦ Filter.Eventually.of_forall fun ω ↦ collisionInd_mem_Icc 1 m q ω) hδ₀_pos.le
    have hexp_ge3 : 3 ≤ μ * δ₀ ^ 2 / (2 + 2 * δ₀ / 3) := by
      have hμ_ge : (m : ℝ) / 2 ≤ μ := by rw [hμ_eq]; nlinarith [sq_nonneg lam]
      have hμ_nn : 0 ≤ μ := by linarith
      have hnum_nn : 0 ≤ μ * δ₀ ^ 2 := mul_nonneg hμ_nn (sq_nonneg δ₀)
      have hlam2_le : lam ^ 2 ≤ 1 := by
        have h1 : lam ≤ 1 := (hashRRParam_lt_one 1 hα.le).le
        nlinarith [hlam_pos]
      have hδ₀_ge : lam ^ 2 / 5 ≤ δ₀ := by
        dsimp only [δ₀]
        exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by linarith)
      have hden_le : 2 + 2 * δ₀ / 3 ≤ 3 := by
        have h1 : δ₀ ≤ 1 := by dsimp only [δ₀]; rw [div_le_one (by positivity)]; linarith
        nlinarith
      have hm_real : (600000 : ℝ) ≤ m := Nat.cast_le.mpr hm
      have hlam4 : (1 / 1296 : ℝ) ≤ lam ^ 4 :=
        (by norm_num : (1 / 1296 : ℝ) = (1 / 6) ^ 4).trans_le
          (pow_le_pow_left₀ (by norm_num) hlam_ge 4)
      calc (3 : ℝ) ≤ (m : ℝ) * lam ^ 4 / 150 := by nlinarith
        _ = ((m : ℝ) / 2) * (lam ^ 2 / 5) ^ 2 / 3 := by ring
        _ ≤ μ * δ₀ ^ 2 / (2 + 2 * δ₀ / 3) := by gcongr
    have hexp_lt : Real.exp (-μ * δ₀ ^ 2 / (2 + 2 * δ₀ / 3)) < 1 / 4 := by
      have h1 : Real.exp (-μ * δ₀ ^ 2 / (2 + 2 * δ₀ / 3)) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr (by
          rw [show -μ * δ₀ ^ 2 / (2 + 2 * δ₀ / 3) = -(μ * δ₀ ^ 2 / (2 + 2 * δ₀ / 3)) by ring]
          exact neg_le_neg hexp_ge3)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp3_inv : Real.exp (-3) ≤ 1 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]; linarith
      linarith
    exact (measureReal_mono hsub (measure_ne_top P _)).trans_lt (hchernoff.trans_lt hexp_lt)

/-- **Counterexample to Appendix logarithmic inequality**: at $G = 1/2$ and $\hat{G} = 3/4$,
$\left|\log\left(\frac{1 - \hat{G}}{1 - G}\right)\right| = \log 2 > \frac{1}{2} =
\frac{|\hat{G} - G|}{1 - G}$. -/
theorem log_ineq_neg_counterexample :
    let G : ℝ := 1 / 2
    let Ghat : ℝ := 3 / 4
    |Real.log ((1 - Ghat) / (1 - G))| = Real.log 2 ∧
      |Ghat - G| / (1 - G) = 1 / 2 ∧
      |Ghat - G| / (1 - G) < |Real.log ((1 - Ghat) / (1 - G))| := by
  intro G Ghat
  have h1 : |Real.log ((1 - Ghat) / (1 - G))| = Real.log 2 := by
    rw [show (1 - Ghat) / (1 - G) = 2⁻¹ by norm_num, Real.log_inv, abs_neg,
      abs_of_pos (Real.log_pos (by norm_num))]
  refine ⟨h1, by norm_num, ?_⟩; rw [h1]; linarith [Real.log_two_gt_d9]

end Counterexamples

/-! ### 6. Experimental Distributions -/

section ExperimentalDistributions

/-- Pairwise tree-structured binary distribution on $\mathrm{Bool} \times \mathrm{Bool}$ with
marginal probabilities $p_1, p_2$ and covariance parameter $r$:
$P(0, 0) = (1 - p_1)(1 - p_2) + r$, $P(1, 1) = p_1 p_2 + r$,
$P(0, 1) = (1 - p_1) p_2 - r$, $P(1, 0) = p_1 (1 - p_2) - r$. -/
def sectionSevenPairwiseTreeDist (p₁ p₂ r : ℝ) : Bool × Bool → ℝ
  | (false, false) => (1 - p₁) * (1 - p₂) + r
  | (true, true) => p₁ * p₂ + r
  | (false, true) => (1 - p₁) * p₂ - r
  | (true, false) => p₁ * (1 - p₂) - r

/-- Definitional unfolding of `sectionSevenPairwiseTreeDist`. -/
lemma sectionSevenPairwiseTreeDist_def (p₁ p₂ r : ℝ) :
    sectionSevenPairwiseTreeDist p₁ p₂ r = fun x : Bool × Bool ↦ match x with
      | (false, false) => (1 - p₁) * (1 - p₂) + r
      | (true, true) => p₁ * p₂ + r
      | (false, true) => (1 - p₁) * p₂ - r
      | (true, false) => p₁ * (1 - p₂) - r := rfl

/-- Total mass of `sectionSevenPairwiseTreeDist p₁ p₂ r` equals $1$ for all $p_1, p_2, r$. -/
@[simp, grind =]
lemma sum_sectionSevenPairwiseTreeDist (p₁ p₂ r : ℝ) :
    ∑ x : Bool × Bool, sectionSevenPairwiseTreeDist p₁ p₂ r x = 1 := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, sectionSevenPairwiseTreeDist]; ring

/-- Exact necessary and sufficient condition for `sectionSevenPairwiseTreeDist p₁ p₂ r` to be a
valid probability distribution on $\mathrm{Bool} \times \mathrm{Bool}$. -/
theorem isProbDist_sectionSevenPairwiseTreeDist_iff (p₁ p₂ r : ℝ) :
    IsProbDist (sectionSevenPairwiseTreeDist p₁ p₂ r) ↔
      max (-((1 - p₁) * (1 - p₂))) (-(p₁ * p₂)) ≤ r ∧
        r ≤ min ((1 - p₁) * p₂) (p₁ * (1 - p₂)) := by
  rw [isProbDist_iff, sum_sectionSevenPairwiseTreeDist]
  simp only [Prod.forall, Bool.forall_bool, sectionSevenPairwiseTreeDist, max_le_iff, le_min_iff,
    and_true]
  exact ⟨fun ⟨⟨hff, hft⟩, ⟨htf, htt⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- For $p_1, p_2 \in [0, 1]$ and $r = 0$ (independent product), `sectionSevenPairwiseTreeDist` is a
valid probability distribution. -/
lemma isProbDist_sectionSevenPairwiseTreeDist_zero {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (sectionSevenPairwiseTreeDist p₁ p₂ 0) := by
  rw [isProbDist_sectionSevenPairwiseTreeDist_iff]
  simp [mul_nonneg (by linarith [hp₁.2] : 0 ≤ 1 - p₁) (by linarith [hp₂.2] : 0 ≤ 1 - p₂),
    mul_nonneg hp₁.1 hp₂.1, mul_nonneg (by linarith [hp₁.2] : 0 ≤ 1 - p₁) hp₂.1,
    mul_nonneg hp₁.1 (by linarith [hp₂.2] : 0 ≤ 1 - p₂)]

/-- First coordinate marginal of `sectionSevenPairwiseTreeDist p₁ p₂ r` has parameter $p_1$. -/
lemma sectionSevenPairwiseTreeDist_fst_marginal (p₁ p₂ r : ℝ) (b : Bool) :
    ∑ y : Bool, sectionSevenPairwiseTreeDist p₁ p₂ r (b, y) = if b then p₁ else 1 - p₁ := by
  cases b <;> simp [sectionSevenPairwiseTreeDist] <;> ring

/-- Second coordinate marginal of `sectionSevenPairwiseTreeDist p₁ p₂ r` has parameter $p_2$. -/
lemma sectionSevenPairwiseTreeDist_snd_marginal (p₁ p₂ r : ℝ) (b : Bool) :
    ∑ x : Bool, sectionSevenPairwiseTreeDist p₁ p₂ r (x, b) = if b then p₂ else 1 - p₂ := by
  cases b <;> simp [sectionSevenPairwiseTreeDist] <;> ring

/-- Exact Gini entropy of `sectionSevenPairwiseTreeDist p₁ p₂ r`. -/
lemma finiteGiniEntropy_sectionSevenPairwiseTreeDist (p₁ p₂ r : ℝ) :
    finiteGiniEntropy (sectionSevenPairwiseTreeDist p₁ p₂ r) =
      1 - (((1 - p₁) * (1 - p₂) + r) ^ 2 + (p₁ * p₂ + r) ^ 2 +
        ((1 - p₁) * p₂ - r) ^ 2 + (p₁ * (1 - p₂) - r) ^ 2) := by
  rw [finiteGiniEntropy_eq_one_sub_sum_sq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sectionSevenPairwiseTreeDist]; ring

/-- Bernoulli probability mass function on `Bool` with parameter $q$. -/
def bernBool (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

private lemma bernBool_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    0 < bernBool q b := by cases b <;> simp [bernBool] <;> linarith

/-- Markov chain distribution on `Fin (d + 1) → Bool` built from marginal parameters
$p : \mathrm{Fin}(d + 1) \to \mathbb{R}$ and adjacent pairwise covariances
$r : \mathrm{Fin}\,d \to \mathbb{R}$ via `sectionSevenPairwiseTreeDist`. -/
def sectionSevenChainDist (d : ℕ) (p : Fin (d + 1) → ℝ) (r : Fin d → ℝ)
    (x : Fin (d + 1) → Bool) : ℝ :=
  bernBool (p 0) (x 0) *
    ∏ i : Fin d,
      sectionSevenPairwiseTreeDist (p i.castSucc) (p i.succ) (r i) (x i.castSucc, x i.succ) /
        bernBool (p i.castSucc) (x i.castSucc)

/-- Validity of `sectionSevenChainDist d p r` as a probability distribution on
`Fin (d + 1) → Bool` whenever every marginal lies in $(0, 1)$ and each adjacent pair is valid. -/
theorem isProbDist_sectionSevenChainDist (d : ℕ) (p : Fin (d + 1) → ℝ) (r : Fin d → ℝ)
    (hp : ∀ i : Fin (d + 1), 0 < p i ∧ p i < 1)
    (hr : ∀ i : Fin d, IsProbDist (sectionSevenPairwiseTreeDist (p i.castSucc) (p i.succ) (r i))) :
    IsProbDist (sectionSevenChainDist d p r) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ mul_nonneg (bernBool_pos (hp 0).1 (hp 0).2 (x 0)).le
    (Finset.prod_nonneg fun i _ ↦
      div_nonneg ((hr i).nonneg _) (bernBool_pos (hp i.castSucc).1 (hp i.castSucc).2 _).le), ?_⟩
  induction d with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b ↦ bernBool (p 0) b) (fun x ↦ by
      dsimp [sectionSevenChainDist]
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Equiv.funUnique_apply, Subsingleton.elim (default : Fin 1) 0])]
    simp [bernBool]
  | succ d ih =>
    let p' : Fin (d + 1) → ℝ := fun i ↦ p i.castSucc
    let r' : Fin d → ℝ := fun i ↦ r i.castSucc
    have hstep : ∀ (b : Bool) (y : Fin (d + 1) → Bool),
        sectionSevenChainDist (d + 1) p r (Fin.snoc y b) =
          sectionSevenChainDist d p' r' y *
            (sectionSevenPairwiseTreeDist (p (Fin.last d).castSucc) (p (Fin.last d).succ)
              (r (Fin.last d)) (y (Fin.last d), b) /
              bernBool (p (Fin.last d).castSucc) (y (Fin.last d))) := fun b y ↦ by
      dsimp only [sectionSevenChainDist, p', r']
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.castSucc_zero]; ring
    let hequiv : (Fin (d + 2) → Bool) ≃ Bool × (Fin (d + 1) → Bool) :=
      (Fin.snocEquiv (fun _ : Fin (d + 2) ↦ Bool)).symm
    rw [Fintype.sum_equiv hequiv _
      (fun by_ ↦ sectionSevenChainDist (d + 1) p r (Fin.snoc by_.2 by_.1))
      (fun x ↦ by simp [hequiv]), Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_div, sectionSevenPairwiseTreeDist_fst_marginal]
    have hdiv1 : ∀ y : Fin (d + 1) → Bool,
        (if y (Fin.last d) then p (Fin.last d).castSucc else 1 - p (Fin.last d).castSucc) /
          bernBool (p (Fin.last d).castSucc) (y (Fin.last d)) = 1 := fun y ↦
      div_self (bernBool_pos (hp (Fin.last d).castSucc).1 (hp (Fin.last d).castSucc).2
        (y (Fin.last d))).ne'
    simp_rw [hdiv1, mul_one]
    exact ih p' r' (fun i ↦ hp i.castSucc) (fun i ↦ hr i.castSucc)

private lemma sum_exp_mul_nat (c : ℝ) (hc : c < 0) (k : ℕ) :
    ∑ i : Fin k, Real.exp (c * (i : ℝ)) =
      (1 - Real.exp (c * (k : ℝ))) / (1 - Real.exp c) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Real.exp (c * (i : ℝ))) k]
  simp_rw [show ∀ i : ℕ, Real.exp (c * (i : ℝ)) = Real.exp c ^ i from
    fun i ↦ by rw [← Real.exp_nat_mul]; ring_nf]
  have hne : Real.exp c ≠ 1 := (Real.exp_lt_one_iff.mpr hc).ne
  rw [geom_sum_eq hne, ← Real.exp_nat_mul, mul_comm (k : ℝ) c]
  have h1ne : 1 - Real.exp c ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [sub_ne_zero.mpr hne, h1ne]; ring

/-- Partition function $Z_k = \sum_{i = 0}^{k - 1} e^{-i}$ of the discrete exponential
distribution on $\mathrm{Fin}\,k$. -/
def discreteExpZ (k : ℕ) : ℝ := ∑ i : Fin k, Real.exp (-(i : ℝ))

/-- Definitional unfolding of `discreteExpZ`. -/
lemma discreteExpZ_def (k : ℕ) :
    discreteExpZ k = ∑ i : Fin k, Real.exp (-(i : ℝ)) := rfl

/-- Geometric-series closed form $Z_k = \frac{1 - e^{-k}}{1 - e^{-1}}$ for `discreteExpZ k`. -/
lemma discreteExpZ_eq (k : ℕ) :
    discreteExpZ k = (1 - Real.exp (-(k : ℝ))) / (1 - Real.exp (-1)) := by
  rw [discreteExpZ_def]
  simpa only [neg_one_mul] using sum_exp_mul_nat (-1) (by norm_num) k

/-- Positivity of `discreteExpZ k` for $k \ge 1$. -/
lemma discreteExpZ_pos {k : ℕ} (hk : 1 ≤ k) : 0 < discreteExpZ k := by
  rw [discreteExpZ_eq]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))

/-- Discrete exponential distribution $p_i = \frac{e^{-i}}{\sum_{j < k} e^{-j}}$ on
$\mathrm{Fin}\,k$. -/
def discreteExpDist (k : ℕ) (i : Fin k) : ℝ := Real.exp (-(i : ℝ)) / discreteExpZ k

/-- Definitional unfolding of `discreteExpDist`. -/
lemma discreteExpDist_def (k : ℕ) (i : Fin k) :
    discreteExpDist k i = Real.exp (-(i : ℝ)) / discreteExpZ k := rfl

/-- Strict positivity of every coordinate of `discreteExpDist k` for $k \ge 1$. -/
lemma discreteExpDist_pos {k : ℕ} (hk : 1 ≤ k) (i : Fin k) : 0 < discreteExpDist k i :=
  div_pos (Real.exp_pos _) (discreteExpZ_pos hk)

/-- For every $k \ge 1$, `discreteExpDist k` is a valid probability distribution on
$\mathrm{Fin}\,k$. -/
theorem isProbDist_discreteExpDist {k : ℕ} (hk : 1 ≤ k) : IsProbDist (discreteExpDist k) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ (discreteExpDist_pos hk i).le, ?_⟩
  simp_rw [discreteExpDist_def, ← Finset.sum_div, ← discreteExpZ_def]
  exact div_self (discreteExpZ_pos hk).ne'

/-- Exact closed-form second frequency moment
$\sum_{i \in \mathrm{Fin}\,k} p_i^2 = \frac{(1 - e^{-1})(1 + e^{-k})}{(1 + e^{-1})(1 - e^{-k})}$
for `discreteExpDist k` ($k \ge 1$). -/
theorem sum_sq_discreteExpDist {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : Fin k, discreteExpDist k i ^ 2 =
      ((1 - Real.exp (-1)) * (1 + Real.exp (-(k : ℝ)))) /
        ((1 + Real.exp (-1)) * (1 - Real.exp (-(k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1_sub_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hk_sub_pos : 0 < 1 - Real.exp (-(k : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1_add_pos : 0 < 1 + Real.exp (-1) := by positivity
  simp_rw [discreteExpDist_def, div_pow, ← Finset.sum_div]
  have hnum : ∑ i : Fin k, Real.exp (-(i : ℝ)) ^ 2 =
      (1 - Real.exp (-2 * (k : ℝ))) / (1 - Real.exp (-2)) := by
    rw [show (fun i : Fin k ↦ Real.exp (-(i : ℝ)) ^ 2) = fun i : Fin k ↦ Real.exp (-2 * (i : ℝ))
      from funext fun i ↦ by rw [← Real.exp_nat_mul]; ring_nf]
    exact sum_exp_mul_nat (-2) (by norm_num) k
  rw [hnum, discreteExpZ_eq,
    show Real.exp (-2) = Real.exp (-1) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
    show Real.exp (-2 * (k : ℝ)) = Real.exp (-(k : ℝ)) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  have h12_ne : 1 - Real.exp (-1) ^ 2 ≠ 0 := by nlinarith
  field_simp [h1_sub_pos.ne', hk_sub_pos.ne', h1_add_pos.ne', h12_ne]; ring

/-- Exact closed-form Gini entropy of `discreteExpDist k` for $k \ge 1$. -/
theorem finiteGiniEntropy_discreteExpDist {k : ℕ} (hk : 1 ≤ k) :
    finiteGiniEntropy (discreteExpDist k) =
      1 - ((1 - Real.exp (-1)) * (1 + Real.exp (-(k : ℝ)))) /
        ((1 + Real.exp (-1)) * (1 - Real.exp (-(k : ℝ)))) := by
  rw [finiteGiniEntropy_eq_one_sub_sum_sq, sum_sq_discreteExpDist hk]

/-- Exact closed-form collision entropy of `discreteExpDist k` for $k \ge 1$. -/
theorem finiteCollisionEntropy_discreteExpDist {k : ℕ} (hk : 1 ≤ k) :
    finiteCollisionEntropy (discreteExpDist k) =
      -Real.log (((1 - Real.exp (-1)) * (1 + Real.exp (-(k : ℝ)))) /
        ((1 + Real.exp (-1)) * (1 - Real.exp (-(k : ℝ))))) := by
  rw [finiteCollisionEntropy_def, sum_sq_discreteExpDist hk]

/-- Benchmark instance: `discreteExpDist 1000` is a valid probability distribution on
$\mathrm{Fin}\,1000$. -/
theorem isProbDist_discreteExpDist_1000 : IsProbDist (discreteExpDist 1000) :=
  isProbDist_discreteExpDist (by norm_num)

end ExperimentalDistributions

end Papers.arxiv_2305_07751
