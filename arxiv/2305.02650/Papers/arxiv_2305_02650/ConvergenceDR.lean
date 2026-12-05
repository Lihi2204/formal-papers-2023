module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyi Chen, Shitong Wu, Wenhao Ye, Huihui
   Wu, Wenyi Zhang, Hao Wu, Bo Bai, "A Constrained BA Algorithm for Rate-Distortion and
   Distortion-Rate Functions", arXiv:2305.02650 (v1), https://arxiv.org/abs/2305.02650. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02650.BridgeAndLagrangian

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence Rate and Complexity Analysis of the Constrained BA Algorithm for Distortion-Rate

This module formalizes Section 3.2 and Theorems 2 and 4 of Chen et al. (`arXiv:2305.02650v1`):
the one-step Distortion-Rate (DR)
Lagrangian and Kullback-Leibler descent bounds, objective monotonicity along exact CBA DR
iterations, the $O(1/n)$ convergence rate to the Distortion-Rate function $D(R)$, the
$\varepsilon$-approximation guarantee under inexact root-finding tolerance $\delta$, and the
$O((MN \log N / \varepsilon)(1 + \log |\log \varepsilon|))$ arithmetic operation complexity bound.

## Main declarations

- `Papers.arxiv_2305_02650.dr_gibbs_one_step_identity`,
  `Papers.arxiv_2305_02650.dr_gibbs_one_step_le`: one-step algebraic identity and
  Kullback-Leibler descent inequality for the Gibbs-Boltzmann DR channel update.
- `Papers.arxiv_2305_02650.dr_objective_step_eq`,
  `Papers.arxiv_2305_02650.dr_objective_step_le`,
  `Papers.arxiv_2305_02650.dr_objective_monotone`,
  `Papers.arxiv_2305_02650.dr_objective_antitone_on`: monotonic descent of expected distortion
  $f_D(\mathbf{w}^{(n)})$ along exact CBA DR iterations.
- `Papers.arxiv_2305_02650.theorem2_dr_one_step`,
  `Papers.arxiv_2305_02650.theorem2_dr_convergence`,
  `Papers.arxiv_2305_02650.distortionRateFn_eq_of_isMin`,
  `Papers.arxiv_2305_02650.theorem2_dr_convergence_distortionRateFn`,
  `Papers.arxiv_2305_02650.theorem2_dr_convergence_infoTheory`,
  `Papers.arxiv_2305_02650.theorem2_dr_tendsto`: one-step KL telescoping bound, unconditional
  $O(1/n)$ convergence rate to $D(R)$ and `InformationTheory.distortionRateNat`, and asymptotic
  convergence (Theorem 2).
- `Papers.arxiv_2305_02650.theorem4_dr_inexact_weighted_one_step`,
  `Papers.arxiv_2305_02650.theorem4_dr_inexact_weighted_avg_bound`,
  `Papers.arxiv_2305_02650.theorem4_dr_inexact_best_bound`,
  `Papers.arxiv_2305_02650.theorem4_dr_inexact_bound`,
  `Papers.arxiv_2305_02650.theorem4_dr_eps_approx`,
  `Papers.arxiv_2305_02650.theorem4_dr_eps_approx_best`,
  `Papers.arxiv_2305_02650.theorem4_dr_eps_approx_infoTheory`,
  `Papers.arxiv_2305_02650.inexact_dr_step_diff_le`,
  `Papers.arxiv_2305_02650.theorem4_dr_eps_approx_final`,
  `Papers.arxiv_2305_02650.drCBAOperationCount`,
  `Papers.arxiv_2305_02650.theorem4_dr_arithmetic_complexity`,
  `Papers.arxiv_2305_02650.theorem4_dr_end_to_end`: $\lambda^{(k)}$-weighted KL telescoping
  without KL-monotonicity assumptions, unconditional best-iterate and final-iterate
  $\varepsilon$-approximation guarantees, and end-to-end arithmetic operation complexity (Theorem
  4).

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Section 3.2 (`\label{subsec_3_DR}`, lines 1156–1168 & 1255–1264):
  `dr_gibbs_one_step_identity`, `dr_gibbs_one_step_le`.
- Lines 1211–1225: `dr_objective_step_eq`, `dr_objective_step_le`, `dr_objective_monotone`,
  `dr_objective_antitone_on`.
- Theorem 2 (`\label{thm: 2}`, lines 783–793 & 1146–1228): `theorem2_dr_one_step`,
  `theorem2_dr_convergence`, `distortionRateFn_eq_of_isMin`,
  `theorem2_dr_convergence_distortionRateFn`, `theorem2_dr_convergence_infoTheory`,
  `theorem2_dr_tendsto`.
- Theorem 4 (`\label{thm: 4}`, lines 796–804 & 1242–1304):
  `theorem4_dr_inexact_weighted_one_step`, `theorem4_dr_inexact_weighted_avg_bound`,
  `theorem4_dr_inexact_best_bound`, `theorem4_dr_inexact_bound`, `theorem4_dr_eps_approx`,
  `theorem4_dr_eps_approx_best`, `theorem4_dr_eps_approx_infoTheory`, `inexact_dr_step_diff_le`,
  `theorem4_dr_eps_approx_final`, `drCBAOperationCount`, `theorem4_dr_arithmetic_complexity`,
  `theorem4_dr_end_to_end`.

## Formalization notes

In the proof of Theorem 4 (`csiam_main.tex`, lines 1273 and 1288):
1. At line 1273, replacing $(\lambda^{(k)})^{-1}$ by the uniform upper bound
   $C_\delta \ge (\lambda^{(k)})^{-1}$ inside
   $(\lambda^{(k)})^{-1}(D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k)}) -
   D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k+1)}))$ before summing would require
   $D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k+1)}) \le
   D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k)})$, which need not hold along arbitrary
   $\delta$-inexact trajectories. Multiplying by $\lambda^{(k)} > 0$ first so that
   $D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k)}) -
   D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k+1)})$ telescopes directly and then dividing by
   $\sum_{k=0}^{n-1} \lambda^{(k)} \ge n / C_\delta$ eliminates this KL-monotonicity requirement
   completely (`theorem4_dr_inexact_weighted_one_step`, `theorem4_dr_inexact_weighted_avg_bound`,
   `theorem4_dr_inexact_best_bound`, `theorem4_dr_eps_approx_best`).
2. At line 1288, bounding the final iterate $f_D(\mathbf{w}^{(n-1)}) - f_D(\mathbf{w}^*)$ by the
   average invokes objective monotonicity, which holds for exact updates ($\delta = 0$)
   (`dr_objective_monotone`) but need not hold along arbitrary $\delta$-inexact trajectories. Here
   `theorem4_dr_inexact_best_bound` and `theorem4_dr_eps_approx_best` establish the bound
   unconditionally for the best iterate among the first $n$ steps; `theorem4_dr_inexact_bound`
   and `theorem4_dr_eps_approx` prove it for the final iterate under objective descent along those
   $n$ steps; and `theorem4_dr_eps_approx_final` establishes an unconditional final-iterate
   $\varepsilon$-approximation guarantee under the tighter tolerance
   $\delta \le \varepsilon / (2(2n+1)C_\delta)$ via `inexact_dr_step_diff_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory InformationTheory Finset

namespace Papers.arxiv_2305_02650

section StepIdentitiesDR

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma discreteKLDiv_nonneg_of_pos {r₁ r₂ : Y → ℝ}
    (hr₁ : IsProbDist r₁) (hr₂ : IsProbDist r₂) (hr₂_pos : ∀ y : Y, 0 < r₂ y) :
    0 ≤ discreteKLDiv r₁ r₂ :=
  discreteKLDiv_nonneg hr₁.nonneg hr₂.nonneg hr₁.sum_eq_one hr₂.sum_eq_one
    fun y hy0 ↦ absurd hy0 (hr₂_pos y).ne'

private lemma discreteKLDiv_self_of_pos {r : Y → ℝ} (hr_pos : ∀ y : Y, 0 < r y) :
    discreteKLDiv r r = 0 := by
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [div_self (hr_pos y).ne', Real.log_one, mul_zero]

private lemma rdObjective_r_step_eq {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hr_pos : ∀ y : Y, 0 < r y) :
    rdObjective p w r - rdObjective p w (marginalOutput p w) =
      discreteKLDiv (marginalOutput p w) r := by
  rw [rdObjective_def, rdObjective_def, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hrow :
      (∑ x : X, (w x y * p x * (Real.log (w x y) - Real.log (r y)) -
        w x y * p x * (Real.log (w x y) - Real.log (marginalOutput p w y)))) =
        marginalOutput p w y * (Real.log (marginalOutput p w y) - Real.log (r y)) := by
    have hterm : ∀ x : X,
        w x y * p x * (Real.log (w x y) - Real.log (r y)) -
          w x y * p x * (Real.log (w x y) - Real.log (marginalOutput p w y)) =
          w x y * p x * (Real.log (marginalOutput p w y) - Real.log (r y)) := fun x ↦ by ring
    simp_rw [hterm, ← Finset.sum_mul, marginalOutput_apply]
  rw [hrow]
  by_cases hmarg : marginalOutput p w y = 0
  · rw [hmarg]; simp
  · rw [Real.log_div hmarg (hr_pos y).ne']

/-- Exact one-step algebraic identity relating expected distortion under the Gibbs channel
$\tilde{\mathbf{w}}(\mathbf{r}, \lambda)$ to conditional KL divergence, marginal KL divergence,
rate slack, and the DR root function $G_D(\lambda)$. -/
theorem dr_gibbs_one_step_identity {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hw : IsCondChannel w) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    (d : X → Y → ℝ) (R lam : ℝ) :
    lam * (expectedDistortion p (gibbsChannel r d lam) d - expectedDistortion p w d) =
      -(∑ x : X, p x * discreteKLDiv (w x) (gibbsChannel r d lam x)) +
        discreteKLDiv (marginalOutput p w) r +
        (rdObjective p w (marginalOutput p w) - R) -
        drRootFn p d R r lam := by
  let Z : X → ℝ := fun x ↦ ∑ k : Y, Real.exp (-lam * d x k) * r k
  have hZ_pos : ∀ x : X, 0 < Z x := fun x ↦ gibbsDenom_pos hr d lam x
  have hw'_pos : ∀ x : X, ∀ y : Y, 0 < gibbsChannel r d lam x y := fun x y ↦
    gibbsChannel_pos hr d lam x (hr_pos y)
  have hZ_comm : ∀ x : X, (∑ y : Y, r y * Real.exp (-lam * d x y)) = Z x := fun x ↦
    Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hlog_gibbs : ∀ x : X, ∀ y : Y,
      Real.log (gibbsChannel r d lam x y) - Real.log (r y) = -lam * d x y - Real.log (Z x) := by
    intro x y
    rw [gibbsChannel_apply,
      Real.log_div (mul_pos (Real.exp_pos _) (hr_pos y)).ne' (hZ_pos x).ne',
      Real.log_mul (Real.exp_pos _).ne' (hr_pos y).ne', Real.log_exp]
    ring
  have hrd_w_r :
      rdObjective p w r =
        (∑ x : X, p x * discreteKLDiv (w x) (gibbsChannel r d lam x)) -
          lam * expectedDistortion p w d - ∑ x : X, p x * Real.log (Z x) := by
    rw [rdObjective_def, expectedDistortion_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    have hterm : ∀ y : Y,
        w x y * p x * (Real.log (w x y) - Real.log (r y)) =
          p x * (w x y * Real.log (w x y / gibbsChannel r d lam x y)) -
            lam * (p x * w x y * d x y) - p x * Real.log (Z x) * w x y := by
      intro y
      rcases ((hw x).nonneg y).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      · rw [Real.log_div hw_pos.ne' (hw'_pos x y).ne']
        calc w x y * p x * (Real.log (w x y) - Real.log (r y))
            = w x y * p x * ((Real.log (w x y) - Real.log (gibbsChannel r d lam x y)) +
                (Real.log (gibbsChannel r d lam x y) - Real.log (r y))) := by ring
          _ = w x y * p x * ((Real.log (w x y) - Real.log (gibbsChannel r d lam x y)) +
                (-lam * d x y - Real.log (Z x))) := by rw [hlog_gibbs x y]
          _ = p x * (w x y * (Real.log (w x y) - Real.log (gibbsChannel r d lam x y))) -
                lam * (p x * w x y * d x y) - p x * Real.log (Z x) * w x y := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, (hw x).sum_eq_one, mul_one]
  have hr_step := rdObjective_r_step_eq (p := p) (w := w) hr_pos
  have hroot :
      drRootFn p d R r lam =
        -(∑ x : X, p x * Real.log (Z x)) -
          lam * expectedDistortion p (gibbsChannel r d lam) d - R := by
    rw [drRootFn_def]
    simp_rw [hZ_comm]
  rw [← hr_step, hrd_w_r, hroot]
  ring

/-- One-step Kullback-Leibler descent inequality for the Gibbs-Boltzmann DR channel update
whenever the reference channel satisfies $f_R(\mathbf{w}, \mathbf{p}\mathbf{w}) \le R$. -/
theorem dr_gibbs_one_step_le {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r)
    (hr_pos : ∀ y : Y, 0 < r y) {d : X → Y → ℝ} {R : ℝ}
    (hrate : rdObjective p w (marginalOutput p w) ≤ R) (lam : ℝ) :
    lam * (expectedDistortion p (gibbsChannel r d lam) d - expectedDistortion p w d) ≤
      discreteKLDiv (marginalOutput p w) r -
        discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) -
        drRootFn p d R r lam := by
  have hid := dr_gibbs_one_step_identity (p := p) hw hr hr_pos d R lam
  have hkl :
      discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) ≤
        ∑ x : X, p x * discreteKLDiv (w x) (gibbsChannel r d lam x) :=
    discreteKLDiv_sum_le hp hw fun x y _ ↦ gibbsChannel_pos hr d lam x (hr_pos y)
  linarith [sub_nonpos.mpr hrate]

end StepIdentitiesDR

section ExactConvergenceDR

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Every exact CBA DR channel iterate $\mathbf{w}^{(n)}$ ($n \ge 1$) satisfies the rate
feasibility constraint $f_R(\mathbf{w}^{(n)}, \mathbf{p}\mathbf{w}^{(n)}) \le R$. -/
lemma rdObjective_cbaDRChannel_marginal_le (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    rdObjective p (cbaDRChannel p d R hp hR_pos hR_max n)
      (marginalOutput p (cbaDRChannel p d R hp hR_pos hR_max n)) ≤ R := by
  have heq := rdObjective_cbaDRChannel p d R hp hR_pos hR_max hn
  have hr_step := rdObjective_r_step_eq (p := p) (w := cbaDRChannel p d R hp hR_pos hR_max n)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn)
  have hkl_nn := discreteKLDiv_nonneg_of_pos
    (isProbDist_marginalOutput hp (isCondChannel_cbaDRChannel p d R hp hR_pos hR_max hn))
    (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn)
  linarith

/-- Any global minimizer $\mathbf{w}^*$ of the DR optimization problem has expected distortion
at most that of every exact CBA DR iterate $\mathbf{w}^{(n)}$ ($n \ge 1$). -/
lemma expectedDistortion_isMin_le_cbaDRChannel (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {wStar : X → Y → ℝ}
    (hmin : ∀ w : X → Y → ℝ, IsCondChannel w →
      rdObjective p w (marginalOutput p w) ≤ R →
      expectedDistortion p wStar d ≤ expectedDistortion p w d)
    {n : ℕ} (hn : 1 ≤ n) :
    expectedDistortion p wStar d ≤
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d :=
  hmin _ (isCondChannel_cbaDRChannel p d R hp hR_pos hR_max hn)
    (rdObjective_cbaDRChannel_marginal_le p d R hp hR_pos hR_max hn)

/-- Exact two-KL-term distortion difference identity between consecutive exact CBA DR
iterates $\mathbf{w}^{(n)}$ and $\mathbf{w}^{(n+1)}$ ($n \ge 1$). -/
theorem dr_objective_step_eq (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d =
      -(cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ *
        ((∑ x : X, p x * discreteKLDiv (cbaDRChannel p d R hp hR_pos hR_max n x)
          (cbaDRChannel p d R hp hR_pos hR_max (n + 1) x)) +
        discreteKLDiv (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))
          (cbaDRMarginal p d R hp hR_pos hR_max n)) := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hlam_pos : 0 < cbaDRMultiplier p d R hp hR_pos hR_max (n + 1) :=
    cbaDRMultiplier_pos p d R hp hR_pos hR_max hn1
  have hmarg_succ : marginalOutput p (cbaDRChannel p d R hp hR_pos hR_max n) =
      cbaDRMarginal p d R hp hR_pos hR_max (n + 1) :=
    (cbaDRMarginal_succ p d R hp hR_pos hR_max hn).symm
  have hid := dr_gibbs_one_step_identity (p := p) (d := d) (R := R)
    (isCondChannel_cbaDRChannel p d R hp hR_pos hR_max hn)
    (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn1)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn1)
    (cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))
  change cbaDRMultiplier p d R hp hR_pos hR_max (n + 1) *
      (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
        expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d) =
    -(∑ x : X, p x * discreteKLDiv (cbaDRChannel p d R hp hR_pos hR_max n x)
        (cbaDRChannel p d R hp hR_pos hR_max (n + 1) x)) +
      discreteKLDiv (marginalOutput p (cbaDRChannel p d R hp hR_pos hR_max n))
        (cbaDRMarginal p d R hp hR_pos hR_max (n + 1)) +
      (rdObjective p (cbaDRChannel p d R hp hR_pos hR_max n)
        (marginalOutput p (cbaDRChannel p d R hp hR_pos hR_max n)) - R) -
      drRootFn p d R (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))
        (cbaDRMultiplier p d R hp hR_pos hR_max (n + 1)) at hid
  rw [hmarg_succ, discreteKLDiv_self_of_pos (cbaDRMarginal_pos p d R hp hR_pos hR_max hn1),
    drRootFn_cbaDRMultiplier p d R hp hR_pos hR_max hn1] at hid
  have hr_step := rdObjective_r_step_eq (p := p) (w := cbaDRChannel p d R hp hR_pos hR_max n)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn)
  rw [hmarg_succ, rdObjective_cbaDRChannel p d R hp hR_pos hR_max hn] at hr_step
  have hmul :
      cbaDRMultiplier p d R hp hR_pos hR_max (n + 1) *
        (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
          expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d) =
      -((∑ x : X, p x * discreteKLDiv (cbaDRChannel p d R hp hR_pos hR_max n x)
          (cbaDRChannel p d R hp hR_pos hR_max (n + 1) x)) +
        discreteKLDiv (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))
          (cbaDRMarginal p d R hp hR_pos hR_max n)) := by
    rw [hid, ← hr_step]
    ring
  calc expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
        expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d
      = (cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ *
          (cbaDRMultiplier p d R hp hR_pos hR_max (n + 1) *
            (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
              expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d)) := by
          rw [inv_mul_cancel_left₀ hlam_pos.ne']
    _ = -(cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ *
          ((∑ x : X, p x * discreteKLDiv (cbaDRChannel p d R hp hR_pos hR_max n x)
            (cbaDRChannel p d R hp hR_pos hR_max (n + 1) x)) +
          discreteKLDiv (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))
            (cbaDRMarginal p d R hp hR_pos hR_max n)) := by
          rw [hmul]; ring

/-- Quantitative marginal-KL upper bound on the distortion change between consecutive exact
CBA DR iterates ($n \ge 1$). -/
theorem dr_objective_step_le (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d ≤
      -(cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ *
        discreteKLDiv (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))
          (cbaDRMarginal p d R hp hR_pos hR_max n) := by
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hinv_nn : 0 ≤ (cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ :=
    inv_nonneg.mpr (cbaDRMultiplier_pos p d R hp hR_pos hR_max hn1).le
  have hcond_nn :
      0 ≤ ∑ x : X, p x * discreteKLDiv (cbaDRChannel p d R hp hR_pos hR_max n x)
        (cbaDRChannel p d R hp hR_pos hR_max (n + 1) x) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x)
      (discreteKLDiv_nonneg_of_pos
        (isCondChannel_cbaDRChannel p d R hp hR_pos hR_max hn x)
        (isCondChannel_cbaDRChannel p d R hp hR_pos hR_max hn1 x)
        (cbaDRChannel_pos p d R hp hR_pos hR_max hn1 x))
  have heq := dr_objective_step_eq p d R hp hR_pos hR_max hn
  have hnonpos :
      -(cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ *
        (∑ x : X, p x * discreteKLDiv (cbaDRChannel p d R hp hR_pos hR_max n x)
          (cbaDRChannel p d R hp hR_pos hR_max (n + 1) x)) ≤ 0 := by
    nlinarith
  linarith

/-- Expected distortion $f_D(\mathbf{w}^{(n)})$ is monotonically non-increasing along exact
CBA DR iterations for all $n \ge 1$. -/
theorem dr_objective_monotone (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d ≤
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d := by
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hinv_nn : 0 ≤ (cbaDRMultiplier p d R hp hR_pos hR_max (n + 1))⁻¹ :=
    inv_nonneg.mpr (cbaDRMultiplier_pos p d R hp hR_pos hR_max hn1).le
  have hkl_nn := discreteKLDiv_nonneg_of_pos
    (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn1)
    (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn)
  have hstep := dr_objective_step_le p d R hp hR_pos hR_max hn
  nlinarith

/-- Global monotonicity of expected distortion along exact CBA DR iterations for $1 \le m \le n$. -/
theorem dr_objective_antitone_on (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d ≤
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max m) d := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    exact (dr_objective_monotone p d R hp hR_pos hR_max (hm.trans hmk)).trans ih

/-- One-step KL telescoping bound for Theorem 2: for a global DR optimizer $(\mathbf{w}^*,
\mathbf{r}^*)$ and every $n \ge 1$,
$$f_D(\mathbf{w}^{(n)}) - f_D(\mathbf{w}^*) \le
C \bigl(D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(n)}) -
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(n+1)})\bigr),$$
where $C = (\sum_x p(x) \max_y d(x, y)) / R$. -/
theorem theorem2_dr_one_step {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar)
    (hmin : ∀ w : X → Y → ℝ, IsCondChannel w →
      rdObjective p w (marginalOutput p w) ≤ R →
      expectedDistortion p wStar d ≤ expectedDistortion p w d)
    {n : ℕ} (hn : 1 ≤ n) :
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
        (discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max n) -
          discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))) := by
  have hlam_pos : 0 < cbaDRMultiplier p d R hp hR_pos hR_max n :=
    cbaDRMultiplier_pos p d R hp hR_pos hR_max hn
  have hstep := dr_gibbs_one_step_le (d := d) hp hwStar
    (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn)
    hrateStar (cbaDRMultiplier p d R hp hR_pos hR_max n)
  change cbaDRMultiplier p d R hp hR_pos hR_max n *
      (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d) ≤
    discreteKLDiv (marginalOutput p wStar) (cbaDRMarginal p d R hp hR_pos hR_max n) -
      discreteKLDiv (marginalOutput p wStar)
        (marginalOutput p (cbaDRChannel p d R hp hR_pos hR_max n)) -
      drRootFn p d R (cbaDRMarginal p d R hp hR_pos hR_max n)
        (cbaDRMultiplier p d R hp hR_pos hR_max n) at hstep
  rw [← hrStar, ← cbaDRMarginal_succ p d R hp hR_pos hR_max hn,
    drRootFn_cbaDRMultiplier p d R hp hR_pos hR_max hn, sub_zero] at hstep
  have hopt :
      0 ≤ expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d :=
    sub_nonneg.mpr (expectedDistortion_isMin_le_cbaDRChannel p d R hp hR_pos hR_max hmin hn)
  have hkl_diff_nn :
      0 ≤ discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max n) -
        discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (n + 1)) :=
    (mul_nonneg hlam_pos.le hopt).trans hstep
  have hinv_le := inv_cbaDRMultiplier_le p d R hp hd hdmax hR_pos hR_max hn
  calc expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d
      = (cbaDRMultiplier p d R hp hR_pos hR_max n)⁻¹ *
          (cbaDRMultiplier p d R hp hR_pos hR_max n *
            (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
              expectedDistortion p wStar d)) := by
          rw [inv_mul_cancel_left₀ hlam_pos.ne']
    _ ≤ (cbaDRMultiplier p d R hp hR_pos hR_max n)⁻¹ *
          (discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max n) -
            discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))) :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hlam_pos.le)
    _ ≤ ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
          (discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max n) -
            discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))) :=
          mul_le_mul_of_nonneg_right hinv_le hkl_diff_nn

/-- **Theorem 2**: For a global DR optimizer $(\mathbf{w}^*, \mathbf{r}^*)$
with $f_R(\mathbf{w}^*, \mathbf{r}^*) \le R$ and $\mathbf{r}^* = \mathbf{p}\mathbf{w}^*$, the
exact CBA DR iterates satisfy
$$0 \le f_D(\mathbf{w}^{(n)}) - f_D(\mathbf{w}^*) \le
\frac{C\, D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(1)})}{n} \le
\frac{C \log |Y|}{n}$$
for every $n \ge 1$, where $C = (\sum_x p(x) \max_y d(x, y)) / R$. -/
theorem theorem2_dr_convergence {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar)
    (hmin : ∀ w : X → Y → ℝ, IsCondChannel w →
      rdObjective p w (marginalOutput p w) ≤ R →
      expectedDistortion p wStar d ≤ expectedDistortion p w d)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d ∧
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
        discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max 1) / n ∧
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
        Real.log (Fintype.card Y) / n := by
  let C : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R
  have hC_pos : 0 < C := div_pos hdmax hR_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrStar_prob : IsProbDist rStar := hrStar ▸ isProbDist_marginalOutput hp hwStar
  have hnonneg :
      0 ≤ expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        expectedDistortion p wStar d :=
    sub_nonneg.mpr (expectedDistortion_isMin_le_cbaDRChannel p d R hp hR_pos hR_max hmin hn)
  have hsum_le :
      (∑ k ∈ Finset.range n,
        (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (k + 1)) d -
          expectedDistortion p wStar d)) ≤
        C * discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max 1) := by
    calc (∑ k ∈ Finset.range n,
          (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (k + 1)) d -
            expectedDistortion p wStar d))
        ≤ ∑ k ∈ Finset.range n,
            (C * (discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (k + 1)) -
              discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (k + 2)))) :=
          Finset.sum_le_sum fun k _ ↦
            theorem2_dr_one_step hp hd hdmax hR_pos hR_max hwStar hrateStar hrStar hmin
              (Nat.le_add_left 1 k)
      _ = C * ∑ k ∈ Finset.range n,
            (discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (k + 1)) -
              discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (k + 2))) := by
          rw [← Finset.mul_sum]
      _ = C * (discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max 1) -
            discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (n + 1))) := by
          rw [Finset.sum_range_sub'
            (fun k ↦ discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max (k + 1))) n]
      _ ≤ C * discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max 1) := by
          have hkl_nn := discreteKLDiv_nonneg_of_pos hrStar_prob
            (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max (Nat.le_add_left 1 n))
            (cbaDRMarginal_pos p d R hp hR_pos hR_max (Nat.le_add_left 1 n))
          nlinarith
  have hmono_sum :
      (n : ℝ) *
        (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
          expectedDistortion p wStar d) ≤
        ∑ k ∈ Finset.range n,
          (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (k + 1)) d -
            expectedDistortion p wStar d) := by
    have hconst :
        (n : ℝ) *
          (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
            expectedDistortion p wStar d) =
          ∑ _k ∈ Finset.range n,
            (expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
              expectedDistortion p wStar d) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1_le : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    linarith [dr_objective_antitone_on p d R hp hR_pos hR_max (Nat.le_add_left 1 k) hk1_le]
  have hbound1 :
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
          expectedDistortion p wStar d ≤
        C * discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max 1) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact hmono_sum.trans hsum_le
  have hinit_le :
      discreteKLDiv rStar (cbaDRMarginal p d R hp hR_pos hR_max 1) ≤ Real.log (Fintype.card Y) :=
    discreteKLDiv_uniform_le_log_card hrStar_prob
  have hbound2 :
      expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
          expectedDistortion p wStar d ≤
        C * Real.log (Fintype.card Y) / n :=
    hbound1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinit_le hC_pos.le) hn_pos.le)
  exact ⟨hnonneg, hbound1, hbound2⟩

omit [Nonempty Y] in
/-- If `wStar` is a global minimizer of `expectedDistortion p · d` among conditional channels
with `rdObjective p · (marginalOutput p ·) ≤ R`, then `distortionRateFn p d R` equals
`expectedDistortion p wStar d`. -/
theorem distortionRateFn_eq_of_isMin {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    {wStar : X → Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hmin : ∀ w : X → Y → ℝ, IsCondChannel w →
      rdObjective p w (marginalOutput p w) ≤ R →
      expectedDistortion p wStar d ≤ expectedDistortion p w d) :
    distortionRateFn p d R = expectedDistortion p wStar d := by
  refine le_antisymm (distortionRateFn_le_of_feasible hp hd hwStar hrateStar) ?_
  rw [distortionRateFn_def]
  refine le_csInf ⟨expectedDistortion p wStar d, wStar, hwStar, hrateStar, rfl⟩ ?_
  rintro v ⟨w, hw, hrate, rfl⟩
  exact hmin w hw hrate

/-- Unconditional optimality corollary of Theorem 2: for every $n \ge 1$,
$$0 \le f_D(\mathbf{w}^{(n)}) - D(R) \le \frac{C \log |Y|}{n}.$$ -/
theorem theorem2_dr_convergence_distortionRateFn {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        distortionRateFn p d R ∧
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        distortionRateFn p d R ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
        Real.log (Fintype.card Y) / n := by
  obtain ⟨wStar, hwStar, hrateStar, hopt, hmin⟩ := distortionRateFn_attained hp d hR_pos.le
  have hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) :=
    sum_mul_sup'_pos_of_lt_rateDistortionFn_min hp hd hR_pos hR_max
  rw [← hopt]
  have hconv := theorem2_dr_convergence hp hd hdmax hR_pos hR_max hwStar hrateStar rfl hmin hn
  exact ⟨hconv.1, hconv.2.2⟩

/-- Canonical `InformationTheory.distortionRateNat` corollary of Theorem 2:
for every $n \ge 1$,
$$0 \le f_D(\mathbf{w}^{(n)}) - D_{\mathrm{nat}}(R) \le \frac{C \log |Y|}{n}.$$ -/
theorem theorem2_dr_convergence_infoTheory {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        InformationTheory.distortionRateNat hp.toPMF d R ∧
    expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max n) d -
        InformationTheory.distortionRateNat hp.toPMF d R ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
        Real.log (Fintype.card Y) / n := by
  rw [← distortionRateFn_eq_distortionRateNat hp d R]
  exact theorem2_dr_convergence_distortionRateFn hp hd hR_pos hR_max hn

/-- Asymptotic convergence of the exact CBA DR iterates to $D(R)$ as $n \to \infty$. -/
theorem theorem2_dr_tendsto {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    Filter.Tendsto
      (fun n : ℕ ↦ expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d)
      Filter.atTop (nhds (distortionRateFn p d R)) := by
  let K : ℝ := ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R) *
    Real.log (Fintype.card Y)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ K / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff :
      Filter.Tendsto
        (fun n : ℕ ↦
          expectedDistortion p (cbaDRChannel p d R hp hR_pos hR_max (n + 1)) d -
            distortionRateFn p d R)
        Filter.atTop (nhds 0) :=
    squeeze_zero
      (fun n ↦ (theorem2_dr_convergence_distortionRateFn hp hd hR_pos hR_max
        (Nat.le_add_left 1 n)).1)
      (fun n ↦ (theorem2_dr_convergence_distortionRateFn hp hd hR_pos hR_max
        (Nat.le_add_left 1 n)).2)
      hlim
  exact tendsto_sub_nhds_zero_iff.mp hdiff

end ExactConvergenceDR

section InexactComplexityDR

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Every marginal `r k` in an inexact CBA DR sequence initialized at `1 / |Y|` with
`w k = gibbsChannel (r k) d (lam k)` and `r (k + 1) = marginalOutput p (w k)` is a strictly
positive probability distribution. -/
lemma isProbDist_and_pos_inexactDRMarginal {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k)) (k : ℕ) :
    IsProbDist (r k) ∧ ∀ y, 0 < r k y := by
  induction k with
  | zero =>
    have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun y ↦ ?_⟩
    · rw [hr0 y]; exact div_nonneg zero_le_one hcard_pos.le
    · simp [hr0, hcard_pos.ne']
    · rw [hr0 y]; exact div_pos zero_lt_one hcard_pos
  | succ k ih =>
    rw [hr_succ k, hw_eq k]
    exact ⟨isProbDist_marginalOutput hp (isCondChannel_gibbsChannel ih.1 d (lam k)),
      marginalOutput_pos_of_pos hp fun x y ↦ gibbsChannel_pos ih.1 d (lam k) x (ih.2 y)⟩

/-- Uniform upper bound $(\lambda^{(k)})^{-1} \le (\sum_x p(x) \max_y d(x, y)) / (R - \delta)$
for any approximate DR multiplier satisfying $|G_D(\mathbf{r}^{(k)}, \lambda^{(k)})| \le \delta$
with $\delta < R$. -/
lemma inv_inexactDRMultiplier_le {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k)) (k : ℕ) :
    (lam k)⁻¹ ≤ (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ) := by
  have hrk := isProbDist_and_pos_inexactDRMarginal hp hr0 hw_eq hr_succ k
  have hlb := div_sum_sup_le_of_abs_drRootFn_le hp hrk.1 hd (hlam_pos k).le hδR hdmax (hroot k)
  have hdiv_pos :
      0 < (R - δ) / (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) :=
    div_pos (sub_pos.mpr hδR) hdmax
  calc (lam k)⁻¹
      ≤ ((R - δ) / (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)))⁻¹ :=
        inv_anti₀ hdiv_pos hlb
    _ = (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ) :=
        inv_div _ _

/-- Multiplier-weighted one-step KL telescoping bound for inexact CBA DR iterations: when
$|G_D(\mathbf{r}^{(k)}, \lambda^{(k)})| \le \delta$,
$$\lambda^{(k)} \bigl(f_D(\mathbf{w}^{(k)}) - f_D(\mathbf{w}^*)\bigr) \le
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k)}) -
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k+1)}) + \delta.$$ -/
theorem theorem4_dr_inexact_weighted_one_step {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {R δ : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar) (k : ℕ) :
    lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d) ≤
      discreteKLDiv rStar (r k) - discreteKLDiv rStar (r (k + 1)) + δ := by
  have hrk := isProbDist_and_pos_inexactDRMarginal hp hr0 hw_eq hr_succ k
  have hstep := dr_gibbs_one_step_le (d := d) hp hwStar hrk.1 hrk.2 hrateStar (lam k)
  rw [← hw_eq k, ← hr_succ k, ← hrStar] at hstep
  have hroot_ub : -drRootFn p d R (r k) (lam k) ≤ δ := by
    linarith [(abs_le.mp (hroot k)).1]
  linarith

/-- Unconditional multiplier-weighted average bound for inexact CBA DR iterations: for every
$n \ge 1$ with $\delta < R$ and $\lambda^{(k)} > 0$,
$$\frac{\sum_{k=0}^{n-1} \lambda^{(k)} \bigl(f_D(\mathbf{w}^{(k)}) - f_D(\mathbf{w}^*)\bigr)}
{\sum_{k=0}^{n-1} \lambda^{(k)}} \le \frac{C_\delta \log |Y|}{n} + C_\delta \delta.$$ -/
theorem theorem4_dr_inexact_weighted_avg_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar) {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.range n,
        lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d)) /
      (∑ k ∈ Finset.range n, lam k) ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
        Real.log (Fintype.card Y) / n +
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ := by
  let Cδ : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)
  have hC_pos : 0 < Cδ := div_pos hdmax (sub_pos.mpr hδR)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans (hroot 0)
  have hlog_nn : 0 ≤ Real.log (Fintype.card Y) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hrStar_prob : IsProbDist rStar := hrStar ▸ isProbDist_marginalOutput hp hwStar
  have hrn := isProbDist_and_pos_inexactDRMarginal hp hr0 hw_eq hr_succ n
  have hr0_eq : r 0 = fun _ : Y ↦ (1 : ℝ) / Fintype.card Y := funext hr0
  have hnum_le :
      (∑ k ∈ Finset.range n,
          lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d)) ≤
        Real.log (Fintype.card Y) + (n : ℝ) * δ := by
    calc (∑ k ∈ Finset.range n,
          lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d))
        ≤ ∑ k ∈ Finset.range n,
            (discreteKLDiv rStar (r k) - discreteKLDiv rStar (r (k + 1)) + δ) :=
          Finset.sum_le_sum fun k _ ↦
            theorem4_dr_inexact_weighted_one_step hp hr0 hroot hw_eq hr_succ
              hwStar hrateStar hrStar k
      _ = (∑ k ∈ Finset.range n,
            (discreteKLDiv rStar (r k) - discreteKLDiv rStar (r (k + 1)))) + (n : ℝ) * δ := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (discreteKLDiv rStar (r 0) - discreteKLDiv rStar (r n)) + (n : ℝ) * δ := by
          rw [Finset.sum_range_sub' (fun k ↦ discreteKLDiv rStar (r k)) n]
      _ ≤ Real.log (Fintype.card Y) + (n : ℝ) * δ := by
          have hinit : discreteKLDiv rStar (r 0) ≤ Real.log (Fintype.card Y) := by
            rw [hr0_eq]; exact discreteKLDiv_uniform_le_log_card hrStar_prob
          have hkl_nn := discreteKLDiv_nonneg_of_pos hrStar_prob hrn.1 hrn.2
          linarith
  have hlam_lb : ∀ k : ℕ, 1 / Cδ ≤ lam k := by
    intro k
    have hinv_le := inv_inexactDRMultiplier_le hp hd hδR hdmax hr0 hlam_pos hroot hw_eq hr_succ k
    rw [one_div]
    calc Cδ⁻¹ ≤ ((lam k)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hlam_pos k)) hinv_le
      _ = lam k := inv_inv (lam k)
  have hden_ge : (n : ℝ) / Cδ ≤ ∑ k ∈ Finset.range n, lam k := by
    calc (n : ℝ) / Cδ = ∑ _k ∈ Finset.range n, (1 / Cδ) := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ k ∈ Finset.range n, lam k := Finset.sum_le_sum fun k _ ↦ hlam_lb k
  have hden_pos : 0 < ∑ k ∈ Finset.range n, lam k :=
    lt_of_lt_of_le (div_pos hn_pos hC_pos) hden_ge
  calc (∑ k ∈ Finset.range n,
          lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d)) /
        (∑ k ∈ Finset.range n, lam k)
      ≤ (Real.log (Fintype.card Y) + (n : ℝ) * δ) / (∑ k ∈ Finset.range n, lam k) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ (Real.log (Fintype.card Y) + (n : ℝ) * δ) / ((n : ℝ) / Cδ) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hn_pos hC_pos) hden_ge
    _ = Cδ * Real.log (Fintype.card Y) / n + Cδ * δ := by
        field_simp [hC_pos.ne', hn_pos.ne']

/-- Unconditional best-iterate bound for inexact CBA DR iterations: among the first $n \ge 1$
iterates, there exists $k < n$ achieving
$$f_D(\mathbf{w}^{(k)}) - f_D(\mathbf{w}^*) \le \frac{C_\delta \log |Y|}{n} + C_\delta \delta.$$ -/
theorem theorem4_dr_inexact_best_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar) {n : ℕ} (hn : 0 < n) :
    ∃ k < n,
      expectedDistortion p (w k) d - expectedDistortion p wStar d ≤
        ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
          Real.log (Fintype.card Y) / n +
        ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ := by
  have hS_pos : 0 < ∑ k ∈ Finset.range n, lam k :=
    Finset.sum_pos (fun k _ ↦ hlam_pos k) (Finset.nonempty_range_iff.mpr hn.ne')
  have havg := theorem4_dr_inexact_weighted_avg_bound hp hd hδR hdmax hr0 hlam_pos hroot hw_eq
    hr_succ hwStar hrateStar hrStar hn
  by_contra hno
  push Not at hno
  set B : ℝ :=
    ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
      Real.log (Fintype.card Y) / n +
    ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ
  have hgt_sum :
      B * (∑ k ∈ Finset.range n, lam k) <
        ∑ k ∈ Finset.range n,
          lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d) := by
    have hconst :
        B * (∑ k ∈ Finset.range n, lam k) = ∑ k ∈ Finset.range n, lam k * B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne') fun k hk ↦
      mul_lt_mul_of_pos_left (hno k (Finset.mem_range.mp hk)) (hlam_pos k)
  have hsum_le := (div_le_iff₀ hS_pos).mp havg
  linarith

/-- Per-iteration upper bound for Theorem 4: when objective descent holds up to iterate `n - 1`
(`0 < n`),
$$f_D(\mathbf{w}^{(n-1)}) - f_D(\mathbf{w}^*) \le
\frac{C_\delta \log |Y|}{n} + C_\delta \delta.$$ -/
theorem theorem4_dr_inexact_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar) {n : ℕ} (hn : 0 < n)
    (hmono : ∀ k < n - 1, expectedDistortion p (w (n - 1)) d ≤ expectedDistortion p (w k) d) :
    expectedDistortion p (w (n - 1)) d - expectedDistortion p wStar d ≤
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
        Real.log (Fintype.card Y) / n +
      ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ := by
  have hS_pos : 0 < ∑ k ∈ Finset.range n, lam k :=
    Finset.sum_pos (fun k _ ↦ hlam_pos k) (Finset.nonempty_range_iff.mpr hn.ne')
  have havg := theorem4_dr_inexact_weighted_avg_bound hp hd hδR hdmax hr0 hlam_pos hroot hw_eq
    hr_succ hwStar hrateStar hrStar hn
  have hle_avg :
      expectedDistortion p (w (n - 1)) d - expectedDistortion p wStar d ≤
        (∑ k ∈ Finset.range n,
          lam k * (expectedDistortion p (w k) d - expectedDistortion p wStar d)) /
          (∑ k ∈ Finset.range n, lam k) := by
    rw [le_div_iff₀ hS_pos]
    have hconst :
        (expectedDistortion p (w (n - 1)) d - expectedDistortion p wStar d) *
          (∑ k ∈ Finset.range n, lam k) =
          ∑ k ∈ Finset.range n,
            lam k * (expectedDistortion p (w (n - 1)) d - expectedDistortion p wStar d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hlam_pos k).le
    have hk_lt : k < n := Finset.mem_range.mp hk
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk_lt) with rfl | hlt
    · exact le_rfl
    · linarith [hmono k hlt]
  exact hle_avg.trans havg

/-- **Theorem 4 (`\label{thm: 4}`, $\varepsilon$-approximation under objective descent)**: if
$(2 C_\delta \log |Y|) / \varepsilon \le n$ ($n \ge 1$), $\delta \le \varepsilon / (2 C_\delta)$,
and objective descent holds along the first $n$ steps, then
$f_D(\mathbf{w}^{(n-1)}) - f_D(\mathbf{w}^*) \le \varepsilon$. -/
theorem theorem4_dr_eps_approx {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ ε : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hrateStar : rdObjective p wStar (marginalOutput p wStar) ≤ R)
    (hrStar : rStar = marginalOutput p wStar) {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hn_ge :
      (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
        Real.log (Fintype.card Y)) / ε ≤ n)
    (hδ_le :
      δ ≤ ε / (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ))))
    (hmono : ∀ k < n - 1, expectedDistortion p (w (n - 1)) d ≤ expectedDistortion p (w k) d) :
    expectedDistortion p (w (n - 1)) d - expectedDistortion p wStar d ≤ ε := by
  let Cδ : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)
  have hC_pos : 0 < Cδ := div_pos hdmax (sub_pos.mpr hδR)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound := theorem4_dr_inexact_bound hp hd hδR hdmax hr0 hlam_pos hroot hw_eq hr_succ
    hwStar hrateStar hrStar hn hmono
  have hterm1 : Cδ * Real.log (Fintype.card Y) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 2 * Cδ * Real.log (Fintype.card Y) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge
    linarith [show ε / 2 * (n : ℝ) = ((n : ℝ) * ε) / 2 by ring]
  have hterm2 : Cδ * δ ≤ ε / 2 := by
    calc Cδ * δ ≤ Cδ * (ε / (2 * Cδ)) := mul_le_mul_of_nonneg_left hδ_le hC_pos.le
      _ = ε / 2 := by field_simp [hC_pos.ne']
  linarith

private lemma theorem4_dr_inexact_best_distortionRateFn {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ}
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)) (hδR : δ < R)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k)) {n : ℕ} (hn : 0 < n) :
    ∃ k < n,
      expectedDistortion p (w k) d - distortionRateFn p d R ≤
        ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
          Real.log (Fintype.card Y) / n +
        ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ := by
  obtain ⟨wStar, hwStar, hrateStar, hopt, _⟩ := distortionRateFn_attained hp d hR_pos.le
  have hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) :=
    sum_mul_sup'_pos_of_lt_rateDistortionFn_min hp hd hR_pos hR_max
  rw [← hopt]
  exact theorem4_dr_inexact_best_bound hp hd hδR hdmax hr0 hlam_pos hroot hw_eq hr_succ
    hwStar hrateStar rfl hn

/-- **Theorem 4 (`\label{thm: 4}`, unconditional best-iterate $\varepsilon$-approximation)**:
for any $0 < R < R(D_{\min})$ and $\delta < R$, if $(2 C_\delta \log |Y|) / \varepsilon \le n$
($n \ge 1$) and $\delta \le \varepsilon / (2 C_\delta)$, then there exists $k < n$ with
$f_D(\mathbf{w}^{(k)}) - D(R) \le \varepsilon$. -/
theorem theorem4_dr_eps_approx_best {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ ε : ℝ}
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)) (hδR : δ < R)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hn_ge :
      (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
        Real.log (Fintype.card Y)) / ε ≤ n)
    (hδ_le :
      δ ≤ ε / (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)))) :
    ∃ k < n, expectedDistortion p (w k) d - distortionRateFn p d R ≤ ε := by
  have hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) :=
    sum_mul_sup'_pos_of_lt_rateDistortionFn_min hp hd hR_pos hR_max
  let Cδ : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)
  have hC_pos : 0 < Cδ := div_pos hdmax (sub_pos.mpr hδR)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk_lt, hk_le⟩ := theorem4_dr_inexact_best_distortionRateFn hp hd hR_pos hR_max hδR
    hr0 hlam_pos hroot hw_eq hr_succ hn
  have hterm1 : Cδ * Real.log (Fintype.card Y) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 2 * Cδ * Real.log (Fintype.card Y) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge
    linarith [show ε / 2 * (n : ℝ) = ((n : ℝ) * ε) / 2 by ring]
  have hterm2 : Cδ * δ ≤ ε / 2 := by
    calc Cδ * δ ≤ Cδ * (ε / (2 * Cδ)) := mul_le_mul_of_nonneg_left hδ_le hC_pos.le
      _ = ε / 2 := by field_simp [hC_pos.ne']
  exact ⟨k, hk_lt, by linarith⟩

/-- Canonical `InformationTheory.distortionRateNat` corollary of `theorem4_dr_eps_approx_best`. -/
theorem theorem4_dr_eps_approx_infoTheory {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ ε : ℝ}
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)) (hδR : δ < R)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hn_ge :
      (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
        Real.log (Fintype.card Y)) / ε ≤ n)
    (hδ_le :
      δ ≤ ε / (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)))) :
    ∃ k < n,
      expectedDistortion p (w k) d - InformationTheory.distortionRateNat hp.toPMF d R ≤ ε := by
  rw [← distortionRateFn_eq_distortionRateNat hp d R]
  exact theorem4_dr_eps_approx_best hp hd hR_pos hR_max hδR hr0 hlam_pos hroot hw_eq hr_succ
    hn hε hn_ge hδ_le

/-- One-step expected distortion increment bound for $\delta$-inexact CBA DR iterations:
$$f_D(\mathbf{w}^{(k+1)}) - f_D(\mathbf{w}^{(k)}) \le 2 C_\delta \delta.$$ -/
theorem inexact_dr_step_diff_le {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k)) (k : ℕ) :
    expectedDistortion p (w (k + 1)) d - expectedDistortion p (w k) d ≤
      2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ := by
  let Cδ : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)
  have hrk := isProbDist_and_pos_inexactDRMarginal hp hr0 hw_eq hr_succ k
  have hrk1 := isProbDist_and_pos_inexactDRMarginal hp hr0 hw_eq hr_succ (k + 1)
  have hwk : IsCondChannel (w k) := hw_eq k ▸ isCondChannel_gibbsChannel hrk.1 d (lam k)
  have hid := dr_gibbs_one_step_identity (p := p) hwk hrk1.1 hrk1.2 d R (lam (k + 1))
  rw [← hw_eq (k + 1), ← hr_succ k, discreteKLDiv_self_of_pos hrk1.2] at hid
  have hcond_nn :
      0 ≤ ∑ x : X, p x * discreteKLDiv (w k x) (w (k + 1) x) := by
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) ?_
    refine discreteKLDiv_nonneg_of_pos (hwk x) ?_ ?_
    · rw [hw_eq (k + 1)]; exact isCondChannel_gibbsChannel hrk1.1 d (lam (k + 1)) x
    · intro y; rw [hw_eq (k + 1)]; exact gibbsChannel_pos hrk1.1 d (lam (k + 1)) x (hrk1.2 y)
  have hrate_step :
      rdObjective p (w k) (marginalOutput p (w k)) - R ≤ δ := by
    have hr_eq := rdObjective_r_step_eq (p := p) (w := w k) hrk.2
    have hroot_eq := drRootFn_eq_rdObjective_sub d R hp hrk.1 hrk.2 (lam k)
    rw [← hw_eq k] at hroot_eq
    have hkl_nn := discreteKLDiv_nonneg_of_pos
      (isProbDist_marginalOutput hp hwk) hrk.1 hrk.2
    have hroot_ub : drRootFn p d R (r k) (lam k) ≤ δ := (abs_le.mp (hroot k)).2
    linarith
  have hroot1_ub : -drRootFn p d R (r (k + 1)) (lam (k + 1)) ≤ δ := by
    linarith [(abs_le.mp (hroot (k + 1))).1]
  have hmul_le :
      lam (k + 1) * (expectedDistortion p (w (k + 1)) d - expectedDistortion p (w k) d) ≤
        2 * δ := by
    rw [← hr_succ k] at hrate_step
    linarith
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans (hroot k)
  have hinv_pos : 0 < (lam (k + 1))⁻¹ := inv_pos.mpr (hlam_pos (k + 1))
  have hinv_le : (lam (k + 1))⁻¹ ≤ Cδ :=
    inv_inexactDRMultiplier_le hp hd hδR hdmax hr0 hlam_pos hroot hw_eq hr_succ (k + 1)
  calc expectedDistortion p (w (k + 1)) d - expectedDistortion p (w k) d
      = (lam (k + 1))⁻¹ *
          (lam (k + 1) *
            (expectedDistortion p (w (k + 1)) d - expectedDistortion p (w k) d)) := by
          rw [inv_mul_cancel_left₀ (hlam_pos (k + 1)).ne']
    _ ≤ (lam (k + 1))⁻¹ * (2 * δ) := mul_le_mul_of_nonneg_left hmul_le hinv_pos.le
    _ = 2 * (lam (k + 1))⁻¹ * δ := by ring
    _ ≤ 2 * Cδ * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_nn
          exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)

private lemma inexact_dr_iter_diff_le {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ : ℝ} (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {k m : ℕ} (hkm : k ≤ m) :
    expectedDistortion p (w m) d - expectedDistortion p (w k) d ≤
      2 * ((m - k : ℕ) : ℝ) *
        ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) * δ := by
  let Cδ : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)
  induction hkm with
  | refl => simp
  | @step m hkm ih =>
    have hstep := inexact_dr_step_diff_le hp hd hδR hdmax hr0 hlam_pos hroot hw_eq hr_succ m
    have hcast : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hkm, Nat.cast_add, Nat.cast_one]
    calc expectedDistortion p (w (m + 1)) d - expectedDistortion p (w k) d
        = (expectedDistortion p (w (m + 1)) d - expectedDistortion p (w m) d) +
            (expectedDistortion p (w m) d - expectedDistortion p (w k) d) := by ring
      _ ≤ 2 * Cδ * δ + 2 * ((m - k : ℕ) : ℝ) * Cδ * δ := add_le_add hstep ih
      _ = 2 * ((m + 1 - k : ℕ) : ℝ) * Cδ * δ := by rw [hcast]; ring

/-- **Theorem 4 (`\label{thm: 4}`, unconditional final-iterate $\varepsilon$-approximation)**:
for any $0 < R < R(D_{\min})$ and $\delta < R$, if $(2 C_\delta \log |Y|) / \varepsilon \le n$
($n \ge 1$) and $\delta \le \varepsilon / (2 (2n + 1) C_\delta)$, then the final iterate
unconditionally satisfies $f_D(\mathbf{w}^{(n-1)}) - D(R) \le \varepsilon$. -/
theorem theorem4_dr_eps_approx_final {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R δ ε : ℝ}
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)) (hδR : δ < R)
    {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_pos : ∀ k, 0 < lam k)
    (hroot : ∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hn_ge :
      (2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)) *
        Real.log (Fintype.card Y)) / ε ≤ n)
    (hδ_le :
      δ ≤ ε / (2 * (2 * (n : ℝ) + 1) *
        ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)))) :
    expectedDistortion p (w (n - 1)) d - distortionRateFn p d R ≤ ε := by
  have hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) :=
    sum_mul_sup'_pos_of_lt_rateDistortionFn_min hp hd hR_pos hR_max
  let Cδ : ℝ := (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / (R - δ)
  have hC_pos : 0 < Cδ := div_pos hdmax (sub_pos.mpr hδR)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans (hroot 0)
  obtain ⟨k, hk_lt, hk_le⟩ := theorem4_dr_inexact_best_distortionRateFn hp hd hR_pos hR_max hδR
    hr0 hlam_pos hroot hw_eq hr_succ hn
  have hkm : k ≤ n - 1 := Nat.le_sub_one_of_lt hk_lt
  have hdiff := inexact_dr_iter_diff_le hp hd hδR hdmax hr0 hlam_pos hroot hw_eq hr_succ hkm
  have hsub_le : ((n - 1 - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hdiff_le :
      expectedDistortion p (w (n - 1)) d - expectedDistortion p (w k) d ≤
        2 * (n : ℝ) * Cδ * δ := by
    calc expectedDistortion p (w (n - 1)) d - expectedDistortion p (w k) d
        ≤ 2 * ((n - 1 - k : ℕ) : ℝ) * Cδ * δ := hdiff
      _ ≤ 2 * (n : ℝ) * Cδ * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_nn
          refine mul_le_mul_of_nonneg_right ?_ hC_pos.le
          exact mul_le_mul_of_nonneg_left hsub_le (by norm_num)
  have hterm1 : Cδ * Real.log (Fintype.card Y) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 2 * Cδ * Real.log (Fintype.card Y) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge
    linarith [show ε / 2 * (n : ℝ) = ((n : ℝ) * ε) / 2 by ring]
  have hterm2 : (2 * (n : ℝ) + 1) * Cδ * δ ≤ ε / 2 := by
    have hden_pos : 0 < 2 * (2 * (n : ℝ) + 1) * Cδ := by positivity
    calc (2 * (n : ℝ) + 1) * Cδ * δ
        ≤ (2 * (n : ℝ) + 1) * Cδ * (ε / (2 * (2 * (n : ℝ) + 1) * Cδ)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε / 2 := by field_simp [hden_pos.ne']
  calc expectedDistortion p (w (n - 1)) d - distortionRateFn p d R
      = (expectedDistortion p (w (n - 1)) d - expectedDistortion p (w k) d) +
          (expectedDistortion p (w k) d - distortionRateFn p d R) := by ring
    _ ≤ 2 * (n : ℝ) * Cδ * δ + (Cδ * Real.log (Fintype.card Y) / n + Cδ * δ) :=
        add_le_add hdiff_le hk_le
    _ = Cδ * Real.log (Fintype.card Y) / n + (2 * (n : ℝ) + 1) * Cδ * δ := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Total arithmetic operation count model for `n` outer iterations of the CBA DR algorithm on
alphabet sizes `M` and `N` with `newtonSteps` inner Newton root-finding steps per outer
iteration. -/
def drCBAOperationCount (M N n : ℕ) (newtonSteps : ℝ) : ℝ :=
  (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps))

/-- Definitional unfolding of `drCBAOperationCount`. -/
lemma drCBAOperationCount_def (M N n : ℕ) (newtonSteps : ℝ) :
    drCBAOperationCount M N n newtonSteps =
      (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps)) :=
  rfl

/-- Pointwise evaluation of `drCBAOperationCount`. -/
@[simp, grind =]
lemma drCBAOperationCount_apply (M N n : ℕ) (newtonSteps : ℝ) :
    drCBAOperationCount M N n newtonSteps =
      (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps)) :=
  rfl

/-- **Theorem 4 (`\label{thm: 4}`, arithmetic complexity)**: with $n = O((C \log N)/\varepsilon)$
outer iterations and $O(1 + |\log |\log(\varepsilon / (2C))||)$ Newton root-finding steps per
outer iteration, the total arithmetic operation count `drCBAOperationCount M N n newtonSteps`
satisfies the explicit $O\bigl(\frac{MN\log N}{\varepsilon}(1 + \log |\log \varepsilon|)\bigr)$
upper bound. -/
theorem theorem4_dr_arithmetic_complexity {C cNewton : ℝ}
    (hC : 0 < C) (hcNewton : 0 < cNewton) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M N n : ℕ) (ε newtonSteps : ℝ),
        2 ≤ N → 0 < ε → ε ≤ min (1 / 4) (C / 2) →
        (n : ℝ) ≤ (2 * C * Real.log N) / ε + 1 →
        0 ≤ newtonSteps →
        newtonSteps ≤ cNewton * (1 + abs (Real.log |Real.log (ε / (2 * C))|)) →
        drCBAOperationCount M N n newtonSteps ≤
          K * (((M : ℝ) * (N : ℝ) * Real.log N / ε) * (1 + Real.log |Real.log ε|)) := by
  let cOuter : ℝ := 4 * C + 2 / C
  let cLog : ℝ := Real.log (1 + |Real.log (2 * C)|)
  let cInner : ℝ := 1 + cNewton * (1 + max 0 cLog)
  have h2C : 0 < 2 * C := mul_pos (by norm_num) hC
  have hcOuter_pos : 0 < cOuter := by
    dsimp [cOuter]
    positivity
  have hcInner_pos : 0 < cInner := by
    have := le_max_left 0 cLog
    dsimp [cInner]
    nlinarith
  refine ⟨cOuter * cInner, mul_pos hcOuter_pos hcInner_pos, ?_⟩
  · intro M N n ε newtonSteps hN hε_pos hε_le hn hnewt_nn hnewton
    have hlog4_gt_one : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hlog_quarter : ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → 1 < |Real.log x| := by
      intro x hx_pos hx_le
      have h1 : Real.log x ≤ -Real.log 4 := by
        simpa [one_div] using Real.log_le_log hx_pos hx_le
      rw [abs_of_neg (by linarith)]
      linarith
    have hε_quarter : ε ≤ 1 / 4 := le_trans hε_le (min_le_left _ _)
    have habs_log_eps : 1 < |Real.log ε| := hlog_quarter ε hε_pos hε_quarter
    have hlog_abs_eps_pos : 0 < Real.log |Real.log ε| := Real.log_pos habs_log_eps
    have hδ_pos : 0 < ε / (2 * C) := div_pos hε_pos h2C
    have hδ_quarter : ε / (2 * C) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h2C (by norm_num)]
      linarith [le_trans hε_le (min_le_right _ _)]
    have habs_log_δ : 1 < |Real.log (ε / (2 * C))| := hlog_quarter _ hδ_pos hδ_quarter
    have hlog_abs_δ_pos : 0 < Real.log |Real.log (ε / (2 * C))| := Real.log_pos habs_log_δ
    have habs_log_δ_le :
        |Real.log (ε / (2 * C))| ≤ (1 + |Real.log (2 * C)|) * |Real.log ε| := by
      rw [Real.log_div hε_pos.ne' h2C.ne']
      have htri : |Real.log ε - Real.log (2 * C)| ≤ |Real.log ε| + |Real.log (2 * C)| :=
        abs_sub _ _
      have hmul : |Real.log (2 * C)| ≤ |Real.log (2 * C)| * |Real.log ε| :=
        le_mul_of_one_le_right (abs_nonneg _) habs_log_eps.le
      linarith
    have hlog_abs_δ_le :
        Real.log |Real.log (ε / (2 * C))| ≤ max 0 cLog + Real.log |Real.log ε| := by
      have h1 : Real.log |Real.log (ε / (2 * C))| ≤
          Real.log ((1 + |Real.log (2 * C)|) * |Real.log ε|) :=
        Real.log_le_log (by linarith) habs_log_δ_le
      rw [Real.log_mul (by linarith [abs_nonneg (Real.log (2 * C))]) (by linarith)] at h1
      exact h1.trans (add_le_add_left (le_max_right 0 cLog) _)
    have hinner_le : 1 + newtonSteps ≤ cInner * (1 + Real.log |Real.log ε|) := by
      have habs_outer : abs (Real.log |Real.log (ε / (2 * C))|) =
          Real.log |Real.log (ε / (2 * C))| :=
        abs_of_pos hlog_abs_δ_pos
      have hm0 : 0 ≤ max 0 cLog := le_max_left 0 cLog
      have hnewt : newtonSteps ≤
          cNewton * (1 + max 0 cLog) * (1 + Real.log |Real.log ε|) := by
        calc newtonSteps
            ≤ cNewton * (1 + Real.log |Real.log (ε / (2 * C))|) := by
              rwa [habs_outer] at hnewton
          _ ≤ cNewton * (1 + max 0 cLog + Real.log |Real.log ε|) :=
              mul_le_mul_of_nonneg_left (by linarith) hcNewton.le
          _ ≤ cNewton * ((1 + max 0 cLog) * (1 + Real.log |Real.log ε|)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hcNewton.le
          _ = cNewton * (1 + max 0 cLog) * (1 + Real.log |Real.log ε|) := by ring
      dsimp [cInner]
      nlinarith
    have hN_cast : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    have hlogN_ge : 1 / 2 ≤ Real.log (N : ℝ) := by
      have hlog2 : (1 : ℝ) < 2 * Real.log 2 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hle2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN_cast
      linarith
    have hn_le : (n : ℝ) ≤ (cOuter * Real.log (N : ℝ)) / ε := by
      have h1 : (1 : ℝ) ≤ ((2 * C + 2 / C) * Real.log (N : ℝ)) / ε := by
        rw [le_div_iff₀ hε_pos]
        rcases le_or_gt 1 C with hC1 | hC1
        · have hlog2 : 1 ≤ 2 * Real.log (N : ℝ) := by linarith
          have h2C_le : 2 * Real.log (N : ℝ) ≤ 2 * C * Real.log (N : ℝ) := by
            nlinarith
          have hnonneg : 0 ≤ (2 / C) * Real.log (N : ℝ) := by positivity
          linarith
        · have hC_eps : C * ε ≤ 1 / 2 := by nlinarith [le_trans hε_le (min_le_right _ _)]
          have hmul_C : C * ε ≤ C * ((2 / C) * Real.log (N : ℝ)) := by
            have hcancel : C * ((2 / C) * Real.log (N : ℝ)) = 2 * Real.log (N : ℝ) := by
              field_simp [hC.ne']
            linarith
          have hε_bound : ε ≤ (2 / C) * Real.log (N : ℝ) :=
            le_of_mul_le_mul_left hmul_C hC
          have hnonneg : 0 ≤ 2 * C * Real.log (N : ℝ) := by positivity
          linarith
      calc (n : ℝ) ≤ (2 * C * Real.log (N : ℝ)) / ε + 1 := hn
        _ ≤ (2 * C * Real.log (N : ℝ)) / ε + ((2 * C + 2 / C) * Real.log (N : ℝ)) / ε :=
            add_le_add_right h1 _
        _ = (cOuter * Real.log (N : ℝ)) / ε := by
            dsimp [cOuter]; ring
    have hMN_nonneg : 0 ≤ (M : ℝ) * (N : ℝ) := by positivity
    rw [drCBAOperationCount_apply]
    calc (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps))
        ≤ ((cOuter * Real.log (N : ℝ)) / ε) *
            ((M : ℝ) * (N : ℝ) * (cInner * (1 + Real.log |Real.log ε|))) :=
          mul_le_mul hn_le
            (mul_le_mul_of_nonneg_left hinner_le hMN_nonneg)
            (mul_nonneg hMN_nonneg (by linarith))
            (div_nonneg (mul_nonneg hcOuter_pos.le (by linarith)) hε_pos.le)
      _ = (cOuter * cInner) * (((M : ℝ) * (N : ℝ) * Real.log (N : ℝ) / ε) *
            (1 + Real.log |Real.log ε|)) := by ring

/-- **Theorem 4 (`\label{thm: 4}`, end-to-end $\varepsilon$-approximation and arithmetic
complexity)**: directly on a DR instance `(p, d, R)` with $0 < R < R(D_{\min})$ and
$2 \le |Y|$, setting $C = 2 (\sum_x p(x) \max_y d(x, y)) / R$ yields an explicit constant $K > 0$
such that for any accuracy $\varepsilon \in (0, \min\{1/4, C/2, CR\}]$, outer iteration budget
$n \in [2 C \log |Y| / \varepsilon, 2 C \log |Y| / \varepsilon + 1]$, root-finding tolerance
$\delta \le \varepsilon / (2C)$, and $O(1 + |\log |\log(\varepsilon / (2C))||)$ inner Newton
steps per iteration, some iterate $k < n$ achieves $f_D(\mathbf{w}^{(k)}) - D(R) \le \varepsilon$
with total operation count at most
$K \frac{|X| |Y| \log |Y|}{\varepsilon} (1 + \log |\log \varepsilon|)$. -/
theorem theorem4_dr_end_to_end {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {R : ℝ}
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d))
    (hcardY : 2 ≤ Fintype.card Y) {cNewton : ℝ} (hcNewton : 0 < cNewton) :
    let C : ℝ := 2 * ((∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R)
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (ε δ newtonSteps : ℝ)
        (r : ℕ → Y → ℝ) (w : ℕ → X → Y → ℝ) (lam : ℕ → ℝ),
        0 < ε → ε ≤ min (1 / 4) (min (C / 2) (C * R)) →
        (2 * C * Real.log (Fintype.card Y)) / ε ≤ n →
        (n : ℝ) ≤ (2 * C * Real.log (Fintype.card Y)) / ε + 1 →
        δ ≤ ε / (2 * C) →
        (∀ y, r 0 y = (1 : ℝ) / Fintype.card Y) →
        (∀ k, 0 < lam k) →
        (∀ k, |drRootFn p d R (r k) (lam k)| ≤ δ) →
        (∀ k, w k = gibbsChannel (r k) d (lam k)) →
        (∀ k, r (k + 1) = marginalOutput p (w k)) →
        0 ≤ newtonSteps →
        newtonSteps ≤ cNewton * (1 + abs (Real.log |Real.log (ε / (2 * C))|)) →
        (∃ k < n, expectedDistortion p (w k) d - distortionRateFn p d R ≤ ε) ∧
        drCBAOperationCount (Fintype.card X) (Fintype.card Y) n newtonSteps ≤
          K * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
            Real.log (Fintype.card Y) / ε) * (1 + Real.log |Real.log ε|)) := by
  dsimp only
  set Dsup : ℝ := ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)
  have hDsup_pos : 0 < Dsup :=
    sum_mul_sup'_pos_of_lt_rateDistortionFn_min hp hd hR_pos hR_max
  set C : ℝ := 2 * (Dsup / R)
  have hC_pos : 0 < C := mul_pos (by norm_num) (div_pos hDsup_pos hR_pos)
  obtain ⟨K, hK_pos, hcomp⟩ := theorem4_dr_arithmetic_complexity hC_pos hcNewton
  refine ⟨K, hK_pos, ?_⟩
  intro n ε δ newtonSteps r w lam hε_pos hε_le hn_lb hn_ub hδ_le
    hr0 hlam_pos hroot hw_eq hr_succ hnewt_nn hnewton
  have hε_comp : ε ≤ min (1 / 4) (C / 2) :=
    le_min (le_trans hε_le (min_le_left _ _))
      (le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_CR : ε ≤ C * R :=
    le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ_half_R : δ ≤ R / 2 := by
    have h1 : ε / (2 * C) ≤ R / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hδ_le.trans h1
  have hδR : δ < R := by linarith
  have hR_sub_ge : R / 2 ≤ R - δ := by linarith
  set Cδ : ℝ := Dsup / (R - δ)
  have hCδ_pos : 0 < Cδ := div_pos hDsup_pos (sub_pos.mpr hδR)
  have hCδ_le : Cδ ≤ C := by
    have h1 : Dsup / (R - δ) ≤ Dsup / (R / 2) :=
      div_le_div_of_nonneg_left hDsup_pos.le (by positivity) hR_sub_ge
    have h2 : Dsup / (R / 2) = C := by
      dsimp only [C]
      ring
    exact h1.trans_eq h2
  have hlogN_pos : 0 < Real.log (Fintype.card Y) := by
    have hN_ge : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hcardY
    exact Real.log_pos (by linarith)
  have hn_pos : 0 < n := by
    have hpos_real : (0 : ℝ) < n :=
      lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num) hC_pos) hlogN_pos) hε_pos) hn_lb
    exact Nat.cast_pos.mp hpos_real
  have hn_ge_Cδ : (2 * Cδ * Real.log (Fintype.card Y)) / ε ≤ n := by
    have h1 : (2 * Cδ * Real.log (Fintype.card Y)) / ε ≤
        (2 * C * Real.log (Fintype.card Y)) / ε := by
      refine div_le_div_of_nonneg_right ?_ hε_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCδ_le (by norm_num))
        hlogN_pos.le
    exact h1.trans hn_lb
  have hδ_le_Cδ : δ ≤ ε / (2 * Cδ) := by
    have h1 : ε / (2 * C) ≤ ε / (2 * Cδ) :=
      div_le_div_of_nonneg_left hε_pos.le (by positivity) (by linarith)
    exact hδ_le.trans h1
  refine ⟨?_, ?_⟩
  · exact theorem4_dr_eps_approx_best hp hd hR_pos hR_max hδR hr0 hlam_pos hroot
      hw_eq hr_succ hn_pos hε_pos hn_ge_Cδ hδ_le_Cδ
  · exact hcomp (Fintype.card X) (Fintype.card Y) n ε newtonSteps
      hcardY hε_pos hε_comp hn_ub hnewt_nn hnewton

end InexactComplexityDR

end Papers.arxiv_2305_02650

end
