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
# Convergence Rate and Complexity Analysis of the Constrained BA Algorithm for Rate-Distortion

This module formalizes Section 3.1 and Theorems 1 and 3 of Chen et al. (`arXiv:2305.02650v1`):
the exact and inexact $w$-step
Kullback-Leibler lower bounds and optimality under inequality distortion constraints, the exact
$r$-step Pythagorean KL identity and marginal optimality, objective monotonicity along exact CBA
iterations, the $O(1/n)$ convergence rate and asymptotic limit to the Rate-Distortion function
$R(D)$, the inexact one-step objective bound and $\varepsilon$-approximation guarantee under
root-finding tolerance $\delta$, and the $O((MN \log N / \varepsilon)(1 + \log |\log \varepsilon|))$
arithmetic operation complexity bound.

## Main declarations

- `Papers.arxiv_2305_02650.rdObjective_sub_gibbsChannel_eq`,
  `Papers.arxiv_2305_02650.inexact_rd_w_step_le`,
  `Papers.arxiv_2305_02650.lemma1_rd_w_step_isMin`,
  `Papers.arxiv_2305_02650.lemma1_rd_w_step`: exact algebraic decomposition of
  $f_R(\mathbf{w}, \mathbf{r}) - f_R(\tilde{\mathbf{w}}(\mathbf{r}, \lambda), \mathbf{r})$,
  constrained $w$-step optimality, and KL divergence lower bounds for exact and $\delta$-inexact
  multipliers (Lemma 1).
- `Papers.arxiv_2305_02650.lemma2_rd_r_step_isMin`,
  `Papers.arxiv_2305_02650.lemma2_rd_r_step`: $r$-step optimality of $\mathbf{p}\mathbf{w}$ and
  exact identity $f_R(\mathbf{w}, \mathbf{r}) - f_R(\mathbf{w}, \mathbf{p}\mathbf{w}) =
  D_{\mathrm{KL}}(\mathbf{p}\mathbf{w} \Vert \mathbf{r})$ (Lemma 2).
- `Papers.arxiv_2305_02650.lemma3_rd_step_diff`,
  `Papers.arxiv_2305_02650.lemma3_rd_monotone`: monotonic descent of $f_R(\mathbf{w}^{(n)},
  \mathbf{r}^{(n)})$ along exact CBA iterations (Lemma 3).
- `Papers.arxiv_2305_02650.theorem1_rd_one_step`,
  `Papers.arxiv_2305_02650.theorem1_rd_convergence`,
  `Papers.arxiv_2305_02650.rateDistortionFn_eq_of_isMin`,
  `Papers.arxiv_2305_02650.theorem1_rd_convergence_rateDistortionFn`,
  `Papers.arxiv_2305_02650.theorem1_rd_convergence_infoTheory`,
  `Papers.arxiv_2305_02650.theorem1_rd_tendsto`: one-step KL telescoping inequality,
  unconditional $O(1/n)$ convergence rate to $R(D)$ and `InformationTheory.rateDistortion`, and
  asymptotic convergence as $n \to \infty$ (Theorem 1).
- `Papers.arxiv_2305_02650.inexact_rd_step_diff_le`,
  `Papers.arxiv_2305_02650.theorem3_rd_inexact_one_step`,
  `Papers.arxiv_2305_02650.theorem3_rd_inexact_avg_bound`,
  `Papers.arxiv_2305_02650.theorem3_rd_inexact_best_bound`,
  `Papers.arxiv_2305_02650.theorem3_rd_inexact_bound`,
  `Papers.arxiv_2305_02650.theorem3_rd_eps_approx`,
  `Papers.arxiv_2305_02650.rdCBAOperationCount`,
  `Papers.arxiv_2305_02650.theorem3_rd_arithmetic_complexity`: inexact step and trajectory error
  bounds, $\varepsilon$-approximation guarantees, and total arithmetic operation complexity
  (Theorem 3).

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Lemma 1 (`\label{lem: 1}`, lines 822–870) & lines 1022–1031:
  `rdObjective_sub_gibbsChannel_eq`, `inexact_rd_w_step_le`, `lemma1_rd_w_step_isMin`,
  `lemma1_rd_w_step`.
- Lemma 2 (`\label{lem: 2}`, lines 882–911): `lemma2_rd_r_step_isMin`, `lemma2_rd_r_step`.
- Lemma 3 (`\label{lem: 3}`, lines 921–943): `lemma3_rd_step_diff`, `lemma3_rd_monotone`,
  `lemma3_rd_antitone`.
- Theorem 1 (`\label{thm: 1}`, lines 744–754 & 951–979): `theorem1_rd_one_step`,
  `theorem1_rd_convergence`, `rateDistortionFn_eq_of_isMin`,
  `theorem1_rd_convergence_rateDistortionFn`, `theorem1_rd_convergence_infoTheory`,
  `theorem1_rd_tendsto`.
- Theorem 3 (`\label{thm: 3}`, lines 757–766 & 1012–1129): `inexact_rd_step_diff_le`,
  `theorem3_rd_inexact_one_step`, `theorem3_rd_inexact_avg_bound`,
  `theorem3_rd_inexact_best_bound`, `theorem3_rd_inexact_bound`, `theorem3_rd_eps_approx`,
  `rdCBAOperationCount`, `theorem3_rd_arithmetic_complexity`.

## Formalization notes

In the proof of Theorem 3 (`csiam_main.tex`, lines 1054 and 1111), bounding the final iterate
$f_R(\mathbf{w}^{(n)}, \mathbf{r}^{(n)}) - f_R(\mathbf{w}^*, \mathbf{r}^*)$ by the Cesàro
average $\frac{1}{n}\sum_{k=1}^n (f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - f_R(\mathbf{w}^*,
\mathbf{r}^*))$ invokes the objective monotonicity of Lemma 3, which holds for exact updates
($\delta = 0$) but need not hold along arbitrary $\delta$-inexact trajectories. Here
`inexact_rd_step_diff_le` establishes the sharp $2 \lambda^{(k+1)} \delta$ one-step bound,
`theorem3_rd_inexact_avg_bound` and `theorem3_rd_inexact_best_bound` prove the bound
unconditionally for the Cesàro average and best iterate among the first $n$ steps, while
`theorem3_rd_inexact_bound` and `theorem3_rd_eps_approx` prove it for the final iterate under
objective descent along those $n$ steps.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory InformationTheory Finset

namespace Papers.arxiv_2305_02650

private lemma discreteKLDiv_nonneg_of_pos {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ a, 0 < q a) :
    0 ≤ discreteKLDiv p q :=
  discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one
    fun a ha0 ↦ absurd ha0 (hq_pos a).ne'

section StepIdentities

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Exact algebraic decomposition of the objective difference
$f_R(\mathbf{w}, \mathbf{r}) - f_R(\tilde{\mathbf{w}}(\mathbf{r}, \lambda), \mathbf{r})$ for any
conditional channel `w`, strictly positive probability distribution `r`, and multiplier `lam`. -/
theorem rdObjective_sub_gibbsChannel_eq {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hw : IsCondChannel w) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    (d : X → Y → ℝ) (lam : ℝ) :
    rdObjective p w r - rdObjective p (gibbsChannel r d lam) r =
      (∑ x : X, p x * discreteKLDiv (w x) (gibbsChannel r d lam x)) +
        lam * (expectedDistortion p (gibbsChannel r d lam) d - expectedDistortion p w d) := by
  let Z : X → ℝ := fun x ↦ ∑ k : Y, Real.exp (-lam * d x k) * r k
  have hZ_pos : ∀ x : X, 0 < Z x := fun x ↦ gibbsDenom_pos hr d lam x
  have hw'_pos : ∀ x : X, ∀ y : Y, 0 < gibbsChannel r d lam x y :=
    fun x y ↦ gibbsChannel_pos hr d lam x (hr_pos y)
  have hlog_gibbs : ∀ x : X, ∀ y : Y,
      Real.log (gibbsChannel r d lam x y) - Real.log (r y) = -lam * d x y - Real.log (Z x) := by
    intro x y
    rw [gibbsChannel_apply,
      Real.log_div (mul_pos (Real.exp_pos _) (hr_pos y)).ne' (hZ_pos x).ne',
      Real.log_mul (Real.exp_pos _).ne' (hr_pos y).ne', Real.log_exp]
    ring
  have hrow_gibbs : ∀ x : X,
      (∑ y : Y, gibbsChannel r d lam x y * p x *
        (Real.log (gibbsChannel r d lam x y) - Real.log (r y))) =
        -lam * (∑ y : Y, p x * gibbsChannel r d lam x y * d x y) - p x * Real.log (Z x) := by
    intro x
    have hterm : ∀ y : Y,
        gibbsChannel r d lam x y * p x * (Real.log (gibbsChannel r d lam x y) - Real.log (r y)) =
          -lam * (p x * gibbsChannel r d lam x y * d x y) -
            p x * Real.log (Z x) * gibbsChannel r d lam x y :=
      fun y ↦ by rw [hlog_gibbs x y]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (isCondChannel_gibbsChannel hr d lam x).sum_eq_one, mul_one]
  have hrow_w : ∀ x : X,
      (∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y))) =
        p x * discreteKLDiv (w x) (gibbsChannel r d lam x) -
          lam * (∑ y : Y, p x * w x y * d x y) - p x * Real.log (Z x) := by
    intro x
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    have hterm : ∀ y : Y,
        w x y * p x * (Real.log (w x y) - Real.log (r y)) =
          p x * (w x y * Real.log (w x y / gibbsChannel r d lam x y)) -
            lam * (p x * w x y * d x y) - p x * Real.log (Z x) * w x y := by
      intro y
      rcases ((hw x).nonneg y).eq_or_lt with hw0 | hw_pos
      · simp [← hw0]
      · have hlog_w : Real.log (w x y) - Real.log (r y) =
            Real.log (w x y / gibbsChannel r d lam x y) + (-lam * d x y - Real.log (Z x)) := by
          rw [Real.log_div hw_pos.ne' (hw'_pos x y).ne', ← hlog_gibbs x y]; ring
        rw [hlog_w]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, (hw x).sum_eq_one, mul_one]
  rw [rdObjective_def, rdObjective_def, expectedDistortion_def, expectedDistortion_def,
    ← Finset.sum_sub_distrib]
  simp_rw [hrow_w, hrow_gibbs]
  have hsimp : ∀ x : X,
      (p x * discreteKLDiv (w x) (gibbsChannel r d lam x) -
        lam * (∑ y : Y, p x * w x y * d x y) - p x * Real.log (Z x)) -
      (-lam * (∑ y : Y, p x * gibbsChannel r d lam x y * d x y) - p x * Real.log (Z x)) =
        p x * discreteKLDiv (w x) (gibbsChannel r d lam x) +
          lam * ((∑ y : Y, p x * gibbsChannel r d lam x y * d x y) -
            (∑ y : Y, p x * w x y * d x y)) := fun x ↦ by ring
  simp_rw [hsimp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Inexact $w$-step Kullback-Leibler lower bound (`csiam_main.tex`, line 1030): when `0 ≤ lam`,
`expectedDistortion p w d ≤ D`, and `|rdRootFn p d D r lam| ≤ δ`, the objective drop from `w` to
`gibbsChannel r d lam` is bounded below by
`discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) - lam * δ`. -/
theorem inexact_rd_w_step_le {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D lam δ : ℝ} (hdist : expectedDistortion p w d ≤ D)
    (hlam : 0 ≤ lam) (hroot : |rdRootFn p d D r lam| ≤ δ) :
    discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) - lam * δ ≤
      rdObjective p w r - rdObjective p (gibbsChannel r d lam) r := by
  have hkl := discreteKLDiv_sum_le hp hw fun x y _ ↦ gibbsChannel_pos hr d lam x (hr_pos y)
  have hroot_lb : -δ ≤ rdRootFn p d D r lam := (abs_le.mp hroot).1
  rw [rdRootFn_def] at hroot_lb
  have hdiff_ge : -δ ≤ expectedDistortion p (gibbsChannel r d lam) d - expectedDistortion p w d :=
    by linarith
  have hmul_ge : -lam * δ ≤
      lam * (expectedDistortion p (gibbsChannel r d lam) d - expectedDistortion p w d) := by
    calc -lam * δ = lam * (-δ) := by ring
      _ ≤ lam * (expectedDistortion p (gibbsChannel r d lam) d - expectedDistortion p w d) :=
          mul_le_mul_of_nonneg_left hdiff_ge hlam
  rw [rdObjective_sub_gibbsChannel_eq hw hr hr_pos d lam]
  linarith

/-- **Lemma 1 (`\label{lem: 1}`, optimality under inequality distortion constraint)**:
For a fixed strictly positive distribution `r`, if `0 ≤ lam` solves `rdRootFn p d D r lam = 0`,
then `gibbsChannel r d lam` minimizes `rdObjective p · r` among all conditional channels `w`
with `expectedDistortion p w d ≤ D` and satisfies the KL divergence lower bound. -/
theorem lemma1_rd_w_step_isMin {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D lam : ℝ} (hdist : expectedDistortion p w d ≤ D)
    (hlam : 0 ≤ lam) (hroot : rdRootFn p d D r lam = 0) :
    rdObjective p (gibbsChannel r d lam) r ≤ rdObjective p w r ∧
      discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) ≤
        rdObjective p w r - rdObjective p (gibbsChannel r d lam) r := by
  have hkl_le := inexact_rd_w_step_le hp hw hr hr_pos hdist hlam (by rw [hroot, abs_zero])
  rw [mul_zero, sub_zero] at hkl_le
  have hkl_nn := discreteKLDiv_nonneg_of_pos (isProbDist_marginalOutput hp hw)
    (isProbDist_marginalOutput hp (isCondChannel_gibbsChannel hr d lam))
    (marginalOutput_pos_of_pos hp fun x y ↦ gibbsChannel_pos hr d lam x (hr_pos y))
  exact ⟨by linarith, hkl_le⟩

/-- **Lemma 1**: For a fixed strictly positive distribution `r`, if `lam` solves
`rdRootFn p d D r lam = 0` and `w` satisfies `expectedDistortion p w d = D`, then
`discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) ≤
rdObjective p w r - rdObjective p (gibbsChannel r d lam) r`. -/
theorem lemma1_rd_w_step {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D lam : ℝ} (hdist : expectedDistortion p w d = D)
    (hroot : rdRootFn p d D r lam = 0) :
    discreteKLDiv (marginalOutput p w) (marginalOutput p (gibbsChannel r d lam)) ≤
      rdObjective p w r - rdObjective p (gibbsChannel r d lam) r := by
  have hkl := discreteKLDiv_sum_le hp hw fun x y _ ↦ gibbsChannel_pos hr d lam x (hr_pos y)
  rw [rdRootFn_def, sub_eq_zero] at hroot
  rw [rdObjective_sub_gibbsChannel_eq hw hr hr_pos d lam, hroot, hdist, sub_self, mul_zero,
    add_zero]
  exact hkl

/-- **Lemma 2**: For a fixed channel `w` and strictly positive `r`,
$f_R(\mathbf{w}, \mathbf{r}) - f_R(\mathbf{w}, \mathbf{p}\mathbf{w}) =
D_{\mathrm{KL}}(\mathbf{p}\mathbf{w} \Vert \mathbf{r})$. -/
theorem lemma2_rd_r_step {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hr_pos : ∀ y, 0 < r y) :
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

/-- **Lemma 2 (`\label{lem: 2}`, optimality of `marginalOutput p w`)**:
For a fixed conditional channel `w` and strictly positive probability distribution `r`,
$f_R(\mathbf{w}, \mathbf{p}\mathbf{w}) \le f_R(\mathbf{w}, \mathbf{r})$. -/
theorem lemma2_rd_r_step_isMin {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y) :
    rdObjective p w (marginalOutput p w) ≤ rdObjective p w r := by
  have heq := lemma2_rd_r_step (p := p) (w := w) hr_pos
  have hkl_nn := discreteKLDiv_nonneg_of_pos (isProbDist_marginalOutput hp hw) hr hr_pos
  linarith

/-- If `wStar` is a global minimizer of `rdObjective p · (marginalOutput p ·)` among conditional
channels with `expectedDistortion p · d ≤ D`, then `rateDistortionFn p d D` equals
`rdObjective p wStar (marginalOutput p wStar)`. -/
theorem rateDistortionFn_eq_of_isMin {p : X → ℝ} {d : X → Y → ℝ} {D : ℝ}
    (hp : IsProbDist p) {wStar : X → Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D)
    (hmin : ∀ w : X → Y → ℝ, IsCondChannel w → expectedDistortion p w d ≤ D →
      rdObjective p wStar (marginalOutput p wStar) ≤ rdObjective p w (marginalOutput p w)) :
    rateDistortionFn p d D = rdObjective p wStar (marginalOutput p wStar) := by
  refine le_antisymm (rateDistortionFn_le_of_feasible hp hwStar hdistStar) ?_
  rw [rateDistortionFn_def]
  refine le_csInf ⟨rdObjective p wStar (marginalOutput p wStar), wStar, hwStar, hdistStar, rfl⟩ ?_
  rintro v ⟨w, hw, hdist, rfl⟩
  exact hmin w hw hdist

end StepIdentities

section ExactConvergenceRD

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Quantitative two-KL-term objective drop between consecutive exact CBA iterations
$(\mathbf{w}^{(n)}, \mathbf{r}^{(n)})$ and $(\mathbf{w}^{(n+1)}, \mathbf{r}^{(n+1)})$. -/
theorem lemma3_rd_step_diff {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    rdObjective p (cbaRDChannel hp hD_min hD_max (n + 1)) (cbaRDMarginal hp hD_min hD_max (n + 1)) -
      rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max n) ≤
      -discreteKLDiv (cbaRDMarginal hp hD_min hD_max (n + 1))
          (cbaRDMarginal hp hD_min hD_max (n + 2)) -
        discreteKLDiv (cbaRDMarginal hp hD_min hD_max (n + 1))
          (cbaRDMarginal hp hD_min hD_max n) := by
  have hw_step := lemma1_rd_w_step hp
    (isCondChannel_cbaRDChannel hp hD_min hD_max n)
    (isProbDist_cbaRDMarginal hp hD_min hD_max (n + 1))
    (cbaRDMarginal_pos hp hD_min hD_max (n + 1))
    (expectedDistortion_cbaRDChannel hp hD_min hD_max n)
    (rdRootFn_rdExactMultiplier_eq_zero hp
      (isProbDist_cbaRDMarginal hp hD_min hD_max (n + 1))
      (cbaRDMarginal_pos hp hD_min hD_max (n + 1)) hD_min hD_max)
  have hr_step := lemma2_rd_r_step (p := p) (w := cbaRDChannel hp hD_min hD_max n)
    (cbaRDMarginal_pos hp hD_min hD_max n)
  rw [← cbaRDMarginal_succ hp hD_min hD_max n] at hr_step
  change discreteKLDiv (marginalOutput p (cbaRDChannel hp hD_min hD_max n))
      (marginalOutput p (cbaRDChannel hp hD_min hD_max (n + 1))) ≤
    rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max (n + 1)) -
      rdObjective p (cbaRDChannel hp hD_min hD_max (n + 1))
        (cbaRDMarginal hp hD_min hD_max (n + 1)) at hw_step
  rw [← cbaRDMarginal_succ hp hD_min hD_max n,
    ← cbaRDMarginal_succ hp hD_min hD_max (n + 1)] at hw_step
  linarith

/-- **Lemma 3**: The objective value $f_R(\mathbf{w}^{(n)}, \mathbf{r}^{(n)})$
is monotonically non-increasing along exact CBA iterations. -/
theorem lemma3_rd_monotone {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    rdObjective p (cbaRDChannel hp hD_min hD_max (n + 1)) (cbaRDMarginal hp hD_min hD_max (n + 1)) ≤
      rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max n) := by
  have hstep := lemma3_rd_step_diff hp hD_min hD_max n
  have hkl_nn : ∀ i j : ℕ, 0 ≤ discreteKLDiv (cbaRDMarginal hp hD_min hD_max i)
      (cbaRDMarginal hp hD_min hD_max j) := fun i j ↦
    discreteKLDiv_nonneg_of_pos (isProbDist_cbaRDMarginal hp hD_min hD_max i)
      (isProbDist_cbaRDMarginal hp hD_min hD_max j) (cbaRDMarginal_pos hp hD_min hD_max j)
  linarith [hkl_nn (n + 1) (n + 2), hkl_nn (n + 1) n]

/-- Global antitone property of `n ↦ rdObjective p (cbaRDChannel ... n) (cbaRDMarginal ... n)`. -/
theorem lemma3_rd_antitone {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    Antitone fun n : ℕ ↦
      rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max n) :=
  antitone_nat_of_succ_le (lemma3_rd_monotone hp hD_min hD_max)

/-- One-step KL telescoping bound for Theorem 1 (`csiam_main.tex`, line 956): for any feasible
channel `wStar` with `expectedDistortion p wStar d ≤ D` and `rStar = marginalOutput p wStar`,
$f_R(\mathbf{w}^{(n)}, \mathbf{r}^{(n)}) - f_R(\mathbf{w}^*, \mathbf{r}^*) \le
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(n)}) -
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(n+1)})$. -/
theorem theorem1_rd_one_step {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d)
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    (n : ℕ) :
    rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max n) -
      rdObjective p wStar rStar ≤
      discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max n) -
        discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max (n + 1)) := by
  have hw_step := inexact_rd_w_step_le hp hwStar
    (isProbDist_cbaRDMarginal hp hD_min hD_max n) (cbaRDMarginal_pos hp hD_min hD_max n)
    hdistStar (cbaRDMultiplier_pos hp hD_min hD_max n).le
    (by
      have hroot0 : rdRootFn p d D (cbaRDMarginal hp hD_min hD_max n)
          (cbaRDMultiplier hp hD_min hD_max n) = 0 :=
        rdRootFn_rdExactMultiplier_eq_zero hp (isProbDist_cbaRDMarginal hp hD_min hD_max n)
          (cbaRDMarginal_pos hp hD_min hD_max n) hD_min hD_max
      rw [hroot0, abs_zero])
  rw [mul_zero, sub_zero] at hw_step
  change discreteKLDiv (marginalOutput p wStar)
      (marginalOutput p (cbaRDChannel hp hD_min hD_max n)) ≤
    rdObjective p wStar (cbaRDMarginal hp hD_min hD_max n) -
      rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max n) at hw_step
  rw [← hrStar, ← cbaRDMarginal_succ hp hD_min hD_max n] at hw_step
  have hr_step := lemma2_rd_r_step (p := p) (w := wStar) (cbaRDMarginal_pos hp hD_min hD_max n)
  rw [← hrStar] at hr_step
  linarith

/-- **Theorem 1**: For any feasible reference `(wStar, rStar)` with
`expectedDistortion p wStar d ≤ D` and `rStar = marginalOutput p wStar`, the exact CBA RD
iterates satisfy the $O(1/n)$ upper bounds
$$f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - f_R(\mathbf{w}^*, \mathbf{r}^*) \le
\frac{D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(0)})}{n} \le \frac{\log |Y|}{n}$$
for every $n \ge 1$ (`0 < n`), and when `(wStar, rStar)` is globally optimal the difference is
also nonnegative. -/
theorem theorem1_rd_convergence {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d)
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    {n : ℕ} (hn : 0 < n) :
    rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) - rdObjective p wStar rStar ≤
      discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max 0) / n ∧
    rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) - rdObjective p wStar rStar ≤
      Real.log (Fintype.card Y) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrStar_prob : IsProbDist rStar := hrStar ▸ isProbDist_marginalOutput hp hwStar
  have hsum_le :
      (∑ k ∈ Finset.range n,
        (rdObjective p (cbaRDChannel hp hD_min hD_max k) (cbaRDMarginal hp hD_min hD_max k) -
          rdObjective p wStar rStar)) ≤
        discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max 0) := by
    calc (∑ k ∈ Finset.range n,
          (rdObjective p (cbaRDChannel hp hD_min hD_max k) (cbaRDMarginal hp hD_min hD_max k) -
            rdObjective p wStar rStar))
        ≤ ∑ k ∈ Finset.range n,
            (discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max k) -
              discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦
            theorem1_rd_one_step hp hD_min hD_max hwStar hdistStar hrStar k
      _ = discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max 0) -
            discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max n) :=
          Finset.sum_range_sub' (fun k ↦ discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max k)) n
      _ ≤ discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max 0) := by
          have hkl_nn := discreteKLDiv_nonneg_of_pos hrStar_prob
            (isProbDist_cbaRDMarginal hp hD_min hD_max n) (cbaRDMarginal_pos hp hD_min hD_max n)
          linarith
  have hmono_sum :
      (n : ℝ) *
        (rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
          (cbaRDMarginal hp hD_min hD_max (n - 1)) - rdObjective p wStar rStar) ≤
        ∑ k ∈ Finset.range n,
          (rdObjective p (cbaRDChannel hp hD_min hD_max k) (cbaRDMarginal hp hD_min hD_max k) -
            rdObjective p wStar rStar) := by
    have hconst :
        (n : ℝ) *
          (rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
            (cbaRDMarginal hp hD_min hD_max (n - 1)) - rdObjective p wStar rStar) =
          ∑ _k ∈ Finset.range n,
            (rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
              (cbaRDMarginal hp hD_min hD_max (n - 1)) - rdObjective p wStar rStar) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [hconst]
    exact Finset.sum_le_sum fun k hk ↦ sub_le_sub_right
      (lemma3_rd_antitone hp hD_min hD_max (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) _
  have hbound1 :
      rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) - rdObjective p wStar rStar ≤
        discreteKLDiv rStar (cbaRDMarginal hp hD_min hD_max 0) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm]; exact hmono_sum.trans hsum_le
  have hinit_le := discreteKLDiv_uniform_le_log_card hrStar_prob
  exact ⟨hbound1, hbound1.trans (div_le_div_of_nonneg_right hinit_le hn_pos.le)⟩

/-- **Theorem 1 (`\label{thm: 1}`, convergence to $R(D)$)**: for every $n \ge 1$, the exact CBA RD
iterates satisfy
$$0 \le f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - R(D) \le \frac{\log |Y|}{n}.$$ -/
theorem theorem1_rd_convergence_rateDistortionFn {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d)
    {n : ℕ} (hn : 0 < n) :
    0 ≤ rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) - rateDistortionFn p d D ∧
    rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) - rateDistortionFn p d D ≤
      Real.log (Fintype.card Y) / n := by
  obtain ⟨wStar, hwStar, hdistStar, hrd_eq, _⟩ := rateDistortionFn_attained hp d hD_min.le
  refine ⟨?_, ?_⟩
  · have hle_marg := lemma2_rd_r_step_isMin hp
      (isCondChannel_cbaRDChannel hp hD_min hD_max (n - 1))
      (isProbDist_cbaRDMarginal hp hD_min hD_max (n - 1))
      (cbaRDMarginal_pos hp hD_min hD_max (n - 1))
    have hrd_le := rateDistortionFn_le_of_feasible hp
      (isCondChannel_cbaRDChannel hp hD_min hD_max (n - 1))
      (expectedDistortion_cbaRDChannel hp hD_min hD_max (n - 1)).le
    linarith
  · rw [← hrd_eq]
    exact (theorem1_rd_convergence hp hD_min hD_max hwStar hdistStar rfl hn).2

/-- Canonical `InformationTheory.rateDistortion` corollary of Theorem 1: for every $n \ge 1$,
$$0 \le f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - I_{\mathrm{RD}}(p, d, D) \le
\frac{\log |Y|}{n}.$$ -/
theorem theorem1_rd_convergence_infoTheory {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d)
    {n : ℕ} (hn : 0 < n) :
    0 ≤ rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) -
        InformationTheory.rateDistortion hp.toPMF d D ∧
    rdObjective p (cbaRDChannel hp hD_min hD_max (n - 1))
        (cbaRDMarginal hp hD_min hD_max (n - 1)) -
        InformationTheory.rateDistortion hp.toPMF d D ≤
      Real.log (Fintype.card Y) / n := by
  rw [← rateDistortionFn_eq_rateDistortion hp d D]
  exact theorem1_rd_convergence_rateDistortionFn hp hD_min hD_max hn

/-- Asymptotic convergence of the exact CBA RD iterates to $R(D)$ as $n \to \infty$. -/
theorem theorem1_rd_tendsto {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    Filter.Tendsto
      (fun n : ℕ ↦
        rdObjective p (cbaRDChannel hp hD_min hD_max n) (cbaRDMarginal hp hD_min hD_max n))
      Filter.atTop (nhds (rateDistortionFn p d D)) := by
  have hh : Filter.Tendsto
      (fun n : ℕ ↦ rateDistortionFn p d D + Real.log (Fintype.card Y) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (rateDistortionFn p d D)) := by
    simpa using tendsto_const_nhds.add
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Fintype.card Y))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh ?_ ?_
  · intro n
    exact sub_nonneg.mp
      (theorem1_rd_convergence_rateDistortionFn hp hD_min hD_max (Nat.succ_pos n)).1
  · intro n
    exact sub_le_iff_le_add'.mp
      (theorem1_rd_convergence_rateDistortionFn hp hD_min hD_max (Nat.succ_pos n)).2

end ExactConvergenceRD

section InexactComplexityRD

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Every marginal `r k` in an inexact CBA RD sequence initialized at `1 / |Y|` with
`w k = gibbsChannel (r k) d (lam k)` and `r (k + 1) = marginalOutput p (w k)` is a strictly
positive probability distribution. -/
lemma isProbDist_and_pos_inexactRDMarginal {p : X → ℝ} (hp : IsProbDist p)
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

/-- One-step objective difference bound for inexact CBA RD iterations: when
`|rdRootFn p d D (r k) (lam k)| ≤ δ` and `0 ≤ lam k` for all `k`,
$f_R(\mathbf{w}^{(k+1)}, \mathbf{r}^{(k+1)}) - f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) \le
2 \lambda^{(k+1)} \delta$. -/
theorem inexact_rd_step_diff_le {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    (k : ℕ) :
    rdObjective p (w (k + 1)) (r (k + 1)) - rdObjective p (w k) (r k) ≤ 2 * lam (k + 1) * δ := by
  have hrk := isProbDist_and_pos_inexactRDMarginal hp hr0 hw_eq hr_succ k
  have hrk1 := isProbDist_and_pos_inexactRDMarginal hp hr0 hw_eq hr_succ (k + 1)
  have hwk : IsCondChannel (w k) := hw_eq k ▸ isCondChannel_gibbsChannel hrk.1 d (lam k)
  have hsub := rdObjective_sub_gibbsChannel_eq (p := p) hwk hrk1.1 hrk1.2 d (lam (k + 1))
  rw [← hw_eq (k + 1)] at hsub
  have hkl_sum_nn : 0 ≤ ∑ x : X, p x * discreteKLDiv (w k x) (w (k + 1) x) := by
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) ?_
    rw [hw_eq (k + 1)]
    exact discreteKLDiv_nonneg_of_pos (hwk x)
      (isCondChannel_gibbsChannel hrk1.1 d (lam (k + 1)) x)
      fun y ↦ gibbsChannel_pos hrk1.1 d (lam (k + 1)) x (hrk1.2 y)
  have hk_ub : expectedDistortion p (w k) d ≤ D + δ := by
    have h := (abs_le.mp (hroot k)).2
    rw [rdRootFn_def, ← hw_eq k] at h; linarith
  have hk1_lb : D - δ ≤ expectedDistortion p (w (k + 1)) d := by
    have h := (abs_le.mp (hroot (k + 1))).1
    rw [rdRootFn_def, ← hw_eq (k + 1)] at h; linarith
  have hmul_ge : -2 * lam (k + 1) * δ ≤
      lam (k + 1) * (expectedDistortion p (w (k + 1)) d - expectedDistortion p (w k) d) := by
    calc -2 * lam (k + 1) * δ = lam (k + 1) * (-2 * δ) := by ring
      _ ≤ lam (k + 1) * (expectedDistortion p (w (k + 1)) d - expectedDistortion p (w k) d) :=
          mul_le_mul_of_nonneg_left (by linarith) (hlam_nonneg (k + 1))
  have hr_step := lemma2_rd_r_step (p := p) (w := w k) hrk.2
  rw [← hr_succ k] at hr_step
  have hr_kl_nn := discreteKLDiv_nonneg_of_pos hrk1.1 hrk.1 hrk.2
  linarith

/-- One-step KL telescoping bound for inexact CBA RD iterations (`csiam_main.tex`, line 1040):
when `|rdRootFn p d D (r k) (lam k)| ≤ δ` and `0 ≤ lam k`,
$f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - f_R(\mathbf{w}^*, \mathbf{r}^*) \le
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k)}) -
D_{\mathrm{KL}}(\mathbf{r}^* \Vert \mathbf{r}^{(k+1)}) + \delta \lambda^{(k)}$. -/
theorem theorem3_rd_inexact_one_step {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    (k : ℕ) :
    rdObjective p (w k) (r k) - rdObjective p wStar rStar ≤
      discreteKLDiv rStar (r k) - discreteKLDiv rStar (r (k + 1)) + δ * lam k := by
  have hrk := isProbDist_and_pos_inexactRDMarginal hp hr0 hw_eq hr_succ k
  have hw_step := inexact_rd_w_step_le hp hwStar hrk.1 hrk.2 hdistStar (hlam_nonneg k) (hroot k)
  rw [← hw_eq k, ← hr_succ k, ← hrStar] at hw_step
  have hr_step := lemma2_rd_r_step (p := p) (w := wStar) hrk.2
  rw [← hrStar] at hr_step
  linarith [show lam k * δ = δ * lam k by ring]

/-- Unconditional Cesàro-average bound for inexact CBA RD iterations (`csiam_main.tex`,
line 1056): for every $n \ge 1$,
$$\frac{1}{n} \sum_{k=0}^{n-1}
\bigl(f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - f_R(\mathbf{w}^*, \mathbf{r}^*)\bigr) \le
\frac{\log |Y| + \delta \sum_{k=0}^{n-1} \lambda^{(k)}}{n}.$$ -/
theorem theorem3_rd_inexact_avg_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.range n, (rdObjective p (w k) (r k) - rdObjective p wStar rStar)) / n ≤
      (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrStar_prob : IsProbDist rStar := hrStar ▸ isProbDist_marginalOutput hp hwStar
  have hrn := isProbDist_and_pos_inexactRDMarginal hp hr0 hw_eq hr_succ n
  have hr0_eq : r 0 = fun _ : Y ↦ (1 : ℝ) / Fintype.card Y := funext hr0
  have hsum_le :
      (∑ k ∈ Finset.range n, (rdObjective p (w k) (r k) - rdObjective p wStar rStar)) ≤
        Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k := by
    calc (∑ k ∈ Finset.range n, (rdObjective p (w k) (r k) - rdObjective p wStar rStar))
        ≤ ∑ k ∈ Finset.range n,
            (discreteKLDiv rStar (r k) - discreteKLDiv rStar (r (k + 1)) + δ * lam k) :=
          Finset.sum_le_sum fun k _ ↦
            theorem3_rd_inexact_one_step hp hr0 hlam_nonneg hroot hw_eq hr_succ
              hwStar hdistStar hrStar k
      _ = (∑ k ∈ Finset.range n,
            (discreteKLDiv rStar (r k) - discreteKLDiv rStar (r (k + 1)))) +
            δ * ∑ k ∈ Finset.range n, lam k := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = discreteKLDiv rStar (r 0) - discreteKLDiv rStar (r n) +
            δ * ∑ k ∈ Finset.range n, lam k := by
          rw [Finset.sum_range_sub' (fun k ↦ discreteKLDiv rStar (r k)) n]
      _ ≤ Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k := by
          have hinit : discreteKLDiv rStar (r 0) ≤ Real.log (Fintype.card Y) := by
            rw [hr0_eq]; exact discreteKLDiv_uniform_le_log_card hrStar_prob
          have hkl_nn := discreteKLDiv_nonneg_of_pos hrStar_prob hrn.1 hrn.2
          linarith
  exact div_le_div_of_nonneg_right hsum_le hn_pos.le

/-- Unconditional best-iterate bound for inexact CBA RD iterations: among the first $n \ge 1$
iterates, there exists $k < n$ achieving
$$f_R(\mathbf{w}^{(k)}, \mathbf{r}^{(k)}) - f_R(\mathbf{w}^*, \mathbf{r}^*) \le
\frac{\log |Y| + \delta \sum_{k=0}^{n-1} \lambda^{(k)}}{n}.$$ -/
theorem theorem3_rd_inexact_best_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    {n : ℕ} (hn : 0 < n) :
    ∃ k < n,
      rdObjective p (w k) (r k) - rdObjective p wStar rStar ≤
        (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg := theorem3_rd_inexact_avg_bound hp hr0 hlam_nonneg hroot hw_eq hr_succ
    hwStar hdistStar hrStar hn
  by_contra hno
  push Not at hno
  have hgt_sum :
      (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n * n <
        ∑ k ∈ Finset.range n, (rdObjective p (w k) (r k) - rdObjective p wStar rStar) := by
    have hconst :
        (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n * n =
          ∑ _k ∈ Finset.range n,
            (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne') fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [div_mul_cancel₀ _ hn_pos.ne'] at hgt_sum
  have hsum_le := (div_le_div_iff_of_pos_right hn_pos).mp havg
  linarith

/-- Per-iteration upper bound for Theorem 3 (`csiam_main.tex`, lines 1054–1056): when objective
descent holds up to iterate `n - 1` (`0 < n`),
$$f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - f_R(\mathbf{w}^*, \mathbf{r}^*) \le
\frac{\log |Y| + \delta \sum_{k=0}^{n-1} \lambda^{(k)}}{n}.$$ -/
theorem theorem3_rd_inexact_bound {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    {n : ℕ} (hn : 0 < n)
    (hmono : ∀ k < n - 1, rdObjective p (w (n - 1)) (r (n - 1)) ≤ rdObjective p (w k) (r k)) :
    rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar ≤
      (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg := theorem3_rd_inexact_avg_bound hp hr0 hlam_nonneg hroot hw_eq hr_succ
    hwStar hdistStar hrStar hn
  have hle_avg :
      rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar ≤
        (∑ k ∈ Finset.range n, (rdObjective p (w k) (r k) - rdObjective p wStar rStar)) / n := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    have hconst :
        (n : ℝ) * (rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar) =
          ∑ _k ∈ Finset.range n,
            (rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)) with rfl | hlt
    · exact le_rfl
    · linarith [hmono k hlt]
  exact hle_avg.trans havg

/-- **Theorem 3 (`\label{thm: 3}`, $\varepsilon$-approximation)**: if $\lambda^{(k)} \le C$
($C > 0$), $(2 \log |Y|) / \varepsilon \le n$ ($n \ge 1$), $\delta \le \varepsilon / (2C)$, and
objective descent holds along the first $n$ steps, then
$f_R(\mathbf{w}^{(n-1)}, \mathbf{r}^{(n-1)}) - f_R(\mathbf{w}^*, \mathbf{r}^*) \le \varepsilon$. -/
theorem theorem3_rd_eps_approx {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D δ C ε : ℝ} {r : ℕ → Y → ℝ} {w : ℕ → X → Y → ℝ} {lam : ℕ → ℝ}
    (hr0 : ∀ y, r 0 y = (1 : ℝ) / Fintype.card Y)
    (hlam_nonneg : ∀ k, 0 ≤ lam k)
    (hlam_le : ∀ k, lam k ≤ C)
    (hC : 0 < C)
    (hroot : ∀ k, |rdRootFn p d D (r k) (lam k)| ≤ δ)
    (hw_eq : ∀ k, w k = gibbsChannel (r k) d (lam k))
    (hr_succ : ∀ k, r (k + 1) = marginalOutput p (w k))
    {wStar : X → Y → ℝ} {rStar : Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdistStar : expectedDistortion p wStar d ≤ D) (hrStar : rStar = marginalOutput p wStar)
    {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (hn_ge : (2 * Real.log (Fintype.card Y)) / ε ≤ n)
    (hδ_le : δ ≤ ε / (2 * C))
    (hmono : ∀ k < n - 1, rdObjective p (w (n - 1)) (r (n - 1)) ≤ rdObjective p (w k) (r k)) :
    rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar ≤ ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound := theorem3_rd_inexact_bound hp hr0 hlam_nonneg hroot hw_eq hr_succ
    hwStar hdistStar hrStar hn hmono
  have hδ_nonneg : 0 ≤ δ := (abs_nonneg _).trans (hroot 0)
  have hsum_lam : (∑ k ∈ Finset.range n, lam k) ≤ (n : ℝ) * C :=
    (Finset.sum_le_sum fun k _ ↦ hlam_le k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hterm1 : Real.log (Fintype.card Y) / n ≤ ε / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h1 : 2 * Real.log (Fintype.card Y) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_ge
    linarith [show ε / 2 * (n : ℝ) = ((n : ℝ) * ε) / 2 by ring]
  have hterm2 : (δ * ∑ k ∈ Finset.range n, lam k) / n ≤ ε / 2 := by
    have hmul : δ * (∑ k ∈ Finset.range n, lam k) ≤ (ε / (2 * C)) * ((n : ℝ) * C) :=
      mul_le_mul hδ_le hsum_lam
        (Finset.sum_nonneg fun k _ ↦ hlam_nonneg k) (div_nonneg hε.le (by linarith))
    have hcancel : (ε / (2 * C)) * ((n : ℝ) * C) = (ε / 2) * n := by field_simp [hC.ne']
    rw [div_le_iff₀ hn_pos]; linarith
  calc rdObjective p (w (n - 1)) (r (n - 1)) - rdObjective p wStar rStar
      ≤ (Real.log (Fintype.card Y) + δ * ∑ k ∈ Finset.range n, lam k) / n := hbound
    _ = Real.log (Fintype.card Y) / n + (δ * ∑ k ∈ Finset.range n, lam k) / n := add_div _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Total arithmetic operation count model for `n` outer iterations of the CBA RD algorithm on
alphabet sizes `M` and `N` with `newtonSteps` inner Newton root-finding steps per outer
iteration (`csiam_main.tex`, line 1123). -/
def rdCBAOperationCount (M N n : ℕ) (newtonSteps : ℝ) : ℝ :=
  (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps))

/-- Definitional unfolding of `rdCBAOperationCount`. -/
lemma rdCBAOperationCount_def (M N n : ℕ) (newtonSteps : ℝ) :
    rdCBAOperationCount M N n newtonSteps =
      (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps)) :=
  rfl

/-- Pointwise evaluation of `rdCBAOperationCount`. -/
@[simp, grind =]
lemma rdCBAOperationCount_apply (M N n : ℕ) (newtonSteps : ℝ) :
    rdCBAOperationCount M N n newtonSteps =
      (n : ℝ) * ((M : ℝ) * (N : ℝ) * (1 + newtonSteps)) :=
  rfl

/-- **Theorem 3 (`\label{thm: 3}`, arithmetic complexity)**: with $n = O((\log N)/\varepsilon)$
outer iterations and $O(1 + |\log |\log(\varepsilon / (2C))||)$ Newton root-finding steps per
outer iteration, the total arithmetic operation count `rdCBAOperationCount M N n newtonSteps`
satisfies the explicit $O\bigl(\frac{MN\log N}{\varepsilon}(1 + \log |\log \varepsilon|)\bigr)$
upper bound. -/
theorem theorem3_rd_arithmetic_complexity {C cNewton : ℝ}
    (hC : 0 < C) (hcNewton : 0 < cNewton) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M N n : ℕ) (ε newtonSteps : ℝ),
        2 ≤ N → 0 < ε → ε ≤ min (1 / 4) (C / 2) →
        (n : ℝ) ≤ (2 * Real.log N) / ε + 1 →
        0 ≤ newtonSteps →
        newtonSteps ≤ cNewton * (1 + abs (Real.log |Real.log (ε / (2 * C))|)) →
        rdCBAOperationCount M N n newtonSteps ≤
          K * (((M : ℝ) * (N : ℝ) * Real.log N / ε) * (1 + Real.log |Real.log ε|)) := by
  let cLog : ℝ := Real.log (1 + |Real.log (2 * C)|)
  let cInner : ℝ := 1 + cNewton * (1 + max 0 cLog)
  have h2C : 0 < 2 * C := mul_pos (by norm_num) hC
  refine ⟨3 * cInner, by have := le_max_left 0 cLog; dsimp [cInner]; nlinarith, ?_⟩
  · intro M N n ε newtonSteps hN hε_pos hε_le hn hnewt_nn hnewton
    have hlog4_gt_one : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hlog_quarter : ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → 1 < |Real.log x| := fun x hx_pos hx_le ↦ by
      have h1 : Real.log x ≤ -Real.log 4 := by simpa [one_div] using Real.log_le_log hx_pos hx_le
      rw [abs_of_neg (by linarith)]; linarith
    have hε_quarter : ε ≤ 1 / 4 := le_trans hε_le (min_le_left _ _)
    have habs_log_eps : 1 < |Real.log ε| := hlog_quarter ε hε_pos hε_quarter
    have hlog_abs_eps_pos : 0 < Real.log |Real.log ε| := Real.log_pos habs_log_eps
    have hδ_quarter : ε / (2 * C) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h2C (by norm_num)]; linarith [le_trans hε_le (min_le_right _ _)]
    have habs_log_δ : 1 < |Real.log (ε / (2 * C))| :=
      hlog_quarter _ (div_pos hε_pos h2C) hδ_quarter
    have hlog_abs_δ_pos : 0 < Real.log |Real.log (ε / (2 * C))| := Real.log_pos habs_log_δ
    have habs_log_δ_le : |Real.log (ε / (2 * C))| ≤ (1 + |Real.log (2 * C)|) * |Real.log ε| := by
      rw [Real.log_div hε_pos.ne' h2C.ne']
      have htri := abs_sub (Real.log ε) (Real.log (2 * C))
      have hmul := le_mul_of_one_le_right (abs_nonneg (Real.log (2 * C))) habs_log_eps.le
      linarith
    have hlog_abs_δ_le :
        Real.log |Real.log (ε / (2 * C))| ≤ max 0 cLog + Real.log |Real.log ε| := by
      have h1 := Real.log_le_log (by linarith) habs_log_δ_le
      rw [Real.log_mul (by linarith [abs_nonneg (Real.log (2 * C))]) (by linarith)] at h1
      exact h1.trans (add_le_add_left (le_max_right 0 cLog) _)
    have hinner_le : 1 + newtonSteps ≤ cInner * (1 + Real.log |Real.log ε|) := by
      have habs_outer := abs_of_pos hlog_abs_δ_pos
      have hm0 : 0 ≤ max 0 cLog := le_max_left 0 cLog
      have hnewt :
          newtonSteps ≤ cNewton * (1 + max 0 cLog) * (1 + Real.log |Real.log ε|) := by
        calc newtonSteps
            ≤ cNewton * (1 + Real.log |Real.log (ε / (2 * C))|) := by
              rwa [habs_outer] at hnewton
          _ ≤ cNewton * (1 + max 0 cLog + Real.log |Real.log ε|) :=
              mul_le_mul_of_nonneg_left (by linarith) hcNewton.le
          _ ≤ cNewton * ((1 + max 0 cLog) * (1 + Real.log |Real.log ε|)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hcNewton.le
          _ = cNewton * (1 + max 0 cLog) * (1 + Real.log |Real.log ε|) := by ring
      dsimp [cInner]; nlinarith
    have hlogN_ge : 1 / 2 ≤ Real.log (N : ℝ) := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hle2 := Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hN)
      linarith
    have hn_le : (n : ℝ) ≤ (3 * Real.log (N : ℝ)) / ε := by
      have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
      linarith [show (2 * Real.log (N : ℝ)) / ε + Real.log (N : ℝ) / ε =
        (3 * Real.log (N : ℝ)) / ε by ring]
    have hMN_nonneg : 0 ≤ (M : ℝ) * (N : ℝ) := by positivity
    rw [rdCBAOperationCount_apply]
    refine (mul_le_mul hn_le (mul_le_mul_of_nonneg_left hinner_le hMN_nonneg)
      (mul_nonneg hMN_nonneg (by linarith)) (div_nonneg (by linarith) hε_pos.le)).trans_eq
      (by ring)

end InexactComplexityRD

end Papers.arxiv_2305_02650

end
