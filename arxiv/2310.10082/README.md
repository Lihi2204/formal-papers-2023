# A Simple Uniformly Optimal Method without Line Search for Convex Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Auto-Conditioned Fast Gradient Method (AC-FGM) by Tianjiao Li and
Guanghui Lan (`arXiv:2310.10082` v2, compiled TeX source `arxiv_20240816.tex`).

## Source & Attribution

- **Title**: *A simple uniformly optimal method without line search for convex optimization*
- **Author(s)**: Tianjiao Li, Guanghui Lan
- **Copyright**: Copyright © 2025 Tianjiao Li, Guanghui Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.10082 (`arXiv:2310.10082v3` v2, compiled source `arxiv_20240816.tex`); DOI: https://doi.org/10.1007/s10107-025-02250-z; *Mathematical Programming* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Sections 1–3 of `arXiv:2310.10082` (`arxiv_20240816.tex`, lines 1–1424), encompassing the composite convex problem formulation, Algorithm 1 (AC-FGM), the primal-dual saddle-point reformulation on Fenchel conjugates, smooth convergence and iterate boundedness (Proposition 1, Theorem 1), fixed-$\tau$ and adaptive-$\tau$ stepsize schedules (Corollaries 1 and 2, initial perturbation, first-step line search, oracle complexity, and local smoothness), Hölder continuous subgradients across $\nu \in [0, 1]$ and three-way inexact co-coercive equivalence (Lemma 1), and uniformly optimal Hölder convergence and complexity (Proposition 2, Theorem 2, Corollary 3).
- **Out-of-scope empirical material**: Section 4 (*Numerical experiments*, `arxiv_20240816.tex` lines 1425–2056) reports empirical benchmark comparisons and numerical plots on quadratic programming, Lasso, square-root Lasso, and sparse logistic regression, and is outside the scope of this formalization.
- **Carriers**: Formulated universe-polymorphically on real inner product spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`, adding `[CompleteSpace H]` where composite proximal subproblem existence is invoked) using `TauCeti.subdifferential`, `TauCeti.fenchelConjugate`, `TauCeti.moreauYosidaResolvent`, `TauCeti.HasLipschitzGrad`, `Optimization.HasHolderGradOn`, and `Optimization.holderQuadraticScale`. All declarations reside inside `namespace Papers.arxiv_2310_10082`.

## Section-to-Module Mapping

| Source section (`arxiv_20240816.tex`) | Lean module | Principal declarations |
| :--- | :--- | :--- |
| §1 & §1.1 Problem `(1.1)`, nonsmooth `(1.2)`, smooth `(1.3)`, Hölder `(1.4)`, composite prox | `Defs.lean`, `HolderLemma.lean` | `acfgmCompositeObj`, `IsSubgradOn`, `isSubgradOn_iff_mem_subdifferential_add_charIndicator`, `acfgmProxObj`, `existsUnique_isMinOn_acfgmProxObj`, `acfgmProxStep`, `HasSubgradHolder.abs_sub_le_of_nu_zero`, `hasSubgradHolder_zero_of_lipschitz`, `hasSubgradHolder_one_iff` |
| §2 `(2.1)`, Algorithm 1 `(2.2)`–`(2.4)`, averaged iterate `(2.31)`, local smoothness $L_t$ | `Defs.lean`, `SmoothConvergence.lean` | `IsACFGMSeq`, `existsUnique_isACFGMSeq`, `acfgmAvgIterate`, `acfgmAvgIterate_jensen`, `smoothLocalLip`, `convexOn_and_hasLipschitzGrad_iff_cocoercive_sandwich` |
| §2 Saddle-point reformulation, $(1/L)$-strong convexity of $J_f$, dual Bregman prox `(2.5)`–`(2.8)` | `PrimalDual.lean` | `acfgm_saddle_point_eq`, `acfgmCompositeObj_eq_iSup_dual`, `fenchelConjugate_strongConvex_subgrad`, `conjugateBregmanDiv`, `acfgmDualProxObj`, `existsUnique_isMaxOn_acfgmDualProxObj`, `IsACFGMPrimalDualSeq`, `isACFGMSeq_iff_isACFGMPrimalDualSeq` |
| §2 Proposition 1 & Theorem 1 (smooth energy, last/averaged rates, iterate boundedness) | `SmoothConvergence.lean` | `acfgmSmoothDelta`, `acfgm_smooth_prop1`, `acfgm_smooth_energy_ineq`, `acfgm_smooth_last_iterate_le`, `acfgm_smooth_avg_iterate_le`, `acfgm_smooth_norm_z_sq_le`, `acfgm_smooth_seq_bounded` |
| §2 Fixed-$\tau$ & adaptive-$\tau$ recurrences and lower bounds | `StepsizeSchedules.lean` | `minDiv`, `runningMaxLip`, `acfgmFixedTau`, `acfgmFixedEta`, `acfgmFixedEta_lower_bound`, `acfgmAdaptiveEta`, `acfgmAdaptiveTau`, `acfgmAdaptiveEta_lower_bound`, `acfgmAdaptiveEta_one_alpha_eq_fixed` |
| §2 Corollaries 1 & 2, initial perturbation `(2.38)`, first-step line search, locally smooth remark | `SmoothCorollaries.lean` | `acfgm_smooth_cor1_last_iterate_le`, `acfgm_smooth_cor1_avg_iterate_le`, `acfgm_smooth_cor1_perturbation_rates`, `acfgm_smooth_init_linesearch_exists`, `acfgm_smooth_init_linesearch_steps_le`, `acfgm_smooth_cor1_linesearch_rates`, `acfgm_smooth_cor1_linesearch_oracle_complexity`, `acfgm_smooth_locally_smooth_cor1`, `acfgm_smooth_cor2_last_iterate_le`, `acfgm_smooth_cor2_last_iterate_le_one`, `acfgm_smooth_cor2_avg_iterate_le`, `acfgm_smooth_cor2_oracle_complexity` |
| §2 Causal smooth trajectory existence, composite witness & counterexamples | `SmoothWitnesses.lean` | `exists_isACFGMSeq_fixed_smooth`, `exists_isACFGMSeq_adaptive_smooth`, `smooth_composite_acfgm_witness`, `cor2_last_iterate_counterexample_at_one`, `cor1_linesearch_hatL_counterexample_small_gamma` |
| §3 `(3.1)`–`(3.3)` & Lemma 1 (inexact co-coercive lower bound & three-way equivalence) | `HolderLemma.lean` | `HasSubgradHolder`, `HasSubgradHolder.curvature_le`, `HasSubgradHolder.inexact_quadratic_upper`, `HasSubgradHolder.cocoercive_lower`, `HasSubgradHolder.grad_norm_sub_sq_le`, `rpow_one_add_div_two_mul_le`, `holder_three_way_equivalence`, `holderLocalLipInit` |
| §3 Perturbed smoothness $\tilde{L}_t(\epsilon)$, Proposition 2, Theorem 2 & Corollary 3 | `HolderConvergence.lean` | `holderLocalLip`, `acfgmHolderDelta`, `acfgm_holder_prop2`, `acfgm_holder_energy_ineq`, `acfgm_holder_avg_iterate_le`, `acfgm_holder_cor3_fixed_le`, `acfgm_holder_cor3_adaptive_le`, `acfgm_holder_oracle_complexity_fixed`, `acfgm_holder_oracle_complexity_adaptive`, `acfgm_holder_init_step_inv_le` |
| §3 First-step Hölder line search, causal trajectory existence & composite witnesses | `HolderWitnesses.lean` | `exists_isACFGMSeq_fixed_holder`, `exists_isACFGMSeq_adaptive_holder`, `acfgm_holder_init_linesearch_exists`, `acfgm_holder_init_linesearch_of_perturbation`, `holder_nonsmooth_composite_acfgm_witness`, `holder_weakly_smooth_composite_acfgm_witness` |

## Formalization Notes

While formalizing Tianjiao Li and Guanghui Lan, *A Simple Uniformly Optimal Method without Line Search for Convex Optimization* (`arXiv:2310.10082` v2, compiled TeX source `arxiv_20240816.tex`), we identified two boundary-case statement discrepancies in Section 2—concerning the $k = 1$ index of the adaptive-$\tau$ last-iterate bound Eq. (2.64) for $\alpha \in [0, 1)$ and the small-$\gamma$ regime $1 < \gamma < \frac{8(1 - \beta)}{5}$ of the first-step line-search running-maximum bound—which are documented below with compiled Lean counterexamples and sharp repaired bounds.

---

### 1. Adaptive-$\tau$ Last-Iterate Bound at $k = 1$ (Corollary 2, Eq. (2.64))

- **Compiled source location**: `arXiv:2310.10082` (`arxiv_20240816.tex`, Corollary 2, Eq. (2.64),
  lines 855–866).
- **Source statement**: Under the adaptive-$\tau$ stepsize policy ($\tau_1 = 0$, $\tau_2 = 1$,
  $\beta \in (0, 1 - \sqrt{6}/3]$, $\alpha \in [0, 1]$), Corollary 2 states
  $$\Psi(x_k) - \Psi(x^*) \le \frac{12 \hat{L}_k}{(\alpha k + 4 - 2\alpha)(\alpha k + 3 - 2\alpha)}
    \left[\frac{1}{\beta}\|z_0 - x^*\|^2 + \eta_2\left(\frac{5 L_1}{2} - \frac{1}{\eta_1}\right)\|z_1 - z_0\|^2\right]$$
  without restricting to $k \ge 2$.
- **Discrepancy**: For $k \ge 2$, combining $\tau_k \ge 1 + \alpha(k - 2)/2$ and
  $\eta_{k+1} \ge \frac{3 + \alpha(k - 2)}{12 \hat{L}_k}$ gives
  $(\tau_k + 1)\eta_{k+1} \ge \frac{(\alpha k + 4 - 2\alpha)(\alpha k + 3 - 2\alpha)}{24 \hat{L}_k}$,
  which yields Eq. (2.64) via the last-iterate bound of Theorem 1. At $k = 1$, however,
  $\tau_1 = 0$ and $\eta_2 = \min\{(1 - \beta)\eta_1, \frac{1}{4 L_1}\} = \frac{1}{4 \hat{L}_1}$,
  so $(\tau_1 + 1)\eta_2 = \frac{1}{4 \hat{L}_1}$ is independent of $\alpha$, giving the sharp
  $k = 1$ prefactor $2 \hat{L}_1$. Meanwhile, the displayed prefactor
  $\frac{12 \hat{L}_1}{(4 - \alpha)(3 - \alpha)}$ strictly underestimates $2 \hat{L}_1$ whenever
  $\alpha \in [0, 1)$ (for instance, at $\alpha = 0$ it equals $\hat{L}_1$).
- **Compiled Lean counterexample**: `Papers.arxiv_2310_10082.cor2_last_iterate_counterexample_at_one`
  (`SmoothWitnesses.lean`) constructs a convex $9$-smooth function $f : \mathbb{R} \to \mathbb{R}$
  (`ConvexOn ℝ Set.univ f`, `TauCeti.HasLipschitzGrad 9 f g`) with $h = 0$, $X = \mathbb{R}$,
  minimizer $x^* = 0$, $\alpha = 0$, $\beta = 1/6 \le 1 - \sqrt{6}/3$, $\eta_1 = 10$, and
  $z_0 = 1$ ($z_1 = x_1 = -9 \ne x_0$, $L_1 = \hat{L}_1 = 1$, $\eta_2 = 1/4$), satisfying every
  hypothesis of Corollary 2, for which the right-hand side of Eq. (2.64) at $k = 1$
  equals $66$ whereas $\Psi(x_1) - \Psi(x^*) = 153 / 2 = 76.5 > 66$.
- **Repaired Lean statements**:
  - `Papers.arxiv_2310_10082.acfgm_smooth_cor2_last_iterate_le` (`SmoothCorollaries.lean`) proves
    Eq. (2.64) verbatim for all $k \ge 2$ and $\alpha \in [0, 1]$.
  - `Papers.arxiv_2310_10082.acfgm_smooth_cor2_last_iterate_le_one` (`SmoothCorollaries.lean`)
    proves the sharp $k = 1$ bound with prefactor $2 \hat{L}_1$ for all $\alpha \in [0, 1]$ (which
    agrees with Eq. (2.64) at $\alpha = 1$, where $(4 - 1)(3 - 1) = 6$ and $12 / 6 = 2$).

---

### 2. First-Step Line-Search Bound on $\hat{L}_t$ for $1 < \gamma < \frac{8(1 - \beta)}{5}$

- **Compiled source location**: `arXiv:2310.10082` (`arxiv_20240816.tex`, Section 2 discussion
  after Corollary 1, lines 791–828).
- **Source statement**: Choosing $\gamma \in (1, +\infty)$ and $0 < L_0 \le L$, when the first-step
  backtracking line search terminates at some $i \ge 1$, lines 823–828 infer from
  $\frac{2}{5\gamma L} < \eta_1 \le \frac{2}{5 L_1}$ that
  $$\hat{L}_t := \max\left\{\frac{1}{4(1 - \beta)\eta_1}, L_1, \dots, L_t\right\} \le \frac{5\gamma L}{8(1 - \beta)},$$
  and substitute this bound into Corollary 1 to write prefactor
  $\frac{15\gamma L}{2 k(k + 1)\beta(1 - \beta)}$ (and $k + 3$ for $\bar{x}_k$).
- **Discrepancy**: The inequality $\frac{2}{5\gamma L} < \eta_1$ bounds the initial entry
  $\frac{1}{4(1 - \beta)\eta_1} < \frac{5\gamma L}{8(1 - \beta)}$, while $L$-smoothness bounds the
  remaining entries $L_1, \dots, L_t \le L$. Consequently,
  $\hat{L}_t \le \max\left\{\frac{5\gamma}{8(1 - \beta)}, 1\right\} L$. Because Corollary 1 allows
  any $\beta \in (0, 1 - \sqrt{6}/3]$ (so $\frac{8(1 - \beta)}{5} \ge \frac{8\sqrt{6}}{15} > 1.306$)
  and line 793 allows any $\gamma \in (1, +\infty)$, the interval
  $1 < \gamma < \frac{8(1 - \beta)}{5}$ is nonempty; on this interval
  $\frac{5\gamma L}{8(1 - \beta)} < L$, so $\hat{L}_t \le \frac{5\gamma L}{8(1 - \beta)}$ fails
  whenever $L_1 = L$.
- **Compiled Lean counterexample**:
  `Papers.arxiv_2310_10082.cor1_linesearch_hatL_counterexample_small_gamma`
  (`SmoothWitnesses.lean`) constructs a convex $9$-smooth function $f : \mathbb{R} \to \mathbb{R}$
  (`ConvexOn ℝ Set.univ f`, `TauCeti.HasLipschitzGrad 9 f g`) with $h = 0$, $X = \mathbb{R}$,
  minimizer $x^* = 0$, perturbation point $z_{-1} = 10$, initial point $z_0 = -10$,
  $L_0 = \|g(z_{-1}) - g(z_0)\| / \|z_{-1} - z_0\| = 23 / 5 \le 9 = L$,
  $\beta = 1 / 10 \le 1 - \sqrt{6}/3$, and $\gamma = 11 / 10 \in (1, +\infty)$, for which the
  first-step line search terminates at $i = 4 \ge 1$ with $L_1 = 9 = L$, giving
  $\frac{5\gamma L}{8(1 - \beta)} = \frac{55}{8} = 6.875 < 9 \le \hat{L}_1$.
- **Repaired Lean statements**:
  - `Papers.arxiv_2310_10082.acfgm_smooth_cor1_linesearch_rates` (`SmoothCorollaries.lean`) proves
    both the unconditional bound $\hat{L}_k \le \max\left\{\frac{5\gamma}{8(1 - \beta)}, 1\right\} L$
    (with corresponding $\mathcal{O}(L / k^2)$ convergence rates for all $\gamma > 1$) and the
    simplified displayed prefactor $\frac{15\gamma L}{2 k(k + 1)\beta(1 - \beta)}$ (and $k + 3$ for
    $\bar{x}_k$) whenever $\gamma \ge \frac{8(1 - \beta)}{5}$.
  - `Papers.arxiv_2310_10082.acfgm_smooth_cor1_linesearch_oracle_complexity`
    (`SmoothCorollaries.lean`) establishes the resulting $\mathcal{O}(\sqrt{L\|z_0 - x^*\|^2 / \epsilon})$
    iteration bound unconditionally for all $\gamma > 1$.
