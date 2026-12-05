# Universal Approximation of Parametric Optimization via Neural Networks with Piecewise Linear Policy Approximation

- **Authors**: Hyunglip Bae, Jang Ho Kim, and Woo Chang Kim
- **Source**: `arXiv:2308.10534v1` (`https://arxiv.org/abs/2308.10534`)

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, constructions,
examples, lemmas, propositions, corollaries, and theorems of `arXiv:2308.10534v1` (*Universal
Approximation of Parametric Optimization via Neural Networks with Piecewise Linear Policy
Approximation*), placed inside `namespace Papers.arxiv_2308_10534` and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 2 through 5 contain all theoretical definitions and results of the paper:
- **Section 2 (`Defs.lean`)**: Parametric optimization formulation $\min_{x \in C(\theta)} f(x, \theta)$,
  optimal value function $f^\ast(\theta)$ (`optimalValue`), optimal policy correspondence
  $C^\ast(\theta)$ (`optimalPolicy`), Hausdorff upper and lower hemicontinuity of correspondences
  (`IsUpperHemicontinuousAt`, `IsLowerHemicontinuousAt`, `IsContinuousCorrespondenceAt`,
  `IsUpperHemicontinuousOn`, `IsLowerHemicontinuousOn`, `IsContinuousCorrespondenceOn`,
  Definition 2.1), the single-hidden-layer Universal Approximation Theorem on
  compact subsets of Euclidean space (`thm_uni`, Theorem 2.1), Berge's Maximum
  Theorem (`thm_max_at`, `thm_max`, Theorem 2.2), and the standing compactness
  and continuity assumptions (`SatisfiesStandingAssumptions`, `IsOptimalTrainingData`).
- **Section 3 (`PiecewiseLinear.lean` and `Convergence.lean`)**:
  - Continuity of single-valued upper hemicontinuous correspondences and unique optimal policies
    (`cor_sing_continuous`, `cor_sing_continuous_optimalPolicy`, `cor_sing`, Corollary 3.1).
  - Continuous selections (`IsSelectionOn`, `IsSelection`, Definition 3.1) and
    existence of continuous selections on arbitrary parameter sets $\Theta \subseteq \mathbb{R}^k$
    for nonempty compact convex-valued continuous correspondences, proved via minimum-norm
    projection, parallelogram uniqueness, and Berge's Maximum Theorem (`thm_max`), applied to the
    optimal policy correspondence under the standing assumptions
    (`exists_continuous_selection_of_convex_continuousCorrespondenceOn`, `pro_sel`, Proposition 3.1).
  - Example 3.1 (`ex1Obj`, `ex1Feasible`, `ex1ParamSet`, `ex1_optimalPolicy_of_lt_one`,
    `ex1_optimalPolicy_of_eq_one`, `ex1_optimalPolicy_of_gt_one`,
    `ex1_not_isLowerHemicontinuousAt_one`, `ex1_not_exists_continuous_selection`),
    showing a convex parametric optimization problem whose optimal policy correspondence fails lower
    hemicontinuity at $\theta = 1$ and admits no continuous selection.
  - Simplicial triangulations (`IsSimplicialTriangulation`), affine barycentric coordinates
    (`barycentricWeights`), simplexwise affine policy interpolants (`simplexPolicyApprox`), and the
    global piecewise linear policy approximation $\hat{x}$ (`piecewiseLinearPolicyApprox`), together
    with the finite closed pasting lemma on $\mathbb{R}^k$ (`lem_con`, Lemma 3.1)
    and the well-definedness and continuity of $\hat{x}$ on $\Theta$ (`thm_con`, Theorem 3.1).
  - Example 3.2 (`ex2Obj`, `ex2Feasible`, `ex2_optimalValue`, `ex2_optimalPolicy`,
    `ex2_midpoint_suboptimality`), demonstrating why convex combinations of optimal
    policies can fail to converge to $f^\ast(\theta)$ as simplex diameter vanishes when $f$ is
    non-convex in $x$.
  - $\varepsilon$-infeasibility and $\varepsilon$-suboptimality (`IsEpsInfeasible`,
    `IsEpsSuboptimal`, Definition 3.2), compactness of $\mathrm{Conv}(A)$ for
    compact $A \subseteq \mathbb{R}^n$ via Carathéodory's theorem (`lem_main`, Lemma 3.2), universal $\varepsilon$-infeasibility (under
    $\mathrm{Conv}(C^\ast(\theta)) \subseteq C(\theta)$) and $\varepsilon$-suboptimality (when
    $f(x, \theta) = f^\ast(\theta)$ for all $x \in \mathrm{Conv}(C^\ast(\theta))$) of
    $\hat{x}(\theta)$ as the maximum simplex diameter $\bar{\delta}$ tends to zero
    (`thm_main_infeasible`, `thm_main_suboptimal`, `thm_main`, Theorem 3.2), and
    the explicit convergence of $\hat{x}$ on Example 3.1 (`ex1PiecewiseLinear_mem_feasible`,
    `ex1PiecewiseLinear_eps_suboptimal`, `ex1PiecewiseLinearObj_eq_ex1Obj`,
    `ex1OptimalVal_eq_optimalValue`, `ex1PiecewiseLinear_isEpsSuboptimal`).
  - Sampling functions and stable sampling functions (`IsSamplingFun`, `IsStableSamplingFun`,
    Definition 3.3), Example 3.3 (`ex3Obj`, `ex3Feasible`,
    `not_exists_isStableSamplingFun_ex3`) exhibiting an upper hemicontinuous optimal
    policy correspondence with no stable sampling function, and the convergence theorem for
    non-convex objectives under stable sampling (`thm_sta`, `thm_main_of_isStableSamplingFun`,
    Theorem 3.3).
- **Section 4 (`Suitability.lean` and `Generalization.lean`)**:
  - Suitability of neural networks as approximations of the piecewise linear policy approximation
    $\hat{x}$ (`thm_nn`, Theorem 4.1), showing that any continuous estimator $h$
    within $\delta$ of an $(\varepsilon / 2)$-infeasible and $(\varepsilon / 2)$-suboptimal policy
    $\hat{x}(\theta)$ yields an $\varepsilon$-infeasible and $\varepsilon$-suboptimal solution.
  - Section 4.1 statistical learning framework (`Suitability.lean`): squared Euclidean loss
    (`squaredLoss`), empirical loss (`empiricalLoss`), uniform and general expected loss
    (`uniformExpectedLoss`, `expectedLoss`), generalization error $\mathcal{G}(\mathcal{H})$
    (`generalizationError`, `probGeneralizationError`), multi-layer arbitrary-width vector-valued
    depth-$L$ ReLU networks (`reluMultiLayerStep`, `ReluNetWeights`, `reluNetVecEval`,
    `reluNetEval`, `reluNetClass`, `squaredLossClass`), the counterexample to the literal unscaled
    quadratic-loss bound in Theorem 4.2 for $n = k = 1$, $L = 1$, $B_0 = 1$, $B_1 = 10$
    (`thm_ge_counterexample`, `counterexample_ball_eq_reluNetClass`, documented in `## Formalization Notes`),
    and the repaired multi-layer, arbitrary-width, vector-valued Theorem 4.2 (`thm_ge`, in `Generalization.lean`), proved via layer-wise $\ell_1$ peeling,
    coordinate-wise squared-loss contraction, rational-weight density, and symmetrization from
    `PaperLib.Probability.EmpiricalProcess.Symmetrization`.
  - Section 4.2 approximation error $\mathcal{A}(\mathcal{H}) = \inf_{h \in \mathcal{H}} L_D(h)$
    (`approximationError`, `approximationError_eq_zero_of_mem`,
    `eps_infeasible_suboptimal_of_realize_target`).
- **Section 5 (`Feasibility.lean`)**:
  - Closed and relatively closed correspondences (`IsClosedCorrespondence`,
    `IsRelClosedCorrespondence`) and upper hemicontinuity of the intersection $C_1 \cap C_2$ of an
    upper hemicontinuous compact-valued correspondence with a closed (or relatively closed)
    correspondence (`lem_sub_rel_at`, `lem_sub_at`, `lem_sub`, Lemma 5.1).
  - The $\gamma$-suboptimal policy correspondence
    $C^\gamma(\theta) = \{x \in C(\theta) \mid |f(x, \theta) - f^\ast(\theta)| \le \gamma\}$
    (`suboptimalPolicy`), its nonemptiness, compactness, and upper hemicontinuity (`pro_sub_at`,
    `pro_sub`, Proposition 5.1), and the convergence of piecewise linear policy
    approximations trained on suboptimal data (`thm_sub_infeasible`, `thm_sub_suboptimal`,
    `thm_sub`, `thm_sub_piecewiseLinear`, Theorem 5.1).
  - Convexity of optimal and $\gamma$-suboptimal policy sets for convex parametric problems
    (`convex_optimalPolicy_of_convexOn`, `convex_suboptimalPolicy_of_convexOn`), parametric linear
    and quadratic programming objectives and tightened linear constraint sets (`lpObjective`,
    `qpObjective`, `perturbedLinearFeasible`, `convex_perturbedLinearFeasible`), and exact feasibility restoration under constraint tightening where the margin
    $t$ dominates the row $\ell_1$-norm perturbation $(\sum_j |A_{i,j}|)\varepsilon \le t$
    (`lp_feasible_of_tightened_eps_infeasible`).

Section 6 (*Conclusion*) is a non-mathematical summary paragraph containing no definitions or
claims.

## Module Structure

- `Papers/arxiv_2308_10534.lean`: Root umbrella module importing all six leaf modules.
- `Papers/arxiv_2308_10534/Defs.lean`: Section 2 preliminaries and core definitions for Sections 3
  and 5.
- `Papers/arxiv_2308_10534/PiecewiseLinear.lean`: Section 3 selection theory, Example 3.1, and
  continuity of the piecewise linear policy approximation (Corollary 3.1, Proposition 3.1,
  Lemma 3.1, Theorem 3.1).
- `Papers/arxiv_2308_10534/Convergence.lean`: Section 3 convergence of the piecewise linear policy
  approximation and stable sampling (Examples 3.2 and 3.3, Lemma 3.2, Theorems 3.2 and 3.3).
- `Papers/arxiv_2308_10534/Suitability.lean`: Section 4 suitability of neural networks (Theorem 4.1),
  Section 4.1 loss/network definitions and Theorem 4.2 counterexample, and Section 4.2 approximation
  error.
- `Papers/arxiv_2308_10534/Generalization.lean`: Section 4.1 repaired multi-layer, arbitrary-width,
  vector-valued generalization error and empirical Rademacher complexity theorem (Theorem 4.2).
- `Papers/arxiv_2308_10534/Feasibility.lean`: Section 5 practical relaxation via $\gamma$-suboptimal
  policies and constraint tightening for convex, linear, and quadratic programming (Lemma 5.1,
  Proposition 5.1, Theorem 5.1).

## Formalization Notes

This document records a mathematical discrepancy identified in the compiled source of
`arXiv:2308.10534v1` (*Universal Approximation of Parametric Optimization via Neural Networks with
Piecewise Linear Policy Approximation*, Hyunglip Bae, Jang Ho Kim, Woo Chang Kim) during Lean 4
formalization, together with its formal counterexample (`Papers/arxiv_2308_10534/Suitability.lean`)
and amended statement (`Papers/arxiv_2308_10534/Generalization.lean`).

---

### 1. Theorem 4.2 (`\label{thm_ge}`, `UAPO.tex` lines 590–592, 630–649): Quadratic-Loss Lipschitz Scaling in the Generalization Bound

### Location in `arXiv:2308.10534v1`

- Section 4 (*Suitability of Neural Networks*), architecture definition (`UAPO.tex` lines 590–592)
  and Section 4.1 (*Generalization Error*), Theorem 4.2 (`\label{thm_ge}`, `UAPO.tex` lines
  630–649).

### Statement in the Source Paper

In Section 4 (`UAPO.tex` lines 590–592) and Section 4.1 (`UAPO.tex` lines 630–649), the authors
consider multi-layer, arbitrary-width, vector-valued depth-$L$ feedforward ReLU neural networks
$h(\theta) = h^L \in \mathbb{R}^n$ defined recursively from $h^0 = \theta \in \mathbb{R}^k$ by
$h^l = \mathrm{ReLU}(W^l h^{l-1})$ ($l = 1, \dots, L$), in the hypothesis class $\mathcal{H}^L$
satisfying input bound $\|\theta\| \le B_0$ and weight matrix norm bounds $\|W^l\|_\infty \le B_l$
(row-$\ell_1$ norm $\max_i \sum_j |W^l_{i,j}| \le B_l$). With $m$ i.i.d. training samples
$T \sim P^{\otimes m}$ from parameter distribution $P$, target policy $x^\ast(\theta) \in
\mathbb{R}^n$, and squared Euclidean loss $\ell(h(\theta), x^\ast(\theta)) = \|h(\theta) -
x^\ast(\theta)\|^2$, Theorem 4.2 cites Shultzman et al. (`arXiv:2304.09802`) and asserts that

$$\mathcal{G}(\mathcal{H}^L) \le \frac{2 \prod_{l=0}^L B_l}{\sqrt{m}}.$$

### Note

The bound $\frac{2 \prod_{l=0}^L B_l}{\sqrt{m}}$ scales linearly in $M := \prod_{l=0}^L B_l$,
matching a **$1$-Lipschitz** scalar loss composed with $\mathcal{H}^L$ (for which every output
coordinate satisfies $|h(\theta(\omega))_r| \le M$). For the squared Euclidean loss
$\ell(y, x^\ast) = \|y - x^\ast\|^2$, the loss grows quadratically in $M$ (with coordinate-wise
Lipschitz constant $2(M + B^\ast)$ on $\|y\|_\infty \le M$ and $\|x^\ast\| \le B^\ast$), so the
literal linear-in-$M$ bound fails even in the $1$-dimensional, $1$-layer, width-$1$, $x^\ast \equiv
0$ special case.

Specifically, for $n = k = 1$, $L = 1$, layer widths $w = (1, 1)$, $m = 1$, $B_0 = 1$, and
$B_1 = 10$, take the two-point sample space $\Omega = \mathrm{Bool} = \{\mathrm{false},
\mathrm{true}\}$ with uniform distribution $P$, $\theta(\mathrm{false}) = 0$, $\theta(\mathrm{true})
= 1$ (so $\|\theta(\omega)\| \le B_0 = 1$), feasible set $C(\theta) = \{0\} \subset \mathbb{R}^1$,
objective $f(x, \theta) = \|x\|^2$, unique optimal policy $x^\ast(\omega) = 0$, and the $1$-layer
ReLU network class $\mathcal{H}^1 = \{h_w \mid |w| \le B_1\}$ where
$h_w(\omega) = \mathrm{ReLU}(w \, \theta(\omega))$. The squared loss of $h_w$ is $0$ at
$\omega = \mathrm{false}$ and $\mathrm{ReLU}(w)^2$ at $\omega = \mathrm{true}$. The uniform
expected loss of $h_{10}$ is $\frac{1}{2} B_1^2 = 50$, whereas for $m = 1$ sample at
$\omega = \mathrm{false}$ the empirical loss of $h_{10}$ is $0$ (and at $\omega = \mathrm{true}$ the
zero-weight network $h_0$ achieves difference $0$), so the generalization error over $\Omega$ is

$$\mathcal{G}(\mathcal{H}^1) = \frac{1}{2}\left(\frac{1}{2} B_1^2 - 0\right) + \frac{1}{2}(0) =
\frac{B_1^2}{4} = 25,$$

whereas the paper's stated bound evaluates to

$$\frac{2 \prod_{l=0}^1 B_l}{\sqrt{m}} = 2 B_0 B_1 = 20 < 25 = \mathcal{G}(\mathcal{H}^1).$$

### Formal Counterexample and Amended Theorem

- **Compiling Counterexample (`Papers.arxiv_2308_10534.thm_ge_counterexample` and
  `Papers.arxiv_2308_10534.counterexample_ball_eq_reluNetClass` in
  `Papers/arxiv_2308_10534/Suitability.lean`)**:
  Instantiates $\Omega = \mathrm{Bool}$, $n = k = 1$, $L = 1$, $w = (1, 1)$, $m = 1$, $B_0 = 1$,
  $B_1 = 10$, $\theta(\mathrm{false}) = 0$, $\theta(\mathrm{true}) = 1$, $f(x, \theta) = \|x\|^2$,
  $C(\theta) = \{0\}$, $x^\ast(\omega) = 0$ (satisfying `SatisfiesStandingAssumptions f Set.univ Θ C`,
  $\|\theta(\omega)\| \le B_0$, and $B_l \ge 0$), identifies the counterexample ball literally with
  `reluNetClass 1 (fun _ ↦ 1) ![1, 10] counterexampleParam`, and proves under the squared Euclidean
  loss $\ell(y, x^\ast) = \|y - x^\ast\|^2$ that
  $$\mathcal{G}(\mathcal{H}_2) = \mathcal{G}(\mathcal{H}^1) = 25 > 20 = \frac{2 (B_0 B_1)}{\sqrt{1}}.$$
- **Amended Statement (`Papers.arxiv_2308_10534.thm_ge` in
  `Papers/arxiv_2308_10534/Generalization.lean`)**:
  For an arbitrary probability measure $P$ on parameter space $\Omega$, sample size $m > 0$, network
  depth $L$, arbitrary layer widths $w : \mathrm{Fin}\,(L + 1) \to \mathbb{N}$ (input dimension
  $k = w_0$, output dimension $n = w_L$), nonnegative bounds $B_0, \dots, B_L$ with
  $\|\theta(\omega)\| \le B_0$ and $\|W^l\|_\infty = \max_i \sum_j |W^l_{i,j}| \le B_l$, and any
  measurable bounded target policy $x^\ast : \Omega \to \mathbb{R}^n$ with
  $\|x^\ast(\omega)\| \le B^\ast$, letting $M := \prod_{l=0}^L B_l$, both the generalization error
  $\mathcal{G}(\mathcal{H}^L)$ under the squared Euclidean loss
  $\ell(h(\theta), x^\ast(\theta)) = \|h(\theta) - x^\ast(\theta)\|^2$ and twice the empirical
  Rademacher complexity $2 \widehat{\mathfrak{R}}_T(\ell \circ \mathcal{H}^L)$ satisfy the
  width-independent $O(1 / \sqrt{m})$ bound:
  $$\mathcal{G}(\mathcal{H}^L) \le \frac{4 n (M + B^\ast) 2^L M}{\sqrt{m}}, \qquad
    2 \widehat{\mathfrak{R}}_T(\ell \circ \mathcal{H}^L) \le
      \frac{4 n (M + B^\ast) 2^L M}{\sqrt{m}}.$$

## Source & Attribution

- **Title**: Universal Approximation of Parametric Optimization via Neural Networks with Piecewise
  Linear Policy Approximation
- **Authors / Creators**: Hyunglip Bae, Jang Ho Kim, Woo Chang Kim
- **Copyright Notice**: Copyright © 2023 Hyunglip Bae, Jang Ho Kim, Woo Chang Kim
- **Source URI**: https://arxiv.org/abs/2308.10534 (`arXiv:2308.10534v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical license deed: https://creativecommons.org/licenses/by/4.0/
  - Full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Warranty Disclaimer**: Consistent with Section 5 of the `CC BY 4.0` legal code, the original
  work is provided without warranties of any kind ("as-is" and "as-available", see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2308_10534.lean` constitute
  an AI-generated Lean 4 formalization and accompanying documentation adapted from the arXiv
  preprint `arXiv:2308.10534v1`. Mathematical definitions, examples, lemmas, propositions,
  corollaries, theorems, and proofs have been translated into Lean 4 on canonical `Mathlib` and
  `PaperLib` carriers.
- **Non-Endorsement Notice**: Nothing in this adaptation constitutes or may be construed as
  permission to assert or imply that the original authors or licensors are connected with, sponsor,
  or endorse this Lean 4 formalization.
