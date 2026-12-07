# Local Convergence of an Inexact Proximal Algorithm for Weakly Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of `arXiv:2308.02014v1` (*"Local convergence of an inexact proximal algorithm for weakly convex functions"*), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies identified in `main.tex` (`arXiv:2308.02014v1`), together with compiling Lean counterexamples on canonical spaces in [`Papers.arxiv_2308_02014.Errata`](Papers/arxiv_2308_02014/Errata.lean) and repaired formalizations in [`Papers.arxiv_2308_02014`](Papers/arxiv_2308_02014/).

### 1. Strict Contraction Quantifier on Diagonal Pairs (`x = y`)

- **Source location (`arXiv:2308.02014v1`)**: `main.tex`, Section 3, Theorem 3.1 (`\label{pointfixedtheorem}`, lines 199–206).
- **Note**: Theorem 3.1 states:
  > Let $(X,d)$ be a nonempty complete metric space and let $\Phi:X\to X$ be a strict contraction, i.e.,
  > $$d(\Phi(x),\Phi(y))<\theta d(x,y)\quad\forall x,y\in X\quad\mbox{with}\quad 0<\theta<1.$$
  > Then $\Phi$ has a unique fixed point, $\Phi(z)=z$.

  Because the quantifier ranges over all $x, y \in X$ without excluding $x = y$ (or using non-strict inequality $\le$), instantiating $y = x$ yields $0 = d(\Phi(x), \Phi(x)) < \theta d(x, x) = 0$. Consequently, no mapping $\Phi : X \to X$ on any nonempty metric space satisfies the literal condition.
- **Lean counterexample**:
  - `Papers.arxiv_2308_02014.erratum_theorem_3_1_vacuous` proves `¬ (∀ x y : X, dist (Φ x) (Φ y) < θ * dist x y)` for every nonempty metric space `(X, d)`, every `Φ : X → X`, and every `θ : ℝ`.
  - `Papers.arxiv_2308_02014.erratum_theorem_3_1_concrete_witness` exhibits `Φ : ℝ → ℝ := fun x ↦ x / 2` and `θ = 3 / 4`, which satisfy `0 < θ < 1`, `Φ 0 = 0`, and `dist (Φ x) (Φ y) < θ * dist x y` for all `x ≠ y`, while failing `∀ x y : ℝ, dist (Φ x) (Φ y) < θ * dist x y`.
- **Amended statements**: `Papers.arxiv_2308_02014.banach_fixed_point` (using `dist (Φ x) (Φ y) ≤ θ * dist x y` with `0 ≤ θ < 1`) and `Papers.arxiv_2308_02014.banach_fixed_point_lt` (requiring `x ≠ y` in the strict inequality with `0 < θ < 1`).

### 2. Local vs. Global Weak Convexity in Existence and Convergence Results

- **Source location (`arXiv:2308.02014v1`)**: `main.tex`, Section 3, Lemma 3.1 (`\label{mainlemma}`, line 210); Section 4, standing assumptions (line 379), Proposition 4.1 (`\label{welldefinedness}`, line 410), and Theorem 4.1 (`\label{maintheorem}`, line 470).
- **Note**: In Section 2, Proposition `\label{Mainprop}` (line 180) explicitly assumes that $f$ is $\rho$-weakly convex on all of $\mathbb{R}^n$. In Sections 3 and 4, however, Lemma 3.1, the standing assumptions of Section 4, Proposition 4.1, and Theorem 4.1 assume only that $f$ is $\rho$-weakly convex on a subset $U \subset \mathbb{R}^n$ with $\bar{x} \in \operatorname{dom} f \cap U$, while invoking Proposition `\label{Mainprop}` on $f$ in the proof of Lemma 3.1 (line 246).

  Because the Moreau envelope $e_\lambda f(x) = \inf_{y \in \mathbb{R}^n} \{f(y) + \frac{1}{2\lambda}\|y - x\|^2\}$ and proximal mapping $P_\lambda f(x) = \operatorname{argmin}_{y \in \mathbb{R}^n} \{f(y) + \frac{1}{2\lambda}\|y - x\|^2\}$ minimize globally over $\mathbb{R}^n$, assuming $\rho$-weak convexity only on an open neighborhood $U$ of $\bar{x}$ (even when $f$ is convex on $U$ and $e_\gamma f$ is convex on $B[\bar{x}, \delta]$) does not guarantee that $P_\lambda f(x)$ agrees with the Algorithm 1 update $y = z - \gamma(\lambda - \gamma)^{-1}(x - z)$ or remains in $B[\bar{x}, \beta]$.
- **Lean counterexample**: `Papers.arxiv_2308_02014.erratumLocalWCFun` and `Papers.arxiv_2308_02014.erratum_local_weak_convexity_counterexample` on `EuclideanSpace ℝ (Fin 1)` construct the globally continuous, proper, bounded-below functional
  $$f(y) = \max\bigl(-20,\, \min\bigl(0,\, -20(y_1 - 9)\bigr)\bigr)$$
  with $\bar{x} = 0$, $U = B(0, 9)$, $\rho = 1/10$, $\delta = 1$, $\gamma = 1$, $\lambda = 3$, $\sigma = 1/25$, and $\beta = 1/10$. On $U$, $f$ vanishes identically (hence is convex and $(1/10)$-weakly convex on $U$ with $0 \in \partial f(0)$), and on $B[0, 1]$, $e_1 f \equiv 0$ is convex. All parameter bounds $0 < 2\gamma < \lambda < 1/\rho$, $\sigma < 2/L^2$, and $0 < \beta < \min\{\delta, \frac{\delta}{\sigma}(1 - \sqrt{\kappa})\}$ hold. Yet at $x = 0 \in B[0, \beta]$:
  - the unique solution $z \in B[0, 1]$ to $z = x - (\lambda - \gamma)\nabla e_\gamma f(z)$ is $z = 0$, giving $y = 0 \in B[0, \beta]$;
  - the true global proximal point is $P_3 f(0) = 10 \notin B[0, \beta]$ (with objective value $-10/3 < 0 = f(0)$), so $y \neq P_3 f(0)$ and the constant Algorithm 1 sequence $x^k = 0, z^k = 0$ fails $x^{k+1} = P_\lambda f(x^k)$.
- **Amended statements**: `Papers.arxiv_2308_02014.lemma_3_1`, `Papers.arxiv_2308_02014.proposition_4_1`, `Papers.arxiv_2308_02014.lemma_4_1_real`, `Papers.arxiv_2308_02014.lemma_4_1`, `Papers.arxiv_2308_02014.theorem_4_1`, and `Papers.arxiv_2308_02014.theorem_4_2` assume global $\rho$-weak convexity `NonsmoothOptimization.IsErealWeaklyConvex ρ f`, matching Proposition `\label{Mainprop}`.

## Source & Attribution

- **Title**: *Local convergence of an inexact proximal algorithm for weakly convex functions*
- **Author(s)**: Valdines Leite de Sousa Junior, Lucas Vidal de Meireles, Samara Costa Lima, Gilson do Nascimento Silva
- **Copyright**: Copyright © 2023 Valdines Leite de Sousa Junior, Lucas Vidal de Meireles, Samara Costa Lima, Gilson do Nascimento Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02014 (`arXiv:2308.02014v1`, formalized version `arXiv:2308.02014v1`, submitted 2023-08-03); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, lemmas, theorems, remarks, and examples in `main.tex` (`arXiv:2308.02014v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Two discrepancies in the source wording are amended in the formalized statements and documented with compiling Lean counterexamples on canonical spaces in `## Formalization Notes` and [Errata.lean](Papers/arxiv_2308_02014/Errata.lean):
1. Theorem 3.1 states the strict contraction condition $d(\Phi(x), \Phi(y)) < \theta d(x, y)$ over all $x, y \in X$ without excluding $x = y$; `banach_fixed_point` and `banach_fixed_point_lt` provide the repaired non-strict and distinct-point formulations.
2. Lemma 3.1, Proposition 4.1, and Theorem 4.1 state $\rho$-weak convexity of $f$ only on a subset $U \subset \mathbb{R}^n$, whereas the global Moreau envelope and proximal mapping require global $\rho$-weak convexity on $\mathbb{R}^n$ as in Proposition 2.1; the formalized convergence and complexity theorems assume global $\rho$-weak convexity (`NonsmoothOptimization.IsErealWeaklyConvex ρ f`).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers.arxiv_2308_02014`](Papers/arxiv_2308_02014/) | Re-exports all paper modules |
| Section 2: Preliminaries & Weak Convexity | [`Papers.arxiv_2308_02014.Preliminaries`](Papers/arxiv_2308_02014/Preliminaries.lean) | `effectiveDomain`, `IsStationary`, `moreauEnvelope_eq_sInf`, `proximalMap_mem_argmin`, `subdifferential_convex_coincidence`, `subdifferential_contDiff_one_coincidence`, `isWeaklyConvex_three_way_equiv`, `dc_decomposition`, `proposition_2_1_global`, `proposition_2_1` |
| Section 3: Existence Result | [`Papers.arxiv_2308_02014.Existence`](Papers/arxiv_2308_02014/Existence.lean) | `banach_fixed_point`, `banach_fixed_point_lt`, `lemma31L`, `lemma31Kappa`, `lemma_3_1` |
| Section 4: Algorithm 1 & Local Convergence | [`Papers.arxiv_2308_02014.Convergence`](Papers/arxiv_2308_02014/Convergence.lean) | `IsAlgo1Sequence`, `exists_uniform_sigma_beta`, `existsUnique_algo1Sequence`, `algo1_step_spec`, `proposition_4_1`, `convexOn_moreauEnvelope_step`, `lemma_4_1`, `lemma_4_1_real`, `lemma_4_2`, `lemma_4_3_ereal`, `lemma_4_3`, `theorem_4_1` |
| Section 4: Local Convexity Remarks, Example 4.1 & Complexity | [`Papers.arxiv_2308_02014.ComplexityAndExamples`](Papers/arxiv_2308_02014/ComplexityAndExamples.lean) | `remark_4_1_monotone_gradient`, `remark_4_1_convexOn_moreauEnvelope`, `remark_4_1_convex`, `remark_4_2_lipschitz_localization_monotone`, `remark_4_2_lipschitz_localization_nhds`, `example41Fun`, `example_4_1`, `example_4_1_lipschitz_localization`, `example_4_1_joint_nonvacuity_witness`, `lemma_4_4`, `theorem_4_2` |
| Formalization notes Counterexamples | [`Papers.arxiv_2308_02014.Errata`](Papers/arxiv_2308_02014/Errata.lean) | `erratum_theorem_3_1_vacuous`, `erratum_theorem_3_1_concrete_witness`, `erratumLocalWCFun`, `erratum_local_weak_convexity_counterexample` |
