# Orbital Lipschitzian Mappings and Semigroup Actions on Metric Spaces (`arXiv:2306.14303`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Orbital Lipschitzian mappings and semigroup actions on metric spaces*
- **Author(s)**: Rafael Espínola, Maria Japón, Daniel Souza
- **Copyright**: Copyright © 2023 Rafael Espínola, Maria Japón, Daniel Souza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14303 (`arXiv:2306.14303v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and examples in `main.tex` (`arXiv:2306.14303`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four minor statement/proof discrepancies in Sections 4 and 5 of the preprint—concerning the inequality direction $\kappa(B_{\ell_p}) \le 2^{1/p}$ (and its $p = 1$ counterexample $\kappa(\ell_1) = 1 < 2$) in Example 4.7, the left-ideal preorder on $((1, +\infty), +)$, the diameter constant $\max(k, 1)$ when $k < 1$, and the missing bounded-orbit hypothesis in Corollaries 5.5 and 5.6 (following Theorem 5.4)—are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Reusable Metric & Fixed-Point Foundations

The general, paper-independent metric and fixed-point structures used by the paper are formalized as reusable modules:

- `PaperLib.Topology.MetricSpace.LifschitzChar`: $c$-regular balls (`Metric.AreCRegularBalls`), the Lifschitz characteristic $\kappa(X)$ (`Metric.lifschitzChar`, `Metric.lifschitzCharReal`), universal bounds $\kappa(X) \in [1, 2]$, the two-point obstruction criterion, evaluations on $\mathbb{R}$, $[0, 1]$, real inner product spaces ($\sqrt{2}$), $\ell^\infty_n$, $\ell^1(\mathbb{N})$, and $\ell^\infty(\mathbb{N})$, and closed unit-ball monotonicity $\kappa(\overline{B}_E(0, 1)) \le \kappa(E)$.
- `PaperLib.Topology.MetricSpace.AdmissibleHull`: extended and real relative radii (`Metric.relativeRadius`, `Metric.relRadius`) and Chebyshev radii (`Metric.chebyshevRadius`, `Metric.chebRadius`), admissible sets and admissible hulls (`Metric.IsAdmissible`, `Metric.admissibleHull`), metric and Banach normal structure coefficients $\tilde{N}(X)$ and $N(E)$ (`Metric.metricNormalCoeff`, `Metric.banachNormalCoeff`), Maluta's reflexivity theorem ($N(E) < 1 \implies E$ reflexive), and hyperconvex metric spaces (`Metric.IsHyperconvex`, $\tilde{N}(X) = 1/2$).
- `PaperLib.Topology.MetricSpace.IsbellHull`: extremal functions (`Metric.IsExtremal`), the Isbell hyperconvex hull (`Metric.IsbellHull`), canonical isometric embedding (`Metric.isbellEmbedding`), Zorn hyperconvexity proof, Aronszajn–Panitchpakdi $K$-Lipschitz extension, and compactness/properness/normal coefficient of `IsbellHull X` for compact metric spaces $X$.
- `PaperLib.Topology.FixedPoint.PropertyP`: sequential and net property `(P)` (`Metric.HasSeqPropertyP`, `Metric.HasNetPropertyP`), completeness from property `(P)`, verification on proper metric spaces and closed convex subsets of reflexive Banach spaces, and counterexamples on $\ell^\infty(\mathbb{N})$ and $(0, 1]$.
- `PaperLib.Topology.FixedPoint.OrbitLipschitz`: semigroup orbits (`Metric.actionOrbit`), adjoined-identity action (`Metric.withOneAct`), single-map iteration orbits (`Metric.iterOrbit`, `Metric.pnatAction`), Lipschitz, orbit Lipschitz, and strong-orbit Lipschitz actions (`Metric.IsLipschitzAction`, `Metric.IsOrbitLipschitzAction`, `Metric.IsStrongOrbitLipschitzAction`), encompassing criteria under $\mathcal{S}s \subseteq s\mathcal{S}$, and left-ideal preorders with tail subsemigroups (`Metric.leftIdealPreorder`, `Metric.tailSubsemigroup`).

## Paper Formalization Structure (`Papers.arxiv_2306_14303`)

| Source Section (`main.tex`) | Paper Results | Lean Module |
| :--- | :--- | :--- |
| Section 2 (Definitions 2.1, 2.5, Theorems 2.3, 2.4, 2.6, Remarks 2.2, 2.7) | Lifschitz characteristic $\kappa(X)$, Lifschitz's fixed-point theorem, admissible hulls, $\tilde{N}(X)$, $N(E)$, property `(P)`, Casini–Maluta theorem, Lim–Xu theorem | [`LifschitzActions.lean`](Papers/arxiv_2306_14303/LifschitzActions.lean), [`NormalStructureApplications.lean`](Papers/arxiv_2306_14303/NormalStructureApplications.lean) |
| Section 3 (Definitions 3.1, 3.3, 3.4, 3.6, 3.8, Example 3.5, Lemmas 3.7, 3.9, 3.10, Remarks 3.2, 3.11, 3.12) | Orbit and strong-orbit $k$-Lipschitzian actions, discontinuous rational/irrational sign-flipping map on $[-1, 1]$, encompassing lemmas for single maps, groups, commutative, quasi-commutative, normal, and $\mathcal{H}$-commutative semigroups, unbounded-orbit remarks | [`OrbitActions.lean`](Papers/arxiv_2306_14303/OrbitActions.lean) |
| Section 4 (Theorem 4.1, Corollaries 4.2, 4.4, 4.5, Examples 4.3, 4.7, Remark 4.6) | Condition (4.1), main common fixed-point theorem under $k < \kappa(X)$, single-map corollaries (Corollary 4.4 and Corollary 4.5), discontinuous quadratic map on $[0, 1]$, sharpness map on $[0, 1]$, shift map on $B_{\ell_p}$ ($1 \le p < \infty$), upper bound $\kappa(B_{\ell_p}) \le 2^{1/p}$, and $p = 1$ counterexample | [`LifschitzActions.lean`](Papers/arxiv_2306_14303/LifschitzActions.lean), [`LpBallExample.lean`](Papers/arxiv_2306_14303/LpBallExample.lean) |
| Section 5 (Definition 5.1, Lemma 5.2, Remark 5.3, Theorem 5.4, Corollaries 5.5, 5.6, Remarks 5.7, 5.8) | Left-ideal preorder, net property `(P)` for proper spaces, admissible-hull intersection bound, main common fixed-point theorem under $k < \tilde{N}(X)^{-1/2}$, repaired corollaries + counterexamples, tail-subsemigroup reduction, Prus's shift-limsup isometry on $\ell^\infty(\mathbb{N})$, $(\mathbb{R}^n, \|\cdot\|_\infty)$, and Isbell hulls of compact spaces | [`NormalStructureActions.lean`](Papers/arxiv_2306_14303/NormalStructureActions.lean), [`NormalStructureApplications.lean`](Papers/arxiv_2306_14303/NormalStructureApplications.lean) |

## Formalization Notes

The following discrepancies were identified while formalizing `main.tex` (`arXiv:2306.14303`, submitted 2023-06-25) in Lean 4:

### 1. Inequality Direction for $\kappa(B_{\ell_p})$ in Example 4.7 (Section 4)

- **Source statement**: In Example 4.7 (Section 4), the authors construct the fixed-point-free shift map $T : B_{\ell_p} \to B_{\ell_p}$ ($1 \le p < +\infty$, $T(e_n) = e_{n+1}$ and $T(x) = e_1$ off $\{e_n\}$), verify that its iteration semigroup is strong-orbit $2^{1/p}$-Lipschitzian, and conclude that $\kappa(\ell_p) \ge 2^{1/p}$ (while also writing $(\|x\|_p + 1)^{1/p}$ instead of $(\|x\|_p^p + 1)^{1/p}$).
- **Discrepancy**: Theorem 4.1 states that every strong-orbit $k$-Lipschitzian action with a bounded orbit has a common fixed point whenever $k < \kappa(X)$. By contrapositive, exhibiting a fixed-point-free strong-orbit $2^{1/p}$-Lipschitzian map on $B_{\ell_p}$ establishes the upper bound $\kappa(B_{\ell_p}) \le 2^{1/p}$ (witnessing the sharpness of the constant $2^{1/p}$ in Theorem 4.1 on $B_{\ell_p}$, analogous to Remark 4.6 on $[0, 1]$), rather than $\kappa(\ell_p) \ge 2^{1/p}$. In fact, for $p = 1$, $\kappa(\ell_1) = 1 < 2 = 2^{1/1}$ (and more generally $\kappa(\ell_p) = 2^{1 - 1/p} < 2^{1/p}$ for $1 \le p < 2$).
- **Repaired statement & counterexample** (`Papers/arxiv-2306.14303/LpBallExample.lean`):
  - `Papers.arxiv_2306_14303.tendsto_dist_lpBallBasisVec` establishes the exact limit $\lim_{n \to \infty} \|x - e_n\|_p = (\|x\|_p^p + 1)^{1/p}$.
  - `Papers.arxiv_2306_14303.lifschitzChar_closedBall_lp_le_rpow_two_inv` proves the upper bound $\kappa(B_{\ell_p}) \le 2^{1/p}$ for all $1 \le p < \infty$.
  - `Papers.arxiv_2306_14303.erratum_lifschitzChar_lp_one_lt_two` proves that at $p = 1$, both $\ell^1(\mathbb{N})$ and $B_{\ell_1}$ satisfy $\kappa(\ell^1) = \kappa(B_{\ell_1}) = 1 < 2 = 2^{1/1}$.

### 2. Left-Ideal Preorder on $((1, +\infty), +)$ (Section 5)

- **Source statement**: In Section 5 (before Definition 5.1), the left-ideal preorder on a semigroup $\mathcal{S}$ is defined by $s \le t \iff t \in \mathcal{S}^1 s = \{s\} \cup \mathcal{S}s$, and $((1, +\infty), +)$ is listed alongside groups, $(\mathbb{N}, +)$, and $((1, +\infty), \cdot)$ as an example where this preorder is total.
- **Discrepancy**: For $\mathcal{S} = ((1, +\infty), +)$, the relation $s \le t$ means $t = s$ or $t - s > 1$. This preorder is directed (for any $s, t > 1$, the sum $s + t > 1$ dominates both $s$ and $t$), but it is not total: for $s = 2$ and $t = 5/2$, neither $s = t$, nor $5/2 - 2 = 1/2 > 1$, nor $2 - 5/2 = -1/2 > 1$ holds.
- **Formalization & counterexample** (`Papers/arxiv-2306.14303/NormalStructureActions.lean`):
  - `Papers.arxiv_2306_14303.leftIdealPreorder_isDirectedOrder_Ioi_one_add` (recalling `Metric.leftIdealPreorder_isDirectedOrder_Ioi_one_add` in `PaperLib/Topology/FixedPoint/OrbitLipschitz.lean`) proves that the left-ideal preorder on $((1, +\infty), +)$ is directed.
  - `Papers.arxiv_2306_14303.erratum_not_isTotal_leftIdealPreorder_Ioi_one_add` (recalling `Metric.not_isTotal_leftIdealPreorder_Ioi_one_add` in `PaperLib/Topology/FixedPoint/OrbitLipschitz.lean`) proves that it is not total using the incomparable pair $2, 5/2 \in (1, +\infty)$.

### 3. Orbit Diameter Factor When $k < 1$ in Theorem 5.4 (Section 5)

- **Source statement**: In the proof of Theorem 5.4, the authors bound $d(s x_j, t x_j) \le k D(x_j, o(x_j))$ for $s, t \in \mathcal{S}$ and conclude in equation (5.3) that $\delta(o(x_j)) \le k D(x_j, o(x_j))$.
- **Discrepancy**: Since $o(x_j) = \{x_j\} \cup \{s x_j : s \in \mathcal{S}\}$, the diameter $\delta(o(x_j))$ also takes into account distances $d(x_j, s x_j)$ from the basepoint $x_j$ to orbit elements $s x_j$. Those distances satisfy $d(x_j, s x_j) \le D(x_j, o(x_j))$, which can exceed $k D(x_j, o(x_j))$ whenever $k < 1$ and $D(x_j, o(x_j)) > 0$.
- **Counterexample & repaired statement** (`Papers/arxiv-2306.14303/NormalStructureActions.lean`):
  - `Papers.arxiv_2306_14303.erratum_orbitDiam_lt_one_counterexample` exhibits the strong-orbit $\frac{1}{2}$-Lipschitzian action of $T(x) = x / 2$ on $\mathbb{R}$ at $x = 1$, where the left-ideal preorder on $(\mathbb{N}_+, +)$ is total and the orbit $o(1)$ is bounded, yet $\frac{1}{2} D(1, o(1)) < \delta(o(1))$.
  - Replacing $k$ by $\max(k, 1)$ gives $\delta(o(x_j)) \le \max(k, 1) D(x_j, o(x_j))$ (`actionOrbit_diam_le_of_isTotal` in `Papers/arxiv-2306.14303/NormalStructureActions.lean`). Because $0 \le \tilde{N}(X) < c < 1$, the contraction factor $c \max(k, 1)^2$ remains strictly less than $1$ whether $k \le 1$ or $k > 1$, so the proof of `commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP` proceeds unchanged.

### 4. Omitted Bounded-Orbit Hypothesis in Corollaries 5.5 and 5.6 (Section 5)

- **Source statement**: Corollaries 5.5 and 5.6 (following Theorem 5.4)—for orbit $k$-Lipschitzian actions of semigroups satisfying $\mathcal{S}s \subset s\mathcal{S}$ with total left-ideal preorder (Corollary 5.5) and for single orbit uniformly $k$-Lipschitzian self-maps (Corollary 5.6)—omit the hypothesis that at least one orbit is bounded (as well as metric completeness in Corollary 5.5, which follows from property `(P)`).
- **Discrepancy**: On $X = \mathbb{R}$ with the usual Euclidean metric, $\tilde{N}(\mathbb{R}) = 1/2$ and both net and sequential property `(P)` hold (since $\mathbb{R}$ is proper). The translation $T(x) = x + 1$ is an isometry, hence orbit uniformly $1$-Lipschitzian with $1 < \tilde{N}(\mathbb{R})^{-1/2} = \sqrt{2}$ (and generates a commutative $(\mathbb{N}_+, +)$-action with total left-ideal preorder), yet every orbit is unbounded and $T$ has no fixed point.
- **Counterexamples & repaired statements** (`Papers/arxiv-2306.14303/NormalStructureActions.lean`):
  - `Papers.arxiv_2306_14303.erratum_cor_orbitAction_unbounded_counterexample` and `Papers.arxiv_2306_14303.erratum_cor_singleMap_unbounded_counterexample` verify that $T(x) = x + 1$ on $\mathbb{R}$ satisfies all hypotheses of the unguarded statements while having no common fixed point or fixed point.
  - `Papers.arxiv_2306_14303.commonFixedPt_of_isOrbitLipschitzAction_of_mul_subset` and `Papers.arxiv_2306_14303.fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP` state and prove both corollaries under the explicit assumption that at least one orbit is bounded.
