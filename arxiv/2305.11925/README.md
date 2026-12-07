# C-Class Functions and Fixed Points for Weakly Contractive Mappings in Rectangular $b$-Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mohamed Rossafi, Abdelkarim Kari, and Arsalan Hojjat Ansari, *"C-class functions and fixed points for weakly contractive mappings in rectangular $b$-metric spaces"* (`arXiv:2305.11925`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records statement discrepancies identified while formalizing Mohamed Rossafi, Abdelkarim Kari, and Arsalan Hojjat Ansari, *"C-class functions and fixed points for weakly contractive mappings in rectangular $b$-metric spaces"* (`arXiv:2305.11925`, `main.tex`). Each item cites the exact location in `main.tex` and points to both a compiling counterexample to the literal formulation and the amended theorem proved in Lean 4.

### 1. Endpoint Exclusion in Definition 2.1 (`main.tex`, lines 105–116)

- **Source statement**: Definition 2.1 requires the quadrilateral inequality
  $$d(x, y) \le s\bigl(d(x, u) + d(u, v) + d(v, y)\bigr)$$
  for all $x, y \in X$ and "all distinct points $u, v \in X$", omitting the exclusion $u, v \notin \{x, y\}$ of George, Radenović, Reshma, and Shukla (2015).
- **Discrepancy & counterexamples**: Without $u, v \notin \{x, y\}$, setting $u = x$ and $v = z \ne x$ collapses every such space to a $b$-metric space with coefficient $s$ (`PaperLib.BRectangularMetric.isBMetric_of_forall_ne_rect`). Consequently, neither Example 2.2 (`not_forall_ne_rect_harmonicIntervalDist`, `not_isBMetric_three_harmonicIntervalDist`) nor Example 3.9 (`not_forall_ne_rect_fourPointIntervalDist`, `not_isBMetric_three_fourPointIntervalDist`) satisfies the literal inequality at $s = 3$.
- **Formalization**: Requiring $u, v \in X \setminus \{x, y\}$ with $u \ne v$ (`PaperLib.BRectangularMetric.IsRectangularBMetric`) preserves the standard rectangular $b$-metric theory and holds at $s = 3$ for both Example 2.2 (`isRectangularBMetric_harmonicIntervalDist`) and Example 3.9 (`isRectangularBMetric_fourPointIntervalDist`).

### 2. Eventual Separation Hypothesis in Lemma 2.3(a) (`main.tex`, lines 151–159)

- **Source statement**: Lemma 2.3(a) asserts that if $x_n \to x$, $y_n \to y$, $x \ne y$, $x_n \ne x$, and $y_n \ne y$ for all $n \in \mathbb{N}$, then $\frac{1}{s} d(x, y) \le \liminf_{n \to \infty} d(x_n, y_n) \le \limsup_{n \to \infty} d(x_n, y_n) \le s\,d(x, y)$.
- **Discrepancy & counterexample**: In a non-Hausdorff rectangular $b$-metric space, non-Cauchy sequences with $x_n = y_n$ can converge simultaneously to distinct limits $x \ne y$ without hitting $x$ or $y$. On $(X_{\mathrm{nh}}, d_{\mathrm{nh}})$ with $X_{\mathrm{nh}} = \{0, 1\} \sqcup \mathbb{N}$ ($s = 1$), taking $x = \mathrm{inl}(0)$, $y = \mathrm{inl}(1)$, and $x_n = y_n = \mathrm{inr}(n)$ yields $\liminf_{n \to \infty} d_{\mathrm{nh}}(x_n, y_n) = 0 < 1 = d_{\mathrm{nh}}(x, y)$ (`exists_counterexample_lemma23a_without_eventually_ne`).
- **Formalization**: Adding eventual separation $x_n \ne y_n$ for sufficiently large $n$ (`asymp_dist_bounds_of_convergesTo`) — which holds automatically whenever at least one of $(x_n)$, $(y_n)$ is Cauchy (`PaperLib.BRectangularMetric.IsRectangularBMetric.eventually_ne_of_isCauchySeq_of_convergesTo_ne`) — yields the two-sided bound.

### 3. Pairwise Distinctness Hypothesis in Lemma 2.4 (`main.tex`, lines 174–207)

- **Source statement**: Lemma 2.4 states that if $(x_n)$ is a non-Cauchy sequence in a rectangular $b$-metric space with $\lim_{n \to \infty} d(x_n, x_{n+1}) = \lim_{n \to \infty} d(x_n, x_{n+2}) = 0$, then there exist $\varepsilon > 0$ and index sequences $(m(k)), (n(k))$ satisfying four $\liminf$/$\limsup$ chains.
- **Discrepancy & counterexample**: Without pairwise distinctness of $(x_n)$, a stuttering sequence on $(X_{\mathrm{nh}}, d_{\mathrm{nh}})$ (`PaperLib.BRectangularMetric.stutterNonCauchySeq`, defined by $x_{3q+2} = \mathrm{inr}(q)$ and $x_n = \mathrm{inl}(0)$ otherwise) satisfies $d_{\mathrm{nh}}(x_n, x_{n+1}) \to 0$ and $d_{\mathrm{nh}}(x_n, x_{n+2}) \to 0$ and is not Cauchy, yet for every $\varepsilon > 0$ and every choice of $m, n \colon \mathbb{N} \to \mathbb{N}$, at least one of the four $\liminf$ lower bounds fails (`exists_counterexample_lemma24_without_injective`).
- **Formalization**: Assuming `Function.Injective x` (`exists_subseq_bounds_of_not_isCauchySeq_injective`) ensures distinctness of intermediate points in the rectangular $b$-metric estimates and establishes all four bounds; in fixed-point proofs, non-injective Picard orbits are handled separately via periodicity.

### 4. Parameter and Continuity Hypotheses in Example 2.12 (`main.tex`, lines 313–316 and 343–345)

- **Source statement**: Example 2.12 lists functions $F \colon [0, \infty)^2 \to \mathbb{R}$ in Ansari's $C$-class $\mathcal{C}$, including:
  - Item (4): $F(s, t) = \log(t + a^s)/(1 + t)$ with $a > 1$;
  - Item (5): $F(s, t) = \ln(1 + a^s)/2$ with $a > e$;
  - Item (15): $F(s, t) = \phi(s)$ where $\phi \colon [0, \infty) \to [0, \infty)$ is upper semicontinuous with $\phi(0) = 0$ and $\phi(t) < t$ for $t > 0$.
- **Discrepancies & counterexamples**:
  - In Item (4), the literal expression $\frac{\log(t + a^s)}{1 + t}$ violates $F(0, 1) \le 0$ for every $a \in \mathbb{R}$ (`not_isCClassFunction_ex212_4`); the intended formula is $\log_a\bigl(\frac{t + a^s}{1 + t}\bigr)$ (`isCClassFunction_ex212_4_repaired_logb`, valid for $a > 1$), or $\ln\bigl(\frac{t + a^s}{1 + t}\bigr)$ for $0 < a \le e$ (`isCClassFunction_ex212_4_repaired_log`).
  - In Item (5), $\frac{1}{2}\ln(1 + a^s)$ fails $F(0, 0) \le 0$ (`not_isCClassFunction_ex212_5_unparen`), and even $\ln\bigl(\frac{1 + a^s}{2}\bigr)$ violates $F(s, 0) \le s$ for large $s$ whenever $a > e$ (`not_isCClassFunction_ex212_5_gt_exp_one`); for $a > 0$, it lies in $\mathcal{C}$ if and only if $a \le e$ (`isCClassFunction_ex212_5_repaired` for sufficiency when $0 < a \le e$, `not_isCClassFunction_ex212_5_gt_exp_one` for necessity, and `PaperLib.isCClassFunction_log_one_add_rpow_div_two_inside_iff` for the equivalence).
  - In Item (15), upper semicontinuity of $\phi$ does not make $(s, t) \mapsto \phi(s)$ continuous on $[0, \infty)^2$: `PaperLib.uscSpikeGauge` ($1/2$ at $t = 1$ and $0$ elsewhere) is upper semicontinuous with $\phi(0) = 0$ and $\phi(t) < t$ for $t > 0$, yet discontinuous at $t = 1$ (`not_isCClassFunction_ex212_15_usc`). Continuity of $\phi$ on $[0, \infty)$ is necessary and sufficient (`isCClassFunction_ex212_15_repaired`).

### 5. Continuity of the Control Gauge $\phi$ in Example 3.9 (`main.tex`, lines 1094–1095)

- **Source statement**: Example 3.9 defines $\phi(t) = t/16$ for $t \in [0, 1]$ and $\phi(t) = t/8$ for $t > 1$ (misprinted as $\varphi$ at line 1094) and applies Theorem 3.2, which requires $\phi \in \Phi_u$ (in particular, continuity of $\phi$ on $[0, \infty)$).
- **Discrepancy & counterexample**: `piecewiseSixteenthGauge` jumps from $1/16$ to $1/8$ at $t = 1$, so it is discontinuous at $t = 1$ (`not_continuousAt_piecewiseSixteenthGauge_one`) and does not belong to $\Phi_u$ (`not_isAnsariControlFun_piecewiseSixteenthGauge`).
- **Formalization**: Replacing `piecewiseSixteenthGauge` with the continuous control function `linearSixteenthGauge` ($t \mapsto t/16 \in \Phi_u$, `isAnsariControlFun_linearSixteenthGauge`) preserves the contraction inequality (`fourPointStepMap_contraction_linear`) and satisfies all hypotheses of Theorem 3.2 (`isCClassGeneralizedWeakContraction_fourPointStepMap_linear`, `existsUnique_fixedPt_fourPointStepMap_linear`). Furthermore, `piecewiseSixteenthGauge` is lower semicontinuous (`lowerSemicontinuousOn_piecewiseSixteenthGauge`) and therefore satisfies Theorem 2.15 (`existsUnique_fixedPt_fourPointStepMap_piecewise`).

### 6. Minor Typographical Slips Handled Quietly

- `main.tex`, line 225: writes $f(x_n)$ instead of $g(x_n)$ in the definition of sequential upper semicontinuity.
- `main.tex`, lines 460 and 1404: write $x_{n_0} = x_{n_0+1} = 0$ on an abstract set $X$ (intended: $x_{n_0} = x_{n_0+1}$).
- `main.tex`, lines 903, 922, 960, 1022, and 1044: write $\varphi : \mathbb{R}^+ \to \mathbb{R}^+$ instead of $\varphi : X \to \mathbb{R}^+$.
- `main.tex`, lines 919–920, 987, 991, 999, and 1023: minor typesetting slips in Corollary 3.4 ($+ d + \varphi(y) + \varphi(Ty) + (Ty, y)$), Corollary 3.6 ($d(X, d)$, $\varphi(Tx) + \varphi(Tx)$, $\sum_{i=0}^{i=3} \beta_i$), and Corollary 3.7 ($\psi, \varphi \in \Phi$ for $\psi \in \Phi, \phi \in \Phi_u$).
- `main.tex`, lines 1116, 1222, 1228, 1245, and 1314: minor notation slips in Example 3.9 ($\varphi()$ for $\varphi(0)$, $d(x-y)^2$ for $(x-y)^2$, and $x, y \in A$ in Case IV for $x, y \in B$).

## Source & Attribution

- **Title**: *C-class functions and fixed points for weakly contractive mappings in rectangular b-metric spaces*
- **Author(s)**: Mohamed Rossafi, Abdelkarim Kari, Arsalan Hojjat Ansari
- **Copyright**: Copyright © 2023 Mohamed Rossafi, Abdelkarim Kari, Arsalan Hojjat Ansari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.11925 (`arXiv:2305.11925v1`); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers.arxiv_2305_11925` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Reusable Foundations**:
  - `PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic` (building on `PaperLib.Topology.BMetricSpace.Basic` and `PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic`): George–Radenović–Reshma–Shukla rectangular $b$-metric spaces $(X, d)$ with parameter $s \ge 1$, hierarchy bridges to $b$-metrics and Branciari rectangular metrics, sequential convergence, Cauchy sequences, completeness, extended-real sequential semicontinuity, Roshan–Parvaneh–Kadelburg–Hussain asymptotic distortion bounds, and Kari–Rossafi–Marhrani–Aamri non-Cauchy subsequence extraction.
  - `PaperLib.Topology.MetricSpace.RectangularBMetricSpace.ControlFunction`: Khan–Swaleh–Sessa altering distance functions ($\Phi$), Ansari ultra-altering control functions ($\Phi_u$), monotone $(\psi, \varphi, F)$-triples, and Ansari's extended $C$-class function catalog.
- **Paper Modules** (all declarations scoped inside `namespace Papers.arxiv_2305_11925`):
  - `Papers/arxiv_2305_11925/RectangularBMetric.lean`: Public rectangular $b$-metric theorem aliases delegating directly to `PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic` (reusing the upstream `PaperLib` carriers).
  - `Papers/arxiv_2305_11925/Preliminaries.lean`: Section 2 definitions, Examples 2.2, 2.8, and 2.12(1)–(16), Lemmas 2.3–2.4, Cho's metric weak-contraction theorem (Theorem 2.10), and Rossafi–Kari fixed-point theorems in rectangular $b$-metric spaces (Theorems 2.15 and 2.17), each establishing `(∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0`.
  - `Papers/arxiv_2305_11925/ExampleSpace.lean`: Section 3, Example 3.9 rectangular $b$-metric space $\{0, 1/5, 1/9, 1/16\} \cup [1/2, 1]$ ($s = 3$), completeness, strict separations from metrics, $b$-metrics, and rectangular metrics, gauges, and contraction inequalities.
  - `Papers/arxiv_2305_11925/MainResults.lean`: Section 3 $C$-class-$F$-generalized weakly contractive mappings (Definition 3.1), fixed-point existence and unconditional uniqueness (Theorem 3.2), Corollaries 3.3–3.8, and Example 3.9 fixed-point uniqueness.
  - `Papers/arxiv_2305_11925/ConvexContractions.lean`: Section 3 monotone triples (Definition 3.10), Examples 3.11–3.12, convex $C$-class-$F$-generalized weakly contractive mappings (Definition 3.13), fixed-point existence and unconditional uniqueness (Theorem 3.14), and joint instantiation on the Example 3.9 space.
- **Formalization Notes**: Five statement discrepancies in `arXiv:2305.11925` (`main.tex`) are documented in `## Formalization Notes`, each accompanied by a compiling counterexample and its amended theorem.
