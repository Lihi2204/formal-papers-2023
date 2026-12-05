# Sequential Henig Proper Optimality Conditions for Multiobjective Fractional Programming Problems (`arXiv:2302.10297v1`)

This directory contains a complete Lean 4 formalization of the definitions, preliminary convex and vector-valued subdifferential theorems, sequential Henig proper optimality conditions, classical Slater-type optimality theorem, and illustrative examples from Moustaid, Laghdir, Dali, and Rikouane (`arXiv:2302.10297v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `Sequential_Henig_proper_optimality_conditions__1_.tex` (`arXiv:2302.10297v1`).

### 1. Unpunctured Polar Cone `-K_ε^*` in Proposition 1 (lines 402–405)

- **Compiled source statement**: Proposition 1 states that $\overline{x} \in C \cap h^{-1}(-Y_+)$ is a Henig properly efficient solution of $(P)$ if and only if there exists $\epsilon > 0$ such that there is no $x \in C \cap h^{-1}(-Y_+)$ satisfying
  $$\left(\frac{f_1(x)}{g_1(x)} - \frac{f_1(\overline{x})}{g_1(\overline{x})}, \dots, \frac{f_m(x)}{g_m(x)} - \frac{f_m(\overline{x})}{g_m(\overline{x})}\right) \in -K_\epsilon^*.$$
- **Note**: Because $K_\epsilon^*$ is a cone, $0 \in -K_\epsilon^*$. Evaluating the difference vector at $x = \overline{x} \in C \cap h^{-1}(-Y_+)$ always yields $0 \in -K_\epsilon^*$, so the condition with unpunctured $-K_\epsilon^*$ is violated at every feasible point $\overline{x}$ (similarly, Definition 1 (line 188) omits $\hat{Z}_+ \subsetneq Z$, which appears explicitly five lines later in line 193).
- **Formalization**:
  - `not_unpunctured_l60_of_mem` (`Papers/arxiv-2302.10297/FractionalProblem.lean`) proves that for every feasible point $\overline{x}$ and every $\epsilon > 0$, taking $x = \overline{x}$ places the difference vector in $-K_\epsilon^*$.
  - `isHenigProperlyEfficient_fracObj_iff` (`Papers/arxiv-2302.10297/FractionalProblem.lean`) formalizes the repaired characterization using the punctured cone $-K_\epsilon^* \setminus \{0\}$.

### 2. Unbounded Denominator Ratios in Lemma 2 (lines 409–441)

- **Compiled source statement**: Lemma 2 asserts unconditionally that $\overline{x} \in C \cap h^{-1}(-Y_+)$ is a Henig properly efficient solution of $(P)$ if and only if $\overline{x}$ is a Henig properly efficient solution of the parametric problem $(P_{\overline{x}})$. In the proof (lines 420 and 434), the scalars $\alpha_i$ and $\alpha_j$ are simultaneously replaced by $\alpha_i / g_i(x_0)$ and $\alpha_j / g_i(x_0)$ for $j = 1, \dots, m$, which requires $g_i(x_0)$ to be independent of $i$ or uniformly comparable across coordinates.
- **Note**: When the denominator ratios $g_i(x) / g_j(x)$ are unbounded on the feasible set $S = C \cap h^{-1}(-Y_+)$, a feasible point $\overline{x}$ can be Henig properly efficient for $(P_{\overline{x}})$ while failing to be Henig properly efficient for $(P)$. Specifically, on the reflexive Hilbert space $X = \ell^2(\mathbb{N})$ with $m = 2$, $C = \{x \in \ell^2(\mathbb{N}) : \forall k, 0 \le x_k\}$, $\overline{x} = 0$, $f_1(x) = 1$, $g_1(x) = 1 + \sum_{k=0}^\infty x_k / (k + 1)^3$, $f_2(x) = \sum_{k=0}^\infty x_k / (k + 1)^3$, and $g_2(x) = 1 + \sum_{k=0}^\infty x_k / (k + 1)$, every $x \in C$ satisfies $F_{\overline{x}}(x) = s(x)(-1, 1) \notin -K_1^* \setminus \{0\}$ with $s(x) \ge 0$, whereas along $x^{(n)} = n^2 e_n \in C$ we have $F(x^{(n)}) - F(0) = \frac{1}{n + 1}(-1, 1/n) \in -K_\epsilon^* \setminus \{0\}$ for every $\epsilon > 0$ once $n > (1 + \epsilon)/\epsilon$.
- **Formalization**:
  - `exists_counterexample_unbounded_l61` (`Papers/arxiv-2302.10297/FractionalProblem.lean`) constructs this counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` and proves that `0` is Henig properly efficient for `(P_0)` (`ε = 1`) yet fails Henig proper efficiency for `(P)`.
  - `isHenigProperlyEfficient_fracObj_iff_paramObj_of_bddRatio` and `isHenigProperlyEfficient_fracObj_iff_paramObj_of_pos_bounds` (`Papers/arxiv-2302.10297/FractionalProblem.lean`), together with the fractional statements in `SequentialOptimality.lean`, establish the exact equivalence under a uniform denominator-ratio bound $\exists M > 0,\; \forall x \in S,\; \forall i, j,\; g_i(x) \le M g_j(x)$ (in particular whenever $0 < c \le g_i(x) \le C$ on $S$).

### 3. Sign Misprints and Epigraph Description in Example 1 (`(Q)`, lines 787–807)

- **Compiled source statement**: Display `(Q)` (line 790) defines the objective $\left(\frac{2x}{y+3}, \frac{2x}{y^2+1}\right)$ on $C = \mathbb{R}_+ \times [0, 1]$, whereas line 794 writes $f_2(x, y) = -2x$ and $g_2(x, y) = -y^2 - 1$. In addition, line 797 describes $\mathrm{epi}\,\delta_C^*$ as $\bigcup_{\alpha > 0}\{((0, \alpha), \alpha)\} \cup \{0\} \times \mathbb{R} \times [0, +\infty[$, omitting the half-plane $\{((u, v), r) : u < 0,\; \max(0, v) \le r\}$.
- **Note**: With $g_2(x, y) = -y^2 - 1 < 0$, the standing positivity assumption $g_i(x) > 0$ (line 394) is violated, and with $f_2(x, y) = -2x$ we have $f_2(x, y) < 0$ for $x > 0$ on $C$ (though $f_2(0, y) = 0$ on the feasible set $S = \{0\} \times [0, 1]$). Under display `(Q)` ($f_1(x, y) = f_2(x, y) = 2x$, $g_1(x, y) = y + 3$, $g_2(x, y) = y^2 + 1$), both standing assumptions $f_i \ge 0$ and $1 \le g_i \le 4$ hold on all of $C$.
- **Formalization**:
  - `isHenigProperlyEfficient_exampleQ` (`Papers/arxiv-2302.10297/Example.lean`) verifies Henig proper efficiency of $(0, 1/2)$ for display `(Q)` via Theorem 6 and Lemma 2, while `isHenigProperlyEfficient_exampleQProse` verifies the prose variant $f_2(x, y) = -2x$ via the parametric form of Theorem 6.
  - `isHenigProperlyEfficient_exampleQUnres` and `not_kkt_exampleQUnres` (`Papers/arxiv-2302.10297/Example.lean`) additionally verify that on $\mathbb{R} \times [0, 1]$ (which has the same feasible set $\{0\} \times [0, 1]$), $(0, 1/2)$ remains Henig properly efficient while no classical Lagrange multipliers $(\lambda_1, \lambda_2) \in (\mathbb{R}_+ \setminus \{0\})^2$ and $y^* \in \mathbb{R}_+^2$ exist.

### 4. Lower Semicontinuity Hypothesis `hh_lsc` in Theorem 8 (lines 610–737)

- **Compiled source statement**: Theorem 8 derives sequential optimality in terms of exact subdifferentials by applying the Brøndsted–Rockafellar theorem (Theorem 3) to $-v_n^* \circ h$ for $-v_n^* \in Y_+^*$, assuming only that $h$ is $Y_+$-epi-closed (`IsConeEpiClosed KY h`).
- **Note**: In general, $Y_+$-epi-closedness of $h$ does not by itself imply lower semicontinuity of `vecScalarize yStar h` for every `yStar ∈ dualCone KY`, which is required to invoke Brøndsted–Rockafellar on `vecScalarize (-vStar n) h`.
- **Formalization**: `isHenigProperlyEfficient_paramObj_iff_seq_subdifferential`, `isHenigProperlyEfficient_fracObj_iff_seq_subdifferential`, and `isHenigProperlyEfficient_fracObj_iff_seq_subdifferential_of_pos_bounds` (`Papers/arxiv-2302.10297/SequentialOptimality.lean`) include the explicit hypothesis `hh_lsc : ∀ yStar ∈ dualCone KY, LowerSemicontinuous (vecScalarize yStar h)`.

### 5. Quantifier Binding and Denominator-Ratio Bound in Theorem 9 (lines 745–784)

- **Compiled source statement**: Theorem 9 states the classical KKT optimality condition under `(C.Q.M₀.R₀)` without existentially binding $(\lambda_1, \dots, \lambda_m) \in (\mathbb{R}_+ \setminus \{0\})^m$ in the theorem statement, and applies Lemma 2 unconditionally to pass between $(P)$ and $(P_{\overline{x}})$.
- **Formalization**:
  - `isHenigProperlyEfficient_paramObj_iff_kkt_of_cq` and `isHenigProperlyEfficient_fracObj_iff_kkt_of_cq` (`Papers/arxiv-2302.10297/FractionalProblem.lean`) explicitly bind `∃ lam : Fin m → ℝ, (∀ i, 0 < lam i) ∧ ...`.
  - The fractional form `isHenigProperlyEfficient_fracObj_iff_kkt_of_cq` additionally inherits the uniform denominator-ratio bound `hg_ratio` from Lemma 2, while the parametric form `isHenigProperlyEfficient_paramObj_iff_kkt_of_cq` holds without `hg_ratio`.

## Source & Attribution

- **Title**: *Sequential Henig proper optimality conditions for multiobjective fractional programming problems via sequential proper subdifferential calculus*
- **Author(s)**: Mohamed Bilal Moustaid, Mohamed Laghdir, Issam Dali, Ahmed Rikouane
- **Copyright**: Copyright © 2023 Mohamed Bilal Moustaid, Mohamed Laghdir, Issam Dali, Ahmed Rikouane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10297 (`arXiv:2302.10297`, `arXiv:2302.10297v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, theorem, and example in `Sequential_Henig_proper_optimality_conditions__1_.tex` (`arXiv:2302.10297v1`)—including the cited external theorems (Boţ–Grad–Wanka conjugate epigraph sum rule, Jeyakumar–Lee–Dinh `ε`-subdifferential representation, Brøndsted–Rockafellar `2ε` approximation, El Maghri–Laghdir Henig subdifferential scalarization, and Combari–Laghdir–Thibault Slater subdifferential calculus)—is proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Three compiled statement discrepancies identified during formalization (unpunctured `-K_ε^*` in Proposition 1, unbounded denominator ratios in Lemma 2, and sign/epigraph misprints in Example 1) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2302.10297.lean`](Papers/arxiv_2302_10297/): top-level umbrella module re-exporting all six formalization modules.
- [`ConeScalarization.lean`](Papers/arxiv_2302_10297/ConeScalarization.lean): pointed cones, dual and strict dual cones, extended vector space `WithTop Z`, composition convexity, Henig proper efficiency and Henig subdifferential (Definition 1), and the El Maghri–Laghdir scalarization theorem (Theorem 4).
- [`ConjugateCalculus.lean`](Papers/arxiv_2302_10297/ConjugateCalculus.lean): strong and weak-* conjugate epigraphs, Young–Fenchel calculus, `ε`-normal cones, the Boţ–Grad–Wanka weak-* and reflexive norm-closure sum rules (Theorem 1), the Jeyakumar–Lee–Dinh representation (Theorem 2), and the `2ε` Brøndsted–Rockafellar theorem (Theorem 3).
- [`SubdifferentialCalculus.lean`](Papers/arxiv_2302_10297/SubdifferentialCalculus.lean): product `L²` space `WithLp 2 (X × Y)`, dual decomposition and reflexivity, auxiliary product epigraph conjugate characterizations (Lemma 1), and the sequential Henig proper subdifferential calculus rule for sums with a convex composition (Theorem 5).
- [`FractionalProblem.lean`](Papers/arxiv_2302_10297/FractionalProblem.lean): Henig dilating cones `K_ε` and polar cones `K_ε^*`, fractional problem `(P)` and parametric problem `(P_{xBar})`, amended Proposition 1 with counterexample `not_unpunctured_l60_of_mem`, amended Lemma 2 with infinite-dimensional `ℓ²` counterexample `exists_counterexample_unbounded_l61`, and classical Slater-type optimality (Theorem 9).
- [`SequentialOptimality.lean`](Papers/arxiv_2302_10297/SequentialOptimality.lean): sequential Henig proper optimality conditions without constraint qualifications via conjugate epigraphs (Theorem 6), `γ_n`-subdifferentials (Theorem 7), and exact subdifferentials at nearby points (Theorem 8).
- [`Example.lean`](Papers/arxiv_2302_10297/Example.lean): Example 1 (`(Q)` and prose `(Q_prose)`), unconstrained-`x` variant `(Q_unres)` refuting classical KKT multipliers in the absence of `(C.Q.M₀.R₀)`, and an infinite-dimensional reflexive Hilbert-space witness `exists_hilbert_joint_witness` on `lp (fun _ : ℕ ↦ ℝ) 2`.
