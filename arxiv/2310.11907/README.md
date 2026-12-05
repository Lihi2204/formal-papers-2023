# Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed Graphs

Lean 4 formalization of Satyam Guragain and Ravi Srivastava, *"Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed Graphs"* (`arXiv:2310.11907v1`, 2023-10-18, `main.tex`).

## Scope & Foundations

- **Formalized version**: `arXiv:2310.11907v1` (`main.tex`, lines 1–528).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2310_11907`.
- **Axioms**: Every theorem, lemma, corollary, and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, and corollaries across Sections 1–4 of `arXiv:2310.11907v1` are formalized, together with Lean 4 counterexamples and sharp amended statements for the five compiled-source discrepancies cataloged in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2310_11907.lean`](Papers/arxiv_2310_11907/): Root export module importing all six formalization modules.
- [`Papers/arxiv_2310_11907/SpectralHelpers.lean`](Papers/arxiv_2310_11907/SpectralHelpers.lean): Ascending-eigenvalue Rayleigh-quotient comparison bounds, coupled-subspace variational transfer, and diagonal Weyl perturbation inequalities for Hermitian matrices.
- [`Papers/arxiv_2310_11907/Basic.lean`](Papers/arxiv_2310_11907/Basic.lean): Signed simple graphs (`SignedSimpleGraph`), positive/negative/net degrees, regularity predicates (`IsNetRegular`, `IsCoregular`, `IsCompleteCoregular`), structural operations (`negate`, `switch`, `deleteVertex`, `deleteEdge`, `contract`, `Iso`), and spectral matrices (`adjMatrix`, `lapMatrix`, `netLapMatrix`, `normNetLapMatrix`) with quadratic-form identities and switching/isomorphism invariance.
- [`Papers/arxiv_2310_11907/Laplacian.lean`](Papers/arxiv_2310_11907/Laplacian.lean): Section 2 signed Laplacian interlacing under vertex deletion, universal-vertex deletion, edge deletion, cycle-edge deletion (arbitrary signatures via path switching), bounded-extremum extension counterexamples and repair, and pendant-vertex, path, and star interlacing.
- [`Papers/arxiv_2310_11907/NetLaplacian.lean`](Papers/arxiv_2310_11907/NetLaplacian.lean): Section 3 Weyl comparison between $N(\Gamma)$ and $L(\Gamma)$, negative and positive edge-deletion interlacing, vertex-deletion interlacing (with specialized bounds when $d_v^- = 0$ or $d_v^+ = 0$), and complete co-regular vertex-deletion counterexamples and adjusted formulation.
- [`Papers/arxiv_2310_11907/NormalizedNetLaplacian.lean`](Papers/arxiv_2310_11907/NormalizedNetLaplacian.lean): Section 4 normalized net-Laplacian quadratic form, $[-2, 2]$ spectral enclosure and equality attainment, and edge-deletion interlacing with counterexamples and sharp Cauchy-interlacing repair.
- [`Papers/arxiv_2310_11907/NormalizedNetLaplacianContraction.lean`](Papers/arxiv_2310_11907/NormalizedNetLaplacianContraction.lean): Subsection 4.1 normalized net-Laplacian vertex-contraction interlacing and adjacent-vertex counterexample.
- `## Formalization Notes`: Detailed analysis, Lean counterexamples, and sharp amended statements for the five compiled-source discrepancies.

## Source Correspondence

| Source Result | Source Ref | Lean Declaration | Module | Statement Match | Proof Status | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Signed graph, degrees, regularity, switching, deletion, contraction | Sec. 1 (Notations I–IV, lines 27–60) | `SignedSimpleGraph`, `posDegree`, `negDegree`, `signedDegree`, `IsNetRegular`, `IsCoregular`, `IsCompleteCoregular`, `negate`, `switch`, `deleteVertex`, `deleteEdge`, `IsAllowableContraction`, `contract`, `Iso` | `Basic.lean` | Exact | Proved under standard Lean axioms | Built on `Graph.Sign` and `SimpleGraph` |
| $A(\Gamma)$, $L(\Gamma)$, $N(\Gamma)$, switching & isomorphism invariance | Sec. 1 (lines 42–60) | `adjMatrix`, `lapMatrix`, `netLapMatrix`, `eigenvaluesInc_lapMatrix_switch`, `Iso.eigenvaluesInc_lapMatrix_eq`, `Iso.eigenvaluesInc_netLapMatrix_eq` | `Basic.lean` | Exact | Proved under standard Lean axioms | Includes $L(\Gamma) - N(\Gamma) = 2D^-(\Gamma)$ |
| Courant–Fischer & Weyl bounds | Sec. 1 (Notations V–VI, lines 61–85) | `eigenvaluesInc_le_of_rayleigh_le`, `le_eigenvaluesInc_of_le_rayleigh`, `eigenvaluesInc_le_of_coupled_rayleigh`, `eigenvaluesInc_add_bounds`, `eigenvaluesInc_add_diagonal_bounds` | `SpectralHelpers.lean` | Exact | Proved under standard Lean axioms | Ascending eigenvalue order |
| Theorem 1 (Vertex deletion for $L(\Gamma)$) | Sec. 2 (Theorem 1, lines 88–118) | `SignedSimpleGraph.laplacian_interlacing_deleteVertex` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_p \le \beta_p + 1 \le \alpha_{p+1} + 1$ |
| Corollary 2 (Universal vertex deletion) | Sec. 2 (Corollary 2, lines 119–124) | `SignedSimpleGraph.laplacian_interlacing_deleteVertex_of_isUniversal` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_p \le \beta_p + 1 \le \alpha_{p+1}$ |
| Lemma 3 (Edge deletion for $L(\Gamma)$) | Sec. 2 (Lemma 3, lines 125–152) | `SignedSimpleGraph.dotProduct_lapMatrix_deleteEdge`, `SignedSimpleGraph.laplacian_interlacing_deleteEdge` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | $\beta_p \le \alpha_p \le \beta_p + 2$ |
| Theorem 4 (Cycle-edge deletion) | Sec. 2 (Theorem 4, lines 153–175) | `SignedSimpleGraph.laplacian_interlacing_cycleGraph` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_p - 1 \le \beta_p \le \alpha_{p+1} + 2$ for $(C_{m+1}, \sigma_1)$ vs $(C_m, \sigma_2)$ agreeing on $P_m$ |
| Corollary 5 (Arbitrary signatures on $C_{m+1}, C_m$) | Sec. 2 (Corollary 5, lines 176–188) | `SignedSimpleGraph.laplacian_interlacing_cycleGraph_arbitrary` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | Arbitrary signatures $\sigma_1, \sigma_2$ via path switching |
| Lemma 6 (Bounded-extremum extension) | Sec. 2 (Lemma 6, lines 189–215) | `SignedSimpleGraph.exists_bounded_sSup_ne_extended_fixed`, `SignedSimpleGraph.exists_bounded_sInf_ne_extended_fixed`, `SignedSimpleGraph.exists_bounded_sSup_ne_extended_varying`, `SignedSimpleGraph.exists_bounded_sInf_ne_extended_varying`, `SignedSimpleGraph.sSup_and_sInf_extended_eq_of_zero_mem` | `Laplacian.lean` | Counterexample + adjusted formulation | Proved under standard Lean axioms | See `## Formalization Notes` §1 |
| Theorem 7 (Pendant vertex deletion) | Sec. 2 (Theorem 7, lines 216–254) | `SignedSimpleGraph.laplacian_interlacing_deleteVertex_degree_one` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | Single-step interlacing $\alpha_p \le \beta_p \le \alpha_{p+1}$ |
| Corollary 8 (Signed paths $P_{m+1}$ vs $P_m$) | Sec. 2 (Corollary 8, lines 255–260) | `SignedSimpleGraph.laplacian_interlacing_pathGraph` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | Arbitrary signatures $\sigma_1, \sigma_2$ |
| Corollary 9 (Signed stars $K_{1,m}$ vs $K_{1,m-1}$) | Sec. 2 (Corollary 9, lines 261–267) | `SignedSimpleGraph.laplacian_interlacing_starGraph` | `Laplacian.lean` | Exact | Proved under standard Lean axioms | Arbitrary signatures $\sigma_1, \sigma_2$ |
| Lemma 10 (Weyl bounds between $N(\Gamma)$ and $L(\Gamma)$) | Sec. 3 (Lemma 10, lines 270–281) | `SignedSimpleGraph.netLaplacian_laplacian_weyl_bounds` | `NetLaplacian.lean` | Exact | Proved under standard Lean axioms | $\lambda_p(N(\Gamma)) + 2\delta^-(\Gamma) \le \lambda_p(L(\Gamma)) \le \lambda_p(N(\Gamma)) + 2\Delta^-(\Gamma)$ |
| Theorem 11 (Negative edge deletion for $N(\Gamma)$) | Sec. 3 (Theorem 11, lines 282–316) | `SignedSimpleGraph.dotProduct_netLapMatrix_deleteEdge_neg`, `SignedSimpleGraph.netLaplacian_interlacing_deleteEdge_neg` | `NetLaplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_p \le \beta_p \le \alpha_{p+1}$ |
| Theorem 12 (Positive edge deletion for $N(\Gamma)$) | Sec. 3 (Theorem 12, lines 317–321) | `SignedSimpleGraph.netLaplacian_interlacing_deleteEdge_pos` | `NetLaplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_{p-1} \le \beta_p \le \alpha_p$ |
| Theorem 13 (Vertex deletion for $N(\Gamma)$) | Sec. 3 (Theorem 13, lines 322–368) | `SignedSimpleGraph.dotProduct_netLapMatrix_mulVec_zeroExtend`, `SignedSimpleGraph.netLaplacian_interlacing_deleteVertex` | `NetLaplacian.lean` | Generalized (omits unused connectedness) | Proved under standard Lean axioms | $\alpha_p - 1 \le \beta_p \le \alpha_{p+1} + 1$ |
| Corollary 14 (Vertex deletion with $d_v^- = 0$) | Sec. 3 (Corollary 14, lines 369–375) | `SignedSimpleGraph.netLaplacian_interlacing_deleteVertex_of_negDegree_eq_zero` | `NetLaplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_p - 1 \le \beta_p \le \alpha_{p+1}$ |
| Corollary 15 (Vertex deletion with $d_v^+ = 0$) | Sec. 3 (Corollary 15, lines 376–382) | `SignedSimpleGraph.netLaplacian_interlacing_deleteVertex_of_posDegree_eq_zero` | `NetLaplacian.lean` | Exact | Proved under standard Lean axioms | $\alpha_p \le \beta_p \le \alpha_{p+1} + 1$ |
| Corollary 16 (Complete co-regular vertex deletion) | Sec. 3 (Corollary 16, lines 383–404) | `SignedSimpleGraph.exists_completeCoregular_deleteVertex_left_counterexample`, `SignedSimpleGraph.exists_completeCoregular_deleteVertex_right_counterexample`, `SignedSimpleGraph.netLaplacian_completeCoregular_deleteVertex_interlacing` | `NetLaplacian.lean` | Counterexamples + adjusted formulation | Proved under standard Lean axioms | See `## Formalization Notes` §2 |
| Normalized net-Laplacian $\bar{N}(\Gamma)$ & $[-2, 2]$ bounds | Sec. 4 (Eq. (1), lines 405–441) | `SignedSimpleGraph.normNetLapMatrix`, `SignedSimpleGraph.dotProduct_normNetLapMatrix_mulVec_bounds`, `SignedSimpleGraph.normNetLaplacian_eigenvaluesInc_bounds`, `SignedSimpleGraph.normNetLaplacian_eigenvaluesInc_last_eq_two`, `SignedSimpleGraph.normNetLaplacian_eigenvaluesInc_zero_eq_neg_two` | `Basic.lean`, `NormalizedNetLaplacian.lean` | Exact | Proved under standard Lean axioms | Includes sharpness witnesses $K_2^+, K_2^-$ |
| Theorem 17 (Negative edge deletion for $\bar{N}(\Gamma)$) | Sec. 4 (Theorem 17, lines 442–453) | `SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge_neg_upper`, `SignedSimpleGraph.exists_normNetLaplacian_deleteEdge_neg_left_counterexample`, `SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge` | `NormalizedNetLaplacian.lean` | Upper bound + counterexample + adjusted formulation | Proved under standard Lean axioms | Sharp bound $\alpha_{p-2} \le \beta_p \le \alpha_{p+2}$; see `## Formalization Notes` §3 |
| Theorem 18 (Positive edge deletion for $\bar{N}(\Gamma)$) | Sec. 4 (Theorem 18, lines 454–465) | `SignedSimpleGraph.exists_normNetLaplacian_deleteEdge_pos_left_counterexample`, `SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge` | `NormalizedNetLaplacian.lean` | Counterexample + adjusted formulation | Proved under standard Lean axioms | Sharp bound $\alpha_{p-2} \le \beta_p \le \alpha_{p+2}$; see `## Formalization Notes` §4 |
| Theorem 19 (Vertex contraction for $\bar{N}(\Gamma)$) | Sec. 4.1 (Theorem 19, lines 466–497) | `SignedSimpleGraph.normNetLaplacian_stepInterlaces_contract`, `SignedSimpleGraph.normNetLaplacian_interlacing_contract`, `SignedSimpleGraph.exists_normNetLaplacian_contract_adj_right_counterexample` | `NormalizedNetLaplacianContraction.lean` | Exact with $\neg(a \sim b)$ + counterexample | Proved under standard Lean axioms | See `## Formalization Notes` §5 |

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, lines 1–528, corresponding to `arXiv:2310.11907v1`, 2023-10-18) of Satyam Guragain and Ravi Srivastava, *"Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed Graphs"*, together with compiling Lean 4 counterexamples on genuine carriers and sharp amended theorems. Compiled statement numbers below follow the shared consecutive counter in `main.tex` (with the section-relative numbering noted in parentheses where helpful).

---

### 1. Section 2, Lemma 6 (author label `lemma 2.6`, lines 189–215): Missing `f(0)` Hypothesis in Bounded-Extremum Extension

- **Source location**: `main.tex`, Section 2, Lemma 6 (author label `lemma 2.6`, lines 189–215, `arXiv:2310.11907v1`).
- **Note**: For a bounded real-valued function $f$ on $\mathbb{R}^m$, Lemma 6 states that $\sup_{\gamma \ne 0} f(\gamma) = \sup_{(\gamma \ne 0)\text{ or }(a \ne 0)} f(\gamma)$ and $\inf_{\gamma \ne 0} f(\gamma) = \inf_{(\gamma \ne 0)\text{ or }(a \ne 0)} f(\gamma)$ (where $a \in \mathbb{R}$ is fixed, or where $(\gamma, a) \in \mathbb{R}^{m+1} \setminus \{0\}$ varies with $\gamma$ evaluated at $\gamma = 0$). Whenever $a \ne 0$ (or $(\gamma, a) = (0, a) \ne 0$), the right-hand side evaluates $f(0)$, which is excluded from the left-hand side $\{\gamma \in \mathbb{R}^m \mid \gamma \ne 0\}$. Without assuming $\inf_{\gamma \ne 0} f(\gamma) \le f(0) \le \sup_{\gamma \ne 0} f(\gamma)$, the left-hand and right-hand extrema can disagree whenever $f(0)$ lies strictly above $\sup_{\gamma \ne 0} f(\gamma)$ or strictly below $\inf_{\gamma \ne 0} f(\gamma)$ (for instance, in the proof of Theorem 7 where $f(\gamma) = R(\gamma)$ is defined by a piecewise convention at $\gamma = 0$).
- **Lean 4 counterexamples (`Papers/arxiv_2310_11907/Laplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sSup_ne_extended_fixed`
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sInf_ne_extended_fixed`
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sSup_ne_extended_varying`
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_bounded_sInf_ne_extended_varying`
- **Adjusted formulation (`Papers/arxiv_2310_11907/Laplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.sSup_and_sInf_extended_eq_of_zero_mem` proves both equalities (for fixed $a \in \mathbb{R}$ and for varying $v = (\gamma, a) \in \mathbb{R}^{m+1} \setminus \{0\}$) under the exact necessary and sufficient condition $\inf_{\gamma \ne 0} f(\gamma) \le f(0) \le \sup_{\gamma \ne 0} f(\gamma)$.

---

### 2. Section 3, Corollary 16 (Sec. 3, 7th numbered result, lines 383–404): Omitted `(1 - 2s)` Shift and Unadjusted Deleted-Graph Negative Degrees

- **Source location**: `main.tex`, Section 3, Corollary 16 (lines 383–404, `arXiv:2310.11907v1`).
- **Note**: For a complete co-regular signed graph $\Gamma$ of order $m + 1$ in which every vertex has negative degree $s$ and $\Gamma' = \Gamma - v$, Corollary 16 states
  $$\beta_p + 2s \le \alpha_p \le \mu_p + (1 - 2s) \le \alpha_{p+1} \le \beta_{p+1} + 2s$$
  for the ordered eigenvalues $\alpha$ of $N(\Gamma)$, $\beta$ of $N(\Gamma')$, and $\mu$ of $L(\Gamma')$. In the proof (lines 396–403), applying Lemma 10 to $\Gamma'$ yields $\beta_p + 2\delta^-(\Gamma') \le \mu_p \le \beta_p + 2\Delta^-(\Gamma')$, so adding $(1 - 2s)$ gives $\beta_p + 2\delta^-(\Gamma') + (1 - 2s) \le \mu_p + (1 - 2s) \le \beta_p + 2\Delta^-(\Gamma') + (1 - 2s)$. The corollary statement omits the $(1 - 2s)$ shift in both outer bounds and replaces $\delta^-(\Gamma')$ and $\Delta^-(\Gamma')$ by $s$ (even though deleting $v$ reduces the negative degree of negative neighbors of $v$ from $s$ to $s - 1$).
- **Lean 4 counterexamples (`Papers/arxiv_2310_11907/NetLaplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_completeCoregular_deleteVertex_left_counterexample` (counterexample to $\beta_0 + 2s \le \alpha_0$ on $K_3^-$, where $s = 2$, $\alpha_0 = -3$, and $\beta_0 = -2$, so $\beta_0 + 2s = 2 > -3 = \alpha_0$).
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_completeCoregular_deleteVertex_right_counterexample` (counterexample to $\alpha_1 \le \beta_1 + 2s$ on $K_3^+$, where $s = 0$, $\alpha_1 = 3$, and $\beta_1 = 2$, so $\alpha_1 = 3 > 2 = \beta_1 + 2s$).
- **Adjusted formulation (`Papers/arxiv_2310_11907/NetLaplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.netLaplacian_completeCoregular_deleteVertex_interlacing` establishes the middle Laplacian interlacing $\alpha_p \le \mu_p + (1 - 2s) \le \alpha_{p+1}$ and the corrected outer net-Laplacian bounds $\beta_p + 2\delta^-(\Gamma - v) + (1 - 2s) \le \alpha_{p+1}$ and $\alpha_p \le \beta_p + 2\Delta^-(\Gamma - v) + (1 - 2s)$ (as well as $\alpha_{p+1} \le \beta_{p+1} + 2\Delta^-(\Gamma - v) + (1 - 2s) \le \beta_{p+1} + 1$ for $p + 1 < m$).

---

### 3. Section 4, Theorem 17 (Sec. 4, 1st numbered result, lines 442–453): Lower Bound `α_p ≤ β_p` Under Negative Edge Deletion

- **Source location**: `main.tex`, Section 4, Theorem 17 (lines 442–453, `arXiv:2310.11907v1`).
- **Note**: For a signed graph $\Gamma$ without isolated vertices and $\Gamma' = \Gamma - e$ obtained by deleting an edge $e = uv$ with $\sigma(e) = -$, Theorem 17 states $\alpha_p \le \beta_p \le \alpha_{p+2}$ for the ordered spectra $\alpha$ of $\bar{N}(\Gamma)$ and $\beta$ of $\bar{N}(\Gamma')$. While the upper bound $\beta_p \le \alpha_{p+2}$ holds, the lower bound $\alpha_p \le \beta_p$ does not: deleting $uv$ decreases the denominator $\sum_i d_i \gamma_i^2$ by $\gamma_u^2 + \gamma_v^2$, which makes negative Rayleigh quotients strictly more negative even when $\gamma_u = \gamma_v$.
- **Lean 4 counterexample (`Papers/arxiv_2310_11907/NormalizedNetLaplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_normNetLaplacian_deleteEdge_neg_left_counterexample` (on $K_3^-$, which has no isolated vertices, $\alpha_0 = -3/2 > -2 = \beta_0$ after deleting a negative edge).
- **Adjusted formulation (`Papers/arxiv_2310_11907/NormalizedNetLaplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge_neg_upper` proves $\beta_p \le \alpha_{p+2}$, and `Papers.arxiv_2310_11907.SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge` proves the sharp two-sided interlacing $\alpha_{p-2} \le \beta_p \le \alpha_{p+2}$ via Cauchy interlacing on the shared $(m - 2) \times (m - 2)$ principal submatrix outside $\{u, v\}$.

---

### 4. Section 4, Theorem 18 (Sec. 4, 2nd numbered result, lines 454–465): Lower Bound `α_{p-1} ≤ β_p` Under Positive Edge Deletion

- **Source location**: `main.tex`, Section 4, Theorem 18 (lines 454–465, `arXiv:2310.11907v1`).
- **Note**: For a signed graph $\Gamma$ without isolated vertices and $\Gamma' = \Gamma - e$ obtained by deleting an edge $e = uv$ with $\sigma(e) = +$, Theorem 18 states $\alpha_{p-1} \le \beta_p \le \alpha_{p+1}$ for the ordered spectra $\alpha$ of $\bar{N}(\Gamma)$ and $\beta$ of $\bar{N}(\Gamma')$. On the hyperplane $\gamma_u = \gamma_v$, the numerator $\gamma^T N(\Gamma') \gamma = \gamma^T N(\Gamma) \gamma$ is unchanged while the denominator $\gamma^T D(\Gamma') \gamma = \gamma^T D(\Gamma) \gamma - 2\gamma_u^2$ shrinks; whenever $\gamma^T N(\Gamma) \gamma < 0$, the Rayleigh quotient of $\bar{N}(\Gamma')$ decreases rather than increases, violating $\alpha_{p-1} \le \beta_p$.
- **Lean 4 counterexample (`Papers/arxiv_2310_11907/NormalizedNetLaplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_normNetLaplacian_deleteEdge_pos_left_counterexample` (on a $5$-vertex signed graph without isolated vertices having positive edge $0 \sim 1$ and negative edges $0 \sim 2, 1 \sim 2, 2 \sim 3, 2 \sim 4, 3 \sim 4$, deleting $0 \sim 1$ gives $\alpha_2 \ge -1/2 > -3/5 \ge \beta_3$, giving a counterexample to $\alpha_{p-1} \le \beta_p$ for $p = 3$ in $0$-indexed notation).
- **Adjusted formulation (`Papers/arxiv_2310_11907/NormalizedNetLaplacian.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.normNetLaplacian_interlacing_deleteEdge` establishes the sharp two-sided interlacing $\alpha_{p-2} \le \beta_p \le \alpha_{p+2}$.

---

### 5. Section 4.1, Theorem 19 (Sec. 4.1, 3rd numbered result in Sec. 4, lines 482–497): Omitted Non-Adjacency Hypothesis `¬(a ~ b)`

- **Source location**: `main.tex`, Section 4.1, Theorem 19 (lines 482–497, `arXiv:2310.11907v1`).
- **Note**: Theorem 19 states that if $a, b \in V(\Gamma)$ satisfy $\mathcal{N}(a) \cap \mathcal{N}(b) = \emptyset$, then the ordered normalized net-Laplacian eigenvalues $\beta$ of $\Gamma / \{a, b\}$ and $\alpha$ of $\Gamma$ satisfy $\alpha_{p-1} \le \beta_p \le \alpha_{p+1}$. Line 490 of the proof implicitly assumes $a$ and $b$ are non-adjacent when expressing $\Gamma / \{a, b\}$ by moving edges $a u_k$ to $b u_k$. If $a$ and $b$ are adjacent with $\mathcal{N}(a) \cap \mathcal{N}(b) = \emptyset$, contracting $\{a, b\}$ also removes the edge $ab$ and reduces the degree sum at $(ab)$ by $2$.
- **Lean 4 counterexample (`Papers/arxiv_2310_11907/NormalizedNetLaplacianContraction.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.exists_normNetLaplacian_contract_adj_right_counterexample` (on the all-positive $4$-cycle $C_4^+$, the adjacent vertices $a = 2$ and $b = 3$ satisfy $\mathcal{N}(2) \cap \mathcal{N}(3) = \emptyset$, and contracting $\{2, 3\}$ yields $K_3^+$ with $\alpha_2 \le 1 < 3/2 \le \beta_1$, giving a counterexample to $\beta_p \le \alpha_{p+1}$ for $p = 1$ in $0$-indexed notation).
- **Adjusted formulation (`Papers/arxiv_2310_11907/NormalizedNetLaplacianContraction.lean`)**:
  - `Papers.arxiv_2310_11907.SignedSimpleGraph.normNetLaplacian_stepInterlaces_contract` and `Papers.arxiv_2310_11907.SignedSimpleGraph.normNetLaplacian_interlacing_contract` prove single-step interlacing $\alpha_p \le \beta_p \le \alpha_{p+1}$ (and hence $\alpha_{p-1} \le \beta_p \le \alpha_{p+1}$) under $a \ne b$, $\neg(a \sim b)$, and $\mathcal{N}(a) \cap \mathcal{N}(b) = \emptyset$.

## Source & Attribution

- **Title**: *Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed Graphs*
- **Author(s)**: Satyam Guragain, Ravi Srivastava
- **Copyright**: Copyright © 2023 Satyam Guragain, Ravi Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.11907 (`arXiv:2310.11907v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
