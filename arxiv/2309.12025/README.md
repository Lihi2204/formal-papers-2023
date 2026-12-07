# Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization under a Knapsack Constraint

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical content of `arXiv:2309.12025v1` inside
`namespace Papers.arxiv_2309_12025`.

## Formalization Notes

This document records minor pseudocode and statement discrepancies encountered when formalizing
`KSE.tex` (`arXiv:2309.12025v1`), together with the standard
adjustments used so that the Appendix proofs go through and the accompanying Lean counterexample
theorems verifying that each adjustment is mathematically necessary.

---

## Source & Attribution

- **Title**: *Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization under a Knapsack Constraint*
- **Author(s)**: Dung T. K. Ha, Canh V. Pham, Tan D. Tran, Huan X. Hoang
- **Copyright**: Copyright © 2023 Dung T. K. Ha, Canh V. Pham, Tan D. Tran, Huan X. Hoang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12025 (`arXiv:2309.12025v1`); arXiv cs.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2309.12025v1` (`KSE.tex`).
- **Mathematical scope**: Covers all definitions, streaming algorithms, intermediate lemmas, approximation/query-complexity theorems, and application problem formulations in Sections I, III, IV.A, IV.B, V.A, V.B, V.C.1, and the Appendix of `arXiv:2309.12025v1`. Empirical runtime and query-count benchmarks on external Facebook and Intel Lab datasets in Section V.C.2 (`Tables I–II`, `Figures 1–2`) are experimental evaluations outside mathematical scope. Three minor pseudocode/statement discrepancies in Section IV (repaired so the paper's Appendix proofs go through verbatim, accompanied by compiling counterexamples to the literal wording) are documented in `## Formalization Notes`.
- **Shared library integration**: Formalizes $k$-sets and $k$-submodularity directly on the canonical `PaperLib` carrier `Optimization.KSubpartition` (`KSet := Optimization.KSubpartition`), `Optimization.IsKSubmodular`, `Optimization.kMarginalGain`, the Ward–Živný characterization, the $k = 1$ reduction to `TauCeti.IsSubmodular`, and polymatroid lifts via `IsPolymatroidFn` and `InformationTheory.cardSetCoverFn`; formalizes multi-topic Linear Threshold diffusion on `Digraph` and `MeasureTheory.Measure.pi`; formalizes $k$-type Sensor Placement entropy via `InformationTheory.subsetEntropyRVReal` and `InformationTheory.IsPolymatroidRank.isPolymatroidFn`; and expresses graph-cut witnesses via `SimpleGraph.edgeBoundaryFinset`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2309_12025/Defs.lean` | Transparent alias `KSet k V := Optimization.KSubpartition k V` and paper-specific $k$-set operations (`kPos`, `kPosNat`, `kSingleton`, `kRestrict`, disjoint-support lemmas). |
| `Papers/arxiv_2309_12025/Override.lean` | Pair-list construction `kOfPairs` and hybrid override identities for $(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$. |
| `Papers/arxiv_2309_12025/Submodular.lean` | Transparent aliases and 1-to-1 recalls for `IsKSubmodular`, `marginalGain`, `IsOrthantSubmodular`, `IsPairwiseMonotone`, Ward–Živný equivalence (`isKSubmodular_iff_orthantSubmodular_and_pairwiseMonotone`), $k = 1$ bridge (`isKSubmodular_one_iff_isSubmodular`), and polymatroid lift (`isKSubmodular_comp_indexedGraph_of_isPolymatroidFn`). |
| `Papers/arxiv_2309_12025/Knapsack.lean` | Knapsack cost `kCost`, `IsKnapsackFeasible`, `IsKnapsackOptimalOn`, `IsKnapsackOptimal`, optimal-solution existence on finite ground sets, $V_1$/$V_2$ budget-splitting bound, and deterministic `argmaxFin`. |
| `Papers/arxiv_2309_12025/LinearApprox.lean` | Single-pass Linear Approximation Algorithm `laa` (Algorithm 1), Lemmas 1–4 (`laa_lemma1`–`laa_lemma4`), and Theorem 1 (`laa_theorem1`: $1/19$-approximation in $nk$ loop queries and $\le nk + 1$ total queries). |
| `Papers/arxiv_2309_12025/RobustLinearApprox.lean` | Scaled threshold grid `rlaThresholds`, Robust Linear Approximation Algorithm `rla` (Algorithm 2), Lemma 5 (`rla_lemma5`), and Theorem 2 (`rla_theorem2`: $(1/5 - \varepsilon)$-approximation in $\le (3 + \frac{2\ln 19}{\varepsilon}) nk + 1$ queries). |
| `Papers/arxiv_2309_12025/ErrataCounterexamples.lean` | Concrete finite counterexamples `laaLiteral_counterexample`, `rlaLiteralGrid_counterexample`, and `rlaLemma5Literal_counterexample` for the three Section IV discrepancies in `## Formalization Notes`. |
| `Papers/arxiv_2309_12025/InfluenceMax.lean` | Multi-topic Linear Threshold diffusion (`unitIntervalMeasure`, `ltTopicMeasure`, `ltMeasure`, `ltStep`, `ltActiveSet`), `imkObjective`, `IsKIMKOptimal`, Kempe–Kleinberg–Tardos LT = live-edge equivalence (`ltTopicMeasure_ltActiveSet_eq_sum_liveEdge`, `imkObjective_eq_sum_liveEdge`), $k$-submodularity (`isKSubmodular_imkObjective`), `IsLambdaDeltaApprox`, a `Digraph (Fin 3)` witness, `laa_rla_imkObjective_approx`, and joint non-vacuity witness `demoWeights_laa_rla_joint_witness`. |
| `Papers/arxiv_2309_12025/SensorPlacement.lean` | Joint-entropy sensor placement objective `spkObjective`, `IsKSPKOptimal`, $k$-submodularity (`isKSubmodular_spkObjective`), `laa_rla_spkObjective_approx`, strictly non-monotone complete-graph cut witness `nonMonotoneCutFn`, joint non-vacuity witness `rla_nonMonotoneCutFn_joint_witness`, correlated binary sensor witness `witnessSensor_kspk_optimal`, and joint application witness `witnessSensor_laa_rla_joint_witness`. |

## Source-to-Lean Correspondence

| Source item (`KSE.tex`, `arXiv:2309.12025v1`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1 & Section III, eqs. (1)–(2): $k$-sets $(k+1)^V$ and $k$-submodularity | `KSet`, `IsKSubmodular` |
| Section III, eqs. (3)–(4): marginal gain, orthant submodularity, pairwise monotonicity, Ward–Živný characterization, $k = 1$ reduction | `marginalGain`, `IsOrthantSubmodular`, `IsPairwiseMonotone`, `isKSubmodular_iff_orthantSubmodular_and_pairwiseMonotone`, `isKSubmodular_one_iff_isSubmodular` |
| Definition 2 & Section III, eq. (5): $\mathsf{kSMK}$ problem | `kCost`, `IsKnapsackFeasible`, `IsKnapsackOptimalOn`, `IsKnapsackOptimal`, `exists_isKnapsackOptimal` |
| Algorithm 1: Linear Approximation Algorithm ($\mathsf{LAA}$) | `laaStep`, `laaRun`, `laaSuffix`, `laa` |
| Lemma 1: $f(\mathbf{o}_2) - f(\mathbf{o}_2^j) \le 2 f(\mathbf{x}^j)$ | `laa_lemma1` |
| Lemma 2: $f(\mathbf{x}') \ge f(\mathbf{x}^t) / 3$ | `laa_lemma2` |
| Lemma 3: $f(\mathbf{o}_2^t) \le 4 f(\mathbf{x}^t)$ (and tighter $2 f(\mathbf{x}^t)$) | `laa_lemma3` |
| Lemma 4: $f(\mathbf{x}') \ge f(\mathbf{o}_2) / 18$ | `laa_lemma4` |
| Theorem 1: $1/19$-approximation and query bound for $\mathsf{LAA}$ | `laa_theorem1`, `laa_loopQueries_eq`, `laa_totalQueries_le` |
| Algorithm 2: Robust Linear Approximation ($\mathsf{RLA}$) | `rlaTau`, `rlaThresholds`, `rlaCandStep`, `rlaCand`, `rlaCandBefore`, `rlaStep`, `rlaRun`, `rla` |
| Lemma 5: $f(\mathbf{o}) \le 3 f(\mathbf{s}_v) + c(\mathbf{o}) \tau_v$ | `rla_lemma5` |
| Theorem 2: $(1/5 - \varepsilon)$-approximation and $O(nk/\varepsilon)$ query bound for $\mathsf{RLA}$ | `rla_theorem2`, `rla_totalQueries_le_nat`, `rla_totalQueries_le_real` |
| Section V.A, eq. (6): Linear Threshold (LT) diffusion model and influence spread $\sigma(\mathbf{s})$ | `ltStep`, `ltActiveSet`, `imkObjective`, `imkObjective_eq_sum_liveEdge`, `isKSubmodular_imkObjective` |
| Section V.A, Definition 3: $\mathsf{kIMK}$ problem | `IsKIMKOptimal`, `laa_rla_imkObjective_approx` |
| Section V.B, Definition 4 & eq. (7): $\mathsf{kSPK}$ problem and entropy objective | `spkObjective`, `IsKSPKOptimal`, `isKSubmodular_spkObjective`, `laa_rla_spkObjective_approx` |
| Section V.C.1, eq. (8): $(\lambda, \delta)$-approximation of influence spread | `IsLambdaDeltaApprox` |

## 1. Algorithm 1 (`KSE.tex` lines 311–326): Marginal-Gain Coordinate Selection on $V_2$ and Post-Loop Comparison Query

- **Compiled source (`arXiv:2309.12025v1`, `KSE.tex` lines 311–321)**:
  Line 3 sets $i_e \leftarrow \arg\max_{i \in [k]} f((e, i))$ using the singleton
  objective value $f((e, i))$, and Lines 6–10 use the same coordinate $i_e$ when testing
  $\Delta_{(e, i_e)} f(\mathbf{x}) \ge c(e) f(\mathbf{x}) / B$ (Line 6) and inserting
  $(e, i_e)$ into $\mathbf{x}$ for small-cost elements $c(e) \le B / 2$.
- **Proof dependency (`KSE.tex` lines 583–596, 679)**:
  The proof of Lemma 1 (eq. (12) on line 583 and pairwise
  monotonicity on lines 588–589) uses
  $f(\mathbf{x}^{j-1} \sqcup (e_j, l)) - f(\mathbf{x}^{j-1}) \le f(\mathbf{x}^j) - f(\mathbf{x}^{j-1})$
  for all $l \in [k]$ and $\Delta_{(e_j, i_j)} f(\mathbf{x}^{j-1}) \ge 0$. These inequalities hold
  when $i_e$ maximizes the marginal gain $\Delta_{(e, i)} f(\mathbf{x})$ over $i \in [k]$ (matching
  Algorithm 2 Line 5, as noted on line 679: *"Due to the same selection rule
  between $(e, i_v)$ of Algorithm 2 and $(e, i_e)$ of Algorithm 1"*), rather than maximizing the
  singleton value $f((e, i))$.
- **Counterexample (`Papers.arxiv_2309_12025.laaLiteral_counterexample` in `ErrataCounterexamples.lean`)**:
  On $k = 2$, $V = \mathrm{Fin}\ 25$, uniform costs $c(e) = 1$, and budget $B = 50$, the normalized
  nonnegative $2$-submodular objective
  $f(X_0, X_1) = \frac{11}{10}\,\mathbf{1}_{X_0 \neq \emptyset} + |X_1|$ satisfies all hypotheses
  of Theorem 1 with $\mathrm{supp}(\mathbf{o}) \subseteq V_2$ and optimal value
  $f(\mathbf{o}) = 25.1$. Under the literal singleton rule `laaLiteral`, every element selects
  coordinate $0$ ($f((e, 0)) = 1.1 > 1 = f((e, 1))$), so after inserting $(0, 0)$ all subsequent
  elements have $\Delta_{(e, 0)} f(\mathbf{x}) = 0 < c(e) f(\mathbf{x}) / B$ and are rejected. Thus
  `laaLiteral` returns $f(\mathbf{s}) = 1.1$, simultaneously violating Lemma 3
  ($4 f(\mathbf{x}^t) = 4.4 < 25.1 = f(\mathbf{o}_2^t)$), Lemma 4
  ($18 f(\mathbf{x}') = 19.8 < 25.1 = f(\mathbf{o}_2)$), and Theorem 1
  ($19 f(\mathbf{s}) = 20.9 < 25.1 = f(\mathbf{o})$).
- **Formalized statement (`laa`, `laa_lemma1`–`laa_lemma4`, `laa_theorem1` in `LinearApprox.lean`)**:
  For $c(e) > B / 2$, `laaStep` evaluates $f((e, i))$ across $i \in [k]$ to update the best
  large-item singleton $\mathbf{s}_1$ ($k$ queries); for $c(e) \le B / 2$, `laaStep` maximizes
  $\Delta_{(e, i)} f(\mathbf{x})$ across $i \in [k]$ ($k$ queries, reusing the cached value
  $f(\mathbf{x})$). The single-pass loop therefore uses exact $nk$ queries (`laa_loopQueries_eq`),
  and comparing $f(\mathbf{s}_1)$ with $f(\mathbf{x}')$ in Line 12 (`KSE.tex` line 324) uses at most
  one additional query when $c(\mathbf{x}) > B$, giving $\le nk + 1$ total queries
  (`laa_totalQueries_le`). In addition, `laa_lemma3` establishes both the direct bound
  $f(\mathbf{o}_2^t) \le 2 f(\mathbf{x}^t)$ and the stated bound
  $f(\mathbf{o}_2^t) \le 4 f(\mathbf{x}^t)$ (Lemma 3).

---

## 2. Algorithm 2 (`KSE.tex` lines 399, 416): Scaling the Geometric Threshold Grid by $\Gamma$

- **Compiled source (`arXiv:2309.12025v1`, `KSE.tex` lines 399, 416)**:
  Line 2 defines the threshold set as
  $A \leftarrow \{(1 + \varepsilon)^i : i \in \mathbb{N},\, \Gamma \le (1 + \varepsilon)^i \le 19 \Gamma\}$,
  and Line 12 returns $\arg\max_{\mathbf{s}' \in \{\mathbf{s}_{\max}, \mathbf{s}_1, \dots, \mathbf{s}_{|S|}\}} f(\mathbf{s}')$
  (where $\mathbf{s}_{\max} = (e_m, i_m) = \arg\max_{e \in V, i \in [k]} f((e, i))$ on line 713).
- **Proof dependency (`KSE.tex` lines 698–705, 713–717)**:
  Since $(1 + \varepsilon)^i \ge 1$ for every $i \in \mathbb{N}$ when $\varepsilon > 0$, the
  unscaled set $\{(1 + \varepsilon)^i : i \in \mathbb{N}\} \cap [\Gamma, 19\Gamma]$ is empty
  whenever $19\Gamma < 1$ (for instance whenever $\mathrm{opt} < 1/19$), whereas line 705 requires
  a threshold $v \in A$ with $\mathrm{opt} / (1 + \varepsilon) \le v \le \mathrm{opt}$ and lines
  698–703 bound $|A|$ via $\log_{1+\varepsilon}(19)$ independent of objective scale. Because
  Algorithm 1 only tracks singletons in $V_1 = \{e \in V : c(e) > B/2\}$, $\mathbf{s}_{\max}$ over
  all $e \in V$ is tracked during the outer pass of Algorithm 2, and Line 12 returns
  `bestKSet f st.sMax cands` directly matching the paper's candidate set
  $\{\mathbf{s}_{\max}, \mathbf{s}_v : v \in A\}$.
- **Counterexample (`Papers.arxiv_2309_12025.rlaLiteralGrid_counterexample` in `ErrataCounterexamples.lean`)**:
  On $k = 2$, $V = \mathrm{Fin}\ 11$, $c(e) = 1$, $B = 11$, and $\varepsilon = 1/10$, the modular
  $2$-submodular objective $f(X_0, X_1) = (|X_0| + |X_1|) / 300$ has $\mathrm{opt} = 11 / 300$,
  so $19 \Gamma \le 209 / 300 < 1$. Consequently `rlaLiteralThresholds Γ ε = []` and `rlaLiteral`
  returns a singleton of value $1 / 300 < (1 / 5 - 1 / 10) \cdot (11 / 300) = 11 / 3000$, violating
  Theorem 2.
- **Formalized statement (`rlaThresholds`, `rla`, `rla_theorem2` in `RobustLinearApprox.lean`)**:
  `rlaThresholds Γ ε` uses the $\Gamma$-scaled geometric grid
  $A = \{\Gamma (1 + \varepsilon)^i : i \in \mathbb{N},\, \Gamma \le \Gamma (1 + \varepsilon)^i \le 19 \Gamma\}$,
  which is scale-invariant, has cardinality at most $\lfloor \frac{2 \ln 19}{\varepsilon} \rfloor + 1$
  for $0 < \varepsilon \le 1$ (`rlaThresholds_length_le_nat`), always contains $v \in A$ with
  $\mathrm{opt} / (1 + \varepsilon) \le v \le \mathrm{opt}$ whenever $0 < \Gamma \le \mathrm{opt} \le 19 \Gamma$
  (`exists_mem_rlaThresholds`), and yields the $(1/5 - \varepsilon)$-approximation ratio within
  $(3 + \frac{2 \ln 19}{\varepsilon}) nk + 1 = O(nk/\varepsilon)$ oracle queries (`rla_theorem2`).

---

## 3. Lemma 5 (`KSE.tex` lines 437–439): Cost-Scaled Density Threshold $c(o) \tau_v$

- **Compiled source (`arXiv:2309.12025v1`, `KSE.tex` lines 437–439)**:
  Lemma 5 states: *"For any $v \in A$, if there is no element
  $o \in \mathrm{supp}(\mathbf{o}) \setminus \mathrm{supp}(\mathbf{s}_v)$ so that
  $\Delta_{(o, \mathbf{o}(o))} f(\mathbf{s}_v^{< o}) \ge \tau_v$ and
  $c(\mathbf{s}_v^{< o}) + c(o) > B$, we have:
  $f(\mathbf{o}) \le 3 f(\mathbf{s}_v) + c(\mathbf{o}) \tau_v$."*
- **Proof dependency (`KSE.tex` lines 409, 687, 713, 726)**:
  Line 7 of Algorithm 2 (line 409) tests the density condition
  $\Delta_{(e, i_v)} f(\mathbf{s}_v) / c(e) \ge \tau_v$, i.e.,
  $\Delta_{(e, i_v)} f(\mathbf{s}_v) \ge c(e) \tau_v$. Likewise, eq. (29) in
  the proof of Lemma 5 (line 687) bounds rejected feasible elements by
  $\Delta_{(u_j, i_j)} f(\mathbf{s}_v^{< u_j}) \le c(u_j) \tau_v$, and Case 1 of Theorem 2
  (line 726) substitutes $\Delta_{(o, \mathbf{o}(o))} f(\mathbf{s}_v^{< o}) \ge \tau_v c(o)$. Thus
  the threshold comparison in Lemma 5 (and Case 1 on line 713) is the cost-scaled density bound
  $\Delta_{(o, \mathbf{o}(o))} f(\mathbf{s}_v^{< o}) \ge c(o) \tau_v$.
- **Counterexample (`Papers.arxiv_2309_12025.rlaLemma5Literal_counterexample` in `ErrataCounterexamples.lean`)**:
  On $k = 2$, $V = \mathrm{Fin}\ 2$, $c = (3/50, 1/20)$, $B = 1/10$, $\varepsilon = 1/10$, stream
  $[0, 1]$, and $f(\mathbf{x}) = \frac{6}{25}\,\mathbf{1}_{0 \in \mathrm{supp}(\mathbf{x})} + \mathbf{1}_{1 \in \mathrm{supp}(\mathbf{x})}$,
  the optimal solution is $\mathbf{o} = (1, 0)$ with $f(\mathbf{o}) = 1$ and $\Gamma = 1$, so
  $v = 1 \in A$ gives $\tau_v = \frac{2v}{5B} = 4$. At $v = 1$, element $0$ is accepted into
  $\mathbf{s}_v$ ($\frac{6/25}{3/50} = 4 \ge \tau_v$), and element $1$ is rejected solely by the
  budget constraint ($3/50 + 1/20 = 11/100 > B$). Because $\Delta_{(1, 0)} f(\mathbf{s}_v^{< 1}) = 1 < 4 = \tau_v$
  (even though $1 \ge c(1) \tau_v = 1/5$), the literal unscaled hypothesis holds vacuously while
  $3 f(\mathbf{s}_v) + c(\mathbf{o}) \tau_v = 3 \cdot \frac{6}{25} + \frac{1}{20} \cdot 4 = \frac{23}{25} < 1 = f(\mathbf{o})$.
- **Formalized statement (`rla_lemma5` in `RobustLinearApprox.lean`)**:
  `rla_lemma5` states the cost-scaled density hypothesis
  $c(o) \tau_v \le \Delta_{(o, i)} f(\mathbf{s}_v^{< o})$ alongside
  $B < c(\mathbf{s}_v^{< o}) + c(o)$, matching Algorithm 2 Line 7 and feeding directly into Case 1
  and Case 2 of `rla_theorem2`.
