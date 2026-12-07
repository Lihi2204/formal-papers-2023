# Formalization of `arXiv:2303.12532`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin Schmidt,
*Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for Semi-Supervised
Support Vector Machines* (`arXiv:2303.12532v2`).

## Scope

All mathematical definitions, formulations, lemmas, propositions, theorems, and algorithmic
guarantees in Sections 2–5 (and the SVM feasibility remark in Section 6.3) of `arXiv:2303.12532`
are formally proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external megatheorems.

- The feature space is generalized from `\mathbb{R}^d` to any real inner product space
  `[NormedAddCommGroup H] [InnerProductSpace ℝ H]`, with concrete non-degenerate two-dimensional
  joint non-vacuity witnesses in `EuclideanSpace ℝ (Fin 2)`.
- One minor typographical sign discrepancy in the labeled margin constraint of Problem `(P6)`
  (Section 5, `C2S3VM-as-warm-start.tex:121`) is formally refuted by a counterexample and
  repaired with full equivalence and Algorithm 3 global optimality proved; see
  [Formalization Notes](#formalization-notes).
- Sections 6–7 (`numerical-results.tex`, `conclusion.tex`) and the appendices
  (`instance-table.tex`, `further-numerical-results.tex`, `simple-sample-numerical-results.tex`,
  `parameter-choices.tex`, `performancepersize.tex`) report computational experiments, figures,
  and hyperparameter discussions rather than mathematical theorems; the mathematical SVM
  warm-start feasibility observation in Section 6.3 (`numerical-results.tex:171-205`) is
  formalized in `Witnesses.lean`.

## Module Structure

- `Papers/arxiv_2303_12532/Formulation.lean` — Section 2 (`miqp-formulation.tex`): Problems
  `(P1)`, `(P2)`, `(P3)` (`CS³VM`), Lemma 1, and Theorem 2 (including the closed-form valid
  big-$M$ bound, Equation (1)).
- `Papers/arxiv_2303_12532/ReClustering.lean` — Section 3 (`clustering-unlabeled-points.tex`):
  MSSC loss and centroid norm bound, Problem `(P4)`, Proposition 1, Algorithm 1 (`RCM`),
  Theorem 3, and Theorem 4.
- `Papers/arxiv_2303_12532/ImprovedReClustering.lean` — Section 4 (`further-improvements.tex`):
  Hyndman–Fan empirical quantile (Section 4.1), Theorem 5, Algorithm 2 (`IRCM`), Theorem 6,
  and Theorem 7.
- `Papers/arxiv_2303_12532/WarmStart.lean` — Section 5 (`C2S3VM-as-warm-start.tex`): Problem
  `(P5)`, Lemma 8 and its positive-side adaptation, literal `(P6)` counterexample, repaired
  `(P6)` equivalence, and Algorithm 3 (`WIRCM`) invariants and global optimality.
- `Papers/arxiv_2303_12532/Witnesses.lean` — Section 6.3 SVM warm-start upper bound remark
  (`numerical-results.tex:171-205`) and non-degenerate `EuclideanSpace ℝ (Fin 2)` joint
  non-vacuity witnesses for all main results and algorithm traces.

## Canonical Shared Carriers Reused

- Real inner product feature space: `[NormedAddCommGroup H] [InnerProductSpace ℝ H]` and
  `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- Linear score & SVM primal slack feasibility/objective: `Optimization.svmScore`,
  `Optimization.IsSVMPrimalFeasible`, `Optimization.svmPrimalSlackObj`
  (`PaperLib.Optimization.SupportVectorMachine.Basic`).
- Binary variables & big-$M$ predicates: `Optimization.IsBinary`, `Optimization.IsBinaryVec`,
  `Optimization.BigMLower`, `Optimization.BigMUpper`
  (`PaperLib.Optimization.IntegerProgramming.BlockFixing`).
- Cluster partitions, MSSC within-cluster sum of squares, and affine centroids:
  `ProbabilityTheory.IsClusterPartition`, `ProbabilityTheory.partitionWCSS`
  (`PaperLib.Statistics.Clustering.KMeans`), `Finset.centroid`
  (`TauCeti.LinearAlgebra.AffineSpace.Centroid`).
- Order statistics for empirical quantiles: `TauCeti.orderStatistic`
  (`TauCeti.Data.Fin.Tuple.OrderStatistic`).

## Statement Correspondence

| Paper item | Source location | Lean declaration (`Papers.arxiv_2303_12532`) |
| :--- | :--- | :--- |
| Problems `(P1)`, `(P2)`, `(P3)` | `miqp-formulation.tex:17-136` | `IsL2SVMFeasible`, `IsP2Feasible`, `IsCS3VMFeasible`, `IsCS3VMOptimal`, `cs3vmObj` |
| Lemma 1 | `miqp-formulation.tex:175-286` | `lemma1_bound_optimal_cs3vm` |
| Theorem 2 & Equation (1) (valid big-$M$) | `miqp-formulation.tex:291-327` | `validBigM`, `theorem2_valid_bigM_cs3vm` |
| MSSC loss & centroid bound | `clustering-unlabeled-points.tex:16-28,72-75` | `msscLoss`, `msscLoss_centroid_le`, `norm_centroid_le_dataMaxNorm` |
| Problem `(P4)` | `clustering-unlabeled-points.tex:36-59` | `IsClusteredCS3VMFeasible`, `IsClusteredCS3VMOptimal` |
| Proposition 1 | `clustering-unlabeled-points.tex:62-78` | `proposition1_valid_bigM_clustered` |
| Algorithm 1 (`RCM`) | `clustering-unlabeled-points.tex:94-125` | `HyperplaneCutsCluster`, `splitCutClusters`, `RCMTrace` |
| Theorem 3 | `clustering-unlabeled-points.tex:140-156` | `theorem3_rcm_finite_termination` |
| Theorem 4 | `clustering-unlabeled-points.tex:163-241` | `theorem4_rcm_feasible_upper_bound`, `theorem4_of_rcmTrace` |
| Empirical quantile (Section 4.1) | `further-improvements.tex:55-79` | `empiricalQuantile`, `finsetQuantile`, `finsetQuantile_one` |
| Algorithm 2 (`IRCM`) | `further-improvements.tex:103-162` | `IRCMTrace`, `ircm_G_subset_P` |
| Theorem 5 | `further-improvements.tex:179-253` | `ircmZ`, `ircmEta`, `theorem5_updated_bigM_upper_bound` |
| Theorem 6 | `further-improvements.tex:261-290` | `theorem6_ircm_finite_termination_lt`, `theorem6_ircm_finite_termination` |
| Theorem 7 | `further-improvements.tex:303-325` | `theorem7_ircm_feasible_upper_bound`, `theorem7_of_ircmTrace` |
| Problem `(P5)` & Lemma 8 | `C2S3VM-as-warm-start.tex:11-95` | `IsP5Feasible`, `IsP5Optimal`, `lemma2_p5_upper_bound`, `lemma2_p5_fix_neg` |
| Positive-side adaptation of Lemma 8 (Section 5) | `C2S3VM-as-warm-start.tex:97-106` | `IsP5PosFeasible`, `IsP5PosOptimal`, `lemma2_p5Pos_upper_bound`, `lemma2_p5Pos_fix_pos` |
| Problem `(P6)` discrepancy & repair | `C2S3VM-as-warm-start.tex:111-147` | `IsP6LiteralFeasible`, `p6_literal_mixed_sign_erratum_counterexample`, `IsP6Feasible`, `theorem_p6_repaired_equivalence` |
| Algorithm 3 (`WIRCM`) | `C2S3VM-as-warm-start.tex:185-237` | `WIRCMStep`, `WIRCMTrace`, `wircm_invariant_and_optimality` |
| SVM feasible upper bound remark (Section 6.3) | `numerical-results.tex:171-205` | `svmInducedZ`, `svmInducedEta`, `svm_solution_feasible_cs3vm` |

## Source & Attribution

- **Title**: *Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for Semi-Supervised Support Vector Machines*
- **Author(s)**: Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt
- **Copyright**: Copyright © 2023 Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12532 (`arXiv:2303.12532v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin Schmidt,
*Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for Semi-Supervised
Support Vector Machines* (`arXiv:2303.12532v2`).

### 1. Mixed bias sign in Problem `(P6)` (Section 5, `C2S3VM-as-warm-start.tex:121`)

- **Compiled statement**: In Section 5 (`C2S3VM-as-warm-start.tex:111-147`), the paper states that
  the solution of Problem `(P3)` can be found by solving Problem `(P6)`, where `S_p \subseteq P_u`
  and `S_n \subseteq N_u`. However, the labeled margin constraint printed at
  `C2S3VM-as-warm-start.tex:121` reads
  $$y_i (\omega^\top x^i - b) \geq 1 - \xi_i, \quad i \in [1, n],$$
  with `-b`, whereas all unlabeled big-$M$ and side-fixing constraints in `(P6)`
  (`C2S3VM-as-warm-start.tex:124-133`) and all constraints of `(P3)`
  (`miqp-formulation.tex:107-112`) and `(P5)` (`C2S3VM-as-warm-start.tex:38-51`) use `+b`.
- **Discrepancy**: With `-b` on labeled samples and `+b` on unlabeled samples, Problem `(P6)` is
  not equivalent to Problem `(P3)` when `S_n` (or `S_p`) is nonempty. Under all standing
  hypotheses of the paper (`C_1 = 1 > 0`, `C_2 = 1 > 0`, `y \in \{-1, 1\}^n` with both classes
  present, `\tau = 0 \leq m`, `M = \mathrm{validBigM}`), on `EuclideanSpace ℝ (Fin 2)` with
  `x_L = [(2, 0), (0, 0)]`, `y_L = [1, -1]`, `x_U = [(0, 0)]`, `S_p = \emptyset`, `S_n = \{0\}`:
  - `(w^* = (1, 0), b^* = -1, \xi^* = 0, \eta^* = (0, 0), z^* = 0)` is globally optimal for
    `(P3)` with optimal objective `1/2`, and `S_n \subseteq N_u`;
  - literal `(P6)` is feasible, yet every feasible point of literal `(P6)` has objective value at
    least `1 > 1/2`.
- **Formal disproof (under standard Lean axioms)**:
  `Papers.arxiv_2303_12532.p6_literal_mixed_sign_erratum_counterexample` in
  `Papers/arxiv_2303_12532/WarmStart.lean`.
- **Repair and downstream verification**: Replacing `-b` by `+b` in the labeled margin constraint
  of `(P6)` (`y_i (\omega^\top x^i + b) \geq 1 - \xi_i`, formalized as
  `Papers.arxiv_2303_12532.IsP6Feasible` and `Papers.arxiv_2303_12532.IsP6Optimal`) restores
  exact equivalence with `(P3)` for every `S_p \subseteq P_u`, `S_n \subseteq N_u`, and
  `M \geq 2 \sqrt{2 f^*} \max_i \|x^i\| + 1`
  (`Papers.arxiv_2303_12532.theorem_p6_repaired_equivalence`), as well as the global optimality
  guarantee of Algorithm 3 (`WIRCM`, `Papers.arxiv_2303_12532.wircm_invariant_and_optimality`).

### 2. Explicit non-degeneracy assumptions

- **Nonempty binary label classes**: In Lemma 1 (`lemma1_bound_optimal_cs3vm`), Theorem 2
  (`theorem2_valid_bigM_cs3vm`), Proposition 1 (`proposition1_valid_bigM_clustered`), Theorem 4
  (`theorem4_rcm_feasible_upper_bound`), Theorem 5 (`theorem5_updated_bigM_upper_bound`),
  Theorem 7 (`theorem7_ircm_feasible_upper_bound`, `theorem7_of_ircmTrace`), repaired `(P6)`
  equivalence (`theorem_p6_repaired_equivalence`), and Algorithm 3
  (`wircm_invariant_and_optimality`), the bias bound `|b^*| \leq \|\omega^*\| \max_i \|x^i\| + 1`
  relies on both labeled classes being present (`\exists i, y_i = 1` and `\exists i, y_i = -1`);
  otherwise `b` can be shifted arbitrarily in one direction without increasing the objective. These
  standard binary-classification assumptions are stated explicitly in the Lean theorems.
- **Cardinality target bound (`\tau \leq m`) and nonempty clusters**: In Theorem 2, Proposition 1,
  and the `validBigM` upper-bound branches of Theorems 4 and 7, the canonical feasible point
  `(\omega = 0, b = 1, \eta_1 = 0, \eta_2 = m - \tau, z = 1)` requires `\eta_2 = m - \tau \geq 0`,
  i.e., `\tau \leq m` (the target positive count does not exceed the number `m` of unlabeled
  points). Likewise, clustered formulations `(P4)` and `RCMTrace`/`IRCMTrace` explicitly assume
  every cluster is nonempty (`e_j \geq 1`) and initial partitions are nonempty (`k^1 \geq 1`).

### 3. Algorithm 2 (`IRCM`) trace clarifications, merged centroids, and Lemma 8 numbering

- **Uncut discarded clusters**: Consistent with the Section 4.1 prose, clusters discarded as far
  from the current hyperplane have all points strictly on one side and are therefore uncut.
  `IRCMTrace` records this explicitly (`added_subset`) so that cluster reactivation and splitting
  preserve the finite-termination bound in Theorem 6 (`theorem6_ircm_finite_termination_lt`,
  `theorem6_ircm_finite_termination`).
- **Indexing of `J_{t+1}` and `G^t_j` notation**: To avoid the pseudocode forward reference to
  `(\omega^{t+1}, b^{t+1})` when defining the reactivated-cluster set, `IRCMTrace` indexes the
  reactivated set at step `t + 1` as `J (t + 1)` (terminating when `J T = \emptyset` and no
  cluster in `P T` is cut, connecting to Theorem 7 via `theorem7_of_ircmTrace`). The index typo
  in `G^t_j` is resolved to `x^\ell \in C_j`.
- **Merged-cluster centroids in Theorem 7**: In `theorem7_of_ircmTrace`, each merged block `B`
  combining discarded clusters with a residual cluster on the same side is represented in `(P4)`
  by the merged cluster `q = B.biUnion id` with centroid `q.centroid ℝ xU` and weight `q.card`,
  matching the exact `(P4)` clustered objective on the reduced partition.
- **Lemma 8 counter**: Because the source LaTeX defines `lem` sharing its numbering counter with
  `thm`, the lemma in Section 5 compiles as **Lemma 8** (following Lemma 1 and Theorems 2–7).
  The corresponding Lean declarations retain the internal names `lemma2_p5_upper_bound`,
  `lemma2_p5_fix_neg`, `lemma2_p5Pos_upper_bound`, and `lemma2_p5Pos_fix_pos`.
