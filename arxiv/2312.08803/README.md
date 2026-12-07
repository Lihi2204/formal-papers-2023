# Clustering with Few Disks to Minimize the Sum of Radii (`arXiv:2312.08803`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Clustering with Few Disks to Minimize the Sum of Radii* by Mikkel Abrahamsen, Sarita de Berg, Lucas Meijer, André Nusser, and Leonidas Theocharous (`arXiv:2312.08803`).

## Source & Attribution

- **Title**: *Clustering with Few Disks to Minimize the Sum of Radii*
- **Author(s)**: Mikkel Abrahamsen, Sarita de Berg, Lucas Meijer, André Nusser, Leonidas Theocharous
- **Copyright**: \Copyright{Mikkel Abrahamsen, Sarita de Berg, Lucas Meijer, André Nusser, Leonidas Theocharous}
- **Source**: https://arxiv.org/abs/2312.08803 (`arXiv:2312.08803v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, geometric separator theorems (Lemmas 1–4 and repaired Lemma 5), algorithm correctness proofs, exact operation counts (Algorithm 1 in arbitrary dimension $d \ge 1$ and repaired Algorithm 2 in $\mathbb{R}^2$), non-degenerate witnesses in $\mathbb{R}^2$ and $\mathbb{R}^3$, and formal disproofs of the literal wording of Lemma 5 and Algorithm 2 are proved unconditionally under standard Lean axioms.

The running-time bounds in Theorems 1, 2, and 3 are formalized as operation-level demonic `Cslib.DataStructure.StateTransitionSpec.CostHoare` contracts, randomized expected-amortized potential transfers via `Cslib.DataStructure.expectedAmortizedSequence`, and `Asymptotics.IsBigO` / `Cslib.CostIsBigO` envelopes parameterized by per-operation static/dynamic MEB charges matching Megiddo (1983), Welzl (1991), Eppstein (1992), and Agarwal–Matoušek (1995). Pure host-language continuations incur zero charge, while every static MEB/MED query, dynamic insertion/deletion, clear, radius query, and projection comparison is charged explicitly. No general-position assumption is required anywhere in the formalization.

## Formalized Results

All public declarations reside in `namespace Papers.arxiv_2312_08803` and are re-exported by `Papers.arxiv_2312_08803`.

| Paper item (`main.tex`) | Lean declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| §2 MEB, MED, $k$-MinSumRadius, defining sets, separators (`L176–207`) | `IsMinEnclosingBall`, `existsUnique_minEnclosingBall`, `meb`, `med`, `mebCenter`, `mebRadius`, `exists_definingSet_card_le`, `DefinesMEB`, `antipodal`, `diameterSegment`, `IsClustering`, `clusteringCost`, `IsOptimalClustering`, `optimalCost`, `exists_optimalClustering`, `Hyperplane`, `Hyperplane.Separates`, `Hyperplane.OrthogonalToDiameter` | `Defs.lean` | Canonical Euclidean space `EuclideanSpace ℝ (Fin d)` |
| Lemma 1 (, `L190–198`) | `exists_optimalClustering_disjoint_meb` | `Prelims.lean` | Arbitrary dimension $d$ and any $k > 0$ |
| Lemma 2 (, `L201–203`) | `no_empty_half`, `no_empty_half_card_eq` | `Prelims.lean` | Generalizes to any nonempty finite $Q \subset \mathbb{R}^d$ |
| Lemma 3 (, `L249–256`) | `exists_optimal_twoClustering_separated_plane` | `TwoClustering.lean` | Planar specialization of Lemma 4 |
| Lemma 4 (, `L334–340`) | `exists_optimal_twoClustering_separated_Rd` | `TwoClustering.lean` | Generalizes to any defining subset $Q \subseteq P$ in $\mathbb{R}^d$ ($d \ge 1$) |
| Algorithm 1 (, `L227–247`, §3.3 `L342–352`) | `minSumRadiusSpec`, `nativeMinSumRadiusImpl`, `liftProjSort`, `exists_prefix_eq_of_strict_sep`, `twoMinSumRadiusClient`, `twoMinSumRadiusClient_correct`, `twoMinSumRadiusClient_counts` | `AlgTwo.lean` | Adaptive `StateTransitionSpec.Client` using `Cslib.Query.mergeSort`; no general-position assumption |
| Theorem 1 (, `L217–219`) | `costHoare_twoMinSumRadius`, `expectedAmortized_of_historyBounded`, `thm_k2_expected`, `thm_k2_worstCase`, `thm_k2_costIsBigO_expected`, `thm_k2_costIsBigO_worstCase` | `Complexity.lean` | Expected $\mathcal{O}(n \log^2 n \log^2 \log n)$ and worst-case $\mathcal{O}(n \log^4 n)$ |
| Theorem 2 (`L345–347`) | `thm_k2_Rd`, `thm_k2_Rd_costIsBigO` | `Complexity.lean` | $\mathcal{O}(n^{2 - 1 / (\lceil d/2 \rceil + 1) + \varepsilon})$ for all $d \ge 1$, $\varepsilon > 0$ |
| Lemma 5 (, `L425–431`) — repaired | `exists_optimal_threeClustering_separated_plane` | `ThreeClustering.lean` | Sharp repair dropping "containing $q$"; see `## Formalization Notes` |
| Lemma 5 (`L429–430`) — literal counterexample | `counterexampleP`, `counterexampleP_defining`, `counterexampleP_optimalCost_le`, `counterexampleP_cut_cost_gt`, `not_k3_separator_literal`, `counterexampleP_repaired_separator_witness` | `Counterexample.lean` | 9-point rational witness under standard Lean axioms |
| Algorithm 2 (, `L437–459`) — repaired & literal suboptimality | `threeMinSumRadiusClient`, `threeMinSumRadiusClient_correct`, `threeMinSumRadiusClient_counts`, `IsLiteralAlgK3Candidate`, `literalAlgK3_candidate_not_optimal` | `AlgThree.lean` | Evaluates both `(MED(A), 2-MSR(B))` and `(MED(B), 2-MSR(A))` per cut |
| Theorem 3 (, `L412–414`) | `costHoare_threeMinSumRadius`, `thm_k3_expected`, `thm_k3_worstCase`, `thm_k3_costIsBigO_expected`, `thm_k3_costIsBigO_worstCase` | `Complexity.lean` | Expected $\mathcal{O}(n^2 \log^2 n \log^2 \log n)$ and worst-case $\mathcal{O}(n^2 \log^4 n)$ |
| Intended-domain witnesses & native realizations | `witnessPlane4`, `witness_plane4_joint`, `counterexampleP_optimalCost_strict_bounds`, `witness_counterexampleP_joint`, `witness3D5`, `witness_3D5_joint` | `Witnesses.lean` | Non-degenerate instances in $\mathbb{R}^2$ and $\mathbb{R}^3$ with `CostHoare.exists_executes` |

## Formalization Notes

### Lemma 5 and Algorithm 2 (`main.tex:429–430`, `446–447`, `arXiv:2312.08803`)

The stated wording of Lemma 5 (, `main.tex:429–430`) asserts that for any planar point set $P$ and three points $p_1, p_2, p_3 \in P$ defining $\mathrm{MED}(P)$, there exist an optimal $3$-MinSumRadius clustering $C_1, C_2, C_3$, a point $q \in \{p_1, p_2, p_3\}$, and a line $\ell$ orthogonal to the diameter $d(q)$ such that $\ell$ separates **the cluster containing $q$** from the other two clusters. Correspondingly, Algorithm 2 (, `main.tex:446–447`) evaluates only the partition $(A, B)$ with $p_i \in A$ as $(\mathrm{MED}(A), \text{2-\textsc{MinSumRadius}}(B))$.

In the proof of Lemma 5, however, Case 1 (`main.tex:491`) and Case 2 (`main.tex:493–496`, which introduces the antipodal point $p_3^*$ and reduces to Case 1) establish only that $\ell_1$ separates **one** of the clusters — possibly the cluster containing $p_3^*$ rather than the cluster containing $q = p_3$ — from the remaining two clusters.

We verify under standard Lean axioms that the stronger literal wording fails on an explicit 9-point rational planar instance `Papers.arxiv_2312_08803.counterexampleP` whose minimum enclosing disk is the unit disk uniquely defined by `{ceP1, ceP2, ceP3}` (`Papers.arxiv_2312_08803.counterexampleP_defining`) and whose optimal $3$-MinSumRadius cost is at most `1517 / 1700` (`Papers.arxiv_2312_08803.counterexampleP_optimalCost_le`):

- `Papers.arxiv_2312_08803.not_k3_separator_literal`: no optimal $3$-MinSumRadius clustering of `counterexampleP` admits a point $q \in \{ceP1, ceP2, ceP3\}$ and a line $\ell \perp d(q)$ separating the cluster containing $q$ from the other two clusters.
- `Papers.arxiv_2312_08803.literalAlgK3_candidate_not_optimal`: every candidate $3$-clustering considered by literal Algorithm 2 (`IsLiteralAlgK3Candidate`, covering both optimal $2$-clusterings and all cuts with $q \in A$) on `counterexampleP` has cost strictly greater than `1517 / 1700` and is not optimal.

**Sharp repair:** Dropping the requirement that the separated cluster be the one containing $q$ yields `Papers.arxiv_2312_08803.exists_optimal_threeClustering_separated_plane` (which holds unconditionally on every planar point set and is witnessed on `counterexampleP` by `counterexampleP_repaired_separator_witness`). Checking both orientations $(\mathrm{MED}(A), \text{2-\textsc{MinSumRadius}}(B))$ and $(\mathrm{MED}(B), \text{2-\textsc{MinSumRadius}}(A))$ for each separator cut yields repaired Algorithm 2 (`Papers.arxiv_2312_08803.threeMinSumRadiusClient`), proved unconditionally optimal in `threeMinSumRadiusClient_correct` while preserving Theorem 3's expected $\mathcal{O}(n^2 \log^2 n \log^2 \log n)$ and worst-case $\mathcal{O}(n^2 \log^4 n)$ running-time bounds (`thm_k3_expected`, `thm_k3_worstCase`).

## Upstream Libraries Used

- **Mathlib**: `EuclideanSpace ℝ (Fin d)`, `Metric.closedBall`, `Metric.sphere`, `convexHull`, Carathéodory's theorem (`convexHull_eq_union`), Hahn–Banach convex separation (`geometric_hahn_banach_point_closed`), `Asymptotics.IsBigO`, `Real.log`, `Real.rpow`, `Nat.clog`.
- **Cslib**: `Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas` (`Cslib.Query.mergeSort`, `mergeSort_perm`, `mergeSort_sorted`, `mergeSort_countQueries_le`).
- **CslibFrontier**: `CslibFrontier.DataStructure.StateTransition` (`StateTransitionSpec.ofFn`, `Client`, `runClient`), `StateTransition.Impl` (`StateTransitionImpl.ofFn`, `Executes`), `StateTransition.CostHoare` (`CostHoare`, `costHoare_iff_ofFn`, `CostHoare.exists_executes`), `StateTransition.ExpectedAmortized` (`expectedAmortizedSequence`), and `Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`).
