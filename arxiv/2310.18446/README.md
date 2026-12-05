# Lean 4 Formalization of `arXiv:2310.18446v5`

Formalization of Xiaoyang Xu and Hu Ding, *"A Novel Skip Orthogonal List for Dynamic Optimal Transport Problem"* (`arXiv:2310.18446v5`, AAAI 2024), in Lean 4 (`namespace Papers.arxiv_2310_18446`). All proofs compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms. Two statement-constant discrepancies discovered during formalization (the `(1 - p)^2` missing factor in Lemma 2 and swapped `p ↔ 1 - p` run-length probabilities in Theorem B.1's proof) are witnessed by concrete Lean 4 counterexamples and paired with proved sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Novel Skip Orthogonal List for Dynamic Optimal Transport Problem*
- **Author(s)**: Xiaoyang Xu, Hu Ding
- **Copyright**: Copyright © 2023 Xiaoyang Xu, Hu Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.18446 (`arXiv:2310.18446v5`); DOI: https://doi.org/10.1609/aaai.v38i18.30073; arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

- **Formalized in full (under standard Lean axioms)**:
  - **Optimal Transport & Network Simplex** (Section 2.1, *Optimal Transport*): discrete optimal transport plans on `MeasureTheory.IsWeightVec` and `MeasureTheory.IsDiscreteCoupling`, extended network-flow equivalence on `A ⊕ B`, spanning-tree basis orientations via `Digraph.IsOrientationOf`, complementary slackness, adjusted costs, and LP optimality.
  - **Euler Tour Representation** (Section 2.2, *Euler Tour Technique*, Definition 1): looped bidirected tree digraph `eulerTourDigraph T`, exact arc count `|E_D| = 3|V| - 2`, balance and closed Eulerian trail existence (`Digraph.exists_closed_isEulerianTrail_iff`), and induced circular orders on `EulerTourArc T`.
  - **2D Skip Orthogonal Lists & Lazy Propagation** (Section 3.1, Definitions 2–3, Eq. (6), and Appendix B): product geometric height measure `canonicalSkipMeasure`, 1D and 2D cyclic domination partition, top-layer range addition `applyTopLayerRangeAdd`, exact `globalMinQuery`, downward lazy tag propagation `pushDownLayer`, and a concrete 3-level `ZMod 4` witness.
  - **Space Complexity** (Appendix A, Theorem A.1 and Lemmas 1–2): conditional geometric factorizations, Hoeffding big-level bound (Lemma 1), small-level run-length tail bound (Lemma 2, including concrete counterexamples `smallbound_constant_counterexample` / `smallbound_statement_counterexample` and sharp repair `smallLevelNodes_tail_bound`), quadratic space with high probability (Theorem A.1), and exact expected space.
  - **Top-Level Size Bounds** (Appendix B.4, Lemmas 3–5): exact inductive recurrences and first/second moment bounds `< 1/p` and `< 2/p^2 - 1/p` (Lemma 3), off-diagonal rectangular top-layer size `< n/p` (Lemma 4), and `O(1)` whole-list top layer (Lemma 5).
  - **Cut, Link, Insert & Dynamic Network Simplex** (Sections 3.2 and 4, Appendix B.1–B.3, Theorem B.1, Eq. (7), Algorithm 1, and Theorem D.1): tree edge cut decomposition, expected removed cross nodes, literal paper recurrences plus counterexample and repaired `O(n)` / `O(n + m)` affected-node expectations for `Cut` (Theorem B.1) and `Link`, spatial/weight modification correctness and `O(|V|)` `Insert`, 4-piece lazy-consistent post-pivoting dual updates, unified `O(|V|)` simplex iteration complexity (Theorem D.1), and a concrete `2 × 2` pivot witness.
- **Non-theorem empirical & concluding sections (Sections 5–6, Appendix C)**:
  - Section 5 (*Experiments*), Figure 6, Appendix C (*Supplementary Experiments*), and Section 6 (*Conclusion and Future Work*) describe empirical C++20/PyBind11/Python runtime benchmarks against POT Network Simplex and Sinkhorn on synthetic Gaussian and MNIST datasets together with cache-locality engineering remarks; these empirical timing plots and implementation remarks contain no formal mathematical theorems to prove.

## Module Structure

| Module | Main Formalized Content |
| :--- | :--- |
| `Papers/arxiv_2310_18446.lean` | Root entry point re-exporting all modules in `Papers.arxiv_2310_18446` |
| [`Defs.lean`](Papers/arxiv_2310_18446/Defs.lean) | Discrete OT, network flow, spanning-tree potentials, Euler tour digraph, 2D Skip Orthogonal List definitions & lazy consistency invariants |
| [`Domination.lean`](Papers/arxiv_2310_18446/Domination.lean) | 1D/2D cyclic domination partition, `applyTopLayerRangeAdd`, `globalMinQuery`, `pushDownLayer`, and concrete `ZMod 4` witness |
| [`BigLevelSpace.lean`](Papers/arxiv_2310_18446/BigLevelSpace.lean) | Layer sizes `skipLayerSize`, conditional geometric factorization, and Lemma 1 (Appendix A) |
| [`SpaceComplexity.lean`](Papers/arxiv_2310_18446/SpaceComplexity.lean) | Lemma 2 (Appendix A) counterexamples and repaired `O(log^3 n)` bound, Theorem A.1, and exact expected space |
| [`TopLevelBounds.lean`](Papers/arxiv_2310_18446/TopLevelBounds.lean) | Lemma 3, Lemma 4, and Lemma 5 (Appendix B.4) |
| [`CutPaperRecurrences.lean`](Papers/arxiv_2310_18446/CutPaperRecurrences.lean) | Binomial/geometric-run lemmas and literal paper recurrences `diagCutExp`, `offDiagCutExp` |
| [`CutAffectedLayers.lean`](Papers/arxiv_2310_18446/CutAffectedLayers.lean) | Multi-level cut-affected node counts (`diagCutAffected`, `offDiagCutAffected`) and single-step Bernoulli factorization |
| [`CutAffectedExpectation.lean`](Papers/arxiv_2310_18446/CutAffectedExpectation.lean) | Repaired `O(n)` and `O(n + m)` cut-affected expectation bounds and concrete counterexample `diagCut_paper_bound_counterexample` |
| [`CutPartition.lean`](Papers/arxiv_2310_18446/CutPartition.lean) | Tree edge-side cut partition `eulerTourArcCutEquiv`, 4-piece decomposition, circular-order preservation, and `𝔼[removedCutNodes]` |
| [`CutAndLink.lean`](Papers/arxiv_2310_18446/CutAndLink.lean) | Theorem B.1 (`cut_expected_complexity_linear`) and Procedure `Link` (`linkTree`, `link_expected_complexity_linear`) |
| [`DynamicSimplex.lean`](Papers/arxiv_2310_18446/DynamicSimplex.lean) | Unique tree potentials, post-pivoting basis/dual updates, spatial/weight/insertion dynamic OT, Theorem D.1, and `2 × 2` pivot witness |

## Verification

Verified on frozen repository state under Lean `v4.36.0` (`warningAsError = true`) via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2310_18446`
- `lake exe axioms --module Papers.arxiv_2310_18446` (confirming only `propext`, `Classical.choice`, and `Quot.sound`)

## Formalization Notes

Mathematical formalization notes for Xiaoyang Xu and Hu Ding, *"A Novel Skip Orthogonal List for Dynamic Optimal Transport Problem"* (`arXiv:2310.18446v5`, AAAI 2024). All discrepancies below were found during formal verification of the compiled LaTeX source (`body.tex`, `appendix.tex`); every counterexample and repaired statement is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Small-Level Tail Threshold Constant in Lemma 2 (Appendix A, `appendix.tex:75-78, 90-92`)

#### Discrepancy

In Appendix A (`appendix.tex:75-78`), Lemma 2 states:
$$
\Pr\!\left[N_s > \frac{8}{\ln\frac{1}{p}\,(1-p)^2}\ln^3 n\right] \le \frac{4\ln n}{(1-p)^2 n^2}.
$$
In the proof (`appendix.tex:82-92`), the index $j$ ranges over $1, \dots, M$ with $M = \lfloor \frac{4}{(1-p)^2} \ln n \rfloor$, and each part satisfies $k_j \le \frac{2}{j\ln(1/p)}\ln n$ with probability at least $1 - \frac{1}{n^2}$. Summing $j^2 k_j$ gives
$$
N_s \le \frac{2\ln n}{\ln(1/p)} \sum_{j=1}^{M} j = \frac{\ln n}{\ln(1/p)}\, M(M+1), \qquad \text{with } \sum_{j=1}^M j = \frac{M(M+1)}{2} > \frac{M^2}{2}\ (M \ge 1),
$$
where substituting $M \approx \frac{4}{(1-p)^2}\ln n$ produces $(1 - p)^4$ (together with the linear $+1$ term from $M(M+1)/2$ and floor boundary slack when $M < 1$), rather than the $(1 - p)^2$ denominator written in `appendix.tex:77, 92`. (Line 90 also writes the union-bound success probability as $1 - \frac{4}{(1-p)^2}\ln n$ with the $n^2$ denominator omitted, though line 77 includes $n^2$.)

#### Concrete Counterexamples & Repair in Lean 4

- `Papers.arxiv_2310_18446.smallbound_constant_counterexample` (`SpaceComplexity.lean`): proves $\sum_{j=1}^M j = M(M+1)/2$ and $M^2 / 2 < \sum_{j=1}^M j$ for every $M \ge 1$ (explicitly witnessed at $M = 1$).
- `Papers.arxiv_2310_18446.smallbound_statement_counterexample` (`SpaceComplexity.lean`): at $n = 2$ (`S = Fin 2`) and $p = 1/100 \in (0, 1)$, proves under `canonicalSkipMeasure (Fin 2) (1 / 100)` that
  $$
  \frac{4\ln 2}{(1 - 1/100)^2 \cdot 2^2} < \Pr\!\left[N_s > \frac{8}{\ln(100)(1 - 1/100)^2}\ln^3 2\right] = 1,
  $$
  refuting the literal bound of Lemma 2 without the extra $(1 - p)^2$ factor.
- `Papers.arxiv_2310_18446.smallLevelNodes_tail_bound` (`SpaceComplexity.lean`): proves the sharp repaired bound for all finite nonempty $S$ with $|S| \ge 2$ and $p \in (0, 1)$,
  $$
  \Pr\!\left[N_s > \left(\frac{32}{\ln(1/p)(1-p)^4} + \frac{64}{(1-p)^6}\right)\ln^3 |S|\right] \le \frac{4\ln |S|}{(1-p)^2 |S|^2},
  $$
  which cleanly yields Theorem A.1 (`skipTotalNodes_quadratic_whp`).

---

### 2. Swapped `p` vs. `1 - p` in Cut Recurrence Coefficients in Theorem B.1 (Appendix B.1, `appendix.tex:261, 295-300, 311`)

#### Discrepancy

In Appendix B.1 (`appendix.tex:261, 295, 311`), the proof of Theorem B.1 writes the level-$0$ run-length probability of having $k - 1$ consecutive nodes of height $0$ followed by one node of height $\ge 1$ as $p^{k-1}(1 - p)$ (and symmetrically $p^{i+j-2}(1 - p)^2$ in `G(n, m)` at `appendix.tex:311`), whereas for promotion probability $p \in (0, 1)$ (where a key stays at level $0$ with probability $1 - p$ and advances to level $\ge 1$ with probability $p$, as used in `appendix.tex:88, 437, 443`), that probability is $(1 - p)^{k-1} p$ (and $(1 - p)^{i+j-2} p^2$ for off-diagonal pieces).

Consequently, `appendix.tex:297, 300` states the diagonal bound $\mathbb E[g(n)] \le \frac{4 - 2p}{(1 - p)^2} n$, which holds for the swapped recurrence (`diagCutExp_le` in `CutPaperRecurrences.lean`) but underestimates the true expectation under geometric heights with promotion probability $p$ when $p$ is small. The conclusion of Theorem B.1 — expected $O(|V|)$ time complexity for `Cut` — remains true with repaired factor $\frac{2(1+p)}{p(1-p)} n$ (and $\frac{1+p}{p(1-p)}(n + m)$ off-diagonal). (Separately, `appendix.tex:303` prints $c^\pi_{12}$ where $C^\pi_{22}$ is meant.)

#### Concrete Counterexample & Repair in Lean 4

- `Papers.arxiv_2310_18446.diagCut_paper_bound_counterexample` (`CutAffectedExpectation.lean`): at $n = 10$ and $p = 1/10 \in (0, 1)$, proves under `canonicalSkipMeasure (Fin 10) (1 / 10)` that
  $$
  \frac{4 - 2p}{(1 - p)^2} \cdot 10 < \mathbb E[\mathrm{diagCutAffected}\ 10].
  $$
- `Papers.arxiv_2310_18446.expected_diagCutAffected_le` and `Papers.arxiv_2310_18446.expected_offDiagCutAffected_le` (`CutAffectedExpectation.lean`): prove the repaired linear bounds $\le \frac{2(1+p)}{p(1-p)} n$ and $\le \frac{1+p}{p(1-p)}(n + m)$, combining into Theorem B.1 (`Papers.arxiv_2310_18446.cut_expected_complexity_linear` in `CutAndLink.lean`) with total expected work $\le \frac{12(2p + 1)}{p(1 - p)} |V| = O(|V|)$.
