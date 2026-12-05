# 4-Cycle Free Spatially Coupled LDPC Codes with an Explicit Construction

Lean 4 formalization of **Zeinab Roostaie, Mohammad Gholami, and Farzad Parvaresh**, *"4-Cycle Free Spatially Coupled LDPC Codes with an Explicit Construction"* (`arXiv:2310.12657v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four typographical discrepancies observed in `arXiv:2310.12657v1` during formal verification, together with the amended formulations proved in Lean 4 and compiling counterexamples in [`Papers/arxiv_2310_12657/GeneralIndexAndAPM.lean`](Papers/arxiv_2310_12657/GeneralIndexAndAPM.lean).

### 1. Sign inversion in Definition 1 (Section 3)

- **Compiled statement**: Definition 1 calls a matrix $E = (e_{i,j})_{p \times q}$ *$4$-cycle free* if
  $$e_{i_2, j_1} - e_{i_1, j_1} \neq e_{i_1, j_2} - e_{i_2, j_2}$$
  for all $1 \le i_1 < i_2 \le p$ and $1 \le j_1 < j_2 \le q$.
- **Note**: The right-hand side has reversed sign relative to the standard $4$-cycle condition used in the proof of Theorem 3.1 ($e_{i_1,j_1} - e_{i_1,j_2} + e_{i_2,j_2} - e_{i_2,j_1} = 0$). Under the printed signs, the matrix $E_1 = \begin{pmatrix} 1 & 1 \\ 2 & 2 \end{pmatrix}$ satisfies $e_{2,1} - e_{1,1} = 1 \neq -1 = e_{1,2} - e_{2,2}$ even though $\mathcal{H}(E_1)$ on $[1, 2]$ has $4$-cycles, whereas the paper's own matrix $E$ in Example 3.4 (Eq. (4)) fails the printed inequality at $(i_1, i_2, j_1, j_2) = (1, 2, 2, 5)$ ($2 - 0 = 2 = 3 - 1$).
- **Counterexample and formalization**: Proved in `Papers.arxiv_2310_12657.erratum1_counterexample` (`GeneralIndexAndAPM.lean`). `IsFourCycleFreeMatrix` (`SpatiallyCoupled.lean`) uses $e_{i_2, j_1} - e_{i_1, j_1} \neq e_{i_2, j_2} - e_{i_1, j_2}$, restoring Theorem 3.1 (`scParityCheckOfInterval_isTannerFourCycleFree_iff`).

### 2. Sign inversion in Definition 2 / Eq. (3) (Section 3)

- **Compiled statement**: Definition 2 (Eq. (3)) defines a sequence $(a_n^{(p,q)})_{1 \le n \le p+q-1}$ to be a *good sequence* if
  $$a_{n_1 - n_2 + n_3}^{(p,q)} + a_{n_1}^{(p,q)} - a_{n_2}^{(p,q)} + a_{n_3}^{(p,q)} \neq 0$$
  for all $1 \le n_1 < n_2 < n_3 \le p + q - 1$ with $n_2 - n_1 < p$ and $n_3 - n_2 < q$.
- **Note**: The signs on $a_{n_1}, a_{n_2}, a_{n_3}$ are inverted relative to Algorithm 1 ($a_{n_4} \neq a_{n_2} + a_{n_3} - a_{n_1}$ for $n_4 = n_1 - n_2 + n_3$) and Theorem 3.3. Under the printed signs, the constant sequence $(1, 1, 1, 1)$ for $(p, q) = (2, 3)$ satisfies Eq. (3) ($1 + 1 - 1 + 1 = 2 \neq 0$) while generating the all-$1$ matrix $E$ with $4$-cycles, and Example 3.4's sequence $(0, 3, 2, 0, 0, 1, 3, 0)$ fails Eq. (3) at $(n_1, n_2, n_3) = (1, 3, 5)$ ($2 + 0 - 2 + 0 = 0$).
- **Counterexample and formalization**: Proved in `Papers.arxiv_2310_12657.erratum2_counterexample` (`GeneralIndexAndAPM.lean`). `IsGoodSequence` (`GoodSequences.lean`) uses $a_{n_1 + n_3 - n_2}^{(p,q)} - a_{n_1}^{(p,q)} + a_{n_2}^{(p,q)} - a_{n_3}^{(p,q)} \neq 0$, restoring Theorem 3.3 (`isFourCycleFreeMatrix_matrixOfSeq`).

### 3. Missing row/column permutations in Theorem 3.5 (Section 3)

- **Compiled statement**: Theorem 3.5 states that $\mathcal{H}(E)$ is $4$-cycle free if and only if each $2 \times 2$ sub-matrix of the upper-right corner of $B_R^{(I)}(E)$ and each matrix $\begin{pmatrix} a & a \\ b & b \end{pmatrix}$ or $\begin{pmatrix} a & b \\ a & b \end{pmatrix}$ ($a, b \in \mathcal{E}$) does not appear in $E$.
- **Note**: Every $2 \times 2$ sub-matrix in the upper-right triangle of $B_R^{(I)}(E)$ has strictly decreasing rows ($i_j > i_k$ for $k < j$) and strictly increasing columns ($i_{j+h} > i_j$ for $h \ge 1$). In the proof, only the orientation where variable-block columns $s_1, s_2$ align in the same order as column indices $c_1 < c_2$ is checked, omitting the column-swapped configuration $\begin{pmatrix} i_k & i_j \\ i_{k+h} & i_{j+h} \end{pmatrix}$ ($0 \le k < j \le w$, $1 \le h \le w - j$) and the two row-swapped configurations $\begin{pmatrix} i_{j+h} & i_{k+h} \\ i_j & i_k \end{pmatrix}$ and $\begin{pmatrix} i_{k+h} & i_{j+h} \\ i_k & i_j \end{pmatrix}$. For $I = \{0, 1, 2\}$ and $E_3 = \begin{pmatrix} 0 & 1 & 2 \\ 1 & 2 & 0 \end{pmatrix}$, $E_3$ avoids every upper-right $2 \times 2$ sub-matrix of $B_R^{(I)}(E_3)$ as well as all $\begin{pmatrix} a & a \\ b & b \end{pmatrix}$ and $\begin{pmatrix} a & b \\ a & b \end{pmatrix}$ submatrices, yet $\mathcal{H}(E_3)$ contains a $4$-cycle arising from $\begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix}$.
- **Counterexample and formalization**: Proved in `Papers.arxiv_2310_12657.erratum3_counterexample` (`GeneralIndexAndAPM.lean`). `AvoidsNonConsecutiveForbiddenPatterns` forbids $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ and all three of its row/column permutations from appearing in the upper-right triangle of $B_R^{(I)}(E)$, restoring exact equivalence in `scParityCheckOfIndexSeq_isTannerFourCycleFree_iff`.

### 4. Index guard swap in Algorithm 1 (Section 3)

- **Compiled statement**: In Algorithm 1, with $n_2 = n_1 - n_3 + n_4$ ($1 \le n_1 < n_2 < n_3 < n_4$), the loop guards the forbidden value $a_{n_2} + a_{n_3} - a_{n_1}$ with `n_4 - n_2 < p and n_4 - n_3 < q`.
- **Note**: Since $n_2 = n_1 - n_3 + n_4$, the Definition 2 bounds $n_2 - n_1 < p$ and $n_3 - n_2 < q$ correspond to $n_4 - n_3 < p$ and $n_4 - n_1 < q$, respectively, whereas $n_4 - n_2 = n_3 - n_1$. For $(w, p, q) = (0, 2, 3)$, $n_4 - n_2 = n_3 - n_1 \ge 2 = p$ always holds, making the literal guard vacuous so that the algorithm outputs $(0, 0, 0, 0)$, which is not a good sequence.
- **Counterexample and formalization**: Proved in `Papers.arxiv_2310_12657.erratum4_counterexample` (`GeneralIndexAndAPM.lean`). `isValidGoodNext` and `dfsGoodSequence` (`GoodSequences.lean`) use the corrected bounds $n_2 - n_1 < p$ and $n_3 - n_2 < q$ (equivalently $n_4 - n_3 < p$ and $n_4 - n_1 < q$), establishing both soundness (`dfsGoodSequence_sound`) and completeness (`dfsGoodSequence_complete`).

## Source & Attribution

- **Title**: *4-Cycle Free Spatially Coupled LDPC Codes with an Explicit Construction*
- **Author(s)**: Zeinab Roostaie, Mohammad Gholami, Farzad Parvaresh
- **Copyright**: Copyright © 2023 Zeinab Roostaie, Mohammad Gholami, Farzad Parvaresh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12657 (`arXiv:2310.12657v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, algorithms, theorems, worked examples, and remarks in Sections 2–4 of `arXiv:2310.12657v1`, built on bipartite Tanner graphs (`TauCeti.tannerGraph` from `PaperLib.InformationTheory.TannerGraph.Basic`), girth theory (`SimpleGraph.egirth` / `SimpleGraph.girth` from `Mathlib.Combinatorics.SimpleGraph.Girth`), and Tanner $4$-cycle freeness (`Matrix.IsTannerFourCycleFree` from `PaperLib.InformationTheory.TannerGraph.FourCycleFree`), entirely under standard Lean axioms:

- **Section 2 (SC-LDPC preliminaries)**: unterminated parity-check matrix $\mathcal{H}(B_0, \dots, B_w)$ (Eq. (1)) and terminated parity-check matrix $\mathcal{H}^{(L)}(B_0, \dots, B_w)$ of size $(L + w)p \times Lq$, constraint length $\nu = p(w + 1)$, terminated design rate $R^{(L)} = 1 - \frac{(L + w)p}{Lq}$, and convergence $\lim_{L \to \infty} R^{(L)} = 1 - \frac{p}{q}$.
- **Section 3 (Incidence construction, good sequences, and non-consecutive index sets)**:
  - Set of all elements $\mathcal{E}$, binary incidence matrices $\mathcal{M}_e$, $4$-cycle freeness of integer matrices $E \in \mathbb{N}^{p \times q}$ (**Definition 1**), **Theorem 3.1** (consecutive-interval $\mathcal{H}(E)$ is $4$-cycle free with extended girth $\ge 6$ iff $E$ is $4$-cycle free), and **Example 3.2** (Eq. (2)).
  - Good sequences $(a_n)_{1 \le n \le p+q-1}$ (**Definition 2**, Eq. (3)), maximum of elements (MOE) $w$, **Theorem 3.3** ($e_{i,j} = a_{j - i + p}$ is $4$-cycle free, giving extended girth $\ge 6$ with coupling width $w = \mathrm{moe}(a)$), **Example 3.4** (Eq. (4) for $(p, q) = (3, 6)$), the $(5, 10)$ witness sequence, and **Algorithm 1** depth-first search with formal proofs of soundness and completeness.
  - Representative block matrix $B_R(E)$ and index matrix $B_R^{(I)}(E)$ (**Definition 3**), **Theorem 3.5** (exact $2 \times 2$ forbidden-pattern characterization for arbitrary increasing index sequences $I \supseteq \mathcal{E}$ and equivalence with $B_R(E)$), and **Remark 3.6**.
- **Section 4 (APM-LDPC codes)**: affine permutation matrices $\mathcal{I}^{s,a}$ for $(s, a) \in \mathbb{Z}_m \times \mathbb{Z}_m^*$, equivalence of circulant permutation matrices $\mathcal{I}^{s,1}$ with `Matrix.circulant`, preservation of Tanner $4$-cycle freeness (and extended girth $\ge 6$) under $m$-fold APM lifting, and verification of the $(L = 100, m = 100)$ code parameters (length $60000$, check count $30900$, design rate $0.485$).
- **Non-deductive content**: Figure 2 (`fig.eps`, empirical bit-error-rate simulation plots comparing sliding-window and flooding-schedule belief propagation) is an experimental simulation plot outside the deductive scope; for Table I (45 parameter rows), representative good sequences (`(p, q) = (2, 3), (3, 6), (5, 10)`) and the general depth-first generator (`dfsGoodSequence`) are verified formally. Four typographical sign/index/permutation discrepancies in the source statements are documented with compiling formal counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2310_12657.lean`](Papers/arxiv_2310_12657/): root export module.
- [`Papers/arxiv_2310_12657/SpatiallyCoupled.lean`](Papers/arxiv_2310_12657/SpatiallyCoupled.lean): Section 2 SC-LDPC parity-check matrices (Eq. (1)) and rate limit, Section 3 incidence matrices, Definition 1, Theorem 3.1, and Example 3.2 (Eq. (2)).
- [`Papers/arxiv_2310_12657/GoodSequences.lean`](Papers/arxiv_2310_12657/GoodSequences.lean): Definition 2 (Eq. (3)), Theorem 3.3, Example 3.4 (Eq. (4)), the $(5, 10)$ good sequence, and Algorithm 1 with soundness and completeness proofs.
- [`Papers/arxiv_2310_12657/GeneralIndexAndAPM.lean`](Papers/arxiv_2310_12657/GeneralIndexAndAPM.lean): Definition 3 ($B_R(E)$ and $B_R^{(I)}(E)$), Theorem 3.5, Remark 3.6 (declarations prefixed `remark3_5`), Section 4 APM-LDPC lifting (`affinePermMatrix`, `apmLiftMatrix`), and formal counterexamples (`erratum1_counterexample`–`erratum4_counterexample`).
- `## Formalization Notes`: formalization notes and statement discrepancies in `arXiv:2310.12657v1`.
