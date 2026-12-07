# Linear Optimization Subject to Novel Max-Min Fuzzy Relational Equalities (`arXiv:2309.12185v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Amin Ghodousian** and **Mahdi Mollakazemiha**, *"Solving linear objective
optimization problem subjected to novel max-min fuzzy relational equalities as a generalization of
the vertex cover problem"*, `arXiv:2309.12185v1` (`arXiv:2309.12185v1`, submitted 2023-09-21).

## Formalization Notes

The notes below record two boundary-case statement refinements identified while formalizing
Amin Ghodousian and Mahdi Mollakazemiha, *"Solving linear objective optimization problem subjected
to novel max-min fuzzy relational equalities as a generalization of the vertex cover problem"*,
`arXiv:2309.12185v1` (`https://arxiv.org/abs/2309.12185`, submitted 2023-09-21). In both cases,
none of the downstream cell-decomposition, simplification, or vertex-cover results are affected,
and both refined characterizations together with explicit counterexamples are formalized under
standard Lean axioms.

---

### 1. Section 2, Corollary 2 (`main.tex`, line 300; `arXiv:2309.12185v1`)

- **Compiled source statement**: For every $i \in I_2 = \{i \mid a_{ii} = b_i\}$ and every
  $i \in I_3 = \{i \mid a_{ii} < b_i\}$, Corollary 2 states that $S(\mathbf{a}_i, b_i)$ has two
  maximal solutions $\overline{\mathbf{X}}(i, 1)$ and $\overline{\mathbf{X}}(i, 2)$.
- **Mathematical analysis**: By Definition 5 (`main.tex`, lines 272–280),
  $\overline{X}(i, 1)_i = b_i$ and $\overline{X}(i, 1)_j = 1$ for $j \neq i$, whereas
  $\overline{X}(i, 2)_j = b_i$ when $j \in J_i^1 = \{j \mid a_{ij} > b_i\}$ and
  $\overline{X}(i, 2)_j = 1$ when $a_{ij} \le b_i$. Whenever $J_i^1 = \varnothing$, we have
  $\overline{\mathbf{X}}(i, 2) = \mathbf{1} = (1, \dots, 1)^T$:
  - if $b_i < 1$ and $J_i^1 = \varnothing$ (with $J_i \neq \varnothing$ when $i \in I_3$), both
    $\overline{\mathbf{X}}(i, 1)$ and $\overline{\mathbf{X}}(i, 2) = \mathbf{1}$ belong to
    $S(\mathbf{a}_i, b_i)$, and $\overline{\mathbf{X}}(i, 1) < \mathbf{1} =
    \overline{\mathbf{X}}(i, 2)$, so $\overline{\mathbf{X}}(i, 1)$ is strictly dominated by
    $\overline{\mathbf{X}}(i, 2)$ and is not maximal;
  - if $b_i = 1$, $J_i^1 = \varnothing$ and $\overline{\mathbf{X}}(i, 1) =
    \overline{\mathbf{X}}(i, 2) = \mathbf{1}$ coincide.
  Note that Lemma 3 (`rowFeasibleSet_eq_of_mem_rowEqSet`, `rowFeasibleSet_eq_of_mem_rowLtSet`) and
  all subsequent union-of-cells theorems (Lemma 4, Theorems 1–4) remain valid without modification
  because $[\underline{\mathbf{X}}(i), \overline{\mathbf{X}}(i, 1)] \subseteq
  [\underline{\mathbf{X}}(i), \overline{\mathbf{X}}(i, 2)]$ when $J_i^1 = \varnothing$.
- **Lean counterexample**: `Papers.arxiv_2309_12185.corollary2_counterexample` in
  `Papers/arxiv_2309_12185/FeasibleRegion.lean` instantiates $n = 2$,
  $$A = \begin{bmatrix} 1/2 & 1/4 \\ 1/2 & 1/4 \end{bmatrix}, \qquad
    b = \begin{bmatrix} 1/2 \\ 1/2 \end{bmatrix},$$
  satisfying $a_{ij} \in [0, 1]$, $b_i \in [0, 1]$, $S(\mathbf{A}, \mathbf{b}) \neq \varnothing$
  ($\mathbf{1} \in S(\mathbf{A}, \mathbf{b})$), $J_i \neq \varnothing$ for all $i$,
  $0 \in I_2$, and $1 \in I_3$, and proves that $\overline{\mathbf{X}}(0, 1)$ is not maximal in
  $S(\mathbf{a}_0, b_0)$ and $\overline{\mathbf{X}}(1, 1)$ is not maximal in
  $S(\mathbf{a}_1, b_1)$.
- **Amended Lean statements**:
  - `maximal_rowUpperVec2_of_mem_rowEqSet` and `maximal_rowUpperVec2_of_mem_rowLtSet` prove that
    $\overline{\mathbf{X}}(i, 2)$ is maximal whenever $i \in I_2$ or ($i \in I_3$ and
    $J_i \neq \varnothing$).
  - `maximal_rowUpperVec1_and_ne_iff_of_mem_rowEqSet` and
    `maximal_rowUpperVec1_and_ne_iff_of_mem_rowLtSet` prove that $\overline{\mathbf{X}}(i, 1)$ is
    maximal in $S(\mathbf{a}_i, b_i)$ and distinct from $\overline{\mathbf{X}}(i, 2)$ if and only
    if $J_i^1 \neq \varnothing$, in which case `maximal_setOf_rowFeasibleSet_eq_of_mem_rowEqSet`
    and `maximal_setOf_rowFeasibleSet_eq_of_mem_rowLtSet` show that $\{\overline{\mathbf{X}}(i, 1),
    \overline{\mathbf{X}}(i, 2)\}$ is the exact set of maximal solutions.

---

### 2. Section 4, Theorem 5 and Corollary 8 (`main.tex`, lines 568–586; `arXiv:2309.12185v1`)

- **Compiled source statements**: For $\mathbf{A} \in \{0, 1\}^{n \times n}$, $\mathbf{b} =
  \mathbf{0}$, and $\mathbf{c} \in \mathbb{R}^n$, Theorem 5 (minimization) and Corollary 8
  (maximization) state that if $\mathbf{x}^* = (x_1^*, \dots, x_n^*)$ is an optimal solution, then
  $x_j^* \in \{0, 1\}$ for all $j \in J$.
- **Mathematical analysis**: In the last sentence of the proof of Theorem 5 (`main.tex`, line 583),
  when $0 < x_{j_0}^* < 1$ and $j_0 \in J^+ = \{j \mid c_j \ge 0\}$ (Definition 12, line 537),
  replacing $x_{j_0}^*$ by $0$ yields $\mathbf{c}^T \mathbf{x}' - \mathbf{c}^T \mathbf{x}^* =
  -c_{j_0} x_{j_0}^*$. This is strictly negative when $c_{j_0} > 0$, but equals $0$ when
  $c_{j_0} = 0$, allowing fractional coordinates at zero-cost indices while preserving global
  optimality. Notably:
  1. Every candidate solution $\mathbf{x}_e$ produced by Definition 12 / Corollary 7 is binary for
     arbitrary $\mathbf{c} \in \mathbb{R}^n$, so a $\{0, 1\}$-valued global optimal solution always
     exists even when some $c_j = 0$.
  2. Whenever $c_j \neq 0$ for all $j \in J$ — including Section 5's minimum vertex cover
     specialization where $\mathbf{c} = \mathbf{1} = (1, \dots, 1)^T$ — every global optimal
     solution $\mathbf{x}^*$ satisfies $x_j^* \in \{0, 1\}$ for all $j \in J$.
- **Lean counterexamples**: `Papers.arxiv_2309_12185.theorem5_counterexample` and
  `Papers.arxiv_2309_12185.corollary8_counterexample` in
  `Papers/arxiv_2309_12185/Optimization.lean` instantiate $n = 2$,
  $$A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \qquad
    b = \begin{bmatrix} 0 \\ 0 \end{bmatrix}, \qquad
    \mathbf{x}^* = \begin{bmatrix} 0 \\ 1/2 \end{bmatrix},$$
  with $\mathbf{c} = (1, 0)^T$ for minimization and $\mathbf{c} = (-1, 0)^T$ for maximization,
  proving that $A_{ij} \in \{0, 1\}$, $\mathbf{x}^* \in S(\mathbf{A}, \mathbf{0})$ is globally
  optimal, and $x_1^* = 1/2 \notin \{0, 1\}$.
- **Amended Lean statements**:
  - `exists_binary_isGlobalMin_zero` and `exists_binary_isGlobalMax_zero` prove unconditional
    existence of a $\{0, 1\}$-valued global minimum and global maximum for every
    $\mathbf{c} \in \mathbb{R}^n$.
  - `apply_eq_zero_or_one_of_isGlobalMin` and `apply_eq_zero_or_one_of_isGlobalMax` (together with
    coordinatewise `apply_eq_zero_or_one_of_isGlobalMin_of_ne_zero` and
    `apply_eq_zero_or_one_of_isGlobalMax_of_ne_zero`) prove that every global optimum has binary
    coordinates whenever $c_j \neq 0$ for all $j$.

## Source & Attribution

- **Title**: *Solving linear objective optimization problem subjected to novel max-min fuzzy relational equalities as a generalization of the vertex cover problem*
- **Author(s)**: Amin Ghodousian, Mahdi Mollakazemiha
- **Copyright**: Copyright © 2023 Amin Ghodousian, Mahdi Mollakazemiha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12185 (`arXiv:2309.12185v1`, version `arXiv:2309.12185v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All sections of `arXiv:2309.12185v1` (Sections 1–6) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproven
hypotheses, inside `namespace Papers.arxiv_2309_12185`:

1. **Diagonal-coupled max-min fuzzy relational equalities and cell decomposition (Sections 1–2)**:
   For $\mathbf{A} = (a_{ij}) \in [0, 1]^{n \times n}$ and $\mathbf{b} \in [0, 1]^n$ ($n \ge 1$),
   the constraint $(\mathbf{A} \otimes \mathbf{x})_i = \max_{j} \min(a_{ij}, x_i, x_j) = b_i$ on
   $[0, 1]^n$ partitions the row indices into $I_1 = \{i \mid a_{ii} > b_i\}$,
   $I_2 = \{i \mid a_{ii} = b_i\}$, and $I_3 = \{i \mid a_{ii} < b_i\}$. The feasible region
   $S(\mathbf{A}, \mathbf{b})$ decomposes into a finite union of closed convex boxes
   $[\max\{\underline{\mathbf{X}}_1, \underline{\mathbf{X}}_2,
   \underline{\mathbf{X}}_3(\underline{e})\}, \min\{\overline{\mathbf{X}}_1,
   \overline{\mathbf{X}}_2(e'), \overline{\mathbf{X}}_3(e'')\}]$ indexed by selection triples
   $(\underline{e}, e', e'') \in \underline{E} \times E' \times E''$, yielding necessary and
   sufficient feasibility conditions (Lemmas 1–4, Corollaries 1–3, Theorems 1–3).
2. **Simplification rules and extended-real matrix reductions (Section 3)**:
   Rules 1–7 (Lemmas 5–11) and their infeasibility certificates (Corollaries 4–6) prune
   inadmissible branch selections via extended-real matrices $\overline{\mathbf{M}}^1,
   \overline{\mathbf{M}}^2, \overline{\mathbf{N}}^1, \overline{\mathbf{N}}^2,
   \underline{\mathbf{N}}$ over `EReal` while preserving every admissible selection triple in $T$.
3. **Global linear optimization and binary optimality (Section 4)**:
   Minimizing or maximizing $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{b})$ reduces to
   evaluating explicit cell-extreme vectors $\mathbf{x}_e$ over $e \in T$ (Theorem 4, Corollary 7,
   and Algorithm 1). When $A_{ij} \in \{0, 1\}$ and $\mathbf{b} = \mathbf{0}$, a $\{0, 1\}$-valued
   global optimum always exists, and every global optimum is $\{0, 1\}$-valued whenever
   $c_j \neq 0$ for all $j$ (Theorem 5, Corollary 8).
4. **Minimum vertex cover specialization (Section 5)**:
   On any finite undirected simple graph `G : SimpleGraph (Fin n)` with real adjacency matrix
   `G.adjMatrix ℝ`, $\mathbf{b} = \mathbf{0}$, and $\mathbf{c} = \mathbf{1}$, continuous max-min
   fuzzy maximization is proved equivalent to finding a minimum vertex cover (`G.IsVertexCover`,
   `G.vertexCoverNum`), every global maximum takes the form $\overline{\mathbf{X}}_2(e^*)$ for some
   $e^* \in E'$ (Corollaries 9–10, Lemma 12), and type-2 branch selections in $e^*$ form a
   nonempty independent set of vertices (Lemma 13, Theorem 6), illustrated on the connected
   4-vertex path graph.
5. **Worked $10 \times 10$ benchmark (Section 6)**:
   Complete formal verification of Example 1, where Rules 1–7 reduce the selection space from
   $18432$ triples to $8$, $S(\mathbf{A}, \mathbf{b})$ collapses to a single closed box, and the
   unique global minimum $\mathbf{x}_{e^*}$ achieves exact objective value
   $\mathbf{c}^T \mathbf{x}_{e^*} = -130727 / 10000 = -13.0727$ (reported as $-13.07$ to two
   decimal places).

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Sections 1–2 & Section 3 (Def. 10) | `Papers/arxiv_2309_12185/FeasibleRegion.lean` | `rowMinMax`, `fuzzyMinMaxMul`, `rowFeasibleSet`, `feasibleSet`, `rowUpperVec1`, `rowUpperVec2`, `rowLowerVec`, `rowLowerVecPair`, `sup_xLower1_xLower2_le_xUpper1`, `feasibleSet_eq_iUnion_Icc`, `feasibleSet_nonempty_iff`, `admissibleTripleSet` |
| Section 3 (Def. 11, Rules 1–7, Cors. 4–6) | `Papers/arxiv_2309_12185/Simplification.lean` | `upperMatM1`, `upperMatM2`, `upperMatN1`, `upperMatN2`, `lowerMatN`, `not_isAdmissibleTriple_of_rule1`–`not_isAdmissibleTriple_of_rule7`, `feasibleSet_eq_empty_of_rule1_both_top`, `feasibleSet_eq_empty_of_rule2_both_top`, `feasibleSet_eq_empty_of_rule3_all_bot`, `reducedTripleSet`, `feasibleSet_eq_biUnion_reducedTripleSet` |
| Section 4 (Def. 12, Thms. 4–5, Cors. 7–8) | `Papers/arxiv_2309_12185/Optimization.lean` | `IsGlobalMin`, `IsGlobalMax`, `minCandidateVec`, `maxCandidateVec`, `isGlobalMin_minCandidateVec`, `isGlobalMax_maxCandidateVec`, `exists_admissibleTriple_isGlobalMin`, `exists_binary_isGlobalMin_zero`, `apply_eq_zero_or_one_of_isGlobalMin`, `apply_eq_zero_or_one_of_isGlobalMax` |
| Section 4 (Algorithm 1) & Section 5 | `Papers/arxiv_2309_12185/VertexCover.lean` | `reducedAdmissibleTripleSet`, `exists_reducedAdmissibleTriple_isGlobalMin`, `isGlobalMax_adjMatrix_iff_isVertexCover_and_encard_eq`, `exists_eq_xUpper2_of_isGlobalMax`, `eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one`, `exists_eq_one_of_isGlobalMax_xUpper2`, `adjMatrix_eq_zero_of_isGlobalMax_xUpper2`, `exampleConnectedGraph` |
| Section 6 (Example 1) | `Papers/arxiv_2309_12185/Example.lean` | `exampleA`, `exampleB`, `exampleC`, `ncard_reducedTripleSet_example`, `feasibleSet_example`, `isGlobalMin_exampleMaxSol`, `isGlobalMin_example_iff`, `dotProduct_exampleC_exampleMaxSol` |

## Statement Notes

Two boundary conditions in `arXiv:2309.12185v1` — the $J_i^1 \neq \varnothing$ condition for two
distinct maximal row solutions in Corollary 2, and the $c_j \neq 0$ condition for universal binary
optimality in Theorem 5 and Corollary 8 — are documented with counterexamples and sharp
characterizations in `## Formalization Notes`.
