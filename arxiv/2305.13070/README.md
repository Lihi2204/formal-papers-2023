# Areas Associated to a Quadrilateral

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Oleg Mushkarov and Nikolai Nikolov, *Areas associated to a quadrilateral* (`arXiv:2305.13070v1`, *Mathematics and Informatics* **66** (2023), 443–451).

## Source & Attribution

- **Title**: *Areas associated to a quadrilateral*
- **Author(s)**: Oleg Mushkarov, Nikolai Nikolov
- **Copyright**: Copyright © 2023 Oleg Mushkarov, Nikolai Nikolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13070 (`arXiv:2305.13070v1`); DOI: https://doi.org/10.53656/math2023-5-1-are; Mathematics and Informatics 66 (2023), 443-451
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given a strictly convex planar quadrilateral $ABCD$ and two tuples (or $\ell^1$ sequences) of positive weights $p = (p_1, p_2, \dots)$ and $p' = (p'_1, p'_2, \dots)$, subdividing opposite sides $AB$ and $DC$ in ratios $p_1 : p_2 : \dots$ and $p'_1 : p'_2 : \dots$ partitions $ABCD$ into sub-quadrilaterals $A_i A_{i+1} D_{i+1} D_i$ of areas $\mathcal{A}_i$. Mushkarov and Nikolov determine the set $\mathcal{A}$ of all attainable area tuples $(\mathcal{A}_1, \dots, \mathcal{A}_n) \in \mathbb{R}^n$ and area sequences $(\mathcal{A}_i)_{i \ge 1} \in \ell^1$:

1. **Cone-Union Decomposition (Section 1)**: $\mathcal{A}$ decomposes into three regimes corresponding to parallel opposite sides ($AB \parallel CD$), intersection of lines $AB$ and $DC$ with $A$ between $B$ and $E$, and intersection with $B$ between $A$ and $E$:
   $$\mathcal{A} = \mathcal{A}_\| \cup \mathcal{A}' \cup \mathcal{A}'' = \angle(v_1, v_2) \cup \angle(v_1, v_2, v_3) \cup \angle(v_1, v_2, v_4),$$
   where $v_1 = p$, $v_2 = p'$, $v_3 = (s_i)$, and $v_4 = (t_i)$ are explicit weight vectors satisfying $v_3 + v_4 = (\sum p') v_1 + (\sum p) v_2$.
2. **Three Segments in $\mathbb{R}^3$ (Section 2)**: Proposition 1 (`PON1`), Corollary 2 (`CON1`), Remarks (a)–(b), and Corollary 3 (`CON2`), governed by the determinant invariant $\Delta = (p_1 + p_2 + p_3)p'_1 p'_3 p_2 - (p'_1 + p'_2 + p'_3)p_1 p_3 p'_2$.
3. **Arbitrary Finite $n$ Segments in $\mathbb{R}^n$ (Section 3)**: The $n = 2$ open-angle characterization $\mathcal{A} = \angle(v_3, v_4)$ and Proposition 4 (`PON2`), governed by the $3$-term determinants $\Delta_k$ ($2 \le k \le n - 1$) and the hyperplanes `(5)`, `(6)`, and `(7)` (`hyperplane5At`, `hyperplane6At`, `hyperplane9At`).
4. **Infinite Subdivisions in $\ell^1$ (Section 4)**: Geometric subdivision parameters `IsSubdivParamsInf`, necessity of $p, p' \in \ell^1$, Proposition 5 (`PON3`) on `lp (fun _ : ℕ => ℝ) 1`, and the natural zero-extension embedding $\mathbb{R}^n \hookrightarrow \ell^1$.
5. **Reduction from $\ell^1$ to $\mathbb{R}^3$ and $\mathbb{R}^2$ (Section 5)**: Proposition 6 (`PON4`), the $3 \times 3$ determinant and coordinate reconstruction formulas in case (b), and Corollary 7 (`CON4`) in normalized coordinates $\tilde{x}_i = x_i / p_i$.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2305_13070` (using 0-indexed `Fin n` and `ℕ` indices corresponding to 1-indexed $1, \dots, n$ and $1, 2, \dots$ in the paper):

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2305_13070/QuadrilateralArea.lean` | Section 1 | `IsConvexQuad`, `IsCCWConvexQuad`, `stripArea`, `AreaAttainableFin`, `areaAttainableFin_eq_union`, `areaAttainableFin_pos`, `smul_mem_areaAttainableFin` |
| `Papers/arxiv_2305_13070/ThreeSegments.lean` | Section 2 | `delta3`, `delta3_eq_zero_of_two_ratios`, `prop_one_a`, `prop_one_a_single_ray_ne`, `prop_one_b`, `cor_one_parallel_iff`, `cor_one_parallelogram_iff_general`, `cor_one_parallelogram_iff`, `cor_one_converse`, `cor_one_forward_counterexample`, `remark_a_proportional`, `remark_b_delta_zero`, `cor_two` |
| `Papers/arxiv_2305_13070/NSegments.lean` | Section 3 | `areaAttainableFin_two`, `deltaAt`, `deltaAtFin`, `hyperplane5At`, `hyperplane6At`, `hyperplane9At` |
| `Papers/arxiv_2305_13070/NSegmentSubspaces.lean` | Section 3 | `subspace5Fin`, `subspace6Fin`, `subspace9Fin`, `prop_two_a`, `prop_two_a_single_ray_ne`, `prop_two_b` |
| `Papers/arxiv_2305_13070/EllOneSegments.lean` | Section 4 | `EllOne`, `IsSubdivParamsInf`, `stripAreaParams`, `stripAreaInf`, `stripAreaEllOne`, `AreaAttainableEllOne`, `areaAttainableEllOne_iff_subdivPointInf`, `areaAttainableEllOne_eq_union`, `areaAttainableEllOne_eq_empty_of_not_summable`, `areaAttainableEllOne_pos`, `smul_mem_areaAttainableEllOne` |
| `Papers/arxiv_2305_13070/EllOneClassification.lean` | Section 4 | `subspace5EllOne`, `subspace6EllOne`, `subspace9EllOne`, `prop_three_a`, `prop_three_a_single_ray_ne`, `prop_three_b`, `embedFinToEllOne`, `areaAttainableFin_iff_embedFinToEllOne` |
| `Papers/arxiv_2305_13070/ReductionToLowDim.lean` | Section 5 | `prefixCollapseEllOne`, `suffixCollapseEllOne`, `prop_four_a_q1_forward`, `prop_four_a_q1_iff`, `prop_four_a_q1_iff_of_eq_one`, `prop_four_a_q1_counterexample`, `prop_four_a_q2_forward`, `prop_four_a_q2_iff`, `prop_four_a_q2_counterexample`, `prop_four_b`, `det3_zero_and_coord_eq_of_prop_four_b`, `cor_four`, `nonvacuity_three_delta_ne_zero`, `nonvacuity_three_delta_eq_zero_nonprop`, `nonvacuity_fin_delta_ne_zero`, `nonvacuity_fin_delta_eq_zero`, `nonvacuity_delta_ne_zero`, `nonvacuity_delta_eq_zero_prop`, `nonvacuity_delta_eq_zero_nonprop` |

## Formalization Notes

Three statements in `arXiv:2305.13070v1` require mild geometric or non-degeneracy refinements under the paper's standing assumptions; each is formalized using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with verified counterexamples/refutations and sharp repaired theorems:

1. **Propositions 1(a), 4(a), and 5(a) (`PON1`, `main.tex:127–130, 158, 191`; `PON2`, `main.tex:333–338, 390`; `PON3`, `main.tex:435–440`; `arXiv:2305.13070v1`) — Open Common Face vs. Single Open Ray**:
   - The source describes the parallel-sides contribution $\mathcal{A}_\|$ ($AB \parallel CD$) as a single open ray $l_0 = \{ t(v_1 + v_2) : t > 0 \}$ on the common face of the two open trihedral angles $\mathcal{A}' = \angle(v_1, v_2, v_3)$ and $\mathcal{A}'' = \angle(v_1, v_2, v_4)$.
   - In fact, general strictly convex trapezoids with $AB \parallel CD$ have independent base lengths $|AB|$ and $|CD|$, so $\mathcal{A}_\| = \angle(v_1, v_2) = \{ a v_1 + b v_2 : a, b > 0 \}$ sweeps out the entire open common face (which contains $l_0$).
   - **Universal refutations**: `Papers.arxiv_2305_13070.prop_one_a_single_ray_ne`, `Papers.arxiv_2305_13070.prop_two_a_single_ray_ne`, and `Papers.arxiv_2305_13070.prop_three_a_single_ray_ne` prove that whenever $\Delta \neq 0$ (respectively $\exists i, \Delta_i \neq 0$), $\mathcal{A}$ is never equal to $\text{OpenRay } w \cup \mathcal{A}' \cup \mathcal{A}''$ for any vector $w$.
   - **Sharp repairs**: `Papers.arxiv_2305_13070.prop_one_a`, `Papers.arxiv_2305_13070.prop_two_a`, and `Papers.arxiv_2305_13070.prop_three_a` establish the exact decomposition $\mathcal{A} = \angle(v_1, v_2) \cup \angle(v_1, v_2, v_3) \cup \angle(v_1, v_2, v_4)$ together with the subspace, dimension, and disjointness claims.

2. **Corollary 2 (`CON1`, `main.tex:264–271`, `arXiv:2305.13070v1`) — Opposite-Side Parallelism vs. Parallelograms**:
   - For $n = 3$ and $\Delta \neq 0$, the literal converse holds unconditionally (`Papers.arxiv_2305_13070.cor_one_converse`: $(\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3) \in l_0 \implies AB \parallel CD$).
   - The literal forward claim $AB \parallel CD \implies (\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3) \in l_0$ fails for non-parallelogram trapezoids (and for parallelograms with $\sum p_i \neq \sum p'_i$).
   - **Counterexample**: `Papers.arxiv_2305_13070.cor_one_forward_counterexample` constructs the strictly convex trapezoid $A=(0,0), B=(1,0), C=(2,1), D=(0,1)$ with $p=(1,2,1)$, $p'=(1,1,2)$ ($\Delta = 12 \neq 0$), where $AB \parallel CD$ while $(\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3) = (3/8, 4/8, 5/8) \notin l_0$.
   - **Sharp repairs**: `Papers.arxiv_2305_13070.cor_one_parallel_iff` characterizes $AB \parallel CD \iff (\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3) \in \angle(v_1, v_2)$; `Papers.arxiv_2305_13070.cor_one_parallelogram_iff_general` characterizes parallelograms via the ray generated by $(\sum p)^{-1} v_1 + (\sum p')^{-1} v_2$; and `Papers.arxiv_2305_13070.cor_one_parallelogram_iff` recovers the ray $l_0$ for parallelograms when $\sum p = \sum p'$.

3. **Proposition 6(a) (`PON4`, `main.tex:476–490`, `arXiv:2305.13070v1`) — Non-Degeneracy of Collapsed Triples in $\ell^1 \to \mathbb{R}^3$**:
   - Both forward reductions hold unconditionally for all 1-indexed $k \ge 2$ (`Papers.arxiv_2305_13070.prop_four_a_q1_forward`, `Papers.arxiv_2305_13070.prop_four_a_q2_forward`), and the $\mathcal{A}'$ equivalence holds unconditionally at 1-indexed $k = 2$ (`Papers.arxiv_2305_13070.prop_four_a_q1_iff_of_eq_one`).
   - For $\mathcal{A}'$ at 1-indexed $k \ge 3$ and for $\mathcal{A}''$ at any $k \ge 2$, $\Delta_k \neq 0$ does not preclude the collapsed $3$-term determinant $\Delta(Q, Q')$ or $\Delta(U, U')$ from vanishing; when it vanishes, $x = v_1 + v_2 \in \mathcal{A}_\|$ satisfies equation `(7)` (`hyperplane9At`) and projects into $\mathcal{A}'_{\mathbb{R}^3}$ (resp. $\mathcal{A}''_{\mathbb{R}^3}$) while lying outside $\mathcal{A}'_{\ell^1}$ (resp. $\mathcal{A}''_{\ell^1}$).
   - **Counterexamples**: `Papers.arxiv_2305_13070.prop_four_a_q1_counterexample` (at 1-indexed $k = 3$) and `Papers.arxiv_2305_13070.prop_four_a_q2_counterexample` (at 1-indexed $k = 2$).
   - **Sharp repairs**: `Papers.arxiv_2305_13070.prop_four_a_q1_iff` and `Papers.arxiv_2305_13070.prop_four_a_q2_iff` establish the exact equivalences under $\Delta(Q, Q') \neq 0$ and $\Delta(U, U') \neq 0$.
