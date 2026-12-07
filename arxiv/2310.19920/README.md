# Solving a Class of Cut-Generating Linear Programs via Machine Learning (`arXiv:2310.19920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
mathematical results in Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating
Linear Programs via Machine Learning* (`arXiv:2310.19920v1`, submitted October 30, 2023; *INFORMS
Journal on Computing*, 2023).

## Formalization Notes

The notes below record minor boundary and degeneracy conditions clarified while formalizing
Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating Linear Programs via
Machine Learning*, `arXiv:2310.19920v1` (`CGLP.tex`, *INFORMS Journal
on Computing*, 2023). Each note is accompanied by a machine-checked counterexample on the paper's
canonical carriers in `Papers/arxiv_2310_19920/CounterexamplesAndExamples.lean`.

---

### 1. Non-Triviality of the Primal Cone in Proposition 3 (`CGLP.tex:392-407`)

- **Source statement (`arXiv:2310.19920v1`, `CGLP.tex:392-394`)**:
  A vector $\mathbf{c} \in \mathbb{R}^n$ belongs to class-0 if and only if
  $\mathbf{c} = \mathbf{u} + \epsilon \mathbf{d}(\mathbf{w})$ for some $\mathbf{u}$ on the boundary
  of $\mathcal{C}^\circ$, $\epsilon > 0$, and $w_i \ge 0$ for all $i \in I$.
- **Observation**:
  In Section 2, $\mathcal{C} \neq \{0\}$ is not imposed as a global standing assumption (and is
  stated as an explicit hypothesis in Corollary 4, `CGLP.tex:537`).
  The forward implication in the proof of Proposition 3 (`CGLP.tex:401`) sets
  $\mathbf{u} = \mathbf{0}$ using that the origin lies on the boundary of $\mathcal{C}^\circ$. In
  $\mathbb{R}^n$, the origin belongs to the topological boundary $\mathrm{bd}(\mathcal{C}^\circ)$
  if and only if $\mathcal{C} \neq \{0\}$ (`zero_mem_frontier_polar_iff`): when
  $\mathcal{C} = \{0\}$ (for example, $m = 1, n = 2$ with $\mathbf{a}^1 = (1, 1)$), the polar cone
  is $\mathcal{C}^\circ = \mathbb{R}^2$, whose boundary is empty, whereas $\mathbf{c} = \mathbf{0}$
  still belongs to class-0. In addition, when $\mathbf{c} = \mathbf{0}$, the proof's choice
  $\epsilon = \|\sum_{i \in I} \bar{w}_i \mathbf{a}^i\|$ gives $\epsilon = 0$ rather than
  $\epsilon > 0$ (resolved by taking $\mathbf{w} = \mathbf{0}$ and $\epsilon = 1$), and the
  accompanying step-length equality $\|\mathbf{c} - \mathbf{u}\| = \epsilon$ (`CGLP.tex:407`) holds
  when $\sum_{i \in I} w_i \mathbf{a}^i \neq \mathbf{0}$ (`norm_add_smul_normComb_sub_eq`), while
  $\|\mathbf{c} - \mathbf{u}\| \le \epsilon$ holds unconditionally (`norm_add_smul_normComb_sub_le`).
- **Formalization & verified counterexamples**:
  - Reverse implication (unconditional): `Papers.arxiv_2310_19920.isClassZero_of_frontier_add_normComb`.
  - Full equivalence under `(cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) ≠ {0}`:
    `Papers.arxiv_2310_19920.prop_class0_vicinity`.
  - Counterexamples: `Papers.arxiv_2310_19920.errata_prop3_zero_cone_counterexample` and
    `Papers.arxiv_2310_19920.errata_prop3_step_length_zero_comb_counterexample`.

---

### 2. Nonzero Constraint Rows in Corollary 3 (`CGLP.tex:524-533`)

- **Source statement (`arXiv:2310.19920v1`, `CGLP.tex:524-527`)**:
  Assume that $\mathcal{C}$ is full-dimensional. Then, for any nonzero weight vector
  $\mathbf{w} \in \mathbb{R}_+^{m+n}$, the vector $-\mathbf{d}(\mathbf{w})$ belongs to class-1.
- **Observation**:
  The proof (`CGLP.tex:530`) argues that when $\mathcal{C}$ is full-dimensional, it is not contained
  in the active set $\mathcal{C}^{\{k\}} = \mathcal{C} \cap \{\mathbf{x} : \mathbf{a}^k \mathbf{x} = 0\}$
  for any $k \in I$. In `CGLP.tex:321`, $\mathbf{a}^i$ ($i = 1, \dots, m$) is introduced as an
  arbitrary row vector of dimension $n$. If $\mathbf{a}^{i_0} = \mathbf{0}$ for some
  $i_0 \in \{1, \dots, m\}$ while $\mathcal{C}$ is full-dimensional (for example, $m = 1, n = 2$,
  $\mathbf{a}^1 = (0, 0)$ with $\mathcal{C} = \mathbb{R}_+^2$), then
  $\mathcal{C}^{\{1\}} = \mathcal{C}$, and choosing $\mathbf{w} = (1, 0, 0) \neq \mathbf{0}$ yields
  $\sum_{i \in I} w_i \mathbf{a}^i = \mathbf{0}$, so $-\mathbf{d}(\mathbf{w}) = \mathbf{0}$ lies in
  class-0 rather than class-1.
- **Formalization & verified counterexample**:
  - Formalized statement with explicit nonzero-row hypothesis `∀ i : Fin m, a i ≠ 0`:
    `Papers.arxiv_2310_19920.cor_class1_special_2`.
  - Counterexample: `Papers.arxiv_2310_19920.errata_cor3_zero_row_counterexample`.

---

### 3. Nonzero Active Constraint Face in Corollary 5 (`CGLP.tex:553-583`)

- **Source statement (`arXiv:2310.19920v1`, `CGLP.tex:553-561`)**:
  Let $j^* \in I$ be the index of a non-redundant constraint of $\mathcal{C}$. Then
  $\mathbf{a}^{j^*} - \epsilon \mathbf{d}(\mathbf{w})$ belongs to class-1 for any $\epsilon > 0$ and
  any $\mathbf{w} \in \mathbb{R}^{m+n}$ satisfying $w_k \ge 0$ for all $k \in I \setminus \{j^*\}$
  together with any of conditions (i), (ii), or (iii).
- **Observation**:
  In lines 565--566, 571, and 575 of the proof, non-redundancy of $\mathbf{a}^{j^*} \mathbf{x} \le 0$
  is used to conclude that $\mathbf{a}^{j^*}$ lies on the boundary of $\mathcal{C}^\circ$ and that
  the active restriction $\mathcal{C}^{\{j^*\}} = \mathcal{C} \cap \{\mathbf{x} : \mathbf{a}^{j^*} \mathbf{x} = 0\}$
  is nonzero. When $\dim(\mathrm{span}(\mathcal{C})) \le 1$, however, a constraint can be
  genuinely non-redundant while $\mathcal{C}^{\{j^*\}} = \{0\}$ and $\mathbf{a}^{j^*}$ lies in the
  interior of $\mathcal{C}^\circ$. Specifically, for $m = 1, n = 2$ with $\mathbf{a}^1 = (1, 0)$,
  $\mathbf{a}^2 = (-1, 0)$, and $\mathbf{a}^3 = (0, -1)$, the cone is the ray
  $\mathcal{C} = \{0\} \times [0, \infty) \neq \{0\}$ and all three unit-norm constraints are
  non-redundant; yet for $j^* = 3$, $\mathcal{C}^{\{3\}} = \{(0, 0)\}$ and
  $\mathbf{a}^3 = (0, -1) \in \mathrm{int}(\mathcal{C}^\circ) = \mathbb{R} \times (-\infty, 0)$,
  so for $\epsilon = 1/2$ and $\mathbf{w} = (0, 1, 1)$ (which satisfies all three conditions (i),
  (ii), and (iii) simultaneously), $\mathbf{a}^3 - \epsilon \mathbf{d}(\mathbf{w})$ belongs to
  $\mathcal{C}^\circ$ (class-0) rather than class-1.
- **Formalization & verified counterexample**:
  - Formalized statements under the active-face condition `coneFace a {jStar} ≠ {0}`:
    `Papers.arxiv_2310_19920.cor_class1_special_4_part1`,
    `Papers.arxiv_2310_19920.cor_class1_special_4_part2`,
    `Papers.arxiv_2310_19920.cor_class1_special_4_part3`, and
    `Papers.arxiv_2310_19920.cor_class1_special_4`.
  - Automatic discharge when $n \ge 2$ and $\mathcal{C}$ is full-dimensional (`IsSolid`):
    `Papers.arxiv_2310_19920.coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant` and
    `Papers.arxiv_2310_19920.cor_class1_special_4_of_isSolid`.
  - Counterexample: `Papers.arxiv_2310_19920.errata_cor5_degenerate_face_counterexample`.

## Source & Attribution

- **Title**: *Solving a Class of Cut-Generating Linear Programs via Machine Learning*
- **Author(s)**: Atefeh Rajabalizadeh, Danial Davarnia
- **Copyright**: Copyright © 2023 Atefeh Rajabalizadeh, Danial Davarnia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19920 (`arXiv:2310.19920v1`); INFORMS Journal on Computing, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized content**: Every compiled mathematical definition, proposition, corollary, algorithm,
  and mathematical remark in Sections 1--3 of `CGLP.tex`:
  - **Section 1**: Polyhedral projection characterization via the
    projection cone and cut-generating linear program (CGLP) separation.
  - **Section 2**: Support-function dichotomy in `EReal` (`0` vs.
    `⊤`), CGLP binary indicator function, polar-cone characterization of class-0 and class-1
    objective vectors, conic lifting equivalence for the convex hull
    membership (CHM) problem, class-0 boundary-vicinity characterization and
    coordinate perturbations, polar
    frontier active-face characterization, sufficiency and converse representation of class-1
    objectives via boundary perturbations,
    and efficient special-case class-1 generators (Corollaries 2--5, `CGLP.tex:504-583`).
  - **Section 3**: Formulated 0--1 linear programs, LP-consistency
    (Definition 1), partial LP-consistency of rank `r`, the
    rank-`r` reformulation-linearization technique (RLT) lifted linear system and Algorithm 1, consistency cuts from optimal CGLP rays and global
    pruning validity, optimal-value-only clausal
    consistency cuts, equivalence of the equality-constrained and
    inequality-constrained consistency CGLPs, and conic identification of
    the inequality consistency CGLP with Section 2's polyhedral cone support-function model.
- **Empirical sections**: Section 4 and Appendices A--D report numerical
  experiments comparing scikit-learn classifiers and CPLEX branch-and-bound runtimes on synthetic and
  MIPLIB benchmark tables and contain no additional mathematical theorems.
- **Formalization notes**: Three minor degeneracy conditions on cone non-triviality, nonzero
  constraint rows, and nonzero active faces in Section 2 are documented with verified
  counterexamples in `## Formalization Notes`.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2310_19920` across the seven leaf modules below:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2310_19920/Defs.lean` | Core carriers and `@[simp]` API for polyhedral projection, CGLP cones, polar cones, support/indicator functions, normalized combinations, active faces, and non-redundancy |
| `Papers/arxiv_2310_19920/ConsistencyDefs.lean` | Core carriers and `@[simp]` API for 0--1 linear programs, LP-consistency, rank-`r` partial LP-consistency, RLT multilinearization matrices, consistency CGLPs, and clausal cuts |
| `Papers/arxiv_2310_19920/ProjectionClassification.lean` | Proposition 1 (`prop_projection`), cone-splitting bridge, Proposition 2 (`prop_polar`), Remark 1 (`remark_chm`), Proposition 3 (`prop_class0_vicinity`), and Corollary 1 (`cor_class0`) |
| `Papers/arxiv_2310_19920/ClassOneGeneration.lean` | Polar interior/frontier characterizations, Proposition 4 (`prop_class1`), Proposition 5 (`prop_class1_converse`), and Corollaries 2--5 (`cor_class1_special_1`--`cor_class1_special_4`, `cor_class1_special_4_of_isSolid`) |
| `Papers/arxiv_2310_19920/RLTLiftProject.lean` | LP-consistency hierarchy (`IsLPConsistent.hasPartialLPConsistency`, `HasPartialLPConsistency.mono_rank`, `isLPConsistent_of_forall_rank_one`), RLT Möbius identities, Sherali--Adams disjunctive extension, and implied RLT variable nonnegativity |
| `Papers/arxiv_2310_19920/ConsistencyCuts.lean` | Algorithm 1 (`algPartialLPConsistency_correct`), Proposition 6 (`prop_cglp`), Remarks 2--3 (`remark_consistency_clausal`, `remark_pruning_global_validity`), Proposition 7 (`prop_new_cglp`), and conic bridge (`ineqConsistencyCglp_iff_cglpProperCone`) |
| `Papers/arxiv_2310_19920/CounterexamplesAndExamples.lean` | Concrete non-degenerate examples across Sections 1--3 and verified counterexamples for `## Formalization Notes` |
