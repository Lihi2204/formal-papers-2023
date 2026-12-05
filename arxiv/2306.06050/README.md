# Branching via Cutting Plane Selection: Improving Hybrid Branching (`arXiv:2306.06050v2`)

Lean 4 formalization of the mathematical foundations, cutting-plane hierarchy, Gomory mixed-integer
(GMI) cut derivations, cut-selection branching rules, and history-augmented hybrid branching score
from *Branching via Cutting Plane Selection: Improving Hybrid Branching* by Mark Turner, Timo
Berthold, Mathieu Besançon, and Thorsten Koch (`arXiv:2306.06050v2`).

## Source & Attribution

- **Title**: *Branching via Cutting Plane Selection: Improving Hybrid Branching*
- **Authors / Creators**: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch
- **Source**: https://arxiv.org/abs/2306.06050 (`arXiv:2306.06050v2`, `math.OC`, originally
  submitted 2023-06-09)
- **Copyright**: Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch
  (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work is provided
  "as-is" and "as-available" without warranties or representations of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2306_06050.lean` and
  `Papers/arxiv_2306_06050/*.lean`) and companion documentation (`README.md`) are an AI-generated
  formalization adapted from the `arXiv:2306.06050v2` LaTeX preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors or licensors (no endorsement).

## Scope & Formalized Coverage

- **Formalized scope**: Covers all mathematical definitions, derivations, cutting-plane hierarchy
  inclusions and strictness counterexamples, simplex-tableau GMI and weak-GMI cut characterizations,
  Euclidean cut-efficacy distance theorems, cut-selection variable branching rules (`GMI`,
  `weak-GMI`, and `fullstrong`), objective-freeness vs objective-sensitivity and strengthening
  ranking reversals, history-augmented hybrid branching (`gmi-10^{-x}`) tie-breaking and margin
  stability theorems, shifted geometric mean evaluation metrics, and an end-to-end multi-round MILP
  pipeline witness across Sections 1, 3, 4, and 5.
- **Empirical material outside deductive scope**: Literature survey commentary in Section 2 and
  empirical solver experiments executing SCIP 8.0.3 and FICO Xpress 9.0.2 on MIPLIB 2017 and
  SNDlib-MIPs (Tables 2–6, Figure 6, and empirical Wilcoxon signed-rank statistics in Section 5)
  are computational benchmark measurements rather than deductive theorems.

## Section-to-Module Mapping

| Paper section (`arXiv:2306.06050v2`) | Mathematical content | Lean 4 module(s) |
| :--- | :--- | :--- |
| Section 1 (`\eqref{eq:mip}`, lines 87–193) | MILP with extended-real bounds $\mathbf{l}, \mathbf{u} \in [-\infty, \infty]^n$, LP relaxation $\mathcal{P}$, elementary variable-branching subproblems, and classical vs optimality-preserving (symmetry-breaking) cutting planes | `PaperLib.Optimization.GomoryCut.Disjunction`, `Papers.arxiv_2306_06050.CutTheoryRecall`, `Papers.arxiv_2306_06050.GomoryBranching`, `Papers.arxiv_2306_06050.NotationDiscrepancies` |
| Subsection 3.2 (`\label{subsec:intersection_and_split}`, `\eqref{eq:split}`, `\eqref{eq:sset}`, `\eqref{eq:mip_equality}`) | Polyhedral disjunctions, split disjunctions $\mathcal{D}(\boldsymbol{\pi}, \pi_0)$ and open split slabs $\mathcal{S}$, standard-form MILPs with slack-variable equivalence, invertible simplex bases $\mathcal{B}$, corner polyhedra $\mathcal{C}(\mathcal{B})$, Minkowski-gauge intersection cuts, and the strict hierarchy $\text{BFS GMI} \subsetneq \text{Split intersection} \subsetneq \text{Polyhedral intersection} \subsetneq \text{Disjunctive}$ (with $\text{Split intersection} \subseteq \text{Split} \subseteq \text{Disjunctive}$ and cut-polyhedron distinctness) | `PaperLib.Optimization.GomoryCut.{Disjunction,Inequality,SimplexTableau,Hierarchy}`, `Papers.arxiv_2306_06050.CutTheoryRecall` |
| Subsection 3.3 (`\label{subsec:gmi_derive}`, Definition 1 `\eqref{eq:gomory}`, `\eqref{eq:frac_sum}`–`\eqref{eq:gomory_disjunction_2}`) | GMI inequality definition, fractional-remainder decomposition, coefficient strengthening $\frac{1 - f_i}{1 - f_0} < \frac{f_i}{f_0}$ ($0 < f_0 < f_i < 1$), modular disjunction $k \le -1 \lor k \ge 0$, orthant max-coefficient lemma, and MILP validity | `PaperLib.Optimization.GomoryCut.Inequality`, `Papers.arxiv_2306_06050.CutTheoryRecall` |
| Subsection 3.4 (`\label{subsec:gmi_practice}`, `\eqref{eq:simplex_row}`, $\boldsymbol{\pi}^G$, `\eqref{eq:weak_gomory}`) | Simplex tableau row derivation, basic-solution separation, identification of weak-GMI and GMI cuts as elementary-split and $\boldsymbol{\pi}^G$-split intersection cuts, and nonnegative-orthant dominance of GMI over weak-GMI | `PaperLib.Optimization.GomoryCut.{Inequality,SimplexTableau}`, `Papers.arxiv_2306_06050.CutTheoryRecall`, `Papers.arxiv_2306_06050.BranchingReversals`, `Papers.arxiv_2306_06050.NotationDiscrepancies` |
| Section 4 (`\eqref{eq:efficacy}`, lines 787–801) | Euclidean cut efficacy $\mathtt{eff}(\boldsymbol{\alpha}, \beta, \mathbf{x}^{\mathrm{LP}})$, exact Euclidean hyperplane and half-space distance identities, closed-form basic-solution GMI/weak-GMI efficacies, and objective-free cut-selection variable scoring | `PaperLib.Optimization.GomoryCut.{Disjunction,SimplexTableau}`, `Papers.arxiv_2306_06050.CutTheoryRecall`, `Papers.arxiv_2306_06050.Defs`, `Papers.arxiv_2306_06050.GomoryBranching` |
| Subsection 5.1 (`\label{subsec:experiment_branch_rules}`, Table 1 `\label{tab:branch_rules}`) | `GMI`, `weak-GMI`, and `fullstrong` variable-selection rules, objective-freeness vs strong-branching objective sensitivity, strengthening ranking-reversal witness, and shifted geometric mean (`100`, `10`, `1` shifts) | `Papers.arxiv_2306_06050.Defs`, `Papers.arxiv_2306_06050.GomoryBranching`, `Papers.arxiv_2306_06050.BranchingReversals`, `Papers.arxiv_2306_06050.HybridScoringMetrics` |
| Subsections 5.2–5.3 (`\label{subsec:gmi_hist_branching}`, Tables 5–6 `\label{tab:head_to_head_geom_ratio}`) | Round-normalised cut efficacy, $\varepsilon$-filtered most-recent GMI efficacy state updates (contrasted with historical averages), root-node initialisation proportions, `gmi-10^{-x}` augmented hybrid scoring, exact tie-breaking, margin stability ($10^{-5}$ vs $10^{-2}$), and end-to-end multi-round MILP witness | `Papers.arxiv_2306_06050.Defs`, `Papers.arxiv_2306_06050.HybridHistory`, `Papers.arxiv_2306_06050.HybridScoringMetrics`, `Papers.arxiv_2306_06050.PipelineWitness` |

## Formalization Notes

Two minor notation discrepancies in `arXiv:2306.06050v2` (`main.tex`),
together with a precision note on the cutting-plane hierarchy display, are recorded with compiling
witnesses and repaired formulations in `Papers.arxiv_2306_06050.NotationDiscrepancies` and
`Papers.arxiv_2306_06050.CutTheoryRecall`:

1. **Continuous-variable entries in the GMI split vector $\boldsymbol{\pi}^G$ (Subsection 3.4,
   `main.tex` lines 769–779)**:
   The piecewise display immediately following `\eqref{eq:simplex_row}` defines
   $$\pi^G_i := \begin{cases} \lfloor \bar{a}_{ji} \rfloor, & \text{if } (f_i \le f_0) \land i \notin \mathcal{B}, \\ \lceil \bar{a}_{ji} \rceil, & \text{if } (f_i > f_0) \land i \notin \mathcal{B}, \\ 1, & \text{if } i = j, \\ 0, & \text{if } (i \ne j) \land i \in \mathcal{B}, \end{cases}$$
   omitting the integer-variable membership guard $i \in \mathcal{J}$ in the first two branches
   (setting $\pi^G_i = 0$ for continuous nonbasic variables $i \notin \mathcal{J}$, as required by
   the split-vector definition in Subsubsection 3.2.2, `main.tex` line 363:
   $\boldsymbol{\pi} \in \mathbb{Z}^{|\mathcal{J}|} \times \mathbf{0}^{n - |\mathcal{J}|}$). While both
   formulas coincide in pure integer programming ($\mathcal{J} = \mathrm{univ}$,
   `Papers.arxiv_2306_06050.paperLiteralGmiSplitVec_eq_gmiSplitVec_univ`), on the compact
   bounded MILP $x_0 + 2 x_1 = \tfrac{3}{2}$, $x_0, x_1 \ge 0$, $x_0 \in \mathbb{Z}$,
   $x_1 \in \mathbb{R}$ (`Papers.arxiv_2306_06050.discrepancyMilpMatrix`) at its unique LP-optimal
   basic solution $\bar{\mathbf{x}} = (\tfrac{3}{2}, 0)$ for basis $\mathcal{B} = \{0\}$, the
   literal formula `Papers.arxiv_2306_06050.paperLiteralGmiSplitVec` evaluates to $(1, 2)$, which
   fails `Optimization.IsSplitVector`
   (`Papers.arxiv_2306_06050.not_isSplitVector_paperLiteralGmiSplitVec`), places the MILP-feasible
   point $(1, \tfrac{1}{4})$ strictly inside the open split set
   (`Papers.arxiv_2306_06050.discrepancyMilpFeasiblePt_mem_splitOpenSet_paperLiteralGmiSplitVec`), and
   yields the zero intersection-cut normal $(0, 0)$ instead of the GMI cut $4 x_1 \ge 1$
   (`Papers.arxiv_2306_06050.intersectionCutVec_paperLiteralGmiSplitVec_ne_gmiCutVec`).
   Restricting nonbasic rounding to $i \in \mathcal{J} \setminus \mathcal{B}$ via
   `Optimization.SimplexBasis.gmiSplitVec` restores `IsSplitVector` unconditionally
   (`Optimization.SimplexBasis.isSplitVector_gmiSplitVec`) and reproduces the GMI cut across all
   standard-form MILPs (`Optimization.SimplexBasis.intersectionCutVec_splitClosedSlab_gmiSplitVec`,
   instantiated in `Papers.arxiv_2306_06050.repairedGmiSplitVec_discrepancyMilp_spec` and
   `Papers.arxiv_2306_06050.gmiTableauCut_eq_splitIntersectionCut`).

2. **Inline set-builder notation for elementary branching subproblems (Section 1, `main.tex` line
   101)**:
   Describing single-variable branching on an integer variable $x_i$ ($i \in \mathcal{J}$) with
   fractional LP value $x^{\mathrm{LP}}_i \notin \mathbb{Z}$, line 101 writes the child LP
   feasible regions as $\mathcal{P} \cap \{x^{\mathrm{LP}}_i \le \lfloor x^{\mathrm{LP}}_i \rfloor\}$
   and $\mathcal{P} \cap \{x^{\mathrm{LP}}_i \le \lceil x^{\mathrm{LP}}_i \rceil\}$ (writing the
   constant $x^{\mathrm{LP}}_i$ in place of $x_i$, and $\le \lceil x^{\mathrm{LP}}_i \rceil$ in
   place of $\ge \lceil x^{\mathrm{LP}}_i \rceil$), whereas Figure 2 caption (line 357) and
   `\eqref{eq:split}` (lines 366–372) state the intended inequalities $x_i \le \lfloor x^{\mathrm{LP}}_i \rfloor$
   and $x_i \ge \lceil x^{\mathrm{LP}}_i \rceil$. General collapse lemmas and counterexamples on
   the same planar MILP are formalized in
   `Papers.arxiv_2306_06050.literalLeftSubproblem_eq_empty_of_not_int`,
   `Papers.arxiv_2306_06050.self_mem_literalUpperLeSubproblem`,
   `Papers.arxiv_2306_06050.literalUpperLeSubproblem_eq_self`,
   `Papers.arxiv_2306_06050.literalLeftSubproblem_eq_empty`,
   `Papers.arxiv_2306_06050.literalUpperLeSubproblem_eq_self_discrepancyMilp`, and
   `Papers.arxiv_2306_06050.basicSol_mem_literalUpperLeSubproblem`, with the repaired partition
   (`Optimization.splitRight_elemSplitVec_floor_eq_ceil`,
   `Optimization.notMem_splitLeft_and_notMem_splitRight_elemSplitVec_floor`) verified in
   `Papers.arxiv_2306_06050.repairedBranchingSubproblems_spec` and
   `Papers.arxiv_2306_06050.elementary_branch_partition_of_mem_branchingCandidates`.

3. **Cutting-plane hierarchy precision (Subsection 3.2, `main.tex` line 227)**:
   Line 227 summarizes the literature hierarchy as
   $\text{BFS GMI cuts} \subset \text{Split cuts} \subset \text{Intersection cuts} \subset \text{Disjunctive cuts}$.
   Because `Optimization.IsIntersectionCut` models normalized Minkowski-gauge intersection cuts
   derived from a simplex basis cone $\mathcal{C}(\mathcal{B})$ (whereas an arbitrary split
   inequality `Optimization.IsSplitCut` need not be tight on the rays of a single basis cone),
   `Papers.arxiv_2306_06050.cuttingPlaneHierarchy_inclusions` and
   `cuttingPlaneHierarchy_strict_separations` establish both strict chains
   $\text{BFS GMI} \subsetneq \text{Split intersection} \subsetneq \text{Polyhedral intersection} \subsetneq \text{Disjunctive}$
   and $\text{Split intersection} \subseteq \text{Split} \subseteq \text{Disjunctive}$ (with
   $\text{Polyhedral intersection} \subseteq \text{Intersection} \subsetneq \text{Disjunctive}$).
