# Cost-Damage Analysis of Attack Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milan Lopuhaä-Zwakenberg and Mariëlle Stoelinga, *"Cost-damage analysis of attack trees"*, `arXiv:2304.05812v1` (2023).

## Formalization Notes

The notes below record five mathematical discrepancies and one computational-encoding note identified during the formalization of Milan Lopuhaä-Zwakenberg and Mariëlle Stoelinga, *"Cost-damage analysis of attack trees"*, `arXiv:2304.05812v1` (`camready_heavy.tex`).

---

### 1. Expected Damage Arithmetic in Section 8 (Example 9, continuing Example 8)

- **Source location**: `arXiv:2304.05812v1`, Section 8 (`camready_heavy.tex`, Example 9, lines 766–768).
- **Note**: In Example 9, continuing Example 8 on the factory attack tree from Example 1, the text computes
  $$\hat{\mathrm{d}}_{\mathrm{E}}(0, 1, 1) = 0.06 \cdot 0 + 0.54 \cdot 0 + 0.04 \cdot 10 + 0.36 \cdot 310 = 112.$$
  Here the damage values of $(0, 0, 1)$ ($\hat{\mathrm{d}}(0, 0, 1) = 10$, since forcing the door alone yields damage $10$) and $(0, 1, 0)$ ($\hat{\mathrm{d}}(0, 1, 0) = 0$, since placing a bomb alone yields damage $0$) from Example 1 (lines 372–379) are swapped against the probabilities $\mathbb{P}[Y_{(0,1,1)} = (0,0,1)] = 0.54$ and $\mathbb{P}[Y_{(0,1,1)} = (0,1,0)] = 0.04$ (lines 747–750). The actual expected damage is
  $$\hat{\mathrm{d}}_{\mathrm{E}}(0, 1, 1) = 0.06 \cdot 0 + 0.54 \cdot 10 + 0.04 \cdot 0 + 0.36 \cdot 310 = 117.$$
- **Lean verification**:
  - `Papers.arxiv_2304_05812.factoryCDP_expectedDamage_011`: proves `factoryCDP.expectedDamage (factoryAttack false true true) = 117`.
  - `Papers.arxiv_2304_05812.factoryCDP_expectedDamage_011_ne_112`: proves `factoryCDP.expectedDamage (factoryAttack false true true) ≠ 112`.

---

### 2. Missing Zero-at-Bottom and Nonemptiness Hypotheses in Theorem 2

- **Source location**: `arXiv:2304.05812v1`, Section 5 (Theorem 2, lines 508–510) and Appendix A (lines 1233–1252).
- **Note**: Theorem 2 states that for any finite set $X$ and any nondecreasing function $f\colon \mathbb{B}^X \to \mathbb{R}_{\ge 0}$, there exists a cd-AT $(T, \mathrm{c}, \mathrm{d})$ with $B = X$ and $\hat{\mathrm{d}} = f$. In Appendix A, the construction defines $A_1 = \mathrm{AND}(\{v \in B \mid x^1_v = 1\}) = \mathrm{AND}(\varnothing)$ for the zero attack $\mathbf{x}^1 = \mathbf{0}$ and sets $\mathrm{d}(O_1) = f(\mathbf{0})$, implicitly treating an empty $\mathrm{AND}$-gate as evaluating to $1$. Under Definition 1 (lines 317–319: $\gamma(v) = \mathrm{BAS} \iff v$ is a leaf), internal $\mathrm{AND}$- and $\mathrm{OR}$-gates must have at least one child; consequently every finite attack tree has at least one leaf ($B \neq \varnothing$), and every cd-AT satisfies $\mathrm{S}(\mathbf{0}, v) = 0$ for all $v \in N$ and hence $\hat{\mathrm{d}}(\mathbf{0}) = 0$. Therefore no cd-AT can realize a function with $f(\mathbf{0}) > 0$ (even on $|X| = 1$) or with $X = \varnothing$.
- **Lean verification & amended statement**:
  - `Papers.arxiv_2304_05812.increasing_counterexample_nonzero_bot`: proves that the constant monotone function $f \equiv 1$ on `Fin 1 → Bool` cannot be realized as `C.totalDamage` for any cd-AT `C` with `Bas ≃ Fin 1`.
  - `Papers.arxiv_2304_05812.increasing_counterexample_empty`: proves `IsEmpty (C.tree.Bas ≃ Empty)` for every finite cd-AT `C`.
  - `Papers.arxiv_2304_05812.increasingCdAT_totalDamage_eq`: proves Theorem 2 under the exact hypotheses `[Nonempty X]`, `hf : Monotone f`, and `hf0 : f (fun _ ↦ false) = 0`.

---

### 3. Dominated Triples at BAS Leaves in Theorem 10

- **Source location**: `arXiv:2304.05812v1`, Sections 6.1 and 9 (equations at lines 575–577 and Equation (11), lines 791–796) and Appendix E (Theorem 10, lines 1356–1361 and 1438).
- **Note**: Theorem 10 states that for every node $v \in N$ of a binary treelike attack tree,
  $$\mathcal{C}_U^{\mathrm{P}}(v) = \underline{\min}\{\mathrm{EA}_v(\mathbf{x}) \in \mathtt{PTrip} \mid \mathbf{x} \in \mathcal{A}_v,\ \hat{\mathrm{c}}_v(\mathbf{x}) \le U\}$$
  (and analogously for $\mathcal{C}_U^{\mathrm{D}}(v)$ via the deterministic specialization at line 1459). However, at a BAS leaf $v$ with $\mathrm{c}(v) \le U$, the recursive definitions (lines 576 and 794) set $\mathcal{C}_U^{\mathrm{D}}(v) = \{(0, 0, 0), (\mathrm{c}(v), \mathrm{d}(v), 1)\}$ and $\mathcal{C}_U^{\mathrm{P}}(v) = \{(0, 0, 0), (\mathrm{c}(v), \mathrm{p}(v)\mathrm{d}(v), \mathrm{p}(v))\}$ without applying $\underline{\min}$. Under the paper's standing domains $\mathrm{c}\colon B \to \mathbb{R}_{\ge 0}$ and $\mathrm{p}\colon B \to [0, 1]$:
  - When $\mathrm{c}(v) = 0$ and $\mathrm{d}(v) > 0$ (deterministic, or $\mathrm{p}(v) > 0$ probabilistic), $(0, \mathrm{d}(v), 1) \sqsubset (0, 0, 0)$ (resp. $(0, \mathrm{p}(v)\mathrm{d}(v), \mathrm{p}(v)) \sqsubset (0, 0, 0)$), so $(0, 0, 0)$ is strictly dominated yet retained in $\mathcal{C}_U^{\mathrm{D}}(v)$ / $\mathcal{C}_U^{\mathrm{P}}(v)$.
  - When $\mathrm{c}(v) > 0$ and $\mathrm{p}(v) = 0$, $(0, 0, 0) \sqsubset (\mathrm{c}(v), 0, 0)$, so $(\mathrm{c}(v), 0, 0)$ is strictly dominated yet retained in $\mathcal{C}_U^{\mathrm{P}}(v)$.
  At every internal (non-BAS) gate $v$, the outer $m_U$ discards any dominated triples inherited from BAS children, and applying outer $\underline{\min}$ makes the equality hold at all nodes; hence Theorems 3, 4, 8, and 9 hold unconditionally.
- **Lean verification & amended statements**:
  - `Papers.arxiv_2304_05812.incompleteDetPF_bas_ne_minU_zero_cost`: 1-node BAS deterministic counterexample (`cost = 0`, `damage = 1`, `U = 0`).
  - `Papers.arxiv_2304_05812.incompleteProbPF_bas_ne_minU_zero_cost` and `incompleteProbPF_bas_ne_minU_zero_prob`: 1-node BAS probabilistic counterexamples (`cost = 0, prob = 1` and `cost = 1, prob = 0`).
  - `Papers.arxiv_2304_05812.CdAttackTree.paretoMin_incompleteDetPF_eq`, `incompleteDetPF_eq_minU_of_ne_bas`, and `incompleteDetPF_eq_minU_of_pos_cost` (together with `CdpAttackTree.paretoMin_incompleteProbPF_eq`, `incompleteProbPF_eq_minU_of_ne_bas`, and `incompleteProbPF_eq_minU_of_pos_cost_prob`): unconditional repair up to outer `paretoMin`, unconditional equality at all internal nodes, and exact equality at all nodes under positive BAS costs (and positive probabilities).

---

### 4. Missing Finiteness Hypotheses in Lemma 3 and Projection Commutation

- **Source location**: `arXiv:2304.05812v1`, Appendix E (Lemma 3, Eqs. (21)–(22), lines 1410–1419; proof of Theorem 9, lines 1475–1477).
- **Note**: Lemma 3 states $\underline{\min}(X \triangle_d \underline{\min}(Y)) = \underline{\min}(X \triangle_d Y)$ and $\underline{\min}(X \triangledown_d \underline{\min}(Y)) = \underline{\min}(X \triangledown_d Y)$ for arbitrary subsets $X, Y \subseteq \mathtt{PTrip}$, and the proof of Theorem 9 asserts $\underline{\min} \circ \pi \circ \underline{\min} = \underline{\min} \circ \pi$ as maps $\mathcal{P}(\mathtt{PTrip}) \to \mathcal{P}(\mathbb{R}_{\ge 0}^2)$. Both proofs select a minimal element below an arbitrary element, which requires finiteness (or well-foundedness below elements) and fails for general infinite subsets of `PTrip` containing infinite strictly decreasing chains. For all finite subsets (including all finite attack-tree attribute sets used in the paper), both identities hold.
- **Lean verification & amended statements**:
  - `Papers.arxiv_2304_05812.PTrip.paretoMin_toAttrPair_image_paretoMin_infinite_counterexample`: infinite subset of `PTrip` with empty `paretoMin` whose projection has minimal element `(0, 0)`.
  - `Papers.arxiv_2304_05812.PTrip.paretoMin_combAndSet_infinite_counterexample` and `PTrip.paretoMin_combOrSet_infinite_counterexample`: infinite `Y ⊆ PTrip` falsifying Eqs. (21) and (22) without finiteness.
  - `Papers.arxiv_2304_05812.PTrip.paretoMin_combAndSet_right`, `PTrip.paretoMin_combOrSet_right`, `PTrip.minU_combAndSet_minU`, `PTrip.minU_combOrSet_minU`, and `PTrip.paretoMin_toAttrPair_image_paretoMin` (together with their deterministic counterparts `DTrip.minU_combAndSet_minU`, `DTrip.minU_combOrSet_minU`, and `DTrip.paretoMin_toAttrPair_image_paretoMin`): proved under explicit `.Finite` hypotheses.

---

### 5. Geometric Sum Constant in Appendix C, Equation (14)

- **Source location**: `arXiv:2304.05812v1`, Appendix C (`camready_heavy.tex`, Equation (14), line 1283).
- **Note**: In the proof of Theorem 5, Equation (14) writes
  $$\sum_{i=1}^{|B|-1} 2^{i+1} = 2^{|B|+1} - 2.$$
  Since the sum begins at $2^{1+1} = 4$ (omitting $2^0 = 1$ and $2^1 = 2$), its exact value is $2^{|B|+1} - 4$. Because $2^{|B|+1} - 4 \le 2^{|B|+1} - 2$, both the displayed upper bound and the $\mathcal{O}(2^{|B|})$ complexity statement of Theorem 5 remain valid.
- **Lean verification**:
  - `Papers.arxiv_2304_05812.sum_two_pow_add_two_eq`: proves `(∑ i : Fin m, 2 ^ ((i : ℕ) + 2)) + 4 = 2 ^ (m + 2)`.
  - `Papers.arxiv_2304_05812.sum_two_pow_add_two_ne_sub_two`: proves `(∑ i : Fin m, 2 ^ ((i : ℕ) + 2)) ≠ 2 ^ (m + 2) - 2`.
  - `Papers.arxiv_2304_05812.CdAttackTree.totalCombCount_le_two_pow_sub_four` and `totalCombCount_le_two_pow_sub_two`: verify both the sharp $-4$ bound and the paper's $-2$ bound.

---

### 6. Binary-Encoded Natural-Number Weights in Theorem 1 (CDDP NP-Completeness)

- **Source location**: `arXiv:2304.05812v1`, Section 5 (Problem CDDP and Theorem 1, `camready_heavy.tex`, lines 494–502) and Appendix B (lines 1254–1264).
- **Note**: While general cd-ATs allow real-valued costs and damages in $\mathbb{R}_{\ge 0}$ (Definition 4, lines 359–365), arbitrary real numbers are not finitely encodable on a Turing machine tape. Following standard computational complexity practice (and matching binary-encoded knapsack/partition), `CddpInstance`, `treelikeCddpLanguage`, and `cddpLanguage` specialize node costs, node damages, and bounds $U, L$ to binary-encoded natural numbers $\mathbb{N}$ via `encodeCddp` (rational instances reduce in polynomial time to $\mathbb{N}$ by clearing denominators, while the graph structure is encoded in unary tokens).
- **Lean verification**:
  - `Papers.arxiv_2304_05812.knapsackDecision_to_treelikeCddp`: polynomial-size reduction from binary knapsack (`IsBinaryKnapsackFeasible`) to `treelikeCddpLanguage`.
  - `Papers.arxiv_2304_05812.treelikeCddpLanguage_isNPComplete` and `Papers.arxiv_2304_05812.cddpLanguage_isNPComplete`: unconditional $\mathrm{NP}$-completeness under `encodeCddp`.

## Source & Attribution

- **Title**: *Cost-damage analysis of attack trees*
- **Author(s)**: Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga
- **Copyright**: Copyright © 2023 Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05812 (`arXiv:2304.05812v1`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every definition, theorem, lemma, complexity bound, and counterexample in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2304_05812` across the eleven modules under `Papers/arxiv_2304_05812/`.
- **Canonical carriers**: Attack trees, Pareto optimality, computational complexity, integer linear programming, and discrete probability are formulated on shared carriers: `Digraph` (`IsAcyclic`, `IsSink`, `IsSource`, `IsOutForest`, `IsRootedTree`), `Minimal`, `NNReal` / `WithTop NNReal`, `Computability.InNP` / `IsNPComplete` / `PolyTimeManyOneReducible`, `Optimization.IsBinaryKnapsackFeasible` / `MixedBinaryProgram`, and `PMF`.
- **Mathematical scope**: All mathematical definitions, problems, theorems, lemmas, worked examples, and diagram models from Sections 3–9 and Appendices A–E of `arXiv:2304.05812v1` are formalized and verified. Section 10 experimental Matlab/Gurobi timing measurements, random AT benchmark suites, and external literature case-study datasets (Figures 4–7, Tables 3–4) are empirical evaluations outside the formal theorem scope.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2304_05812/AttackTree.lean` | Section 3, Section 6, Appendix E (Definitions 1–3) | `NodeType`, `AttackTree`, `AttackTree.Bas`, `AttackTree.children`, `AttackTree.IsTreelike`, `isTreelike_iff_isRootedTree`, `AttackTree.IsBinary`, `AttackTree.Attack`, `AttackTree.structureFun`, `AttackTree.subtreeNodes`, `AttackTree.subtree` |
| `Papers/arxiv_2304_05812/Deterministic.lean` | Section 4 (Definition 4, Eqs. (1)–(3), Figs. 1–2, Examples 1–2) | `paretoMin`, `AttrPair`, `CdAttackTree`, `totalCost`, `totalDamage`, `cdpf`, `dgc`, `cgd`, `dgc_eq_sup_cdpf`, `cgd_eq_inf_cdpf`, `factoryCD`, `factory_cdpf`, `factory_dgc_two`, `higherUpLeft_minCost_damageOne`, `higherUpMid_minCost_damageOne`, `higherUpRight_minCost_damageOne` |
| `Papers/arxiv_2304_05812/KnapsackAndComplexity.lean` | Section 5, Appendices A–B (Theorems 1–2) | `CddpSatisfiable`, `cddpSatisfiable_iff_le_dgc`, `cddpSatisfiable_iff_cgd_le`, `CddpInstance`, `encodeCddp`, `cddpLanguage`, `treelikeCddpLanguage`, `cddpLanguage_inNP`, `treelikeCddpLanguage_inNP`, `knapsackDecision_to_treelikeCddp`, `partitionToTreelikeCddp`, `treelikeCddpLanguage_isNPComplete`, `cddpLanguage_isNPComplete`, `increasingCdAT`, `increasingCdAT_totalDamage_eq`, `increasing_counterexample_nonzero_bot`, `increasing_counterexample_empty` |
| `Papers/arxiv_2304_05812/DTrip.lean` | Section 6.1, Appendix E (Lemma 3) | `DTrip`, `DTrip.toAttrPair`, `DTrip.filterBudget`, `DTrip.minU`, `DTrip.combAnd`, `DTrip.combOr`, `DTrip.combAndSet`, `DTrip.combOrSet`, `DTrip.minU_combAndSet_minU`, `DTrip.minU_combOrSet_minU`, `DTrip.paretoMin_toAttrPair_image_paretoMin` |
| `Papers/arxiv_2304_05812/DeterministicTree.lean` | Sections 6.1–6.2, Appendix E (Theorems 3–4, Examples 3–4) | `CdAttackTree.evalSubtreeTriple`, `CdAttackTree.incompleteDetPF`, `paretoMin_incompleteDetPF_eq`, `incompleteDetPF_eq_minU_of_ne_bas`, `incompleteDetPF_eq_minU_of_pos_cost`, `dgc_eq_sup_incompleteDetPF`, `cdpf_eq_paretoMin_proj_incompleteDetPF`, `cgd_eq_inf_incompleteDetPF`, `incompleteDetPF_bas_ne_minU_zero_cost`, `factoryCD_incompleteDetPF_ps`, `factoryCD_dgc_two_via_incompleteDetPF` |
| `Papers/arxiv_2304_05812/TreeComplexity.lean` | Section 6.3, Appendix C (Lemma 1, Theorem 5, Example 6) | `AttackTree.basCount`, `natCard_nonBas_add_one_eq_card_bas`, `basCount_enum_le`, `exists_mono_nonBas_enum`, `ncard_incompleteDetPF_le_two_pow_basCount`, `nodeCombCount`, `totalCombCount`, `totalCombCount_le_two_pow_sub_four`, `totalCombCount_le_two_pow_sub_two`, `totalCombCount_le_two_mul_two_pow`, `sum_two_pow_add_two_eq`, `sum_two_pow_add_two_ne_sub_two`, `expStarCD`, `ncard_expStarCD_cdpf`, `expBinaryCD`, `ncard_expBinaryCD_cdpf`, `ncard_expBinaryCD_incompleteDetPF_root` |
| `Papers/arxiv_2304_05812/DeterministicDAG.lean` | Section 7, Appendix D (Theorems 6–7, Eqs. (6)–(7) & (16)) | `BilpObjPair`, `CdAttackTree.detDagConstraints`, `detDagCostProgram`, `detDagNegDamageProgram`, `detDagBILP_eq_cdpf`, `dgc_eq_ilp`, `cgd_eq_ilp`, `factoryCD_bilp_minima` |
| `Papers/arxiv_2304_05812/Probabilistic.lean` | Sections 8–9 (Definitions 5–6, CEDPF/EDgC/CgED, Eqs. (8)–(10)) | `CdpAttackTree`, `actualizedProb`, `actualizedPMF`, `expectedDamage`, `probStructureFun`, `expectedDamage_eq_sum_probStructureFun`, `probStructureFun_or_of_isTreelike`, `probStructureFun_and_of_isTreelike`, `expectedDamage_eq_add_of_isTreelike`, `cedpf`, `edgc`, `cged`, `edgc_eq_sup_cedpf`, `cged_eq_inf_cedpf` |
| `Papers/arxiv_2304_05812/ProbabilisticExamples.lean` | Sections 8–9 (Examples 8–10) | `factoryCDP`, `factoryCDP_actualizedProb_{000,001,010,011}`, `factoryCDP_expectedDamage_011`, `factoryCDP_expectedDamage_011_ne_112`, `doubleOrCDP`, `doubleOrCDP_probStructureFun_{10,11}`, `doubleOrCDP_expectedDamage_{10,11}`, `doubleOrCDP_toCdAttackTree_cdpf`, `doubleOrCDP_cedpf` |
| `Papers/arxiv_2304_05812/PTrip.lean` | Section 9, Appendix E (Lemma 3, Eqs. (18)–(22)) | `probStar`, `probMul`, `PTrip`, `DTrip.toPTrip`, `PTrip.filterBudget`, `PTrip.minU`, `PTrip.combAndSet`, `PTrip.combOrSet`, `PTrip.filterBudget_paretoMin`, `PTrip.minU_combAndSet_minU`, `PTrip.minU_combOrSet_minU`, `PTrip.paretoMin_toAttrPair_image_paretoMin`, infinite-set sharpness counterexamples |
| `Papers/arxiv_2304_05812/ProbabilisticTree.lean` | Section 9, Appendix E (Theorems 8–10, Lemma 2, Example 10) | `CdpAttackTree.evalProbSubtreeTriple`, `range_evalProbSubtreeTriple_{bas,and,or}`, `incompleteProbPF`, `paretoMin_incompleteProbPF_eq`, `incompleteProbPF_eq_minU_of_ne_bas`, `incompleteProbPF_eq_minU_of_pos_cost_prob`, `incompleteProbPF_bas_ne_minU_zero_{cost,prob}`, `edgc_eq_sup_incompleteProbPF`, `cedpf_eq_paretoMin_proj_incompleteProbPF`, `cged_eq_inf_incompleteProbPF`, `CdAttackTree.toCdpAttackTree`, `toCdpAttackTree_incompleteProbPF`, `doubleOrCDP_incompleteProbPF_{left,right,top}` |

## Source Notes

Five mathematical discrepancies identified in `arXiv:2304.05812v1` (expected damage arithmetic in Section 8, boundary hypotheses in Theorem 2, dominated triples at BAS leaves in `C_U^D`/`C_U^P`, finiteness hypotheses in Lemma 3 and projection commutation, and the geometric sum constant in Appendix C Eq. (14)), together with the binary-encoded $\mathbb{N}$ computational encoding for `CDDP` in Theorem 1, are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
