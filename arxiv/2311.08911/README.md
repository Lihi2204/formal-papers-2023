# Connection Incentives in Cost Sharing Mechanisms with Budgets (`arXiv:2311.08911`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu,
*Connection Incentives in Cost Sharing Mechanisms with Budgets* (`arXiv:2311.08911`).

All definitions, algorithms, main theorems (Theorems 1–9), the Section 5 tree equivalence,
worked examples, and separation witnesses are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Connection Incentives in Cost Sharing Mechanisms with Budgets*
- **Author(s)**: Tianyi Zhang, Dengji Zhao, Junyu Zhang, Sizhe Gu
- **Copyright**: Copyright © 2023 Tianyi Zhang, Dengji Zhao, Junyu Zhang, Sizhe Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.08911 (`arXiv:2311.08911v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2311_08911.Model` | Section 3 model (`NodeReport`, `ReportProfile`, `inducedGraph`, `CostSharingMechanism`, Definitions 1–6), induced MST utilities (`mstWeight`, `mstEdgeSet`, `mstWeight_insert_le`), and Shapley coalition-shrinking lemmas |
| `Papers.arxiv_2311_08911.AMCM` | Section 4 Algorithm 1 (AMCM: `amcmNodeSelect`, `steinerCost`, `amcmEdgeSelect`, `amcmCostShare`, `amcmMechanism`) and Theorems 1–4 |
| `Papers.arxiv_2311_08911.TreeEquivalence` | Section 4 Theorem 5 (`amcmCostShare_eq_clausKleitman_on_tree`): equivalence of AMCM and the Claus–Kleitman (1973) algorithm on trees |
| `Papers.arxiv_2311_08911.SCSM` | Section 5 Algorithm 2 (`selectionFunctionWith`, `selectionFunction`, tie-breaking invariance `selectionFunctionWith_eq`), Algorithm 3 (`scsmMechanism`), Theorems 6–9, and the Section 5 tree equivalence (`scsmCostShare_eq_treeSavings_on_tree`) |
| `Papers.arxiv_2311_08911.Examples` | Worked Examples 2 (`exep21`) and 4 (`exep22`), AMCM budget-feasibility violation, and a non-tree cyclic triangle witness separating AMCM and SCSM |

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2311_08911.*`) |
| :--- | :--- |
| Definition 1 (`\label{def2}`, L238–241) | `CostSharingMechanism` |
| Definition 2 (`\label{defic}`, L247–250) | `CostSharingMechanism.IsTruthful` |
| Definition 3 (`\label{defir}`, L254–257) | `CostSharingMechanism.IsBudgetFeasible` |
| Definition 4 (L261–263) | `SatisfiesCostMonotonicity` |
| Definition 5 (L267–269) | `CostSharingMechanism.IsBudgetBalanced` |
| Definition 6 (L273–275) | `CostSharingMechanism.IsPositive` |
| Algorithm 1 (`\label{alg}`, L287–316) | `amcmMechanism` (`amcmNodeSelect`, `amcmEdgeSelect`, `amcmCostShare`) |
| Theorem 1 (`\label{thethe3}`, L333–336) | `amcmMechanism_isTruthful` |
| Theorem 2 (`\label{effi}`, L380–383) | `amcmMechanism_isBudgetBalanced` |
| Theorem 3 (L388–391) | `amcmMechanism_satisfiesCostMonotonicity` |
| Theorem 4 (L412–415) | `amcmMechanism_isPositive` |
| Example 2 (`\label{exep21}`, L430–433) | `example2_amcm_shares` |
| Theorem 5 (`\label{equva}`, L437–440) | `amcmCostShare_eq_clausKleitman_on_tree` |
| Algorithm 2 (`\label{select}`, L539–569) | `selectionFunctionWith`, `selectionFunction`, `mem_selectionFunctionWith_iff`, `selectionFunctionWith_eq` |
| Algorithm 3 (`\label{budget}`, L571–611) | `scsmMechanism` (`scsmNodeSelect`, `scsmValue`, `scsmSavingShare`, `scsmCostShare`, `scsmEdgeSelect`) |
| Example 4 (`\label{exep22}`, L642–645) | `example4_scsm_shares`, `example4_amcm_not_budgetFeasible` |
| Tree savings equivalence (prose claim, L647) | `scsmCostShare_eq_treeSavings_on_tree` |
| Theorem 6 (`\label{truthful11}`, L653–656) | `scsmMechanism_isTruthful` |
| Theorem 7 (L750–753) | `scsmMechanism_isBudgetFeasible` |
| Theorem 8 (L771–774) | `scsmMechanism_isBudgetBalanced` |
| Theorem 9 (L804–807) | `scsmMechanism_satisfiesCostMonotonicity` |

## Upstream Libraries Reused

- `Mathlib.Combinatorics.SimpleGraph.{Acyclic,Finite}`: undirected graphs `SimpleGraph`, paths/cycles, `SimpleGraph.IsTree`, `SimpleGraph.IsTree.existsUnique_path`, and `SimpleGraph.incidenceFinset`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`: `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`, and `SimpleGraph.exists_isMST`.
- `CslibFrontier.GameTheory.Cooperative.{Basic,ShapleyValue}`: `Cslib.GameTheory.CostSharingGame`, `shapleyWeight`, `shapleyValue`, `CostSharingGame.shapleyScheme`, `CostSharingGame.shapleyScheme_isBudgetBalanced`, `shapleyValue_isEfficient`, `shapleyValue_isSymmetric`, `shapleyValue_satisfiesDummy`, `shapleyValue_isAdditive`, and `unanimityGame`.

## Formalization Notes

- **Vertex carrier and valid reports:** The graph vertex set `V ∪ {s}` is modeled as `Option V` with `none` representing the source `s` and `some i` representing non-source agent `i ∈ V`. As stated in Section 3 (`main.tex:236`), a strategic misreport `θ'_i` of agent `i` with true type `θ_i` satisfies `θ'_i ⊆ θ_i`, and the source does not behave strategically; `CostSharingMechanism.IsTruthful` enforces `θi'.edges ⊆ θi.edges` explicitly and updates only agent `i`.
- **Tie-breaking in Algorithm 2 (`g^*`):** Algorithm 2 (`main.tex:539-569`) repeatedly chooses a minimum-weight edge in the cut `Ê`. We formalize the literal greedy loop parameterized by an arbitrary minimum-weight selector (`selectionFunctionWith`) and prove that its output equals the inductive budget-reachability closure `BudgetReachable` (`mem_selectionFunctionWith_iff`), establishing complete tie-breaking invariance (`selectionFunctionWith_eq`).
- **Worked examples:** Examples 1 and 3 (`main.tex:325-328, 629-632`) rely on external figure files (`1.png`, `CSMWB.png`) not included in the staged TeX source; Examples 2 and 4 (`main.tex:430-433, 642-645`) are fully specified in prose and verified verbatim in `Examples.lean`, alongside a non-tree cyclic triangle witness (`triangleGraph`) exhibiting strict Steiner routing and separating AMCM from SCSM on budget feasibility.
