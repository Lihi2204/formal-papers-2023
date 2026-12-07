# The Waste-to-Biomethane Logistic Problem: A Mathematical Optimization Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mixed-integer linear programming (MILP) formulation, variable-reduction theorem, and planar parameter realizations from Víctor Blanco, Yolanda Hinojosa, and Victor Zavala, *The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach* (`arXiv:2312.01995`, `math.OC`, 2023-12-04).

## Formalization Notes

Notes on minor statement discrepancies observed while formalizing the compiled source `W2BLP_Arxiv.tex` (`arXiv:2312.01995`, 2023-12-04):

1. **One-way implication vs. equivalence for the aggregate gas-injection lower bound and retained constraints (Section 3.3, lines 372–375, 415, 462, eqs. (8), (9), (11), (20), (23))**:
   - **Source statement**: The text remarks that, via flow conservation at pre-treatment plants (eq. (3)), the minimum waste collection constraint (eq. (8): $\sum_{i \in N}\sum_{j \in P_1} x^1_{ij} \ge p W$) and the minimum gas injection share constraint (eq. (9): $\sum_{j \in P_2}\sum_{\ell \in I} x^I_{j\ell} \ge q \gamma_1 \sum_{k \in P_1}\sum_{j \in P_2} x^2_{kj}$) "can be equivalently rewritten as" eq. (11): $\sum_{j \in P_2}\sum_{\ell \in I} x^I_{j\ell} \ge p q \delta \gamma_1 W$. The line-415 and line-462 constraint listings subsequently substitute eqs. (11) and (23) in place of eqs. (8) and (9), and the line-462 listing omits the one-index form of the plant–pipeline compatibility constraint eq. (20).
   - **Discrepancy and resolution**: Under the standing assumptions $q > 0$, $\gamma_1 > 0$, and $\delta > 0$, equations (3), (8), and (9) imply equation (11) (proved in `Papers.arxiv_2312_01995.LogisticsNetwork.IsFeasible.gpn_injection_lower_bound`). However, equation (11) is strictly weaker than the conjunction of equations (8) and (9) whenever total collected waste $\sum_{i \in N}\sum_{j \in P_1} x^1_{ij}$ differs from $p W$. The compiling counterexample `Papers.arxiv_2312_01995.gpn_lower_bound_not_sufficient_for_share` exhibits a genuine planar `LogisticsNetwork` with $p = 1/2$, $W = 200$, collected waste $200 > p W$, and total injected biomethane $32 \ge 32 = p q \delta \gamma_1 W$ satisfying equations (3), (8), and (11) while violating equation (9) ($32 < 64 = q \gamma_1 \sum_{k,j} x^2_{kj}$). Accordingly, both `IsFeasible` (in `Model.lean`) and `IsReducedFeasible` (in `Reduction.lean`) retain eqs. (8) and (9) rather than substituting eqs. (11) and (23), deriving eqs. (11) and (23) as theorems (`LogisticsNetwork.IsFeasible.gpn_injection_lower_bound` and `LogisticsNetwork.IsReducedFeasible.gpn_injection_lower_bound`), and `IsReducedFeasible` also retains the one-index form `t j ≤ y₂ j` of eq. (20) so that exact feasibility equivalence (`feasible_iff_reducedFeasible`) holds between $(W2BLP)_0$ and $(W2BLP)$.

2. **Index-set notation and pipeline installation cost nonnegativity in Lemma 3.1 (Section 3.3, lines 433–444)**:
   - **Source statement**: Line 434 writes `for some j \in P and \ell \in I`, and bounds the set-up cost of the redirected solution $\hat S$ by that of $\bar S$ without explicitly stating $g_{j\ell} \ge 0$ in Section 3.1.3.
   - **Resolution**: In `Papers.arxiv_2312_01995.LogisticsNetwork.IsOptimal.exists_single_injection`, $P$ is formalized as the anaerobic digestion candidate set `P₂`, and nonnegativity `g_nonneg : ∀ j ℓ, 0 ≤ g j ℓ` is included among the standing parameter hypotheses of `LogisticsNetwork` so that replacing multiple open links $\bar t_{j\ell} = 1$ with a single minimum-cost link $\hat t_{j,\ell(j)} = 1$ does not increase total installation cost.

## Source & Attribution

- **Title**: *The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach*
- **Author(s)**: Víctor Blanco, Yolanda Hinojosa, Victor Zavala
- **Copyright**: Copyright © 2023 Víctor Blanco, Yolanda Hinojosa, Victor Zavala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01995 (`arXiv:2312.01995v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All mathematical definitions, flow conservation identities, implied inequalities, variable-reduction dominance results (Lemma 3.1), reduced MILP equivalence theorems (Section 3), and planar Euclidean cost and proportional-share formulas (Sections 4–5) from `W2BLP_Arxiv.tex` (`arXiv:2312.01995`) are formalized. Empirical Gurobi solver timing and MIP-gap benchmarks on synthetic instances (Section 4, Tables 1–2) and the Upper Yahara watershed numerical case study (Section 5, Table 3) are computational experiments rather than theoretical theorems and are outside the theorem scope, except for the formalization of the planar parameter definitions and a six-stage planar witness verifying joint constraint consistency.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 3 (eqs. (1)–(20), $(W2BLP)_0$) | `Papers.arxiv_2312_01995.Model` | `LogisticsNetwork`, `FullPlan`, `LogisticsNetwork.setupCost`, `LogisticsNetwork.transportCost`, `LogisticsNetwork.IsFeasible`, `LogisticsNetwork.IsOptimal`, `LogisticsNetwork.IsFeasible.total_dow_eq`, `LogisticsNetwork.IsFeasible.total_biomethane_eq`, `LogisticsNetwork.IsFeasible.total_fertilizer_eq`, `LogisticsNetwork.IsFeasible.total_lng_eq`, `LogisticsNetwork.IsFeasible.gpn_injection_lower_bound`, `LogisticsNetwork.IsFeasible.sum_xI_row_le` |
| Section 3 (Lemma 3.1, eqs. (21)–(24), reduced $(W2BLP)$) | `Papers.arxiv_2312_01995.Reduction` | `LogisticsNetwork.cheapestInjection`, `LogisticsNetwork.minInjectionCost`, `FullPlan.redirectInjection`, `LogisticsNetwork.IsOptimal.exists_single_injection`, `ReducedPlan`, `LogisticsNetwork.IsReducedFeasible`, `LogisticsNetwork.IsReducedOptimal`, `LogisticsNetwork.IsReducedFeasible.gpn_injection_lower_bound`, `LogisticsNetwork.feasible_iff_reducedFeasible`, `LogisticsNetwork.isReducedOptimal_iff_isOptimal_embed`, `LogisticsNetwork.IsOptimal.exists_isReducedOptimal` |
| Sections 4–5 (planar parameters & witness) | `Papers.arxiv_2312_01995.PlanarInstance` | `planarWasteCost`, `planarDowCost`, `planarFertilizerCost`, `planarLngProfit`, `proportionalShare`, `sampleNetwork`, `sampleMultiInjectionPlan`, `sampleNetwork_feasible`, `sampleNetwork_redirect_strict_setup_saving`, `gpn_lower_bound_not_sufficient_for_share` |
| Top-level entry point | `Papers.arxiv_2312_01995` | Re-exports `Model`, `Reduction`, and `PlanarInstance` |
