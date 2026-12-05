# Remarks on Fixed Point Assertions in Digital Topology, 7 (`arXiv:2307.04969v1`)

Lean 4 formalization of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 7*
(`arXiv:2307.04969v1`).

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, propositions, theorems,
  corollaries, literature assertion predicates, and counterexamples across Sections 2–10 of
  `arXiv:2307.04969v1`.
- **Formalization notes**: One diagonal (`x = y`) quantifier omission in Theorem 2.10
  is documented with a concrete counterexample and repaired distinct-point theorems in
  `## Formalization Notes`.

## Module Structure

| Module | Paper Sections | Key Declarations (`Papers.arxiv_2307_04969.*`) |
|:--- |:--- |:--- |
| [`DigitalImages.lean`](Papers/arxiv_2307_04969/DigitalImages.lean) | Section 2.1 (Defs 2.1–2.4, Thm 2.5, Rem 2.6) | `AdjOrEq`, `cuGraph`, `IsDigitalPath`, `IsDigitalConnected`, `IsDigitallyContinuous`, `isDigitallyContinuous_iff`, `IsDigitalPath.interval_continuous`, `digitalFixedPoints` |
| [`DigitalMetricSpaces.lean`](Papers/arxiv_2307_04969/DigitalMetricSpaces.lean) | Section 2.2 (Rem 2.8, Prop 2.9, Thm 2.10, diameter) | `lpDist`, `shortestPathMetricSpace`, `IsUniformlyDiscrete`, `isUniformlyDiscrete_shortestPath`, `IsUniformlyDiscrete.cauchySeq_eventuallyConst`, `IsUniformlyDiscrete.completeSpace`, `const_of_strictly_bounded_by_shortestPath_cont`, `const_of_strictly_bounded_by_lp_cont`, `boxer2307_thm210_diagonal_counterexample`, `metricDiam` |
| [`FreezingSets.lean`](Papers/arxiv_2307_04969/FreezingSets.lean) | Section 3 (Def 3.1, Thm 5.3, Lem 5.5, Thm 5.6, Cor 5.7, Prop 5.12, Thm 5.17, Thm 5.18, `\cite{AlmuEtAl}`) | `IsFreezingSet`, `IsFreezingSet.image_of_iso`, `proj_gt_of_cuGraph_adj_of_gt`, `almu_thm25_le_counterexample`, `IsDigitalRetract`, `IsReductionPoint`, `not_isFreezingSet_of_ssubset_retract`, `mem_freezingSet_of_isReductionPoint`, `almu_thm26_i_counterexample`, `subset_fix_of_boundary_subset_fix`, `IsMinimalFreezingSet`, `isMinimalFreezingSet_boundary_box`, `normalProductGraph`, `isFreezingSet_proj_of_normalProduct` |
| [`CompatibilityAndPathContractions.lean`](Papers/arxiv_2307_04969/CompatibilityAndPathContractions.lean) | Sections 4–5 (Def 4.1, Prop 4.2, Thm 4.3, Props 4.4–4.5, Assert 4.6, Sec 5.1, Def 5.1, Assert 5.2, Prop 5.3, Def 5.4, Thms 5.5–5.6) | `AreCompatible`, `AreCompatibleTypeA`, `AreCompatibleTypeP`, `AreCompatibleTypeA.areCompatible_of_continuous`, `IsUniformlyDiscrete.compatible_iff_typeA`, `IsUniformlyDiscrete.compatible_iff_typeP`, `AreCompatible.tendsto_comp_left_of_continuousAt`, `IsUniformlyDiscrete.tendsto_comp_of_compatible`, `DalalAssertion31`, `not_cauchySeq_of_even_odd_dist_tendsto_zero`, `shortestPath_completeSpace`, `IsDigitalContraction`, `GayaHemaAssertion31`, `IsDigitalContraction.isConst_of_shortestPath`, `IsQuasiContraction`, `IsQuasiContraction.existsUnique_fixedPt_shortestPath`, `IsQuasiContraction.eventually_iterate_eq_fixedPt_shortestPath` |
| [`ThetaAndRaniContractions.lean`](Papers/arxiv_2307_04969/ThetaAndRaniContractions.lean) | Sections 6–7 (Def 6.1, Assert 6.2, Prop 6.3, Assert 7.1, Thm 7.2, Prop 7.3) | `IsGuptaTheta`, `IsThetaContraction`, `GuptaAssertion31`, `IsThetaContraction.isConst_of_shortestPath`, `IsThetaContraction.isConst_of_lp`, `RaniAssertion31`, `IsUniformlyDiscrete.existsUnique_commonFixedPt_of_commute`, `isConst_of_dominated_shortestPath_cont`, `isConst_of_dominated_lp_cont` |
| [`WeakCompatibilityAndExpansive.lean`](Papers/arxiv_2307_04969/WeakCompatibilityAndExpansive.lean) | Sections 8–10 (Def 8.1, Asserts 8.2–8.3, Rem 8.4, Assert 9.1, Ex 9.2, Defs 9.3–9.5, Assert 9.6, Secs 9.3–9.4, Thms 10.1–10.2, Asserts 10.3–10.5, Prop 10.6) | `AreWeaklyCompatible`, `SalJhaAssertion215`, `SalJhaAssertion31`, `salJha_example32_not_integer_valued`, `SuganthiAssertion31`, `suganthi_example92_counterexample`, `AreOccasionallyWeaklyCompatible`, `IsSuganthiPhi`, `IsAlphaPsiPhiContractive`, `IsAlphaAdmissible`, `SuganthiAssertion32`, `suganthi_example32_no_fixed_points`, `SuganthiM6`, `continuous_mem_suganthiM6`, `SatisfiesTiwariIneq1`..`SatisfiesTiwariIneq5`, `tiwari_eq_id_of_surjective`, `tiwari_thm31_commonFixedPt`, `tiwari_thm32_commonFixedPt`, `TiwariAssertion33`..`TiwariAssertion35` |
| [`../arxiv-2307.04969.lean`](Papers/arxiv_2307_04969/) | Umbrella export | Re-exports all six modules above |

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source of Laurence Boxer,
*Remarks on Fixed Point Assertions in Digital Topology, 7* (`arXiv:2307.04969v1`,
`main.tex`), and the formalized statements.

### 1. Theorem 2.10 (`\label{d-under-1-const}`, Section 2.2, lines 338–352)

- **Source location**: `main.tex`, Theorem 2.10 (`\label{d-under-1-const}`,
  lines 338–352 of `arXiv:2307.04969v1`).
- **Source statement**: Let $(X, d, \kappa)$ be a connected digital metric space in which either
  $d$ is the shortest-path metric or $\kappa = c_1$ and $d$ is an $\ell_p$ metric. Suppose
  $f, g : X \to X$ satisfy
  $$d(f(x), f(y)) < d(g(x), g(y)) \quad \text{for all } x, y \in X.$$
  If $g \in C(X, \kappa)$, then $f$ is a constant function.
- **Note**: In any metric space $(X, d)$ with $X \ne \emptyset$, evaluating the strict
  inequality at $x = y$ yields $d(f(x), f(x)) < d(g(x), g(x))$, i.e., $0 < 0$. Hence the
  universal quantifier $\forall x, y \in X$ makes the hypothesis unsatisfiable on every nonempty
  space (rendering the implication vacuously true, whereas its intended applications in
  Proposition 5.3, Proposition 6.3, and Proposition 7.3 apply the strict bound only to distinct
  adjacent points $x \ne y$).
- **Formal counterexample**:
  - `Papers.arxiv_2307_04969.not_forall_strict_dist_bound_of_nonempty`
    (`Papers/arxiv_2307_04969/DigitalMetricSpaces.lean`): proves that no maps $f, g : X \to X$ on
    any nonempty pseudometric space can satisfy $\forall x, y \in X,\ d(fx, fy) < d(gx, gy)$.
  - `Papers.arxiv_2307_04969.boxer2307_thm210_diagonal_counterexample`
    (`Papers/arxiv_2307_04969/DigitalMetricSpaces.lean`): exhibits the concrete connected digital
    image $X = \{0, 1\} \subset \mathbb{Z}^1$ with $c_1$-adjacency and the $\ell_1$ metric, showing
    that $\forall x, y \in X,\ d(fx, fy) < d(gx, gy)$ fails for every pair $f, g : X \to X$, while
    the distinct-point hypothesis $\forall x, y \in X,\ x \ne y \implies d(fx, fy) < d(gx, gy)$ is
    jointly satisfied by $g = \mathrm{id}_X \in C(X, c_1)$ and the constant map $f(x) = 0$.
- **Amended formalization**:
  - `Papers.arxiv_2307_04969.const_of_strictly_bounded_by_shortestPath_cont` and
    `Papers.arxiv_2307_04969.const_of_strictly_bounded_by_lp_cont`
    (`Papers/arxiv_2307_04969/DigitalMetricSpaces.lean`) restrict the strict inequality to
    $x \ne y$, preserving the full proof and conclusion that $f$ is constant.

*(Note: Sections 3–10 of `arXiv:2307.04969v1` also analyze unverified assertions from prior
literature—`\cite{AlmuEtAl}`, `\cite{DalalJAM}`, `\cite{GayaHema}`, `\cite{GuptaEtAl}`,
`\cite{Rani}`, `\cite{SalJha}`, `\cite{Sug}`, and `\cite{TiwariEtAl}`—which are accurately
critiqued by Boxer in the paper itself and formalized as explicit `Prop` definitions and
counterexamples rather than formalization notes in `arXiv:2307.04969v1`.)*

## Source & Attribution

- **Title**: *Remarks on Fixed Point Assertions in Digital Topology, 7*
- **Author**: Laurence Boxer
- **Copyright**: Copyright © 2023 Laurence Boxer (retained under the Creative Commons Attribution 4.0
  International License)
- **Source**: <https://arxiv.org/abs/2307.04969> (`arXiv:2307.04969v1`, `math.GT`, 2023-07-10)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: This adapted work is provided without warranties of any kind,
  in accordance with Section 5 of the Creative Commons Attribution 4.0 International License.
- **Adaptation Notice**: The Lean 4 formalization files (`Papers/arxiv_2307_04969.lean` and
  `Papers/arxiv_2307_04969/*.lean`), and `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original author or licensor is implied.
