# The Cooperative Maximal Covering Location Problem with Ordered Partial Attractions (`arXiv:2305.15169`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical formulations, equivalence theorems, valid inequalities, preprocessing reductions, Benders decomposition, and worked examples from:

- **Title:** *The Cooperative Maximal Covering Location Problem with ordered partial attractions*
- **Authors:** Concepción Domínguez, Ricardo Gázquez, Juan Miguel Morales, and Salvador Pineda
- **Source:** `arXiv:2305.15169` (`04_arxiv.tex`, publication date `2023-05-24` in `NOTICE`; DOI `10.1016/j.cor.2024.106782`)

## Source & Attribution

- **Title**: *The Cooperative Maximal Covering Location Problem with ordered partial attractions*
- **Author(s)**: Concepción Domínguez, Ricardo Gázquez, Juan Miguel Morales, Salvador Pineda
- **Copyright**: Copyright © 2023 Concepción Domínguez, Ricardo Gázquez, Juan Miguel Morales, Salvador Pineda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15169 (`arXiv:2305.15169v3`); DOI: https://doi.org/10.1016/j.cor.2024.106782; Dom\'inguez, C., G\'azquez, R., Morales, J. M., & Pineda, S. (2024). The Cooperative Maximal Covering Location Problem with ordered partial attractions. Computers & Operations Research, 170, 106782
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Standing Assumptions

- **Formalized scope:** **Sections 2–5** (`\label{sec:formulation}` through `\label{sec:Benders}`), **Example 1** (`\label{ex:ejemplo1}`, Table 1), and **Appendices A–B**, together with formal resolution and counterexamples for two statement discrepancies in `04_arxiv.tex` (see `## Formalization Notes` below).
- **Out of scope:** **Section 6** and **Appendices C–D**, which report empirical computational benchmark timings and optimality gaps obtained with Gurobi 9.5 on `Syn-Data` and `Real-Data` (Trois-Rivières).
- **Standing assumptions:** Standard paper assumptions are made explicit where used: nonnegative partial attractions `HasNonnegAttraction`, non-decreasing partial attractions in facility type `HasMonotoneAttraction`, nonnegative and non-increasing ordered median weights `HasNonnegOmfWeight` and `HasAntitoneOmfWeight`, positive customer weights `HasPosWeight`, nonempty facility type sets `HasPositiveTypes`, non-decreasing facility costs in type `HasMonotoneCost`, and nonempty scenario set `[Nonempty S]`.

## Section-to-Module Map

| Paper section | Content | Lean module | Key declarations |
| :--- | :--- | :--- | :--- |
| Sec. 2 | Instance, first-level constraints `\eqref{BL1_budgettemporal}`–`\eqref{BL1_xbinaria}`, partial attractions `\eqref{BL1_covering}`, objective `\eqref{BL1_OF1}` | [`Basic.lean`](Papers/arxiv_2305_15169/Basic.lean) | `Papers.arxiv_2305_15169.OcmclpInstance`, `Papers.arxiv_2305_15169.LocationPlan`, `Papers.arxiv_2305_15169.IsLocationFeasible`, `Papers.arxiv_2305_15169.partialAttraction`, `Papers.arxiv_2305_15169.coveringObjective` |
| Sec. 2 & Proof of Prop. 1 | OMf `\eqref{BL1_Totalcovering}` and three assignment models `\eqref{OMf}`, `\eqref{BL1_OF3}`–`\eqref{BL1_sigmabinary}`, `\eqref{SingleLevelNoLineal_U}`–`\eqref{SingleLevelNoLineal_sigmacontinuas}` | [`OrderedMedian.lean`](Papers/arxiv_2305_15169/OrderedMedian.lean) | `Papers.arxiv_2305_15169.orderedMedian`, `Papers.arxiv_2305_15169.IsOrderedAssignment`, `Papers.arxiv_2305_15169.IsBinaryAssignment`, `Papers.arxiv_2305_15169.IsSubstochasticAssignment`, `Papers.arxiv_2305_15169.sSup_isSubstochasticAssignment_eq_orderedMedian` |
| Sec. 2–3 | Bilevel `\eqref{BL1}`, MINLP `\eqref{SingleLevelNoLineal}`, Prop. 1, continuous-`z` relaxation | [`Bilevel.lean`](Papers/arxiv_2305_15169/Bilevel.lean) | `Papers.arxiv_2305_15169.IsBilevelFeasible`, `Papers.arxiv_2305_15169.IsSingleLevelFeasible`, `Papers.arxiv_2305_15169.isBilevelOptimal_iff_isSingleLevelOptimal_location`, `Papers.arxiv_2305_15169.isBilevelOptimal_iff_isBilevelRelaxedZOptimal_location` |
| Sec. 4 & Appendix A | Perspective hull, McCormick exactness, MILP `\eqref{SL}`, Prop. 2 | [`Linearization.lean`](Papers/arxiv_2305_15169/Linearization.lean) | `Papers.arxiv_2305_15169.perspWBar`, `Papers.arxiv_2305_15169.convexHull_perspW0_union_perspW1_eq_perspW0_union_closure_perspWMinus`, `Papers.arxiv_2305_15169.closure_perspWMinus_eq_convexHull_iff`, `Papers.arxiv_2305_15169.IsMilpFeasible`, `Papers.arxiv_2305_15169.isMilpOptimal_iff_isSingleLevelOptimal_location` |
| Sec. 4.1 | Valid inequalities & preprocessing: Props. 3–9 | [`ValidInequalities.lean`](Papers/arxiv_2305_15169/ValidInequalities.lean) | `Papers.arxiv_2305_15169.IsMilpFeasible.sum_w_le_u`, `Papers.arxiv_2305_15169.IsMilpFeasible.w_le_outletCapRhs`, `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpRelaxedSigmaOptimal_location`, `Papers.arxiv_2305_15169.IsMilpFeasible.sum_w_le_sumOutletCapRhs`, `Papers.arxiv_2305_15169.IsLocationFeasible.tailTypeSum_mono`, `Papers.arxiv_2305_15169.exists_fractional_upgrade_separating`, `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpOpenedSigmaOptimal_location`, `Papers.arxiv_2305_15169.isMilpOptimal_iff_isMilpZeroedRankOptimal_location` |
| Sec. 5 & Appendix B | `\eqref{SUB}`, `\eqref{SUBDUAL}`, Algorithms 1–2, Theorem 10 | [`BendersSubproblem.lean`](Papers/arxiv_2305_15169/BendersSubproblem.lean) | `Papers.arxiv_2305_15169.SubPrimalFeasible`, `Papers.arxiv_2305_15169.SubDualFeasible`, `Papers.arxiv_2305_15169.bendersPrimalOpt`, `Papers.arxiv_2305_15169.bendersEtaOpt`, `Papers.arxiv_2305_15169.isGreatest_subPrimalObj_bendersPrimalOpt`, `Papers.arxiv_2305_15169.isLeast_subDualObj_bendersDualOpt` |
| Sec. 5 | Generalized Benders cuts `\eqref{linearOAcuts}`, Master `\eqref{MasterProblem}`, simplified cut `\eqref{eq:BendersCut}` | [`Benders.lean`](Papers/arxiv_2305_15169/Benders.lean) | `Papers.arxiv_2305_15169.linearOACutHolds`, `Papers.arxiv_2305_15169.IsMasterBendersFeasible`, `Papers.arxiv_2305_15169.isMasterBendersOptimal_iff_isBilevelOptimal_location`, `Papers.arxiv_2305_15169.bendersEtaOpt_diff_eq`, `Papers.arxiv_2305_15169.bendersCutSimpHolds_of_strict` |
| Sec. 2 (`\label{ex:ejemplo1}`, Table 1), Appendix A, Sec. 5 | Example 1(a) & 1(b) across all four formulations, multiperiod witness, and counterexamples for Appendix A & `\eqref{eq:BendersCut}` | [`Examples.lean`](Papers/arxiv_2305_15169/Examples.lean) | `Papers.arxiv_2305_15169.exEjemplo1A_isBilevelOptimal`, `Papers.arxiv_2305_15169.exEjemplo1B_isBilevelOptimal`, `Papers.arxiv_2305_15169.exMultiperiod_isBilevelOptimal`, `Papers.arxiv_2305_15169.erratum1_closure_perspWMinus_ne_convexHull`, `Papers.arxiv_2305_15169.erratum2_linearOACut_separates_while_simp_accepts`, `Papers.arxiv_2305_15169.erratum2_bendersCutSimp_cuts_every_optimum` |

## Formalization Notes

Two intermediate statements in `04_arxiv.tex` (`arXiv:2305.15169`) require refinement under the paper's standing assumptions; both are accompanied by compiling standard-Lean-axioms counterexamples on genuine `OcmclpInstance` objects satisfying all standing assumptions and by sharp repaired theorems (Proposition 2 and Theorem 10 themselves hold unconditionally as stated):

1. **Appendix A (`04_arxiv.tex:936–947`, `arXiv:2305.15169`) — Perspective hull closure `conv(W^0 ∪ W^1) = closure(W^-)`:**
   - **Clarification:** By Günlük and Linderoth (2012, Lemma 3.1 and Corollary 3.1), for fixed `(i, t, s)` and partial attractions `u_i^{ts}`, `closure(W^-) = conv(W^0 ∪ W^1)` requires the active branch `W^1(i, t, s)` to be nonempty. Whenever `Φ_{λ_i}(u_i^{ts}) < T_i^{ts}` (any uncovered customer), `W^1(i, t, s) = ∅` implies `W^-(i, t, s) = ∅` and `closure(W^-) = ∅`, whereas `(0, 0) ∈ W^0 ⊆ conv(W^0 ∪ W^1) = {(0, 0)}`. The closed perspective relaxation `perspWBar` (`0 ≤ z ≤ 1`) remains equal to `conv(W^0 ∪ W^1)` unconditionally, so Proposition 2 holds without modification.
   - **Counterexample ([`Examples.lean`](Papers/arxiv_2305_15169/Examples.lean)):** On Example 1(a) (`Papers.arxiv_2305_15169.exEjemplo1InstA`, satisfying all standing assumptions via `Papers.arxiv_2305_15169.exEjemplo1InstA_standingAssumptions` and `Papers.arxiv_2305_15169.exEjemplo1InstA_hasMonotoneCost`) at optimal placement `exEjemplo1AX` and uncovered customer `i = 3` (0-indexed `2`): `Papers.arxiv_2305_15169.erratum1_perspW1_empty_ejemplo1` and `Papers.arxiv_2305_15169.erratum1_closure_perspWMinus_ne_convexHull`.
   - **Sharp repair ([`Linearization.lean`](Papers/arxiv_2305_15169/Linearization.lean)):** `Papers.arxiv_2305_15169.convexHull_perspW0_union_perspW1_eq_perspWBar`, `Papers.arxiv_2305_15169.convexHull_perspW0_union_perspW1_eq_perspW0_union_closure_perspWMinus`, and `Papers.arxiv_2305_15169.closure_perspWMinus_eq_convexHull_iff`.

2. **Section 5 (`04_arxiv.tex:603–607`, `arXiv:2305.15169`) — Simplified Benders cut `\eqref{eq:BendersCut}` vs `\eqref{linearOAcuts}`:**
   - **Clarification:** Line 607 states that `\eqref{eq:BendersCut}` coincides with `\eqref{linearOAcuts}`. By Appendix B Case 1 (`Papers.arxiv_2305_15169.bendersGammaOpt_add_bendersDeltaOpt`), Algorithm 2 satisfies `γ^*_{τ⁻¹(j)} + δ^*_j = λ_{τ⁻¹(j)} ū_j` rather than `γ^*_{r^*_{jk}} + δ^*_j = λ_{τ⁻¹(j)} ū_j`, so for every upgrade index `k > k̄_j` the simplified coefficient and the exact dual multiplier `η^*_{jk}` differ by `(λ_{r^*_{jk}} a_{jk} - λ_{τ⁻¹(j)} ū_j) - η^*_{jk} = γ^*_{r^*_{jk}} - γ^*_{τ⁻¹(j)}`. When `ū_j < a_{ijk}^{ts}` for all `k > k̄_j`, we have `r^*_{jk} ≤ τ⁻¹(j)` and `γ^*_{r^*_{jk}} ≥ γ^*_{τ⁻¹(j)}`, making `\eqref{eq:BendersCut}` a valid (but in general strictly weaker) relaxation of `\eqref{linearOAcuts}` that can admit fractional or subproblem-infeasible solutions rejected by `\eqref{linearOAcuts}`. When non-decreasing attractions allow ties `a_{ijk}^{ts} = ū_j` for `k > k̄_j`, `γ^*_{r^*_{jk}} - γ^*_{τ⁻¹(j)}` can be strictly negative and `\eqref{eq:BendersCut}` can cut off every global optimum.
   - **Counterexamples ([`Examples.lean`](Papers/arxiv_2305_15169/Examples.lean)):**
     - Strict relaxation gap on `Papers.arxiv_2305_15169.exBendersGapInst` (standing assumptions and strict positivity/monotonicity proved in `exBendersGapInst_standingAssumptions`, `exBendersGapInst_hasMonotoneCost`, and `exBendersGapInst_strictPos`; location feasibility of candidate `exBendersGapCand` proved in `exBendersGapCand_isLocationFeasible`): `Papers.arxiv_2305_15169.erratum2_strict_eta_lt_simpCoeff` (`4 < 7`) and `Papers.arxiv_2305_15169.erratum2_linearOACut_separates_while_simp_accepts` (`12 ≰ 11` vs `12 ≤ 14`).
     - Cut invalidity under an attraction tie on `Papers.arxiv_2305_15169.exBendersTieInst` (standing assumptions and strict positivity proved in `exBendersTieInst_standingAssumptions`, `exBendersTieInst_hasMonotoneCost`, and `exBendersTieInst_strictPos`): `Papers.arxiv_2305_15169.erratum2_bendersCutSimp_cuts_every_optimum`.
   - **Sharp repair ([`Benders.lean`](Papers/arxiv_2305_15169/Benders.lean)):** `Papers.arxiv_2305_15169.bendersEtaOpt_diff_eq`, `Papers.arxiv_2305_15169.bendersRStar_le_symm_of_lt`, `Papers.arxiv_2305_15169.bendersEtaOpt_le_simpCoeff_of_lt`, `Papers.arxiv_2305_15169.linearOACutRhs_le_bendersCutSimpRhs_of_strict`, and `Papers.arxiv_2305_15169.bendersCutSimpHolds_of_strict`.

*(Minor source cross-reference/notation notes: `04_arxiv.tex:382` cross-references `\ref{app:tmaAlgoritmoBenders}` (Appendix B) in the proof of Proposition 2, whereas Appendix A contains the proof of Proposition 2; and `04_arxiv.tex:534` omits `\sum_{k \in \K_j}` in the first term of `\eqref{linearOAcuts}`, whereas `\eqref{SUB_OF}` at `04_arxiv.tex:516` includes it.)*

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2305_15169'
```
