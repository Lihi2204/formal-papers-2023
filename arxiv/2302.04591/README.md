# Compact MILP Formulations for the $p$-Center Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, compact mixed-integer linear programming formulations $(CP_1)$ and $(CP_2)$, linear relaxation comparisons, and two-step exact resolution algorithm from Zacharie Ales and Sourour Elloumi, *"Compact MILP formulations for the $p$-center problem"*.

## Source & Attribution

- **Title**: *Compact MILP formulations for the $p$-center problem*
- **Author(s)**: Zacharie Ales, Sourour Elloumi
- **Copyright**: Copyright © 2023 Zacharie Ales, Sourour Elloumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04591v1 (`arXiv:2302.04591v1`); DOI: https://doi.org/10.1007/978-3-319-96151-4_2; Published in *Combinatorial Optimization* (ISCO 2018), LNCS 10856
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, propositions, structural assumptions, and algorithmic correctness/equivalence results in Sections 1–3 of `arXiv:2302.04591v1` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 consists of empirical CPU runtime tables on OR-Library benchmark instances using Java and CPLEX and is outside the mathematical scope of this formalization.

## Module Structure

| Source Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Introduction & Classical Formulations) | `Papers/arxiv_2302_04591/Defs.lean` | `PCenterInstance`, combinatorial optimal radius `optRadius` (`exists_opt_facilitySet`), strictly increasing distinct distances $D^0 < D^1 < \dots < D^K$ (`sortedDist`), classical MILP formulations $(P_1)$, $(P_2)$, $(P_3)$, $(P_4)$ and their LP relaxations, MILP validity of $(P_1)$ (`optValP1_eq_optRadius`) and $(P_2)$ (`optValP2_eq_optRadius`), and LP inequality $v(\overline{P_3}) \le v(\overline{P_4})$ (`optValP3LP_le_optValP4LP`). |
| Section 2.1 (Formulation $(CP_1)$) | `Papers/arxiv_2302_04591/FormulationCP1.lean` | Step-variable ordering constraints $z^{k+1} \le z^k$ (`IsZOrdered`), augmented formulation $(P_2')$, LP relaxation equivalence $v(\overline{P_2'}) = v(\overline{P_2})$ (`optValP2PrimeLP_eq_optValP2LP`), client neighborhoods $N_i^k$ (`nearFacilities`), jump index sets $S_i$ (`jumpIndices`, `card_jumpIndices_le_min`), active index sets $S_i \cup \{K\}$ (`activeIndices`, `card_activeIndices_sum_le`), compact formulation $(CP_1)$, MILP validity (`optValCP1_eq_optRadius`), and LP relaxation equivalence $v(\overline{CP_1}) = v(\overline{P_2})$ (`optValCP1LP_eq_optValP2LP`). |
| Section 2.2 (Formulation $(CP_2)$) | `Papers/arxiv_2302_04591/FormulationCP2.lean` | Single integer radius-index formulation $(CP_2)$ (`CP2Point`, `IsFeasibleCP2`, `IsFeasibleCP2LP`), bidirectional integer solution correspondence with $(CP_1)$ (`exists_feasibleCP2_of_feasibleCP1`, `exists_feasibleCP1_of_feasibleCP2`), MILP validity (`optRadiusFromCP2_eq_optRadius`, `exists_optValCP2_eq_cast`), unit-step rank distance assumption (`IsRankDistances`, `rankInstance`), and LP relaxation comparison $v(\overline{CP_2}) \le v(\overline{CP_1})$ (`optValCP2LP_le_optValCP1LP`). |
| Section 3 (Two-Step Resolution Algorithm) | `Papers/arxiv_2302_04591/TwoStepAlgorithm.lean` | Initial bounds $LB_0, UB_0$ (`lb0_le_optRadius`, `optRadius_le_ub0`), distance clamping (`clampDistances`, `optRadius_clampDistances_eq`, `card_distinctDistances_clampDistances_le`), dominated facility and dominated client reductions (`optRadius_removeFacility_eq`, `optRadius_removeClient_eq`), next-distance rounding (`roundUpToDist`), Step 1 iterative LP lower-bound lifting (`step1Bound_le_optRadius`, `step1Bound_terminates`), Step 2 exact optimization (`twoStepAlgorithm_exact`), and equivalence of Step 1's fixed point with Elloumi–Labbé–Pochet's $LB^*$ (`step1FixedPoint_eq_elloumiLBStar`). |
| Summary & Export | `Papers/arxiv_2302_04591/Umbrella.lean` | Re-exports all four modules and establishes equivalence of Step 1 instantiated with $(CP_1)$ (`step1IterCP1_eq_step1Iter`, `step1BoundCP1_eq_elloumiLBStar`). |

## Formalization Notes

- **Active-constraint count in $(CP_1)$ (`card_activeIndices_sum_le`)**: In Section 2.1, the paper remarks in passing that the number of covering constraints $\sum_{i \in \mathcal{N}} |S_i \cup \{K\}|$ is bounded by both $NM$ and $NK$. Because each client $i$ can have up to $M$ jump indices in $S_i \subseteq \{1, \dots, K-1\}$ (when all $M$ distances from client $i$ lie strictly between $D^0$ and $D^K$), adding $K$ can yield $|S_i \cup \{K\}| = M + 1$. Accordingly, `card_activeIndices_sum_le` proves the exact bound $N \min(M + 1, K)$ (for $K > 0$), which preserves the paper's $\mathcal{O}(\min(NM, NK))$ complexity bound in Table 1.
- **Formulations $(P_3)$ and $(P_4)$ (`IsFeasibleP3LP`, `optValP3LP_le_optValP4LP`)**: In Section 1, $(P_3)$ is described in prose as replacing the "left-hand side" of the covering constraint $\sum_{j : d_{ij} \le D^k} y_j \ge \sum_{q=1}^k u_q$ of $(P_4)$ by $u_k$. `IsFeasibleP3LP` formalizes the intended relaxation replacing the right-hand side $\sum_{q=1}^k u_q$ by $u_k$. In addition, both $(P_3)$ and $(P_4)$ follow the paper's 1-indexed display over $k \in \{1, \dots, K\}$ (omitting $D^0$), so `optValP3LP_le_optValP4LP` includes the natural hypothesis `0 < numDistinctSteps I` (i.e., $K \ge 1$) to ensure the constraint $\sum_{k=1}^K u_k = 1$ is feasible.
- **Standard non-degeneracy hypotheses**: Following the implicit setting of the paper (finite nonempty client and facility sets with at least one facility opened), the formalized theorems make `[Nonempty ι]`, `[Nonempty κ]`, and `(hp : 1 ≤ I.p)` explicit where required.
