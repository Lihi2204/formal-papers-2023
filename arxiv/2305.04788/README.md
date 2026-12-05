# Fair and Efficient Allocation of Indivisible Chores with Surplus

Lean 4 (`v4.36.0`) formalization of:

> Hannaneh Akrami, Bhaskar Ray Chaudhury, Jugal Garg, Kurt Mehlhorn, and Ruta Mehta,
> *Fair and Efficient Allocation of Indivisible Chores with Surplus* (`arXiv:2305.04788`).

## Source & Attribution

- **Title**: *Fair and Efficient Allocation of Indivisible Chores with Surplus*
- **Author(s)**: Hannaneh Akrami, Bhaskar Ray Chaudhury, Jugal Garg, Kurt Mehlhorn, Ruta Mehta
- **Copyright**: Copyright © 2023 Hannaneh Akrami, Bhaskar Ray Chaudhury, Jugal Garg, Kurt Mehlhorn, Ruta Mehta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04788 (`arXiv:2305.04788`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Modules

All declarations live in `namespace Papers.arxiv_2305_04788` and are re-exported from
`Papers/arxiv_2305_04788.lean`. The formalization directly reuses canonical upstream carriers from
`CslibFrontier`:

- `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`: `BundleAllocation`,
  `AdditiveValuation`, `MonotoneValuation`, `BundleAllocation.IsComplete`,
  `BundleAllocation.ofAssignment`.
- `CslibFrontier.Algorithms.Lean.Scheduling.LPT`: `lptSchedule`, `lptOrder`,
  `antitone_comp_lptOrder`, `listSchedule`, `IsListSchedule`, `load`, `prefixLoad`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Chore fairness (`EF`, `EF1`, `EFX`, `tEFX`, proportionality), efficiency (`PO`, `fPO`), `SurplusAllocation`, Fisher markets, `(1 - ε)`-CEEI, `pEF1`, `paymentGraph`, `tEFX` feasibility, non-degeneracy |
| `Preliminaries.lean` | Propositions 1–2, zero-MPB counterexample & sharp repair for Proposition 1, and unconditional exact CEEI existence for positive additive disutilities |
| `Acyclic.lean` | Lemma 1 (`makeAcyclic`): cycle cancellation yielding an acyclic payment graph |
| `Phase1.lean` | Phase 1 of Algorithm 1, Observations 1–2, and Lemma 2 |
| `Phase2.lean` | Phase 2 of Algorithm 1, Observations 3–6, and counterexample to strict `< 1 - ε` in Observation 6 |
| `EF1Surplus.lean` | Algorithm 1 rounding (`fairAndEfficient_of_approxCEEI`), Theorem 1 (`exists_ef1_fpo_with_surplus`), and the `n - 1` tightness remark |
| `ThreeAgentsTEFX.lean` | Algorithm 2 (`efxIdenticalAlloc`), Lemma 3, Invariants 1–3, Observation 7, Lemmas 4–5, Observations 8–10, Theorem 2, and Appendix A (non-degeneracy) |
| `Witnesses.lean` | Concrete non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems and structures |

## Statement Correspondence

All 28 numbered/labeled items and the tightness remark in `main.tex`
(`arXiv:2305.04788`) are formalized 1:1 in `Papers.arxiv_2305_04788`:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2305_04788.*`) |
| :--- | :--- |
| Theorem 1 (`\label{existence}`, L184–186, L440–449) | `exists_ef1_fpo_with_surplus`, `fairAndEfficient_of_approxCEEI` |
| Theorem 2 (`\label{EFXmainthmintro2}`, L202–209) | `exists_proportional_or_tEFX_three_agents`, `three_agents_per_agent_prop_or_tEFX` |
| Definition: Fisher equilibrium (L224–231) | `ChoreFisherMarket`, `IsFisherEquilibrium` |
| Proposition 1 (`\label{PO-prop}`, L236–250) | `fisherEquilibrium_isChoreFPO`, `fisherEquilibrium_isChoreFPO_of_pos`, `fisherEquilibrium_not_isChoreFPO_of_zero_mpb` |
| Definition: `(1 - ε)`-CEEI (`\label{approx-ceei}`, L256–263) | `IsApproxCEEI` |
| Proposition 2 (`\label{pef1-prop}`, L267–280) | `isChoreEF1_of_isPEF1_of_fisherEquilibrium` |
| Lemma 1 (`\label{acyclic-prop}`, L287–300) | `makeAcyclic`, `makeAcyclic_isAcyclic`, `makeAcyclic_isFisherEquilibrium`, `makeAcyclic_isApproxCEEI` |
| Algorithm 1 (`\label{existence-alg}`, L316–364) | `phase1`, `phase2`, `fairAndEfficient_of_approxCEEI` |
| Observation 1 (`\label{lowe-p}`, L365–370) | `Phase1Inv.income_ge`, `phase1_income_ge` |
| Observation 2 (`\label{upper-bound-p}`, L372–382) | `Phase1Inv.income_le`, `phase1_income_le` |
| Lemma 2 (`\label{claim-3}`, L384–405) | `phase1_choreNeighbors_nonempty`, `phase1_unallocated_choreNeighbors_ge_two` |
| Observation 3 (`\label{complete-aloc}`, L406–411) | `phase2_complete_alloc` |
| Observation 4 (`\label{charity}`, L413–418) | `phase2_surplus_le` |
| Observation 5 (`\label{lower-1}`, L420–425) | `phase2_payment_ge` |
| Observation 6 (`\label{upper-1}`, L427–438) | `phase2_exists_erase_payment_le`, `phase2_strict_upper_counterexample` |
| Tightness Remark (L450) | `surplus_bound_tight_single_chore` |
| Definition: `tEFX` feasibility (`\label{EFX-feasibility}`, L456–462) | `IsTEFXFeasible`, `IsEFXFeasible` |
| Invariant 1 (`\label{inv1}`, L476–478) | `Inv1` |
| Invariant 2 (`\label{inv2}`, L479–481) | `Inv2` |
| Invariant 3 (`\label{inv3}`, L482–484) | `Inv3` |
| Algorithm 2 (`\label{greedy}`, L487–500) | `efxIdenticalAlloc` (via `Cslib.Algorithms.Lean.Scheduling.lptSchedule`) |
| Lemma 3 (`\label{greedy-time}`, L503–515) | `isChoreEFX_efxIdenticalAlloc` |
| Observation 7 (`\label{move-c}`, L520–531) | `obs_move_c` |
| Lemma 4 (`\label{good-case}`, L533–552) | `lemma_good_case` |
| Lemma 5 (unlabelled, L558–575) | `lemma_bad_case_invariants` |
| Observation 8 (`\label{prop-3}`, L581–593) | `obs_prop_3` |
| Observation 9 (`\label{prop-2}`, L595–606) | `obs_prop_2` |
| Observation 10 (`\label{prop-1}`, L609–614) | `obs_prop_1` |
| Appendix A Lemma (`\label{non-degeneracy-main}`, L636–657) | `perturbedValuation`, `nonDegeneracy_strict_preserved`, `nonDegeneracy_perturbed_isNonDegenerate`, `nonDegeneracy_tEFX_transfer`, `exists_tEFX_of_forall_nonDegenerate` |

## Formalization Notes

1. **Proposition 1 (`\label{PO-prop}`, `main.tex:236-250`, `arXiv:2305.04788`)**:
   The text states that every Fisher equilibrium under additive nonnegative disutilities is `fPO`,
   and the proof divides by $\mathrm{MPB}_i$ (`main.tex:243`). When some agent has
   $\mathrm{MPB}_i = 0$ (i.e., zero disutility for some chore), the literal claim does not hold:
   `Papers.arxiv_2305_04788.fisherEquilibrium_not_isChoreFPO_of_zero_mpb` constructs a concrete
   2-agent, 2-chore Fisher equilibrium that is not Pareto optimal. Under the sharp positive-MPB
   condition `∀ i, 0 < mpb hm F.disutility p i` (in particular whenever all disutilities are
   strictly positive), Proposition 1 holds (`Papers.arxiv_2305_04788.fisherEquilibrium_isChoreFPO`
   and `fisherEquilibrium_isChoreFPO_of_pos`). Theorem 1
   (`Papers.arxiv_2305_04788.exists_ef1_fpo_with_surplus`) holds unconditionally for all
   nonnegative additive disutilities by first allocating any chore with a zero-disutility agent
   to such an agent and applying Algorithm 1 on the strictly positive subinstance.

2. **Observation 6 (`\label{upper-1}`, `main.tex:427-438`, `arXiv:2305.04788`)**:
   The statement writes the strict inequality $p(Y_i \setminus \{c\}) < 1 - \varepsilon$, whereas
   Step 2 of Algorithm 1 (`main.tex:334`) deletes an edge only when every single-chore removal
   strictly exceeds $1 - \varepsilon$, leaving the weak bound $p(Y_i \setminus \{c\}) \le 1 - \varepsilon$
   (matching the proof at `main.tex:435-437`).
   `Papers.arxiv_2305_04788.phase2_strict_upper_counterexample` constructs a concrete 3-agent,
   4-chore strictly positive instance on which Algorithm 1 ends with `Y 1 = {1, 2}` and
   `bundlePayment p ((Y 1).erase c) = 1 - ε = 59 / 60` for every `c ∈ Y 1`. The sharp weak bound
   is proved in `Papers.arxiv_2305_04788.phase2_exists_erase_payment_le` and suffices to prove
   `IsPEF1` and Theorem 1 without modifying Algorithm 1.

3. **Algorithmic and CEEI scope**:
   All rounding and allocation routines of the paper (`makeAcyclic`, `phase1`, `phase2`,
   `efxIdenticalAlloc`, and the 3-agent potential-descent procedure) are formalized directly with
   explicit polynomial iteration bounds. For Theorem 1, `Papers.arxiv_2305_04788.exists_ceei_of_pos`
   establishes exact CEEI existence unconditionally under standard Lean axioms (rather than
   formalizing the externally cited polynomial-time $(1-\varepsilon)$-CEEI algorithm of Chaudhury
   et al., 2022), while `Papers.arxiv_2305_04788.fairAndEfficient_of_approxCEEI` formalizes
   Algorithm 1's rounding guarantee from any $(1-\varepsilon)$-CEEI with $\varepsilon \le 1/(5nm)$.
   In Section 4, Theorem 2 is proved directly for all nonnegative additive disutilities without
   requiring non-degeneracy perturbation, while Appendix A's perturbation lemma is formalized
   faithfully alongside it.
