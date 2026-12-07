# Network Revenue Management with Markovian-Correlated Customer Arrivals (`arXiv:2305.05829v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiashuo Jiang, *"Constant Approximation for Network Revenue Management
with Markovian-Correlated Customer Arrivals"* (`arXiv:2305.05829v3`).

## Source & Attribution

- **Title**: *Constant Approximation for Network Revenue Management with Markovian-Correlated Customer Arrivals*
- **Author(s)**: Jiashuo Jiang
- **Copyright**: Copyright © 2023 Jiashuo Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05829 (`arXiv:2305.05829v3`); arXiv cs.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in the 11 modules under [`Papers/arxiv_2305_05829/`](Papers/arxiv_2305_05829/)
live in `namespace Papers.arxiv_2305_05829` and are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

Every mathematical definition, arrival-model embedding, algorithm, claim, lemma, proposition, and
theorem compiled in `paper.tex` is formalized in Lean 4, including
both proofs of Lemma 2 (`lem:lowerbound`), the choice-based assortment extension, and explicit
counterexamples and sharp repairs for the hypothesis qualifications and boundary equations recorded in
[Formalization Notes](#formalization-notes). Section 7.2 (`tab:settingA`–`tab:settingB`) reports empirical airline
simulations, which are outside formal proof scope.

## Canonical Upstream Carriers Used

- **Inhomogeneous Markov chains**: `PaperLib.Probability.MarkovChain.Inhomogeneous`
  (`ProbabilityTheory.inhomMarkovChainLaw`, `inhomMarginal`, projection lemmas).
- **Linear programming duality**: `PaperLib.Optimization.LinearProgramming.StandardForm` and
  `PaperLib.Optimization.LinearProgramming.StrongDuality` (`LinearProgramming.IsIneqPrimalFeasible`,
  `IsIneqDualFeasible`, `exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`,
  `sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible`).
- **Probability & asymptotics**: `TauCeti.Probability.Kernel.PMF`,
  `TauCeti.Probability.ProbabilityMassFunction.Finite`, and `Mathlib.Analysis.Asymptotics.Defs`
  (`Asymptotics.IsBigO`).

## Module Map and Paper Correspondence

| Source Reference (`paper.tex`) | Module | Primary Lean Declarations |
| :--- | :--- | :--- |
| §2 (`sec:problem`, `eqn:042203`) | [`Model.lean`](Papers/arxiv_2305_05829/Model.lean) | `NRMInstance`, `reqSet`, `prodSet`, `maxResources`, `canServe`, `consumeCap`, `markovKernel`, `markovChainMeasure`, `marginalPMF`, `marginalProb`, `condProb`, `pathPMF`, `pathPMF_toMeasure_eq` |
| §2–§3 (`eqn:capacityconstraint`, `eqn:optimal`, `eqn:regret`, `eqn:backward`) | [`DynamicProgram.lean`](Papers/arxiv_2305_05829/DynamicProgram.lean) | `RandOnlinePolicy`, `policyJointPMF`, `policyJointPMF_support_capacity`, `expectedReward`, `dpVal`, `expectedReward_le_dpVal`, `dpGreedyPolicy`, `dpGreedy_expectedReward_eq_dpVal`, `optReward`, `approxRatio`, `approxRatio_dpGreedyPolicy_eq_one` |
| §3, App. B, §7.1 (`lp:DP`, `lp:ADP`, `lem:LPupperbound`, `alg:linearADP`, `eqn:100501`–`100504`) | [`LinearApproxLP.lean`](Papers/arxiv_2305_05829/LinearApproxLP.lean) | `IsDPFeasible`, `dpLPVal_eq_optReward`, `IsADPFeasible`, `adpLPVal_eq_sInf_ineqPrimal`, `exists_isADPFeasible_adpObj_eq_adpLPVal`, `dpVal_le_linApproxVal`, `optReward_le_adpLPVal`, `linearADPPolicy`, `basisADPPolicy` |
| §3.1, App. B (`sec:OtherUB`, `lp:UF`, `lp:DualUF`, `lp:ADP-HV`, repaired `eqn:043101`–`043104`) | [`HighVarianceLP.lean`](Papers/arxiv_2305_05829/HighVarianceLP.lean) | `HVModel`, `hvNRMInstance`, `hv_marginalProb_succ`, `ufLPVal_eq_dualUFLPVal`, `exists_uf_primal_and_dual_optimal`, `isADPFeasible_hvADP`, `adpLPVal_le_one_add_inv_mul_ufLPVal` |
| §3.1, App. B (`prop:tightUB`) | [`HighVarianceAsymptotics.lean`](Papers/arxiv_2305_05829/HighVarianceAsymptotics.lean) | `hvOpenLoopPolicy`, `ufLPVal_sub_le_optReward`, `prop_tightUB`, `hvScaleWitness`, `hvScaleWitness_satisfies_prop_tightUB` |
| §4–§5, App. C (`alg:BMP`, `lem:lowerbound`, `lem:upperbound`, `thm:CR`, `claim:basis`) | [`BidPricePolicy.lean`](Papers/arxiv_2305_05829/BidPricePolicy.lean) | `bidPrice`, `bidThreshold`, `bidPricePolicy`, `isADPFeasible_hat`, `adpLPVal_le_one_add_maxResources_mul_bidPriceSum`, `basisPsi`, `expectedReward_bidPricePolicy_ge`, `bidPricePolicy_ge_inv_one_add_maxResources_mul_optReward`, `inv_one_add_maxResources_le_approxRatio_bidPricePolicy`, `exists_nondegenerate_bidPrice_cr_witness` |
| §5.1, App. C (`lem:lowerbound` Markov-inequality proof) | [`BidPriceThresholdProof.lean`](Papers/arxiv_2305_05829/BidPriceThresholdProof.lean) | `termIReward`, `termIIReward`, `markov_tower_condProb`, `markov_ineq_consumedBefore`, `union_bound_not_canServe`, `expectedReward_bidPricePolicy_ge_via_threshold` |
| §6, App. D (`assump:assort`, `eqn:Assortbackward`, `lp:AssortADP`, `lem:AssortUB`) | [`AssortmentDP.lean`](Papers/arxiv_2305_05829/AssortmentDP.lean) | `AssortInstance`, `toNRMInstance`, `AssortOnlinePolicy`, `assortDpVal`, `assortDpGreedyPolicy`, `assortDpLPVal_eq_optReward`, `IsAssortADPFeasible`, `assortOptReward_le_adpLPVal` |
| §6, App. D (`alg:assortBMP`, `lem:assortlowerbound`, `lem:assortupperbound`, `thm:assortCR`) | [`AssortmentPolicy.lean`](Papers/arxiv_2305_05829/AssortmentPolicy.lean) | `assortBidPrice`, `optAssortSet`, `assortBidPricePolicy`, `expectedReward_assortBidPricePolicy_ge`, `isAssortADPFeasible_hat`, `assortBidPricePolicy_ge_inv_one_add_maxResources_mul_optReward`, `exists_nondegenerate_assort_cr_witness` |
| §1.1, App. A (`sec:Corremodel`) | [`ArrivalModels.lean`](Papers/arxiv_2305_05829/ArrivalModels.lean) | `indepNRMInstance`, `indep_pathPMF_apply`, `randomOrderNRMInstance`, `randomOrder_prefixPathPMF_perm`, `randomOrder_fullArrivalCount_prob`, `indepJointCount`, `correlJointCount`, `exogNRMInstance`, `exog_pathPMF_map_lastState_eq`, `hv_arrivalCount_map_eq_D` |
| Errata counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2305_05829/ErrataCounterexamples.lean) | `lem_lowerbound_false_nonint_cap`, `thm_CR_false_nonint_cap`, `claim_basis_false_without_inCapRange`, `hvADPLiteral_not_isADPFeasible`, `hvLiteralLPGap_uf_lt_adp`, `lem_assortlowerbound_false_literal_eqn052202`, `lem_assortlowerbound_and_CR_false_literal_eqn050701` |

## Formalization Notes

All notes below apply strictly to compiled lines of
`paper.tex`
(`arXiv:2305.05829v3`). Counterexample theorems verifying necessity of each qualification or
equation repair are compiled under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2305_05829/ErrataCounterexamples.lean) within namespace
`Papers.arxiv_2305_05829`.

### Substantive Hypothesis Clarifications and Equation Repairs

1. **Integrality and positivity of capacities and capacity-box restriction for bid-price analysis
   (`sec:problem`, `lem:lowerbound`, `thm:CR`, `claim:basis`)**:
   - **Positive capacities (`0 < C_i`)**: Section 2 (`paper.tex:261`) specifies
     `C_i \in \mathbb{R}_{\ge 0}`, whereas the bid price update (`eqn:042202`, `paper.tex:382`) and
     dual construction (`eqn:042301`, `paper.tex:460`) divide by `C_i` (`m = 0` is degenerate; for
     nonempty resource constraints used in `bidPrice`, `assortBidPrice`, `hatBeta`, and
     `prop:tightUB`, positive capacities `∀ i, 0 < C_i` are needed).
   - **Integer capacities (`C_i \in \mathbb{Z}_{>0}`) in the threshold/Markov-inequality proof of
     Lemma 2 (`lem:lowerbound`, `paper.tex:438`, `sec:pf5`, `paper.tex:886, 890`)**: The first proof
     of `lem:lowerbound` (and `lem:assortlowerbound` in `sec:pf6`, `paper.tex:1161, 1165`) equates
     `b_{i,t} \ge C_i` (`c_{i,t} \le 0`) with `c_{i,t} < a_{i,j(\bm{s})} = 1`, which holds for
     binary consumptions `a_{j,i} \in \{0, 1\}` when `C_i` is a positive integer.
     - *Counterexample for Lemma 2 (`lem:lowerbound`, `paper.tex:438`)*:
       `Papers.arxiv_2305_05829.lem_lowerbound_false_nonint_cap` on `nonintLowerBoundInst`
       (`T = 2, m = 1, n = 1, C_0 = 3 / 2 ≥ 1, r_0 = 1, a_{0,0} = 1`): the literal recursion gives
       `\nu^1_0(0) = 4 / 3`, while the policy collects expected reward `1 < 4 / 3`.
     - *Counterexample for Theorem 1 (`thm:CR`, `paper.tex:491`)*:
       `Papers.arxiv_2305_05829.thm_CR_false_nonint_cap` on `nonintCRInst` (`T = 4, m = 3, n = 4`,
       `C = (7 / 4, 1, 1) ≥ 1`, `L = 3`): `bidPricePolicy` collects `201 / 9` while the feasible
       alternative policy `nonintCRAltPolicy` achieves `9008 / 90 ≤ \OPT`, violating
       `\OPT ≤ (1 + L) \ALG` (`804 / 9 < 9008 / 90`).
     - *Remark*: Both the basis-function proof (`BidPricePolicy.lean`) and the
       threshold/Markov-inequality proof (`BidPriceThresholdProof.lean`) of `lem:lowerbound`, as
       well as `thm:CR`, `lem:assortlowerbound`, and `thm:assortCR`, require positive integer
       capacities (`∀ i, ∃ k : ℕ, 0 < k ∧ C i = k`), whereas `lem:upperbound`
       (`adpLPVal_le_one_add_maxResources_mul_bidPriceSum`) and `lem:assortupperbound` hold for
       arbitrary positive real capacities `0 < C_i`.
   - **Reachable capacity box `0 ≤ c ≤ C` in `claim:basis` (`paper.tex:945, 967, 983`)**: The
     statement of `claim:basis` (`paper.tex:983–992`) quantifies over unconstrained `\bc` without
     `0 ≤ c_i ≤ C_i` (`InCapRange`), even though the inductive proof (`paper.tex:945, 967`)
     explicitly restricts to `\bc ≤ \bm{C}` (`\psi_j(\bc) ≤ 1`).
     - *Counterexample*: `Papers.arxiv_2305_05829.claim_basis_false_without_inCapRange` on
       `outOfRangeBasisInst` (`m = 2, C = (1, 1)`) at `\bc = (0, 2)` (`0 ≤ c`, `¬ InCapRange c`):
       `\psi_0(\bc + \bm{e}_0) - \psi_0(\bc) = 2 > 1 = 1 / C_0`.
     - *Repair*: Restrict `claim:basis` and the inductive basis lower bound
       `H^{\pi}_t(\bc, \bs) ≥ \sum_j \psi_j(\bc) \nu^t_j(\bs)` to `InCapRange inst c`
       (`0 ≤ c_i ≤ C_i`, consistent with reachable online capacities and `IsDPFeasible` in
       `sec:pf3`).

2. **High-variance ADP–fluid comparison (`prop:tightUB`, `sec:pf3`, `paper.tex:785, 808–830`)**:
   - **Boundary feasibility defect in `eqn:043101`–`eqn:043102` (`paper.tex:809–814`)**: The
     dual-derived backward construction defines `\hat{\theta}^{T+1} = 0` and sets
     `\hat{\theta}^t(j) - \sum_{j'} p_t(j, j') \hat{\theta}^{t+1}(j') = y^*_{j,t} / P(\bs_t > 0)`
     at all periods `t ∈ [T]`. At the last active period (`t = T`, or whenever
     `P(\bs_{t+1} > 0) = 0`), `\hat{\beta}^{t+1} = 0` causes the dual term
     `\sum_{i ∈ \mathcal{A}_j} \mu^*_i` to vanish inside
     `[r_j - \sum_{j'} p_t(j, j') \sum_{i ∈ \mathcal{A}_j} \hat{\beta}^{t+1}_i(j')]^+`, so
     `const:ADP-HV` can fail at `t = T` whenever `r_j > y^*_{j,T} / P(\bs_T > 0)`.
     - *Disproof*: `Papers.arxiv_2305_05829.hvADPLiteral_not_isADPFeasible` on `hvLiteralLPGapInst`
       (`T = 2, m = 1, n = 1, C = (1), r = (1), a = \mathrm{true}, D = \delta_2, \lambda = 1`):
       for every optimal dual `(y^*, \mu^*)` of `lp:DualUF`, the literal recursion
       `(hvADPThetaLiteral, hvADPBeta)` violates `const:ADP` at `t = T`.
   - **Intermediate bound `LP(ADP) ≤ V^{UF}` (`paper.tex:785`)**: The intermediate claim that
     `LP (7) ≤ V^{UF}` (`lp:ADP`) does not hold in general; the sharp bound is
     `LP (7) ≤ (1 + 1 / \min_i C_i) V^{UF}`.
     - *Disproof*: `Papers.arxiv_2305_05829.hvLiteralLPGap_uf_lt_adp` on `hvLiteralLPGapInst`:
       `V^{UF} = 1` whereas `\mathrm{LP(ADP)} = 2 = (1 + 1 / \min_i C_i) V^{UF}`.
   - *Repair (`HighVarianceLP.lean`, `HighVarianceAsymptotics.lean`)*: Add the boundary compensation
     `\sum_{i ∈ \mathcal{A}_j} \mu^*_i / P(\bs_t > 0)` at periods where `t + 1 ≥ T` or
     `P(\bs_{t+1} > 0) = 0` (`hvADPThetaAux`). This restores `isADPFeasible_hvADP` and yields
     `\mathrm{LP(ADP)} ≤ (1 + 1 / \min_i C_i) V^{UF}` for `m > 0` (and `≤ V^{UF}` for `m = 0`),
     which still implies Proposition 1 (`prop_tightUB`):
     `1 - \OPT / \mathrm{LP(ADP)} = O(1 / \sqrt{\min_i C_i})` as `\min_i C_i → ∞`.

3. **Assortment extension bid-price recursion and assortment optimization (`sec:Choicemodel`,
   `eqn:052202`, `eqn:050701`)**:
   - **Missing indicator `1_{j ∈ \hat{A}_t(\bs)}` in `eqn:052202` (`paper.tex:545, 1089, 1149,
     1184`)**: Equation `eqn:052202` adds `\sum_{j ∈ \hat{A}_t(\bs)} \phi_j(\hat{A}_t(\bs), \bs)
     [\dots]^+` unconditionally for every `j ∈ [n]` rather than only for `j ∈ \hat{A}_t(\bs)`,
     multiplying the stage gain by `n` when summed over `j ∈ [n]` (or by `n + 1` over
     `\{0, \dots, n\}`).
     - *Counterexample*: `Papers.arxiv_2305_05829.lem_assortlowerbound_false_literal_eqn052202` on
       `literal052202Inst` (`T = 1, m = 1, n = 2, C = (1)`): the policy collects expected reward
       `2 / 3`, whereas literal `eqn:052202` yields `\sum_{j} \nu^1_j = 2` (or `4 / 3` summed over
       non-null `j ∈ \{1, 2\}`).
   - **Restriction of `eqn:050701` (`paper.tex:549, 563, 1143`) to nonnegative-margin products**:
     Maximizing `\sum_{j ∈ A} \phi_j(A, \bs) [r_j - \tau^t_j(\bs)]^+` over all `A ∈ \mathcal{F}`
     allows `\hat{A}_t(\bs)` to contain products with `r_j < \tau^t_j(\bs)`, breaking the step
     `r_j - \tau^t_j(\bs) = [r_j - \tau^t_j(\bs)]^+` in `lem:assortlowerbound` (`paper.tex:1135`).
     - *Counterexample*: `Papers.arxiv_2305_05829.lem_assortlowerbound_and_CR_false_literal_eqn050701`
       on `literal050701Inst` (`T = 2, m = 1, n = 2, C = (1)`): literal tie-breaking picks
       `{0, 1, 2}` containing negative-margin product `2`, giving `\ALG = 2 < 101 = \sum \nu^1`
       and `(1 + L) \ALG = 4 < 101 ≤ \OPT` (`L = 1`).
   - *Repair (`AssortmentPolicy.lean`)*: Restrict `optAssortSet` to feasible assortments with
     `∀ j ∈ A, 0 ≤ r_j - \tau^t_j(\bs)` (`PosMarginAssort`, always nonempty via `{0}`) and restrict
     the stage update in `assortBidPrice` to `j ∈ \hat{A}_t(\bs)`. Under substitutability
     (`assump:assort`) and positive integer capacities, `lem:assortlowerbound`,
     `lem:assortupperbound`, and `thm:assortCR` hold in full.

### Minor Compiled Source Notation Typos (Handled Accurately in Formalization)

- `paper.tex:205, 728`: off-by-one survival rate index (`\rho_{t-1}` vs. `\rho_t` matching `p_t`).
- `paper.tex:261–262`: matrix subscript order `a_{i,j}` vs. `a_{j,i}` and `j ∈ [m]` typo for
  `j ∈ [n]`.
- `paper.tex:339, 726, 798, 809`: `j ∈ [m]` typo for customer-type range `j ∈ [n]`.
- `paper.tex:596`: `\beta^t_k(\bs')` typo for `\beta^{(t+1)*}_k(\bs')` in `eqn:100503`.
- `paper.tex:828`: missing hat on `\hat{\beta}^t_i(j)`.
- `paper.tex:882, 896–897, 902, 906, 910`: `\mathcal{A}_{j(\bs_t)}` typo inside sum over `\bs`.
- `paper.tex:947–982`: `y^\pi_t` notation typo for `x^\pi_t`.
- `paper.tex:966`: `i ∈ [n]` typo for `i ∈ [m]`.
- `paper.tex:1021, 1023, 1207, 1211, 1219–1220`: `\nu^t_j(\bs')` for `\nu^{t+1}_j(\bs')`, missing
  hat on `\hat{\beta}^{t+1}_i`, and `\nu^t_j(\bs)` for `\nu^1_j(\bs)`.
- `paper.tex:1149`: `\hat{A}_t(\bs')` typo for `\hat{A}_{t'}(\bs')`.
- `paper.tex:1155–1156`: conditional event phrasing inside expectations in `lem:assortlowerbound`.
