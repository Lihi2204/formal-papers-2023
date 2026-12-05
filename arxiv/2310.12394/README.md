# An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line

Lean 4 (`v4.36.0`) formalization of Stephen Arndt, Josh Ascher, and Kirk Pruhs, *"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"* (`arXiv:2310.12394`), proving all definitions, lemmas, main theorems (`thm:mdh-monotone` and `thm:mdh-competitive`), line posted-price mimicry, and Appendices A–B unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line*
- **Author(s)**: Stephen Arndt, Josh Ascher, Kirk Pruhs
- **Copyright**: Copyright © 2023 Stephen Arndt, Josh Ascher, Kirk Pruhs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12394 (`arXiv:2310.12394`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper designs **Modified Doubled Harmonic (MDH)**, a randomized online matching algorithm on the real line that is both **monotone** (hence mimickable by a posted-price algorithm) and **$O(\log n)$-competitive**. In contrast, classical **Doubled Harmonic (DH)** is $O(\log n)$-competitive but not monotone (Appendix B).

All declarations live in `namespace Papers.arxiv_2310_12394` and are re-exported by `Papers/arxiv_2310_12394.lean`. The formalization also gives an unconditional self-contained proof of the Gupta–Lewi potential analysis for Harmonic on pseudo-distances (`lemma:EV_ideal`), so the entire package depends only on standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2310_12394.Defs` | `ServerConfig`, `UnitSeparated`, adjacent and cumulative pseudo-distance `pseudoDist`, connected components `SameComp`, and `harmonicRightProb` |
| `Papers.arxiv_2310_12394.LineMatching` | Optimal offline line matching (`optPermCost`, `optSubsetCost`, `optPrefixCost`), Lemma `lemma:DPQ`, island decomposition (`InLeftIsland`, `InRightIsland`, `InStationaryIsland`), and matching bijection bound |
| `Papers.arxiv_2310_12394.HarmonicPotential` | `coinPMF`, `twoPointPMF`, `leftNeighbor`, `rightNeighbor`, and the Gupta–Lewi logarithmic potential `sortedPot` |
| `Papers.arxiv_2310_12394.Harmonic` | `harmonicStep`, `harmonicRun`, potential-drift inequality, and unconditional Lemma `lemma:EV_ideal` (`harmonic_expected_cost_le`) |
| `Papers.arxiv_2310_12394.Algorithm` | Geometric estimate `estimateZ`, `IsTriggerPoint`, `IsNonTriggerPoint`, Observation `obs:well_defined`, `mdhAssignPMF` (`def:mdh`), `mdhCoupledNonTriggerStep`, and `mdhRun` |
| `Papers.arxiv_2310_12394.Monotonicity` | `IsNeighborDist`, `IsMonotoneDist`, Section 3 monotonicity lemmas and `thm:mdh-monotone`, plus posted-price mimicry (`monotone_neighbor_is_posted_price_mimickable`, `mdh_is_posted_price_mimickable`) |
| `Papers.arxiv_2310_12394.CostHelpers` | 1-step Lemma `lemma:ec_invariant`, normalized expected cost (`lemma:NL_funcs`, `lemma:N_facts`), single-step `lemma:ei_crucial`, and `literal_pseudoDist_case5_counterexample` |
| `Papers.arxiv_2310_12394.Phases` | `mdhConst`, deterministic phase decomposition, geometric threshold sums, prefix marginalization, Lemma `lemma:costMi`, and `mdhPhaseCoupled` |
| `Papers.arxiv_2310_12394.CostAnalysis` | `ev_ideal_phase`, `bound_Wi`, `greedy_edge_bound`, `cor_Wi`, `bound_ei`, `induct_Wi_ei`, and Theorem `thm:mdh-competitive` (`mdh_competitive`) |
| `Papers.arxiv_2310_12394.Appendices` | Metric scaling, Appendix A.1 (`appA1_*`), Appendix A.2 (`appA2_*`), end-to-end `fullLineMDH_competitive`, Appendix B (`dh_not_monotone`), and `mdh_non_vacuity_witness` |

## Main Results

Every compiled definition, observation, lemma, corollary, theorem, and appendix result in `main.tex` is formalized in `namespace Papers.arxiv_2310_12394`:

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Pseudo-distance `pd` (`main.tex:205-213`) | `adjPseudoDist`, `pseudoDist`, `pseudoDist_of_le` |
| Doubled Harmonic & Adjustment (`def:dh`, `def:adjustment-op`, `main.tex:218-276`) | `dhCorrectiveMap`, `dhAssignStep`, `adjustmentOp` |
| Posted-price mimicry on the line (`main.tex:146-148`) | `IsStrictPostedPriceChoice`, `IsPostedPriceMimickable`, `monotone_neighbor_is_posted_price_mimickable`, `mdh_is_posted_price_mimickable` |
| Modified Doubled Harmonic (`def:mdh`, `main.tex:353-404`) | `mdhAssignPMF`, `mdhCoupledNonTriggerStep`, `mdhRun` |
| Observation `obs:well_defined` (`main.tex:406-412`) | `obs_well_defined_stationary` |
| Lemma `lemma:neighbor_monotone` (`main.tex:430-442`) | `neighbor_monotone_iff` |
| Lemma `lemma:mono_non_trigger` (`main.tex:446-452`) | `mdhNonTriggerRightProb_mono`, `mdh_mono_non_trigger` |
| Lemma `lemma:constant_trigger` (`main.tex:454-460`) | `mdhIntervalRightProb_constant_trigger`, `mdh_constant_trigger` |
| **Theorem `thm:mdh-monotone`** (`main.tex:463-468`) | `mdhAssignPMF_isNeighborDist`, `mdh_is_monotone` |
| Lemma `lemma:DPQ` (`main.tex:527-557`) | `optPermCost_del_sub_le_of_le`, `optPermCost_del_sub_le_of_ge`, `optSubsetCost_erase_sub_le_of_le`, `optSubsetCost_erase_sub_le_of_ge` |
| Lemma `lemma:ec_invariant` (`main.tex:559-583`) | `ec_invariant_step`, `mdhPhaseCoupled_support_inv` |
| Lemma `lemma:EV_ideal` (`main.tex:587-589`) | `harmonic_expected_cost_le`, `ev_ideal_phase` |
| Lemma `lemma:costMi` (`main.tex:595-605`) | `cost_Mi_le` |
| Lemma `lemma:bound_Wi` (`main.tex:607-626`) | `bound_Wi` |
| Lemma `lemma:NL_funcs` (`main.tex:636-643`) | `normPos`, `normCost`, `expected_cost_eq_normCost` |
| Lemma `lemma:N_facts` (`main.tex:646-672`) | `normCost_mono_le`, `normCost_mono_ge`, `normCost_le_two_max_left`, `normCost_le_two_max_right` |
| Lemma `lemma:ei_crucial` (`main.tex:674-702`) | `ei_crucial_case5`, `ei_crucial_step` |
| Lemma `lemma:greedy_edge` (`main.tex:706-721`) | `greedy_edge_pointwise`, `greedy_edge_bound` |
| Corollary `cor:Wi` (`main.tex:725-727`) | `cor_Wi` |
| Lemma `lemma:bound_ei` (`main.tex:731-737`) | `bound_ei` |
| Lemma `lemma:induct_Wiei` (`main.tex:743-776`) | `induct_Wi_ei` |
| **Theorem `thm:mdh-competitive`** (`main.tex:475-477,781-800`) | `mdh_competitive` (`E[|W|] ≤ 150 * mdhConst n * OPT(n)`) |
| Scaling & Appendix A.1 (`subsec:one_serv_per_loc`, `main.tex:811-836`) | `mdh_scaled_distinct_competitive`, `appA1_neighbor`, `appA1_locMonotone`, `appA1_two_alpha_competitive` |
| Appendix A.2 (`subsec:asmp_req_at_serv`, `main.tex:838-867`) | `appA2_neighbor`, `appA2_locMonotone`, `appA2_two_beta_plus_one_competitive`, `fullLineMDH_competitive` |
| Appendix B (`sec:DHNotMimickable`, `main.tex:869-899`) | `dhExS`, `dh_not_monotone` |
| Joint Non-Vacuity Witness | `mdh_non_vacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2310.12394`, three subtle points in `main.tex` were clarified and verified:

1. **Case 5(e)–(f) trigger right-assignment probabilities (`def:mdh`, `main.tex:391-392`)**:
   In `def:mdh` Case 5(e)–(f), the manuscript writes $R(s_{\rho(h)}, y_r, s_{\rho(h+1)})$ and $R(s_{\rho(h)}, y_\ell, s_{\rho(h+1)})$ when defining the right-assignment probability at a triggering request $r_t$ from its nearest non-trigger anchors $y_\ell, y_r$. In the proof of `lemma:ei_crucial` (`main.tex:687-694`), these quantities are used as the actual MDH right-assignment probabilities $p_r, p_\ell$ at $y_r, y_\ell$ (which account for islands and imaginary servers), rather than the raw pseudo-distance ratio $R_{\mathrm{pd}}(s_{\rho(h)}, y, s_{\rho(h+1)}) = \mathrm{pd}(s_{\rho(h)}, y)/(\mathrm{pd}(s_{\rho(h)}, y) + \mathrm{pd}(y, s_{\rho(h+1)}))$. Under the literal raw-ratio reading, `lemma:ei_crucial` does not hold; this is witnessed by `Papers.arxiv_2310_12394.literal_pseudoDist_case5_counterexample` on a unit-separated 10-server instance (`Z = 10000`, `y_r = 90` in a Right Island, giving expected cost `40.2 > 20`). Defining Case 5(e)–(f) with the MDH anchor right-assignment probabilities (`mdhAssignPMF`) satisfies both `thm:mdh-monotone` and `lemma:ei_crucial` verbatim.

2. **Expectation vs. maximum in `lemma:bound_ei` (`main.tex:731-737`)**:
   The derivation of `lemma:bound_ei` applies `lemma:ei_crucial` pointwise and then bounds the expectation of a three-term maximum by the maximum of the three expectations (taking $\mathbb{E}[\max(\cdot)] \le \max(\mathbb{E}[\cdot])$). To avoid commuting $\mathbb{E}$ and $\max$ while preserving every stated constant in Section 4 (`2` in `lemma:bound_ei`, `8C` and `5C` in `lemma:induct_Wiei`, and `150C` in `thm:mdh-competitive`), we pull the common nonnegative history term out of the pointwise maximum before taking expectations and bound the remaining three nonnegative random terms by their sum. Using $Z_i \le Z_{i+1}/10$ and setting `mdhConst n = (6 / 5) * harmonicBaseConst n = (24 / 5) * (1 + 3 * Real.log n)` (still $O(\log n)$), we obtain $2 C_0 Z_i + C_0 Z_{i+1} \le (6/5) C_0 Z_{i+1} = C Z_{i+1}$, recovering `bound_ei`, `induct_Wi_ei`, and `mdh_competitive` unconditionally with the paper's exact constants.

3. **Pseudo-distance inflation in Appendix B (`sec:DHNotMimickable`, `main.tex:896`)**:
   On the 4-server instance $s = (0, 4, 11, 31)$ (`dhExS`) with $r_1 = r_2 = r_3 = s_2$, the optimal cost is $11$, setting $Z = 100$. Because $Z / n^2 = 100 / 16 = 25/4 = 6.25 > 4 = s_2 - s_1$, the pseudo-distance $\mathrm{pd}(s_1, s_2)$ is inflated to $25/4$ rather than $4$, so the simulation probability for $r_2 \mapsto s_3$ is $(25/4)/(25/4 + 7) = 25/53$ (rather than $4/11$) and the subsequent imaginary move $r_3 \mapsto s_4$ has probability $(25/4)/(25/4 + 27) = 25/133$ (rather than $4/31$). Thus $\Pr[r_3 = s_2 \to s_4] \ge 625/7049 > 0$ and $\Pr[r_3 = s_2 \to s_3] \le 1 - 625/7049 < 1 = \Pr[r_3 = s_1 \to s_3]$, so the non-monotonicity conclusion holds identically (`Papers.arxiv_2310_12394.dh_not_monotone`).
