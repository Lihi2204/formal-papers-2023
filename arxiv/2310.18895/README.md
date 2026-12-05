# Optimizing Task-Specific Timeliness With Edge-Assisted Scheduling for Status Update

Lean 4 formalization of *Optimizing Task-Specific Timeliness With Edge-Assisted Scheduling for Status Update* (`arXiv:2310.18895v1`).

## Source & Attribution

- **Title**: *Optimizing Task-Specific Timeliness With Edge-Assisted Scheduling for Status Update*
- **Author(s)**: Jingzhou Sun, Lehan Wang, Zhaojun Nan, Yuxuan Sun, Sheng Zhou, Zhisheng Niu
- **Copyright**: Copyright © 2023 Jingzhou Sun, Lehan Wang, Zhaojun Nan, Yuxuan Sun, Sheng Zhou, Zhisheng Niu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.18895 (`arXiv:2310.18895v1`); arXiv cs.NI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every mathematical definition, construction, lemma, proposition, theorem, and remark across the compiled source (`1-System.tex`, `2-Bound.tex`, `3-Policy.tex`, `Appendix.tex`, and the mathematical diagrams `Figure/System.pdf`, `Figure/AoI.pdf`, and `Figure/Meaning.pdf`) is formalized inside `namespace Papers.«arxiv-2310.18895»` with `0` `sorry`s.
- **Empirical / numerical sections**: `4-Simulation.tex` and `5-Conclusion.tex` evaluate synthetic scheduling benchmarks (including simulation parameters witnessed in `exists_nondegenerate_p4ActiveFeasible`), CSRT/Faster-RCNN profiling fits, and ILSVRC17-VID object-tracking experiments, and contain no formal mathematical theorems.
- **Statement discrepancies**: Two discrepancies between literal source equations and the paper's subsequent proofs/hypotheses were identified, witnessed by explicit Lean counterexamples, and sharply repaired—namely Equation (1) in `1-System.tex:24-35` and Proposition 1 (`3-Policy.tex:183-193`) / `Appendix.tex:206,314,325`. See [Formalization Notes](#formalization-notes) for full details. In addition, `nonupdating_policy_residual_witness` (`LowerBound.lean`) witnesses why the asymptotic residual-vanishing hypothesis `R(K) / K → 0` stated in `Appendix.tex:45-48` is required for Lemma 1 and Lemma 2.

## Module Map

| Module | Lines | Summary of Contents |
| :--- | :---: | :--- |
| [`Papers/arxiv-2310.18895.lean`](Papers/arxiv_2310_18895/) | 67 | Root entry module re-exporting all nine submodules |
| [`Defs.lean`](Papers/arxiv_2310_18895/Defs.lean) | 644 | Discrete/continuous penalties, AoI reset maps (`aoiStep`, `aoiStepLiteral`), problems **P1**–**P4** (`p2SingleObj`, `p2SingleVals`), KKT priorities, virtual queue dynamics, Max-Weight index, drift constants, and `RoundRecord` API |
| [`RenewalReward.lean`](Papers/arxiv_2310_18895/RenewalReward.lean) | 350 | Sandwiched expected renewal-reward helper (`tendsto_integral_sandwiched_renewal_sum_div`) built on `TauCeti.Probability.renewalCountNat` and `TauCeti.Probability.tendsto_integral_renewalCountNat_div` |
| [`LowerBound.lean`](Papers/arxiv_2310_18895/LowerBound.lean) | 1471 | Equation (1) off-by-one witness, update-round decomposition, renewal-reward proofs of Lemma 1 and Lemma 2 (`p1SingleVals`, `p2_inf_le_p1_inf`), P3 exact optimality, P4 lower bound, and joint non-vacuity witness |
| [`ConvexKKT.lean`](Papers/arxiv_2310_18895/ConvexKKT.lean) | 1429 | Perspective-based convexity of **P4** (Lemma 3), Slater condition, Lagrange/KKT multiplier derivation (Theorem 1), interior simplification (Remark 1 / Eq. (19)), and KKT minimizer witness |
| [`MaxWeight.lean`](Papers/arxiv_2310_18895/MaxWeight.lean) | 1474 | Algorithm 1 (`maxWeightSchedule`), linear weight maximization (Theorem 2), priority monotonicity, deterministic virtual-queue bound, energy feasibility (Theorem 3), and trajectory witnesses |
| [`RandomizedPolicy.lean`](Papers/arxiv_2310_18895/RandomizedPolicy.lean) | 871 | Action polytope and convex-hull characterization of stationary randomized policies (`probAchievable_eq_lpPolicyFeasible`, Neely Lemma 4.17), LP dominance, P4-to-LP translation, and unit-delay Lyapunov drift |
| [`PowerConjugate.lean`](Papers/arxiv_2310_18895/PowerConjugate.lean) | 583 | Fenchel conjugate convexity (Lemma 4), power penalty formulas, integer-age difference bounds, strict positivity of `J*`, and Hölder inequality step |
| [`PerformanceBound.lean`](Papers/arxiv_2310_18895/PerformanceBound.lean) | 1087 | Direct one-step power-potential drift bound (`priorityUnit_power_step_sub_le`), finite-horizon telescoping bound, repaired Proposition 1 for all `0 < p` (both drift constants), limit corollary, and Remark 2 linear competitive-ratio bounds |
| [`PerformanceWitness.lean`](Papers/arxiv_2310_18895/PerformanceWitness.lean) | 451 | Counterexamples for `Appendix.tex` / `3-Policy.tex` and joint non-vacuity trajectory witness for Proposition 1 and Remark 2 |

## Source-to-Lean Correspondence

| Source Item | Location | Lean Declaration(s) in `Papers.«arxiv-2310.18895»` |
| :--- | :--- | :--- |
| AoI reset & **P1** | `1-System.tex:24-70`, `Figure/AoI.pdf` | `aoiStep`, `aoiStepLiteral`, `eq1_literal_off_by_one_counterexample`, `discreteCumPenalty`, `slotEnergy`, `RoundRecord`, `IsRoundTraj` |
| Lemma 1 | `2-Bound.tex:10-24`, `Appendix.tex:3-59` | `lemma_thm_0`, `lemma_thm_0_limsup` |
| Lemma 2 | `2-Bound.tex:41-46`, `Appendix.tex:61-84` | `p2SingleObj`, `p2SingleVals`, `p1SingleVals`, `lemma_thm_0_1`, `p2_inf_le_p1_inf`, `nonupdating_policy_residual_witness` |
| **P3** & **P4** lower bound | `2-Bound.tex:48-100` | `extCumPenalty_le_discreteCumPenalty`, `jensen_peak_age`, `p3_optimal_solution`, `p4_lower_bound`, `exists_nondegenerate_p4_lower_bound_witness` |
| Lemma 3 | `2-Bound.tex:103-108`, `Appendix.tex:88-136` | `convexOn_extCumPenalty`, `p4_single_term_convexOn`, `lemma_thm_1_convex_p4Obj`, `p4_hasSlaterCondition` |
| Theorem 1 (Eq. (14)) | `2-Bound.tex:139-161`, `Appendix.tex:138-175` | `priorityLocal`, `priorityEdge`, `theorem_thm_lagrange`, `exists_nondegenerate_p4_kkt_minimizer` |
| Remark 1 and Eq. (19) | `2-Bound.tex:171-178` | `not_pos_gamma_and_pos_nu`, `remark_kkt_interior` |
| Algorithm 1 | `3-Policy.tex:42-84` | `eligibleLocal`, `eligibleEdge`, `maxWeightIndex`, `maxWeightSchedule`, `maxWeightSchedule_binary`, `maxWeightSchedule_channel_bound` |
| Theorem 2 | `3-Policy.tex:92-104`, `Appendix.tex:177-187` | `linearWeightSum`, `theorem_thm_MW`, `theorem_thm_MW_univ`, `exists_nondegenerate_maxWeightSchedule_split` |
| Theorem 3 | `3-Policy.tex:109-177` | `virtualQueueNext`, `virtualQueue_bounded_under_maxWeight`, `virtualQueue_bounded_under_maxWeight_priority`, `theorem_thm_4_samplePath`, `theorem_thm_4_expectation`, `exists_nondegenerate_maxWeight_trajectory` |
| Randomized policy & drift | `Appendix.tex:194-303` | `actionSet`, `lpPolicyFeasible`, `probAchievable_eq_lpPolicyFeasible`, `exists_finite_distribution_achieving`, `theorem_thm_MW_ge_lpFeasible`, `p4ActiveFeasible_to_lpPolicyFeasible`, `unitDelay_age_drift_step`, `combined_drift_maxWeight_unitDelay` |
| Lemma 4 | `Appendix.tex:348-357` | `lemma_1_convexOn_conjugate_univ`, `lemma_1_convexOn_conjugate`, `powerConjugate`, `convexOn_powerConjugate` |
| Proposition 1 | `3-Policy.tex:183-196`, `Appendix.tex:305-394` | `priorityUnit_power_step_sub_le`, `combined_drift_maxWeight_unitDelay_power`, `finite_horizon_prop2_of_feasible`, `proposition_prop_2_of_feasible`, `proposition_prop_2`, `proposition_prop_2_paperB`, `proposition_prop_2_limit_cor`, `appendix_drift_literal_counterexample`, `appendix_diff_literal_counterexample`, `prop2_literal_counterexample`, `exists_nondegenerate_prop2_witness` |
| Remark 2 | `3-Policy.tex:197-207` | `remark_linear_performance_ratio`, `remark_linear_performance_ratio_paperB` |

## Upstream Dependencies

In addition to `Mathlib` and `TauCeti` (notably `TauCeti.Probability.Renewal.ElementaryTheorem` for `TauCeti.Probability.renewalCountNat` and `TauCeti.Probability.tendsto_integral_renewalCountNat_div` in Lemma 1 and Lemma 2), the formalization imports two existing shared modules from `PaperLib`:

- `PaperLib.Analysis.Convex.PerspectiveRecession` (`TauCeti.realPerspective`, `TauCeti.convexOn_realPerspective`) for the perspective transform proof of Lemma 3.
- `PaperLib.Optimization.Convex.FenchelRockafellar` (`TauCeti.IsKKTPairOn`, `TauCeti.HasSlaterCondition`, `TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn`) for Slater regularity and KKT multiplier existence in Theorem 1.

## Formalization Notes

This section records statement discrepancies found while formalizing Jingzhou Sun, Lehan Wang, Zhaojun Nan, Yuxuan Sun, Sheng Zhou, and Zhisheng Niu, *Optimizing Task-Specific Timeliness With Edge-Assisted Scheduling for Status Update* (`arXiv:2310.18895v1`), together with explicit Lean 4 counterexamples and sharp repaired formulations proved under standard Lean axioms.

---

### 1. Equation (1) AoI Reset Off-by-One Discrepancy (`1-System.tex:24-35`)

### Source statement
- `1-System.tex:24` defines the in-progress latency counter as `1`-indexed: during any slot `k` with `u_{l,n}(k) + u_{t,n}(k) + u_{e,n}(k) = 1`, `d_n(k) = d_n(k-1) + 1`, and `d_n(k) = 0` otherwise. Thus a `D`-slot update finishes at slot `k - 1` with `d_n(k - 1) = D`.
- `1-System.tex:28-34` (Equation (1)) then updates AoI upon completion at slot `k - 1` to `h_n(k) = d_n(k - 1) + 1 = D + 1`.

### Discrepancy and reconciliation
- By contrast, `Figure/AoI.pdf` (`1-System.tex:41`) shows an update interval of length `6` resetting at the start of the next round to `h_2^- = 6 = D`, and all subsequent derivations (Lemma 1 in `2-Bound.tex:16-17`, **P2** in `2-Bound.tex:36-37`, and `Appendix.tex:27-32`) use `h_c^- = D` (so `F(h_c^- - 1) = F(D - 1)` and round duration `h_c^+ - h_c^- + 1`).
- In unit delay (`D = 1`) with linear penalty `f(x) = x`, iterating Equation (1) literally (`aoiStepLiteral`) yields constant AoI `h(k) = 2` and average penalty `2`, whereas `(F(D) - F(D - 1)) / 1` gives `(F(1) - F(0)) / 1 = 1` (and `(F(2) - F(0)) / 1 = 3 ≠ 2`).
- **Counterexample witness**: `Papers.«arxiv-2310.18895».eq1_literal_off_by_one_counterexample` (`LowerBound.lean`).
- **Repair formalized**: `aoiStep` (`Defs.lean`) implements the consistent reset `h_n(k) = D` depicted in `Figure/AoI.pdf` and used throughout `2-Bound.tex`, `3-Policy.tex`, and `Appendix.tex`.

---

### 2. Proposition 1 (`3-Policy.tex:183-193`) and `Appendix.tex:206,314,325`

Three distinct issues affect the literal statement and appendix proof of Proposition 1 (`3-Policy.tex:183-193`) for unit-delay power penalties `f_n(x) = α_n x^p` (`D_{l,n} = D_{t,n} = 1`, `D_{e,n} = 0`):

### 2a. Missing energy budget condition `E_bar_n ≤ min(E_{l,n}, E_{t,n})` (`3-Policy.tex:183-193`)
- **Discrepancy**: In `Appendix.tex:274-275`, energy fractions `(ρ_l, ρ_t)` from **P4** are converted into slot scheduling probabilities via `p_{l,n} = ρ_{l,n} E_bar_n / E_{l,n}` and `p_{t,n} = ρ_{t,n} E_bar_n / E_{t,n}`. When `E_bar_n > min(E_{l,n}, E_{t,n})`, these probabilities can violate `p_{l,n} + p_{t,n} ≤ 1` and therefore fail to lie in the achievable action hull `probAchievable` (`lpPolicyFeasible`). In fact, for a single device (`Fin 1`, `M = 1`), `α = 1`, `p = 1`, `E_l = E_t = 1`, `E_bar = 10`, and `V = 1/1000`, the `maxWeightSchedule` trajectory yields `J_MW = 1`, `J* = 1/20`, and `B_paper = 81/2000`, violating the literal inequality: `(J_MW / 2)^2 = 1/4 > 2081/40000 = J* (B_paper + J_MW)`.
- **Counterexample witness**: `Papers.«arxiv-2310.18895».prop2_literal_counterexample` (`PerformanceWitness.lean`).
- **Repair formalized**: `E_bar n ≤ min (E_l n) (E_t n)` is included as an explicit hypothesis in `p4ActiveFeasible_to_lpPolicyFeasible` (`RandomizedPolicy.lean`) and in `proposition_prop_2`, `proposition_prop_2_paperB`, and `proposition_prop_2_limit_cor` (`PerformanceBound.lean`).

### 2b. Quadratic virtual-queue drift constant `B` on idle slots (`Appendix.tex:206`, `3-Policy.tex:191`)
- **Discrepancy**: `Appendix.tex:206` bounds `(1/2) ∑_n (E_n(k) - E_bar_n)^2` above by `(1/2) ∑_n (max(E_{l,n}, E_{t,n}) - E_bar_n)^2`, giving `B_paper = driftConstantPaper`. Whenever `E_bar_n > (1/2) max(E_{l,n}, E_{t,n})`, an idle slot `E_n(k) = 0` contributes `E_bar_n^2 > (max(E_{l,n}, E_{t,n}) - E_bar_n)^2`.
- **Counterexample witness**: `Papers.«arxiv-2310.18895».appendix_drift_literal_counterexample` (`PerformanceWitness.lean`, with `E_l = E_t = 1`, `E_bar = 99/100`, `V = 100`).
- **Repair formalized**: `driftConstant V E_l E_t E_bar = (V / 2) ∑_n max(E_bar_n^2, (max(E_{l,n}, E_{t,n}) - E_bar_n)^2)` holds unconditionally for all `E_bar_n ≥ 0` (`slotEnergy_sub_sq_le` in `Defs.lean`) and agrees identically with `driftConstantPaper` whenever `E_bar_n ≤ (1/2) max(E_{l,n}, E_{t,n})` (`driftConstant_eq_paper`, `proposition_prop_2_paperB`, `remark_linear_performance_ratio_paperB`).

### 2c. Intermediate proof step on `0 < p < 1` and zero-denominator peak age (`Appendix.tex:314,325`)
- **Discrepancy (proof step only)**: `Appendix.tex:314` writes `𝔼[ĥ_n - 1]` in the denominator (which vanishes at unit peak age `ĥ_n = 1`), and `Appendix.tex:325` bounds the time-averaged loose relaxation `h_n(k) (f_n(h_n(k)) - f_n(h_n(k) - 1))` by `p J_n^{π_MW}` for all `p > 0`. For `0 < p < 1` (e.g., `p = 1/4`, `α = 1`, `h = 1`), the slot value is `1 * (1^{1/4} - 0^{1/4}) = 1 > 1/4 = p * 1^{1/4}`, and `𝔼[ĥ_n - 1]` vanishes when `ĥ_n = 1`.
- **Counterexample witness to the intermediate step**: `Papers.«arxiv-2310.18895».appendix_diff_literal_counterexample` (`PerformanceWitness.lean`).
- **Proof repair (full Proposition 1 for all `0 < p`)**: Proposition 1's stated inequality `(J_MW / (p + 1)) ^ (p + 1) ≤ J* (B / p + J_MW) ^ p` remains valid for **all** `p > 0` (including `0 < p < 1`) under the energy hypotheses in 2a–2b. Avoiding both the loose relaxation `Appendix.tex:236,325` and renewal-denominator division, `priorityUnit_power_step_sub_le` (`PerformanceBound.lean`) bounds the exact age-potential increment directly via Bernoulli's inequality: `W_n(h) - W_n(h - 1) = (α_n p / (p + 1))(h^(p+1) - (h - 1)^(p+1)) ≤ p f_n(h)` for all `p > 0` and `h ≥ 1`. Combined with finite-horizon telescoping (`combined_drift_maxWeight_unitDelay_power`, `finite_horizon_prop2_of_feasible`), this proves the unweakened Proposition 1 bound for all `0 < p` in `proposition_prop_2`, `proposition_prop_2_paperB`, and `proposition_prop_2_limit_cor`.
