# Safe Control Design through Risk-Tunable Control Barrier Functions (`arXiv:2309.10251v1`)

Lean 4 formalization of Vipul K. Sharma and S. Sivaranjani, *Safe Control Design through
Risk-Tunable Control Barrier Functions* (`arXiv:2309.10251v1`).

> **Important notice (Refuted Key Result):** The literal statement of **Theorem III.8**
> (`Draft-Safe-RL-Scenario.tex:491–498`) is false as stated under all
> standing and local hypotheses of the paper (missing the lower bound `1 - m / M ≤ η ≤ 1` on the
> CBF decay parameter `η` and missing strict convexity / uniqueness for the objective `C`). We
> commit verified disproof theorems under standard Lean axioms together with a standing-hypothesis
> non-vacuity witness and a proved repaired solvability theorem; see
> [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Safe Control Design through Risk-Tunable Control Barrier Functions*
- **Author(s)**: Vipul K. Sharma, S. Sivaranjani
- **Copyright**: Copyright © 2023 Vipul K. Sharma, S. Sivaranjani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10251 (`arXiv:2309.10251v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem III.8 (`Draft-Safe-RL-Scenario.tex:491–498`, `arXiv:2309.10251v1`)**:
  disproved under all standing and local hypotheses by
  `Papers.arxiv_2309_10251.thm_solvability_disproof` (with standing-hypothesis non-vacuity
  witness `Papers.arxiv_2309_10251.thm_solvability_standing_nonvacuous`), constructing a genuine
  `EuclideanSpace ℝ (Fin 2)` control-affine system satisfying forward completeness
  (Assumption II.1), smooth affine CBF, compact convex actuator box, strictly convex cost
  `C(u) = ‖u‖²`, Assumption III.1 (`IsConvexControlDesign`), both literal Assumption III.7
  (`HasBoundedCbf`) and uniform bounds (`HasUniformBoundedCbf` with `m = 1, M = 4`),
  `η = 1/4 ∈ (0, 1]`, `ε = β = 1/2`, and `N = 40` exceeding both the literal and repaired
  sample-complexity bounds, yet `RCP^t_N` has empty feasible set and no optimal solution. A
  companion disproof `Papers.arxiv_2309_10251.thm_solvability_nonuniqueness_disproof` shows that
  even when `1 - m / M ≤ η ≤ 1`, `HasUniformBoundedCbf`, and all standing/local hypotheses hold, a
  convex (non-strictly convex) cost `C = 0` on a compact convex box admits distinct optimal
  solutions `u₁ ≠ u₂`.

Conversely, `Papers.arxiv_2309_10251.HasBoundedCbf.hasUniformBoundedCbf_of_isForwardComplete`
shows that under standing Assumption II.1 (`IsForwardComplete`) and nonempty disturbance support
`D`, literal Assumption III.7 (`HasBoundedCbf`) provably implies `HasUniformBoundedCbf`. A repaired
solvability and uniqueness theorem is proved as
`Papers.arxiv_2309_10251.thm_solvability_repaired` and
`Papers.arxiv_2309_10251.thm_solvability_repaired_euclidean` under uniform CBF bounds
(`HasUniformBoundedCbf`), `1 - m / M ≤ η ≤ 1`, strict convexity of `C`, and the repaired
Calafiore–Campi sample-complexity bound. See [Formalization Notes](#formalization-notes) for full details of this
refutation and all repairable discrepancies in Remark II.5 (Example E2), Theorem III.6, Eq. (10),
Proposition IV.1, and Table I.

Downstream results not formalized (depend on refuted Theorem III.8):
none — the paper contains no subsequent numbered theorems, propositions, lemmas, or corollaries
that depend logically on the refuted literal statement (Section IV's quadrotor simulation setup
invokes Theorem III.8 informally for sample extraction, while Proposition IV.1 and Table I are
independently formalized).

## Module Map

| Module | Paper Coverage |
| --- | --- |
| `Papers/arxiv_2309_10251.lean` | Root re-export of all six submodules. |
| `Papers/arxiv_2309_10251/ControlBarrier.lean` | Section II: control-affine discrete dynamics (Eq. (1)), Assumption II.1 (`IsForwardComplete`), safe set (Eq. (2)), Theorem II.3, Theorem II.4, Remark II.5 Examples E1 & E2 (missing-parentheses counterexample, repaired formula, concavity / non-convexity), and Section II.D robust / chance-constrained control definitions (`RCP^t`, `CCP^t(ε)`, Definitions II.6–II.8). |
| `Papers/arxiv_2309_10251/ScenarioDesign.lean` | Section III: Assumption III.1, Remark III.2 on non-convexity of `CCP^t(ε)`, Definition III.3 scenario program `RCP^t_N` (Eq. (7)), convexity and compactness of the scenario feasible set, Proposition III.4, and literal/repaired sample-complexity bounds (Eq. (8)). |
| `Papers/arxiv_2309_10251/SampleComplexityDiscrepancies.lean` | Four genuine-carrier counterexamples for discrepancies in literal Theorem III.6: sample-bound `ln(1/β)` typo, non-uniqueness without strict convexity, unconditional vs. conditional probability phrasing, and `ε`-safe optimality (Definition II.8) vs. `ε`-level feasibility. |
| `Papers/arxiv_2309_10251/CalafioreCampi.lean` | Self-contained proof of the repaired finite-sample scenario theorem (Theorem III.6) via Radon's theorem (`card_supportSet_le_finrank`), greedy support-constraint compression, Carathéodory joint measurability, product-measure conditioning, and the binomial tail inequality. |
| `Papers/arxiv_2309_10251/Solvability.lean` | Assumption III.7, uniform CBF bound predicate (`HasUniformBoundedCbf`), positive implication `HasBoundedCbf.hasUniformBoundedCbf_of_isForwardComplete`, repaired solvability theorem (`thm_solvability_repaired`, `thm_solvability_repaired_euclidean`), standing non-vacuity witness (`thm_solvability_standing_nonvacuous`), and disproofs of literal Theorem III.8 (`thm_solvability_disproof`, `thm_solvability_nonuniqueness_disproof`). |
| `Papers/arxiv_2309_10251/QuadrotorCaseStudy.lean` | Section IV: `SO(3)` rotation matrix (Eq. (9)), repaired vs. literal quadrotor dynamics (Eq. (10)), small-angle attitude inversion (Eq. (11)), super-ellipsoidal CBF (Eq. (12)), Proposition IV.1 sign counterexample, `HasDerivAt` second-derivative proof, repaired equivalence and convexity, `(RCP^t_N)_q` objective convexity (Eq. (14)), and exact verification of Table I sample counts. |

## Scope

- **Compiled source**: Formalized against `Draft-Safe-RL-Scenario.tex`
  (`arXiv:2309.10251v1`). Empirical simulation trajectories (Fig. 1) and commented-out draft passages
  in the TeX source are outside the mathematical theorems formalized here.

## Formalization Notes

This document records verified mathematical discrepancies found while formalizing Vipul K. Sharma
and S. Sivaranjani, *Safe Control Design through Risk-Tunable Control Barrier Functions*
(`arXiv:2309.10251v1`, compiled source `Draft-Safe-RL-Scenario.tex`). All counterexamples,
disproofs, and repairs below are verified in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Theorem III.8 (`Draft-Safe-RL-Scenario.tex:491–498`) — Refuted as Stated

**Paper statement (`Draft-Safe-RL-Scenario.tex:491–498`, `arXiv:2309.10251v1`):**
Under Assumptions III.1 and III.7, for any
`ε, β ∈ (0, 1)` and `N` satisfying the sample-complexity inequality, the paper claims that
`RCP^t_N` is always solvable for any `N` samples, has a unique solution `u_t^*`, and renders the
system `ε`-safe.

**Verified discrepancies:**

1. **Missing lower bound `1 - m / M ≤ η ≤ 1` on the CBF decay rate `η`:**
   The standing hypothesis on `η` is `η ∈ (0, 1]`. In the Appendix proof
   (`Draft-Safe-RL-Scenario.tex:1003`), the authors observe that `η` must be chosen so that
   `1 ≥ η ≥ 1 - m / M` to ensure `L(x_t, u_t, d_t) ≤ 0`, but this constraint is omitted from
   Theorem III.8's hypotheses. Whenever `0 < η < 1 - m / M`, the scenario feasible set can be empty
   even under all standing hypotheses (including forward completeness, Assumption II.1), uniform
   CBF bounds, strict convexity of `C`, and `N` exceeding both the literal and repaired
   sample-complexity bounds.
   - **Disproof**: `Papers.arxiv_2309_10251.thm_solvability_disproof`
     (`Papers/arxiv_2309_10251/Solvability.lean`).
   - **Standing-hypothesis non-vacuity witness**:
     `Papers.arxiv_2309_10251.thm_solvability_standing_nonvacuous`
     (`Papers/arxiv_2309_10251/Solvability.lean`).

2. **Uniqueness of `u_t^*` does not follow from convexity of `C` alone:**
   Assumption III.1 requires `C` to be convex (not strictly convex). Even when
   `η = 1 ∈ [1 - m / M, 1]`, uniform CBF bounds hold, and all standing and local hypotheses of
   Theorem III.8 hold (including forward completeness, compact convex box `U`, probability measure
   `P`, and `N` exceeding both sample-complexity bounds), a constant convex cost `C = 0` admits
   distinct optimal solutions `u₁ ≠ u₂`.
   - **Disproof**: `Papers.arxiv_2309_10251.thm_solvability_nonuniqueness_disproof`
     (`Papers/arxiv_2309_10251/Solvability.lean`).

**Note on Assumption III.7:**
Under standing Assumption II.1 (`IsForwardComplete`) and nonempty disturbance support `D`, literal
Assumption III.7 (`HasBoundedCbf`) provably implies the disturbance-uniform bound predicate
`HasUniformBoundedCbf` (verified in
`Papers.arxiv_2309_10251.HasBoundedCbf.hasUniformBoundedCbf_of_isForwardComplete`).

**Repaired statement:**
Assuming uniform CBF bounds (`HasUniformBoundedCbf`), `η ∈ [1 - m / M, 1]`, compactness of `U`,
continuity and strict convexity of `C` on `U`, measurability of `d ↦ L(u, d)`, and the repaired
Calafiore–Campi sample-complexity bound, `RCP^t_N` admits a unique optimal solution for every
sample tuple `ω` in `D^N`, and with product probability at least `1 - β` that unique minimizer has
violation probability `< ε`.
- **Verified repairs**: `Papers.arxiv_2309_10251.thm_solvability_repaired` and
  `Papers.arxiv_2309_10251.thm_solvability_repaired_euclidean`
  (`Papers/arxiv_2309_10251/Solvability.lean`).

---

### 2. Theorem III.6 (`Draft-Safe-RL-Scenario.tex:457–471`) — Repairable Discrepancies

**Paper statement (`Draft-Safe-RL-Scenario.tex:457–471`, `arXiv:2309.10251v1`):**
Theorem III.6 adapts Calafiore and Campi (2006) to `RCP^t_N` with the printed sample bound
`N ≥ (2 / ε) ln(1 / β) + 2 m + (2 m / ε) ln(1 / β)` (Eq. (8), line 462).

**Verified discrepancies:**

1. **Sample-complexity formula typo (`Draft-Safe-RL-Scenario.tex:461–463`):**
   The third term is printed as `(2 m / ε) ln(1 / β)` instead of Calafiore and Campi's
   `(2 m / ε) ln(2 / ε)`. When `β` is larger than `ε / 2` (for instance `m = 2, ε = 1/1000,
   β = 99/100, N = 65`), the literal formula yields a strictly smaller threshold that fails to
   guarantee the `1 - β` violation bound even on a compact convex box with strictly convex
   `C(u) = ‖u‖²` and unique minimizers.
   - **Counterexample**: `Papers.arxiv_2309_10251.thm_num_sample_bound_typo_counterexample`
     (`Papers/arxiv_2309_10251/SampleComplexityDiscrepancies.lean`).
   - **Consistency with Table I (`Draft-Safe-RL-Scenario.tex:787–801`)**: Table I's four numerical
     sample counts (`216, 484, 3045, 39618` for `m = 2, β = 0.01` and
     `ε ∈ {0.1, 0.05, 0.01, 0.001}`) match the repaired Calafiore–Campi formula
     `⌈(2 / ε) ln(1 / β) + 2 m + (2 m / ε) ln(2 / ε)⌉` exactly and disagree with the literal
     printed formula; verified in `Papers.arxiv_2309_10251.table_sample_complexity_eps_01`,
     `table_sample_complexity_eps_005`, `table_sample_complexity_eps_001`,
     `table_sample_complexity_eps_0001`, and
     `Papers.arxiv_2309_10251.table_sample_complexity_literal_discrepancy`
     (`Papers/arxiv_2309_10251/QuadrotorCaseStudy.lean`).

2. **Missing uniqueness / tie-breaking hypothesis:**
   Without strict convexity (or a deterministic tie-break rule), `RCP^t_N` can have multiple optimal
   solutions for a fixed sample tuple, some with violation probability `≥ ε` and some `< ε`.
   - **Counterexample**: `Papers.arxiv_2309_10251.thm_num_sample_nonuniqueness_counterexample`
     (`Papers/arxiv_2309_10251/SampleComplexityDiscrepancies.lean`).

3. **Unconditional vs. conditional probability phrasing (`Draft-Safe-RL-Scenario.tex:465`):**
   The scenario theorem bounds the unconditional probability of the joint event
   `{ω | RCP^t_N(ω) is feasible ∧ V(u^*(ω)) ≥ ε}` by `β` (equivalently,
   `P^N({ω | infeasible or V(u^*(ω)) < ε}) ≥ 1 - β`), rather than the conditional probability given
   feasibility. When feasibility occurs with small probability, the conditional failure probability
   can exceed `β`.
   - **Counterexample**: `Papers.arxiv_2309_10251.thm_num_sample_conditional_prob_counterexample`
     (`Papers/arxiv_2309_10251/SampleComplexityDiscrepancies.lean`).

4. **Definition II.8 (`ε`-safe optimality) vs. `ε`-level feasibility (`Draft-Safe-RL-Scenario.tex:469–470`):**
   Definition II.8 defines an `ε`-safe control as an *optimal
   solution* of `CCP^t(ε)`, whereas the scenario optimizer `u_t^*` is only guaranteed to be
   `ε`-level *feasible* (`V(u_t^*) < ε`) with probability `≥ 1 - β` and need not attain the minimum
   cost of `CCP^t(ε)`.
   - **Counterexample**: `Papers.arxiv_2309_10251.thm_num_sample_eps_safe_counterexample`
     (`Papers/arxiv_2309_10251/SampleComplexityDiscrepancies.lean`).

**Repaired theorem:**
Proved from first principles under standard Lean axioms in
`Papers.arxiv_2309_10251.thm_num_sample_repaired`,
`Papers.arxiv_2309_10251.thm_num_sample_good_event_repaired`,
`Papers.arxiv_2309_10251.thm_num_sample_repaired_of_feasible`,
`Papers.arxiv_2309_10251.thm_num_sample_repaired_euclidean`, and
`Papers.arxiv_2309_10251.thm_num_sample_repaired_of_feasible_euclidean`
(`Papers/arxiv_2309_10251/CalafioreCampi.lean`).

---

### 3. Remark II.5, Example E2 (`Draft-Safe-RL-Scenario.tex:249–251`) — Missing Parentheses

**Paper statement (`Draft-Safe-RL-Scenario.tex:244, 249–251`, `arXiv:2309.10251v1`):**
For `h̄(x_t) = ‖x_t - x^{obs}_t‖_2^2 - r_s`, the printed CBF loss writes
`L(x_t, u_t, d_t) = -[‖f(x_t) + g(x_t) u_t - x^o_t - d_t‖_2^2 - r_s] + (1 - η) ‖x_t - x^o_t - d_t‖_2^2 - r_s`,
omitting parentheses around `(‖x_t - x^o_t - d_t‖_2^2 - r_s)` in the second term. Consequently, the
literal expression differs from `-h̄(x_{t+1}) + (1 - η) h̄(x_t)` by `-η r_s`.

- **Counterexample**: `Papers.arxiv_2309_10251.rem_cbf_uncertainty_e2_literal_counterexample`
  and exact discrepancy identity `Papers.arxiv_2309_10251.rem_cbf_uncertainty_e2_literal_sub_repaired`
  (`Papers/arxiv_2309_10251/ControlBarrier.lean`).
- **Repaired identity & non-convexity proof**:
  `Papers.arxiv_2309_10251.rem_cbf_uncertainty_e2_repaired_eq`,
  `Papers.arxiv_2309_10251.concaveOn_obstacleCbfLoss`, and
  `Papers.arxiv_2309_10251.not_convexOn_obstacleCbfLoss_of_ne_zero`
  (`Papers/arxiv_2309_10251/ControlBarrier.lean`).

---

### 4. Quadrotor Translational Dynamics (Eq. (10), `Draft-Safe-RL-Scenario.tex:538–553`) — Block-Matrix Typo

**Paper statement (`Draft-Safe-RL-Scenario.tex:538–553`, `arXiv:2309.10251v1`):**
Equation (10) prints `x = [ṙ; r̈]^T` and `B = [0_{3×3}; 1_{3×3}]`
(all-ones lower block) instead of the double-integrator state `x = [r; ṙ]^T` with
`B = [0_{3×3}; I_{3×3}]` (identity lower block). With the literal all-ones block, each
acceleration component receives the sum `u_x + u_y + u_z` rather than the individual component `u_i`.

- **Counterexample**: `Papers.arxiv_2309_10251.quadDynamics_literal_errata` and
  `Papers.arxiv_2309_10251.quadDynamicsBLiteral_mulVec`
  (`Papers/arxiv_2309_10251/QuadrotorCaseStudy.lean`).
- **Repaired dynamics identity**: `Papers.arxiv_2309_10251.quadDynamics_repaired_eq`
  (`Papers/arxiv_2309_10251/QuadrotorCaseStudy.lean`).

---

### 5. Proposition IV.1 (`Draft-Safe-RL-Scenario.tex:705–729`) — Sign Error in `Q`

**Paper statement (`Draft-Safe-RL-Scenario.tex:701–716`, `arXiv:2309.10251v1`):**
Rewriting the ECBF condition `ḧ + K_1 h̄ + K_2 ḣ ≥ 0` (Eq. (13),
line 702) as `L(x, u, d) := -P u - Q ≤ 0`, Proposition IV.1 prints
`Q = K_2 P ṙ - K_1 h̄(r) + ṙ^T diag(...) ṙ` with `-K_1 h̄(r)`
instead of `+K_1 h̄(r)`. Because `ḧ + K_1 h̄ + K_2 ḣ = P u + Q̃`
with `+K_1 h̄(r)`, the literal formula disagrees with Eq. (13) whenever `K_1 h̄(r) ≠ 0`.

- **Counterexample**: `Papers.arxiv_2309_10251.prop_ecbf_literal_counterexample`
  (`Papers/arxiv_2309_10251/QuadrotorCaseStudy.lean`).
- **Repaired derivation, equivalence & convexity**:
  `Papers.arxiv_2309_10251.hasDerivAt_quadSuperEllipsoidCbf`,
  `Papers.arxiv_2309_10251.hasDerivAt_deriv_quadSuperEllipsoidCbf`,
  `Papers.arxiv_2309_10251.prop_ecbf_repaired_iff`, and
  `Papers.arxiv_2309_10251.convexOn_quadEcbfLossRepaired`
  (`Papers/arxiv_2309_10251/QuadrotorCaseStudy.lean`).
