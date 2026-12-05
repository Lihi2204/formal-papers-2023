# Sandi: A System for Accountability and Applications in Direct Communication (Extended Abstract)

Lean 4 (`v4.36.0`) formalization of the mathematical scoring mechanism, sender optimality theory,
basic cryptographic protocol reductions, and differentially private score updates from
`arXiv:2311.04861`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sandi: A System for Accountability and Applications in Direct Communication (Extended Abstract)*
- **Author(s)**: F. Betül Durak, Kim Laine, Simon Langowski, Radames Cruz Moreno, Robert Sim, Shrey Jain
- **Copyright**: Copyright © 2023 F. Betül Durak, Kim Laine, Simon Langowski, Radames Cruz Moreno, Robert Sim, Shrey Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.04861 (`arXiv:2311.04861`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

`arXiv:2311.04861` is an extended abstract introducing **Sandi**, an accountability-based
reputation system for one-to-one communication. Its formal mathematical content comprises:

1. **Score Update Mechanism (Section 4, Eq. (1); Section 1.3; Section 5.3):** the three-branch
   score update function $\mathsf{upd}_{\mathsf{k},\mathsf{b}}^{\mathsf{M}}(\mathsf{sc}, \mathsf{x})$,
   its abstract structural properties (monotonicity in score, antitonicity in reports, upper-bound
   invariance, tolerance fixed point, shift dominance, report-score conservation), automatic
   finite-epoch recovery, parameter monotonicity in $\mathsf{M}, \mathsf{b}, \mathsf{k}$, and
   sharpness of $\mathsf{b} \le 1$.
2. **Sender Optimality (Section 4, Theorem 1 (informal); Section 1.3):** the stochastic
   within-epoch sequential sending game with reward probability $\mathsf{q}(\mathsf{m}, \mathsf{y})$,
   reward $\mathsf{Reward}(\mathsf{m})$, and report probability $\mathsf{p}(\mathsf{m}, \mathsf{y})$,
   geometric expected reward per report
   $\frac{\mathsf{q}(\mathsf{m}, \mathsf{y})}{\mathsf{p}(\mathsf{m}, \mathsf{y})} \mathsf{Reward}(\mathsf{m})$,
   and multi-epoch optimality of greedy-ratio threshold-$\le \mathsf{k}$ strategies.
3. **Basic Cryptographic Protocol, Communication Privacy & Unlinkability (Sections 2–3):** the
   endorsement-tag and reporting protocol built on canonical `CslibFrontier` primitives
   (`Cslib.Crypto.Commitment.Scheme`, `Cslib.Crypto.Cipher`, `Cslib.Crypto.Signature.Scheme`),
   end-to-end correctness, exact reduction of Communication Privacy to commitment hiding, exact
   reduction of two-tag Unlinkability to two-ciphertext symmetric CPA security, and the honest
   sender report bound.
4. **Differentially Private Score Updates (Sections 2 & 4):** noisy score updates
   $\mathsf{sc} \gets \mathsf{upd}_{\mathsf{k},\mathsf{b}}^{\mathsf{M}}(\mathsf{sc}, \mathsf{x} + \mathsf{N})$
   formalized on `Cslib.Privacy.DifferentiallyPrivate`, `discreteLaplace`, `twoSidedGeometric`,
   `Sensitivity`, and `HammingAdjacent`, including receiver-level, group-privacy, and coarsened
   reputation post-processing guarantees.

As stated in the extended abstract (`main.tex:285, 298, 348-356, 404`), cryptographic extensions
achieving full Score Integrity and sender-side Report Privacy, as well as the DP-adjusted
optimality analysis, are deferred by the authors to the full paper; Section 5.5 (`main.tex:479-485`)
reports empirical Rust prototype benchmarks outside formal proof scope.

## Modules

- [Papers/arxiv_2311_04861.lean](Papers/arxiv_2311_04861/) — public umbrella re-exporting all modules.
- [ScoreUpdate.lean](Papers/arxiv_2311_04861/ScoreUpdate.lean) — `sandiUpd` (`eq:our_upd`), `IsAdmissibleScoreUpdate`,
  monotonicity, shift dominance, report conservation, automatic recovery, and `b ≤ 1` sharpness.
- [Optimality.lean](Papers/arxiv_2311_04861/Optimality.lean) — `SenderEnv`, stochastic `EpochStrat`/`GameStrat`,
  geometric `tsum` expectations, truncation convergence, three formulations of Theorem 1
  (`th:optimality_informal`), boundary necessity results, and a non-degenerate `Fin 2`/`Fin 4`
  witness.
- [Protocol.lean](Papers/arxiv_2311_04861/Protocol.lean) — `SandiProtocol`, correctness, Communication Privacy and
  Unlinkability reductions, honest report bound, basic-sketch Score Integrity limitation, and a
  non-degenerate `ZMod 4` witness.
- [DifferentialPrivacy.lean](Papers/arxiv_2311_04861/DifferentialPrivacy.lean) — `dpScoreUpdate`, `dpProfileScoreUpdate`,
  `dpReputationUpdate`, sensitivity `1` under `ReportCountAdj` and `HammingAdjacent`, pure
  `(ε, 0)`-differential privacy, group privacy, and a non-degenerate `Fin 5` witness.

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2311_04861` |
| :--- | :--- |
| Eq. (1) `eq:our_upd` (`main.tex:378-391`) | `SandiScoreParams`, `sandiUpd`, `sandiUpd_of_ge`, `sandiUpd_of_lt_of_nonneg`, `sandiUpd_of_lt_of_neg` |
| Natural score-function properties (`main.tex:394-395`) | `IsAdmissibleScoreUpdate`, `sandiUpd_isAdmissible`, `sandiUpd_mono_score`, `sandiUpd_anti_reports`, `sandiUpd_le_upperBound`, `sandiUpd_shift_le`, `sandiUpd_add_reports_le` |
| Automatic reputation recovery (`main.tex:179`) | `iterUpd`, `iterUpd_sandiUpd_recovery_neg`, `iterUpd_sandiUpd_recovery_nonneg`, `sandiUpd_full_recovery` |
| Parameter monotonicity in `M`, `b`, `k` (`main.tex:458`) | `sandiUpd_mono_upperBound`, `sandiUpd_mono_recoveryRate`, `sandiUpd_mono_tolerance` |
| Reward/report model & efficiency ratio (`main.tex:363-375, 397`) | `SenderEnv`, `SenderEnv.ofFintype`, `SenderEnv.expectedReward`, `SenderEnv.efficiency`, `SenderEnv.maxEfficiency_mono`, `SenderEnv.tsum_geomExpectedReward` |
| Within-epoch adaptive optimality & truncation convergence (`main.tex:396-399`) | `EpochStrat`, `SenderEnv.epochValue_le_of_bellman`, `SenderEnv.tendsto_epochValue_sendUntilTrunc`, `SenderEnv.tendsto_gameValue_truncate` |
| Theorem 1 (informal) `th:optimality_informal` — continuation-value form (`main.tex:394-399`) | `exists_optimal_threshold_strategy_of_admissible`, `sandi_optimality_with_continuation`, `sandi_optimality_nonvacuous` |
| Theorem 1 (informal) & deferring excess reports — budgeted `V₀ = 0` form (`main.tex:212, 396-399`) | `SenderEnv.budgeted_optimality_nonfinal_le_tolerance`, `sandi_budgeted_optimality_nonfinal_le_tolerance` |
| Theorem 1 (informal) — long-run average `V₀ = 0` form (`main.tex:396-399`) | `sandi_longRunAverage_upper_bound`, `sandi_longRunAverage_optimal_threshold` |
| Basic Sandi protocol & correctness (`main.tex:313-345`) | `SandiProtocol`, `SandiProtocol.senderVerifyTag_issueTag_of_correct`, `SandiProtocol.receiverVerify_sendEndorsedMessage_of_correct`, `SandiProtocol.processReport_issueTag_of_correct`, `SandiProtocol.recordReport_issueTag_of_correct` |
| Communication Privacy (`main.tex:288-293, 349`) | `SandiProtocol.commPrivacyExperiment`, `SandiProtocol.advantage_commPrivacy_eq_hiding`, `SandiProtocol.advantage_commPrivacy_le_badKey`, `SandiProtocol.advantage_commPrivacy_eq_zero_of_perfectlyHiding`, `exampleProtocol_commPrivacy_advantage_zero` |
| Unlinkability (`main.tex:301-305, 349`) | `SandiProtocol.unlinkabilityExperiment`, `twoCiphertextCpaExperiment`, `SandiProtocol.advantage_unlinkability_eq_twoCiphertextCpa`, `SandiProtocol.advantage_unlinkability_eq_zero_of_perfectCipher` |
| Score Integrity honest bound & basic-sketch note (`main.tex:278-286, 351`) | `honest_report_bound`, `basic_sketch_malicious_as_can_alter_score` |
| Differentially private score & reputation update (`main.tex:298, 401-404`) | `dpScoreUpdate`, `dpProfileScoreUpdate`, `dpReputationUpdate`, `sensitivity_profileReportCount`, `differentiallyPrivate_dpScoreUpdate_discreteLaplace`, `differentiallyPrivate_dpScoreUpdate_twoSidedGeometric`, `differentiallyPrivate_dpProfileScoreUpdate_discreteLaplace`, `differentiallyPrivate_dpProfileScoreUpdate_groupPrivacy`, `differentiallyPrivate_dpReputationUpdate_discreteLaplace`, `dpProfileScoreUpdate_nonvacuous` |

## Formalization Notes

1. **Terminal boundary conditions for Theorem 1 (informal) (`th:optimality_informal`,
   `main.tex:396-399`, `arXiv:2311.04861`):** Because the extended abstract states Theorem 1
   informally without specifying a terminal payoff or send/report budget at `n = 0`, an `n`-epoch
   game (`n ≥ 1`) with terminal value `V₀ = 0` and unlimited sends per epoch has unbounded expected
   total reward whenever `scoreEfficiency sc > 0`
   (`Papers.arxiv_2311_04861.unbounded_finiteHorizon_without_terminal_or_budget`). We therefore
   formalize three complementary exact versions of Theorem 1:
   - **Continuation-value `n`-epoch optimality** (`exists_optimal_threshold_strategy_of_admissible`,
     `sandi_optimality_with_continuation`), holding for every epoch `1, ..., n` under any monotone
     terminal value `V₀` satisfying `d * scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d)` (canonically
     `V₀ sc = sc * scoreEfficiency M`).
   - **Budgeted finite-horizon optimality with `V₀ = 0`**
     (`sandi_budgeted_optimality_nonfinal_le_tolerance`), showing that with any total report
     budget `B`, an optimal strategy takes at most `min k B ≤ k` reports in every non-final epoch
     and defers all excess reports to the final epoch (reflecting `main.tex:212`).
   - **Infinite-horizon long-run average optimality with `V₀ = 0`**
     (`sandi_longRunAverage_upper_bound`, `sandi_longRunAverage_optimal_threshold`), proving that
     bounded-debt policies have average reward at most `k * scoreEfficiency M` and that a
     stationary `≤ k`-report greedy-ratio strategy achieves this optimum.
2. **Clarified parameter conditions (`main.tex:371, 388-391, 397`):**
   - `upperBound_nonneg : 0 ≤ M` is assumed in `SandiScoreParams` so that the nonnegative recovery
     regime `[0, M]` is nonempty and `sandiUpd` is monotone across `sc = 0` and preserves `sc ≤ M`.
   - `p_pos : ∀ m y, 0 < p m y` and `exists_max_efficiency` are assumed in `SenderEnv` (and
     automatically discharged on nonempty finite message sets via `SenderEnv.ofFintype`) so that
     the efficiency ratio `(q(m, y) / p(m, y)) * reward(m)` and its maximum are well-defined.
   - The condition `b ≤ 1` (`main.tex:391`) is sharp: for `b > 1` with `b ≤ M`, both shift
     dominance and report-score conservation fail (`sandiUpd_shift_fails_of_one_lt_b`,
     `sandiUpd_conservation_fails_of_one_lt_b`), and a two-epoch oscillation can return to its
     initial score while averaging strictly more than `k` reports per epoch
     (`pump_and_dump_beats_tolerance_of_one_lt_b`).
3. **Extended-abstract scope (`main.tex:348-356, 479-485`):** Consistent with Section 3's
   explicit disclaimer that the basic construction presented in the extended abstract satisfies
   Communication Privacy and Unlinkability while deferring the cryptographic Score Integrity and
   Report Privacy extensions to the full version, `Protocol.lean` proves exact reductions for
   Communication Privacy and Unlinkability plus the honest report bound (`honest_report_bound`)
   and basic-sketch score-alteration witness (`basic_sketch_malicious_as_can_alter_score`), while
   `DifferentialPrivacy.lean` formalizes the noisy score update (`main.tex:403`).

## References

- F. Betül Durak, Kim Laine, Simon Langowski, Radames Cruz Moreno, Robert Sim, and Shrey Jain,
  *Sandi: A System for Accountability and Applications in Direct Communication (Extended Abstract)*,
  `arXiv:2311.04861`, November 2023.
- Upstream cryptographic and differential-privacy carriers reused from `CslibFrontier`:
  `Cslib.Crypto.Commitment.Scheme`, `Cslib.Crypto.Cipher`, `Cslib.Crypto.Signature.Scheme`,
  `Cslib.Crypto.TwoStage`, `Cslib.Crypto.Experiment`, `Cslib.Crypto.Game`,
  `Cslib.Privacy.DifferentiallyPrivate`, `Cslib.Privacy.addNoise`,
  `Cslib.Privacy.discreteLaplace`, `Cslib.Privacy.twoSidedGeometric`,
  `Cslib.Privacy.Sensitivity`, and `Cslib.Privacy.HammingAdjacent`.
