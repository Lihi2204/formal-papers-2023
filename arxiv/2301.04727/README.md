# Quantum Algorithms for Shapley Value Calculation (`arXiv:2301.04727v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, theorems, quantum circuit constructions,
complexity analyses, and worked numerical examples of:

> Iain Burge, Michel Barbeau, and Joaquin Garcia-Alfaro,
> *Quantum Algorithms for Shapley Value Calculation* (arXiv metadata title: *A Quantum Algorithm
> for Shapley Value Estimation*), `arXiv:2301.04727v4` (2023),
> 2023 IEEE International Conference on Quantum Computing and Engineering (QCE),
> DOI: `10.1109/QCE57702.2023.00024`.

## Formalization Notes

All formalization notes below are minor, repairable typographical or indexing discrepancies in
`main.tex` (`arXiv:2301.04727v4`). Every stated theorem and main
construction in the paper holds once repaired, and each discrepancy is formally refuted on
canonical carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2301_04727`.

1. **Section III — Efficiency axiom lower summation bound (`main.tex:192–194`)**:
   - **Source text**: For player set $F = \{0, 1, \dots, n\}$, the Efficiency axiom is written
     $\sum_{i=1}^n \Phi(G)_i = V(F)$, omitting player $i = 0$.
   - **Counterexample and formalization**: `Papers.arxiv_2301_04727.chineseFoodGame_sum_from_one_ne_grandCoalition`
     (in `chineseFoodGame`, $\Phi_1 + \Phi_2 = 1/3 \ne 1 = V(F)$) and
     `Papers.arxiv_2301_04727.not_efficiency_sum_from_one`
     (`Papers/arxiv_2301_04727/ShapleyValue.lean`).
   - **Formalization**: Sum over all $i \in F$ (`∑ i : α, shapleyValue G i = G Finset.univ` in
     `sum_shapleyValue_eq_grandCoalition`).

2. **Section V — Bit-width of Hamming weight $c(k)$ (`main.tex:357`)**:
   - **Source text**: States that $c(k)$ is the number of ones in the binary representation of $k$
     "over $\log n$ bits" rather than $n$ bits.
   - **Counterexample and formalization**: `Papers.arxiv_2301_04727.bitCount_two_three_gt_log` and
     `Papers.arxiv_2301_04727.not_bitCount_le_log` (`Papers/arxiv_2301_04727/NaiveQuantum.lean`),
     showing that for $n = 2$ and $k = 3 < 2^2$, `bitCount 2 3 = 2 > 1 = Nat.log 2 2`.
   - **Formalization**: Define `bitCount n k` over $n$ bits (`Fin n`).

3. **Section V — Proof of Theorem 2: missing $1/W_{\max}$ factor and flat off-diagonal index (`main.tex:391–394`)**:
   - **Source text**: Writes
     $$\sum_{k=0}^{2^n-1} (B_{k+1,k})^2 = \sum_{k=0}^{2^n-1} \phi(k,n) = \sum_{k=0}^{2^n-1} \gamma(n, c(k)) \cdot W(k),$$
     which (a) omits the normalization factor $1/W_{\max}$ from the rightmost sum, and (b) writes
     the flat matrix index $B_{k+1, k}$ rather than the $k$-th $2 \times 2$ block off-diagonal
     entry $B_{(k, 1), (k, 0)} = B_{2k+1, 2k}$ (entries such as $B_{2, 1}$ cross $2 \times 2$
     blocks and vanish).
   - **Counterexample and formalization**:
     - `Papers.arxiv_2301_04727.sum_blockPhi_ne_shapleyValue_chineseFoodGame` (for
       `chineseFoodGame`, $i = 0$, $W_{\max} = 2$, $\sum_{k=0}^3 \phi(k, n) = 1/3 \ne 2/3 = \Phi_0$).
     - `Papers.arxiv_2301_04727.sum_literal_succ_entry_ne` (for $n = 2$, `chineseFoodGame`,
       $i = 0$, $W_{\max} = 1$, $B_{2,1} = 0$ and $\sum_{k=0}^3 \|B_{k+1,k}\|^2 = 1/6 \ne 2/3$).
   - **Formalization**: Proved as `sum_blockPhi_eq_shapleyValue_div`,
     `sum_naiveBlockDiagMatrix_offDiag_normSq`, and `rightmostQubitExpectation_naiveQuantumState`
     (confirming that Theorem 2's stated result $\frac{\Phi_i}{2^n W_{\max}}$ holds).

4. **Section VI, Figure 1 — Controlled rotation circuit angles and missing gate (`main.tex:569`, `Images/controlledRotationCircuit.png`)**:
   - **Source figure**: Literally depicts only $\ell - 1$ controlled rotations
     $R_y(\pi/2), R_y(\pi/4), \dots, R_y(\pi/2^{\ell - 1})$ followed by an unconditional
     $R_y(\pi/2^\ell)$, doubling every rotation angle by $2$ and omitting the controlled
     $R_y(\pi/2^\ell)$ gate relative to the text target $t'_\ell(k) = \sin^2(\pi(2k+1)/2^{\ell+2})$
     (`main.tex:578–580`).
   - **Counterexample and formalization**: `Papers.arxiv_2301_04727.not_literalFig1Circuit_eq_trigSample` and
     `Papers.arxiv_2301_04727.literalFig1Circuit_two_mulVec_zero_ne_controlledRotationCircuit`
     (`Papers/arxiv_2301_04727/BetaRiemann.lean`), showing at $\ell = 2, k = 0$ that the literal
     Figure 1 circuit yields $|1\rangle$-probability $\sin^2(\pi/8) > \sin^2(\pi/16) = t'_2(0)$.
   - **Formalization**: Formalized with $\ell$ controlled rotations $R_y(\pi/2^{\ell - j})$ ($0 \le j < \ell$)
     plus unconditional $R_y(\pi/2^{\ell + 1})$ (`controlledRotationCircuit`,
     `controlledRotationCircuit_mulVec_single`).

5. **Section VI, Figure 2 — Plot y-axis label typo (`main.tex:620`, `Images/plot.pdf`)**:
   - **Source figure**: The y-axis label in `Images/plot.pdf` prints $x^n(1-x)^{n-m}$ rather than
     the integrand $x^m(1-x)^{n-m}$ used in Definition 5 and Theorem 4 (`main.tex:464, 688`,
     formalized as `betaIntegrand n m x`).

6. **Appendix — Unnormalized state displays missing square roots (`main.tex:1019, 1030, 1044`)**:
   - **Source text**: Writes $w_2(k)$ rather than $\sqrt{w_2(k)}$ as amplitudes in $|\psi_1\rangle$
     and $|\psi_2\rangle$.
   - **Counterexample and formalization**: `Papers.arxiv_2301_04727.sum_sq_trigWidth_two_ne_one` and
     `Papers.arxiv_2301_04727.not_isNormalizedState_literalAppendixPsi2State`
     (`Papers/arxiv_2301_04727/VotingCircuit.lean`), proving that the squared amplitudes sum to
     $\sum_{k=0}^3 w_2(k)^2 = 1 - \sqrt{2}/2 \ne 1$.
   - **Formalization**: Formalized with $\sqrt{w_\ell(k)}$ as in Section VI (`psi1State`, `psi2State`).
     (Note also that `main.tex:1032–1035` assigns Bob to the MSB qubit and Charley to the LSB
     qubit, whereas LSB `testBit` indexing swaps basis states $|01\rangle \leftrightarrow |10\rangle$
     while preserving Hamming shells and final Shapley estimators; see
     `auxiliaryVoteTally_chineseFood_zero_msbSwap`.)

7. **Section VII & Appendix — Four-decimal rounding of $\tilde{\Phi}_0(2)$ (`main.tex:804, 1054`)**:
   - **Source text**: Evaluates $\tilde{\Phi}_0(2) = \frac{12 - \sqrt{2}}{16}$ and reports
     $\approx 0.6617$.
   - **Counterexample and formalization**: `Papers.arxiv_2301_04727.chineseFoodGame_zero_two_lt_midpoint_066165`
     (`Papers/arxiv_2301_04727/VotingCircuit.lean`), proving from
     `quantumShapleyEstimator_chineseFoodGame_zero_two_tight_bounds` that
     $\tilde{\Phi}_0(2) \in (0.66161, 0.66162) < 0.66165$, so its nearest four-decimal rounding
     is `0.6616` rather than `0.6617`.

## Source & Attribution

- **Title**: *A Quantum Algorithm for Shapley Value Estimation* (*Quantum Algorithms for Shapley Value Calculation*)
- **Author(s)**: Iain Burge, Michel Barbeau, Joaquin Garcia-Alfaro
- **Copyright**: Copyright © 2023 Iain Burge, Michel Barbeau, Joaquin Garcia-Alfaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04727 (`arXiv:2301.04727v4`); DOI: https://doi.org/10.1109/QCE57702.2023.00024; arXiv cs.ET (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, theorems, explicit unitary circuits, error and complexity
bounds, and worked examples in `main.tex` (`arXiv:2301.04727v4`)
are formalized inside `namespace Papers.arxiv_2301_04727` using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Cooperative games & Shapley uniqueness: `GameTheory.CooperativeGame`, `GameTheory.shapleyValue`,
  and `GameTheory.eq_shapleyValue_of_axioms` (`PaperLib.Optimization.GameTheory.{Cooperative,CooperativeGame}`).
- Bitwise Hamming weights & quantum gates: `Nat.popcount`, `Nat.bitHammingDist`,
  `QuantumInformation.hadamardMat`, `QuantumInformation.rotYBool`,
  `QuantumInformation.controlledGate`, `Matrix.kroneckerPowerMat`, and `Matrix.permMatrixHom`
  (`PaperLib.Data.Nat.Popcount`, `PaperLib.LinearAlgebra.QuantumInformation.{BosonicLadder,MultiQubitGates}`,
  `PaperLib.LinearAlgebra.Matrix.MonomialPower`, `Mathlib.LinearAlgebra.Matrix.Permutation`).
- Complex Hilbert spaces, unitaries, and Born expectations: `EuclideanSpace ℂ`,
  `Matrix.unitaryGroup`, `Matrix.toEuclideanLin`, and `QuantumInformation.expectationValue`
  (`TauCeti.Analysis.Matrix.EuclideanLin`, `PaperLib.LinearAlgebra.QuantumInformation.Defs`).
- Pure-state density matrices & partial traces: `Matrix.pureStateDensity` and
  `Matrix.partialTraceLeft` (`PaperLib.InformationTheory.QuantumEntropy.Bipartite`).
- State preparation, sampling & amplitude estimation: `QuantumQuery.unitaryFromZeroReal`,
  `ProbabilityTheory.meas_ge_le_variance_div_sq` (`Mathlib.Probability.Moments.Variance`), and
  `QuantumQuery.bhmt_qpe_prob_ge` (`PaperLib.Computability.QuantumQuery.PhaseEstimation`).

Minor typographical and mathematical discrepancies found in the source preprint (Section III,
Section V, Figure 1, Figure 2, Section VII, and Appendix) are refuted on genuine carriers under
standard Lean axioms and repaired in the main proofs; see
`## Formalization Notes`. Figure 4 (`Images/ExpectedValueError.pdf`, `main.tex:817`) presents
empirical Monte Carlo simulation error plots rather than a proved theorem; Sections I–II and VIII contain introductory/concluding prose
without formal mathematical statements; and the brief external-citation remark at `main.tex:749,
841` noting that general unnormalized payoffs $W$ could alternatively be combined with
variance-dependent amplitude estimation ($\mathcal{O}(\sigma \varepsilon^{-1})$ via Montanaro
2015) is left as a cited external remark rather than part of the normalized $[0, 1]$ utility-qubit
algorithm formalized here.

## Section-to-Module Mapping

| Paper section | Module | Main declarations |
|:--- |:--- |:--- |
| Section III: Coalitional games, Shapley axioms, Shapley uniqueness, and Shapley value (Definitions 1–4) | `Papers/arxiv_2301_04727/ShapleyValue.lean` | `shapleyWeight`, `shapleyWeight_eq_factorial`, `shapleyWeight_eq_gameTheory`, `marginalContribution`, `shapleyValue`, `shapleyValue_eq_gameTheory`, `sum_shapleyValue_eq_grandCoalition`, `shapleyValue_eq_of_isSymmetricPlayers`, `shapleyValue_eq_zero_of_isNullPlayer`, `shapleyValue_add`, `shapleyValue_unique`, `shapleyValue_eq_of_linear_axioms`, `IsMonotonic`, `exists_not_isMonotonic`, `isMonotonic_shapleyValue_nonneg`, `not_efficiency_sum_from_one` |
| Section IV: Weighted voting games and 3-player Alice–Bob–Charley example | `Papers/arxiv_2301_04727/ShapleyValue.lean` | `weightedVotingGame`, `isMonotonic_weightedVotingGame`, `marginalContribution_weightedVotingGame_eq_one_iff`, `chineseFoodWeights`, `chineseFoodThreshold`, `chineseFoodGame`, `chineseFoodGame_eq_gloveGameFinThree`, `shapleyValue_chineseFoodGame_zero`, `shapleyValue_chineseFoodGame_one`, `shapleyValue_chineseFoodGame_two`, `chineseFoodGame_sum_from_one_ne_grandCoalition` |
| Section V: Naive quantum representation (Theorems 1 and 2) | `Papers/arxiv_2301_04727/NaiveQuantum.lean` | `bitCount`, `bitCount_eq_popcount`, `bitCount_eq_bitHammingDist_zero`, `coalitionOfIndex`, `coalitionOfIndexEquiv`, `hammingShell`, `card_hammingShell`, `IsValidWMax`, `exists_not_isValidWMax`, `normalizedMarginal`, `blockPhi`, `sum_blockPhi_eq_shapleyValue_div`, `naiveBlock`, `naiveBlockDiagMatrix`, `naiveBlockDiagMatrix_mem_unitaryGroup` (Theorem 1), `kroneckerPowerMat_hadamardMat_mem_unitaryGroup`, `hadamardZeroState`, `naiveQuantumState`, `isNormalizedState_naiveQuantumState`, `rightmostQubitProj`, `rightmostQubitExpectation`, `rightmostQubitExpectation_naiveQuantumState` (Theorem 2), `bitCount_two_three_gt_log`, `not_bitCount_le_log`, `sum_blockPhi_ne_shapleyValue_chineseFoodGame`, `sum_literal_succ_entry_ne` |
| Section VI, Part 1: Modified beta function, recurrence, Riemann sums, trigonometric partition, and Figure 1 controlled rotation circuit (Definitions 5–6, Lemma 1, Theorems 3–4) | `Papers/arxiv_2301_04727/BetaRiemann.lean` | `betaIntegrand`, `betaIntegral`, `betaIntegral_zero_right`, `betaIntegral_self`, `betaIntegral_succ`, `betaIntegral_recurrence` (Lemma 1), `betaIntegral_eq_shapleyWeight` (Theorem 3), `riemannSum`, `trigPartition`, `trigWidth`, `trigSample`, `sum_trigWidth`, `trigSample_mem_Icc`, `trigWidth_le_pi_sq`, `ryGate`, `controlledRotationAngle`, `controlledRotationCircuit`, `controlledRotationCircuit_mem_unitaryGroup`, `sum_testBit_mul_pi_div_pow_eq_controlledRotationAngle`, `controlledRotationCircuit_mulVec_single`, `controlledRotationGateCount`, `betaRiemannApprox`, `abs_betaRiemannApprox_sub_shapleyWeight_le`, `tendsto_betaRiemannApprox_shapleyWeight` (Theorem 4), `betaRiemannApprox_two_two_zero`, `betaRiemannApprox_two_two_one`, `betaRiemannApprox_two_two_two`, `not_literalFig1Circuit_eq_trigSample`, `literalFig1Circuit_two_mulVec_zero_ne_controlledRotationCircuit` |
| Section VI, Part 2: Three-register unitary circuit evolution, Example 1, canonical partial trace, and asymptotic convergence | `Papers/arxiv_2301_04727/QuantumAlgorithm.lean` | `ThreeRegIndex`, `totalQubitCount`, `psi0State`, `partitionKet`, `prepPtUnitaryEquiv`, `prepPtMatrix`, `prepPtStepUnitary`, `toEuclideanLin_prepPtStepUnitary_psi0State`, `psi1State`, `playerRotationState`, `sum_playerRotationState_eq_hammingShell`, `sum_playerRotationState_two` (Example 1), `toEuclideanLin_kroneckerPowerMat_ryGate_two_basis`, `toEuclideanLin_kroneckerPowerMat_ryGate_two_hammingShell`, `splitPlayerQubitEquiv`, `singleQubitStep1Gate`, `list_prod_singleQubitStep1Gate_eq_step1RotUnitary`, `step1RotUnitary`, `toEuclideanLin_list_prod_singleQubitStep1Gate_psi1State`, `rotCircuitGateCount`, `psi2State`, `utilityKet`, `utilityRotBlock`, `utilityOracleUnitary`, `psi3State`, `psi3DensityMatrix`, `partialTracePtPl`, `isDensityMatrix_partialTracePtPl`, `limitingUtilityDensityMatrix`, `tendsto_partialTracePtPl_psi3State`, `utilityMeasurementExpectation`, `utilityMeasurementExpectation_eq_sum_sq`, `quantumShapleyEstimator`, `tendsto_quantumShapleyEstimator_shapleyValue` |
| Section VI, Part 3 & Section I: Polynomial error bound, Chebyshev sampling, and BHMT QAE | `Papers/arxiv_2301_04727/QuantumEstimation.lean` | `multilinearMarginal`, `quantumShapleyEstimator_eq_sum_multilinearMarginal`, `shapleyValue_eq_integral_multilinearMarginal`, `abs_multilinearMarginal_sub_le`, `abs_quantumShapleyEstimator_sub_shapleyValue_le`, `abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog_param`, `abs_quantumShapleyEstimator_sub_shapleyValue_le_of_clog`, `bernoulliMeasure`, `sampleMeanEstimator`, `chebyshev_sampleMeanEstimator`, `chebyshev_sampleMeanEstimator_sampleComplexity`, `chebyshev_sampleMeanEstimator_total_error_le`, `psi3GroverOp`, `psi3QpeSlice`, `qae_psi3State_prob_ge`, `qae_psi3State_prob_ge_three_fourths`, `qae_psi3State_query_complexity`, `qae_psi3State_total_error_le`, `qae_psi3State_total_error_of_param` |
| Section VII, Figure 3, and Appendix: Weighted voting oracle circuit, 4-register bridge, $\ell = 2$ numerical calculation, and basis/rounding formalization notes | `Papers/arxiv_2301_04727/VotingCircuit.lean` | `votingThresholdIndicator`, `auxiliaryVoteTally`, `marginalContribution_weightedVotingGame_eq_indicator`, `isValidWMax_weightedVotingGame_one`, `utilityKet_weightedVotingGame_one`, `VotingRegIndex`, `ctrlAddVoteGate`, `voteComparatorGate`, `votingTallyCircuit`, `votingUncomputeCircuit`, `votingGameOracleCircuit`, `votingGameOracleUncomputeCircuit`, `votingTallyCircuit_apply_zero`, `votingGameOracleCircuit_apply_zero`, `votingGameOracleUncomputeCircuit_apply_zero_eq_utilityKet`, `FourRegIndex`, `embedAuxZero`, `liftVotingOracle`, `toEuclideanLin_liftVotingOracle_votingTallyCircuit_psi2State`, `toEuclideanLin_liftVotingOracle_votingGameOracleCircuit_psi2State`, `toEuclideanLin_liftVotingOracle_votingGameOracleUncomputeCircuit_psi2State`, `auxiliaryVoteTally_chineseFood_zero`, `auxiliaryVoteTally_chineseFood_zero_msbSwap`, `quantumShapleyEstimator_chineseFoodGame_zero_two`, `_one_two`, `_two_two`, `quantumShapleyEstimator_chineseFoodGame_zero_two_tight_bounds`, `appendix_initialState_eq`, `appendix_step1_psi2State_msb`, `appendix_step2_tallyState_msb`, `appendix_step2_oracleState_msb`, `appendix_step2_uncompute_psi3State`, `qae_weightedVotingGame_query_complexity`, `chineseFoodGame_end_to_end_witness`, `sum_sq_trigWidth_two_ne_one`, `not_isNormalizedState_literalAppendixPsi2State`, `chineseFoodGame_zero_two_lt_midpoint_066165` |
