# Privacy-Preserving Quantum Two-Party Geometric Intersection (`arXiv:2309.12605v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Wen-Jie Liu, Yong Xu, James C. N. Yang, Wen-Bin Yu, and
Lian-Hua Chi, *Privacy-Preserving Quantum Two-Party Geometric Intersection* (`arXiv:2309.12605v1`).

## Source & Attribution

- **Title**: *Privacy-Preserving Quantum Two-Party Geometric Intersection*
- **Author(s)**: Wen-Jie Liu, Yong Xu, James C. N. Yang, Wen-Bin Yu, Lian-Hua Chi
- **Copyright**: Copyright © 2023 Wen-Jie Liu, Yong Xu, James C. N. Yang, Wen-Bin Yu, Lian-Hua Chi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12605 (`arXiv:2309.12605v1`); DOI: https://doi.org/10.32604/cmc.2019.03551
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers the mathematical definitions, quantum state evolutions (Steps 1–4,
Eqs. (1)–(4)), direct Step 4 Grover iteration and Quantum Phase Estimation (QPE) quantum-counting
circuit on `|ψ_AB'⟩`, the Section 3.1 worked example (Eqs. (5)–(9)), the Section 3.2.1 Holevo
information bounds (Eqs. (10)–(14)), and the Section 3.3 / Table 1 communication-complexity
analysis from the source paper (`arXiv:2309.12605v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using canonical quantum-information, quantum-query,
and bitstring carriers from `Mathlib`, `CslibFrontier`, and `PaperLib`.

During formal verification, the two privacy guarantees claimed in Section 3.2 (Alice's privacy
via Step 3 cheating detection in Section 3.2.1, and Bob's privacy in Section 3.2.2) were found
not to hold as stated for the defined protocol; both are formally refuted under standard Lean
axioms under all standing hypotheses (with a non-degenerate joint-hypothesis witness), and
strictly dependent downstream privacy claims are omitted (see `## Formalization Notes` below).
Three local calculation discrepancies in Section 3.1, Section 3.2.1 Eq. (13), and
Section 3.3 / Table 1 are also verified with exact repairs and compiling witnesses.

## Formalization Notes

### Refuted Security Claims

All standing protocol hypotheses (`M, N, R ≥ 2`, distinct nonzero grid serial numbers in `[1, R]`,
`r = ⌈log₂ R⌉`) are jointly inhabited by the non-degenerate intended-domain witness
`Papers.arxiv_2309_12605.pqgi_standing_hypotheses_nonvacuous`.

- **Section 3.2.1 Alice's Privacy — Bob's Cheating Detection** (`paper.md:59, 222`, `arXiv:2309.12605v1`):
  refuted by `Papers.arxiv_2309_12605.refute_alice_privacy_cheating_detection`,
  `Papers.arxiv_2309_12605.refute_alice_privacy_any_bob_state`,
  `Papers.arxiv_2309_12605.refute_alice_privacy_any_step3_operator`, and
  `Papers.arxiv_2309_12605.refute_alice_privacy_cnot_copy_attack`.
  Downstream results not formalized (depend on refuted Section 3.2.1 Alice's Privacy):
  Definition 1's Alice's-privacy guarantee (`paper.md:59`) and the higher-security claim in
  Section 4 (`paper.md:246-247`).
- **Section 3.2.2 Bob's Privacy** (`paper.md:60, 223-225`, `arXiv:2309.12605v1`):
  refuted by `Papers.arxiv_2309_12605.refute_bob_privacy_measurement_attack`,
  `Papers.arxiv_2309_12605.refute_bob_privacy_after_step3`, and
  `Papers.arxiv_2309_12605.refute_bob_privacy_unitary_unmasking`.
  Downstream results not formalized (depend on refuted Section 3.2.2 Bob's Privacy):
  Definition 1's Bob's-privacy guarantee (`paper.md:60`) and the higher-security claim in
  Section 4 (`paper.md:246-247`).

### Detailed Notes

1. **Section 3.2.1 Alice's privacy / Bob's cheating detection (`paper.md:59, 222`, `arXiv:2309.12605v1`)**:
   The text states that if Bob measures `|ψ_A'⟩ = M^{-1/2} ∑_i |i⟩|a_i⟩` in the computational
   basis (collapsing it to `|τ⟩|a_τ⟩` and learning Alice's secret grid label `a_τ`) and forwards
   `O_f(|τ⟩|a_τ⟩ ⊗ |ψ_B'⟩)`, then Alice's Step 3 application of `O_A` followed by measuring `D_a`
   yields `|a_τ⟩ ≠ |0⟩` and detects cheating. However, `O_A` acts by `|i⟩|y⟩ ↦ |i⟩|y ⊕ a_i⟩`
   (Eqs. (1) and (4)), so `(O_A ⊗ I)(|τ⟩|a_τ⟩ ⊗ |φ⟩) = |τ⟩|a_τ ⊕ a_τ⟩ ⊗ |φ⟩ = |τ⟩|0⟩ ⊗ |φ⟩`.
   Hence Alice measures `D_a = |0⟩^{⊗ r}` with probability `1` (detection probability `0`), proved
   in `Papers.arxiv_2309_12605.refute_alice_privacy_cheating_detection` and
   `Papers.arxiv_2309_12605.refute_alice_privacy_any_bob_state`. In fact, any linear operator
   satisfying Eq. (4)'s componentwise uncomputation `|i⟩|a_i⟩ ↦ |i⟩|0⟩` behaves identically on
   `|τ⟩|a_τ⟩` (`Papers.arxiv_2309_12605.refute_alice_privacy_any_step3_operator`), and a
   coherent CNOT-copy attack—explicitly constructed from `|ψ_A'⟩ ⊗ |ψ_B'⟩ ⊗ |0⟩_anc` via the
   unitary CNOT-copy gate `cnotCopyOp` and `xorOracleWithAncilla` (`O_f ⊗ I_anc`)—similarly
   yields detection probability `0` while giving Bob a valid secret pair `(τ, a_τ)` with
   probability `1` (`Papers.arxiv_2309_12605.refute_alice_privacy_cnot_copy_attack`). What Step 3
   genuinely detects is out-of-subspace corruption of `D_a` (`da ≠ a_i`), which is proved in
   `Papers.arxiv_2309_12605.step3_tampered_dataA_detected`.

2. **Section 3.2.2 Bob's privacy (`paper.md:60, 223-225`, `arXiv:2309.12605v1`)**:
   The text argues that Alice cannot determine which basis to measure on `|ψ_AB⟩` or which `a_i`
   masks `b_j` in `|a_i ⊕ b_j⟩`. However, `|ψ_AB⟩ = (MN)^{-1/2} ∑_{i,j} |i⟩|a_i⟩|j⟩|a_i ⊕ b_j⟩`
   carries both `a_i` (in register `D_a`) and `i` (in register `A_a`) alongside `a_i ⊕ b_j`
   (in register `D_b`). Measuring `|ψ_AB⟩` in the computational basis and computing `da ⊕ db`
   deterministically recovers Bob's exact secret element `(j, b_j)` with probability `1` (and each
   specific `j` with probability `1 / N`), proved in
   `Papers.arxiv_2309_12605.refute_bob_privacy_measurement_attack`. The same recovery succeeds
   with probability `1` even after Step 3 on `|ψ_AB'⟩` using Alice's own known lookup `a_i`
   (`Papers.arxiv_2309_12605.refute_bob_privacy_after_step3`). Furthermore, because `O_f` is
   public, input-independent, and involutive (`O_f² = I`), applying `O_f` to `|ψ_AB⟩` directly
   recovers Bob's entire unmasked state `O_f |ψ_AB⟩ = |ψ_A'⟩ ⊗ |ψ_B'⟩` and reduced density matrix
   `|ψ_B'⟩⟨ψ_B'|` (`Papers.arxiv_2309_12605.refute_bob_privacy_unitary_unmasking`). Because
   Alice returns no quantum register to Bob after Step 2, Bob has no detection mechanism.

3. **Section 3.2.1 Eq. (13) ensemble von Neumann entropy (`paper.md:213`, `arXiv:2309.12605v1`)**:
   For the uniform ensemble `ε = {1 / M, |i⟩|a_i⟩⟨i|⟨a_i|}`, the `M` basis states `|i⟩|a_i⟩` are
   mutually orthogonal, so the exact von Neumann entropy of the ensemble average
   `ρ̄ = (1 / M) ∑_{i=0}^{M-1} |i⟩|a_i⟩⟨i|⟨a_i|` is `S(ρ̄) = log₂ M`
   (`Papers.arxiv_2309_12605.vonNeumannEntropy_aliceEnsembleAvg`), which is strictly smaller
   than the printed `log₂(M R)` whenever `R > 1`
   (`Papers.arxiv_2309_12605.eq13_ensemble_entropy_lt_logb_mul`). Likewise, the pure state
   `|ψ_A'⟩⟨ψ_A'|` written in Eq. (10) (`paper.md:200`) has entropy `0`
   (`Papers.arxiv_2309_12605.eq10_pureState_entropy_eq_zero`). Both Holevo's bound in Eq. (12)
   and the upper bound `I(A : B) ≤ log₂(M R)` in Eq. (14) hold as stated
   (`Papers.arxiv_2309_12605.eq12_holevo_bound_aliceEnsemble`,
   `Papers.arxiv_2309_12605.eq14_mutualInfo_le_logb_mul`), and for an arbitrary prior over
   Alice's entire secret grid list `S_A`, the `(⌈log₂ M⌉ + r)`-qubit Hilbert space yields the
   universal Holevo bound `I(S_A : B) ≤ ⌈log₂ M⌉ + r`
   (`Papers.arxiv_2309_12605.holevo_bound_arbitrary_secret_prior`), which equals `log₂(M R)`
   when `M = 2^m` and `R = 2^r`.

4. **Section 3.1 Eqs. (8)–(9) worked-example XOR entry (`paper.md:175, 185`, `arXiv:2309.12605v1`)**:
   In the worked example `S_A = (1, 2, 5, 6)`, `S_B = (6, 7, 10, 11)`, the entry for `(i, j) = (3, 2)`
   has `a_3 ⊕ b_2 = 6 ⊕ 10 = 12` (whereas Eqs. (8) and (9) print `|3⟩|6⟩|2⟩|13⟩` and
   `|3⟩|0⟩|2⟩|13⟩`). All 16 XOR entries are verified in `Papers.arxiv_2309_12605.example_xor_table`
   and `Papers.arxiv_2309_12605.example_eq8_xor_6_10_ne_13`; the intersection count remains
   `t = 1` (`Papers.arxiv_2309_12605.example_count_eq_one`).

5. **Section 3.3 and Table 1 total transmitted qubits (`paper.md:230, 239`, `arXiv:2309.12605v1`)**:
   Adding the `(m + r)` qubits sent in Step 1 and the `(m + n + 2r)` qubits sent in Step 2 gives
   `2⌈log₂ M⌉ + ⌈log₂ N⌉ + 3⌈log₂ R⌉` (`Papers.arxiv_2309_12605.pqgiTotalQubits_eq`), rather
   than the printed `2⌈log₂ M⌉ + ⌈log₂ N⌉ + 4⌈log₂ R⌉`, which exceeds the true sum by `⌈log₂ R⌉`
   for every `R > 1` (`Papers.arxiv_2309_12605.pqgiTotalQubits_lt_paperClaimed`,
   `Papers.arxiv_2309_12605.example_pqgiTotalQubits_ne_claimed`). The asymptotic communication
   complexity `O(log(M N R))` and its `o((M² + N²) R)` advantage over the classical comparison
   protocols hold unchanged (`Papers.arxiv_2309_12605.pqgiTotalQubits_isBigO_log`,
   `Papers.arxiv_2309_12605.pqgiTotalQubits_isLittleO_qinEtAl`).

6. **Binary grid-label encoding convention (`paper.md:65, 73, 136`)**:
   Data labels are formalized as `r`-bit strings `Cslib.BitString r` (`0, …, 2^r - 1` via
   `Cslib.BitString.equivFin r`), which directly contains all labels `{1, 2, 5, 6, 7, 10, 11}` of
   the Section 3.1 example (`R = 16, r = 4`); representing `R` distinct labels when `R = 2^r`
   corresponds to `0`-indexing `{0, …, R - 1}` or taking `r = ⌈log₂(R + 1)⌉`.

## Modules

- [`Papers/arxiv_2309_12605/Defs.lean`](Papers/arxiv_2309_12605/Defs.lean): Problems 1–2, grid intersection counts, qubit
  register types (`PartyReg`, `JointReg`), unitary oracles (`O_A`, `O_B`, `O_f`, `O_A ⊗ I`), and
  protocol states (`|ψ_A⟩`, `|ψ_A'⟩`, `|ψ_AB⟩`, `|ψ_AB'⟩`).
- [`Papers/arxiv_2309_12605/Protocol.lean`](Papers/arxiv_2309_12605/Protocol.lean): Steps 1–4 state evolution
  (Eqs. (1)–(4)), positive Step 3 tampering detection, Step 4 counting probability, direct Grover
  iteration (`step4GroverOp`) and Quantum Phase Estimation (`step4QpeState`) on `|ψ_AB'⟩` via
  `PaperLib.Computability.QuantumQuery.PhaseEstimation`, Grover rotation via
  `Cslib.Quantum.grover`, and the Section 3.1 worked example (Eqs. (5)–(9)).
- [`Papers/arxiv_2309_12605/Security.lean`](Papers/arxiv_2309_12605/Security.lean): Section 3.2.1 Holevo bounds
  (Eqs. (10)–(14)) via `Cslib.Quantum.mutualInfo_measureDensity_le_holevoInformation`, formal
  refutations of Section 3.2.1 Alice's privacy (including explicit unitary `cnotCopyOp` +
  `xorOracleWithAncilla` construction) and Section 3.2.2 Bob's privacy, and the
  standing-hypothesis non-vacuity witness.
- [`Papers/arxiv_2309_12605/Efficiency.lean`](Papers/arxiv_2309_12605/Efficiency.lean): Section 3.3 and Table 1 exact
  communication costs, non-asymptotic logarithmic bound, and `O(log(M N R))` / `o((M² + N²) R)`
  asymptotic bounds.

## Source-to-Lean Correspondence

| Source item (`paper.md`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| §2.1 Problem 1 & Problem 2 (`paper.md:37-40`) | `pointInclusion`, `geometricIntersection`, `pointInclusion_iff_geometricIntersection` | Formalized |
| §3 Step 1, Eqs. (1)–(2) (`paper.md:73-85`) | `initialState`, `encodedState`, `oracleOp`, `step1_oracle_initialState`, `norm_encodedState` | Formalized |
| §3 Step 2, Eq. (3) (`paper.md:99-105`) | `xorOracleOp`, `psiAB`, `step2_psiAB_eq_sum`, `norm_psiAB` | Formalized |
| §3 Step 3, Eq. (4) (`paper.md:112-120`) | `checkOp`, `checkMatrix_eq_kronecker`, `psiAB'`, `step3_psiAB'_eq_sum`, `step3_honest_check_prob_eq_one`, `step3_tampered_dataA_detected` | Formalized |
| §3 Step 4 (`paper.md:128-129`) | `gridIntersectionCount`, `gridIntersectionCount_pos_iff`, `gridIntersectionCount_eq_card_inter`, `step4_measureProb_dataB_zero`, `step4GroverOp`, `step4GroverOp_pow_measureProb`, `step4QpeState`, `step4_qpe_counting_prob_ge`, `step4_qpe_intersection_decision`, `sin_sq_searchAngle_inter`, `gridIntersectionCount_eq_mul_sin_sq`, `step4_grover_marked_prob` | Formalized |
| §3.1 Worked Example, Eqs. (5)–(9) (`paper.md:136-189`) | `exampleA`, `exampleB`, `example_qubit_counts`, `example_xor_table`, `example_eq8_xor_6_10_ne_13`, `example_count_eq_one`, `example_psiAB'_matching_amplitude`, `example_step4_prob_and_intersection` | Formalized (with `6 ⊕ 10 = 12` repair) |
| §3.2.1 Holevo Bound, Eqs. (10)–(14) (`paper.md:197-220`) | `vonNeumannEntropy_aliceBasisDensity_eq_zero`, `vonNeumannEntropy_aliceEnsembleAvg`, `eq13_ensemble_entropy_lt_logb_mul`, `eq10_pureState_entropy_eq_zero`, `eq12_holevo_bound_aliceEnsemble`, `eq14_mutualInfo_le_logb_mul`, `holevo_bound_arbitrary_secret_prior` | Formalized (with `S(ρ̄) = log₂ M` repair) |
| §3.2.1 Alice's Privacy — Cheating Detection (`paper.md:59, 222`) | `refute_alice_privacy_cheating_detection`, `refute_alice_privacy_any_bob_state`, `refute_alice_privacy_any_step3_operator`, `cnotCopyOp`, `bobCnotCopyPreCheck_eq_sum`, `refute_alice_privacy_cnot_copy_attack` | Refuted |
| §3.2.2 Bob's Privacy (`paper.md:60, 223-225`) | `refute_bob_privacy_measurement_attack`, `refute_bob_privacy_after_step3`, `refute_bob_privacy_unitary_unmasking` | Refuted |
| §3.3 & Table 1 Efficiency (`paper.md:226-242`) | `atallahDuCost_isBigO`, `qinEtAlCost_isBigO`, `pqgiTotalQubits_eq`, `pqgiTotalQubits_lt_paperClaimed`, `pqgiTotalQubits_le_logb`, `pqgiTotalQubits_isBigO_log`, `pqgiTotalQubits_isLittleO_qinEtAl` | Formalized (with `2m + n + 3r` repair) |
