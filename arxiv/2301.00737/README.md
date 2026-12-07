# Rotational Abstractions for Verification of Quantum Fourier Transform Circuits (`arXiv:2301.00737`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Arun Govindankutty, Sudarshan K. Srinivasan, and Nimish
Mathure, *Rotational Abstractions for Verification of Quantum Fourier Transform Circuits*
(`arXiv:2301.00737`, DOI `10.1049/qtc2.12055`). Every definition, property, lemma, and theorem
in Sections 2–4 of the paper is formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Section 5
(`main.tex:679-747`) reports empirical Z3 runtime and memory benchmarks (Table 1 and Figures 3–5),
which are experimental measurements rather than mathematical claims; the analytical gate-count
formula `m (m + 1) / 2` from Table 1 is formally proved (`qftCircuit_length`).

## Source & Attribution

- **Title**: *Rotational Abstractions for Verification of Quantum Fourier Transform Circuits*
- **Author(s)**: Arun Govindankutty, Sudarshan K. Srinivasan, Nimish Mathure
- **Copyright**: Copyright © 2023 Arun Govindankutty, Sudarshan K. Srinivasan, Nimish Mathure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.00737 (`arXiv:2301.00737v1`); DOI: https://doi.org/10.1049/qtc2.12055
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2301_00737` and build directly on existing
quantum circuit, Fourier transform, and bit-string infrastructure from `CslibFrontier` and
`Mathlib`:

- `CslibFrontier.Foundations.Quantum.Fourier` (`Cslib.Quantum.qft`, `qft_apply_eq_exp`):
  unitary QFT matrix over `ZMod (2 ^ m)`, transported to `Cslib.Quantum.Qubits m` via the
  big-endian bijection `bigEndianEquivZMod`.
- `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Qubits`, `Gate`,
  `Gate.hadamard`, `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.run`): concrete Hilbert-space
  quantum circuit semantics.
- `CslibFrontier.Computability.Circuit.Quantum.PhaseGates` (`Cslib.Quantum.Gate.controlled`,
  `Gate.pauliZ`): controlled two-qubit rotation gates `controlledRGate n`.
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `sum_smul_ket`):
  computational basis states and basis expansion used for linearity (`eval_eq_of_eq_on_ket`).
- `CslibFrontier.Foundations.Data.BitString.Basic` & `BitVec` (`Cslib.BitString.equivFin`,
  `Cslib.BitString.equivBitVec`): exact correspondence between `Fin m → Bool`, `BitVec m`, and
  unsigned integers.

### Modules

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2301_00737.QuantumGates` | `phaseR`, `controlledRGate`, `QFTGate`, `QFTCircuit`, `qftUnitary`, `qftUnitaryRev`, `eval_eq_of_eq_on_ket` |
| `Papers.arxiv_2301_00737.RotationalAbstraction` | `fracVal`, `rotAngle`, `absH` (Def. 1), `absR` (Def. 2), `qftTarget` & `SatisfiesProperty1` (Prop. 1), static wire typing & abstract execution |
| `Papers.arxiv_2301_00737.Soundness` | Concretization `γ`, gate/circuit simulation, QFT product factorization, Theorem 1 soundness & completeness, verified canonical `qftCircuit m` |
| `Papers.arxiv_2301_00737.Netlist` | Acyclic `QFTNetlist`, traced `DataChain`, binary-representation uniqueness, canonical `qftNetlist m` |
| `Papers.arxiv_2301_00737.ErrorClasses` | Lemmas 1–5, structural Theorem 1, Figure 2 examples, multiset sharpness witness |
| `Papers.arxiv_2301_00737` | Umbrella module re-exporting all five submodules |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2301_00737` |
| :--- | :--- |
| §2 QFT, `H`, and `R_n` gates (`main.tex:189-245`) | `phaseR`, `controlledRGate`, `qftUnitary`, `qftUnitaryRev`, `qftCircuit`, `qftCircuit_length`, `qftCircuit_eval_eq_qftUnitaryRev` |
| §3 First Key Idea — basis sufficiency (`main.tex:306-309`) | `eval_eq_of_eq_on_ket` |
| §3 Fractional bit-vector examples (`main.tex:328, 343-344`) | `fracVal`, `rotAngle`, `rotAngle_example_101`, `rotAngle_example_R4` |
| **Definition 1** — Abstract Hadamard Gate (`main.tex:358-364`) | `absH`, `toNat_absH`, `getLsbD_absH`, `rotAngle_absH_true`, `rotAngle_absH_false` |
| **Definition 2** — Abstract `R_n` Gate (`main.tex:374-381`) | `rotMask`, `absR`, `toNat_rotMask`, `getLsbD_rotMask`, `absR_comm`, `absR_succ_twice_eq` |
| **Property 1** — QFT Correctness Property (`main.tex:405-424`) | `qftTarget`, `SatisfiesProperty1`, `qftTarget_three_examples`, `PassesVerification` |
| **Lemma 1** — Incorrect input to an `H` gate (`main.tex:551-564`) | `lemma1_hadamard_data_input_typeError`, `lemma1_hadamard_wrong_ctrl_fails_property1`, `lemma1_wrong_hadamard_input` |
| **Lemma 2** — Incorrect input to an `R_n` gate (`main.tex:567-589`) | `lemma2_rot_data_on_ctrl_typeError`, `lemma2_rot_ctrl_on_data_typeError`, `lemma2_rot_wrong_ctrl_fails_property1`, `lemma2_rot_wrong_data_earlier_stage_fails_property1`, `lemma2_rot_wrong_data_other_wire_fails_property1`, `fig2_wrong_ctrl_example` |
| **Lemma 3** — Missing or duplicate `H` gate (`main.tex:592-610`) | `lemma3_missing_hadamard_typeError`, `lemma3_duplicate_hadamard_typeError`, `lemma3_missing_or_duplicate_hadamard`, `lemma3_netlist_missing_hadamard_typeError`, `fig2_missing_hadamard_example` |
| **Lemma 4** — Incorrect set of `R_n` gates (`main.tex:614-641`) | `lemma4_incorrect_rot_set`, `lemma4_multiset_satisfies_iff`, `lemma4_replace_two_succ_preserves_property1`, `fig2_wrong_rot_gate_example` |
| **Lemma 5** — Combination of errors (`main.tex:644-658`) | `lemma5_combination_errors_nodup`, `lemma5_combination_functional`, `netlist_multiset_cancellation_example` |
| **Theorem 1** — QFT-Rotational Abstraction Correctness (`main.tex:662-677`) | `soundness_of_passesVerification`, `theorem1_functional_error_detected`, `passesVerification_iff_eval_eq_of_wellTyped`, `theorem1_structural_correctness` |

## Formalization Notes

Two minor mathematical discrepancies in `main.tex` (`arXiv:2301.00737`)
were encountered during formalization and are resolved with explicit counterexamples and sharp
repaired statements:

1. **Rotation-doubling index in the proof of Lemma 4 (`main.tex:632`)**: The prose states that
   *"an `R_n` gate can be replaced with two `R_{n-1}` gates"*, while the immediately following
   example states the intended identity (*"`R_2` can be substituted with two `R_3` gates"*). Because
   `R_n` rotates `|1⟩` by `2π / 2^n`, doubling the rotation requires two `R_{n+1}` gates rather than
   two `R_{n-1}` gates.
   - Counterexample (concrete and abstract): `Papers.arxiv_2301_00737.phaseR_one_sq_ne_phaseR_two`
     (`phaseR 1 * phaseR 1 ≠ phaseR 2`) and `Papers.arxiv_2301_00737.absR_one_twice_ne_absR_two`.
   - Repaired identities: `Papers.arxiv_2301_00737.phaseR_succ_mul_self`
     (`phaseR (n + 1) * phaseR (n + 1) = phaseR n`), `Papers.arxiv_2301_00737.absR_succ_twice_eq`,
     and `Papers.arxiv_2301_00737.lemma4_replace_two_succ_preserves_property1`.
2. **Distinct-order hypothesis for syntactic non-cancellation in Lemma 5 (`main.tex:644-658`)**:
   The proof of Lemma 5 asserts that the effects of error classes 1–4 are disjoint and cannot
   cancel. When each qubit's data chain contains at most one `R_n` gate of each order
   `n ∈ {2, …, m}` (matching Lemma 4's phrasing *"set of `R_n` gates"*), the bit positions
   `m - 1, m - 2, …, 0` are genuinely disjoint and no cancellation is possible
   (`Papers.arxiv_2301_00737.DataChain.satisfies_qftTarget_iff_of_nodup`,
   `Papers.arxiv_2301_00737.lemma5_combination_errors_nodup`, and
   `Papers.arxiv_2301_00737.theorem1_structural_correctness`). However, in an unconstrained
   abstract netlist that allows both Boolean fanout and repeated `R_n` gates of the same order,
   syntactic errors from Lemmas 1, 2, and 4 can cancel modulo `2^m`:
   - Counterexample: `Papers.arxiv_2301_00737.netlist_multiset_cancellation_example` constructs a
     well-typed 2-qubit netlist whose qubit-0 chain applies `H(b_1)` together with two `R_2(b_0)`
     gates and three `R_2(b_1)` gates, combining errors from Lemmas 1, 2, and 4 while still
     satisfying Property 1 (`2 b_1 + 2 b_0 + 3 b_1 ≡ 2 b_0 + b_1 (mod 4)`).
   - Unconditional functional soundness: for any concrete quantum circuit `C : QFTCircuit m`
     (allowing arbitrary multisets of `R_n` gates), any combination of errors causing a functional
     discrepancy (`C.toCircuit.eval ≠ qftUnitaryRev m`) is unconditionally caught by either a type
     error or a violation of Property 1 (`Papers.arxiv_2301_00737.lemma5_combination_functional`,
     `Papers.arxiv_2301_00737.theorem1_functional_error_detected`, and
     `Papers.arxiv_2301_00737.soundness_of_passesVerification`).
