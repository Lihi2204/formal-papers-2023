# Simulating Noisy Quantum Circuits for Cryptographic Algorithms (`arXiv:2306.02111`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical quantum-circuit, Hidden Shift algorithm, and
depolarizing-noise models in Sahay Harshvardhan, Sanil Jain, James E. McClure, Caleb McIrvin, and
Ngoc Quy Tran, *Simulating Noisy Quantum Circuits for Cryptographic Algorithms* (`arXiv:2306.02111`).

All definitions and theorems live inside `namespace Papers.arxiv_2306_02111` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of
canonical `CslibFrontier` and `Mathlib` quantum-circuit, Pauli-twirl, Hadamard-transform, and
density-matrix carriers. Empirical hardware benchmarks from Section 4 (NVIDIA DGX A100 execution
times and 30-trial Cirq accuracy plots) and background cryptographic literature surveys in Sections
1–2 are non-formal empirical/expository material; the mathematical circuit constructions of
Sections 3.2–3.4 and the analytical noise-decay laws underlying Section 4 are formalized in full.

## Source & Attribution

- **Title**: *Simulating Noisy Quantum Circuits for Cryptographic Algorithms*
- **Author(s)**: Sahay Harshvardhan, Sanil Jain, James E. McClure, Caleb McIrvin, Ngoc Quy Tran
- **Copyright**: Copyright © 2023 Sahay Harshvardhan, Sanil Jain, James E. McClure, Caleb McIrvin, Ngoc Quy Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.02111 (`arXiv:2306.02111v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Formalized Results

| Source section / equation (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §3.2 (`main.tex:309–311`), §4 (`main.tex:408`): `2^Q` state dimension (`2^10 = 1024`), unitarity | `Papers/arxiv_2306_02111/GHZ.lean` | `qubitState_card`, `qubitState_card_ten`, `circuit_preserves_norm` |
| §3.2 Eq. (1)–(2) (`main.tex:316–330`): Hadamard `H` and CNOT `CX` gates | `Papers/arxiv_2306_02111/GHZ.lean` | `hadamardGate`, `cnotGate`, `hadamard_entries`, `hadamard_unitary_and_involutive`, `cnot_entries`, `cnot_unitary_and_involutive` |
| §3.2 Eq. (3) (`main.tex:332–338`): `n`-qubit & 3-qubit GHZ circuit, measurement probabilities, entanglement | `Papers/arxiv_2306_02111/GHZ.lean` | `ghzState`, `ghzCircuit`, `ghzCircuit3`, `run_ghzCircuit`, `run_ghzCircuit3`, `measure_ghzCircuit_allFalse`, `measure_ghzCircuit_allTrue`, `measure_ghzCircuit_other`, `partialTraceRight_pureState_ghzSplit`, `ghzSplit_not_prodState` |
| §3.3 (`main.tex:340–360`): 7-step Hidden Shift algorithm & bent-function correctness | `Papers/arxiv_2306_02111/HiddenShift.lean` | `hadamardAll`, `phaseOracleMap`, `hiddenShiftState`, `hiddenShiftState_apply`, `IsBentWithDual`, `IsSelfDualBent`, `hiddenShiftState_eq_ket_of_bent`, `hiddenShift_measure_eq_one_of_bent`, `hiddenShiftState_eq_ket_of_selfDualBent` |
| §3.3 (`main.tex:345–360`): Canonical `2m`-qubit self-dual bent family & gate-level circuit | `Papers/arxiv_2306_02111/HiddenShift.lean` | `innerProductBent`, `isSelfDualBent_innerProductBent`, `hiddenShiftCircuit`, `run_hiddenShiftCircuit`, `measure_hiddenShiftCircuit`, `hiddenShift_nonvacuity` |
| §3.4 (`main.tex:368–382`): Pauli matrices, single-qubit & `n`-qubit depolarizing channels, CPTP | `Papers/arxiv_2306_02111/DepolarizingNoise.lean` | `pauli_entries`, `pauli_unitary_and_hermitian`, `depolarizing1`, `depolarizingChannel`, `depolarizingChannelWithRef`, `depolarizingChannel_eq_convex`, `depolarizingChannel_fin1_eq_depolarizing1`, `trace_depolarizingChannel`, `isDensityMatrix_depolarizingChannel`, `isDensityMatrix_depolarizingChannelWithRef` |
| §3.4 (`main.tex:372–384`) & §4 (`main.tex:413–423`): Boundary points, unitary covariance, time-sliced noisy Hidden Shift accuracy, wire-wise local noise decay | `Papers/arxiv_2306_02111/DepolarizingNoise.lean` | `depolarizingChannel_zero`, `depolarizingChannel_completely_depolarizing`, `depolarizingChannel_conj_unitary`, `evalNoisySlices`, `evalNoisySlices_eq`, `hiddenShiftSlices`, `noisyHiddenShift_successProb`, `noisySuccessProb_antitone_p`, `noisySuccessProb_antitone_d`, `noisySuccessProb_strictAnti_d`, `tendsto_noisySuccessProb_atTop`, `noisySuccessProb_one_strictAnti_n`, `localDepolarizing`, `isDensityMatrix_localDepolarizing`, `localDepolarizing_pureState_ket_diag`, `localDepolarizing_survival_strictAnti_n`, `localDepolarizing_survival_strictAnti_p` |

### Upstream `CslibFrontier` Carriers Reused

- **Quantum circuits & gates**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.cnotMatrix`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.controlled`, `Cslib.Quantum.Gate.pauliZ` (`CslibFrontier.Computability.Circuit.Quantum.{Basic,GateMatrix,PhaseGates}`).
- **Hadamard transform, Pauli strings, measurement & density matrices**: `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.hadamardTransform`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliString`, `Cslib.Quantum.sum_pauliTwirl`, `Cslib.Quantum.sum_pauliTwirl_kronecker_one`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.prodState` (`CslibFrontier.Foundations.Quantum.{Measurement,Bipartite,DensityMatrix,Pauli,Clifford,PauliTwirl,HadamardTransform}`).

## Formalization Notes

Four points in the compiled text of `arXiv:2306.02111` (`main.tex`)
require explicit clarification in Lean; each is accompanied by a compiling witness theorem proved
under standard Lean axioms:

1. **GHZ Hadamard placement (§3.2, `main.tex:332`)**: The prose describes constructing the GHZ
   circuit *"by applying the Hadamard gate to each qubit, followed by a series of CNOT gates"*. In
   the standard GHZ circuit, Hadamard is applied only to qubit `0` before the CNOT cascade
   (`ghzCircuit`, `run_ghzCircuit3`). Applying Hadamard to all three qubits before `CNOT(0, 1)` and
   `CNOT(1, 2)` leaves the uniform superposition `|+⟩^{⊗ 3}` invariant rather than preparing
   `(|000⟩ + |111⟩) / √2`, as verified by `Papers.arxiv_2306_02111.hadamardAllThenCnot3_run_apply`
   and `Papers.arxiv_2306_02111.hadamardAllThenCnot3_ne_ghzState3`.
2. **Bent-function hypothesis for the 7-step Hidden Shift algorithm (§3.3, `main.tex:343, 351–360`)**:
   The 7-step outline omits the requirement that `g` be a bent Boolean function with dual `gDual`
   (and self-dual bent `gDual = g` when Step 5 queries `O_g` directly, as in the canonical
   inner-product benchmark `innerProductBent m`). Without this assumption, the 7-step circuit does
   not recover `s`: for constant `g ≡ 0` and any `n ≥ 1`, the final state reduces to
   `H^{⊗ n} |0^n⟩` and measures every `s` with uniform probability `2⁻ⁿ < 1`, as verified by
   `Papers.arxiv_2306_02111.hiddenShift_fails_zero_fn`.
3. **Summation index in the `n`-qubit depolarizing channel (§3.4, `main.tex:369`)**: Equation (4)
   writes `\frac{p}{4^n - 1} \sum_i^{n-1} P_i \rho P_i` with upper limit `n - 1` instead of summing
   over all `4^n - 1` non-identity `n`-qubit Pauli strings (confirmed by the normalization factor
   `4^n - 1` and the `n = 1` specialization with `p / 3` over `{σ_X, σ_Y, σ_Z}` at `main.tex:382`).
   Taking only a single term (`n - 1 = 0` at `n = 1`) with weight `p / 3` fails trace preservation
   for every `p ≠ 0`, as verified by `Papers.arxiv_2306_02111.literal_eq4_not_trace_preserving`.
4. **Completely depolarizing parameter (§3.4, `main.tex:373`)**: The prose remarks that `p = 1`
   corresponds to output determined entirely by noise. For the `n`-qubit depolarizing channel
   `depolarizingChannel p`, complete depolarization (`D_p(ρ) = 2⁻ⁿ I`, independent of `ρ`) occurs
   at `p = (4^n - 1) / 4^n` (`p = 3/4` for `n = 1`, proved in
   `Papers.arxiv_2306_02111.depolarizingChannel_completely_depolarizing`). At `p = 1` with
   `n = 1`, the channel applies a uniform non-identity Pauli gate and maps `|0⟩⟨0|` to
   `diag(1/3, 2/3) ≠ (1/2) I`, as verified by
   `Papers.arxiv_2306_02111.depolarizing1_one_ket_false_ne_maxMixed`.
