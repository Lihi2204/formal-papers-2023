# Formalization of *Intermediate-qudit assisted Improved quantum algorithm for string matching with an Advanced Decomposition of Fredkin gate*

Lean 4 (`v4.36.0`) formalization of Amit Saha and Om Khanna, *Intermediate-qudit assisted Improved quantum algorithm for string matching with an Advanced Decomposition of Fredkin gate* (`arXiv:2304.03050`).

All formalizable compiled mathematical definitions, circuit constructions, correctness theorems, worked-example calculations, and complexity comparisons (§§1–4.3, Tables 1–3, Figs. 1–7) are proved unconditionally under standard Lean axioms with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Intermediate-qudit assisted Improved quantum algorithm for string matching with an Advanced Decomposition of Fredkin gate*
- **Author(s)**: Amit Saha, Om Khanna
- **Copyright**: Copyright © 2023 Amit Saha, Om Khanna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.03050 (`arXiv:2304.03050`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered**: All mathematical constructions and claims in the compiled source `main.tex` across Sections 1–4.3, including:
  - Intermediate-qutrit Toffoli decomposition (§2.2, Fig. 3),
  - Zero-ancilla logarithmic-depth binary-tree intermediate-ququart multi-controlled Toffoli (MCT) decomposition (§2.3, Fig. 4),
  - Proposed intermediate-qutrit Fredkin gate decomposition with 2 binary CNOTs, 3 ternary CNOTs, 0 T gates, and depth 5 (§3.1, Fig. 5),
  - Parallel controlled cyclic-shift operator with two-reflection SWAP layers, balanced CNOT fan-out tree, and explicit 3-layer halving cyclic shift on `N = 8` (§3.2 Step 3, Fig. 6),
  - Complete 5-step quantum string-matching circuit (§3.2, Fig. 7), exact phase-kickback intertwining with `Cslib.Quantum.phaseOracle`, and Grover amplitude-amplification theorems via `CslibFrontier.Computability.QueryComplexity.Quantum.Grover`,
  - Worked example `N = 8, M = 5` (`ABCDEFGH` / `CDEFG` and concrete binary instance with exact single-iteration certainty, §3.2),
  - Query, parallel time-depth, space, and circuit-cost analyses and comparisons against Niroula & Nam (`\cite{string}`) (Tables 1–3, §§4.1–4.3).
- **Outside formal proof scope**: Section 4.4 (`main.tex:538-548`) presents a qualitative decoherence/crosstalk discussion and refers to a numerical simulation plot (`Fig. \ref{comp}`, `compare.png`, not bundled in the source archive) without a closed-form mathematical theorem; Section 4.4 is therefore not formalized.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating quantum state spaces or Grover search:

- **CSLib (`Cslib.Quantum`)**: `Qubits`, `Gate`, `ket`, `unitaryEquiv`, `pauliX`, `hadamard`, `phaseT`, `cnot`, `toffoli`, `State`, `phaseOracle`, `run`, `regProb`.
- **cslib-frontier (`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`)**: `uniform`, `diffusion`, `grover`, `groverAngle`, `searchAngle`, `grover_success`, `regProb_run_grover`, `run_grover_of_weight`.
- **Mathlib**: `EuclideanSpace`, `Matrix.unitaryGroup`, `Equiv.Perm`, `Asymptotics.IsBigO`, `Real.log`, `Real.arcsin`, `Nat.log`, `Nat.clog`.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2304_03050.QuditSpaces` | `d`-level qudit Hilbert space `Qudits d n`, qubit-to-qudit embedding `bitToQuditIsometry`, `RealizesQubitUnitary`, lifted single-qubit unitaries, and binary/ternary/quaternary CNOT permutations. |
| `Papers.arxiv_2304_03050.LayeredCircuits` | Parallel layered circuit model (`ElemGate`, `PlacedElemGate`, `Layer`, `LayeredCircuit`), unitary semantics (`eval`), `depth`, `gateCount`, `cnotCount`, `ternaryCNOTCount`, `quaternaryCNOTCount`, `tGateCount`, wire embedding (`mapWires`), and circuit `inverse`. |
| `Papers.arxiv_2304_03050.QuditGates` | Intermediate-qutrit Toffoli (§2.2), proposed intermediate-qutrit Fredkin gate (§3.1), zero-ancilla logarithmic-depth intermediate-ququart MCT (§2.3), and the quaternary CNOT lower-bound witness. |
| `Papers.arxiv_2304_03050.CyclicShift` | Two-reflection parallel SWAP decomposition, balanced binary CNOT fan-out tree, parallel intermediate-qutrit Fredkin layer, controlled cyclic shift circuit (§3.2 Step 3), and 3-layer halving shift on `N = 8` (Fig. 6). |
| `Papers.arxiv_2304_03050.StringMatching` | 5-step string-matching circuit (§3.2), `stringMatchPhaseOracleCircuit`, linear isometry `smStateFiber` intertwining with `Cslib.Quantum.phaseOracle`, Grover amplification theorems, and non-degenerate witness. |
| `Papers.arxiv_2304_03050.WorkedExample` | Symbolic `ABCDEFGH` / `CDEFG` trace (`main.tex:413-453`), exact `groverAngle 4 = π / 6`, `groverIterations_four = 1`, `workedExample_exact_certainty`, and concrete binary end-to-end instantiation. |
| `Papers.arxiv_2304_03050.Complexity` | Query, time-depth, space, and gate-cost theorems (Tables 1–3, §§4.1–4.3) and compiling witnesses for `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Primary Lean Declaration(s) (`Papers.arxiv_2304_03050.*`) |
| :--- | :--- |
| §2.2 Intermediate-qutrit Toffoli (`main.tex:256-274`, Fig. 3) | `qutritToffoliCircuit`, `qutritToffoli_realizes_toffoli`, `qutritToffoli_intermediate_qutrit_iff`, `qutritToffoli_depth`, `qutritToffoli_ternaryCNOTCount`, `qutritToffoli_tGateCount` |
| §2.3 Intermediate-ququart MCT (`main.tex:278-295`, Fig. 4) | `ququartMCTCircuit`, `ququartMCT_realizes_mct`, `ququartMCT_gateCount`, `ququartMCT_depth_le`, `ququartMCT_tGateCount`, `ququartMCT_eight_qubit_summary` |
| §3.1 Proposed intermediate-qutrit Fredkin gate (`main.tex:300-321`, Fig. 5) | `fredkinGate`, `fredkin_eq_cnot_toffoli_cnot`, `qutritFredkinCircuit`, `qutritFredkin_realizes_fredkin`, `fredkin_cost_improvement` |
| §3.2 Step 1–2 Encoding & uniform superposition (`main.tex:339-360`) | `encodeTextPatternCircuit`, `encodeTextPattern_eval_ket`, `hadamardInitCircuit`, `stringMatchInit_eq_smStateFiber_uniform` |
| §3.2 Step 3 Cyclic shift operator & Fig. 6 (`main.tex:362-384`) | `controlledCyclicShiftCircuit`, `controlledCyclicShift_eval_ket`, `controlledCyclicShift_depth_le`, `halvingShift8`, `halvingShift8_eq_shiftStringLeft_one` |
| §3.2 Step 4 XOR comparison (`main.tex:385-394`) | `xorCompareLayer`, `xorCompareLayer_eval_ket`, `xorMatches_iff_isMatchAt`, `mismatchCount_eq_zero_iff` |
| §3.2 Step 5 Zero-ancilla Grover oracle & amplification (`main.tex:396`, Fig. 7) | `zeroAncillaGroverOracleCircuit`, `stringMatchPhaseOracleCircuit`, `stringMatchPhaseOracle_intertwines_cslib_phaseOracle`, `stringMatch_grover_success`, `stringMatch_grover_prob`, `stringMatch_grover_multi_match`, `stringMatch_nondegenerate_witness` |
| §3.2 Worked example `N = 8, M = 5` (`main.tex:413-486`) | `exampleChars_halvingShift_steps`, `exampleChars_unique_match_at_two`, `groverAngle_four`, `groverIterations_four`, `workedExample_exact_certainty`, `exampleBin_end_to_end` |
| §4.1, Table 1 Query & time complexity (`main.tex:187-202, 493-495`) | `queryComplexity_isBigO`, `queryComplexity_dominates_sqrt_N`, `oracleDepth_real_bound`, `totalTimeDepth_bound`, `timeComplexity_dominates_baseline` |
| §4.2, Table 2 Space complexity (`main.tex:497-512`) | `spaceComplexity_table2` |
| §4.3, Table 3 Circuit cost (`main.tex:515-536`) | `fredkin_cost_improvement`, `circuitCost_table3` |

## Formalization Notes

1. **Binary-tree MCT depth phrasing (`main.tex:295`, `arXiv:2304.03050`)**: Section 2.3 writes that the binary-tree MCT circuit depth "is exponential in $n$" immediately before describing the same circuit's "logarithmic depth optimization." The binary-tree construction achieves logarithmic depth `≤ 4 * Nat.log 2 (n - 1) + 1`, which is strictly subexponential (`< 2 ^ n`) for every `n ≥ 5`. Compiling witnesses under standard Lean axioms: `Papers.arxiv_2304_03050.ququartMCT_depth_le` and `Papers.arxiv_2304_03050.mct_depth_strictly_subexponential`.
2. **Quaternary CNOT count split at `n = 5` (`main.tex:295`, `arXiv:2304.03050`)**: Section 2.3 states that the `n`-qubit intermediate-ququart MCT uses at most `2n - 3` generalized CNOT gates (`n + 1` ternary and `n - 4` quaternary CNOT gates). While the total gate count `2n - 3` holds for all `n ≥ 2` (`Papers.arxiv_2304_03050.ququartMCT_gateCount`), evaluating `n - 4` at `n = 5` yields `1` quaternary CNOT gate. Any reversible ququart gate list starting and ending in the qutrit subspace `{0, 1, 2}^n` that genuinely visits level `|3⟩` requires at least `2` quaternary CNOT gates (at least one to enter `|3⟩` and one to uncompute back into `{0, 1, 2}^n`). Compiling witnesses under standard Lean axioms: `Papers.arxiv_2304_03050.quaternaryCNOTCount_ge_two_of_visits_level_three`, `Papers.arxiv_2304_03050.five_qubit_mct_quaternary_ge_two`, and the sharpness/non-vacuity witness `Papers.arxiv_2304_03050.quaternaryCNOTCount_ge_two_witness`.
3. **Table 3 gate-count typography (`main.tex:525-535`, `arXiv:2304.03050`)**: In Table 3 (`main.tex:528`), the factor `\times 2 \sqrt{N - M + 1}` is printed twice in the quaternary CNOT row; `main.tex:527` writes `(M - 1) \log M` whereas `main.tex:535` writes `(M + 1) \log M`, while the `(M + 1)`-qubit intermediate-ququart MCT itself has total gate count `2M - 1` (`O(M)`) with logarithmic depth `O(\log M)` (`Papers.arxiv_2304_03050.ququartMCT_gateCount`, `Papers.arxiv_2304_03050.ququartMCT_depth_le`). The proved zero-T-gate per-oracle gate counts of our explicit binary-decomposed circuit are established in `Papers.arxiv_2304_03050.circuitCost_table3`.
