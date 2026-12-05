# Asymptotically Optimal Synthesis of Reversible Circuits (`arXiv:2302.06074`)

Lean 4 (`v4.36.0`) formalization of Xian Wu and Lvzhou Li, *"Asymptotically optimal synthesis of reversible circuits"* (`arXiv:2302.06074`), proving all definitions, lemmas, remarks, worked examples, and main theorems of the paper unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymptotically optimal synthesis of reversible circuits*
- **Author(s)**: Xian Wu, Lvzhou Li
- **Copyright**: Copyright © 2023 Xian Wu and Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.06074 (`arXiv:2302.06074`); DOI: https://doi.org/10.1016/j.ic.2024.105235
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

All quantum states, unitary gates, placed gates, circuits, matrix semantics, and measurement distributions reuse the canonical `Cslib.Quantum` framework from `CslibFrontier.Computability.Circuit.Quantum.{Basic,PhaseGates}`:
- `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`
- `Cslib.Quantum.ket`, `Cslib.Quantum.place`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.Circuit.IsOver`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Circuit.matrix`, `Cslib.Quantum.Circuit.measure`
- `Cslib.Quantum.Gate.{not, cnot, toffoli, hadamard, pauliZ, phaseT, controlled, ofPerm, ofInvolutive}`

## Module Structure

All declarations live inside `namespace Papers.arxiv_2302_06074` and are exported via `Papers/arxiv_2302_06074.lean`:

- `Papers/arxiv_2302_06074/Defs.lean`: gate definitions (`gatePhase`, `gateS`, `gateV`, `gateRz`, `gateRx`, `gateRy`), gate libraries (`mainGateLibrary`, `sec4GateLibrary`), exact and up-to-global-phase circuit realization (`ComputesPerm`, `ComputesPermUpToPhase`), changed set `S_P` (Definition 1), linear reversible functions (Definition 2), `C^m NOT` and general `C^m NOT` gates (Definitions 3–4), and **Lemma 2**.
- `Papers/arxiv_2302_06074/LinearSynthesis.lean`: self-contained Patel–Markov–Hayes (2008) proof of `O(n^2 / log n)` CNOT synthesis for `GL(n, F_2)` (**Lemma 3**).
- `Papers/arxiv_2302_06074/LowerBound.lean`: 1-gate circuits (Definition 5), Shende–Prasad–Markov–Hayes `Ω(2^n n / log n)` worst-case counting lower bound (**Lemma 6**), and polynomial 1-gate counts (**Remarks 1–2**).
- `Papers/arxiv_2302_06074/MultiControlled.lean`: 5-gate, 7-gate, and 25-gate Clifford+T Toffoli decompositions and Barenco Lemmas 7.2–7.3 linear-cost `C^m NOT` synthesis (**Lemma 4**, `m ≤ n - 2`).
- `Papers/arxiv_2302_06074/FullControlSwap.lean`: Barenco Lemma 7.5 zero-ancilla `C^{n-1} NOT` synthesis (**Lemma 4**, `m = n - 1`) over `mainGateLibrary n` (exact) and `sec4GateLibrary` (up to global phase), and `O(n^2)` two-state swap (**Lemma 5**).
- `Papers/arxiv_2302_06074/MatrixSelection.lean`: inverse-closed core sublibrary `mainCoreGateLibrary`, independent-pair selection (**Lemma 7**), upper-triangular reduction (**Lemma 8**), Toffoli + linear reduction to `I` (**Lemma 9**), and `O(n^2 / log n)` `P_e` circuit construction (**Lemma 10**).
- `Papers/arxiv_2302_06074/OptimalSynthesis.lean`: target basis states `yVec`, `P_{map}` circuit construction, iterative main-swap reduction (**Theorem 11**), main `O(2^n n / log n)` synthesis (**Theorem 1**), `n ≤ 1` companion, and the `n = 8, m = 2` worked example.
- `Papers/arxiv_2302_06074/RestPartBlocks.lean`: distinct-pair selection (**Lemma 12**), Section 4 `P_e`, batched groups-of-16 `P_{map}`, and the single-iteration step `sec4_step_blocks`.
- `Papers/arxiv_2302_06074/RestPart.lean`: determinant obstruction on `sec4GateLibrary` (`n ≥ 4`), the `2^{n/2 - 1} (4n + 64 log n + O(1))` rest-part synthesis theorem (**Theorem 13**) over both `sec4GateLibrary` and `mainGateLibrary n`, and the `n = 8, m = 3` worked example.

## Source-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2302_06074.*`) |
| :--- | :--- |
| Theorem 1 (Section 1.4, Main Theorem) | `optimal_reversible_synthesis`, `optimal_reversible_synthesis_le_one` |
| Remark 1 (Section 1.4) | `mainGateLibrary`, `gateV_pow_two_pow`, `mainGateLibrary_oneGate_poly` |
| Definition 1 (Section 2) | `changedSet`, `mem_changedSet_iff`, `mem_changedSet_iff_eval_ne` |
| Lemma 2 (Section 2) | `fix_zero_with_not_gates` |
| Definition 2 (Section 2) | `IsLinearReversible`, `permOfGL`, `isLinearReversible_iff_exists_gl` |
| Lemma 3 (Section 2) | `patel_markov_hayes_gl`, `linear_reversible_synthesis`, `cnot_synthesis_gl_le_one` |
| Definition 3 (Section 2) | `mcnotPerm`, `mcnotPerm_apply` |
| Lemma 4 (Section 2) | `mcnot_cost_linear_main`, `generalMcnot_cost_linear_main`, `mcnot_cost_full_main`, `generalMcnot_cost_full_main`, `toffoli_cliffordT_synthesis`, `generalMcnot_cost_half_sec4`, `generalMcnot_cost_linear_sec4`, `generalMcnot_cost_full_sec4` |
| Definition 4 (Section 2) | `generalMcnotPerm`, `generalMcnotPerm_apply` |
| Lemma 5 (Section 2) | `swap_two_states_main`, `swap_two_states_sec4` |
| Definition 5 (Section 2) | `OneGateCircuit` |
| Lemma 6 (Section 2) | `worst_case_lower_bound` |
| Remark 2 (Section 2) | `poly_one_two_qubit_oneGate_poly`, `worst_case_lower_bound_with_poly_ancillas` |
| Lemma 7 (Section 3) | `select_uv_matrices` |
| Lemma 8 (Section 3) | `IsVPrimeMatrix`, `construct_R1_upper_triangular` |
| Lemma 9 (Section 3) | `transform_V'_to_identity` |
| Lemma 10 (Section 3) | `construct_Pe_circuit` |
| Theorem 11 (Section 3) | `yVec`, `construct_Pmap_circuit`, `main_swap_reduction` |
| Worked Example (`n = 8, m = 2`, Section 3) | `workedExamplePerm`, `worked_example_n8` |
| Lemma 12 (Section 4) | `select_distinct_pairs` |
| Theorem 13 (Section 4) | `sec4GateLibrary_det_eq_one`, `odd_perm_not_exact_sec4`, `odd_perm_sec4_obstruction_witness`, `rest_part_synthesis_sec4`, `rest_part_synthesis_sec4_log2`, `rest_part_synthesis_main` |
| Section 4 Worked Example (`n = 8, m = 3`) | `worked_example_sec4_pmap_n8` |

## Formalization Notes

1. **Global phase in Section 4 over `sec4GateLibrary` (Theorem 13, `arXiv:2302.06074`)**:
   On `n ≥ 4` qubits, every elementary gate in the comparison library `sec4GateLibrary = {NOT, CNOT, H, controlled-V_1, R_x(θ), R_y(θ), R_z(θ)}` embeds into `U(2^n)` with determinant `1` (each 1-qubit gate has `det ∈ {1, -1}` raised to the even power `2^{n-1}`, `CNOT` has `det = -1` raised to `2^{n-2}`, and `controlled-V_1` has `det = i` raised to `2^{n-2}`, which is a multiple of `4` for `n ≥ 4`). This is proved in `Papers.arxiv_2302_06074.sec4GateLibrary_det_eq_one`. Consequently, no circuit over `sec4GateLibrary` on `n ≥ 4` qubits can equal the permutation matrix of an odd permutation such as a single transposition `Equiv.swap a b` (`a ≠ b`) with exact global phase `1` (`Papers.arxiv_2302_06074.odd_perm_not_exact_sec4`), even though such permutations satisfy all standing and local hypotheses of Theorem 13 (`|S_f| = 2 ≤ 2^{n/2 - 1}`, witnessed explicitly on `n = 4` qubits by `Papers.arxiv_2302_06074.odd_perm_sec4_obstruction_witness`). As is standard in quantum circuit synthesis, Theorem 13 holds up to global phase over `sec4GateLibrary` (`ComputesPermUpToPhase`, which implies exact deterministic computational-basis measurement `C.measure x = PMF.pure (f x)` via `ComputesPermUpToPhase.measure_eq_pure`), proved in `Papers.arxiv_2302_06074.rest_part_synthesis_sec4` (and `Papers.arxiv_2302_06074.rest_part_synthesis_sec4_log2` for base-2 logarithm). Over the paper's main library `mainGateLibrary n` (where `controlled-V_{n-2}` has determinant `-1` on `n` qubits), the same `2^{n/2 - 1} (4n + 64 log n + C)` bound also holds with exact global phase `1` (`Papers.arxiv_2302_06074.rest_part_synthesis_main`).

2. **Public conclusion of Lemma 8 (`construct_R1_upper_triangular`)**:
   In `Papers/arxiv_2302_06074/MatrixSelection.lean`, `Papers.arxiv_2302_06074.construct_R1_upper_triangular` proves `∀ j : Fin M, (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ U j = Pi.single ⟨j.val, ...⟩ (1 : ZMod 2)` (i.e., `R₁ U = I`) internally as `hR₁U`, while exposing `R₁ V = V'` and `IsVPrimeMatrix M V'` in its public conclusion as required by downstream Lemmas 9–10 (`transform_V'_to_identity` and `construct_Pe_circuit`).
