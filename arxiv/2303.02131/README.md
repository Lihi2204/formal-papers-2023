# Spacetime-Efficient Low-Depth Quantum State Preparation with Applications (`arXiv:2303.02131`)

Lean 4 formalization of *Spacetime-Efficient Low-Depth Quantum State Preparation with Applications*
(`arXiv:2303.02131`, Quantum 8, 1257 (2024)), built directly on `Cslib.Quantum` and `Mathlib`.

## Source & Attribution

- **Title**: *Spacetime-Efficient Low-Depth Quantum State Preparation with Applications*
- **Author(s)**: Kaiwen Gui, Alexander M. Dalzell, Alessandro Achille, Martin Suchara, Frederic T. Chong
- **Copyright**: Copyright © 2023 Kaiwen Gui, Alexander M. Dalzell, Alessandro Achille, Martin Suchara, Frederic T. Chong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02131 (`arXiv:2303.02131`); DOI: https://doi.org/10.22331/q-2024-02-15-1257; Quantum 8, 1257 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Every circuit acts on the genuine `Cslib.Quantum` Hilbert space `Qubits q` (`EuclideanSpace ℂ (Fin q → Bool)`) with exact unitary semantics (`Circuit.eval`, `SpacetimeCircuit.eval`), explicit layer scheduling (`SpacetimeCircuit.depth`), and exact active-window spacetime allocation (`SpacetimeCircuit.spacetimeAlloc`, Definition 1).

| Module | Paper Section(s) | Contents |
|---|---|---|
| `LayeredCircuit.lean` | Sec. 2 (Def. 1), Sec. 4 | Layered `SpacetimeCircuit q` model, active-window `spacetimeAlloc`, disjoint composition, wire embeddings, and pipelined ancilla-reuse bounds (`pipelined_ancilla_pool_bound`, `pipelined_slot_disjoint`). |
| `Gates.lean` | Sec. 2, App. A | Gate sets `gateSetU2CNOT` (`{U(2), CNOT}`) and `gateSetHSTCNOT` (`{H, S, T, CNOT}`), elementary single/two-qubit unitaries (`gateS`, `gateTdag`, `gateRy`, `gatePh`), and Pauli-X synthesis (`circuitX`). |
| `GateDecomps.lean` | App. A.2–A.5 | Exact `{H, S, T, CNOT}` decompositions for `SWAP`, `Toffoli`, `CSWAP` (Fredkin), controlled-`S`, controlled-`T`, and `{U(2), CNOT}` controlled single-qubit rotations. |
| `DiscreteSynthesis/Ops.lean`, `DiscreteSynthesis.lean` | Sec. 2, Sec. 3.3 | Exact 2-qubit Gaussian-integer Clifford+T synthesis (`exists_synthOps_prepare_gaussianState`) and constructive `O(log(1/δ))`-length single-qubit state approximation over `{H, S, T, CNOT}` (`exists_synthOps_approx_qubitState`). |
| `LowerBounds/Common.lean`, `LowerBounds/Continuous.lean`, `LowerBounds/Discrete.lean`, `LowerBounds.lean` | Sec. 2 (Thms. 1–2, App. D) | Lightcone reduction (`lightcone_reduction`), continuous `{U(2), CNOT}` depth lower bound `Ω(n)` (`depth_lb_U2CNOT`), and discrete finite-gate-set depth lower bounds `Ω(n + log(1/ε))` for `n`-qubit, bounded-degree, and all-to-all circuits (`depth_lb_discrete_n`, `depth_lb_discrete_bounded_degree`, `depth_lb_discrete_all_to_all`). |
| `Subroutines/Core.lean`, `Parallel.lean`, `CopySwap.lean`, `Flag.lean`, `SPF.lean`, `LOADFExact.lean`, `LOADF.lean`, `Subroutines.lean` | Sec. 3.1–3.2, App. A.1–A.5 | Spacetime-optimal `O(m)`-depth, `O(2^m)`-SA subroutines: `COPY`, `SWAP`, `COPY_SWAP`, `FLAG` / `FLAG†`, `SPF`, exact `{U(2), CNOT}` `CLOADF` (`cloadfExactCircuit`), and discrete `{H, S, T, CNOT}` `CLOADF` (`cloadfApproxCircuit`) with dirty-qubit preservation. |
| `SPCSP/Tree.lean`, `CSPExact.lean`, `CSPApprox.lean`, `SPCSP.lean` | Sec. 3.3, Table 2, App. A.5, A.7, C | Binary probability-amplitude tree decomposition (`treeParams`, `prod_treeAmp_eq`), linear on-path error propagation (`tree_error_linear_bound`), exact `{U(2), CNOT}` and approximate `{H, S, T, CNOT}` conditional state preparation (`cspExactCircuit`, `cspApproxCircuit`), and full `SP + CSP` state preparation (`sp_csp_exact_U2CNOT`, `sp_csp_approx_HSTCNOT`, `sp_csp_dirty_qubits_half_exact`, `sp_csp_dirty_qubits_half_approx`). |
| `MultiCopyAndApps.lean` | Sec. 4 (Eqs. 20–23), Sec. 5.2, 5.4, App. B.1–B.2 | Multi-copy parallel & staggered pipelined state preparation (`multi_copy_sp_csp_exact_parallel`, `multi_copy_sp_csp_pipelined_tradeoff`), reflection `I - 2|ψ⟩⟨ψ|` (`reflection_about_state_exact`, `reflection_about_state_sp_csp`), projector block-encoding `I - |ψ⟩⟨ψ|` (`projector_block_encoding_exact`, `projector_block_encoding_unitary`), LCU block-encoding (`lcu_block_encoding_exact`), Gram matrix block-encoding (`gram_matrix_block_encoding_exact`), and 4-qubit complex joint non-vacuity witness (`joint_nonvacuity_witness_4qubit`). |

## Main Formalized Results

1. **Exact `{U(2), CNOT}` State Preparation (`sp_csp_exact_U2CNOT`, `sp_csp_dirty_qubits_half_exact`)**:
   Prepares any complex unit `n = m + r`-qubit state `ψ` exactly in depth `≤ 336 m + 224 r + 68 = O(n)` and spacetime allocation `≤ 2448 · 2^n = O(2^n)` (under Eq. 15: `m ≤ 2^r` and `r ≤ 2^m`, automatically satisfied by the balanced split `m = ⌊n/2⌋, r = ⌈n/2⌉` for all `n ≥ 2`), preserving arbitrary dirty qubits identically.
2. **Approximate `{H, S, T, CNOT}` State Preparation (`sp_csp_approx_HSTCNOT`, `sp_csp_dirty_qubits_half_approx`)**:
   Prepares any complex unit `n`-qubit state `ψ` within any Euclidean accuracy `ε > 0` over `{H, S, T, CNOT}` in depth `O(n + log(n / ε))` and spacetime allocation `O(2^n log(n / ε))`, uncomputing all off-path tree nodes exactly so only the `O(n)` on-path synthesis ancillas accumulate error (`≤ ε`), while preserving arbitrary dirty qubits identically.
3. **Depth Lower Bounds (`depth_lb_U2CNOT`, `depth_lb_discrete_n`, `depth_lb_discrete_bounded_degree`, `depth_lb_discrete_all_to_all`)**:
   Establishes matching information-theoretic / lightcone depth lower bounds for both continuous `{U(2), CNOT}` and discrete finite gate sets across bounded-degree and all-to-all connectivity.
4. **Multi-Copy & Algorithmic Applications (`MultiCopyAndApps.lean`)**:
   Formalizes parallel and staggered pipelined `w`-copy preparation with collision-free ancilla reuse, exact Householder reflections `I - 2|ψ⟩⟨ψ|`, unitary projector block-encodings `I - |ψ⟩⟨ψ|`, LCU block-encodings, and Gram matrix block-encodings.

## Formalization Notes

- **Explicit finite-constant bounds**: Every `O(·)` depth and spacetime-allocation bound in the paper is proved with concrete explicit natural-number constants (e.g., `336 m + 224 r + 68` depth and `2448 · 2^n` spacetime allocation for exact `{U(2), CNOT}` `SP + CSP`), and all complex amplitudes (including relative phases) are handled directly via `RY` + `RZ` / `Ph` (Appendix C) rather than restricting to real-valued states.
- **Constructive Clifford+T synthesis**: Rather than axiomatizing Solovay–Kitaev or Ross–Selinger synthesis, `DiscreteSynthesis.lean` gives a self-contained constructive proof using 2-qubit Gaussian-integer exact synthesis (`ℤ[i] / 2^(k/2)`) over `{H, S, T, CNOT}` with 1 clean synthesis ancilla (`B_0`), whose exact off-path adjoint uncomputation in `CSPApprox.lean` ensures the linear `r · δ` error bound (`tree_error_linear_bound`).
- **Joint non-vacuity**: `joint_nonvacuity_witness_4qubit` instantiates exact `{U(2), CNOT}`, approximate `{H, S, T, CNOT}`, and multi-copy state preparation simultaneously on the explicit entangled complex 4-qubit unit state `(|0000⟩ + i|0101⟩ + |1010⟩ - |1111⟩) / 2` (`witnessComplexState4`).
