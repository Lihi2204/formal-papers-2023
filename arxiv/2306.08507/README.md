# Qubit Efficient Quantum Algorithms for the Vehicle Routing Problem on NISQ Processors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, algebraic reductions, quantum-mechanical identities, qubit-count optimality bounds, and encoding properties in *Qubit efficient quantum algorithms for the vehicle routing problem on NISQ processors* (`arXiv:2306.08507`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Qubit efficient quantum algorithms for the vehicle routing problem on NISQ processors*
- **Author(s)**: Ioannis D. Leonidas, Alexander Dukakis, Benjamin Tan, Dimitris G. Angelakis
- **Copyright**: Copyright © 2023 Ioannis D. Leonidas, Alexander Dukakis, Benjamin Tan, Dimitris G. Angelakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.08507 (`arXiv:2306.08507v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic derivations, quantum-mechanical identities, combinatorial counts, and theoretical encoding properties across Sections 2–6 and 8–9 of `arXiv:2306.08507` (including the worked 14-destination, 4-route example in Fig. 1 and the hardware-efficient ansatz circuit in Fig. 2). The empirical simulation and quantum-hardware benchmark studies (Pennylane, IBMQ, IonQ, Rigetti, ADAM optimizer trajectories, and Gurobi solver timings plotted in Figs. 3–6 and discussed in Sections 7–8) are experimental observations outside formal proof scope.

All declarations live inside `namespace Papers.arxiv_2306_08507`, building directly on canonical `Mathlib` and `CslibFrontier` carriers (`Digraph`, `Matrix`, `PMF`, `NormedSpace.exp`, `Cslib.BitString.bitVal`, `Cslib.BitString.signVal`, `Cslib.BitString.indexBits`, `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.prodState`, `Cslib.Quantum.pureState`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.Gate`, and `Cslib.Quantum.Circuit`).

## Modules and Main Results

### `Papers/arxiv_2306_08507/VRPTW.lean` (Sections 2 & 6.1)

- `VRPTWInstance`, `IsValidRoute`, `routeCost`, `nodeIncidence`, `incidenceMatrix`: directed network model (`Digraph (Option Cust)` with depot `none` and customer time windows `[a_i, b_i]`), recursive effective arrival times `T_{i_{p+1}} = max(a_{i_{p+1}}, T_{i_p} + t_{i_p, i_{p+1}})`, route costs `c_r`, and incidence indicators `δ_{i,r}` (`main.tex:94-112`).
- `depot_incidence_eq_one`, `sum_depot_incidence_eq_card_selected`: every valid route visits the depot (`δ_{0,r} = 1`), so the optional vehicle-count sum `∑_r δ_{0,r} x_r` equals the number of selected routes (`main.tex:125-128`).
- `SimpleCustomerRoute`, `card_simpleCustomerRoute_eq`: exact combinatorial route count `R_max = ∑_{i=1}^N N! / (N - i)!` on a fully connected `N`-customer network (`main.tex:366`).
- `vrptwQuboMatrix`, `vrptwQuboMatrix_isSymm`, `vrptwPenalizedCost_expanded`, `vrptwPenalizedCost_matrixForm`, `vrptwPenalizedCost_eq_quboCost_add`: algebraic expansion, matrix-vector form, symmetry of `A = diag(c) + ρ δᵀ δ - diag(2 ρ 1ᵀ δ)`, and exact reduction `F(x) = xᵀ A x + ρ N` on `{0, 1}^R` (`main.tex:373-399`).
- `vrptw_feasible_diameter_le`, `vrptw_spectral_gap`, `vrptw_qubo_min_of_ge_sum_abs`, `vrptw_qubo_minimizer_iff_of_gt_sum_abs`, `vrptw_penalty_equality_infeasible_tie`: feasible-infeasible spectral separation (`main.tex:527`) and exact equivalence of VRPTW optima and QUBO minimizers (`main.tex:376`).

### `Papers/arxiv_2306_08507/IsingAndAlgorithms.lean` (Sections 3 & 4)

- `sigmaZ`, `sigmaX`, `isingHamiltonian`, `isingHamiltonian_eq_diagonal`, `isingHamiltonian_isHermitian`, `isingHamiltonian_mulVec_ket`: Ising Hamiltonian `H_Ising = (1/4) ∑_{k,l} A_{kl} (I - σ_z^(k))(I - σ_z^(l))` is diagonal in the computational basis with eigenvalues `xᵀ A x` (`main.tex:158-162`).
- `fullEncodingCost`, `expect_isingHamiltonian_eq_fullEncodingCost`, `expect_isingHamiltonian_eq_measure_sum`, `isingHamiltonian_ground_state_support`, `isingHamiltonian_unique_ground_state`: equivalence of `⟨ψ| H_Ising |ψ⟩` with classical expected QUBO cost under Born-rule probabilities `|α_x|²`, and ground-state correspondence with QUBO minimizers (`main.tex:162-179`).
- `mixingHamiltonian`, `annealingHamiltonian`, `annealingHamiltonian_start`, `annealingHamiltonian_end`, `mixingHamiltonian_mulVec_plusState`, `mixingHamiltonian_mulVec_minusState`, `expect_mixingHamiltonian_ge_neg`: quantum annealing Hamiltonian schedule (`main.tex:191-197`) and ground-state characterization of `H_0 = ∑_i σ_x^(i)`.
- `expNegIHermitian_mem_unitaryGroup`, `qaoaCostUnitary`, `qaoaCostUnitary_eq_diagonal`, `qaoaMixerUnitary`, `qaoaState`, `norm_qaoaState`: unitarity and norm preservation of QAOA layers (`main.tex:213-217`).
- `ryGate`, `hardwareEfficientCircuit`, `norm_hardwareEfficientCircuit_run`: hardware-efficient variational ansatz circuit (Hadamard layer plus `L` layers of CNOT chains and `R_y(θ)` rotations; Fig. 2, `main.tex:203-208`).
- `qaeAnsatz`, `qaeOverlapD`, `qaeOverlapE`, `qaeOverlapE_isHermitian`, `qaeOverlapD_isHermitian`, `qae_norm_sq_eq`, `qae_expect_eq`, `qae_real_transpose`, `qae_transpose_complex_counterexample`: QAE overlap-matrix identities (`main.tex:266-286`).

### `Papers/arxiv_2306_08507/MinimalEncoding.lean` (Sections 5, 6.2 & 8)

- `systematicQubits`, `minimalEncodingQubits`, `fullEncodingQubits`, `minimalEncodingQubits_le_systematicQubits`, `minimalEncodingQubits_lt_fullEncodingQubits`, `paper_instance_qubit_counts`: proof that minimal encoding (`n_a = 1`, `n_q = 1 + ⌈log₂ n_c⌉`) minimizes total qubit count across all systematic encodings (`main.tex:295-298, 320`), plus exact counts for `n_c ∈ {4, 11, 16, 128, 3964}` (`main.tex:135, 255, 360, 499-510`).
- `registerKet`, `orthonormal_registerKet`, `minEncodingState`, `registerProjector`, `ancillaOneProjector`, `norm_sq_minEncodingState`, `expect_registerProjector`, `expect_ancillaOneProjector`, `projectorRatio_eq_norm_sq_b`, `measureProb_minEncodingState_ancillaOne`, `regularizedBitProb`, `regularizedBitProb_mem_Icc`: bipartite minimal-encoding state, projector expectations `⟨P_k⟩ = |β_k|²` and `⟨P_k^1⟩ = |β_k|² |b_k|²`, and `[0, 1]`-boundedness of the `0.5` unmeasured-register fallback (`main.tex:305-344`).
- `productBitProb`, `productBitPMF`, `sum_productBitProb_eq_one`, `sum_productBitProb_bit`, `sum_productBitProb_pair`, `productBitProb_covariance_zero`, `minEncodingCost`, `minEncodingProjectorCost`, `expected_quboCost_productBitProb_eq_minEncodingCost`, `minEncodingProjectorCost_eq_expected_quboCost`, `minEncodingCost_term_count`: exact collapse of the `2^{n_c}`-term QUBO expectation to the `n_c²`-term minimal-encoding projector cost (`main.tex:312-342`).
- `minEncodingCost_eq_unique_min_iff`, `productBitProb_pos_all_of_interior`, `minEncoding_no_anticorrelated_support`: unique-minimizer characterization, full support under interior marginals, and inability of minimal encoding to represent anti-correlated two-bit distributions (`main.tex:346-347, 485-486`).
- `normalizedCost`, `normalizedCost_mem_Icc`, `normalizedCost_eq_zero_iff`, `normalizedCost_eq_one_iff`, `normalizedCost_le_iff`, `normalizedCost_shift_invariant`, `normalizedCost_scale_invariant`, `normalizedCost_encodings_mem_Icc`: bounds, monotonicity, and affine shift/scale invariance of `C_norm` (`main.tex:428`).

### `Papers/arxiv_2306_08507/Examples.lean` (Fig. 1 & Joint-Hypothesis Witnesses)

- `fourRouteToyInstance`, `fourRouteToyRoutes`, `fourRouteToyMinState`, `fourRouteToy_all_valid`, `fourRouteToy_feasible_iff`, `fourRouteToy_minimal_encoding_optimal`: complete formalization of the 14-destination, 4-route VRPTW toy example and its 3-qubit minimal-encoding optimal state `|ψ⟩ = (1/2)(|1⟩|00⟩ + |1⟩|01⟩ + |1⟩|10⟩ + |1⟩|11⟩)` (`main.tex:130-138`).
- `twoCustThreeRouteInstance`, `twoCustThreeRouteRoutes`, `twoCustThreeRoute_joint_witness`: non-degenerate 2-customer, 3-route VRPTW witness with two distinct feasible solutions of different vehicle counts (`1` vs. `2`) and costs (`4` vs. `5`), exercising QUBO symmetry, spectral gap, and minimal-encoding uniqueness simultaneously.

## Formalization Notes

Three minor statement discrepancies in `arXiv:2306.08507` were encountered during formalization and are accompanied by verified counterexample witnesses and sharp formulations under standard Lean axioms:

1. **QAE quadratic form for complex amplitudes (`main.tex:273, 280-281`):** `main.tex:273` allows complex ansatz coefficients `α ∈ ℂ^m`, while `main.tex:280-281` writes the optimization problem using the unconjugated transpose `αᵀ D α` subject to `αᵀ E α = 1`. For complex `α`, the Hilbert-space expectation and squared norm are given by the Hermitian sesquilinear forms `α† D α` and `α† E α` (`qae_expect_eq`, `qae_norm_sq_eq`). These coincide with `αᵀ D α` and `αᵀ E α` whenever `α ∈ ℝ^m` (`qae_real_transpose`), whereas for `m = 1`, `|φ₀⟩ = |0⟩`, and `α = (i)`, `αᵀ E α = -1 ≠ 1 = ‖|ψ(α)⟩‖²` (`qae_transpose_complex_counterexample`).
2. **Minimal-encoding bitstring probability (`main.tex:314`):** The first displayed equality of Eq. `Eq:MinEncodingProb` (`main.tex:314`) writes `P(x_i) = ∏_{k=1}^{n_c} |b_k|²`, followed on `main.tex:315` by the intended per-bit product `∏_{k=1}^{n_c} P(x_k)` where `P(x_k = 1) = |b_k|²` and `P(x_k = 0) = |a_k|² = 1 - |b_k|²` (`main.tex:312`). The literal expression `∏_k |b_k|²` does not depend on `x_i` and fails to normalize (`minEncodingProb_literal_formula_fails`). The formalization uses the intended product distribution `productBitProb` from `main.tex:312, 315` (`sum_productBitProb_eq_one`, `expected_quboCost_productBitProb_eq_minEncodingCost`).
3. **VRPTW penalty threshold at equality (`main.tex:376`):** `main.tex:376` states the non-strict penalty condition `ρ ≥ ∑_r |c_r|`. Under `ρ ≥ ∑_r |c_r|`, every optimal feasible VRPTW solution is a global QUBO minimizer (`vrptw_qubo_min_of_ge_sum_abs`). However, at exact equality `ρ = ∑_r |c_r|`, an infeasible assignment can tie the optimal feasible QUBO cost (`vrptw_penalty_equality_infeasible_tie`, witnessed on `N = 1`, `R = 1`, `c₁ = 1`, `ρ = 1`). Strengthening to strict inequality `ρ > ∑_r |c_r|` strictly separates all feasible and infeasible costs (`vrptw_spectral_gap`) and yields an exact equivalence between QUBO global minimizers and optimal feasible VRPTW solutions (`vrptw_qubo_minimizer_iff_of_gt_sum_abs`).
