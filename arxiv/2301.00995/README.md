# Unconditional Quantum Advantage for Sampling with Shallow Circuits

Lean 4 (`v4.36.0`) formalization of **arXiv:2301.00995** (*Unconditional Quantum Advantage for Sampling with Shallow Circuits*, Adam Bene Watts and Natalie Parham, Quantum 10, 2188 (2026)). All theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Unconditional Quantum Advantage for Sampling with Shallow Circuits*
- **Author(s)**: Adam Bene Watts, Natalie Parham
- **Copyright**: Copyright © 2023 Adam Bene Watts, Natalie Parham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.00995 (`arXiv:2301.00995`); DOI: https://doi.org/10.22331/q-2026-08-12-2188; Quantum 10, 2188 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all main theorems, corollaries, and supporting lemmas across Sections 1, 5, 6, 7, and 8 and Appendices B and C of `arXiv:2301.00995`, organized into 20 focused modules under `Papers/arxiv_2301_00995/` and exported via the umbrella module `Papers/arxiv_2301_00995.lean` in `namespace Papers.arxiv_2301_00995`:

1. **Core definitions & probability/Fourier tools** (`Defs.lean`, `QuantumNorms.lean`, `FourierModP.lean`, `IdealCircuitBounds.lean`):
   - `majmod_p`, `majmodParity`, `pmmajmod`, `pmmajmodOdd`, `pmmajmodAny`, target distributions `(X, f(X))`, total variation distance (`Cslib.tvd`), local functions, and fan-in-2 classical circuits (`Cslib.Circuits.Circuit`) vs. layered parallel quantum circuits (`Cslib.Quantum.LayeredCircuit`).
   - Trace-distance / `ℓ₂`-norm / operator-norm inequalities for quantum states and unitaries, `ZMod p` Fourier uniformity and discrete-vs-continuous sum estimates, and exact TVD characterization of ideal non-unitary rotation measurements (`1/2 - 1/π` vs. `majmod_p`).
2. **Quantum upper bounds with `|GHZ⟩` advice (Section 5)** (`QuantumGHZ.lean`, `QuantumGHZBlock.lean`):
   - Ideal non-unitary `NUrot` sampling bound (`thm_NUrot_majmod_sampling`, Theorem 5.2).
   - Constant-depth unitary block-encoding approximation `Urot` on `|GHZ⟩` (`thm_Urot_majmod_sampling_explicit`, Theorem 5.12).
3. **Classical lower bounds with `|GHZ⟩`-style `majmod_p ⊕ parity` task (Section 6)** (`ClassicalGHZ.lean`, `ClassicalGHZAsymptotic.lean`):
   - Explicit light-cone / random-restriction / anti-concentration lower bound (`thm_classical_LB_with_GHZ_explicit`) and asymptotic lower bound for `d² ≤ ε log n` local functions and `o(log log n)` fan-in-2 circuits (`thm_classical_LB_with_GHZ`, `cor_classical_circuit_LB_with_GHZ`, Theorem 6.1).
4. **Advice-free "poor man's cat state" quantum upper bounds (Section 7)** (`QuantumPoorMan.lean`, `QuantumPoorManBlock.lean`, `QuantumPoorManOdd.lean`):
   - Constant-depth binary-tree preparation of the poor man's cat state (`thm_Binary_Tree_Poor_Man_Construction`, Theorem 7.3) and ideal `NUrot` sampling (`thm_pmmajmod_ideal_sampling`, Theorem 7.4).
   - Unitary constant-depth (`≤ 6`) block-encoded circuits from `|0⟩^{⊗(N+1)}` for both even and odd `N` (`thm_Urot_pmmajmod_sampling`, `thm_Urot_pmmajmodOdd_sampling`, Theorem 7.7).
5. **Advice-free classical lower bounds (Section 8)** (`ClassicalTree.lean`, `ClassicalTreeBound.lean`, `ClassicalTreeAsymptotic.lean`):
   - Heavy-input-node / two-tree light-cone decoupling (`ClassicalTree.lean`), explicit TVD lower bound (`thm_classical_LB_tree_explicit`), and asymptotic `Ω(log log N)` classical depth lower bound for even, odd, and arbitrary `N` (`thm_classical_LB_tree`, `thm_classical_LB_tree_odd`, `thm_classical_LB_tree_any`, `cor_classical_circuit_LB_tree`, Theorem 8.1).
6. **Introduction headline separation theorems (Section 1)** (`Main.lean`):
   - `thm_sep_with_GHZ_introduction` (Theorem 1.5), `thm_main_introduction` (Theorem 1.3), and `cor_quantum_classical_TVD` (Corollary 1.4).
7. **Bounded-fan-out unlimited-randomness lower bound (Appendix B)** (`UnlimitedInput.lean`, `UnlimitedInputBound.lean`):
   - `thm_mm_lb_bounded_fanout` and `thm_mm_parity_lb_bounded_fanout` (Theorem B.1) showing `TVD ≥ 1/2 - O(1 / log N)` for `d`-local functions of bounded fan-out `≤ N^c` with arbitrarily many (`ℓ : ℕ`) uniform random bits.
8. **Biased Bernoulli input noise lower bound (Appendix C)** (`BiasedNoise.lean`, `BiasedNoiseBound.lean`, `BiasedNoiseAsymptotic.lean`):
   - High-bias regime (`lem_high_bias_bound`, Lemma C.3), explicit low-bias typical-set lower bound (`thm_biased_noise_explicit`), and full asymptotic lower bound for arbitrary bias `|b| < 1/2` with `ℓ ≤ H(b)⁻¹ N + N^δ` (`thm_lower_bound_biased_noise`, Theorem C.2).

## Theorem Mapping

| Source Result (`arXiv:2301.00995`) | Lean Declaration (`Papers.arxiv_2301_00995`) | Module |
| :--- | :--- | :--- |
| Theorem 1.3 (`thm:main_introduction`) | `thm_main_introduction` | `Main.lean` |
| Corollary 1.4 (`cor:quantum_classical_TVD`) | `cor_quantum_classical_TVD` | `Main.lean` |
| Theorem 1.5 (`thm:sep_with_GHZ_introduction`) | `thm_sep_with_GHZ_introduction` | `Main.lean` |
| Theorem 5.2 (`thm:NUrot_majmod_sampling`) | `thm_NUrot_majmod_sampling` | `QuantumGHZ.lean` |
| Theorem 5.12 (`thm:Urot_majmod_sampling`) | `thm_Urot_majmod_sampling_explicit` | `QuantumGHZBlock.lean` |
| Theorem 6.1 (`thm:classical_LB_with_GHZ`) | `thm_classical_LB_with_GHZ`, `cor_classical_circuit_LB_with_GHZ` | `ClassicalGHZAsymptotic.lean` |
| Theorem 7.3 (`thm:Binary_Tree_Poor_Man_Construction`) | `thm_Binary_Tree_Poor_Man_Construction` | `QuantumPoorMan.lean` |
| Theorem 7.4 (`thm:pmmajmod_ideal_sampling`) | `thm_pmmajmod_ideal_sampling` | `QuantumPoorMan.lean` |
| Theorem 7.7 (`thm:Urot_pmmajmod_sampling`) | `thm_Urot_pmmajmod_sampling`, `thm_Urot_pmmajmodOdd_sampling` | `QuantumPoorManBlock.lean`, `QuantumPoorManOdd.lean` |
| Theorem 8.1 (`thm:classical_LB_tree`) | `thm_classical_LB_tree`, `thm_classical_LB_tree_odd`, `thm_classical_LB_tree_any`, `cor_classical_circuit_LB_tree` | `ClassicalTreeAsymptotic.lean` |
| Theorem B.1 (`thm:mm_lb_bounded_fanout`) | `thm_mm_lb_bounded_fanout`, `thm_mm_parity_lb_bounded_fanout` | `UnlimitedInputBound.lean` |
| Theorem C.2 (`thm:lower_bound_biased_noise`) | `thm_lower_bound_biased_noise` | `BiasedNoiseAsymptotic.lean` |

## Upstream Library Reuse

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Classical circuits (`Cslib` / `CslibFrontier`)**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Circuit.depth`, `Cslib.Circuits.Circuit.eval`, `Cslib.Circuits.Circuit.FanInAtMost` (`Cslib.Computability.Circuit.Basic`, `Cslib.Computability.Circuit.Depth`, `CslibFrontier.Computability.Circuit.FanIn`).
- **Quantum circuits & states (`CslibFrontier`)**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Layer`, `Cslib.Quantum.LayeredCircuit`, `Cslib.Quantum.State.measure` (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `CslibFrontier.Computability.Circuit.Quantum.Parallel`).
- **Probability & information theory (`Cslib` / `CslibFrontier`)**: `Cslib.tvd`, `Cslib.Probability.PMF.uniformOfFintype`, `CslibFrontier.Probability.StatisticalDistance`, `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.Entropy`.

## Formalization Notes

During formalization, five minor presentation details in the source preprint were clarified and verified with compiling Lean 4 witnesses (all under standard Lean axioms):

1. **Exact `1/2 - 1/π` and `1/π` constants and quantifier order in Theorems 1.3 & 1.5 and Corollary 1.4 (`half_sub_inv_pi_gt_one_sixth` in `QuantumGHZBlock.lean`)**:
   - The introduction states the quantum upper bound as `1/6 + O(n^{-c})` (Theorems 1.3 and 1.5) and the resulting direct separation in Corollary 1.4 as `1/3 - ω(1 / log n)`. Because Sections 5 and 7 actually prove the bound `1/2 - 1/π ≈ 0.1817`, and `1/2 - 1/π > 1/6 ≈ 0.1667` (`half_sub_inv_pi_gt_one_sixth`) while `1/π ≈ 0.3183 < 1/3`, the formal statements `thm_main_introduction`, `thm_sep_with_GHZ_introduction`, and `cor_quantum_classical_TVD` repair these introduction constants to the exact proved values `1/2 - 1/π` and `1/π`.
   - In Corollary 1.4 (`cor_quantum_classical_TVD`), the exponent `α` of the prime modulus `p = Θ(N^α)` must satisfy `δ / 3 < α < 1 / 3` for the classical lower bound; accordingly, the circuit family `Q` is constructed for each fixed `δ < 1` (`∀ δ < 1, ∃ Q, ...`), matching the parameter dependence of Theorem 1.3 and Section 8.
2. **Relative phase factor in Lemma 5.1 (Lemma 6, `lem:NUrot_identity`; `counterexample_lem_NUrot_identity_phaseless` in `QuantumGHZ.lean`)**:
   - Lemma 5.1 (`lem:NUrot_identity`) writes the single-qubit `NUrot` operator identity without the `(-i)^x` phase factor arising from rewriting `X_1` as `-i exp(i (π/2) X_1)` when `x = 1`. `counterexample_lem_NUrot_identity_phaseless` exhibits an explicit single-qubit witness showing the literal phaseless identity fails, while `lem_NUrot_identity` proves the exact identity with the `(-i)^x` phase factor intact; since this phase has unit modulus, it vanishes upon computational-basis measurement probabilities, so Theorem 5.2 and all downstream results hold verbatim.
3. **Influence monotonicity step in Claim B.4 (`counterexample_claim_high_inf_set` in `UnlimitedInput.lean`)**:
   - In Appendix B, the proof of Claim B.4 (`claim:high_inf_set`) argues that if an input bit `i` has positive influence on the partial Hamming weight `|f|_F` of an output subset `F`, then `i` also has positive influence on the total Hamming weight `|f|`. `counterexample_claim_high_inf_set` constructs an explicit 4-bilocal gadget (`counterexampleGadget`) whose `X`-output bits are all non-constant and which has no constant 3-element output sum, yet whose total Hamming weight is identically `4` (zero total-weight influence on all inputs), refuting Claim B.4's `Inf_i(|f|_F) > 0 ⇒ Inf_i(|f|) > 0` step. In `UnlimitedInputBound.lean`, we bypass Claim B.4 unconditionally via an Efron–Stein variance dichotomy (`efron_stein_bool`, `tvd_ge_of_low_var`, `tvd_ge_of_high_var_explicit`) to prove Theorem B.1 (`thm_mm_lb_bounded_fanout`, `thm_mm_parity_lb_bounded_fanout`) in full generality.
4. **Conditional entropy inequality in Claim C.4 (`counterexample_likely_yFixed_entropy_bound` in `BiasedNoise.lean`)**:
   - In Appendix C, Claim C.4 bounds the entropy of a conditioned input distribution over likely fixed-output assignments; `counterexample_likely_yFixed_entropy_bound` demonstrates that the literal pointwise conditional-entropy bound can fail for degenerate distributions where a single fixed outcome carries high probability. In `BiasedNoiseBound.lean`, we bypass this intermediate inequality via a direct typical-set / Chebyshev concentration test (`testTFHeavy`) on the joint biased-Bernoulli input and fixed-variable product structure, establishing Theorem C.2 (`thm_lower_bound_biased_noise`) unconditionally in full generality.
