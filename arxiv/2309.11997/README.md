# A New Cryptanalysis Model Based on Random and Quantum Walks (`arXiv:2309.11997`)

Lean 4 formalization of Ahmed Drissi, *A New cryptanalysis model based on random and quantum walks*
(`arXiv:2309.11997`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A New cryptanalysis model based on random and quantum walks*
- **Author(s)**: Ahmed Drissi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.11997 (`arXiv:2309.11997`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All declarations live in `namespace Papers.arxiv_2309_11997` and are exported through the root
umbrella `Papers/arxiv_2309_11997.lean`:

- **`Papers/arxiv_2309_11997/IntegerRandomWalk.lean`** (Section II.1): Symmetric nearest-neighbor
  random walk on `ℤ` reusing `TauCeti.Probability.integerWalk`, `TauCeti.Probability.markovChainLaw`,
  `TauCeti.Probability.IsMarkovChain`, and `TauCeti.Probability.Kernel.IsIrreducible`. Covers
  Lemmas 1–4 and Lemma 6 (including the counterexample and sharp repair for Lemma 4).
- **`Papers/arxiv_2309_11997/FiniteSetWalk.lean`** (Section II.2): Uniform absorbing random walk on
  a finite set `N` with marked subset `M ⊆ N`, constructed as a matrix `setWalkMatrix`, a
  `Cslib.Probability.MarkovChain`, and a `ProbabilityTheory.Kernel`. Covers the block decomposition
  `[[I, 0], [P₁, Q]]`, Lemma 5 (counterexample + sharp characterization + fundamental matrix
  invertibility), Lemma 7, and Theorems 1–3 (including counterexample + sharp repair for Theorem 3).
- **`Papers/arxiv_2309_11997/QuantumWalk.lean`** (Section II.3): 1D discrete-time Hadamard quantum
  walk on the Hilbert space `ℓ²(Fin 2 × ℤ, ℂ)` (`shiftOp`, `hadamardCoinOp`, `walkStepOp = S(H ⊗ I)`),
  Born-rule normalization, reflection symmetry `P_{|1⟩|0⟩}(n, x) = P_{|0⟩|0⟩}(n, -x)`, symmetric
  initial state `(|0⟩ - i|1⟩)|0⟩ / √2`, closed-form binomial amplitudes and probabilities
  (Theorems 4–5), and explicit 4-step probability tables (Examples 1–2).
- **`Papers/arxiv_2309_11997/GroverAndCryptanalysis.lean`** (Sections II.4 and III): Grover's
  algorithm bridged directly to `CslibFrontier.Computability.QueryComplexity.Quantum.Grover`
  (`Cslib.Quantum.grover`, `regProb_run_grover`, `grover_success`), symmetric cryptosystems
  `(P, C, K, E, D)` bridged to `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, classical attack
  candidate key hierarchies, search-space size monotonicity, `1 / p` independent-repetition
  amplification, and concrete non-vacuity witnesses (`ZMod 26`, `Fin 5`, `N = 16`).

## Source-to-Lean Correspondence

| Source item (`paper.md`) | Lean declaration(s) in `Papers.arxiv_2309_11997` | Status |
| :--- | :--- | :--- |
| Section II.1 setup (`L27–28`) | `fairProb`, `symmWalkKernel`, `symmWalkLaw`, `partialSumWalk` | Formalized |
| Lemma 1 (`L29–43`) | `integerWalk_prob_general`, `lemma1_symmWalk_prob`, `partialSumWalk_hasLaw_binomial_affine`, `lemma1_partialSumWalk_prob` | Formalized |
| Lemma 2 (`L44–45`) | `lemma2_symmWalk_hasLaw_binomial`, `lemma2_symmWalk_expectation`, `lemma2_symmWalk_variance`, `lemma2_symmWalk_stdDev` | Formalized |
| Lemma 3 (`L46–76`) | `walkTransitionMatrix`, `lemma3_partialSumWalk_hasLaw_markovChain`, `lemma3_symmWalk_isMarkovChain`, `lemma3_symmWalk_transition_condProb` | Formalized |
| Lemma 4 (`L77–92`) | `lemma4_dirac_zero_not_invariant`, `lemma4_no_prob_invariant`, `lemma4_one_step_evolution`, `lemma4_n_step_evolution` | Clarified & proved (see notes) |
| Section II.2 setup (`L95–123`) | `setWalkMatrix`, `transientMatrix`, `absorbingBlockMatrix`, `setWalkMatrix_block_decomposition`, `setWalkChain`, `setWalkKernel` | Formalized |
| Lemma 5 (`L124–125`) | `lemma5_counterexample_single_unmarked`, `lemma5_transientMatrix_isUnit_iff`, `fundamentalMatrix_isUnit` | Clarified & proved (see notes) |
| Lemma 6 (`L132–133`) | `integerWalk_isIrreducible`, `lemma6_symmWalk_irreducible` | Formalized |
| Lemma 7 (`L134`) | `lemma7_marked_recurrent_class`, `lemma7_unmarked_transient`, `lemma7_transient_set_eq` | Formalized |
| Theorem 1 (`L135–159`) | `absorptionProb`, `theorem1_absorption_prob_linear_system`, `absorptionProb_eq_inv_card` | Formalized |
| Theorem 2 (`L160–162`) | `absorptionTime`, `expectedAbsorptionTime`, `theorem2_expected_absorption_time_system`, `expectedAbsorptionTime_eq` | Formalized |
| Theorem 3 (`L163–164`) | `theorem3_right_eigenvector_counterexample`, `theorem3_unique_stationary_and_convergence`, `theorem3_kernel_convergence` | Clarified & proved (see notes) |
| Section II.3 operators (`L166–168`) | `QuantumWalkState`, `ket`, `shiftOp`, `hadamardCoinOp`, `walkStepOp`, `walkPositionProb`, `hasSum_walkPositionProb` | Formalized |
| Examples 1–2 & symmetry (`L170–224`) | `example1_distribution_0_to_4`, `example2_distribution_0_to_4`, `walkPositionProb_ket_one_symmetry`, `symInitState`, `symInitState_distribution_symmetric` | Formalized |
| Theorem 4 (`L226–237`) | `hadamardA`, `hadamardB`, `uCoeff`, `vCoeff`, `theorem4_hadamard_walk_amplitudes` | Formalized |
| Theorem 5 (`L240–248`) | `theorem5_hadamard_walk_prob` | Formalized |
| Section II.4 Grover (`L249–265`) | `grover_initial_prob`, `grover_k_queries_prob`, `grover_step_one_increases_prob`, `grover_sqrt_query_success` | Formalized (via `Cslib.Quantum`) |
| Section III model (`L266–316`) | `Cryptosystem`, `Cryptosystem.toEncScheme`, `ciphertextOnlyKeys`, `knownPlaintextKeys`, `chosenPlaintextKeys`, `chosenCiphertextKeys`, `cryptanalysisWalkHitProb_strictAnti_subset`, `cryptanalysisWalkExpectedTime_strictMono_subset`, `iteratedAttackSuccessProb_at_inv_ge`, `localizedAttack_prob_gt_half` | Formalized |

## Formalization Notes

Three compiled statements in `arXiv:2309.11997` require minor statement clarifications relative to
the literal wording in `paper.md`; in each case a compiling
counterexample to the literal formulation and a proof of the sharp statement are included under
standard Lean axioms:

1. **Lemma 4 (`paper.md`, lines 80–83 — one-step distribution evolution on `ℤ`)**:
   The first displayed equation writes `(p(S_0 = 1), …) P = (p(S_0 = 1), …)` with `S_0` repeated on
   the right-hand side instead of `S_1`. For the symmetric random walk on `ℤ`, `μ₀ P = μ₀` fails
   for `S_0 = 0` (`lemma4_dirac_zero_not_invariant`) and in fact admits no probability-measure
   solution on `ℤ` (`lemma4_no_prob_invariant`). The intended one-step Chapman–Kolmogorov relation
   `μ₀ P = μ₁` (`lemma4_one_step_evolution`) and the `n`-step relation `μ₀ P^n = μₙ`
   (`lemma4_n_step_evolution`) hold for every initial distribution `ν` on `ℤ`.

2. **Lemma 5 (`paper.md`, lines 124–125 — invertibility of the transient block `Q`)**:
   Lemma 5 asserts that `Q` is invertible without excluding `|N \ M| = 1`. When `|N| = 2` and
   `|M| = 1` (so `|N \ M| = 1`), `Q` is the `1 × 1` zero matrix and is singular
   (`lemma5_counterexample_single_unmarked`). The sharp characterization
   `lemma5_transientMatrix_isUnit_iff` proves that for `2 ≤ |N|`, `Q` is invertible if and only if
   `|N \ M| ≠ 1`. Moreover, the fundamental matrix `I - Q` used in Theorems 1 and 2 is invertible
   for every nonempty `M` (`fundamentalMatrix_isUnit`), including `|N \ M| = 1`.

3. **Theorem 3 (`paper.md`, lines 163–164 — stationary distribution equation when `|M| = 1`)**:
   Because the transition matrix `P` defined on lines 98–103 is row-stochastic, the literal
   right-eigenvector system `P π = π`, `∑ π_j = 1` admits the unique solution `π_j = 1 / |N|`, for
   which `lim_{t → ∞} (P^t)_{i, x₀} = π_{x₀}` does not hold for any `|N| ≥ 2` since the limit is
   `1` (`theorem3_right_eigenvector_counterexample`). Replacing `P π = π` with the left-eigenvector
   stationary-distribution equation `πᵀ P = πᵀ` (`π ᵥ* P = π`) together with `∑ π_j = 1` yields a
   unique stationary distribution (the point mass on the unique marked element) and exact pointwise
   convergence `lim_{t → ∞} (P^t)_{ij} = π_j` for all `i, j ∈ N`
   (`theorem3_unique_stationary_and_convergence`, `theorem3_kernel_convergence`).

Additionally, in Section II.3, the unitary step operator `U = S (H ⊗ I)` acts on basis states by
`U(|c⟩|j⟩) = ∑_{k=0}^1 ((-1)^{c k} / √2) |k⟩|j + (-1)^k⟩` (`walkStepOp_ket_zero`,
`walkStepOp_ket_one`, clarifying the omitted coin index `c` on line 167); the vectors printed in
Example 2 for `n = 2, 3, 4` (`paper.md`, lines 201–208) agree with `-U^n(|1⟩|0⟩)` (an overall
global phase `-1`), leaving the position probability table unchanged
(`example2_distribution_0_to_4`); and in Theorem 4 (`paper.md`, line 234), the boundary amplitude
at `i = n` satisfies `v_n = 0` (`vCoeff_self`).
