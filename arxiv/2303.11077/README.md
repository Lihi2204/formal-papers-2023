# Quantum Signal Processing, Phase Extraction, and Proportional Sampling (`arXiv:2303.11077`)

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Lorenzo Laneve, *"Quantum Signal Processing, Phase Extraction, and Proportional Sampling"* (`arXiv:2303.11077`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no megatheorem axioms.

## Source & Attribution

- **Title**: *Quantum Signal Processing, Phase Extraction, and Proportional Sampling*
- **Author(s)**: Lorenzo Laneve
- **Copyright**: Copyright © 2023 Lorenzo Laneve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11077 (`arXiv:2303.11077`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces the **Phase Extraction** problem (implementing a block encoding of a Hermitian matrix $H$ with $\|H\| < 1$ from controlled calls to $U = e^{i\pi H}$ and $U^\dagger$ via Quantum Signal Processing and Fourier–Laurent polynomial approximation), applies it to **Proportional Sampling** (sampling $x \in \{0, \ldots, N - 1\}$ with probability proportional to an oracle $c(x) \in [0, 1)$), proves an $\Omega(N)$ classical query lower bound establishing a quantum speed-up, and develops an inductive $C^p$ smoothing construction achieving query complexity $\tilde{O}(\bar{c}^{-(1/2 + \eta)} \varepsilon^{-\eta})$ for any fixed $\eta > 0$.

All declarations live inside `namespace Papers.arxiv_2303_11077` and are exported via `Papers/arxiv_2303_11077.lean`. Upstream canonical carriers and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` are reused directly, including `TauCeti.Algebra.Quaternion.ComplexMatrix`, `TauCeti.Analysis.Matrix.EuclideanLin`, `TauCeti.pauli`, `TauCeti.laurentEval`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`, `CslibFrontier.Foundations.Quantum.Measurement`, and `CslibFrontier.Probability.StatisticalDistance.TotalVariation`.

## Main Results & Module Map

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Problem 1: Phase Extraction (`main.tex:200-205`) | `Defs`, `PhaseExtraction` | `SolvesPhaseExtraction`, `solves_phase_extraction_qsp`, `solves_phase_extraction_qsp_enhanced` |
| Observation 2: Fourier–Laurent uniform convergence (`main.tex:220-227`) | `Fourier` | `observation_fourier_laurent_uniform` |
| Theorem 3: Phase extraction degree bound, $p = 1$ (`main.tex:261-269`) | `Smoothing` | `theorem_phase_extraction_jackson_rate` |
| Even/odd phase splitting & Figure 3 LCU block-encoding sum (`main.tex:283-312`) | `Fourier`, `Smoothing`, `PhaseExtraction` | `fourierLaurentPoly_evenPhasePart`, `fourierLaurentPoly_oddPhasePart`, `abs_evenPhasePart_and_oddPhasePart_smoothedPhase_le_half`, `lcuSumCircuit_mem_unitaryGroup`, `lcuSumCircuit_ancillaBlock`, `exists_qsp_lcu_block_encoding_smoothedPhase` |
| Problem 4: Proportional Sampling & Total Variation reduction (`main.tex:326-339`) | `Defs`, `ProportionalSampling` | `ProportionalSamplingInstance`, `SolvesProportionalSampling`, `tv_distance_of_solvesProportionalSampling` |
| Section 3.1–3.3: Truncation, Fourier, sub-normalization, and post-amplification error bounds (`main.tex:341-404`) | `ProportionalSampling` | `truncation_sq_error`, `truncPrecisionBits_bound`, `fourier_sq_approx_error`, `implemented_weight_error`, `subnormalized_norm_bounds`, `normalized_prob_error_bound` |
| Algorithm 5 & Corollaries: Quantum Proportional Sampling (`main.tex:405-420, 561-571`) | `ProportionalSampling` | `SolvesPropSamplingByQSP`, `algorithm_prop_sampling_qsp`, `algorithm_prop_sampling_enhanced`, `algorithm_prop_sampling_eta` |
| Theorem 6: Classical query lower bound (`main.tex:423-441`) | `ProportionalSampling` | `classical_query_lower_bound` (general adaptive randomized lower bound), `deterministic_query_lower_bound_balanced` (balanced even-$N$, $\bar{c} = 3/16$, $\varepsilon = 1/(100N)$ adversary proof) |
| Theorem 7: Jackson's Fourier approximation theorem (`main.tex:446-453`) | `Jackson` | `jackson_fourier_rate`, `jackson_laurent_rate` |
| Claim 8 (Section 4) & Lipschitz recurrence (`main.tex:473-548`) | `Smoothing` | `smoothedPhase`, `periodic_smoothedPhase`, `contDiff_smoothedPhase`, `smoothedPhase_eq_div_pi`, `lipschitzWith_iteratedDeriv_smoothedPhase` |
| Theorem 9: Enhanced phase extraction degree bound (`main.tex:550-560`) | `Smoothing` | `theorem_phase_extraction_jackson_rate_enhanced` |
| Appendix A (Definitions 10–11): Haah algebra $H$ and Low sub-algebra $L$ (`main.tex:606-621`) | `Defs`, `HaahAlgebra` | `HaahElem`, `HaahElem.eval`, `HaahElem.InLowAlgebra` |
| Theorem 12: Haah product decomposition (`main.tex:623-628`) | `HaahDecomposition` | `haah_decomposition`, `haah_decomposition_factors_unique`, `haah_decomposition_low_unique`, `haah_decomposition_z_gauge_witness` |
| Theorem 13: Haah completion & Fejér–Riesz factorization (`main.tex:698-708`) | `HaahCompletion` | `fejer_riesz_real_laurent`, `haah_completion_tildeW_counterexample`, `haah_completion_scalar`, `haah_completion_haah_algebra`, `haah_completion_definite_parity` |
| Appendix B: Semi-oblivious amplitude amplification (`main.tex:734-753`) | `AmplitudeAmplification` | `semiOblivious_svd`, `amplitude_amplification_iterate`, `amplitude_amplification_success_and_queries` |
| Joint non-vacuity witnesses on concrete intended-domain objects | `ProportionalSampling` | `nonvacuity_phase_extraction`, `nonvacuity_proportional_sampling`, `nonvacuity_haah_completion_and_decomposition` |

## Formalization Notes

During formalization of `arXiv:2303.11077`, two literal statements in Appendix A required clarification and sharpening; both are documented with compiling Lean witnesses and full downstream repairs under standard Lean axioms:

1. **Theorem 13 (`main.tex:698-708`, `arXiv:2303.11077`) — $\tilde{w}$ vs. scalar / Haah-algebra formulation**:
   The statement writes $a(\tilde{w}) + b(\tilde{w}) \cdot iX + c(\tilde{w}) \cdot iY + d(\tilde{w}) \cdot iZ \in SU(2)$ for complex Laurent polynomials $a, d$ that are real-valued on $U(1)$ with $a^2 + d^2$ reciprocal, real-coefficient, and strictly below $1$ on $U(1)$. When $a$ has purely imaginary anti-reciprocal coefficients (as occurs for odd phase-extraction sine series), evaluating $a$ directly at the matrix $\tilde{w} = \mathrm{diag}(w, w^{-1})$ places $a(w)$ in the $(0, 0)$ entry and $a(w^{-1}) = -a(w)$ in the $(1, 1)$ entry, which cannot satisfy $U_{1,1} = \overline{U_{0,0}}$ for any choice of $b, c$.
   - **Counterexample**: `Papers.arxiv_2303_11077.haah_completion_tildeW_counterexample` (`HaahCompletion.lean`) proves unconditionally that $a(w) = \frac{1}{4i}(w - w^{-1})$ and $d = 0$ satisfy every hypothesis of Theorem 13, yet no complex Laurent polynomials $b, c$ make `evalComplexAtTildeW a w + evalComplexAtTildeW b w * pauliIX + evalComplexAtTildeW c w * pauliIY + evalComplexAtTildeW d w * pauliIZ` lie in $SU(2)$ for all $w \in U(1)$.
   - **Repairs and downstream completion**: The paper's own proof (`main.tex:711-730`) constructs scalar real-valued Laurent polynomials $b, c$ satisfying $a^2 + b^2 + c^2 + d^2 = 1$ on $U(1)$. We formalize both sharp repairs:
     - `Papers.arxiv_2303_11077.haah_completion_scalar` proves the scalar Pauli-basis completion $a(w) I + b(w) iX + c(w) iY + d(w) iZ \in SU(2)$ for all $w \in U(1)$;
     - `Papers.arxiv_2303_11077.haah_completion_haah_algebra` and `Papers.arxiv_2303_11077.haah_completion_definite_parity` map $(a, b, c, d)$ via `scalarTupleToHaahElem` into the genuine real-coefficient Haah algebra `HaahElem`, realizing $u(\tilde{w}) \in SU(2)$ with exact top-left entry $a(w) + i d(w)$ (and bottom-right entry $\overline{f(w^{-1})}$, matching `main.tex:709`), definite parity, and degree $\le \max(\deg a, \deg d, 1)$, feeding directly into Theorem 12 and the end-to-end Phase Extraction and Proportional Sampling circuits.

2. **Theorem 12 (`main.tex:625`, `arXiv:2303.11077`) — uniqueness of conjugation matrices vs. primitive factors**:
   The statement asserts that a definite-parity unitary element $U(\tilde{w}) \in H$ decomposes as $Q_n \tilde{w} Q_n^\dagger \cdots Q_1 \tilde{w} Q_1^\dagger Q_0$ "in a unique way (up to global phase)". Because every diagonal $Z$-rotation commutes with $\tilde{w} = \mathrm{diag}(w, w^{-1})$, right-multiplying any $Q_k \in SU(2)$ by $\mathrm{diag}(e^{i\varphi}, e^{-i\varphi}) \in SU(2)$ leaves the primitive factor $Q_k \tilde{w} Q_k^\dagger$ unchanged while changing $Q_k$ by more than a global phase.
   - **Witness**: `Papers.arxiv_2303_11077.haah_decomposition_z_gauge_witness` (`HaahDecomposition.lean`) exhibits two $SU(2)$ matrices ($Q_1 = I$ and $Q_1' = \mathrm{diag}(i, -i)$) that are not equal up to any global scalar phase, yet generate the identical primitive factor and Haah product.
   - **Sharp uniqueness**: `Papers.arxiv_2303_11077.haah_decomposition_factors_unique` proves that the sequence of primitive factors $E_k(w) = Q_k \tilde{w} Q_k^\dagger$ and the trailing matrix $Q_0$ are uniquely determined (matching Haah's original projector-uniqueness theorem), and `Papers.arxiv_2303_11077.haah_decomposition_low_unique` specializes this to the Low sub-algebra $L$.
