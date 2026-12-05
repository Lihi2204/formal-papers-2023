# On the Pauli Spectrum of QAC⁰ (`arXiv:2311.09631`)

Lean 4 (`v4.36.0`) formalization of Shivam Nadimpalli, Natalie Parham, Francisca Vasconcelos, and Henry Yuen, *On the Pauli Spectrum of QAC0* (`arXiv:2311.09631`, STOC 2024).

## Source & Attribution

- **Title**: *On the Pauli Spectrum of QAC0*
- **Author(s)**: Shivam Nadimpalli, Natalie Parham, Francisca Vasconcelos, Henry Yuen
- **Copyright**: Copyright © 2023 Shivam Nadimpalli, Natalie Parham, Francisca Vasconcelos, Henry Yuen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09631 (`arXiv:2311.09631`); DOI: https://doi.org/10.1145/3618260.3649662; STOC 2024: Proceedings of the 56th Annual ACM Symposium on Theory of Computing, 1498-1506
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, corollaries, and appendices of `arXiv:2311.09631` without `sorry`, `admit`, `native_decide`, or external megatheorem axioms. Every result—including Choi's theorem, the Pauli weight bounds on Choi representations, the elementary high-degree Fourier tail bound for Majority, convex CPTP Frobenius projection, and Classical Shadow Tomography for low-degree Pauli observables (Huang–Kueng–Preskill 2020)—is proved directly from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization reuses canonical definitions and theorems from `Mathlib` and `CslibFrontier` (`Cslib.BooleanFunction`, `Cslib.parity`, `Cslib.majority`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.BitString.chi`, `Cslib.median`, `Cslib.Probability.PMF.pi`, and multiplicative Chernoff bounds `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one` and `pi_sum_abs_sub_mean_ge_mul`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2311_09631` and are exported through [Papers/arxiv_2311_09631.lean](Papers/arxiv_2311_09631/):

- [Pauli.lean](Papers/arxiv_2311_09631/Pauli.lean): `SinglePauli`, `PauliString`, Hilbert–Schmidt inner product `hsInner`, Frobenius norm `frobeniusNormSq`/`frobeniusNorm`, Pauli expansion, Plancherel and Parseval identities, partial trace (`partialTraceSet`, `partialTraceIn`, `partialTraceOut`), Pauli degree weight `pauliWeightEq`/`pauliWeightLe`/`pauliWeightGt`, and computational-basis measurement channel `measChannel`.
- [Choi.lean](Papers/arxiv_2311_09631/Choi.lean): `QuantumChannel`, Choi's theorem, Choi representation `choiRep` and Choi state `choiState`, `choiRep_to_output`, `choiRep_weight_bounds`, and single-output unitary channels (`unitaryChannel`, `unitaryChoiRep`, `unitaryChoiRep_altdef`).
- [AuxChannels.lean](Papers/arxiv_2311_09631/AuxChannels.lean): Postselecting auxiliary states (`auxChannel`, Propositions 25–27, clean and dirty auxiliary states) and Appendix A (Lemma 39) linear-combination bounds (`pauliWeightGt_linearComb_le`, `pauliWeightGt_linearComb_abs_le`, signed counterexample).
- [QAC.lean](Papers/arxiv_2311_09631/QAC.lean): Multi-qubit `CZ` gates (`czGate`, `czUnitary`), `QACCircuit` and `QAC0Family`, Conjecture 1 (`QAC0SpectralConcentrationConjecture`), and lightcone degree bound (Lemma 20).
- [Concentration.lean](Papers/arxiv_2311_09631/Concentration.lean): Gate-removal distance bounds (Lemma 21, Claims 22–24), Pauli spectral concentration (Theorems 16, 19, and 28; informal Theorem 1), Corollary 17, and joint non-vacuity witness.
- [ParityMajority.lean](Papers/arxiv_2311_09631/ParityMajority.lean): Boolean channel `boolChannel` and its Pauli spectrum (Proposition 29), correlation-from-concentration bounds (Proposition 30), elementary Majority Fourier tail bound, and `QAC⁰` lower bounds against Parity and Majority (Theorem 31; informal Theorem 2).
- [ShadowTomography.lean](Papers/arxiv_2311_09631/ShadowTomography.lean): First-order optimality condition (`first_order_optimality_condition`, Appendix B), exact Frobenius projection `choiProject` onto the CPTP Choi space (`choiProject_dist_le`, `choiProject_error_formulation`), combinatorial bound `three_pow_mul_card_lowDegreePaulis_le`, and Classical Shadow Tomography for low-degree Paulis (`classical_shadow_tomography`, Theorem 36).
- [Learning.lean](Papers/arxiv_2311_09631/Learning.lean): Low-degree Choi coefficient estimation (`learn_choi_pauli_coeffs`, Lemma 35), quantum and Boolean low-degree learning (`quantum_low_degree_learning`, Theorem 33; `boolean_low_degree_learning`, Corollary 34), quasipolynomial learning of `QAC⁰` (`quasipolynomial_learning_qac0`, Theorem 37; informal Theorem 3), and measurement-query learning (`learn_choi_coeffs_measurement_queries`, Lemma 38, Section 4.3).

## Main Results

| Source Item (`arXiv:2311.09631`) | Lean Declaration (`Papers.arxiv_2311_09631.*`) |
| --- | --- |
| Partial trace & Pauli weight | `partialTraceSet`, `partialTraceIn`, `partialTraceOut`, `pauliWeightEq`, `pauliWeightLe`, `pauliWeightGt` |
| Choi representation & bounds | `choiRep`, `choiState`, `choiRep_to_output`, `choiRep_weight_bounds` |
| Unitary channels | `unitaryChannel`, `unitaryChoiRep`, `unitaryChoiRep_altdef` |
| `QAC`, `QAC⁰`, Conj. 1 | `czGate`, `QACCircuit`, `QAC0Family`, `QAC0SpectralConcentrationConjecture` |
| Lemma 20 (Lightcone degree bound) | `pauliWeightGt_qac_small_gates_eq_zero` |
| Claims 22–24, Lemma 21 (Removing `CZ` gates) | `rem_cz_unitary_distance`, `choi_distance_from_unitary_distance`, `pauliWeightGt_of_unitary_distance`, `removing_cz_gates_choi_dist`, `removing_cz_gates_weight_bound` |
| Thm. 19 (Ancilla-free concentration) | `qac_anc_free_pauli_concentration` (see Formalization Notes) |
| Thms. 1, 16 & 28 (Arbitrary-ancilla concentration) | `qac_pauli_concentration` (see Formalization Notes) |
| Cor. 17 (Convex combinations) | `qac_convex_comb_pauli_concentration` (see Formalization Notes) |
| Props. 25–27 (Auxiliary-state postselection) | `pauliWeightGt_clean_aux_le`, `choiRep_aux_collapse_pauliCoeff`, `pauliWeightGt_aux_le` |
| Prop. 29 (Boolean channel spectrum) | `choiRep_boolChannel_eq_pauli`, `pauliCoeff_boolChannel`, `pauliWeightGt_boolChannel_eq` |
| Prop. 30 (Correlation from concentration) | `bool_correlation_from_pauli_conc_sq`, `bool_correlation_from_pauli_conc_sqrt`, `bool_correlation_from_pauli_conc_linear`, `bool_correlation_from_pauli_conc_pure_tail` (see Formalization Notes) |
| Thms. 2 & 31 (`QAC⁰` lower bounds: Parity & Majority) | `qac_bool_correlation_bound`, `qac_parity_correlation_bound`, `qac_majority_correlation_bound` (see Formalization Notes) |
| App. A, Lemma 39 (Linear combinations of channels) | `pauliWeightGt_linearComb_le`, `pauliWeightGt_linearComb_abs_le` (see Formalization Notes) |
| App. B (First-order optimality & CPTP projection) | `first_order_optimality_condition`, `choiProject_dist_le`, `choiProject_error_formulation` |
| Thm. 36 (Classical Shadow Tomography) | `classical_shadow_tomography` |
| Lemma 35 (Choi Pauli coefficient estimation) | `learn_choi_pauli_coeffs` |
| Thm. 33, Cor. 34 (Low-degree learning) | `quantum_low_degree_learning`, `boolean_low_degree_learning` (see Formalization Notes) |
| Thms. 3 & 37 (Quasipolynomial learning of `QAC⁰`) | `quasipolynomial_learning_qac0` (see Formalization Notes) |
| Lemma 38, Sec. 4.3 (Measurement-query learning) | `trace_obs_channel_eq_pauli`, `trace_obs_channel_maxMixed`, `trace_obs_channel_pauliQuery`, `learn_choi_coeffs_measurement_queries` |

## Formalization Notes

Several minor mathematical discrepancies and implicit conventions in the compiled LaTeX source of `arXiv:2311.09631` were identified during formalization; each is documented below with a compiling counterexample witness (where applicable) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired theorem used by all downstream results.

1. **Proposition 30 and Theorem 31 (`sections/parity-lb.tex:50`)**: The stated inequality in Proposition 30, $\Pr_x[\mathcal{Q}_{\mathcal{E}}(x) = f(x)] \le 1 - \tfrac{1}{2}\sqrt{W^{>k-1}[f]} + \sqrt{W^{>k}[\Phi_{\mathcal{E}}]}$, omits a square on the high-degree term from the proof at `sections/parity-lb.tex:84`. On $n = 3$, $f = \mathrm{AND}_3$, $k = 2$, and the constant-zero channel $\mathcal{E}$, $\Pr_x[\mathcal{Q}_{\mathcal{E}}(x) = f(x)] = 7/8 > 3/4 = 1 - \tfrac{1}{2}\sqrt{1/4} + 0$ (witnessed by `Papers.arxiv_2311_09631.bool_correlation_from_pauli_conc_counterexample`). We formalize both the proof-faithful squared bound (`bool_correlation_from_pauli_conc_sq`: $\le 1 - (\max(0, \tfrac{1}{2}\sqrt{W^{>k-1}[f]} - \sqrt{W^{>k}[\Phi_{\mathcal{E}}]}))^2$) and sharp Plancherel bounds (`bool_correlation_from_pauli_conc_sqrt`, `bool_correlation_from_pauli_conc_linear`, `bool_correlation_from_pauli_conc_pure_tail`). Downstream in Theorem 31, the general bound `qac_bool_correlation_bound` inherits this repair, replacing $-\tfrac{1}{2}\sqrt{W^{>k-1}[f]}$ with $-\tfrac{1}{4}W^{>k-1}[f]$ (and adding the $k \ge 2 \vee s \ge 1$ side condition from Theorem 16), while `qac_parity_correlation_bound` and `qac_majority_correlation_bound` recover the exact Parity bound and $\Omega(1/\sqrt{n})$ Majority lower bound.
2. **Theorems 16, 19, and 28 (`sections/low-deg-conc.tex:30`) at $k = 1, s = 0$ and Corollary 17**: For a size-$0$ depth-$1$ circuit ($C = I$ on $n = 1$ qubit) and $k = 1$, $W^{>1}[\Phi_I] = 3/4 > 0 = O(s^2 2^{-k^{1/d}})$ because the identity Choi matrix $\Phi_I = \tfrac{1}{2}(I \otimes I + X \otimes X - Y \otimes Y + Z \otimes Z)$ has degree-$2$ weight $3/4$ (witnessed by `Papers.arxiv_2311_09631.qac_anc_free_concentration_counterexample_k1_s0`). Under the natural side condition $k \ge 2 \vee s \ge 1$ (and $d \ge 1$), the bound holds with explicit constant $64$ (`qac_anc_free_pauli_concentration`, `qac_pauli_concentration`). Furthermore, Corollary 17 (`qac_convex_comb_pauli_concentration`) requires nonnegative weights $\alpha_i \ge 0$ (i.e., convex combinations rather than arbitrary signed weights summing to $1$, inheriting the Appendix A repair below) as well as $k \ge 2$, $d \ge 1$, and $n + a \ge 1$.
3. **Appendix A, Lemma 39 (`sections/combination-channels.tex:3-13`)**: The inequality $W^{>k}[\sum_i \alpha_i \Phi_i] \le (\sum_i \alpha_i)(\sum_i \alpha_i W^{>k}[\Phi_i])$ requires nonnegative coefficients $\alpha_i \ge 0$ (or $|\alpha_i|$ on the right-hand side); for $\alpha = (1, -1)$ the right-hand side vanishes while the left-hand side can be strictly positive (witnessed by `Papers.arxiv_2311_09631.pauliWeightGt_linearComb_signed_counterexample`). We prove both the nonnegative version (`pauliWeightGt_linearComb_le`) and the signed absolute-value version (`pauliWeightGt_linearComb_abs_le`).
4. **Learning sample-complexity union-bound factor and degree shift (`sections/learning.tex:13,40,159`)**: The proofs at `sections/learning.tex:68,193` carry the factor $\log(|\mathcal{F}_k| / \delta)$ from the union bound over all $|\mathcal{F}_k|$ low-degree Pauli strings, whereas the theorem statements abbreviate this to $\log(1/\delta)$. Our formalized theorems (`classical_shadow_tomography`, `learn_choi_pauli_coeffs`, `quantum_low_degree_learning`, `boolean_low_degree_learning`, `quasipolynomial_learning_qac0`, `learn_choi_coeffs_measurement_queries`) retain the exact proof-derived $\log(|\mathcal{F}_k| / \delta)$ factor, which preserves the quasipolynomial sample complexity in Theorem 37. In addition, `boolean_low_degree_learning` (Corollary 34) shifts the truncation degree from $k$ to $k + 1$ (using $k' = k + 1$ on $m = n + 1$ qubits to account for the $+1$ output-qubit $Z$ factor in Proposition 29), replaces the informal `$=$`'s with `$\le$` and adds the $1 - \delta$ probability guarantee, and omits the explicit $K$ sample-complexity bound (which is proved in Theorem 33, `quantum_low_degree_learning`).
