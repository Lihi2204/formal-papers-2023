# Formalization of *Attacking (EC)DSA scheme with ephemeral keys sharing specific bits*

## Source & Attribution

- **Title**: *Attacking (EC)DSA scheme with ephemeral keys sharing specific bits*
- **Author(s)**: M. Adamoudis, K. A. Draziotis, D. Poulakis
- **Copyright**: Copyright © 2023 M. Adamoudis, K. A. Draziotis, D. Poulakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03979 (`arXiv:2307.03979v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 (`v4.36.0`) package formalizes the mathematical definitions, lemmas, algorithm, complexity bounds, and main results of Adamoudis, Draziotis, and Poulakis (`arXiv:2307.03979v1`) under `namespace Papers.arxiv_2307_03979`, reusing canonical carriers from `Mathlib` (`ZMod`, `WeierstrassCurve.Affine.Point`, `EuclideanSpace`, `ZLattice`), `TauCeti` (`ZLattice.successiveMin`, `ZLattice.covolume_span_sq_eq_det_gram`), and `CslibFrontier` (`ZLattice.minimum`, `Cslib.Algorithms.LatticeReduction.lll`, `Turing.MultiTapeTM` polynomial-time arithmetic).

The empirical SageMath experiments in Section 4 (`main.tex:471-548`) are computational benchmarks rather than mathematical theorems and are not formalized.

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| [`SignatureSchemes.lean`](Papers/arxiv_2307_03979/SignatureSchemes.lean) | Section 1.1 (`main.tex:100-142`), Eq. (3.1) (`main.tex:314`) | `Signature`, `sigCoeffA`, `sigCoeffB`, `DSAParams`, `ECDSAParams`, `DSAParams.verify_of_isSignedBy`, `ECDSAParams.verify_of_isSignedBy`, `DSAParams.signing_congruence`, `ECDSAParams.signing_congruence`, `DSAParams.secretKey_unique`, `ECDSAParams.secretKey_unique`, `dsaVerifyKeyBool_computableInPolyTime`, `dsa_nonvacuity`, `ecdsa_nonvacuity` |
| [`LatticeBallBound.lean`](Papers/arxiv_2307_03979/LatticeBallBound.lean) | Section 2, Lemma 2.1 (`main.tex:246-307`) | `diffBody`, `closedBallConvexBody`, `diffBody_closedBall_eq`, `successiveMin_closedBall_le`, `minimum_div_two_mul_le_successiveMin`, `lemma_2_1_le`, `lemma_2_1`, `lemma_2_1_counterexample_radius_zero`, `lemma_2_1_counterexample_dim_one` |
| [`AttackLattice.lean`](Papers/arxiv_2307_03979/AttackLattice.lean) | Section 3 (`main.tex:201-219, 310-406`) | `bitAt`, `eq_sum_bitAt`, `SharesEdgeBits`, `LiteralSharedBits`, `hypothesis_1_literal_counterexample`, `sub_min_ephemeral_factor`, `diffCoeffC`, `diffCoeffD`, `attackBasis`, `attackLattice`, `targetVector`, `mem_attackLattice_iff`, `covolume_attackLattice`, `mem_attackLattice_q_last`, `minimum_attackLattice_le_q`, `mul_le_of_shortestVector_hyp`, `q_ne_two_of_shortestVector_hyp`, `exists_secret_lattice_vector`, `attackLattice_ball_ncard_lt`, `attackLattice_ball_ncard_lt_simplified`, `lll_gramSchmidt_sq_lower_bound`, `lll_attackBasis_gso_lower_bound` |
| [`LLLCounterexample.lean`](Papers/arxiv_2307_03979/LLLCounterexample.lean) | Section 3 (`main.tex:374-381`) | `lllCounterexampleBasis`, `lll_line_376_and_eq_3_4_counterexample` |
| [`KannanEnumeration.lean`](Papers/arxiv_2307_03979/KannanEnumeration.lean) | Section 3 & 4 (`main.tex:382-388, 451-454, 461-463`) | `validInts`, `kannanEnumCoords`, `kannanEnum`, `kannanEnumNodes`, `mem_kannanEnum_iff`, `nodup_kannanEnum`, `length_kannanEnum_le_ncard`, `kannanEnumNodes_le_prod`, `kannanEnumNodes_le_of_uniform_gso` |
| [`Attack.lean`](Papers/arxiv_2307_03979/Attack.lean) | Theorem 1.1, Remarks 1.2 & 4.2, Algorithm 4.1 (`main.tex:197-238, 412-470`) | `candKey`, `attackCandidates`, `attackAllCandidates`, `attackCandidateChecks`, `attackEnumNodes`, `attackDSA`, `attackECDSA`, `attackDSA_correct`, `attackECDSA_correct`, `attackCandidateChecks_lt`, `attackEnumNodes_lt`, `norm_sq_realRows_attackBasis_le`, `attackLLL_swapCount_le`, `theorem_1_1_dsa`, `theorem_1_1_ecdsa`, `remark_1_2_poly_in_bitLength`, `theorem_1_1_dsa_nonvacuity`, `theorem_1_1_ecdsa_nonvacuity` |

## Formalization Notes

During formalization of `arXiv:2307.03979v1` (`main.tex`), we identified four mathematical boundary or proof-step subtleties in the source text and recorded compiling witnesses alongside repaired statements:

1. **Lemma 2.1 strict-inequality boundary (`main.tex:277-281, 298`)**:
   - The strict inequality `|B_v(R) ∩ L| < (2R / s(L) + 1)^(n + 1)` in Lemma 2.1 becomes an equality when `R = 0` (for any dimension `n + 1`, taking `L = ℤ^(n+1)` and `v = 0` gives `1 = 1`) and in dimension `1` (`n = 0`, taking `L = ℤ`, `v = 0`, `R = 1` gives `3 = 3`). Both edge cases are formalized in `Papers.arxiv_2307_03979.lemma_2_1_counterexample_radius_zero` and `Papers.arxiv_2307_03979.lemma_2_1_counterexample_dim_one`.
   - The non-strict bound `≤` holds universally for all `n : ℕ` and `0 ≤ R` (`lemma_2_1_le`), and the strict inequality `<` holds for all `1 ≤ n` (dimension at least `2`) and `0 < R` (`lemma_2_1`), proved directly via Haar-measure sphere packing and the parallelogram law under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In `main.tex:298`, the index range `(i = 1, …, n)` for Equation (2.2) extends to all `n + 1` successive minima (`successiveMin_closedBall_le`).

2. **Theorem 1.1 Hypothesis (1) bit-index offset (`main.tex:201, 208-209, 317-339`)**:
   - Line 201 writes `k_j = ∑_{i=1}^ℓ k_{j,i} 2^{ℓ-i}`, so the most significant bit is `k_{j,1}`. Lines 208–209 write `k_{0,i+1} = ⋯ = k_{n,i+1}` for `i = 1, …, δ - δ_L, ℓ - δ_L, …, ℓ - 1`, which shifts the MSB block by one position and omits `k_{j,1}`.
   - `Papers.arxiv_2307_03979.hypothesis_1_literal_counterexample` exhibits `ℓ = 5, δ = 2, δ_L = 0, q = 29, k = ![1, 18]` satisfying `LiteralSharedBits` (`main.tex:208-209`) while violating `k_1 - k_0 < 2^{ℓ - δ}` (`18 - 1 = 17 ≥ 8`).
   - Replacing the MSB range with `i = 0, …, δ - δ_L - 1` (0-based `t < δ - δ_L ∨ ℓ - δ_L ≤ t`, formalized as `SharesEdgeBits`) restores `sub_min_ephemeral_factor` and `exists_secret_lattice_vector`. Furthermore, strict inequality (3.3) (`‖u - v‖ < 2^ℓ √(n + 1)`) holds even when some ephemeral keys coincide (`k_j = k_{i₀}`), since the last coordinate satisfies `a < q < 2^ℓ` strictly, and the unused strict lower bound `0 <` on `main.tex:334` can vanish at the midpoint `z'_j = 2^{ℓ-δ-1}`.

3. **Section 3 LLL Gram–Schmidt lower bound (`main.tex:374-381`, Equation 3.4)**:
   - Lines 376–380 assert `4 ‖b_i*‖^2 ≥ 2 ‖b_{i-1}*‖^2 ≥ ‖b_{i-1}‖^2 ≥ s(L)^2` and deduce the uniform lower bound `(1/4)(2^{δ+1} q)^{n/(n+1)} ≤ ‖b_i*‖` (Equation 3.4) for a `3/4`-LLL-reduced basis. In general, `3/4`-LLL reduction only guarantees `‖b_i‖^2 ≤ 2^{i-1} ‖b_i*‖^2` and `s(L)^2 ≤ 2^j ‖b_j*‖^2`, not a constant factor independent of the index `j`.
   - `Papers.arxiv_2307_03979.lll_line_376_and_eq_3_4_counterexample` constructs an explicit `7`-dimensional lower-triangular `3/4`-LLL-reduced integer basis `lllCounterexampleBasis` (`det(L) = 587575296000`, `s(L) ≥ √608 > (1/2) det(L)^{1/7}`) where at index `5`, `2 ‖b_5*‖^2 = 288 < 1738 = ‖b_5‖^2`, `4 ‖b_5*‖^2 = 576 < 608 ≤ s(L)^2`, and `‖b_5*‖ = 12 < (1/4) det(L)^{1/7}`.
   - In the formalization, `lll_gramSchmidt_sq_lower_bound` and `lll_attackBasis_gso_lower_bound` prove the true `3/4`-LLL bound `s(L)^2 ≤ 2^j ‖b_j*‖^2`. Feeding this into `kannanEnumNodes_le_prod` yields an unconditional Kannan enumeration node bound (`attackEnumNodes_lt`) carrying both the true `√(2^{n(n+1)/2}) = 2^{n(n+1)/4}` (`2^{O(n^2)}`) LLL factor and the `(n + 1)^{(n+1)/2}` factor coming from the `√(n + 1)` ball radius (rather than `2^{O(n)}`), while `kannanEnumNodes_le_of_uniform_gso` also captures the uniform-GSO bound whenever a uniform GSO lower bound holds. Crucially, the candidate-check bound (`attackCandidateChecks_lt`) relies only on Lemma 2.1 and matches the second term of Theorem 1.1 (`main.tex:222-223`) exactly, and for fixed `n` the attack remains polynomial in `ℓ` when `δ * n = ℓ` (`remark_1_2_poly_in_bitLength`).

4. **Forced `δ * n ≤ ℓ` boundary, Algorithm 4.1 printing typos, and complexity model (`main.tex:214-219, 235-238, 391, 422, 455, 465-470`)**:
   - Every attack lattice `L_i` contains `(0, …, 0, q)` (`mem_attackLattice_q_last`), so `s(L_i) ≤ q < 2^ℓ` (`minimum_attackLattice_le_q`). Hypothesis (2) therefore forces `δ * n ≤ ℓ` (`mul_le_of_shortestVector_hyp`), so the polynomial-in-`ℓ` regime `ℓ ≤ δ * n` of Remarks 1.2 and 4.2 can hold only on the exact boundary `δ * n = ℓ` (`remark_1_2_poly_in_bitLength`).
   - In Algorithm 4.1, line 422 prints `A_j = -r_i s_i^{-1} mod q` (repaired to `r_j s_j^{-1}`) and line 455 prints `g^{-u_{n+1}} ≡ R (mod q)` (repaired to `mod p`, matching Section 1.1 line 108).
   - For the complexity model of Theorem 1.1, we prove exact multi-tape Turing machine polynomial-time computability of DSA public-key verification (`dsaVerifyKeyBool_computableInPolyTime`; note that bounding this cost by `O(ℓ^4)` in `ℓ` alone presupposes standard FIPS-186-style sizing `log p = O(ℓ)`), together with exact quantitative upper bounds on candidate checks (`attackCandidateChecks_lt`), Kannan enumeration tree nodes (`attackEnumNodes_lt`), and `3/4`-LLL exchange counts (`attackLLL_swapCount_le`). By contrast, `attackECDSA` is `noncomputable` (via `Classical.propDecidable`), so Turing-machine polynomial-time key verification is proved only for DSA, and rational bit-length growth inside LLL and Kannan enumeration is not bounded as Turing-machine bit operations.
   - Non-vacuity of the combined Theorem 1.1 hypotheses is verified unconditionally for both DSA (`theorem_1_1_dsa_nonvacuity`, `p = 149, q = 37, n = 2, ℓ = 6, δ = 2, δ_L = 1`) and ECDSA (`theorem_1_1_ecdsa_nonvacuity`, `p = 31, q = 37, E : y² = x³ + x + 19, P = (0, 9)`).
