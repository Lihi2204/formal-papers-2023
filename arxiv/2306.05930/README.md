# Positivity Certificates for Linear Recurrences

Lean 4 (`v4.36.0`) formalization of Alaa Ibrahim and Bruno Salvy, *"Positivity certificates for linear recurrences"* (`arXiv:2306.05930`).

## Source & Attribution

- **Title**: *Positivity certificates for linear recurrences*
- **Author(s)**: Alaa Ibrahim, Bruno Salvy
- **Copyright**: Copyright © 2023 Alaa Ibrahim, Bruno Salvy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05930 (`arXiv:2306.05930`); arXiv:2306.05930
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2306_05930` and are re-exported by `Papers/arxiv_2306_05930.lean`.

| Module | Contents | Main declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Matrix recurrences, P-finite companion matrices, Poincaré type, unique simple dominant eigenvalues, Hilbert projective distance, cones `B_r(v)` & `C_r(v)`, finite `2^d - 2` cone generators, certificate verification & soundness (`main.tex:53-55, 168-205, 266-310, 412-422`) | `IsPFiniteRecurrence`, `IsPoincareType`, `HasUniqueSimpleDominantEigenvalue`, `hilbertDist`, `coneB`, `coneC`, `coneBGen`, `card_coneBGenIndex`, `mem_coneB_iff_posComb_generators`, `mapsTo_coneB_iff_generators`, `coneC_subset_vecPos_iff_generators`, `PositivityCertificate`, `IsValidCertificate`, `IsValidCertificate.vecNonneg_matRecSeq` |
| `Birkhoff.lean` | Birkhoff contraction theorem (`sSup = (1 - √ψ)/(1 + √ψ)`), continuity of `L(A)` & `d_H`, Perron eigenvector, and Theorem `thm:key` (`main.tex:424-448`) | `birkhoffPsi`, `birkhoffRatio`, `birkhoffContractionConst`, `birkhoff_contraction_theorem`, `exists_perron_eigenvector_of_matPos`, `eventually_mapsTo_coneB`, `eventually_mapsTo_coneB_top` |
| `SpectralReduction.lean` | Spectral block reduction, Lemma `lemma:Friedland` (rational change of basis yielding positive left/right eigenvectors), and eventual positivity `T A^m T⁻¹ > 0` (`main.tex:451-468`) | `exists_dual_eigenvectors_of_simple_eigenvalue`, `exists_blockDiag_of_simple_eigenvalue`, `friedland_rational_change_of_basis`, `exists_rational_conjugate_pow_pos` |
| `ProjectiveContraction.lean` | Projective Möbius contraction in block-diagonalized coordinates (`main.tex:243-249`) | `moebius_contraction_limit` |
| `Friedland.lean` | Friedland's convergence theorem (`thm:Friedland`) in arbitrary matrix norms (complex projective, real positive-eigenvalue exact, real signed), counterexamples to the unnormalized statement, and genericity theorems (`main.tex:243-249, 494, 512`) | `matrixMaxSeminorm`, `friedland_counterexample_neg_eigenvalue`, `friedland_counterexample_complex_phase`, `friedland_theorem_complex`, `friedland_theorem_real_pos_of_eigvec`, `friedland_theorem_real`, `tendsto_hilbertDist_of_generic_pos`, `exists_not_vecNonneg_of_generic_neg_dot`, `exists_not_vecNonneg_of_generic_neg_eig` |
| `Algorithm.lean` | Algorithm `PositivityProof` Steps 1–9, Theorem `theorem:main` (for real `GL_d(ℝ)` and rational `GL_d(ℚ)` recurrences), companion-matrix corollary, and Step 1 non-generic counterexample (`main.tex:271-280, 471-513`) | `orient_rational_change_of_basis`, `exists_dyadic_radius_coneC_pos`, `exists_coneC_invariant_threshold`, `PositivityOutcome`, `positivitySearch`, `positivitySearch_sound_positive`, `positivitySearch_sound_nonPositive`, `main_theorem_generic_decidability`, `main_theorem_rational`, `pfinite_companion_pos_eigvec`, `step1_nongeneric_pos_counterexample` |
| `Examples.lean` | Section 1 reductions, Section 3.2 Examples 1 & 2 (Pillwein order-4 and finite-radius order-3 `r = 5/3`), Section 4 Straub sequence certificate, and joint non-vacuity witness for `main_theorem_generic_decidability` (`main.tex:63-66, 80-93, 316-408, 514-544`) | `skolem_scaling_integer_of_cfinite`, `skolem_scaling_n0_counterexample`, `skolem_reduction_to_positivity`, `straubCert_isValid`, `straubCertLit_isValid`, `straubSeq_pos`, `straubSeq_ratio_gt_fourteen`, `main_theorem_nonvacuity_witness`, `pillweinCert_isValid`, `pillweinSeq_nonneg`, `pillweinSeq_four_inequalities`, `ex2_poincare_and_dominant`, `ex2_sanity_check`, `ex2_induction_step`, `ex2_six_linear_inequalities`, `ex2_tail_positivity` |

### Upstream Reuse

- `TauCeti.Data.Matrix.BirkhoffContraction`: `TauCeti.hilbertProjectiveDist`, `Matrix.projectiveDiameter`, `Matrix.hilbertProjectiveDist_mulVec_le`.
- `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive`: `Matrix.exists_mulVec_eq_smul_of_pos`, `Matrix.exists_eq_smul_of_mulVec_eq_smul`, `Matrix.norm_le_of_mulVec_le_smul`.
- `TauCeti.Topology.Algebra.Module.FiniteDimension`: `Seminorm.continuous_of_finiteDimensional`.
- `PaperLib.LinearAlgebra.Matrix.PerronReducible`: `Matrix.perronRoot`, `Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot`, `Matrix.exists_norm_pow_le_of_perronRoot_lt`.

### Scope Note on Section 3.2 Example 2 (`N = 3040`)

For the finite-radius third-order example (`main.tex:364-408`), `ex2_poincare_and_dominant`, `ex2_sanity_check`, `ex2_induction_step` (for all `n ≥ 3040`), `ex2_six_linear_inequalities`, and `ex2_tail_positivity` (conditional on `U_{3040} ∈ C_{5/3}(1)`) are verified in Lean. Unrolling the exact rational recurrence 3,040 steps to check `U_0, ..., U_{3040}` is not executed inside the Lean kernel to stay within standard kernel verification without `native_decide`.

## Formalization Notes

1. **Normalization in Friedland's theorem (`thm:Friedland`, `main.tex:243-249`, `arXiv:2306.05930`)**:
   The statement in `main.tex:244-247` writes `lim_{n → ∞} (A(n) ⋯ A(0)) / ‖A(n) ⋯ A(0)‖ = v wᵀ` over `GL_d(ℂ)` without phase or sign factors. For negative real dominant eigenvalues (e.g., constant `diag(-2, 1)`) the normalized product alternates sign, and over `ℂ` even with `λ = 2 > 0` a slowly varying phase `diag(2 exp(i π (√(n+1) - √n)), 1)` prevents unadjusted convergence in every matrix norm. Both arbitrary-norm counterexamples are formalized in `Papers.arxiv_2306_05930.friedland_counterexample_neg_eigenvalue` and `Papers.arxiv_2306_05930.friedland_counterexample_complex_phase`. The sharp versions are proved in `friedland_theorem_complex` (with unit phases `θ(n) ∈ S¹`), `friedland_theorem_real_pos_of_eigvec` (exact literal convergence when `A(n) ∈ GL_d(ℝ)` and `λ > 0`), and `friedland_theorem_real` (with `(sgn λ)^{n+1}` for any real `λ ≠ 0`).

2. **Termination remark for non-generic initial conditions when `λ < 0` (`main.tex:276` vs. `main.tex:476`, `arXiv:2306.05930`)**:
   The remark following Theorem `theorem:main` (`main.tex:276`) states that Algorithm `PositivityProof` fails to terminate if and only if `U_0` is non-generic and the sequence is positive. However, when `λ < 0` and `U_0` is non-generic, Step 1 (`main.tex:476`) immediately returns `Non-positive` and terminates even for strictly positive sequences. `Papers.arxiv_2306_05930.step1_nongeneric_pos_counterexample` constructs the rational witness `A(n) = [[-5, 3], [-6, 4]] ∈ GL_2(ℚ)` (`λ = -2 < 0`, positive eigenvector `e = (1, 1)ᵀ`, non-generic `U_0 = (1, 2)ᵀ`), which satisfies `U_n = (1, 2)ᵀ > 0` for every `n`. Theorem `theorem:main` itself applies to the generic case, where Step 1 is sound (`exists_not_vecNonneg_of_generic_neg_eig`, `main_theorem_generic_decidability`).

3. **Algorithm `PositivityProof` loop window and product index (`main.tex:487, 474, 505`, `arXiv:2306.05930`)**:
   In the pseudocode at `main.tex:487`, the inner test checks `T U_j ∈ B_r(v)` for `j = K, ..., K + m - 1` rather than the running window `j = i, ..., i + m - 1` (and prints the output tuple `(Positive, T, m, r, i)` in a different order than `(T, r, N, m)` at `main.tex:284, 474`). Similarly, `main.tex:505` writes `A(n + m) ⋯ A(n)` (`m + 1` factors) instead of `A(n + m - 1) ⋯ A(n)` (`m` factors, as in `main.tex:307, 483`). `positivitySearchFrom` formalizes the intended running window `j = i, ..., i + m - 1` and `m`-step product `matStepProd A n m`, for which soundness and termination are proved in `Algorithm.lean`.

4. **Integer scaling at `n = 0` in Section 1, Example 1 (`main.tex:84`, `arXiv:2306.05930`)**:
   If `m` is the lcm of the denominators of `u_0, ..., u_{d-1}` and `p_0, ..., p_{d-1}`, the formula `v_n = m^n u_n` at `main.tex:84` evaluates to `u_0` at `n = 0`, which need not be an integer when `u_0 ∉ ℤ` (`Papers.arxiv_2306_05930.skolem_scaling_n0_counterexample`, with constant `u_n = 1/2`, `m = 2`). Scaling by `v_n = m^{n+1} u_n` (`skolem_scaling_integer_of_cfinite`) clears `u_0` as well and yields the same Skolem-to-positivity reduction (`skolem_reduction_to_positivity`).

5. **Closed vs. open Hilbert ball `B_r(v)` and `d = 1` generator count (`main.tex:289, 292, 421`, `arXiv:2306.05930`)**:
   Equation `eq:Brv` (`main.tex:289`) defines `B_r(v)` with non-strict inequalities (`≤`, a closed Hilbert ball) so that the `2^d - 2` extreme rays belong to `B_r(v)`, whereas `main.tex:421` refers to it as an "open ball". Moreover, the `2^d - 2` generator formula (`main.tex:292`) applies for `d ≥ 2` (`mem_coneB_iff_posComb_generators`, `mapsTo_coneB_iff_generators`, `coneC_subset_vecPos_iff_generators`); for `d = 1`, `B_r(v) = ℝ_{>0}^1` is handled directly in `exists_dyadic_radius_coneC_pos`.

6. **Worked-example typographic clarifications (`main.tex:342, 349, 526-538`, `arXiv:2306.05930`)**:
   - In Section 3.2 Example 1 (Pillwein), `u_1 = 0` (`pillweinSeq_one_eq_zero`), so `U_0, ..., U_3 ≥ 0` and `u_n > 0` for `n ≥ 2` (`pillweinSeq_pos_of_ge_two`), refining the remark `u_i > 0` for `i = 0, ..., 6` (`main.tex:349`). Row 4 of `T` corresponds to `u_{n+3} > 40 u_{n+2} + 1000 u_{n+1} + 3000 u_n` (`pillweinSeq_four_inequalities`), correcting the permuted indices in `main.tex:342`.
   - In Section 4 Example (Straub), the matrix `T = (1/13)[[-14, 1], [13, 0]]` (`straubT`) satisfies `v = T e = (1, 1)ᵀ` (`main.tex:530`) and conjugates `A(n)` to the matrix with row 2 equal to `(13, 14)` and denominator `(n + 2)^2` (whereas `main.tex:528` prints `(1, 0)` in row 2 of `T` and `main.tex:536` prints `(n + 1)^2` in the denominator). Both `straubCert` and the literal `straubCertLit` are verified valid (`straubCert_isValid`, `straubCertLit_isValid`).
