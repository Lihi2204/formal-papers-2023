# The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical discrepancies found in the source paper of Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations* (`arXiv:2303.06943`), together with compiling Lean 4 counterexamples on genuine carriers and proved amended statements in `Papers.arxiv_2303_06943`.

---

### 1. CS Decomposition Gram Identity When `rank(C) < n`

- **Source location**: `arXiv:2303.06943`, Section 2, Theorem 2.1.
- **Note**: Theorem 2.1 states the CS decomposition for `Q = (Q_A^T, Q_L^T)^T` under the hypothesis `Rank(C) = r` with zero-padded `r`-column diagonal blocks `C_A = [Σ_A, 0]` (`m × n`) and `S_L = [Σ_B, 0]` (`p × n`), and then asserts `C_A^T C_A + S_L^T S_L = I_n` together with orthogonal factors `P_A ∈ ℝ^{m×m}`, `P_L ∈ ℝ^{p×p}`, `W ∈ ℝ^{n×n}` satisfying `Q_A = P_A C_A W^T` and `Q_L = P_L S_L W^T` for general `r`. Whenever `r < n`, the trailing `n - r` columns of `C_A` and `S_L` are identically zero, so `(C_A^T C_A + S_L^T S_L)_{n,n} = 0 ≠ 1`, making `C_A^T C_A + S_L^T S_L = I_n` impossible and precluding any orthogonal factorization of a column-orthonormal `Q` into `(C_A, S_L)`. (Notice also the minor typographical slip `Σ_B` in place of `Σ_L` in the display for `S_L`.) The subsequent text immediately restricts attention to regular pairs (`Rank(C) = n`), where `r = n` and the zero padding disappears.
- **Lean counterexample (`erratum_thm_cs_rank_lt` in `Errata.lean`)**: For `m = p = n = 2`, `A = diag(1, 0)`, `L = 0`, `Q_A = I_2`, `Q_L = 0`, and `R = diag(1, 0)`, `stackRows A L = stackRows Q_A Q_L * R` has `rank = 1 < 2`, `(stackRows Q_A Q_L).IsOrthonormalCols`, yet every pair `(C_A, S_L)` whose column `1` vanishes (in particular `padColsZero` of any `Σ_A, Σ_L`) satisfies `(C_Aᵀ * C_A + S_Lᵀ * S_L) 1 1 = 0`, `C_Aᵀ * C_A + S_Lᵀ * S_L ≠ 1`, and admits no `P_A, P_L, W ∈ O(2)` factoring `(Q_A, Q_L)`.
- **Amended statement (`CSDecomp.exists_of_isOrthonormalCols` in `GSVDDecomp.lean`)**: Stating Theorem 2.1 for column-orthonormal `Q = stackRows Q_A Q_L` (equivalently full column rank `r = n`) yields `P_A ∈ O(m)`, `P_L ∈ O(p)`, `W ∈ O(n)`, `C_A`, `S_L` satisfying `C_Aᵀ * C_A + S_Lᵀ * S_L = 1` (`CSDecomp.C_A_transpose_mul_self_add_S_L`) and the GSVD factorization `CSDecomp.gsvd_eq`.

---

### 2. Subscript Typo in Coupled Orthogonality-Loss Recurrence (Eq. (3.8))

- **Source location**: `arXiv:2303.06943`, Section 3, Theorem 3.2, Eq. (3.8).
- **Note**: Eq. (3.8) is printed as
  `β_i ν_{j,i+1} = α_i μ_{j,i} + β_{j-1} μ_{j-1,i} - α_i ν_{j,i} - \tilde{v}_j^T \tilde{g}_i`
  (`1 ≤ j ≤ i`). However, premultiplying `β_i v_{i+1} = Q_A^T u_i - α_i v_i - Q^T \tilde{g}_i` (Eq. (3.10)) by `v_j^T` uses `v_j^T Q_A^T u_i = (Q_A v_j)^T u_i = (α_j u_j + β_{j-1} u_{j-1})^T u_i = α_j μ_{j,i} + β_{j-1} μ_{j-1,i}`, so the first right-hand term is `α_j μ_{j,i}`, not `α_i μ_{j,i}`. When `j < i`, `α_j ≠ α_i`, and `μ_{j,i} ≠ 0`, the printed equality fails by `(α_j - α_i) μ_{j,i}`.
- **Lean counterexample (`erratum_thm3_2_loss2` in `Errata.lean`)**: Exhibits a genuine `2`-step `InaccurateJBD` on `m = p = n = 2` with `κ(C) τ = 1 / 2 < 1`, unit `u_i` and `\tilde{v}_i`, `0 < α_i, β_i`, `α_0 = 4 / 5 ≠ 3 / 5 = α_1`, and `μ_{0,1} = 3 / 5 ≠ 0`, showing directly that the printed Eq. (3.8) fails at `(j, i) = (0, 1)`.
- **Amended statement (`InaccurateJBD.loss2` and `InaccurateJBD.thm_3_2` in `InnerInaccuracy.lean`)**: Proves the identity with `jbd.α j * jbd.μ j i` for all `j, i : Fin k`.

---

### 3. Shared Trailing Column `f_{k+1}` in Lemmas 4.3 and 4.4 (Eqs. (4.10) and (4.11))

- **Source location**: `arXiv:2303.06943`, Section 4.1, Lemma 4.3 (Eq. (4.10)) and Lemma 4.4 (Eq. (4.11)).
- **Note**: For `k ≤ l ≤ n - 1`, Eq. (4.10) writes a single index-independent perturbation vector `f_{k+1}` on the right-hand side instead of a column-dependent vector `f_{l+1}^{(k)} := -∑_{i=1}^k (P_1 ⋯ P_{i-1}) (\check{v}_{l+1}^T g_i) p_i` depending on `\check{v}_{l+1}` (indeed the proof of Lemma 4.3 explicitly defines `f_{k+1}` in terms of `\check{v}_{l+1}`), and Lemma 4.4 accordingly sets the trailing `n - k` columns of `F_k` all equal to the same vector `f_{k+1}` (`(0, f_2, ..., f_k, f_{k+1}, ..., f_{k+1})`). Whenever `n - k ≥ 2` and `β_k ≠ 0`, taking the inner product of columns `1` and `2` (0-based) of Eq. (4.11) with `P_1 (0; u_1)` yields `β_1 + 0 = (0; u_1)^T f_{\text{shared}}` for column `1` and `0 + 0 = (0; u_1)^T f_{\text{shared}}` for column `2`, forcing `β_1 = 0`.
- **Lean counterexample (`erratum_lem4_2_lem4_3_shared_col` in `Errata.lean`)**: Exhibits a genuine `1`-step `ReorthJBD` on `m = p = n = 3` (`k = 1 < 3`) with `κ(C) τ = 1 / 2 < 1`, `‖\tilde{v}_2‖ = 1`, `β_0 = 1 / 5 ≠ 0`, and proves that no orthonormal extension `\check{v}` of `(v_0, v_1)` and no shared vector `f_shared : Fin (3 + 3) → ℝ` can satisfy either Eq. (4.10) across `l ∈ {1, 2}` or Eq. (4.11) with trailing columns `(f_shared, f_shared)`.
- **Amended statement (`ReorthJBD.lem4_2` and `ReorthJBD.lem4_3` in `BidiagonalQA.lean`)**: Replaces the shared trailing vector by a column-indexed perturbation family `f_trail : Fin n → (Fin (n + m) → ℝ)` / `f : Fin n → (Fin (n + m) → ℝ)` satisfying `f 0 = 0`, `‖f c‖ ≤ √2 * k * ε_g` for every column `c`, and exact identities for Eqs. (4.10) and (4.11) preserving the Frobenius-norm bound `‖F_k‖ ≤ √n * √2 * k * ε_g` in `ReorthJBD.thm4_1` (Theorem 4.2).

---

### 4. Boundary Gap `γ_{k₀}`, `√2` Sine Factor, and Acute-Angle Alignment in Theorem 5.1 (Eq. (5.6))

- **Source location**: `arXiv:2303.06943`, Section 5, Theorem 5.1, Eq. (5.6).
- **Note**: The right generalized singular vector bound Eq. (5.6) in Theorem 5.1 contains three related misstatements under the printed assumptions:
  1. *(Boundary gap at `k_0 < n`)* Theorem 5.1 defines `γ_{k_0} = c_{k_0-1} - c_{k_0}`, omitting the downward gap `c_{k_0} - c_{k_0+1}` when `k_0 < n`. If `c_{k_0} - c_{k_0+1} < ‖E_{k_0}‖ < c_{k_0-1} - c_{k_0}`, the printed hypothesis `‖E_{k_0}‖ < γ_{k_0}` holds yet the singular values `c_{k_0}` and `c_{k_0+1}` can collide and swap their right singular vectors (`sin θ = 1`).
  2. *(Missing `√2` in Björck's singular vector perturbation bound)* The proof of Theorem 5.1 writes `|\sin θ(w_i, \bar{w}_i)| ≤ ‖E_{k_0}‖ / (γ_i - ‖E_{k_0}‖)` without the `√2` factor (which holds for general perturbations of a single singular vector only as `√2 ‖E_{k_0}‖ / (γ_i - ‖E_{k_0}‖)`, yielding `2 ‖E_{k_0}‖ / (γ_i - ‖E_{k_0}‖)` in Euclidean vector distance).
  3. *(Vector sign alignment)* The Euclidean distance bound `‖x_i - x_i^{(k_0)}‖` is stated without an acute-angle sign choice (`⟪w_i, \bar{w}_i⟫ ≥ 0` or `±x_i`), whereas right singular vectors are only determined up to sign (`-x_i` satisfies all the same GSVD equations and produces distance `2 / ‖R⁻¹‖` even when `E_{k_0} = 0`).
- **Lean counterexamples (`Errata.lean`)**:
  - `erratum_thm5_1_gap_k0_lt_n`: on `m = p = n = 3` and `k_0 = 2 < 3` (`i = 1`), constructs `(A, L, qr, cs, E)` with strictly decreasing `c = (63/65, 39/65, 33/65)` and `‖E‖ = 7/65 < 24/65 = c_0 - c_1`, yet `Q_A.singularValueGap 1 = 6/65 < ‖E‖`, and proves every unit right singular vector `\bar{w}_1` of `Q_A + E` for `σ_1` satisfies `sin θ(w_1, \bar{w}_1) = 1 > √2 ‖E‖ / (γ_{printed} - ‖E‖)` and `‖x_1 - R⁻¹ \bar{w}_1‖ / ‖R⁻¹‖ = √2`.
  - `erratum_thm5_1_sin_sqrt_two_and_sign`: on `m = p = n = 3` (`k_0 = n = 3`, `i = 1`), rescales the `Fin 3` witness from `PaperLib.Analysis.Matrix.SingularVectorPerturbation` into a valid `CompactQR` and `CSDecomp` with `0 < ‖E‖ < Q_A.singularValueGap 1` where every unit right singular vector `\bar{w}_1` violates the factor-`1` bound `‖E‖ / (γ_1 - ‖E‖) < sin θ(w_1, \bar{w}_1)`, and constructs an alternative valid `cs_neg : CSDecomp` with identical `(c_j, s_j)` whose `x_1` has `‖x_1_neg - x_1‖ / ‖R⁻¹‖ = 2` at `E = 0`.
- **Amended statements (`GSVDConvergence.lean`)**:
  - `ReorthJBD.thm5_1_rsv_accur_aligned` proves the bound under the full gap `Q_A.singularValueGap i_n` (covering both `c_{k_0-1} - c_{k_0}` and `c_{k_0} - c_{k_0+1}` via `CSDecomp.singularValueGap_QA_characterization`), explicit acute-angle alignment `0 ≤ ⟪W.col i_n, wbar⟫`, and sharp factor `2` from `Matrix.norm_sub_rightSingularVector_le`.
  - `ReorthJBD.thm5_1_rsv_accur` and `ReorthJBD.thm5_1` prove the unconditional sign-free formulation asserting `∃ σ ∈ {1, -1}` with the same explicit bound.

## Source & Attribution

- **Title**: *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*
- **Author(s)**: Haibo Li
- **Copyright**: Copyright © 2023 Haibo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.06943 (`arXiv:2303.06943v2`); DOI: https://doi.org/10.1137/22m1541083; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Formalization Scope

This formalization covers **arXiv:2303.06943** (*The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations* by Haibo Li), placed strictly inside `namespace Papers.arxiv_2303_06943` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix-analysis and numerical-linear-algebra carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Scope

- **Deductive scope**: All theoretical definitions, algebraic decompositions, perturbation bounds, backward-error analyses, convergence/accuracy inequalities, analytic test-matrix families, non-degenerate joint witnesses, and amended statements from Sections 1–6 of `arXiv:2303.06943` are formalized in Lean 4.
- **Explicit non-formalized / contextual scope**:
  - Empirical MATLAB double-precision floating-point benchmark runs and numerical plots (Table 1 SuiteSparse matrix benchmarks and the numerical figures in Sections 4 and 6 plotting residuals and orthogonality trajectories) lie outside deductive theorem-proving scope; however, the analytic test-matrix families `{A_1, L_1}` and `{A_2, L_2}` constructed in Section 6 (including their compact QR factorizations, condition numbers, and exact GSVD components) are formally proved, and all hypotheses of the main theorems are jointly inhabited by a concrete non-degenerate `Fin 3` witness (`exists_joint_gsvd_rjbd_witness`).
  - Narrative references to rounding-error folklore or alternative algorithms mentioned in passing (e.g., modified vs. classical Gram–Schmidt floating-point stability, left singular vector extraction from `span(U_k)`, preconditioning/scaling heuristics in Section 7) are outside the proved theorem statements; note also that asymptotic big-`O` statements (Eq. (3.3), Theorem 4.1, Eq. (4.9), Theorem 4.5, Eq. (4.17), Theorem 5.1) are proved with explicit non-asymptotic bounds exhibiting exact dependence on `n`, `k`, `κ(C)`, `τ`, `θ_i`, `‖\widehat{B}_k⁻¹‖`, and `γ_i`.

---

## Module Map

| Source Location (`arXiv:2303.06943`) | Mathematical Content | Lean 4 Module(s) |
|:--- |:--- |:--- |
| Reusable singular vector perturbation theory | Simple singular value gap `singularValueGap`, adjacent-difference characterization, sharp `√2` single right singular vector `sin θ` and `2`-factor norm bounds, `Fin 3` sharpness witness | `PaperLib.Analysis.Matrix.SingularVectorPerturbation` |
| Reusable LS perturbation & Paige–Saunders theory | `pinvL2CondNumber` identities (extending `PaperLib.NumericalAnalysis.PseudoinverseConditioning`), direct LSQR range-projection bounds, rank-at-most-one `lsqrBackwardPerturb`, full-column-rank LS sensitivity | `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresPerturbation` |
| Reusable Paige Householder orthogonalization | `Fin.append`/`stackRows_mulVec` bridges, Paige reflections `paigeReflect`, orthogonalization decomposition `P₂₁ + M P₁₁ᵀ P₁₁ = Ubar`, `√2` backward error | `PaperLib.NumericalAnalysis.LinearAlgebra.PaigeUnitary` |
| Sections 2–5 shared block & bidiagonal bridges | `colsMatrix` column assembly, `topBlock`/`botBlock` slicing, `(I_m, 0)`/`(0, I_p)` selectors, Euclidean norm bridges, `upperBidiagOf` Gram off-diagonal cancellation | `Papers.arxiv_2303_06943.BlockBidiagonal` |
| Sections 1–2, 5 (Eq. (1.1), Theorem 2.1, Eq. (2.7), Eq. (5.1)) | `CompactQR` factorization & `pinv_C`, repaired `CSDecomp` (full column rank `r = n`), `fullC_eq_singularValue`, `gsvd_eq`, `col_X_normal` | `Papers.arxiv_2303_06943.GSVDDecomp` |
| Section 2 (Eqs. (2.1)–(2.6), (2.8)) | `ExactJBD`, `bidiag_gram_add_eq_one`, induced Lanczos bidiagonalizations `lanczos_QA` & `lanczos_QL`, projected relations `jbd4_eq`, `exists_fin_two_witness` | `Papers.arxiv_2303_06943.ExactJBD` |
| Sections 3–4 (Eq. (1.2), Eq. (3.1), Algorithm 3.1, Eqs. (3.11)–(3.14), (4.1)–(4.3), (4.6)) | `InaccurateJBD` & `ReorthJBD` structures, range containment, recurrences `eq_3_6`–`eq_3_12`, `eq_3_15`, CGS orthogonality `cgs_reorth_orthogonal` | `Papers.arxiv_2303_06943.Defs` |
| Section 3 (Theorems 3.1–3.2, Algorithm 3.1) | `eq_g_i`, `eq_3_3`, `eq_3_4`, `norm_gtilde_le_bound_g`, `thm_3_1`, first-step orthogonality loss, `recur1`/`recur2`, `loss1`, repaired `loss2`, `thm_3_2`, `alg2_init_vtilde`, `ReorthJBD.init`, `extendCGS` | `Papers.arxiv_2303_06943.InnerInaccuracy` |
| Section 4.1 (Theorems 4.1–4.2, Lemmas 4.3–4.4) | Paige reflection products `paigePhat`/`paigeReflectProd`, `lem4_1`, column-indexed repairs `lem4_2` & `lem4_3`, backward error theorem `thm4_1` (`n ≤ m`) | `Papers.arxiv_2303_06943.BidiagonalQA` |
| Section 4.2 (Theorem 4.5, Eq. (4.12), Lemma 4.6, Theorem 4.7, Eqs. (4.15)–(4.17)) | Growth factor `theta`, `sqrt_alpha_sq_add_beta_sq_le`, Lemma 4.6 (`lem4_5`), Theorem 4.5 diagonal perturbation `H` (`eq_3_18`, `abs_H_diag_le`), Theorem 4.7 (`Dhat`, `Ghat`, `eq_Qb1`, `eq_Qb2`, `spectralNorm_Ghat_le`) | `Papers.arxiv_2303_06943.BidiagonalQL` |
| Section 5 (Eqs. (5.1)–(5.3), Assumption 1, Theorem 5.1, iterative-solve accuracy bound for Eq. (5.3)) | `vector_gsvd_eq`, `BidiagSVD`, `xApprox`, `ls_x_eq`, `xApprox_ne_zero`, `Bbar_gram_sub_H_eq`, `RitzConvergenceAt`, repaired `thm5_1_sv_accur`/`thm5_1_rsv_accur`/`thm5_1`, `sov_accur_perturbed`/`sov_accur_lsqr_stop` | `Papers.arxiv_2303_06943.GSVDConvergence` |
| Section 6 (`{A_1, L_1}`, `{A_2, L_2}`) & joint witness | Analytic pairs `sec6A1`/`sec6L1` (`κ = 10^5`) and `sec6A2`/`sec6L2` (`κ = 10`, GSVD vectors), plus joint non-vacuity witness `exists_joint_gsvd_rjbd_witness` | `Papers.arxiv_2303_06943.Section6Examples` |
| Formalization notes counterexamples | Genuine-carrier counterexamples refuting the printed versions of Theorem 2.1, Eq. (3.8), Lemmas 4.3–4.4 (Eqs. (4.10)–(4.11)), and Theorem 5.1 (Eq. (5.6)) | `Papers.arxiv_2303_06943.Errata` |
| Umbrella re-export | Re-exports all 10 submodules under `Papers.arxiv_2303_06943` | `Papers.arxiv_2303_06943` |

---

## Theorem Correspondence

1. **QR, CS Decomposition & Exact JBD (`GSVDDecomp`, `ExactJBD`)**:
   - `CompactQR.exists_of_rank_eq` (Eq. (1.1)): compact QR factorization `C = stackRows A L = Q * R` whenever `rank C = n`.
   - `CSDecomp.exists_of_isOrthonormalCols` (Theorem 2.1, repaired to full column rank `r = n`), `CSDecomp.gsvd_eq` (Eq. (2.7)), `CSDecomp.col_X_normal` (Eq. (5.1)).
   - `ExactJBD.bidiag_gram_add_eq_one` (Eq. (2.4)), `ExactJBD.lanczos_QA` (Eq. (2.5)), `ExactJBD.lanczos_QL` (Eq. (2.6)), `ExactJBD.jbd4_eq` (Eq. (2.8)), and non-degenerate `k = 2` witness `ExactJBD.exists_fin_two_witness`.
2. **Inaccurate Inner Iterations & Loss of Orthogonality (`Defs`, `InnerInaccuracy`)**:
   - `InaccurateJBD.eq_g_i` (Eq. (3.2)), `InaccurateJBD.isLeastSquaresSol_zbar` (Eq. (3.4)), `InaccurateJBD.eq_3_3` (Eq. (3.5)), `InaccurateJBD.eq_3_4` (Eq. (3.6)), `InaccurateJBD.norm_gtilde_le_div`, `InaccurateJBD.norm_gtilde_le_bound_g` (Eq. (3.3)), `InaccurateJBD.thm_3_1` (Theorem 3.1).
   - `InaccurateJBD.first_step_orth_loss`, `InaccurateJBD.recur1` (Eq. (3.9)), `InaccurateJBD.recur2` (Eq. (3.10)), `InaccurateJBD.loss1` (Eq. (3.7)), `InaccurateJBD.loss2` (repaired Eq. (3.8)), `InaccurateJBD.thm_3_2` (Theorem 3.2).
   - `alg2_init_vtilde`, `ReorthJBD.init`, `ReorthJBD.extendCGS`, `ReorthJBD.extend_cgs_step` (Algorithm 3.1), plus `ReorthJBD.eq_3_6`–`ReorthJBD.eq_3_12` (Eqs. (3.11)–(3.14), (4.1)–(4.3)) and `ReorthJBD.eq_3_15` (Eq. (4.6)).
3. **Error Analysis of rJBD (`BidiagonalQA`, `BidiagonalQL`)**:
   - `ReorthJBD.lem4_1` (Theorem 4.1), `ReorthJBD.lem4_2` (repaired Lemma 4.3, Eq. (4.10)), `ReorthJBD.lem4_3` (repaired Lemma 4.4, Eq. (4.11)), `ReorthJBD.thm4_1` (Theorem 4.2, Eqs. (4.7)–(4.9)).
   - `ReorthJBD.lem4_5` (Lemma 4.6), `ReorthJBD.eq_3_18` & `ReorthJBD.H_eq_diagonal` & `ReorthJBD.abs_H_diag_le` (Theorem 4.5, Eq. (4.12)), `ReorthJBD.Dhat_upperTriangular`, `ReorthJBD.eq_Qb1` (Eq. (4.15)), `ReorthJBD.eq_Qb2` (Eq. (4.16)), `ReorthJBD.spectralNorm_Ghat_le` & `ReorthJBD.spectralNorm_Ghat_le_of_lanczos_cond_mul_lt_one` (Theorem 4.7, Eq. (4.17)).
4. **Convergence and Accuracy of GSVD Components (`GSVDConvergence`, `Section6Examples`)**:
   - `CSDecomp.vector_gsvd_eq` (Eq. (5.1)), `BidiagSVD.exists` (Eq. (5.2)), `ReorthJBD.ls_x_eq` (Eq. (5.3)), `ReorthJBD.xApprox_ne_zero`, `ReorthJBD.Bbar_gram_sub_H_eq`.
   - `RitzConvergenceAt` (Assumption 1), `ritzConvergenceAt_of_eq_n` (exact attainment at `k₀ = n`), `ReorthJBD.thm5_1_sv_accur` (Eq. (5.5)), `ReorthJBD.thm5_1_rsv_accur` & `ReorthJBD.thm5_1` (amended Theorem 5.1, Eq. (5.6)), `ReorthJBD.sov_accur_perturbed` & `ReorthJBD.sov_accur_lsqr_stop` (Section 5 iterative-solve accuracy bound for Eq. (5.3)).
   - `pinvL2CondNumber_sec6A1_sec6L1_linspace`, `sec6_gsvd2_rightVectors`, `pinvL2CondNumber_sec6A2_sec6L2_linspace`, and `exists_joint_gsvd_rjbd_witness`.

---
