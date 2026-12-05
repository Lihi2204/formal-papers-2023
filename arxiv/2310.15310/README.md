# Formalization of `arXiv:2310.15310v3` (Direct Interpolative i-iNFFT)

## Formalization Notes

The notes below record mathematical discrepancies and notation conventions identified in the source manuscript:

- **Preprint**: Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora, *"A direct solution to the interpolative inverse non-uniform fast Fourier transform (i-iNFFT) problem for spectral analyses of non-equidistant time-series data"*, `arXiv:2310.15310v3` (submitted 2023-10-23, updated 2024-02-27; LaTeX source `main.tex`).

Each itemized entry below states the section and equation numbers in `main.tex`, explains the discrepancy or convention, cites concrete Lean witnesses in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_15310/ErrataCounterexamples.lean) where applicable, and points to the formalized statements in [`Transforms.lean`](Papers/arxiv_2310_15310/Transforms.lean), [`Kernels.lean`](Papers/arxiv_2310_15310/Kernels.lean), [`Optimization.lean`](Papers/arxiv_2310_15310/Optimization.lean), or [`Orthogonality.lean`](Papers/arxiv_2310_15310/Orthogonality.lean).

---

### 1. Matrix-vector order and singular boundary weights in the Kailath/LU formulas (Section 4.1.2, Eqs. (55)–(58))

- **Source text (`main.tex`, Section 4.1.2, Eqs. (55)–(58))**: Applying Kailath's Woodbury identity (Eq. (55), `(X + Y Z)^{-1} = X^{-1} - X^{-1} Y (I + Z X^{-1} Y)^{-1} Z X^{-1}`) with `X = W_k^{-1}`, `Y = L`, `Z = U`, where `A A^H = L U` (Eq. (56)), Eq. (57) writes
  $$(W_k^{-1} + L U)^{-1} = W_k - W_k L (I + U W_k L)^{-1} U W_k,$$
  and Eq. (58) writes
  $$\hat{h}_k = A f(x_j)\bigl(W_k - W_k L (I + U W_k L)^{-1} U W_k\bigr).$$
  Two technical points require clarification:
  1. In Eq. (58), the column vector `A f(x_j)` is placed on the left of the `N × N` matrix `W_k - W_k L (I + U W_k L)^{-1} U W_k`, whereas the linear solve left-multiplies `A f(x_j)` by that matrix.
  2. Setting `X = W_k^{-1}` in Eq. (55) assumes `W_k` is invertible, whereas admissible frequency weights vanish at the Nyquist endpoints `±N/2` (as noted in Section 4.1.2 itself).
- **Formalization**: `Papers.arxiv_2310_15310.posDef_inv_add_lu_eq_kailath` and `Papers.arxiv_2310_15310.nonEquispaced_infft_sol_eq_kailath` (`Optimization.lean`) prove Eq. (57) and the left-multiplied form of Eq. (58) for positive-definite `W`, while `Papers.arxiv_2310_15310.stabilized_kailath_eq` and `Papers.arxiv_2310_15310.stabilized_kailath_mulVec_normal_eq` prove `(1 + W * (A * Aᴴ))⁻¹ * W = W - W * L * (1 + U * W * L)⁻¹ * U * W` and unconditional invertibility of `1 + U * W * L` for every positive-semidefinite (possibly singular) `W`. In addition, `Papers.arxiv_2310_15310.erratum_subkail_missing_U_counterexample` and `Papers.arxiv_2310_15310.erratum_final_missing_U_counterexample` (`ErrataCounterexamples.lean`) witness on a concrete `2 × 2` non-equispaced Sobolev instance that the right factor `U` in Eqs. (57)–(58) cannot be omitted.

---

### 2. Normal-matrix swap, gradient notation, and second-derivative test (Section 4.1, Eqs. (43)–(54); Section 4.2, Eqs. (59)–(61))

- **Source text (`main.tex`, Section 4.1, Eqs. (43)–(54), and Section 4.2, Eqs. (59)–(61))**:
  1. In Section 4.1, Eq. (43) prints the real cross-term `-2 Re(f(x_j)^H A^H h_k)` as `-2 f(x_j)^H A^H h_k`; Eq. (44) adds column `W_k^{-1} h_k` to row `h_k^H W_k^{-1}`; Eq. (46) writes `\frac{\partial \mathcal{L}}{\partial h_k} h_k^H A^H A h_k = 2 A A^H h_k`, swapping `A A^H` (from Eq. (43)) into `A^H A` (which in general neither matches in dimensions when `N ≠ M` nor commutes when `N = M` is non-normal); Eqs. (47)–(48) assign `A f(x_j)` to both `h_k^H A f(x_j)` and `f(x_j)^H A^H h_k`; and Eqs. (52)–(54) use fraction notation for matrix solves, with Eq. (54) labeling the closed-form equispaced solution vector `\nabla h_k` and writing `A f(x_j) W_k`.
  2. In Section 4.2, after computing `2 W_k^{-1}` and `2 A A^H` in Eqs. (59)–(60), Eq. (61) writes `\nabla^2 h_k = A A^H W_k + I_N`. This drops the factor `2` and multiplies the actual Hessian `2(W_k^{-1} + A A^H)` by `W_k`, yielding a matrix that neither equals the real second Fréchet derivative of the objective nor is Hermitian in general unless `A A^H` and `W_k` commute (the product of two PSD matrices is PSD only when they commute). In contrast, for any `W.PosDef` and any matrix `A`, `W^{-1} + A A^H` is unconditionally strictly positive definite without assuming `rank(A) = N` or commutativity.
- **Lean witnesses**:
  - `Papers.arxiv_2310_15310.erratum_normal_swap_counterexample` (`ErrataCounterexamples.lean`) proves on the square non-equispaced matrix `A = ndftTypeIMatrix 1 2 ![1 / 4, 1 / 2]` that `(A * Aᴴ) 0 1 - (Aᴴ * A) 0 1 = I - 1 ≠ 0`, so `Aᴴ * A ≠ A * Aᴴ`.
  - `Papers.arxiv_2310_15310.erratum_hessian_eq_zero_counterexample` proves on `dftMatrix 1 1` with Fejér weights `W = (1 / 2) • 1`, `y = ![1, 3]`, and `v = ![1, 0]` that the true real second Fréchet derivative `fderiv ℝ (fderiv ℝ ...) fhat v v` equals `8`, disagreeing with the quadratic form of `A A^H W + I = 2 • W + 1` (which evaluates to `2`), and witnesses `(W₁⁻¹ + A₁ * A₁ᴴ).PosDef` on the non-equispaced Sobolev pair `(W₁, A₁)`.
- **Formalization**: `Papers.arxiv_2310_15310.hasFDerivAt_infftObjective`, `Papers.arxiv_2310_15310.posDef_inv_add_self_mul_conjTranspose`, `Papers.arxiv_2310_15310.hasFDerivAt_fderiv_infftObjective`, `Papers.arxiv_2310_15310.infftHessianCLM_pos`, `Papers.arxiv_2310_15310.isLeast_infftObjective`, `Papers.arxiv_2310_15310.searle_inv_add_smul_one_eq_inv_mul`, and `Papers.arxiv_2310_15310.equispaced_infft_sol_eq_searle` (`Optimization.lean`).

---

### 3. Appendices A–B: missing `1/M` factor, omitted `N ≤ M` bound, and geometric-series slips (Appendix A, Eqs. (65)–(70); Appendix B, Eqs. (71)–(75))

- **Source text (`main.tex`, Appendices A–B, Eqs. (65)–(75))**:
  1. Appendix A (Eqs. (65)–(66)) drops the `1/M` factor from the Fourier exponents, yielding `e^{2\pi i j (k_a - k_f)} = 1` for all integers `j, k_a, k_f`.
  2. Eq. (69) prints `z e^{i \theta j} = z` instead of `z e^{i \theta} = z` (and omits the periodicity condition `e^{i \theta M} = 1`).
  3. Eq. (70) states `A A^H = M I_N` without the frequency bound `N ≤ M` (`n_0 ≤ m_0`); when `M > 0` and `N > M`, aliasing produces nonzero off-diagonal entries.
  4. Appendix B opening prose writes `z = 1` when `\theta = 0` (instead of `M`); Eq. (71) prints the lower summation index of the finite geometric series as `i = n` instead of `k = 0`; Eq. (73) prints `(1 - e^{i \theta (M - 1)}) / (1 - e)` instead of `e^{-i \theta M / 2} (1 - e^{i \theta M}) / (1 - e^{i \theta})`; the remark after Eq. (74) sets `e^{-i \theta M / 2} = -1` unconditionally, which fails whenever `k_a - k_f` is even (`M = 2 m_0`) or for general `\theta`; and the non-equidistant domain `[-M/2, M/2 - 1)` is empty at `M = 1`.
- **Lean witnesses**:
  - `Papers.arxiv_2310_15310.erratum_appA_missing_M_counterexample`: at `m0 = 1, n0 = 1`, `k_f = 0, k_a = 1`, the unscaled sum equals `2 ≠ 0`.
  - `Papers.arxiv_2310_15310.erratum_appA_missing_le_counterexample`: for `dftMatrix 1 2` (`M = 2 < N = 4`), `(A * Aᴴ) 0 2 = 2 ≠ 0`.
  - `Papers.arxiv_2310_15310.erratum_appB_geom_and_eval_counterexample`: at `M = 4`, `\theta = 0` sums to `4 ≠ 1`, while `\theta = \pi` gives sum `0` yet `(1 - e^{i\pi (4-1)}) / (1 - e) ≠ 0` and `e^{-i\pi (4/2)} = 1 ≠ -1`.
- **Formalization**: `Papers.arxiv_2310_15310.sum_Ico_centered_exp_mul_eq_self`, `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_iff`, `Papers.arxiv_2310_15310.sum_Ico_centered_exp_geom`, `Papers.arxiv_2310_15310.sum_Ico_succ_bot_centered_exp_of_exp_ne_one`, `Papers.arxiv_2310_15310.exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne_of_two_le` (on `[-M/2, M/2 - 1)` for `2 ≤ M`), and `Papers.arxiv_2310_15310.exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne` (on `[-M/2, M/2)` for all `0 < M`) (`Orthogonality.lean`).

---

### 4. Oscillatory kernel norm `||g||_{1,N}` in the Sobolev kernel (Section 2.5, Eqs. (21) & (23))

- **Source text (`main.tex`, Section 2.5, Eqs. (21) & (23))**: Defining
  $$\|g\|_{1,N} = \sum_{k=-N/2}^{N/2} g\!\left(\frac{k}{N}\right) e^{2\pi i k x}$$
  in Eq. (21) with the oscillatory factor `e^{2\pi i k x}` and normalizing `S_{\alpha,\beta,\gamma,N}` in Eq. (23) by `(1 + e^{-2\pi i x}) / (2 \|g_{\alpha,\beta,\gamma}\|_{1,N}) \sum_{k=-N/2}^{N/2} g(k/N) e^{2\pi i k x}` causes the trigonometric sum to cancel the denominator whenever `\|g\|_{1,N} ≠ 0`, collapsing `S_{\alpha,\beta,\gamma,N}(x)` to `(1 + e^{-2\pi i x}) / 2` independently of `g` and `N` (whereas Kunis–Potts 2007 normalizes by the scalar discrete `ℓ¹` sum `∑_k |g(k/N)|`).
- **Lean witness**: `Papers.arxiv_2310_15310.sobolevKernelLiteral_collapse` and `Papers.arxiv_2310_15310.exists_sobolevKernelLiteral_ne_sobolevKernel` (`Kernels.lean`), instantiated in `Papers.arxiv_2310_15310.erratum_sobolev_osc_norm_counterexample` (`ErrataCounterexamples.lean`) at `n0 = 2, α = 1, γ = 1 / 100, x = 1 / 4`.
- **Formalization**: `Papers.arxiv_2310_15310.sobolevDiscreteL1Norm`, `Papers.arxiv_2310_15310.sobolevKernel`, `Papers.arxiv_2310_15310.sobolevKernel_zero`, and `Papers.arxiv_2310_15310.sobolevKernel_eq_sum` (`Kernels.lean`).

---

### Minor Notation and Domain Conventions

- **Even-length centered ranges (Section 2, Appendices A–B)**: Index ranges written `-M/2, ..., M/2 - 1` and `-N/2, ..., N/2 - 1` implicitly take `M = 2 m_0 > 0` and `N = 2 n_0`, formalized explicitly via `centeredIdx`.
- **DFT matrix dimensions and truncation (Section 2.1, Eqs. (3)–(6))**: The sentence immediately preceding Eq. (3) writes `f_k = F f_j` once (then `h_k = F f_j` after Eq. (4)), and Eqs. (3)–(4) print subscript `j, k ∈ N, M` for both `F` (`N × M`) and `F^{-1}` (`M × N`). Moreover, `(1/M) F^H = F^{-1}` (Eq. (5)) is a genuine two-sided inverse only when `N = M > 0`; under strict truncation `N < M`, `idftMatrix m0 n0` is a right inverse (`F * idftMatrix = 1`) but not a left inverse (`idftMatrix_mul_dftMatrix_ne_one`), matching the prose remark after Eq. (2).
- **Weighted norm and Frobenius subscript (Section 1.1; Section 2.3, Eq. (13); Section 4.1, Eq. (41))**: Section 1.1 explicitly defines `||x||_{W_k^{-1}} := x^H W_k^{-1} x` (already quadratic, matching Eq. (41) and Eq. (42)), while Eqs. (13) and (41) use the Frobenius subscript `F` on vector `ℓ²` norms `||f(x_j) - A^H \hat{h}_k||_F^2`.
- **Sobolev weight exponent specialization (Section 2.5, Eq. (22))**: `sobolevRawWeightGen` formalizes Eq. (22) for arbitrary `β : ℕ`, while `sobolevRawWeight` and `sobolevWeight` specialize to `β = 2`.
- **Additional sharpness witnesses (`ErrataCounterexamples.lean`)**: `erratum_dft_self_inversion_counterexample`, `erratum_searle_diag_inversion_counterexample`, and `erratum_appA_conjTranspose_mul_self_counterexample` provide concrete witnesses confirming the necessity of the exact scaling and matrix order printed in `main.tex` (v3): the `1/M` factor in Eq. (5) (`Fᴴ ≠ F⁻¹`), the `(M W_k)^{-1}` form in Section 4.1.1 (`(1/M) W⁻¹ ≠ M W`), and `A A^H` rather than `A^H A` for rectangular `N < M` in Appendix A.

## Source & Attribution

- **Title**: *A direct solution to the interpolative inverse non-uniform fast Fourier transform (i-iNFFT) problem for spectral analyses of non-equidistant time-series data*
- **Authors / Creators**: Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora
- **Copyright Notice**: Copyright © 2023–2024 Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora (retained under the source license; no separate copyright line appears in `main.tex`)
- **Source Identifier & URL**: [`arXiv:2310.15310v3`](https://arxiv.org/abs/2310.15310) (submitted 2023-10-23, updated 2024-02-27, `math.NA`; LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**), <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this formalization are provided "as-is" without warranties or representations of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2310_15310/` and `Papers/arxiv_2310_15310.lean`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:2310.15310v3`. Printed mathematical formulas containing typos or algebraic slips in the source preprint are accompanied by concrete witnesses and repaired statements in `## Formalization Notes` and `Papers/arxiv_2310_15310/ErrataCounterexamples.lean`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, theorems, derivations, identities, variational characterizations, and appendices in **Sections 1–2, Section 4, and Appendices A–B** of `arXiv:2310.15310v3` (`main.tex`), including Lemmas 2.1–2.2 and Theorems 2.3–2.4. All declarations are verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

**Sections outside formal scope**: Section 3 (*Prior Art*) surveys related literature (LSSA, Lomb–Scargle periodogram, SSA); Section 5 (*Analysis of Remote Sensor Data*) describes remote soil-temperature sensor measurements in Sierra Nevada National Park, hardware/software environments, cross-validation tables/plots (Tables I–IV, Figures 2–5), and the heuristic SGD time-label procedure (Algorithm 1); and Section 6 (*Conclusion*) summarizes empirical findings. Accordingly, those survey and empirical benchmark sections are not formalized.

## Module Structure & Source Mapping

All declarations live in `namespace Papers.arxiv_2310_15310` and are re-exported by [`Papers/arxiv_2310_15310.lean`](Papers/arxiv_2310_15310/).

| Module | Source sections / items | Main mathematical content |
|:--- |:--- |:--- |
| [`Transforms.lean`](Papers/arxiv_2310_15310/Transforms.lean) | Sections 2.1–2.3 (Eqs. (1)–(11), Lemma 2.1, Lemma 2.2) | Centered indexing `centeredIdx` on `Fin (2 * h)` (`≃ Finset.Ico (-h) h ≃ ZMod (2 * h)`); Type I/II/III NDFT matrices `ndftTypeIMatrix`, `ndftTypeIIMatrix`, `ndftTypeIIIMatrix`; equispaced `dftMatrix` / `idftMatrix`; row orthogonality `F * Fᴴ = (2 * m0) • 1` (`n0 ≤ m0`), two-sided inversion (`n0 = m0`), failure of left-inversion under strict frequency truncation (`n0 < m0`), and equivalence with Mathlib's `ZMod.dft`. |
| [`Kernels.lean`](Papers/arxiv_2310_15310/Kernels.lean) | Sections 2.3 & 2.5 (Theorems 2.3–2.4, Eqs. (12)–(23)) | Weighted residual `weightedResidualNormSq` bridged to `Matrix.IsLeastSquaresSol` and normal equations; constrained weighted spectral energy `weightedSpectralEnergy` with Moore–Penrose feasibility (`CFC.sqrt W`), Pythagorean optimality, and Gram invertibility; Kunis–Potts bounded-variation admissibility `IsAdmissibleWeight` (with tent witness); modified Fejér kernel `modifiedFejerKernel` (via `AddCircle.circleFejerKernel`); Sobolev weight `sobolevWeight` and kernel `sobolevKernel` (both literal `sobolevKernelLiteral` and repaired scalar `L^1`-normalized `sobolevKernel`). |
| [`Optimization.lean`](Papers/arxiv_2310_15310/Optimization.lean) | Sections 4.1–4.2 (Eqs. (41)–(61)) | Regularized objective `infftObjective` and quadratic polynomial expansion; real Fréchet gradient `infftGradCLM` and Hessian `infftHessianCLM` on `EuclideanSpace ℂ`; unconditional positive definiteness of `W⁻¹ + A * Aᴴ` for all `W.PosDef` and all `A`; strict convexity and global uniqueness; equispaced Searle push-through `(W⁻¹ + M • 1)⁻¹ = (M • W + 1)⁻¹ * W`; complex Hermitian semidefinite `LDLᴴ` and unpivoted `LU` factorization (`nonEquispacedLower`, `nonEquispacedUpper`); unconditional invertibility of `1 + U * W * L` and stabilized Kailath identity valid even for singular `W.PosSemidef`. |
| [`Orthogonality.lean`](Papers/arxiv_2310_15310/Orthogonality.lean) | Appendices A–B (Eqs. (63)–(75); Lemmas 2.1–2.2) | Fleet–Jepson index-shift invariance proof of `dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ = (2 * m0) • 1 ↔ n0 ≤ m0` (`0 < m0`) plus the `m0 = 0` boundary case; repaired centered finite geometric series over `Finset.Ico (-m0) m0`; boundary-splitting identity; constructive existence of strictly increasing non-equispaced grids in `[-M / 2, M / 2)` (and `[-M / 2, M / 2 - 1)` for `2 ≤ M`) falsifying orthogonality `A * Aᴴ = M • 1` for every `0 < M` and `0 < n0`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2310_15310/ErrataCounterexamples.lean) | Discrepancy and sharpness witnesses across Sections 2.1, 2.5, 4.1–4.2, Appendices A–B | Concrete witness theorems on genuine `ndftTypeIMatrix`, `dftMatrix`, positive modified Fejér / Sobolev weights, and `EuclideanSpace ℂ` Hessian evaluations paired with the repaired results. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2310_15310
```
