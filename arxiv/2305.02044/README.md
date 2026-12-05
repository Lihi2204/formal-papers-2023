# Formalization of `arXiv:2305.02044`: *Estimating the error in CG-like algorithms for least-squares and least-norm problems*

## Formalization Notes

The following three statements in `main.tex` (`arXiv:2305.02044v1`, Jan Papež and Petr Tichý, *Estimating the error in CG-like algorithms for least-squares and least-norm problems*) do not hold as printed and are amended in this formalization, with compiling Lean 4 counterexamples included.

### 1. Search-direction recurrence sign in LSQR (Algorithm 4, line 19) and PLSQR (Algorithm 9, line 20)

- **Compiled location**: Algorithm 4, line 19 (`main.tex`, line 321) and Algorithm 9, line 20 (`main.tex`, line 993).
- **Compiled statement**:
  $$w_{k+1} = v_{k+1} + (\theta_{k+1} / \rho_k) w_k, \qquad \hat{w}_{k+1} = \hat{v}_{k+1} + (\hat{\theta}_{k+1} / \hat{\rho}_k) \hat{w}_k.$$
- **Note**: In Paige–Saunders LSQR (Paige and Saunders, 1982), the upper bidiagonal matrix $R_k$ has diagonal entries $\rho_1, \dots, \rho_k$ and superdiagonal entries $\theta_2, \dots, \theta_k$, so solving $R_k^T W_k^T = V_k^T$ requires $v_{k+1} = w_{k+1} + (\theta_{k+1} / \rho_k) w_k$, i.e., $w_{k+1} = v_{k+1} - (\theta_{k+1} / \rho_k) w_k$. Using $+$ instead of $-$ breaks the bidiagonal relation $V_k = W_k R_k$, violates Lemma 1 ($A^T(b - A x_k) = -\theta_{k+1}\phi_k v_{k+1}$), and prevents finite termination on nonsingular $2 \times 2$ systems.
- **Counterexample and formalization**:
  - Counterexample: [`exists_lsqr_plus_sign_breaks_lemma1`](Papers/arxiv_2305_02044/LSQRError.lean) constructs $A = \begin{pmatrix} 3 & 4 \\ 0 & 15 \end{pmatrix}$ and $b = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, where the repaired $-$ recurrence reaches the exact solution $x_2 = (1/3, 0)^T$ satisfying Lemma 1, whereas the printed $+$ recurrence produces an iterate $x_2^+$ violating Lemma 1.
  - Repair: [`lsqrStep`](Papers/arxiv_2305_02044/LSQR.lean) and [`plsqrStep`](Papers/arxiv_2305_02044/Preconditioned.lean) implement $w_{k+1} = v_{k+1} - (\theta_{k+1} / \rho_k) w_k$ and $\hat{w}_{k+1} = \hat{v}_{k+1} - (\hat{\theta}_{k+1} / \hat{\rho}_k) \hat{w}_k$.

### 2. Sign of $\ell_{k-1}^{(w)}$ in Theorem 1

- **Compiled location**: Theorem 1 and its proof (`main.tex`, lines 528 and 564).
- **Compiled statement**:
  $$\| x - x_{k-1} \|_{A^T A}^2 - \| x - x_k \|_{A^T A}^2 = \phi_k^2 \left(1 + \ell_{k-1}^{(w)} - \ell_k^{(w)}\right).$$
- **Note**: Because the corrected LSQR recurrence is $w_k = v_k - (\theta_k / \rho_{k-1}) w_{k-1}$, taking the inner product with the unit vector $v_k$ gives
  $$v_k^T w_k = v_k^T \left(v_k - \frac{\theta_k}{\rho_{k-1}} w_{k-1}\right) = 1 - \frac{\theta_k}{\rho_{k-1}} v_k^T w_{k-1} = 1 - \ell_{k-1}^{(w)},$$
  rather than $1 + \ell_{k-1}^{(w)}$. Consequently, the single-step finite-precision error identity has $-\ell_{k-1}^{(w)}$ instead of $+\ell_{k-1}^{(w)}$.
- **Counterexample and formalization**:
  - Counterexample: [`exists_thm1_plus_sign_counterexample`](Papers/arxiv_2305_02044/LSQRError.lean) exhibits $2 \times 2$ real vectors satisfying all hypotheses of Theorem 1 with $\ell_{k-1}^{(w)} = 3/5 \neq 0$, where $\phi_k^2(1 - \ell_{k-1}^{(w)} - \ell_k^{(w)})$ equals $\|A(x - x_{k-1})\|^2 - \|A(x - x_k)\|^2 = 0$, whereas the printed $\phi_k^2(1 + \ell_{k-1}^{(w)} - \ell_k^{(w)})$ evaluates to $6/5 \neq 0$.
  - Repair: [`lsqr_error_sq_sub`](Papers/arxiv_2305_02044/LSQRError.lean) and [`lsqrIter_error_sq_sub`](Papers/arxiv_2305_02044/LSQRError.lean) prove $\|A(x - x_{k-1})\|^2 - \|A(x - x_k)\|^2 = \phi_k^2 (1 - \ell_{k-1}^{(w)} - \ell_k^{(w)})$.

### 3. Krylov subspace generator for preconditioned CGNE and CRAIG (Section 4.2)

- **Compiled location**: `main.tex`, line 1018 (Section 4.2).
- **Compiled statement**: Preconditioned CGNE and CRAIG minimize $\|x - x_k\|^2$ over the affine space
  $$x_0 + \mathcal{K}_k\left(L^{-1} A^T A L^{-T},\; A^T L^{-T} L^{-1} r_0\right).$$
- **Note**: With $\hat{A} = L^{-1} A$ ($L \in \mathbb{R}^{m \times m}$, $A \in \mathbb{R}^{m \times n}$), the normal-equation operator acting on $\mathbb{R}^n$ is $\hat{A}^T \hat{A} = A^T L^{-T} L^{-1} A$. When $m \neq n$, the product $L^{-1} A^T A L^{-T}$ is not even dimensionally well-typed; when $m = n$, $L^{-1} A^T A L^{-T} \neq A^T L^{-T} L^{-1} A$ in general.
- **Counterexample and formalization**:
  - Counterexample: [`exists_line1018_krylov_generator_ne`](Papers/arxiv_2305_02044/Preconditioned.lean) exhibits $2 \times 2$ matrices $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $L = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ ($\det L = 1$) for which $L^{-1} A^T A L^{-T} \neq A^T L^{-T} L^{-1} A$.
  - Repair: [`pcgneIter_sub_mem_krylovSubspace`](Papers/arxiv_2305_02044/Preconditioned.lean) proves $x_k - x_0 \in \mathcal{K}_k(A^T L^{-T} L^{-1} A,\; A^T L^{-T} L^{-1}(b - A x_0))$.

## Source & Attribution

- **Title**: *Estimating the error in CG-like algorithms for least-squares and least-norm problems*
- **Author(s)**: Jan Papež, Petr Tichý
- **Copyright**: Copyright © 2023 Jan Papež, Petr Tichý (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.02044 (`arXiv:2305.02044v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Jan Papež and Petr Tichý, *Estimating the error in CG-like algorithms for least-squares and least-norm problems* (`arXiv:2305.02044v1`, `main.tex`). All declarations live inside `namespace Papers.arxiv_2305_02044` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2305_02044.lean`](Papers/arxiv_2305_02044/): Root umbrella importing all submodules below.
- [`ConjugateGradient.lean`](Papers/arxiv_2305_02044/ConjugateGradient.lean) (Section 1, Algorithms 1 and 2):
  - Hestenes–Stiefel CG algorithm (`CGState`, `cgInit`, `cgStep`, `cgIter`), orthogonality (`cgIter_orthog_of_posDef`), single-step energy-norm drop (`inner_sub_sq_step_of_isHermitian`, `energyNorm_sq_sub_step`, `energyNorm_sq_sub_cgIter_succ`), telescoping identity (`hestenesStiefel_energyNorm_sq`, `hestenesStiefel_energyNorm_sq_of_posDef`), lower-bound estimator `Δ_{ℓ:k}` (`cgDelta`, `cgEstimate`, `cgEstimate_le_energyNorm_sq`), relative error guarantee (`error_le_div_one_sub_of_relError_le`), and the Meurant–Papež–Tichý adaptive delay rule (`windowSum`, `adaptiveCutoffIndex`, `adaptiveMaxRatio`, `adaptiveDelay`, `adaptiveDelay_spec`, `exists_cgEstimate_adaptiveDelay_fin_two`).
- [`CGLS.lean`](Papers/arxiv_2305_02044/CGLS.lean) (Sections 2.1–2.2, Algorithm 3):
  - Orthogonal residual decomposition (`inner_min_residual_sub_residual_eq_zero`, `norm_toEuclideanLin_sub_sq_eq_residual_sq_sub`), Euclidean error bound via smallest singular value (`norm_sub_le_inv_sigma_mul_norm_toEuclideanLin`), CGLS algorithm (`CGLSState`, `cglsInit`, `cglsStep`, `cglsIter`), exact correspondence with `NormalCGState` (`cglsIter_eq_normalCGIter`), Hestenes–Stiefel telescoping and lower-bound estimator `Δ^{CGLS}_{ℓ:k}` (`cglsEstimate`, `cglsIter_hestenes_stiefel_telescoping`, `cglsEstimate_le_norm_toEuclideanLin_sub_sq`), and relative energy error (`cglsIter_rel_energy_error_eq`).
- [`LSQR.lean`](Papers/arxiv_2305_02044/LSQR.lean) (Section 2, Algorithm 4 and Lemma 1):
  - Golub–Kahan upper bidiagonalization and LSQR iteration (`LSQRState`, `lsqrRho`, `lsqrCos`, `lsqrSin`, `lsqrThetaNext`, `lsqrRhoBarNext`, `lsqrPhi`, `lsqrPhiBarNext`, `lsqrInit`, `lsqrStep`, `lsqrIter`), bidiagonal normal-equation factorization (`lsqrBidiagMat`, `transpose_mul_self_mul_eq_tridiag`), Givens QR decomposition (`lsqrGivens`, `lsqrQ`, `lsqrQ_mul_bidiag_and_rhs`), and Lemma 1 (`lsqr_transpose_mulVec_residual`).
- [`LSQRError.lean`](Papers/arxiv_2305_02044/LSQRError.lean) (Section 2.3, Theorem 1):
  - Local orthogonality coefficients `ℓ_k^{(w)}` (`lsqrLocalOrthog`, `lsqrIterLocalOrthog`), trigonometric scalar identities (`lsqr_neg_theta_mul_phi_eq`, `lsqr_beta_mul_alpha_eq`), finite-precision Theorem 1 (`lsqr_error_sq_sub`, `lsqr_error_sq_sub_one`), exact-arithmetic Hestenes–Stiefel telescoping and lower-bound estimator `Δ^{LSQR}_{ℓ:k}` (`lsqr_hestenes_stiefel_sum`, `lsqrEstimate`), CGLS–LSQR local orthogonality equivalence (`lsqrLocalOrthog_eq_neg_inner_div`), unconditional algorithm-level bridges (`lsqrIter_transpose_toEuclideanLin_residual`, `lsqrIter_error_sq_sub`, `lsqrIter_hestenes_stiefel_telescoping`, `lsqrEstimate_le_norm_toEuclideanLin_sub_sq`, `lsqrIter_rel_energy_error_eq`), and counterexamples for the sign misprints in Algorithm 4 and Theorem 1 (`exists_lsqr_plus_sign_breaks_lemma1`, `exists_thm1_plus_sign_counterexample`).
- [`Craig.lean`](Papers/arxiv_2305_02044/Craig.lean) (Sections 3.1–3.3, Algorithms 5 and 6):
  - Least-norm characterization (`craig_energyNorm_sub_eq_norm_sub_sq`, `craig_min_norm_pythagoras`), CGNE algorithm (`CGNEState`, `cgneInit`, `cgneStep`, `cgneIter`), equivalence with `NormalCGState` (`cgneIter_eq_normalCGIter`), Hestenes–Stiefel estimator `Δ^{CGNE}_{ℓ:k}` (`cgneEstimate`, `cgneIter_hestenes_stiefel_telescoping`), CRAIG algorithm (`CraigState`, `craigInit`, `craigStep`, `craigIter`), residual factorization (`craigIter_residual_factorization`), bridge to `Matrix.craigIterate` (`craigIterate_mulVec_sub_eq`), finite-precision and exact-arithmetic Hestenes–Stiefel error identities for `Δ^{CRAIG}_{ℓ:k}` (`craigEstimate`, `craigIter_norm_sub_sq_sub_succ_eq`, `craigIter_hestenes_stiefel_telescoping`, `craigEstimate_le_norm_sub_sq`, `craigIter_exact_orthogonality`, `craigIter_exact_hestenes_stiefel_telescoping`).
- [`Preconditioned.lean`](Papers/arxiv_2305_02044/Preconditioned.lean) (Section 4, Algorithms 7–11):
  - Split-preconditioned least-squares equivalence (`isLeastSquaresSol_iff_mul_transpose_inv`, `norm_mul_transpose_inv_toEuclideanLin_sub_sq`), PCGLS (`PCGLSState`, `pcglsInit`–`pcglsIter`, `pcglsEstimate`, `pcglsIter_eq_cglsIter_hat`, `pcglsIter_hestenes_stiefel_telescoping`), PLSQR (`PLSQRState`, `plsqrInit`–`plsqrIter`, `plsqrEstimate`, `plsqrLocalOrthog`, `plsqrIter_eq_lsqrIter_hat`, `plsqrIter_hestenes_stiefel_telescoping`), PCGNE (`PCGNEState`, `pcgneInit`–`pcgneIter`, `pcgneEstimate`, `pcgneIter_eq_cgneIter_hat`, `pcgneIter_hestenes_stiefel_telescoping`, corrected Krylov containment `pcgneIter_sub_mem_krylovSubspace`, counterexample `exists_line1018_krylov_generator_ne`), and PCRAIG (`PCraigState`, `pcraigInit`–`pcraigIter`, `pcraigEstimate`, `pcraigIter_eq_craigIter_hat`, `pcraigIter_hestenes_stiefel_telescoping`, `pcraigIter_exact_hestenes_stiefel_telescoping`).

## Scope & Notes

- All mathematical definitions, algorithms, lemmas, and theorems in Sections 1–4 of `arXiv:2305.02044v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 and Section 6 consist of numerical experiment figures and tables illustrating the estimators from Sections 1–4 (with the Section 6 relative error formula `(‖e_{k+1}‖ / ‖e_0‖)^2 = 1 - Δ_{0:k} / ‖e_0‖^2` formalized in `CGLS.lean`, `LSQRError.lean`, and `Craig.lean`).
- Three minor typographical sign/operator-order discrepancies in `main.tex` were identified, shown not to hold as printed via counterexample, and repaired in the formalization; see [Formalization Notes](#formalization-notes).
