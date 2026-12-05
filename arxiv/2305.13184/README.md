# Formalization of `arXiv:2305.13184v2` — *A matrix model of a non-Hermitian $\beta$-ensemble*

Lean 4 (`v4.36.0`, `module` system) formalization of Francesco Mezzadri and Henry Taylor, *A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v2`, compiled source `betaEnsembles_revised.tex`; published in *Random Matrices: Theory and Applications* **14**(1), 2450027, 2025, DOI `10.1142/S2010326324500278`), exported via [Papers/arxiv-2305.13184.lean](Papers/arxiv_2305_13184/) (`Papers.«arxiv-2305.13184»`).

## Formalization Notes

The notes below record statement adjustments and clarifications identified while formalizing Francesco Mezzadri and
Henry Taylor, *A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v2`, compiled
source `betaEnsembles_revised.tex`; published in *Random Matrices: Theory and Applications* **14**(1),
2450027, 2025, DOI `10.1142/S2010326324500278`), under the paper's own standing definitions and assumptions.

### 1. Theorem 1.1 and Eq. (1.5): dependent weight $r_n = 1 - \sum_{k=1}^{n-1} r_k$ and unordered-spectrum $1/n!$ factor

- **Compiled statement**: In Theorem 1.1 (`betaEnsembles_revised.tex`, Eq. (1.4)–(1.5)), the joint
  eigenvalue density $P_\beta(\boldsymbol{\lambda})$ is written without an explicit $1/n!$
  unordered-spectrum factor, and the text immediately following Eq. (1.5) prints
  $r_n = -r_1 - \dotsb - r_{n-1}$.
- **Mathematical analysis**: Throughout Section 2 (Lemma 2.1, Eqs. (2.6) and (2.17)) and Section 3
  (Eq. (3.5)), the canonical eigenvector normalization is $r_1 + \dotsb + r_n = 1$, i.e.,
  $r_n = 1 - \sum_{k=1}^{n-1} r_k$. Moreover, the spectral map $(\mathbf{r}', \boldsymbol{\lambda}) \mapsto (\mathbf{a}, \mathbf{b})$
  is globally $n!$-to-$1$ onto $\mathbb{C}^{2n-1}$ (bijective on each Weyl chamber), so integrating the
  unordered-eigenvalue density $P_\beta(\boldsymbol{\lambda})$ over $\mathbb{C}^n$ requires an overall
  factor $1/n!$ (equivalently, restriction to an ordered Weyl chamber with $n!$ in the chamber density).
- **Adjusted formulations (`Papers.«arxiv-2305.13184»`)**:
  - `fullWeightsC` (`SpectralBijection.lean`) defines $r_n = 1 - \sum_{k=1}^{n-1} r_k$, and
    `eigenvalueEigenvectorFactor_eq_polar` (`EigenvalueDensity.lean`) integrates over $\mathbb{C}^{n-1}$
    with $|1 - \sum_{j=1}^m r_j|^{\beta/2 - 2}$.
  - `eigenvalueJointDensity`, `lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity`,
    `lintegral_eigenvalueJointDensity_eq_one`, `map_orderedEigenvalues_tridiagBetaMeasure`, and
    `symmetrized_map_orderedEigenvalues_eq_withDensity` (`EigenvalueDensity.lean`) incorporate the
    exact $(m + 1)!$ normalization and Weyl-chamber/symmetrized pushforward laws.

### 2. Eq. (1.6) and Eq. (4.4): convention for the exponent $g(\boldsymbol{\lambda}, \mathbf{r})$

- **Compiled statement**: In `betaEnsembles_revised.tex` (Eq. (1.6) and Section 4, Eq. (4.4)), the
  exponent is defined as
  $$g(\boldsymbol{\lambda}, \mathbf{r}) = \frac{1}{2}\left(\sum_{j=1}^n |a_j|^2 + \sum_{j=1}^{n-1} |b_j|^2 + n - 1\right) - \frac{1}{2}\sum_{j=1}^n |\lambda_j|^2 = \frac{1}{2}\sum_{1 \le j < k \le n} |N_{jk}|^2 \ge 0,$$
  which shifts the Gaussian exponent $\frac{1}{2}(\sum |a_j|^2 + \sum |b_j|^2)$ from Eq. (4.1) by $+(n-1)/2$.
- **Mathematical analysis**: Because $\|T\|_{\mathrm{F}}^2 = \sum_{j=1}^n |a_j|^2 + \sum_{j=1}^{n-1} |b_j|^2 + (n - 1) = \sum_{j=1}^n |\lambda_j|^2 + \|N\|_{\mathrm{F}}^2$, omitting the $+(n-1)/2$ shift from `specExponent` keeps `tridiagNormConst` equal to $Z_\beta$ in Eq. (4.1) without an $e^{(n-1)/2}$ discrepancy (`lintegral_eigenvalueJointDensity_eq_one`). Under this unshifted convention, $2\,\mathrm{specExponent} = \|N\|_{\mathrm{F}}^2 - (n - 1) \ge -(n - 1)$.
- **Formalized results (`Papers.«arxiv-2305.13184»`)**:
  - `schur_reconstructTridiag` and `neg_half_nat_le_specExponent` (`EigenvalueDensity.lean`) prove
    `2 * specExponent m r' lam = ‖N‖ ^ 2 - m` and `-(m : ℝ) / 2 ≤ specExponent m r' lam`.
  - `specExponent_neg_witness` (`EigenvalueDensity.lean`) records that the unshifted `specExponent`
    takes the value `-16 / 81 < 0` at $n = 2$ ($m = 1$), $r_1 = 1/3$, $\boldsymbol{\lambda} = (1, 0)$.

### 3. Eq. (4.6a): left-eigenvector asymptotic order $\mathbf{l}_{j+1} = O(\lambda_k^{-j})$

- **Compiled statement**: Eq. (4.6a) (`betaEnsembles_revised.tex`, Section 4) asserts that for all
  $j = 1, \dots, n - 1$ and $k = 1, \dots, n$, as $\lambda_k \to \infty$ (with the remaining
  spectral coordinates fixed in generic position),
  $$\mathbf{r}_{j+1}^t = O(\lambda_k^j), \qquad \mathbf{l}_{j+1} = O(\lambda_k^{-j}).$$
- **Mathematical analysis**: While $\mathbf{r}_{j+1}^t = O(\lambda_k^j)$ and the matrix-entry
  bounds $a_{n-j+1} = O(\lambda_k)$ and $b_{n-j} = O(\lambda_k^2)$ (Eq. (4.6b)) hold
  universally—so the $O(|\lambda_k|^4)$ growth bound (Eq. (4.5)) on $g(\boldsymbol{\lambda}, \mathbf{r})$
  is completely true—the left-eigenvector columns $\mathbf{l}_{j+1}$ for $j \ge 2$ generically decay
  only as $\Theta(\lambda_k^{-1})$ rather than $O(\lambda_k^{-j})$. From the normalization
  $\mathbf{l}_1 = (1, \dots, 1)^t$, the recurrence $\mathbf{l}_2 = (\Lambda - a_n I)\mathbf{l}_1 / b_{n-1}$
  has numerator linear in $\lambda_k$ (whose $k$-th component cancels at leading order to a constant
  via $a_n = r_k \lambda_k + O(1)$, while components $s \neq k$ are bounded) over $b_{n-1} = \Theta(\lambda_k^2)$,
  giving $\mathbf{l}_2 = O(\lambda_k^{-1})$. At the next step,
  $\mathbf{l}_3 = ((\Lambda - a_{n-1} I)\mathbf{l}_2 - \mathbf{l}_1) / b_{n-2}$, the numerator term
  $\mathbf{l}_1$ has constant components $1$, while $b_{n-2} = \Theta(\lambda_k^2)$ and
  $(\Lambda - a_{n-1}I)\mathbf{l}_2$ contributes $\Theta(\lambda_k)$ in the denominator's
  cancellation at components $s \neq k$, leaving $(\mathbf{l}_3)_s = \Theta(\lambda_k^{-1})$ rather
  than $O(\lambda_k^{-2})$.
- **Formalized witness & adjusted formulation (`Papers.«arxiv-2305.13184»`)**:
  - `lanczosColCounterexample_mem_hankelNonzeroDomain` and `lanczosCol_two_not_isBigO_zpow_neg_two`
    (`SpectralAsymptotics.lean`): for $n = 3$ ($m = 2$), $\mathbf{r}' = (1/4, 1/4)$, and
    $\boldsymbol{\lambda} = (2, 0, 1)$, `(r', lam) ∈ hankelNonzeroDomain 2` and at $j = 2$, $s = 1$
    (varying $\lambda_0 = z$), `lanczosCol (fullWeightsC r') (Function.update lam 0 z) 2 1 = 4 / z`,
    which is $\Theta(z^{-1})$ and refutes `O((z ^ 2)⁻¹)` along `Bornology.cobounded ℂ`.
  - Adjusted formulations: `lanczosCol_update_isBigO_inv` proves the sharp bound
    `lanczosCol ... j s = O(z⁻¹)` along `cobounded ℂ` for every $1 \le j \le m$ whenever the
    punctured $j \times j$ sub-Hankel matrix is nonsingular (`lanczosCol_one_update_isBigO` verifies
    this unconditionally at $j = 1$ when $r_k \neq 1$), while `lanczosRow_update_isBigO`,
    `lanczosA_update_isBigO`, `lanczosB_update_isBigO`, and `specExponent_update_isBigO` prove the
    exact universal $O(z^j)$, $O(z)$, $O(z^2)$, and $O(\norm{z}^4)$ bounds.

## Source & Attribution

- **Title**: *A matrix model of a non-Hermitian $\beta$-ensemble*
- **Author(s)**: Francesco Mezzadri, Henry Taylor
- **Copyright**: Copyright © 2023–2025 Francesco Mezzadri, Henry Taylor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.13184 (`arXiv:2305.13184v2`); DOI: https://doi.org/10.1142/S2010326324500278; Random Matrices: Th. Appl. 14(1), 2450027 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included scope**:
  - Normalized and general complex tridiagonal matrices `tridiagMat` ($T$) and `genTridiagMat` ($\widetilde{T}$), diagonal similarity reduction $C \widetilde{T} C^{-1} = T$, Frobenius norm identity $\Vert T\Vert_{\mathrm{F}}^2 - (n - 1) = \sum |a_j|^2 + \sum |b_j|^2$ (using `Mathlib.Analysis.Matrix.Normed` and `TauCeti.Analysis.Matrix.Frobenius`), Krylov triangularity, Proposition 3.2 minimal-norm monic polynomials $\chi_j$, and Appendix A geometric-multiplicity-$\le 1$ theorem plus the defective $2 \times 2$ counterexample.
  - Confluent Vandermonde determinants over any commutative ring (`det_pairedConfluentMat`, Forrester's Eq. (1.175) `det_forresterConfluentMat`), interleaving permutation sign `sign_interleaveToBlockEquiv`, and complex/real Jacobian identities of Section 3 (`Lemma 3.3`, `Theorem 3.1`, plus Appendix C's adjugate-and-resultant proof of `Lemma 3.3`).
  - Matrix-element probability law `tridiagBetaMeasure β m` constructed from `ProbabilityTheory.stdComplexVecMeasure` / `stdComplexGaussian` (`PaperLib`) and `TauCeti.Probability` (`chiMeasure`, `uniformMeasure`), Section 2 spectral parametrization `fullWeightsC` and Lanczos reconstruction `reconstructTridiag` on the open Hankel-nonvanishing domain `hankelNonzeroDomain m`, injectivity on the ordered real-part Weyl chamber `packedSpectralChamber m`, $S_{m+1}$ fiber/pushforward identities, and full-measure coverage of $\mathbb{C}^{2m+1}$.
  - Theorem 1.1: joint eigenvalue density `eigenvalueJointDensity β m`, integral eigenvector factor `eigenvalueEigenvectorFactor β m`, expectation identity `lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity`, pushforward laws for `orderedEigenvalues m` and its $S_{m+1}$-symmetrization, `MvPolynomial` rationality of `specExponent` (`g(\blambda, \rv)`), single-eigenvalue $O(\lvert\lambda_k\rvert^4)$ asymptotics along `Bornology.cobounded ℂ`, and phase-rotation invariance under $\blambda \mapsto e^{i\phi}\blambda$.
  - Compiling counterexamples and adjusted formulations for the statement adjustments in `betaEnsembles_revised.tex` (documented in `## Formalization Notes`).
- **Outside the formal theorem scope**:
  - Numerical eigenvalue Monte Carlo simulations for $n = 5000$, $\beta \in \{2, 6\}$ displayed in Figure 1 (files `beta2_n5000_m100.jpg` and `beta6_n5000_m100.jpg`), which illustrate rotation invariance empirically and prove no mathematical statements.
  - Heuristic asymptotic expectations discussed in prose (e.g., whether local large-$n$ eigenvalue statistics match the Vandermonde Coulomb gas factor).

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2305.13184.lean`](Papers/arxiv_2305_13184/) | Root module re-exporting all formalization submodules |
| [`Basic.lean`](Papers/arxiv_2305_13184/Basic.lean) | `genTridiagMat`, `tridiagMat`, similarity reduction, Frobenius norm (`Matrix.Norms.Frobenius`), `leadingCharpoly`, Proposition 3.2, and Appendix A |
| [`ConfluentDet.lean`](Papers/arxiv_2305_13184/ConfluentDet.lean) | `pairedConfluentMat`, `forresterConfluentMat` (Eq. (3.9)), and `interleaveToBlockEquiv` (Eq. (3.6)) |
| [`MeasureModel.lean`](Papers/arxiv_2305_13184/MeasureModel.lean) | `stdComplexGaussian_eq_withDensity`, `complexChiMeasure`, `tridiagBetaMeasure` (via `stdComplexVecMeasure`), `tridiagNormConst`, polar integral formula, and historical v1 `Z_β` comparison |
| [`AppendixB.lean`](Papers/arxiv_2305_13184/AppendixB.lean) | `intervalSubmat`, `intervalCharpoly`, Appendix C (Lemma C.1, Proposition C.2, Eqs. (C.2)–(C.3)), `trailingCharpoly`, and resultant proof of Lemma 3.3 |
| [`SpectralBijection.lean`](Papers/arxiv_2305_13184/SpectralBijection.lean) | `IsSimpleTridiag`, `fullWeightsC`, `IsCanonicalEigenbasis` (Lemma 2.1), Hankel determinants, Eqs. (3.5) and (3.3), main-text Lemma 3.3, and uniqueness (Theorem 2.2) |
| [`ComplexMomentJacobian.lean`](Papers/arxiv_2305_13184/ComplexMomentJacobian.lean) | `packAB`, `packRLam`, `triMomentMapC`, `specMomentMapC`, chain-rule Lemma 3.4, and complex/real Cartesian Jacobian Theorem 3.1 |
| [`LanczosReconstruction.lean`](Papers/arxiv_2305_13184/LanczosReconstruction.lean) | Constructive `lanczosIter`/`reconstructTridiag` (Eqs. (2.21a)–(2.21d), (2.23a)–(2.23d)), `hankelNonzeroDomain`, existence and $S_{m+1}$-fiber classification (Theorem 2.2), scaling equivariance, and `ContDiffOn ℂ ⊤` regularity |
| [`EigenvalueJacobian.lean`](Papers/arxiv_2305_13184/EigenvalueJacobian.lean) | `specToTriPacked`, open Weyl chamber `packedSpectralChamber`, `det_fderiv_specToTriPacked`, Cartesian/polar density identity (Eq. (4.2)), $n = 2$ polar Jacobian comparison, full-measure image, and $S_{m+1}$-symmetrized integral |
| [`EigenvalueDensity.lean`](Papers/arxiv_2305_13184/EigenvalueDensity.lean) | `specExponent`, unitary Schur lower bound (`Matrix.unitaryGroup`, `Matrix.frobenius_norm_sq_conj_unitary`) & unshifted witness, `MvPolynomial` rationality, `eigenvalueEigenvectorFactor`, `eigenvalueJointDensity`, pushforward laws for `orderedEigenvalues`, and phase-rotation invariance |
| [`SpectralAsymptotics.lean`](Papers/arxiv_2305_13184/SpectralAsymptotics.lean) | `subHankelMat`, eventual `hankelNonzeroDomain` membership, degree-defect analysis, $O(z)$, $O(z^2)$, $O(z^j)$, and $O(\Vert z\Vert^4)$ bounds, repaired `O(z⁻¹)` left-vector decay, and $n = 3, j = 2$ counterexample |

## Source-to-Lean Correspondence

*(Indices in Lean are `0`-based with matrix dimension `n = m + 1`, so source matrix entries $(a_1,\dots,a_n)$, $(b_1,\dots,b_{n-1})$, and weights $(r_1,\dots,r_n)$ correspond to `a : Fin (m + 1) → ℂ`, `b : Fin m → ℂ`, and `fullWeightsC r' : Fin (m + 1) → ℂ` with `r_n = fullWeightsC r' (Fin.last m)`.)*

| Compiled Source (`betaEnsembles_revised.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1.2) | `tridiagMat`, `tridiagMat_def` | Normalized superdiagonal `1` |
| Sec. 1, Eqs. (1.3a)–(1.3c) | `stdComplexGaussian_eq_withDensity`, `complexChiMeasure`, `tridiagBetaMeasure`, `isProbabilityMeasure_tridiagBetaMeasure` | Exact joint probability law for `0 < β` using `stdComplexGaussian` / `stdComplexVecMeasure` |
| Sec. 1, Theorem 1.1, Eqs. (1.4)–(1.6) | `eigenvalueJointDensity`, `eigenvalueEigenvectorFactor`, `eigenvalueEigenvectorFactor_eq_polar`, `lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity`, `lintegral_eigenvalueJointDensity_eq_one`, `map_orderedEigenvalues_tridiagBetaMeasure`, `symmetrized_map_orderedEigenvalues_eq_withDensity`, `exists_mvPolynomial_div_specExponent`, `specExponent_update_isBigO`, `eigenvalueJointDensity_exp_I_mul` | Repairs $r_n = 1 - \sum_{k=1}^{n-1} r_k$ and $1/n!$ normalization; unshifted `specExponent` keeps `tridiagNormConst` exact |
| Sec. 2, Eq. (2.1) | `genTridiagMat`, `similarityDiag`, `similarityDiag_conj_genTridiagMat`, `charpoly_genTridiagMat_eq_tridiagMat` | General tridiagonal similarity reduction |
| Sec. 2, spaces $\mathrm{T}(n), \Lambda(n), \mathrm{R}(n)$ | `isSimpleSpectrum`, `IsSimpleTridiag`, `isSimpleTridiag_iff_charpoly_separable`, `first_row_ne_zero_of_tridiagMat`, `inv_first_col_ne_zero_of_tridiagMat` | Simple-spectrum tridiagonal matrices |
| Sec. 2, Lemma 2.1, Eqs. (2.6), (2.12) | `fullWeightsC`, `IsCanonicalEigenbasis`, `sum_first_row_eq_one_of_isCanonicalEigenbasis`, `existsUnique_canonical_diagonalization`, `canonical_eigenbasis_unique` | Unique canonical diagonal rescaling |
| Sec. 2, Theorem 2.2, Eqs. (2.20a)–(2.23d) | `tridiagMat_mul_row_eq`, `mul_tridiagMat_col_eq`, `tridiagMat_eq_of_canonical_first_row_eq`, `lanczosIter`, `reconstructTridiag`, `hankelNonzeroDomain`, `reconstructTridiag_spec`, `reconstructTridiag_of_canonical`, `reconstructTridiag_eq_iff_perm`, `contDiffOn_reconstructTridiag` | Full uniqueness, Lanczos construction on `hankelNonzeroDomain m`, $S_{m+1}$ fibers, and $\mathbb{C}$-analyticity |
| Sec. 3, Theorem 3.1 | `det_fderiv_eq_prod_b_div_prod_r_of_canonical`, `abs_det_fderiv_real_eq_prod_norm_sq_div_of_canonical`, `det_fderiv_specToTriPacked`, `abs_det_fderiv_specToTriPacked_real` | Complex & Cartesian Lebesgue Jacobians matching v2 Theorem 3.1 |
| Sec. 3, Eq. (3.1) & Proposition 3.2 | `leadingPrincipalSubmat`, `leadingCharpoly`, `aeval_leadingCharpoly_mulVec_single_zero`, `isLeast_norm_aeval_mulVec_single_zero`, `vecMul_single_zero_aeval_leadingCharpoly`, `isLeast_norm_vecMul_single_zero_aeval` | Minimal-norm monic polynomials |
| Sec. 3, Lemma 3.3 & Eq. (3.3) | `sum_mul_leadingCharpoly_eval_eq`, `hankelDet_first_row_eq_prod_subdiag`, `vandermonde_sq_mul_prod_r_eq_prod_b`, `vandermonde_sq_eq_prod_b_div_prod_r` | Main-text Hankel-orthogonality proof |
| Sec. 3, Lemma 3.4, Eqs. (3.4)–(3.9) | `tridiagMat_pow_zero_zero_eq_moment`, `resolvent_tridiagMat_zero_zero_eq`, `pairedConfluentMat`, `forresterConfluentMat`, `det_forresterConfluentMat`, `sign_interleaveToBlockEquiv`, `det_fderiv_triMomentMapC`, `det_fderiv_specMomentMapC`, `det_fderiv_eq_vandermonde_pow_four_div` | Confluent Vandermonde & moment-map chain rule |
| Sec. 4, Eqs. (4.1)–(4.4) | `tridiagNormConst`, `tridiagBetaMeasure_eq_withDensity`, `polar_density_factor_specToTriPacked`, `frobeniusNormSq_reconstructTridiag_sub`, `schur_reconstructTridiag`, `specExponent_neg_witness`, `lintegral_tridiagBetaMeasure_eq_eigenvalueJointDensity`, `volume_compl_image_specToTriPacked_eq_zero`, `map_orderedEigenvalues_tridiagBetaMeasure` | Full-measure chamber pushforward & unit-mass density |
| Sec. 4, Eqs. (4.5), (4.6a)–(4.6b) & rotation invariance | `eventually_mem_hankelNonzeroDomain_update`, `lanczosB_update_isBigO`, `lanczosA_update_isBigO`, `lanczosRow_update_isBigO`, `specExponent_update_isBigO`, `lanczosCol_one_update_isBigO`, `lanczosCol_update_isBigO_inv`, `lanczosCol_two_not_isBigO_zpow_neg_two`, `specExponent_exp_I_mul`, `eigenvalueJointDensity_exp_I_mul` | Unconditional $O(z), O(z^2), O(z^j), O(\Vert z\Vert^4)$ bounds; $\mathbf{l}_3$ counterexample in `## Formalization Notes` |
| Appendix A | `counterexample_entries`, `counterexample_subdiag_ne_zero`, `charpoly_counterexample`, `linearIndependent_pow_mulVec_single_zero`, `minpoly_tridiagMat_eq_charpoly`, `geometric_multiplicity_tridiagMat_le_one` | Cyclicity of $\mathbf{e}_1$ and eigenspace dimension $\le 1$ |
| Appendix C: Lemma C.1, Proposition C.2, Eqs. (C.2)–(C.9) | `intervalSubmat`, `intervalCharpoly`, `adjugate_sub_genTridiagMat`, `adjugate_sub_genTridiagMat_apply`, `spec_adjugate_rel`, `trailingCharpoly_rec`, `vecMul_trailingSubmat_eq_smul_iff`, `resultant_trailingCharpoly`, `prod_eval_trailingCharpoly`, `prod_derivative_charpoly_tridiagMat`, `first_row_eq_trailingCharpoly_div_deriv`, `vandermonde_sq_eq_prod_b_div_prod_r_alt` | Adjugate & resultant proof of Lemma 3.3 |

## Formalization Notes & Notes

Compiling counterexamples and sharp amended theorems for the statement adjustments in `betaEnsembles_revised.tex` are recorded in `## Formalization Notes`.
