# On Generalized Preconditioners for Time-Parallel Parabolic Optimal Control (`arXiv:2302.06406v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control* by Arne Bouillon, Giovanni Samaey, and Karl Meerbergen
(`arXiv:2302.06406v2`, published in *SIAM Journal on Scientific Computing*, 2024).

## Formalization Notes

The notes below record minor hypotheses and display-formula slips in the compiled `arXiv:2302.06406v2`
LaTeX source (updated `2024-03-14`) encountered while formalizing the paper in Lean 4, together
with the amended statements and counterexamples proved in `namespace Papers.arxiv_2302_06406` under
standard Lean axioms.

---

### 1. Non-resonance condition `1 - α φ^L ≠ 0` (and `1 + τ σ_m ≠ 0`) in Theorem 3.1, Corollary 2.2, and Corollary 3.2

- **Source location**: Section 3.2 (`src/pd-tc/anal.tex`, Theorem 3.1 and Corollary 3.2) and
  Section 2.3 (`src/pd-track/anal.tex`, Corollary 2.2) of `arXiv:2302.06406v2`.
- **Source statement**: Theorem 3.1 assumes `L > 3` and `α, φ, ψ ∈ ℝ` with `α ≠ 0` and `φ ≠ ±1`,
  and forms `M = P_σ(α)⁻¹ R_σ` and `M_red` with denominators `1 - α φ^L`. Corollary 3.2 (and
  Corollary 2.2) states the full-system preconditioned spectrum for any self-adjoint `K` with
  eigenvalues `{σ_m}` after substituting `φ = (1 + τ σ_m)⁻¹`.
- **Observation**: The `L × L` twisted-circulant block `C_σ(α) = I - φ S_α` has determinant
  `det C_σ(α) = 1 - α φ^L`, so `det P_σ(α) = (1 - α φ^L)^2` (`det_tcC`, `det_tcScalarP`). Whenever
  `α = φ^(-L)` (for example `L = 4`, `φ = 1/2`, `α = 16`, which satisfies `L > 3`, `α ≠ 0`, and
  `0 < φ < 1`), `P_σ(α)` is singular and the denominators `1 - α φ^L` in `M_red` vanish. (In the
  intended small-`α` regime `|α| ≤ 1` with `0 < |φ| < 1`, `1 - α φ^L ≠ 0` holds automatically.)
  Likewise, when `K` is a general self-adjoint matrix (not assumed positive semidefinite), forming
  `(I + τ K)⁻¹` and substituting `φ_m = (1 + τ σ_m)⁻¹ ≠ 0` into Theorem 2.1 or Theorem 3.1 requires
  `1 + τ σ_m ≠ 0` for every eigenvalue `σ_m` of `K` (at `σ_m = -1 / τ`, `P(1)⁻¹ Â` can remain
  well-defined with non-unit eigenvalues such as `1/2 + i/2` while `1 + τ σ_m = 0`).
- **Lean repair & counterexamples**:
  - Amended theorems: `isUnit_tcScalarP_iff`, `charpoly_tcScalar_perturbation`,
    `spectrum_tcScalar_perturbation`, `spectrum_tcScalar_preconditioned`, and
    `exists_tcEigs_tendsto_zero` in `TerminalCostEigenvalues.lean`;
    `spectrum_trackingPrecond_inv_mul_pm_one` and `spectrum_tcPrecond_inv_mul_real` in
    `PreconditionedGMRES.lean`.
  - Counterexamples: `tcScalarP_singular_counterexample` (`TerminalCostEigenvalues.lean`),
    `tcPrecond_singular_counterexample`, and `trackingRescaling_singular_at_neg_inv_tau`
    (`PreconditionedGMRES.lean`).

---

### 2. Sign hypothesis `ψ > 0` in Lemma C.2(b)

- **Source location**: Appendix C (`src/apdx-pdta.tex`, Lemma C.2(b), `arXiv:2302.06406v2`).
- **Source statement**: Lemma C.2 assumes `\widehat{L} ≥ 1` and `0 < φ < 1` (leaving `ψ ∈ ℝ`
  unconstrained in the lemma header) and asserts in part (b) that `Im(ω) > 0` increases
  monotonically with `\widehat{L}` for the `+` branch of the Theorem 2.1 eigenvalue formula at
  `α = -1`.
- **Observation**: From the derivative formula in the proof of Lemma C.2(b),
  `(d/d\widehat{L}) Im(ω) = (ψ / (z₁ - 1/z₁)) · (2 z₁^{\widehat{L}} log z₁) / (z₁^{\widehat{L}} + 1)^2`,
  whose sign matches the sign of `ψ`: for `ψ = 0`, `Im(ω) = 0`, and for `ψ < 0`, `Im(ω) < 0` and
  strictly decreases with `\widehat{L}`. Note that in the paper's implicit-Euler tracking
  specialization (`τ > 0`, `γ > 0`, `0 < φ < 1`), `ψ = (τ / √γ) φ > 0` holds automatically, and
  parts (a), (c), and (d) of Lemma C.2 (including Corollary 2.3) hold for all `ψ ∈ ℝ`.
- **Lean repair & counterexample**:
  - Amended theorems: `deriv_trackOmegaImReal_pos`, `im_trackOmegaPlus_pos`, and
    `im_trackOmegaPlus_strictMono` (`TrackingRoots.lean`, adding `0 < ψ`).
  - Counterexample: `im_trackOmegaPlus_nonpos_counterexample` (`TrackingRoots.lean`, at
    `φ = 1/2`, `ψ = -1`).

---

### 3. Omitted `1 +` term in the Section 4.1 terminal-cost horizon limit

- **Source location**: Section 4.1 (`src/scale/hor.tex`, `arXiv:2302.06406v2`).
- **Source statement**: For `0 < φ < 1` and `σ, γ, T > 0`, the display equation writes
  `lim_{L → ∞, T → ∞, T = τ L, α → 0} θ₁ = ψ / (1 - φ²)`, where `θ₁ = 1 + ω₁` denotes the
  non-unit eigenvalue of the preconditioned terminal-cost matrix `P_σ(α)⁻¹ A_σ`.
- **Observation**: By the `α → 0` limit formula in Theorem 3.1 (Section 3.2, `src/pd-tc/anal.tex`),
  `lim_{α → 0} ω₁ = ψ (1 - φ^{2L}) / (1 - φ²)`, which converges as `L → ∞` to `ψ / (1 - φ²)`.
  Since the preconditioned eigenvalue is `θ₁ = 1 + ω₁` (Section 3.2; compare Section 4.2, which
  retains `1 + ...`), the limit of `θ₁` is `1 + ψ / (1 - φ²)` rather than `ψ / (1 - φ²)`. Both
  expressions are finite and strictly positive, so the paper's qualitative weak-scaling conclusion
  is unaffected.
- **Lean repair & counterexample**:
  - Amended theorems: `tendsto_tcOmega1Zero_horizon` (`ω₁ → ψ / (1 - φ²)`) and
    `tendsto_one_add_tcOmega1Zero_horizon` / `tendsto_one_add_tcOmega1Zero_mode_horizon`
    (`θ₁ = 1 + ω₁ → 1 + ψ / (1 - φ²)`) in `ParallelScaling.lean`.
  - Counterexample: `tcTheta1_horizon_limit_errata_counterexample` (`ParallelScaling.lean`, at
    `τ = 1`, `σ = 1`, `γ = 1`).

---

### 4. Factor of `2` in the denominator of the Section 4.2 terminal-cost time-step limit

- **Source location**: Section 4.2 (`src/scale/tau.tex`, `arXiv:2302.06406v2`).
- **Source statement**: Keeping `T > 0` fixed and scaling `L → ∞` with `τ = T / L → 0` (for
  `σ, γ > 0`), the display equation writes
  `lim_{L → ∞, τ → 0, τ L = T, α → 0} θ₁ = 1 + (1 - exp(-2 σ T)) / (γ σ)`.
- **Observation**: Substituting `φ(L) = (1 + τ σ)⁻¹` and `ψ(L) = (τ / γ)(1 + τ σ)⁻¹` into
  `1 + ψ(L) (1 - φ(L)^{2L}) / (1 - φ(L)²)` gives
  `1 - φ(L)² = (2 τ σ + τ² σ²) / (1 + τ σ)² ~ 2 τ σ`, so
  `ψ(L) / (1 - φ(L)²) = (1 + τ σ) / (γ σ (2 + τ σ)) → 1 / (2 γ σ)` as `τ → 0`, while
  `φ(L)^{2L} = (1 + σ T / L)^{-2L} → exp(-2 σ T)`. Thus the exact limit of `θ₁` is
  `1 + (1 - exp(-2 σ T)) / (2 γ σ)`, with an additional factor of `2` in the denominator. This
  limit remains finite and strictly greater than `1`, preserving weak scalability.
- **Lean repair & counterexample**:
  - Amended theorems: `tendsto_tcOmega1Zero_stepSize` and `tendsto_one_add_tcOmega1Zero_stepSize`
    in `ParallelScaling.lean`.
  - Counterexample: `tcTheta1_stepSize_limit_errata_counterexample` (`ParallelScaling.lean`, at
    `σ = 1`, `γ = 1`, `T = 1`).

## Source & Attribution

- **Title**: *On Generalized Preconditioners for Time-Parallel Parabolic Optimal Control*
- **Author(s)**: Arne Bouillon, Giovanni Samaey, Karl Meerbergen
- **Copyright**: Copyright © 2024 Arne Bouillon, Giovanni Samaey, Karl Meerbergen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.06406v2 (`arXiv:2302.06406v2`); DOI: https://doi.org/10.1137/23m1553194; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, algorithm, lemma, theorem, corollary, appendix proof,
and asymptotic weak-scaling limit in the compiled `arXiv:2302.06406v2` source is formalized inside
`namespace Papers.arxiv_2302_06406` and verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. Empirical
runtime and iteration-count tables/plots in Section 5 (`src/num/`) are numerical experiments rather
than mathematical statements; the discrete 1D Laplacian test operator introduced in Section 2.2
and its reaction-diffusion positive-definite counterpart are formalized in `PreconditionedGMRES.lean`.

Formalized source version: `arXiv:2302.06406v2` (submitted `2023-02-13`, updated `2024-03-14`,
corresponding to the 2024 *SIAM Journal on Scientific Computing* version, DOI
`https://doi.org/10.1137/23m1553194`).

## Shared Upstream Carriers Reused

- **Twisted circulants, discrete Fourier matrices & block diagonals**
  (`PaperLib.LinearAlgebra.Matrix.TwistedCirculant`): `Matrix.subdiagShift`,
  `Matrix.twistedShift`, `Matrix.posDFTMatrix`, `Matrix.blockDiagLeft`.
- **Krylov subspaces, residual polynomials & GMRES iterates**
  (`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.{Basic,GMRES}`):
  `Module.End.krylovSubspace`, `Polynomial.residualPolySet`, `Matrix.gmresIterate`,
  `Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup`.
- **Spectral condition number & Hermitian/positive-definite matrix theory**
  (`PaperLib.Analysis.Matrix.Perturbation`, `PaperLib.LinearAlgebra.Matrix.BlockEigenvalue`,
  `Mathlib.Analysis.Matrix.{Spectrum,PosDef}`): `Matrix.l2CondNumber`,
  `Matrix.IsHermitian.eigenvectorUnitary`, `Matrix.IsHermitian.eigenvalues`, `Matrix.PosDef`,
  `Matrix.posDef_smul_add_of_posDef_of_posSemidef`.
- **Complex analysis & asymptotics** (`Mathlib.Analysis.Complex.{CauchyIntegral,RemovableSingularity}`,
  `Mathlib.Analysis.SpecialFunctions.{Pow.Deriv,Trigonometric.Basic,Complex.LogBounds}`):
  Cauchy integral representation on circles, Faber polynomial truncation, `HasDerivAt` for real
  powers, `Real.tanh`, and `Real.tendsto_one_add_div_pow_exp`.

## Module & Source Map

| Module | Paper section / results | Key declarations (`namespace Papers.arxiv_2302_06406`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2302_06406/TrackingSystem.lean` | Section 1 (optimality system), Sections 2.1–2.5 (tracking ParaDiag algorithm) | `IsTrackingBVPSolution`, `implicitEulerB`, `alphaCirculantC`, `gammaDiag`, `alphaCirculantC_diagonalization`, `gammaDiag_inv_eq_conjTranspose_iff_norm_pow_eq_one`, `trackingAAO`, `trackingRescaledAAO`, `trackingAAO_rescaling_equiv`, `trackingAAO_mulVec_eq_rhs_iff`, `trackingPrecond`, `trackingPrecondSolve`, `trackingPrecond_mulVec_eq_iff`, `spatialModeUnitary`, `reindex_conj_trackingPrecond_inv_mul_eq_blockDiagLeft` |
| `Papers/arxiv_2302_06406/CirculantDecoupling.lean` | Section 2.1 (circulant factorization and parallel decoupling algorithm) | `trackingCirculantW`, `trackingCirculantH`, `trackingCirculantV`, `trackingCirculantBlock`, `fromBlocks_circulantEigvals_eq_conj_trackingCirculantW`, `isUnit_trackingCirculantBlock`, `isUnit_trackingPrecond_one`, `trackingPrecond_one_inv_eq_kronecker_conj`, `trackingCirculantSolve`, `trackingPrecond_one_inv_mulVec_eq`, `trackingPrecond_one_mulVec_eq_iff` |
| `Papers/arxiv_2302_06406/TerminalCostSystem.lean` | Section 1 (optimality system), Sections 3.1–3.2 (terminal-cost ParaDiag algorithm) | `IsTerminalCostBVPSolution`, `tcAAO`, `tcAAO_mulVec_eq_rhs_iff`, `tcPrecond`, `tcStateBlock_diagonalization`, `tcAdjointBlock_diagonalization`, `tcPhase1AdjointSolve`, `tcPhase2StateSolve`, `tcPrecond_inv_eq`, `tcPrecond_mulVec_eq_iff`, `reindex_conj_tcPrecond_inv_mul_eq_blockDiagLeft` |
| `Papers/arxiv_2302_06406/TrackingRoots.lean` | Section 2.3 (Theorem 2.1 roots and eigenvalue branches), Appendix C (Lemma C.1, Lemma C.2) | `trackZ₁`, `trackZ₂`, `trackZ_bounds_of_mem_Ioo`, `trackZ₂_le_of_mem_Ioo`, `trackOmegaPlus`, `trackOmegaMinus`, `hasDerivAt_trackOmegaReReal`, `hasDerivAt_trackOmegaImReal`, `re_trackOmegaPlus_strictMono`, `im_trackOmegaPlus_strictMono`, `neg_half_lt_re_trackOmegaPlus`, `norm_half_add_trackOmegaPlus_lt_half`, `one_add_trackOmegaPlus_mem_openRightHalfDisk` |
| `Papers/arxiv_2302_06406/TrackingSpectrum.lean` | Section 2.3 (Theorem 2.1), Appendix A (Proof of Theorem 2.1) | `trackScalarP`, `trackScalarR`, `trackG`, `trackH`, `isUnit_trackG`, `trackH_zero_zero_eq_trackH00CosSum`, `trackH_zero_last_eq_trackH0EndCosSum`, `trackH_neg_one_zero_zero_eq`, `trackH_neg_one_zero_last_eq`, `isUnit_trackScalarP`, `charpoly_trackScalar_perturbation`, `spectrum_trackScalar_perturbation`, `spectrum_trackScalar_preconditioned`, `exists_diagonalization_trackScalar_preconditioned` |
| `Papers/arxiv_2302_06406/SemiDiskApproximation.lean` | Appendix C (Lemma C.3, Faber polynomial approximation on the semi-disk) | `rightHalfDisk`, `openRightHalfDisk`, `semiDiskExteriorInv`, `differentiableOn_semiDiskExteriorInv`, `semiDiskExteriorInv_notMem_rightHalfDisk`, `semiDiskExteriorInv_eq_zero_iff`, `tendsto_deriv_semiDiskExteriorInv`, `semiDiskFaberPoly`, `exists_residualPoly_bound_rightHalfDisk`, `exists_poly_approx_inv_rightHalfDisk` |
| `Papers/arxiv_2302_06406/SemiDiskConformalMap.lean` | Appendix C (Lemma C.3, conformal mapping of the semi-disk exterior) | `semiDiskExteriorMap`, `differentiableOn_semiDiskExteriorMap`, `semiDiskExteriorMap_zero`, `semiDiskExteriorMap_leftInv`, `semiDiskExteriorMap_rightInv`, `mapsTo_semiDiskExteriorInv_exterior`, `injOn_semiDiskExteriorInv_exterior`, `surjOn_semiDiskExteriorInv_exterior`, `bijOn_semiDiskExteriorInv_exterior`, `bijOn_semiDiskExteriorMap_compl_rightHalfDisk`, `tendsto_deriv_semiDiskExteriorMap` |
| `Papers/arxiv_2302_06406/TerminalCostEigenvalues.lean` | Section 3.2 (Theorem 3.1 and `α → 0` limit), Appendix B (Proof of Theorem 3.1) | `tcScalarP`, `tcScalarAAO`, `tcScalarR`, `tcMred`, `det_tcScalarP`, `isUnit_tcScalarP_iff`, `charpoly_tcScalar_perturbation`, `spectrum_tcScalar_perturbation`, `spectrum_tcScalar_preconditioned`, `tendsto_tcMred_zero`, `exists_tcEigs_tendsto_zero` |
| `Papers/arxiv_2302_06406/PreconditionedGMRES.lean` | Sections 2.2–2.4 (Corollary 2.2, Corollary 2.3, Theorem 2.4, 1D Laplacian test operator), Section 3.2 (Corollary 3.2) | `spectrum_trackingPrecond_inv_mul_pm_one`, `spectrum_trackingPrecond_neg_one_subset_rightHalfDisk`, `exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one`, `spectrum_tcPrecond_inv_mul_real`, `neumannLaplacian1D`, `posSemidef_neumannLaplacian1D`, `intended_domain_reaction_diffusion_witness` |
| `Papers/arxiv_2302_06406/ParallelScaling.lean` | Section 4 (Sections 4.1–4.2, parallel-scaling analysis) | `tendsto_one_add_trackOmegaPlus_horizon`, `tendsto_one_add_trackOmegaMinus_horizon`, `tendsto_tcOmega1Zero_horizon`, `tendsto_one_add_tcOmega1Zero_horizon`, `tendsto_one_add_trackOmegaPlus_stepSize`, `tendsto_one_add_trackOmegaMinus_stepSize`, `tendsto_one_add_tcOmega1Zero_stepSize` |

See `## Formalization Notes` for statement discrepancies documented during formalization along with
their counterexamples.
