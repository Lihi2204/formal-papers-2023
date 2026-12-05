module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2302_06406.ParallelScaling
public import Papers.arxiv_2302_06406.TerminalCostSystem
public import Papers.arxiv_2302_06406.TrackingSpectrum
public import Papers.arxiv_2302_06406.TrackingSystem

/-!
# Preconditioned Spectra, Exponential GMRES Convergence, and Discrete PDE Witnesses

This module completes the full-system spectral and GMRES convergence analysis for implicit-Euler
parabolic optimal control systems preconditioned by generalized alpha-circulant ParaDiag
operators (`arXiv:2302.06406`, Sections 2.2–2.4 and 3.2) under standard Lean axioms:

1. **Real-to-complex scalar block bridge**: identifies complexified real scalar mode matrices
   `(trackScalarP n α φ ψ).map Complex.ofReal` and `(tcScalarP n α φ ψ).map Complex.ofReal` with
   the complex spatial-mode blocks `trackingScalarPrecond` and `tcScalarPrecond`, preserving
   invertibility and preconditioned products `P_σ(α)⁻¹ A_σ`.
2. **Tracking full-system spectrum (Corollary 2.2)**: proves
   invertibility of `trackingPrecond (L - 1) m τ γ α K` for `4 < L`, Hermitian `K`, `α ∈ {1, -1}`,
   `τ ≠ 0`, `0 < γ`, and `1 + τ σ_j ≠ 0`, and identifies the full spectrum with
   `⋃ j : Fin m, {1, 1 + ω_{j,1}, 1 + ω_{j,2}}` (with a singularity witness when `1 + τ σ = 0`).
3. **Right half-disk localization (Corollary 2.3)**: proves
   `0 < φ_j < 1` when `K` is positive definite and `0 < τ`, and establishes that for `α = -1` and
   `0 < φ_j < 1`, all eigenvalues of `P(-1)⁻¹ \widehat{A}` lie in `rightHalfDisk` (and all
   non-unit eigenvalues lie in `openRightHalfDisk`).
4. **Mesh- and problem-independent exponential GMRES convergence (Theorem 2.4)**: combines
   diagonalizability of `P(-1)⁻¹ \widehat{A}`,
   right half-disk spectral localization, Bauer–Fike GMRES polynomial optimality, and Faber
   polynomial approximation of `1 / z` on `rightHalfDisk` to prove
   `‖r^k‖₂ / ‖r^0‖₂ ≤ κ(V) κ_ρ ρ^(-k)` for every `0 < ρ < 2` with `κ_ρ > 0` independent of
   `L`, `m`, `τ`, `γ`, `K`, `V`, `d`, `b`, `x₀`, and `k`.
5. **Terminal-cost full-system spectrum (Corollary 3.2, `src/pd-tc/anal.tex`)**: proves
   invertibility of `tcPrecond L m τ γ α K` and characterizes its preconditioned spectrum for
   `3 < L`, Hermitian `K`, `φ_j ≠ ±1`, and `1 - α φ_j^L ≠ 0`, with a full-system singularity
   counterexample when `1 - α φ_j^L = 0`.
6. **Section 2.2 discrete 1D Neumann Laplacian and
   intended-domain witness**: constructs `neumannLaplacian1D m = m² Dᴴ D`, proves Hermitian and
   positive-semidefinite structure (with zero Neumann mode `σ = 0` and strictly positive-definite
   reaction-diffusion shifts `neumannLaplacian1D m + c • 1` for `0 < c`), and verifies all
   hypotheses of Corollaries 2.2, 2.3, Theorem 2.4, and Corollary 3.2 jointly on a multi-mode
   tridiagonal discretization (`L = 6`, `m = 4`).

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/pd-track/anal.tex` (`\label{cor:pd-track:anal:thetas}`, lines 105–111):
  `isUnit_trackingPrecond_of_isHermitian_pm_one`, `spectrum_trackingPrecond_inv_mul_pm_one`.
- `src/pd-track/anal.tex` (`\label{cor:pd-track:anal:semidisc}`, lines 113–118):
  `posDef_trackModePhi_mem_Ioo`, `spectrum_trackingPrecond_neg_one_subset_rightHalfDisk`,
  `spectrum_trackingPrecond_neg_one_diff_one_subset_openRightHalfDisk`,
  `spectrum_trackingPrecond_neg_one_subset_rightHalfDisk_of_posDef`.
- `src/pd-track/interp.tex` (`\label{eq:thm:pd-track:anal:expgmres}`, lines 57–74):
  `exists_mem_residualPolySet_norm_eval_le_rightHalfDisk`,
  `gmres_residual_bound_of_spectrum_subset_rightHalfDisk`,
  `exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one`,
  `exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one_of_posDef`.
- `src/pd-tc/anal.tex` (Corollary 3.2, lines 101–107):
  `isUnit_tcPrecond_of_isHermitian_real`, `spectrum_tcPrecond_inv_mul_real`,
  `spectrum_tcPrecond_inv_mul_eq_iUnion_tcMred`, `tcPrecond_singular_counterexample`.
- `src/pd-track/alpha.tex` (`\label{eq:pd-track:alpha:Kexample}`, lines 2–10):
  `neumannDiff1D`, `neumannLaplacian1D`, `isHermitian_neumannLaplacian1D`,
  `posSemidef_neumannLaplacian1D`, `posDef_neumannLaplacian1D_add_smul_one`,
  `intended_domain_reaction_diffusion_witness`.

## Formalization Notes

1. In Corollary 2.2 (`\label{cor:pd-track:anal:thetas}`, `src/pd-track/anal.tex`, lines 105–111)
   and Corollary 3.2 (`src/pd-tc/anal.tex`, lines 101–107), forming the rescaled system via
   `(I + τ K)⁻¹` and `φ_j = (1 + τ σ_j)⁻¹` requires `1 + τ σ_j ≠ 0` for every eigenvalue `σ_j`
   of `K` (witnessed by `trackingRescaling_singular_at_neg_inv_tau`).
2. In Corollary 3.2 (`src/pd-tc/anal.tex`, lines 101–107), invertibility of `P(α)` requires the
   non-resonance condition `1 - α φ_j^L ≠ 0` for all `j` (witnessed by
   `tcPrecond_singular_counterexample`).
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_06406

/-! ### Section 1: Bridge between real scalar blocks and complex mode blocks -/

private lemma map_ofReal_inv_mul {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (B : Matrix I I ℝ) :
    IsUnit (A.map Complex.ofReal) ∧
      ((A⁻¹ * B).map Complex.ofReal) = (A.map Complex.ofReal)⁻¹ * (B.map Complex.ofReal) := by
  let f : Matrix I I ℝ →+* Matrix I I ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have h1 : f A * f A⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one]
  have hunit : IsUnit (f A) := IsUnit.of_mul_eq_one (f A⁻¹) h1
  have hinv : (f A)⁻¹ = f A⁻¹ := Matrix.inv_eq_right_inv h1
  refine ⟨hunit, ?_⟩
  change f (A⁻¹ * B) = (f A)⁻¹ * f B
  rw [map_mul, hinv]

/-- Complexifying the real scalar tracking preconditioner `trackScalarP n α φ ψ` yields
`trackingScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ)`. -/
theorem trackScalarP_map_ofReal (n : ℕ) (α φ ψ : ℝ) :
    (trackScalarP n α φ ψ).map Complex.ofReal =
      trackingScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.map_apply, trackScalarP_def, Matrix.fromBlocks_apply₁₁, trackC_apply,
        trackingScalarPrecond_inl_inl, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.twistedShift_apply, smul_eq_mul]
      push_cast
      split_ifs <;> simp
    | inr j =>
      simp only [Matrix.map_apply, trackScalarP_def, Matrix.fromBlocks_apply₁₂,
        trackingScalarPrecond_inl_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast
      split_ifs <;> simp
  | inr i =>
    cases j with
    | inl j =>
      simp only [Matrix.map_apply, trackScalarP_def, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, trackingScalarPrecond_inr_inl, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      push_cast
      split_ifs <;> simp
    | inr j =>
      simp only [Matrix.map_apply, trackScalarP_def, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, trackC_apply, trackingScalarPrecond_inr_inr, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.twistedShift_apply, smul_eq_mul]
      push_cast
      by_cases hij : i = j <;> simp only [hij, eq_comm, ↓reduceIte] <;> split_ifs <;> simp

/-- Complexifying `trackScalarP n 0 φ ψ` yields `trackingScalarAAO n (φ : ℂ) (ψ : ℂ)`. -/
theorem trackScalarP_zero_map_ofReal (n : ℕ) (φ ψ : ℝ) :
    (trackScalarP n 0 φ ψ).map Complex.ofReal = trackingScalarAAO n (φ : ℂ) (ψ : ℂ) := by
  rw [trackScalarP_map_ofReal, Complex.ofReal_zero, trackingScalarPrecond_zero]

/-- Invertibility of the complexified scalar tracking preconditioner
`trackingScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ)` for `2 ≤ n`, `α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem isUnit_trackingScalarPrecond_ofReal {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α = 1 ∨ α = -1) (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    IsUnit (trackingScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ)) := by
  rw [← trackScalarP_map_ofReal]
  exact (map_ofReal_inv_mul (isUnit_trackScalarP hn hα φ hψ) (trackScalarP n 0 φ ψ)).1

/-- Complexifying the real scalar preconditioned tracking operator
`(trackScalarP n α φ ψ)⁻¹ * trackScalarP n 0 φ ψ` yields
`(trackingScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ))⁻¹ * trackingScalarAAO n (φ : ℂ) (ψ : ℂ)`. -/
theorem inv_trackScalarP_mul_zero_map_ofReal {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α = 1 ∨ α = -1) (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    (((trackScalarP n α φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal) =
      (trackingScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ))⁻¹ *
        trackingScalarAAO n (φ : ℂ) (ψ : ℂ) := by
  rw [← trackScalarP_map_ofReal, ← trackScalarP_zero_map_ofReal]
  exact (map_ofReal_inv_mul (isUnit_trackScalarP hn hα φ hψ) (trackScalarP n 0 φ ψ)).2

/-- Complexifying the real scalar terminal-cost preconditioner `tcScalarP n α φ ψ` yields
`tcScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ)`. -/
theorem tcScalarP_map_ofReal (n : ℕ) (α φ ψ : ℝ) :
    (tcScalarP n α φ ψ).map Complex.ofReal = tcScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.map_apply, tcScalarP_inl_inl, tcC_apply, tcScalarPrecond_inl_inl,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.twistedShift_apply,
        smul_eq_mul]
      push_cast
      split_ifs <;> simp
    | inr j =>
      simp only [Matrix.map_apply, tcScalarP_inl_inr, tcScalarPrecond_inl_inr, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
  | inr i =>
    cases j with
    | inl j => simp
    | inr j =>
      simp only [Matrix.map_apply, tcScalarP_inr_inr, tcC_apply, tcScalarPrecond_inr_inr,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.twistedShift_apply, smul_eq_mul]
      push_cast
      by_cases hij : i = j <;> simp only [hij, eq_comm, ↓reduceIte] <;> split_ifs <;> simp

/-- Complexifying the real scalar terminal-cost all-at-once matrix `tcScalarAAO n φ ψ` yields
`tcScalarComplexAAO n (φ : ℂ) (ψ : ℂ)`. -/
theorem tcScalarAAO_map_ofReal (n : ℕ) (φ ψ : ℝ) :
    (tcScalarAAO n φ ψ).map Complex.ofReal = tcScalarComplexAAO n (φ : ℂ) (ψ : ℂ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.map_apply, tcScalarAAO_inl_inl, tcScalarComplexAAO_inl_inl,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.subdiagShift_apply,
        smul_eq_mul]
      push_cast
      split_ifs <;> simp
    | inr j =>
      simp only [Matrix.map_apply, tcScalarAAO_inl_inr, tcScalarComplexAAO_inl_inr,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
  | inr i =>
    cases j with
    | inl j =>
      simp only [Matrix.map_apply, tcScalarAAO_inr_inl, tcBottomRightE_apply,
        tcScalarComplexAAO_inr_inl, Matrix.neg_apply, bottomRightE_apply]
      split_ifs <;> simp
    | inr j =>
      simp only [Matrix.map_apply, tcScalarAAO_inr_inr, tcScalarComplexAAO_inr_inr,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.subdiagShift_apply, smul_eq_mul]
      push_cast
      by_cases hij : i = j <;> simp only [hij, eq_comm, ↓reduceIte] <;> split_ifs <;> simp

/-- Invertibility of `tcScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ)` whenever `1 - α * φ ^ n ≠ 0`. -/
theorem isUnit_tcScalarPrecond_ofReal {n : ℕ} {α φ ψ : ℝ} (hdet : 1 - α * φ ^ n ≠ 0) :
    IsUnit (tcScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ)) := by
  rw [← tcScalarP_map_ofReal]
  exact (map_ofReal_inv_mul (isUnit_tcScalarP hdet) (tcScalarAAO n φ ψ)).1

/-- Complexifying `(tcScalarP n α φ ψ)⁻¹ * tcScalarAAO n φ ψ` yields
`(tcScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ))⁻¹ * tcScalarComplexAAO n (φ : ℂ) (ψ : ℂ)` whenever
`1 - α * φ ^ n ≠ 0`. -/
theorem inv_tcScalarP_mul_tcScalarAAO_map_ofReal {n : ℕ} {α φ ψ : ℝ}
    (hdet : 1 - α * φ ^ n ≠ 0) :
    (((tcScalarP n α φ ψ)⁻¹ * tcScalarAAO n φ ψ).map Complex.ofReal) =
      (tcScalarPrecond n (α : ℂ) (φ : ℂ) (ψ : ℂ))⁻¹ * tcScalarComplexAAO n (φ : ℂ) (ψ : ℂ) := by
  rw [← tcScalarP_map_ofReal, ← tcScalarAAO_map_ofReal]
  exact (map_ofReal_inv_mul (isUnit_tcScalarP hdet) (tcScalarAAO n φ ψ)).2

private lemma ofReal_trackModePhi (τ σ : ℝ) :
    (trackModePhi τ σ : ℂ) = ((1 + τ * σ)⁻¹ : ℂ) := by
  rw [trackModePhi_def, Complex.ofReal_inv]
  push_cast
  rfl

private lemma ofReal_trackModePsi (τ γ σ : ℝ) :
    (trackModePsi τ γ σ : ℂ) = ((τ / Real.sqrt γ) * (1 + τ * σ)⁻¹ : ℂ) := by
  rw [trackModePsi_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]

private lemma ofReal_tcModePsi (τ γ σ : ℝ) :
    (tcModePsi τ γ σ : ℂ) = ((τ / γ) * (1 + τ * σ)⁻¹ : ℂ) := by
  rw [tcModePsi_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]

/-! ### Section 2: Full-system tracking spectrum (Corollary 2.2) -/

private lemma trackModePhi_ne_zero {τ σ : ℝ} (hd : 1 + τ * σ ≠ 0) :
    trackModePhi τ σ ≠ 0 := by
  rw [trackModePhi_def]
  exact inv_ne_zero hd

private lemma trackModePsi_ne_zero {τ γ σ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ) (hd : 1 + τ * σ ≠ 0) :
    trackModePsi τ γ σ ≠ 0 := by
  rw [trackModePsi_eq_mul_trackModePhi]
  exact mul_ne_zero (div_ne_zero hτ (Real.sqrt_pos.mpr hγ).ne') (trackModePhi_ne_zero hd)

/-- Invertibility of the full tracking-type ParaDiag preconditioner
`trackingPrecond (L - 1) m τ γ α K` for `4 < L`, Hermitian `K`, `α ∈ {1, -1}`, `τ ≠ 0`, `0 < γ`,
and `1 + τ * hK.eigenvalues j ≠ 0`. -/
theorem isUnit_trackingPrecond_of_isHermitian_pm_one {L m : ℕ} (hL : 4 < L)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) {τ γ α : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) (hα : α = 1 ∨ α = -1)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0) :
    IsUnit (trackingPrecond (L - 1) m τ γ (α : ℂ) K) := by
  refine isUnit_trackingPrecond_of_isHermitian hK hd fun j ↦ ?_
  rw [← ofReal_trackModePhi, ← ofReal_trackModePsi]
  exact isUnit_trackingScalarPrecond_ofReal (by omega) hα _
    (trackModePsi_ne_zero hτ hγ (hd j))

/-- **Full-system preconditioned tracking spectrum**:
for `4 < L` (so `L - 1 > 3`), self-adjoint `K` with eigenvalues `σ_j = hK.eigenvalues j`,
`α ∈ {1, -1}`, `τ ≠ 0`, `0 < γ`, and `1 + τ * σ_j ≠ 0`, the spectrum of the preconditioned
tracking system `(trackingPrecond (L - 1) m τ γ α K)⁻¹ * trackingRescaledAAO (L - 1) m τ γ K` is
the union over `j : Fin m` of `{1, 1 + ω_{j,1}, 1 + ω_{j,2}}` with
`φ_j = (1 + τ σ_j)⁻¹` and `ψ_j = (τ / √γ) (1 + τ σ_j)⁻¹`. -/
theorem spectrum_trackingPrecond_inv_mul_pm_one {L m : ℕ} (hL : 4 < L)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) {τ γ α : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) (hα : α = 1 ∨ α = -1)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0) :
    spectrum ℂ ((trackingPrecond (L - 1) m τ γ (α : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K) =
      ⋃ j : Fin m,
        ({1,
          1 + trackOmegaPlus (L - 1) α (trackModePhi τ (hK.eigenvalues j))
            (trackModePsi τ γ (hK.eigenvalues j)),
          1 + trackOmegaMinus (L - 1) α (trackModePhi τ (hK.eigenvalues j))
            (trackModePsi τ γ (hK.eigenvalues j))} : Set ℂ) := by
  have hP : ∀ j : Fin m, IsUnit (trackingScalarPrecond (L - 1) (α : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := fun j ↦ by
    rw [← ofReal_trackModePhi, ← ofReal_trackModePsi]
    exact isUnit_trackingScalarPrecond_ofReal (by omega) hα _
      (trackModePsi_ne_zero hτ hγ (hd j))
  rw [spectrum_trackingPrecond_inv_mul_eq_iUnion hK hd hP]
  refine Set.iUnion_congr fun j ↦ ?_
  rw [← ofReal_trackModePhi, ← ofReal_trackModePsi,
    ← inv_trackScalarP_mul_zero_map_ofReal (by omega) hα _ (trackModePsi_ne_zero hτ hγ (hd j))]
  exact spectrum_trackScalar_preconditioned (by omega : 3 < L - 1) hα
    (trackModePhi_ne_zero (hd j)) (trackModePsi_ne_zero hτ hγ (hd j))

/-- Full-system counterexample when `1 + τ * σ = 0`: at `L = 5` (`L - 1 = 4 > 3`), `m = 1`,
`K = (-1 : Matrix (Fin 1) (Fin 1) ℂ)`, `τ = 1`, `γ = 1`, and `α = 1`, `K` is Hermitian with
`1 + τ * hK.eigenvalues 0 = 0`, `1 + (τ : ℂ) • K` is singular, and `trackingPrecond 4 1 1 1 1 K`
is invertible while `1 / 2 + I / 2` belongs to the spectrum of
`(trackingPrecond 4 1 1 1 1 K)⁻¹ * trackingRescaledAAO 4 1 1 1 K`, whereas under totalized
`trackModePhi 1 (hK.eigenvalues 0) = 0` and `trackModePsi 1 1 (hK.eigenvalues 0) = 0` the formal
mode-formula set collapses to `{1}` and omits `1 / 2 + I / 2`. -/
theorem trackingRescaling_singular_at_neg_inv_tau :
    let L : ℕ := 5
    let m : ℕ := 1
    let K : Matrix (Fin m) (Fin m) ℂ := -1
    let τ : ℝ := 1
    let γ : ℝ := 1
    let α : ℝ := 1
    let μ : ℂ := 1 / 2 + Complex.I / 2
    ∃ hK : K.IsHermitian,
      4 < L ∧
      1 + τ * hK.eigenvalues 0 = 0 ∧
      trackModePhi τ (hK.eigenvalues 0) = 0 ∧
      trackModePsi τ γ (hK.eigenvalues 0) = 0 ∧
      ¬ IsUnit ((1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • K) ∧
      IsUnit (trackingPrecond (L - 1) m τ γ (α : ℂ) K) ∧
      μ ∈ spectrum ℂ ((trackingPrecond (L - 1) m τ γ (α : ℂ) K)⁻¹ *
        trackingRescaledAAO (L - 1) m τ γ K) ∧
      ({1,
        1 + trackOmegaPlus (L - 1) α (trackModePhi τ (hK.eigenvalues 0))
          (trackModePsi τ γ (hK.eigenvalues 0)),
        1 + trackOmegaMinus (L - 1) α (trackModePhi τ (hK.eigenvalues 0))
          (trackModePsi τ γ (hK.eigenvalues 0))} : Set ℂ) = {1} ∧
      μ ∉ ({1,
        1 + trackOmegaPlus (L - 1) α (trackModePhi τ (hK.eigenvalues 0))
          (trackModePsi τ γ (hK.eigenvalues 0)),
        1 + trackOmegaMinus (L - 1) α (trackModePhi τ (hK.eigenvalues 0))
          (trackModePsi τ γ (hK.eigenvalues 0))} : Set ℂ) := by
  dsimp only
  let K : Matrix (Fin 1) (Fin 1) ℂ := -1
  let P := trackingPrecond 4 1 1 1 ((1 : ℝ) : ℂ) K
  let A := trackingRescaledAAO 4 1 1 1 K
  let μ : ℂ := 1 / 2 + Complex.I / 2
  have hK : K.IsHermitian := by
    simp [K, Matrix.IsHermitian]
  have hσ : hK.eigenvalues 0 = -1 := by
    have hmem := hK.eigenvalues_mem_spectrum_real 0
    rw [spectrum.mem_iff] at hmem
    by_contra hne
    have hu : IsUnit (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (hK.eigenvalues 0) - K) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      have h00 : (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (hK.eigenvalues 0) - K) 0 0 =
          ((hK.eigenvalues 0 + 1 : ℝ) : ℂ) := by
        simp only [K, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, Complex.real_smul, mul_one, Matrix.neg_apply]
        push_cast
        ring
      rw [h00]
      exact Complex.ofReal_ne_zero.mpr fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
    exact hmem hu
  have hφ0 : trackModePhi 1 (hK.eigenvalues 0) = 0 := by simp [trackModePhi_def, hσ]
  have hψ0 : trackModePsi 1 1 (hK.eigenvalues 0) = 0 := by simp [trackModePsi_def, hσ]
  let S : Matrix (Fin 4) (Fin 4) ℂ := Matrix.twistedShift 4 1
  let S0 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.subdiagShift 4
  let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hSS : S * Sᴴ = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_four, Matrix.twistedShift_apply]
  have hStS : Sᴴ * S = 1 := mul_eq_one_comm.mp hSS
  have hP_eq : P = Matrix.fromBlocks (-(S ⊗ₖ I1)) 1 (-1) (-(Sᴴ ⊗ₖ I1)) := by
    ext r c
    rcases r with ⟨i, j₀⟩ | ⟨i, j₀⟩ <;> rcases c with ⟨k, k₀⟩ | ⟨k, k₀⟩ <;>
      fin_cases j₀ <;> fin_cases k₀
    · by_cases hik : i = k
      · subst hik; simp [P, K, S, I1, trackingPrecond_def, alphaCirculantC_def]; ring
      · simp [P, K, S, I1, hik, trackingPrecond_def, alphaCirculantC_def]
    · by_cases hik : i = k <;> simp [P, K, S, I1, hik, trackingPrecond_def]
    · by_cases hik : i = k <;> simp [P, K, S, I1, hik, trackingPrecond_def]
    · by_cases hik : i = k
      · subst hik
        simp [P, K, S, I1, trackingPrecond_def, alphaCirculantC_def, Matrix.conjTranspose_apply]
        ring
      · simp [P, K, S, I1, hik, trackingPrecond_def, alphaCirculantC_def,
          Matrix.conjTranspose_apply]
  have hA_eq : A = Matrix.fromBlocks (-(S0 ⊗ₖ I1)) 1 (-1) (-(S0ᵀ ⊗ₖ I1)) := by
    ext r c
    rcases r with ⟨i, j₀⟩ | ⟨i, j₀⟩ <;> rcases c with ⟨k, k₀⟩ | ⟨k, k₀⟩ <;>
      fin_cases j₀ <;> fin_cases k₀
    · by_cases hik : i = k
      · subst hik; simp [A, K, S0, I1, trackingRescaledAAO_def, implicitEulerB_def]
      · simp [A, K, S0, I1, hik, trackingRescaledAAO_def, implicitEulerB_def]
    · by_cases hik : i = k <;> simp [A, K, S0, I1, hik, trackingRescaledAAO_def]
    · by_cases hik : i = k <;> simp [A, K, S0, I1, hik, trackingRescaledAAO_def]
    · by_cases hik : i = k
      · subst hik; simp [A, K, S0, I1, trackingRescaledAAO_def, implicitEulerB_def]; ring
      · simp [A, K, S0, I1, hik, trackingRescaledAAO_def, implicitEulerB_def]
  have hPPh : P * ((1 / 2 : ℂ) • Pᴴ) = 1 := by
    have h1 : (S ⊗ₖ I1) * (Sᴴ ⊗ₖ I1) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hSS, Matrix.mul_one, Matrix.one_kronecker_one]
    have h2 : (Sᴴ ⊗ₖ I1) * (S ⊗ₖ I1) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hStS, Matrix.mul_one, Matrix.one_kronecker_one]
    simp only [hP_eq, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_smul, Matrix.fromBlocks_multiply, I1, neg_mul_neg, Matrix.mul_neg,
      Matrix.mul_one, Matrix.one_mul, h1, h2, add_neg_cancel]
    ext r c
    rcases r with r | r <;> rcases c with c | c <;>
      by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply] <;> norm_num
  have hP_unit : IsUnit P := IsUnit.of_mul_eq_one _ hPPh
  have hμ_spec : μ ∈ spectrum ℂ (P⁻¹ * A) := by
    let w : (Fin 4 × Fin 1) ⊕ (Fin 4 × Fin 1) → ℂ :=
      Sum.elim (fun p ↦ if (p.1 : ℕ) = 3 then 1 else 0)
        (fun p ↦ if (p.1 : ℕ) = 0 then -Complex.I else 0)
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h3 := congrFun h0 (Sum.inl (⟨3, by omega⟩, 0))
      simp [w] at h3
    have hAw : A *ᵥ w = μ • (P *ᵥ w) := by
      rw [hA_eq, hP_eq]
      dsimp only [w]
      rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      ext x
      rcases x with ⟨i, j₀⟩ | ⟨i, j₀⟩ <;> fin_cases j₀ <;> fin_cases i <;>
        (simp only [μ, S, S0, I1, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec,
          Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four,
          Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
          Matrix.twistedShift_apply, Matrix.subdiagShift_apply, Matrix.one_apply]
         rw [Complex.ext_iff]; norm_num)
    have hdetP : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP_unit
    have heig : (P⁻¹ * A) *ᵥ w = μ • w := by
      rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P hdetP, Matrix.one_mulVec]
    rw [spectrum.mem_iff]
    intro hu
    have hker : (algebraMap ℂ _ μ - P⁻¹ * A) *ᵥ w = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, heig, sub_self]
    exact hw_ne (Matrix.mulVec_injective_iff_isUnit.mpr hu (hker.trans (Matrix.mulVec_zero _).symm))
  have hset : ({1, 1 + trackOmegaPlus 4 1 0 0, 1 + trackOmegaMinus 4 1 0 0} : Set ℂ) = {1} := by
    simp [trackOmegaPlus_def, trackOmegaMinus_def, trackZ₁_def, trackZ₂_def]
  have hμ_ne : μ ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp [μ] at him
  refine ⟨hK, by omega, by simp [hσ], hφ0, hψ0, by simp, hP_unit, hμ_spec, ?_, ?_⟩
  · rw [hφ0, hψ0, hset]
  · rw [hφ0, hψ0, hset, Set.mem_singleton_iff]
    exact hμ_ne

/-! ### Section 3: Right half-disk eigenvalue localization (Corollary 2.3) -/

/-- Whenever `K` is positive definite and `0 < τ`, `K` is Hermitian and every spatial mode
parameter `φ_j = (1 + τ σ_j)⁻¹` satisfies `0 < φ_j < 1` (hence `1 + τ σ_j ≠ 0`). -/
theorem posDef_trackModePhi_mem_Ioo {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    ∃ hKh : K.IsHermitian,
      (∀ j : Fin m, 0 < hKh.eigenvalues j) ∧
      (∀ j : Fin m, 1 + τ * hKh.eigenvalues j ≠ 0) ∧
      (∀ j : Fin m,
        0 < trackModePhi τ (hKh.eigenvalues j) ∧ trackModePhi τ (hKh.eigenvalues j) < 1) := by
  refine ⟨hK.isHermitian, fun j ↦ hK.eigenvalues_pos j, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hσ := hK.eigenvalues_pos j
    positivity
  · exact trackModePhi_mem_Ioo hτ (hK.eigenvalues_pos j)

private lemma one_mem_rightHalfDisk : (1 : ℂ) ∈ rightHalfDisk := by
  rw [mem_rightHalfDisk]
  refine ⟨by simp; norm_num, ?_⟩
  rw [show (1 : ℂ) - (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  norm_num

/-- **Right half-disk spectral localization for `α = -1`**:
for `4 < L`, self-adjoint `K`, `τ ≠ 0`, `0 < γ`, and `0 < φ_j < 1` for every spatial mode `j`, all
eigenvalues of `(trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ * trackingRescaledAAO (L - 1) m τ γ K`
lie inside `rightHalfDisk = {z ∈ ℂ | 1/2 ≤ z.re ∧ ‖z - 1/2‖ ≤ 1/2}`. -/
theorem spectrum_trackingPrecond_neg_one_subset_rightHalfDisk {L m : ℕ} (hL : 4 < L)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ)
    (hφ : ∀ j : Fin m,
      0 < trackModePhi τ (hK.eigenvalues j) ∧ trackModePhi τ (hK.eigenvalues j) < 1) :
    spectrum ℂ ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K) ⊆ rightHalfDisk := by
  have hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0 := fun j h0 ↦ by
    have hpos := (hφ j).1
    rw [trackModePhi_def, h0, inv_zero] at hpos
    exact lt_irrefl 0 hpos
  have hspec := spectrum_trackingPrecond_inv_mul_pm_one hL hK hτ hγ (Or.inr rfl) hd
  rw [show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num] at hspec
  rw [hspec]
  refine Set.iUnion_subset fun j z hz ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact one_mem_rightHalfDisk
  · exact openRightHalfDisk_subset_rightHalfDisk
      (one_add_trackOmegaPlus_mem_openRightHalfDisk (by omega) (hφ j).1 (hφ j).2 _)
  · exact openRightHalfDisk_subset_rightHalfDisk
      (one_add_trackOmegaMinus_mem_openRightHalfDisk (by omega) (hφ j).1 (hφ j).2 _)

/-- Sharp non-unit spectral localization for `α = -1`: every eigenvalue distinct from `1` lies
strictly inside `openRightHalfDisk`. -/
theorem spectrum_trackingPrecond_neg_one_diff_one_subset_openRightHalfDisk {L m : ℕ} (hL : 4 < L)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ)
    (hφ : ∀ j : Fin m,
      0 < trackModePhi τ (hK.eigenvalues j) ∧ trackModePhi τ (hK.eigenvalues j) < 1) :
    spectrum ℂ ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K) \ {1} ⊆ openRightHalfDisk := by
  have hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0 := fun j h0 ↦ by
    have hpos := (hφ j).1
    rw [trackModePhi_def, h0, inv_zero] at hpos
    exact lt_irrefl 0 hpos
  have hspec := spectrum_trackingPrecond_inv_mul_pm_one hL hK hτ hγ (Or.inr rfl) hd
  rw [show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num] at hspec
  rw [hspec]
  rintro z ⟨hz, hz1⟩
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz1
  obtain ⟨j, rfl | rfl | rfl⟩ := hz
  · exact absurd rfl hz1
  · exact one_add_trackOmegaPlus_mem_openRightHalfDisk (by omega) (hφ j).1 (hφ j).2 _
  · exact one_add_trackOmegaMinus_mem_openRightHalfDisk (by omega) (hφ j).1 (hφ j).2 _

/-- Positive-definite right half-disk spectral localization: whenever `4 < L`, `K.PosDef`, `0 < τ`,
and `0 < γ`, all eigenvalues of `(trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
trackingRescaledAAO (L - 1) m τ γ K` lie in `rightHalfDisk`. -/
theorem spectrum_trackingPrecond_neg_one_subset_rightHalfDisk_of_posDef {L m : ℕ} (hL : 4 < L)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.PosDef) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    spectrum ℂ ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K) ⊆ rightHalfDisk := by
  obtain ⟨hKh, _, _, hφ⟩ := posDef_trackModePhi_mem_Ioo hK hτ
  exact spectrum_trackingPrecond_neg_one_subset_rightHalfDisk hL hKh hτ.ne' hγ hφ

/-! ### Section 4: Exponential GMRES convergence bound (Theorem 2.4) -/

/-- Residual-polynomial reformulation of `exists_residualPoly_bound_rightHalfDisk`: for every
`0 < ρ < 2`, there exists `κ > 0` such that for every degree `k : ℕ`, some normalized residual
polynomial `p ∈ Polynomial.residualPolySet ℂ k` satisfies `‖p.eval z‖ ≤ κ * ρ ^ (-k)` on all of
`rightHalfDisk`. -/
theorem exists_mem_residualPolySet_norm_eval_le_rightHalfDisk {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    ∃ κ > 0, ∀ k : ℕ, ∃ p ∈ Polynomial.residualPolySet ℂ k,
      ∀ z ∈ rightHalfDisk, ‖p.eval z‖ ≤ κ * ρ ^ (-(k : ℤ)) := by
  obtain ⟨κ, hκ, hres⟩ := exists_residualPoly_bound_rightHalfDisk hρ0 hρ2
  refine ⟨κ, hκ, fun k ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_zero, hp_bound⟩ := hres k
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hp_deg), hp_zero⟩,
    hp_bound⟩

private lemma diag_mem_spectrum_of_eq_mul_diagonal_mul_inv {I : Type*} [Fintype I] [DecidableEq I]
    {M V : Matrix I I ℂ} {d : I → ℂ} (hV : IsUnit V) (hM : M = V * Matrix.diagonal d * V⁻¹)
    (i : I) : d i ∈ spectrum ℂ M := by
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  let v : I → ℂ := V *ᵥ Pi.single i 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := (Matrix.mulVec_injective_iff_isUnit.mpr hV) (hv0.trans (Matrix.mulVec_zero _).symm)
    have hi := congrFun h0 i
    simp at hi
  have hdiag : Matrix.diagonal d *ᵥ Pi.single i (1 : ℂ) = d i • Pi.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hMv : M *ᵥ v = d i • v := by
    dsimp only [v]
    rw [hM, Matrix.mulVec_mulVec, Matrix.mul_assoc _ V⁻¹ V,
      Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hdiag, Matrix.mulVec_smul]
  rw [spectrum.mem_iff]
  intro hu
  have hker : (algebraMap ℂ (Matrix I I ℂ) (d i) - M) *ᵥ v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hMv, sub_self]
  exact hv_ne (Matrix.mulVec_injective_iff_isUnit.mpr hu (hker.trans (Matrix.mulVec_zero _).symm))

/-- **Abstract half-disk Bauer–Fike GMRES bound**: for every `0 < ρ < 2`, there exists `κ > 0`
(independent of dimension, matrix, eigenvector basis, right-hand side, initial guess, and step `k`)
such that for any invertible diagonalizable `M = V * diagonal d * V⁻¹` with
`spectrum ℂ M ⊆ rightHalfDisk`, the `k`-th GMRES residual satisfies
`‖b - M x_k‖₂ ≤ κ₂(V) κ ρ^(-k) ‖b - M x_0‖₂`. -/
theorem gmres_residual_bound_of_spectrum_subset_rightHalfDisk {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    ∃ κ > 0, ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
      {M V : Matrix I I ℂ} {d : I → ℂ},
      IsUnit M → IsUnit V → M = V * Matrix.diagonal d * V⁻¹ →
      spectrum ℂ M ⊆ rightHalfDisk →
      ∀ (b x₀ : EuclideanSpace ℂ I) (k : ℕ),
        ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ ≤
          V.l2CondNumber * κ * ρ ^ (-(k : ℤ)) * ‖b - M.toEuclideanLin x₀‖ ∧
        (b - M.toEuclideanLin x₀ ≠ 0 →
          ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ / ‖b - M.toEuclideanLin x₀‖ ≤
            V.l2CondNumber * κ * ρ ^ (-(k : ℤ))) := by
  obtain ⟨κ, hκ, hpoly⟩ := exists_mem_residualPolySet_norm_eval_le_rightHalfDisk hρ0 hρ2
  refine ⟨κ, hκ, ?_⟩
  intro I _ _ _ M V d hM hV hMdiag hspec b x₀ k
  obtain ⟨p, hp_mem, hp_bound⟩ := hpoly k
  have hd_mem : ∀ i : I, d i ∈ rightHalfDisk := fun i ↦
    hspec (diag_mem_spectrum_of_eq_mul_diagonal_mul_inv hV hMdiag i)
  have hsup : sSup (Set.range fun i : I ↦ ‖p.eval (d i)‖) ≤ κ * ρ ^ (-(k : ℤ)) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact hp_bound (d i) (hd_mem i)
  have hbf := M.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup hM hV hMdiag b x₀ k hp_mem
  dsimp only at hbf
  have hmult : ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ ≤
      V.l2CondNumber * κ * ρ ^ (-(k : ℤ)) * ‖b - M.toEuclideanLin x₀‖ := by
    calc ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖
        ≤ V.l2CondNumber * sSup (Set.range fun i : I ↦ ‖p.eval (d i)‖) *
            ‖b - M.toEuclideanLin x₀‖ := hbf
      _ ≤ V.l2CondNumber * (κ * ρ ^ (-(k : ℤ))) * ‖b - M.toEuclideanLin x₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsup V.l2CondNumber_nonneg) (norm_nonneg _)
      _ = V.l2CondNumber * κ * ρ ^ (-(k : ℤ)) * ‖b - M.toEuclideanLin x₀‖ := by ring
  refine ⟨hmult, fun hr0 ↦ ?_⟩
  exact (div_le_iff₀ (norm_pos_iff.mpr hr0)).mpr hmult

/-- **Mesh- and problem-independent exponential GMRES convergence bound**:
for `4 < L`, `0 < m`, Hermitian `K`, `τ ≠ 0`, `0 < γ`, and `0 < φ_j < 1` for all `j : Fin m`:
- (a) `P(-1)` and `M := P(-1)⁻¹ \widehat{A}` are invertible and `M` is complex-diagonalizable
  `M = V * diagonal d * V⁻¹` with all eigenvalues in `rightHalfDisk`;
- (b) for every `0 < ρ < 2`, there exists a mesh- and problem-independent constant `κ_ρ > 0`
  such that for every invertible eigenvector matrix `V` (`M = V * diagonal d * V⁻¹`), right-hand
  side `b`, initial guess `x₀`, and GMRES iteration `k : ℕ`,
  `‖r^k‖₂ ≤ κ₂(V) κ_ρ ρ^(-k) ‖r^0‖₂` and `‖r^k‖₂ / ‖r^0‖₂ ≤ κ₂(V) κ_ρ ρ^(-k)` when `r^0 ≠ 0`. -/
theorem exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one {L m : ℕ}
    (hL : 4 < L) (hm : 0 < m) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    {τ γ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ)
    (hφ : ∀ j : Fin m,
      0 < trackModePhi τ (hK.eigenvalues j) ∧ trackModePhi τ (hK.eigenvalues j) < 1) :
    let M := (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K
    IsUnit (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K) ∧
    IsUnit M ∧
    (∃ (V : Matrix ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))
          ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) ℂ)
        (d : (Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m) → ℂ),
      IsUnit V ∧ M = V * Matrix.diagonal d * V⁻¹ ∧ ∀ i, d i ∈ rightHalfDisk) ∧
    (∀ {ρ : ℝ}, 0 < ρ → ρ < 2 →
      ∃ κ > 0, ∀
        (V : Matrix ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))
          ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) ℂ)
        (d : (Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m) → ℂ),
        IsUnit V → M = V * Matrix.diagonal d * V⁻¹ →
        ∀ (b x₀ : EuclideanSpace ℂ ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))) (k : ℕ),
          ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ ≤
            V.l2CondNumber * κ * ρ ^ (-(k : ℤ)) * ‖b - M.toEuclideanLin x₀‖ ∧
          (b - M.toEuclideanLin x₀ ≠ 0 →
            ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ / ‖b - M.toEuclideanLin x₀‖ ≤
              V.l2CondNumber * κ * ρ ^ (-(k : ℤ)))) := by
  dsimp only
  have hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0 := fun j h0 ↦ by
    have hpos := (hφ j).1
    rw [trackModePhi_def, h0, inv_zero] at hpos
    exact lt_irrefl 0 hpos
  have hPunit : IsUnit (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      isUnit_trackingPrecond_of_isHermitian_pm_one hL hK hτ hγ (Or.inr rfl) hd
  have hspec : spectrum ℂ ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K) ⊆ rightHalfDisk :=
    spectrum_trackingPrecond_neg_one_subset_rightHalfDisk hL hK hτ hγ hφ
  have hMunit : IsUnit ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K) := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
        trackingRescaledAAO (L - 1) m τ γ K) :=
      fun h0_mem ↦ zero_notMem_rightHalfDisk (hspec h0_mem)
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, not_not] at h0
    exact h0
  have hP_modes : ∀ j : Fin m, IsUnit (trackingScalarPrecond (L - 1) ((-1 : ℝ) : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := fun j ↦ by
    rw [← ofReal_trackModePhi, ← ofReal_trackModePsi]
    exact isUnit_trackingScalarPrecond_ofReal (by omega) (Or.inr rfl) _
      (trackModePsi_ne_zero hτ hγ (hd j))
  have hdiag : ∃ (V : Matrix ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))
        ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) ℂ)
      (d : (Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m) → ℂ),
      IsUnit V ∧
      (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ * trackingRescaledAAO (L - 1) m τ γ K =
        V * Matrix.diagonal d * V⁻¹ ∧
      ∀ i, d i ∈ rightHalfDisk := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      exists_diagonalization_trackingPrecond_inv_mul hK hd hP_modes (S := rightHalfDisk) fun j ↦ by
        obtain ⟨Vj, dj, hVj, hMj, hdj⟩ := exists_diagonalization_trackScalar_preconditioned
          (by omega : 3 < L - 1) (hφ j).1 (hφ j).2 (trackModePsi_ne_zero hτ hγ (hd j))
        refine ⟨Vj, dj, hVj, ?_, fun x ↦ ?_⟩
        · rw [← ofReal_trackModePhi, ← ofReal_trackModePsi,
            ← inv_trackScalarP_mul_zero_map_ofReal (by omega) (Or.inr rfl) _
              (trackModePsi_ne_zero hτ hγ (hd j))]
          exact hMj
        · have hx := hdj x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with hx | hx | hx
          · rw [hx]; exact one_mem_rightHalfDisk
          · rw [hx]; exact openRightHalfDisk_subset_rightHalfDisk
              (one_add_trackOmegaPlus_mem_openRightHalfDisk (by omega) (hφ j).1 (hφ j).2 _)
          · rw [hx]; exact openRightHalfDisk_subset_rightHalfDisk
              (one_add_trackOmegaMinus_mem_openRightHalfDisk (by omega) (hφ j).1 (hφ j).2 _)
  have : Nonempty ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) :=
    ⟨Sum.inl (⟨0, by omega⟩, ⟨0, hm⟩)⟩
  refine ⟨hPunit, hMunit, hdiag, fun {ρ} hρ0 hρ2 ↦ ?_⟩
  obtain ⟨κ, hκ, hgmres⟩ := gmres_residual_bound_of_spectrum_subset_rightHalfDisk hρ0 hρ2
  exact ⟨κ, hκ, fun V d hV hMdiag b x₀ k ↦ hgmres hMunit hV hMdiag hspec b x₀ k⟩

/-- Positive-definite exponential GMRES convergence bound:
whenever `4 < L`, `0 < m`, `K.PosDef`, `0 < τ`, and `0 < γ`, `P(-1)⁻¹ \widehat{A}` is
invertible and complex-diagonalizable, and GMRES converges exponentially at rate `O(ρ^(-k))` for
every `0 < ρ < 2` with a mesh- and problem-independent constant `κ_ρ > 0`. -/
theorem exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one_of_posDef {L m : ℕ}
    (hL : 4 < L) (hm : 0 < m) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.PosDef)
    {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    let M := (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
      trackingRescaledAAO (L - 1) m τ γ K
    IsUnit (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K) ∧
    IsUnit M ∧
    (∃ (V : Matrix ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))
          ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) ℂ)
        (d : (Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m) → ℂ),
      IsUnit V ∧ M = V * Matrix.diagonal d * V⁻¹ ∧ ∀ i, d i ∈ rightHalfDisk) ∧
    (∀ {ρ : ℝ}, 0 < ρ → ρ < 2 →
      ∃ κ > 0, ∀
        (V : Matrix ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))
          ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) ℂ)
        (d : (Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m) → ℂ),
        IsUnit V → M = V * Matrix.diagonal d * V⁻¹ →
        ∀ (b x₀ : EuclideanSpace ℂ ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))) (k : ℕ),
          ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ ≤
            V.l2CondNumber * κ * ρ ^ (-(k : ℤ)) * ‖b - M.toEuclideanLin x₀‖ ∧
          (b - M.toEuclideanLin x₀ ≠ 0 →
            ‖b - M.toEuclideanLin (M.gmresIterate b x₀ k)‖ / ‖b - M.toEuclideanLin x₀‖ ≤
              V.l2CondNumber * κ * ρ ^ (-(k : ℤ)))) := by
  obtain ⟨hKh, _, _, hφ⟩ := posDef_trackModePhi_mem_Ioo hK hτ
  exact exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one hL hm hKh hτ.ne' hγ hφ

/-! ### Section 5: Terminal-cost full-system spectrum (Corollary 3.2) -/

/-- Invertibility of the full terminal-cost ParaDiag preconditioner `tcPrecond L m τ γ (α : ℂ) K`
for Hermitian `K`, real `α`, `1 + τ * hK.eigenvalues j ≠ 0`, and non-resonant
`1 - α * (trackModePhi τ (hK.eigenvalues j)) ^ L ≠ 0`. -/
theorem isUnit_tcPrecond_of_isHermitian_real {L m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hres : ∀ j : Fin m, 1 - α * (trackModePhi τ (hK.eigenvalues j)) ^ L ≠ 0) :
    IsUnit (tcPrecond L m τ γ (α : ℂ) K) := by
  refine isUnit_tcPrecond_of_isHermitian hK hd fun j ↦ ?_
  rw [← ofReal_trackModePhi, ← ofReal_tcModePsi]
  exact isUnit_tcScalarPrecond_ofReal (hres j)

/-- **Full-system preconditioned terminal-cost spectrum (reduced-matrix form)**: for `3 < L`,
self-adjoint `K`, real `α`, `1 + τ σ_j ≠ 0`, `φ_j ≠ ±1`, and `1 - α φ_j^L ≠ 0`, the spectrum of
`(tcPrecond L m τ γ α K)⁻¹ * tcAAO L m τ γ K` equals the union over `j : Fin m` of
`{1} ∪ ((1 + ·) '' spectrum ℂ ((tcMred L α φ_j ψ_j).map Complex.ofReal))`. -/
theorem spectrum_tcPrecond_inv_mul_eq_iUnion_tcMred {L m : ℕ} (hL : 3 < L) {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hφ : ∀ j : Fin m,
      trackModePhi τ (hK.eigenvalues j) ≠ 1 ∧ trackModePhi τ (hK.eigenvalues j) ≠ -1)
    (hres : ∀ j : Fin m, 1 - α * (trackModePhi τ (hK.eigenvalues j)) ^ L ≠ 0) :
    spectrum ℂ ((tcPrecond L m τ γ (α : ℂ) K)⁻¹ * tcAAO L m τ γ K) =
      ⋃ j : Fin m,
        ({1} ∪ ((1 + ·) '' spectrum ℂ
          ((tcMred L α (trackModePhi τ (hK.eigenvalues j))
            (tcModePsi τ γ (hK.eigenvalues j))).map Complex.ofReal))) := by
  have hP : ∀ j : Fin m, IsUnit (tcScalarPrecond L (α : ℂ)
      ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := fun j ↦ by
    rw [← ofReal_trackModePhi, ← ofReal_tcModePsi]
    exact isUnit_tcScalarPrecond_ofReal (hres j)
  rw [spectrum_tcPrecond_inv_mul_eq_iUnion hK hd hP]
  refine Set.iUnion_congr fun j ↦ ?_
  rw [← ofReal_trackModePhi, ← ofReal_tcModePsi,
    ← inv_tcScalarP_mul_tcScalarAAO_map_ofReal (hres j)]
  exact spectrum_tcScalar_preconditioned hL _ (hφ j) (hres j)

/-- **Full-system preconditioned terminal-cost spectrum (explicit eigenvalue form)**: for `3 < L`,
self-adjoint `K`, real `α`, `1 + τ σ_j ≠ 0`, `φ_j ≠ ±1`, and `1 - α φ_j^L ≠ 0`, every eigenvalue
of `(tcPrecond L m τ γ α K)⁻¹ * tcAAO L m τ γ K` is either `1` or
`1 + tcEig_{1,2} L α φ_j ψ_j` where `φ_j = (1 + τ σ_j)⁻¹` and `ψ_j = (τ / γ) (1 + τ σ_j)⁻¹`. -/
theorem spectrum_tcPrecond_inv_mul_real {L m : ℕ} (hL : 3 < L) {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hφ : ∀ j : Fin m,
      trackModePhi τ (hK.eigenvalues j) ≠ 1 ∧ trackModePhi τ (hK.eigenvalues j) ≠ -1)
    (hres : ∀ j : Fin m, 1 - α * (trackModePhi τ (hK.eigenvalues j)) ^ L ≠ 0) :
    spectrum ℂ ((tcPrecond L m τ γ (α : ℂ) K)⁻¹ * tcAAO L m τ γ K) =
      ⋃ j : Fin m,
        ({1,
          1 + tcEig₁ L α (trackModePhi τ (hK.eigenvalues j))
            (tcModePsi τ γ (hK.eigenvalues j)),
          1 + tcEig₂ L α (trackModePhi τ (hK.eigenvalues j))
            (tcModePsi τ γ (hK.eigenvalues j))} : Set ℂ) := by
  rw [spectrum_tcPrecond_inv_mul_eq_iUnion_tcMred hL hK hd hφ hres]
  refine Set.iUnion_congr fun j ↦ ?_
  rw [spectrum_tcMred_map_ofReal]
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨ω, (rfl | rfl), rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨_, Or.inr rfl, rfl⟩

/-- Full-system non-resonance singularity counterexample: at `L = 4`, `m = 1`, `τ = 1`, `γ = 1`,
`α = 16`, and `K = (1 : Matrix (Fin 1) (Fin 1) ℂ)`, `3 < L` holds and `K` is positive definite
with `φ_0 = 1 / 2 ≠ ±1`, yet `1 - α * φ_0 ^ L = 0`, so `tcPrecond 4 1 1 1 16 1` is singular. -/
theorem tcPrecond_singular_counterexample :
    let L : ℕ := 4
    let m : ℕ := 1
    let τ : ℝ := 1
    let γ : ℝ := 1
    let α : ℝ := 16
    let K : Matrix (Fin m) (Fin m) ℂ := 1
    ∃ (hKpos : K.PosDef),
      3 < L ∧
      1 + τ * hKpos.isHermitian.eigenvalues 0 ≠ 0 ∧
      trackModePhi τ (hKpos.isHermitian.eigenvalues 0) = 1 / 2 ∧
      1 - α * (trackModePhi τ (hKpos.isHermitian.eigenvalues 0)) ^ L = 0 ∧
      ¬ IsUnit (tcPrecond L m τ γ (α : ℂ) K) := by
  dsimp only
  let K : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hKpos : K.PosDef := Matrix.PosDef.one
  have hKh : K.IsHermitian := hKpos.isHermitian
  have hσ : hKh.eigenvalues 0 = 1 := by
    have hmem := hKh.eigenvalues_mem_spectrum_real 0
    rw [spectrum.mem_iff] at hmem
    by_contra hne
    have hu : IsUnit (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (hKh.eigenvalues 0) - K) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      have h00 : (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (hKh.eigenvalues 0) - K) 0 0 =
          ((hKh.eigenvalues 0 - 1 : ℝ) : ℂ) := by
        simp only [K, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, Complex.real_smul, mul_one]
        push_cast
        ring
      rw [h00]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    exact hmem hu
  have hd : ∀ j : Fin 1, 1 + (1 : ℝ) * hKh.eigenvalues j ≠ 0 := fun j ↦ by
    fin_cases j; simp [hσ]
  have hφ : trackModePhi 1 (hKh.eigenvalues 0) = 1 / 2 := by
    rw [trackModePhi_def, hσ]
    norm_num
  have hres : (1 : ℝ) - 16 * (trackModePhi 1 (hKh.eigenvalues 0)) ^ 4 = 0 := by
    rw [hφ]
    norm_num
  refine ⟨hKpos, by omega, hd 0, hφ, hres, fun hu ↦ ?_⟩
  have hU := isUnit_spatialModeUnitary 4 hKh
  have hU' : IsUnit (spatialModeUnitary 4 hKh)ᴴ := by
    rw [← inv_spatialModeUnitary]; exact Matrix.isUnit_nonsing_inv_iff.mpr hU
  have hconj_unit : IsUnit (Matrix.reindex (modeIndexEquiv 4 1) (modeIndexEquiv 4 1)
      ((spatialModeUnitary 4 hKh)ᴴ * tcPrecond 4 1 1 1 ((16 : ℝ) : ℂ) K *
        spatialModeUnitary 4 hKh)) := by
    rw [Matrix.reindex_apply, Matrix.isUnit_submatrix_equiv]
    exact (hU'.mul hu).mul hU
  have hblk_eq : Matrix.reindex (modeIndexEquiv 4 1) (modeIndexEquiv 4 1)
      ((spatialModeUnitary 4 hKh)ᴴ * tcPrecond 4 1 1 1 ((16 : ℝ) : ℂ) K *
        spatialModeUnitary 4 hKh) =
      Matrix.blockDiagLeft (fun j : Fin 1 ↦ ((1 + (1 : ℝ) * hKh.eigenvalues j : ℝ) : ℂ) •
        tcScalarPrecond 4 ((16 : ℝ) : ℂ) ((1 + (1 : ℝ) * hKh.eigenvalues j)⁻¹ : ℂ)
          (((1 : ℝ) / 1) * (1 + (1 : ℝ) * hKh.eigenvalues j)⁻¹ : ℂ)) := by
    let I4 : Matrix (Fin 4) (Fin 4) ℂ := 1
    let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
    have hform : tcPrecond 4 1 1 1 ((16 : ℝ) : ℂ) K = Matrix.fromBlocks
        (alphaCirculantC 4 ((16 : ℝ) : ℂ) ⊗ₖ I1 + ((1 : ℂ) • I4) ⊗ₖ K)
        ((((1 / 1 : ℝ) : ℂ) • I4) ⊗ₖ I1 + (0 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ K)
        ((0 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ I1 + (0 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ K)
        ((alphaCirculantC 4 ((16 : ℝ) : ℂ))ᵀ ⊗ₖ I1 + ((1 : ℂ) • I4) ⊗ₖ K) := by
      rw [tcPrecond_def, hKh.eq, conjTranspose_alphaCirculantC_ofReal]
      simp only [I4, I1, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.zero_kronecker,
        Complex.ofReal_one, one_smul, add_zero]
    rw [hform, reindex_spatialModeUnitary_conj_kronecker hKh]
    refine congrArg Matrix.blockDiagLeft (funext fun j ↦ ?_)
    have hdj : (1 : ℂ) + (1 : ℂ) * (hKh.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast hd j
    have hψ : ((1 + (1 : ℝ) * hKh.eigenvalues j : ℝ) : ℂ) *
        (((1 : ℝ) / 1) * (1 + (1 : ℝ) * hKh.eigenvalues j)⁻¹ : ℂ) = (((1 : ℝ) / 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]; push_cast
      linear_combination ((1 : ℂ) / (1 : ℂ)) * mul_inv_cancel₀ hdj
    rw [tcScalarPrecond_def, Matrix.fromBlocks_smul]
    congr 1
    · rw [alphaCirculantC_def]; exact mode_shift_smul_eq (hd j) _
    · rw [smul_zero, add_zero, smul_smul, hψ]
    · simp
    · rw [alphaCirculantC_def, Matrix.transpose_sub, Matrix.transpose_one]
      exact mode_shift_smul_eq (hd j) _
  rw [hblk_eq, Matrix.isUnit_blockDiagLeft_iff] at hconj_unit
  have hmode0 := hconj_unit 0
  have hP0_unit : IsUnit (tcScalarPrecond 4 ((16 : ℝ) : ℂ)
      ((1 + (1 : ℝ) * hKh.eigenvalues 0)⁻¹ : ℂ)
      (((1 : ℝ) / 1) * (1 + (1 : ℝ) * hKh.eigenvalues 0)⁻¹ : ℂ)) := by
    rw [Algebra.smul_def, IsUnit.mul_iff] at hmode0
    exact hmode0.2
  have harg1 : ((1 + (1 : ℝ) * hKh.eigenvalues 0)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← ofReal_trackModePhi, hφ]
  have harg2 : (((1 : ℝ) / 1) * (1 + (1 : ℝ) * hKh.eigenvalues 0)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul]
    simp only [Complex.ofReal_one] at harg1 ⊢
    rw [harg1]
    norm_num
  rw [harg1, harg2, ← tcScalarP_map_ofReal] at hP0_unit
  have hnot_real : ¬ IsUnit (tcScalarP 4 16 (1 / 2) (1 / 2)) := by
    rw [isUnit_tcScalarP_iff (by omega)]
    norm_num
  have hdet0 : (tcScalarP 4 16 (1 / 2) (1 / 2)).det = 0 := by
    by_contra hne
    exact hnot_real ((tcScalarP 4 16 (1 / 2) (1 / 2)).isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
  have hdetC : ((tcScalarP 4 16 (1 / 2) (1 / 2)).map Complex.ofReal).det = 0 := by
    have hmap_eq : (tcScalarP 4 16 (1 / 2) (1 / 2)).map Complex.ofReal =
        Complex.ofRealHom.mapMatrix (tcScalarP 4 16 (1 / 2) (1 / 2)) := rfl
    rw [hmap_eq, ← RingHom.map_det, hdet0, map_zero]
  exact (isUnit_iff_ne_zero.mp
    (((tcScalarP 4 16 (1 / 2) (1 / 2)).map Complex.ofReal).isUnit_iff_isUnit_det.mp hP0_unit))
    hdetC

/-! ### Section 6: Discrete 1D Neumann Laplacian -/

/-- First-difference matrix `D : Matrix (Fin (m - 1)) (Fin m) ℂ` mapping `x ↦ (x_{k+1} - x_k)_k`. -/
def neumannDiff1D (m : ℕ) : Matrix (Fin (m - 1)) (Fin m) ℂ :=
  Matrix.of fun (k : Fin (m - 1)) (j : Fin m) ↦
    if (j : ℕ) = (k : ℕ) + 1 then 1 else if (j : ℕ) = (k : ℕ) then -1 else 0

/-- Definitional unfolding lemma for `neumannDiff1D`. -/
theorem neumannDiff1D_def (m : ℕ) :
    neumannDiff1D m = Matrix.of fun (k : Fin (m - 1)) (j : Fin m) ↦
      if (j : ℕ) = (k : ℕ) + 1 then 1 else if (j : ℕ) = (k : ℕ) then -1 else 0 := by rfl

/-- The 1D isolated-boundary (Neumann) discrete Laplacian
`K = (1 / Δx²) tridiag(-1, [1, 2, ..., 2, 1], -1) ∈ ℂ^{m × m}` with `Δx = 1 / m`. -/
def neumannLaplacian1D (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  ((m : ℂ) ^ 2) • Matrix.of fun (i j : Fin m) ↦
    if i = j then
      ((if 0 < (i : ℕ) then (1 : ℂ) else 0) + (if (i : ℕ) + 1 < m then 1 else 0))
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1
    else 0

/-- Definitional unfolding lemma for `neumannLaplacian1D`. -/
theorem neumannLaplacian1D_def (m : ℕ) :
    neumannLaplacian1D m =
      ((m : ℂ) ^ 2) • Matrix.of fun (i j : Fin m) ↦
        if i = j then
          ((if 0 < (i : ℕ) then (1 : ℂ) else 0) + (if (i : ℕ) + 1 < m then 1 else 0))
        else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1
        else 0 := by rfl

/-- Gram factorization
`neumannLaplacian1D m = (m : ℂ) ^ 2 • ((neumannDiff1D m)ᴴ * neumannDiff1D m)`. -/
theorem neumannLaplacian1D_eq_smul_conjTranspose_mul (m : ℕ) :
    neumannLaplacian1D m = ((m : ℂ) ^ 2) • ((neumannDiff1D m)ᴴ * neumannDiff1D m) := by
  ext i j
  rw [neumannLaplacian1D_def, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.mul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  have hterm (k : Fin (m - 1)) :
      (neumannDiff1D m)ᴴ i k * neumannDiff1D m k j =
        (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℂ) else if (i : ℕ) = (k : ℕ) then -1 else 0) *
        (if (j : ℕ) = (k : ℕ) + 1 then 1 else if (j : ℕ) = (k : ℕ) then -1 else 0) := by
    rw [Matrix.conjTranspose_apply, neumannDiff1D_def, Matrix.of_apply, Matrix.of_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsplit : ∀ k : Fin (m - 1),
        (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℂ) else if (i : ℕ) = (k : ℕ) then -1 else 0) *
        (if (i : ℕ) = (k : ℕ) + 1 then 1 else if (i : ℕ) = (k : ℕ) then -1 else 0) =
        (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℂ) else 0) +
        (if (i : ℕ) = (k : ℕ) then 1 else 0) := fun k ↦ by
      split_ifs <;> first | omega | norm_num
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases hi0 : 0 < (i : ℕ)
      · simp only [hi0, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩]
        · dsimp only
          split_ifs with h
          · rfl
          · omega
        · intro k _ hk
          have hne : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
          simp only [hne, ↓reduceIte]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [hi0, ↓reduceIte]
        exact (Finset.sum_eq_zero fun k _ ↦ by
          simp only [show (i : ℕ) ≠ (k : ℕ) + 1 by omega, ↓reduceIte]).symm
    · by_cases him : (i : ℕ) + 1 < m
      · simp only [him, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨(i : ℕ), by omega⟩]
        · simp only [↓reduceIte]
        · intro k _ hk
          have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk (Fin.ext h)
          simp only [Ne.symm hne, ↓reduceIte]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · simp only [him, ↓reduceIte]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        have hk := k.isLt
        simp only [show (i : ℕ) ≠ (k : ℕ) by omega, ↓reduceIte]
  · simp only [hij, ↓reduceIte]
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · have hor : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inl h1
      simp only [hor, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(i : ℕ), by have := j.isLt; omega⟩]
      · simp [h1.symm]
      · intro k _ hk
        have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk (Fin.ext h)
        split_ifs <;> first | omega | ring
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · have hor : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inr h2
        simp only [hor, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨(j : ℕ), by have := i.isLt; omega⟩]
        · simp [h2.symm]
        · intro k _ hk
          have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (Fin.ext h)
          split_ifs <;> first | omega | ring
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
      · have hor : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := not_or.mpr ⟨h1, h2⟩
        simp only [hor, ↓reduceIte]
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
        have hne_ij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        split_ifs <;> first | omega | ring

/-- The discrete 1D Neumann Laplacian `neumannLaplacian1D m` is Hermitian for every `m : ℕ`. -/
theorem isHermitian_neumannLaplacian1D (m : ℕ) : (neumannLaplacian1D m).IsHermitian := by
  rw [neumannLaplacian1D_eq_smul_conjTranspose_mul]
  have hgram := Matrix.isHermitian_conjTranspose_mul_self (neumannDiff1D m)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hgram.eq]
  simp only [star_pow, RCLike.star_def, Complex.conj_natCast]

private lemma ofReal_smul_matrix {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((r : ℂ) • A) = r • A := by
  ext i j
  simp [Complex.real_smul]

/-- The discrete 1D Neumann Laplacian `neumannLaplacian1D m` is positive semidefinite for every
`m : ℕ`. -/
theorem posSemidef_neumannLaplacian1D (m : ℕ) : (neumannLaplacian1D m).PosSemidef := by
  rw [neumannLaplacian1D_eq_smul_conjTranspose_mul,
    show ((m : ℂ) ^ 2) = (((m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_smul_matrix]
  exact (Matrix.posSemidef_conjTranspose_mul_self (neumannDiff1D m)).smul (sq_nonneg (m : ℝ))

/-- The constant vector `1` lies in the kernel of `neumannLaplacian1D m` (`σ = 0` Neumann mode). -/
theorem neumannLaplacian1D_mulVec_one (m : ℕ) :
    neumannLaplacian1D m *ᵥ (fun _ : Fin m ↦ (1 : ℂ)) = 0 := by
  rw [neumannLaplacian1D_eq_smul_conjTranspose_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hdiff : neumannDiff1D m *ᵥ (fun _ : Fin m ↦ (1 : ℂ)) = 0 := by
    ext k
    rw [Matrix.mulVec, dotProduct, neumannDiff1D_def]
    simp only [Matrix.of_apply, mul_one, Pi.zero_apply]
    have hk := k.isLt
    let j1 : Fin m := ⟨(k : ℕ) + 1, by omega⟩
    let j0 : Fin m := ⟨(k : ℕ), by omega⟩
    have hj_ne : j0 ≠ j1 := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [j0, j1] at this
      omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1),
      Finset.sum_eq_single j0]
    · simp [j0, j1]
    · intro j hj hjk
      have hj1 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦
        (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj2 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
      simp [hj1, hj2]
    · intro hm
      exact absurd (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j0⟩) hm
  rw [hdiff, Matrix.mulVec_zero, smul_zero]

/-- Adding any strictly positive reaction/damping shift `(c : ℂ) • 1` (`0 < c`) to
`neumannLaplacian1D m` yields a strictly positive-definite spatial operator. -/
theorem posDef_neumannLaplacian1D_add_smul_one (m : ℕ) {c : ℝ} (hc : 0 < c) :
    (neumannLaplacian1D m + (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
  rw [ofReal_smul_matrix]
  exact (Matrix.PosDef.one.smul hc).posSemidef_add (posSemidef_neumannLaplacian1D m)

/-- **Concrete multi-mode intended-domain PDE witness**: on the `m = 4` spatial discretization
`K = neumannLaplacian1D 4 + 1` (a non-scalar, non-diagonal tridiagonal 1D reaction-diffusion
operator on `[0, 1]` with `Δx = 1/4`) and `L = 6` time steps (`4 < L`), `τ = 1 / 10`,
`γ = 1 / 100`, and `α_tc = 1 / 2`:
1. `K` is non-scalar, non-diagonal, positive definite, and Hermitian with `0 < φ_j < 1` for all
   `j : Fin 4`;
2. `trackingPrecond 5 4 (1/10) (1/100) (-1) K` is invertible and all eigenvalues of its
   preconditioned system lie inside `rightHalfDisk`;
3. the preconditioned tracking system is complex-diagonalizable with eigenvalues in
   `rightHalfDisk`, satisfying the mesh- and problem-independent exponential GMRES bound;
4. `tcPrecond 6 4 (1/10) (1/100) (1/2) K` is invertible and its preconditioned spectrum equals
   `⋃ j : Fin 4, {1, 1 + tcEig₁ 6 (1/2) φ_j ψ_j, 1 + tcEig₂ 6 (1/2) φ_j ψ_j}`. -/
theorem intended_domain_reaction_diffusion_witness :
    let L : ℕ := 6
    let m : ℕ := 4
    let K : Matrix (Fin m) (Fin m) ℂ := neumannLaplacian1D m + 1
    let τ : ℝ := 1 / 10
    let γ : ℝ := 1 / 100
    let α_tc : ℝ := 1 / 2
    K.PosDef ∧
    ∃ (hKh : K.IsHermitian),
      4 < L ∧ 3 < L ∧ 2 ≤ m ∧
      K ≠ 1 ∧ K 0 1 ≠ 0 ∧
      (∀ j : Fin m,
        0 < trackModePhi τ (hKh.eigenvalues j) ∧ trackModePhi τ (hKh.eigenvalues j) < 1) ∧
      IsUnit (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K) ∧
      spectrum ℂ ((trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ *
        trackingRescaledAAO (L - 1) m τ γ K) ⊆ rightHalfDisk ∧
      (∃ (V : Matrix ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m))
            ((Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m)) ℂ)
          (d : (Fin (L - 1) × Fin m) ⊕ (Fin (L - 1) × Fin m) → ℂ),
        IsUnit V ∧
        (trackingPrecond (L - 1) m τ γ (-1 : ℂ) K)⁻¹ * trackingRescaledAAO (L - 1) m τ γ K =
          V * Matrix.diagonal d * V⁻¹ ∧
        ∀ i, d i ∈ rightHalfDisk) ∧
      IsUnit (tcPrecond L m τ γ (α_tc : ℂ) K) ∧
      spectrum ℂ ((tcPrecond L m τ γ (α_tc : ℂ) K)⁻¹ * tcAAO L m τ γ K) =
        ⋃ j : Fin m,
          ({1,
            1 + tcEig₁ L α_tc (trackModePhi τ (hKh.eigenvalues j))
              (tcModePsi τ γ (hKh.eigenvalues j)),
            1 + tcEig₂ L α_tc (trackModePhi τ (hKh.eigenvalues j))
              (tcModePsi τ γ (hKh.eigenvalues j))} : Set ℂ) := by
  dsimp only
  let K : Matrix (Fin 4) (Fin 4) ℂ := neumannLaplacian1D 4 + 1
  have hKpos : K.PosDef := by
    simpa [K] using posDef_neumannLaplacian1D_add_smul_one 4 zero_lt_one
  have hKh : K.IsHermitian := hKpos.isHermitian
  obtain ⟨_, _, hd, hφ⟩ := posDef_trackModePhi_mem_Ioo hKpos (by norm_num : (0 : ℝ) < 1 / 10)
  have hK01 : K 0 1 ≠ 0 := by
    simp [K, neumannLaplacian1D_def]
  have hKne1 : K ≠ 1 := fun h ↦ hK01 (by rw [h]; simp)
  have hφ_ne : ∀ j : Fin 4,
      trackModePhi (1 / 10) (hKh.eigenvalues j) ≠ 1 ∧
      trackModePhi (1 / 10) (hKh.eigenvalues j) ≠ -1 := fun j ↦
    ⟨(hφ j).2.ne, by linarith [(hφ j).1]⟩
  have hres : ∀ j : Fin 4,
      1 - (1 / 2 : ℝ) * (trackModePhi (1 / 10) (hKh.eigenvalues j)) ^ 6 ≠ 0 := fun j ↦ by
    have h0 : 0 ≤ trackModePhi (1 / 10) (hKh.eigenvalues j) := (hφ j).1.le
    have h1 : trackModePhi (1 / 10) (hKh.eigenvalues j) ≤ 1 := (hφ j).2.le
    have hpow : (trackModePhi (1 / 10) (hKh.eigenvalues j)) ^ 6 ≤ 1 := pow_le_one₀ h0 h1
    linarith
  obtain ⟨hP_track, _, hdiag_track, _⟩ :=
    exists_eigenvectorMatrix_and_gmres_bound_trackingPrecond_neg_one_of_posDef
      (by omega : 4 < 6) (by omega : 0 < 4) hKpos
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 1 / 100)
  exact ⟨hKpos, hKh, by omega, by omega, by omega, hKne1, hK01, hφ, hP_track,
    spectrum_trackingPrecond_neg_one_subset_rightHalfDisk_of_posDef (by omega) hKpos
      (by norm_num) (by norm_num),
    hdiag_track,
    isUnit_tcPrecond_of_isHermitian_real hKh hd hres,
    spectrum_tcPrecond_inv_mul_real (by omega) hKh hd hφ_ne hres⟩

end Papers.arxiv_2302_06406
