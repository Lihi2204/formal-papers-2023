module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexMarchenkoPastur
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2303_13587.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Decentralized Wishart Matrices, Marchenko–Pastur Law, and QFT Momentum Space

Formalizes the random-matrix and QFT momentum-space theory for Ruge Lin's paper *Entanglement
Trajectory and its Boundary* (`arXiv:2303.13587v5`, Secs. 3.1, 3.2, 5.1) under standard Lean
axioms in `Papers.«arxiv-2303.13587»`:

* Wishart normalization, ESD, and Marchenko–Pastur law with explicit bulk density and origin atom.
* Decentralized Wishart dominant-eigenvalue bounds (`constEntryMatrix`, two-sided spectral norm
  bounds, asymptotic convergence `λ_max / (α ‖γ‖²) →_P 1`, plus Erratum #4 at line 309 showing
  that `H * Hᴴ` has rank `≤ 1` and eigenvalues `λᵢ = 0` for `i ≥ 1` rather than all `α β |γ|²`).
* QFT momentum-space mean, covariance, exact expected reduced density matrix `ρ_QFT` (with
  `(0, 0)` entry `lam₀ + (1 - lam₀) / α = lam₀ + β σQFT²` giving `𝔼[Tr(ρ_QFT)] = 1`), diagonal
  dominant-eigenvalue lower bound, and an explicit non-vacuity witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Matrix Topology

/-! ### Section 1: Wishart Matrix, ESD, and Marchenko–Pastur Law (`Sec. 3.1`) -/

section WishartMPD

/-- Normalized Wishart matrix `β⁻¹ • (X * Xᴴ)` coincides with `Matrix.sampleCovariance X`. -/
theorem wishartNormalized_eq_sampleCovariance {α β : ℕ} (X : Matrix (Fin α) (Fin β) ℂ) :
    ((β : ℝ)⁻¹ : ℂ) • (X * Xᴴ) = Matrix.sampleCovariance X := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sampleCovariance_apply, Fintype.card_fin, one_div,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]

open Finset in
/-- Cumulative ESD `(M.spectralMeasure hM).real (Set.Iic x)` counts eigenvalues `λᵢ ≤ x`. -/
theorem esd_real_Iic {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {M : Matrix α α ℂ}
    (hM : M.IsHermitian) (x : ℝ) :
    (M.spectralMeasure hM : Measure ℝ).real (Set.Iic x) =
      (#{i | hM.eigenvalues₀ i ≤ x} : ℝ) / Fintype.card α :=
  hM.spectralMeasure_real_Iic x

/-- Marchenko–Pastur theorem for complex Wishart sample covariance matrices with independent,
centered, variance-`σ²` entries and uniformly bounded fourth moment `M₄`. -/
theorem marchenkoPastur_theorem_wishart
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {α β : ℕ → ℕ} [∀ k, Nonempty (Fin (α k))] {lam σ M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule α β lam) (hσ : 0 ≤ σ) (hM₄ : 0 ≤ M₄)
    {X : ∀ k, Ω k → Matrix (Fin (α k)) (Fin (β k)) ℂ}
    (hindep : ∀ k, iIndepFun (fun ij : Fin (α k) × Fin (β k) ↦ fun ω ↦ X k ω ij.1 ij.2) (P k))
    (hmem : ∀ k i j, MemLp (fun ω ↦ X k ω i j) 4 (P k))
    (hmean : ∀ k i j, ∫ ω, X k ω i j ∂(P k) = 0)
    (hvar : ∀ k i j, ∫ ω, ‖X k ω i j‖ ^ 2 ∂(P k) = σ ^ 2)
    (hm₄ : ∀ k i j, ∫ ω, ‖X k ω i j‖ ^ 4 ∂(P k) ≤ M₄) :
    TendstoSpectralDistributionInProb P
      (fun k ω ↦ Matrix.sampleCovariance (X k ω))
      (fun _ _ ↦ Matrix.isHermitian_sampleCovariance _)
      (scaledMarchenkoPasturMeasure lam (σ ^ 2)) :=
  tendstoSpectralDistributionInProb_complexSampleCovariance_of_var
    hS (pow_nonneg hσ 2) hM₄ hindep hmem hmean hvar hm₄

/-- Marchenko–Pastur theorem for scaled standard proper complex Gaussian matrices `(σ : ℂ) • Z`
under `stdComplexGaussianMatrix (α k) (β k)`. -/
theorem marchenkoPastur_theorem_gaussian
    {α β : ℕ → ℕ} [∀ k, Nonempty (Fin (α k))] {lam σ : ℝ}
    (hS : IsMarchenkoPasturSchedule α β lam) (hσ : 0 ≤ σ) :
    TendstoSpectralDistributionInProb
      (fun k ↦ stdComplexGaussianMatrix (α k) (β k))
      (fun _ Z ↦ Matrix.sampleCovariance ((σ : ℂ) • Z))
      (fun _ _ ↦ Matrix.isHermitian_sampleCovariance _)
      (scaledMarchenkoPasturMeasure lam (σ ^ 2)) := by
  have hst (k : ℕ) := stdComplexGaussianMatrix_isStandardizedComplexFourthMomentMatrix (α k) (β k)
  have hnorm_σ : ‖(σ : ℂ)‖ = σ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
  refine tendstoSpectralDistributionInProb_complexSampleCovariance_of_var
    hS (pow_nonneg hσ 2) (by positivity : 0 ≤ 2 * σ ^ 4)
    (fun k ↦ (hst k).iIndepFun.comp (fun _ ↦ ((σ : ℂ) * ·)) fun _ ↦ measurable_const_mul _)
    (fun k i j ↦ ((hst k).memLp_four_entry i j).const_smul (σ : ℂ))
    (fun k i j ↦ by simp [integral_const_mul, (hst k).integral_entry i j])
    (fun k i j ↦ by
      simp [mul_pow, integral_const_mul, (hst k).integral_norm_sq_entry i j])
    (fun k i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hnorm_σ, mul_pow, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left ((hst k).integral_norm_pow_four_entry_le i j)
        (pow_nonneg hσ 4)).trans_eq (mul_comm _ 2))

/-- Scaled lower Marchenko–Pastur spectral edge `λ_- = σ² (1 - √λ)²`. -/
theorem scaledMarchenkoPastur_lowerEdge_eq (lam σ : ℝ) :
    σ ^ 2 * marchenkoPasturLowerEdge lam = σ ^ 2 * (1 - Real.sqrt lam) ^ 2 := by
  rw [marchenkoPasturLowerEdge_def]

/-- Scaled upper Marchenko–Pastur spectral edge `λ_+ = σ² (1 + √λ)²`. -/
theorem scaledMarchenkoPastur_upperEdge_eq (lam σ : ℝ) :
    σ ^ 2 * marchenkoPasturUpperEdge lam = σ ^ 2 * (1 + Real.sqrt lam) ^ 2 := by
  rw [marchenkoPasturUpperEdge_def]

private lemma scaledMarchenkoPasturMeasure_singleton_zero_eq
    {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    scaledMarchenkoPasturMeasure lam (σ ^ 2) {0} = ENNReal.ofReal (max 0 (1 - lam⁻¹)) := by
  rw [scaledMarchenkoPasturMeasure_eq_add_withDensity hlam (pow_pos hσ 2),
    add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0), smul_eq_mul, mul_one,
    withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
    Real.volume_singleton, zero_smul, lintegral_zero_measure, add_zero]

/-- For `1 < lam` and `0 < σ`, the scaled Marchenko–Pastur measure has atom `1 - lam⁻¹` at `0`. -/
theorem scaledMarchenkoPasturMeasure_singleton_zero_of_one_lt
    {lam σ : ℝ} (hlam : 1 < lam) (hσ : 0 < σ) :
    scaledMarchenkoPasturMeasure lam (σ ^ 2) {0} = ENNReal.ofReal (1 - lam⁻¹) := by
  rw [scaledMarchenkoPasturMeasure_singleton_zero_eq (zero_lt_one.trans hlam) hσ,
    max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam.le))]

/-- For `0 < lam ≤ 1` and `0 < σ`, the scaled Marchenko–Pastur measure has no atom at `0`. -/
theorem scaledMarchenkoPasturMeasure_singleton_zero_of_le_one
    {lam σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hσ : 0 < σ) :
    scaledMarchenkoPasturMeasure lam (σ ^ 2) {0} = 0 := by
  rw [scaledMarchenkoPasturMeasure_singleton_zero_eq hlam0 hσ,
    max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hlam0).mpr hlam1)), ENNReal.ofReal_zero]

/-- Explicit bulk density formula matching `dν(x) = (2 π σ² λ x)⁻¹ √((λ_+ - x)(x - λ_-))` on
`[λ_-, λ_+]`. -/
theorem scaledMarchenkoPasturDensity_eq_explicit (lam σ x : ℝ) :
    scaledMarchenkoPasturDensity lam (σ ^ 2) x =
      (Set.Icc (σ ^ 2 * (1 - Real.sqrt lam) ^ 2) (σ ^ 2 * (1 + Real.sqrt lam) ^ 2)).indicator
        (fun y ↦ (2 * Real.pi * σ ^ 2 * lam * y)⁻¹ *
          Real.sqrt ((σ ^ 2 * (1 + Real.sqrt lam) ^ 2 - y) *
            (y - σ ^ 2 * (1 - Real.sqrt lam) ^ 2))) x := by
  have hlo := scaledMarchenkoPastur_lowerEdge_eq lam σ
  have hhi := scaledMarchenkoPastur_upperEdge_eq lam σ
  by_cases hx :
      x ∈ Set.Ioo (σ ^ 2 * (1 - Real.sqrt lam) ^ 2) (σ ^ 2 * (1 + Real.sqrt lam) ^ 2)
  · rw [scaledMarchenkoPasturDensity_of_mem_Ioo (by rwa [hlo, hhi]), hlo, hhi,
      Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx), div_eq_inv_mul, mul_comm]
  · rw [scaledMarchenkoPasturDensity_of_notMem_Ioo (by rwa [hlo, hhi])]
    by_cases hIcc :
        x ∈ Set.Icc (σ ^ 2 * (1 - Real.sqrt lam) ^ 2) (σ ^ 2 * (1 + Real.sqrt lam) ^ 2)
    · rw [Set.indicator_of_mem hIcc]
      simp only [Set.mem_Icc, Set.mem_Ioo, not_and_or, not_lt] at hIcc hx
      rcases hx with hx | hx
      · rw [le_antisymm hx hIcc.1]; simp
      · rw [le_antisymm hIcc.2 hx]; simp
    · rw [Set.indicator_of_notMem hIcc]

/-- Explicit decomposition of `scaledMarchenkoPasturMeasure lam (σ ^ 2)` into its origin atom
`(1 - lam⁻¹) • dirac 0` (when `1 < lam`) and the Lebesgue bulk density. -/
theorem scaledMarchenkoPasturMeasure_eq_explicit {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    scaledMarchenkoPasturMeasure lam (σ ^ 2) =
      (if 1 < lam then ENNReal.ofReal (1 - lam⁻¹) • Measure.dirac 0 else 0) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (
          (Set.Icc (σ ^ 2 * (1 - Real.sqrt lam) ^ 2) (σ ^ 2 * (1 + Real.sqrt lam) ^ 2)).indicator
            (fun y ↦ (2 * Real.pi * σ ^ 2 * lam * y)⁻¹ *
              Real.sqrt ((σ ^ 2 * (1 + Real.sqrt lam) ^ 2 - y) *
                (y - σ ^ 2 * (1 - Real.sqrt lam) ^ 2))) x)) := by
  rw [scaledMarchenkoPasturMeasure_eq_add_withDensity hlam (pow_pos hσ 2)]
  simp_rw [scaledMarchenkoPasturDensity_eq_explicit lam σ]
  split_ifs with h1
  · rw [max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le))]
  · rw [max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hlam).mpr (not_lt.mp h1))),
      ENNReal.ofReal_zero, zero_smul]

end WishartMPD

/-! ### Section 2: Decentralized Wishart Matrices and Dominant Eigenvalue (`Sec. 3.2`) -/

section DecentralizedWishart

open scoped Matrix.Norms.L2Operator

/-- Constant-entry `α × β` complex matrix `H` with every entry equal to `γ`. -/
def constEntryMatrix (α β : ℕ) (γ : ℂ) : Matrix (Fin α) (Fin β) ℂ :=
  Matrix.of fun _ _ ↦ γ

theorem constEntryMatrix_def (α β : ℕ) (γ : ℂ) :
    constEntryMatrix α β γ = Matrix.of fun _ _ ↦ γ := by rfl

@[simp] theorem constEntryMatrix_apply (α β : ℕ) (γ : ℂ) (i : Fin α) (j : Fin β) :
    constEntryMatrix α β γ i j = γ := by rfl

/-- Decomposition `X = H + (X - H)` of a decentralized Wishart sample matrix `X`. -/
theorem matrix_eq_constEntry_add_centered {α β : ℕ} (X : Matrix (Fin α) (Fin β) ℂ) (γ : ℂ) :
    X = constEntryMatrix α β γ + (X - constEntryMatrix α β γ) := by ext i j; simp

/-- Inverse decomposition `H = X + (-(X - H))`. -/
theorem constEntry_eq_matrix_add_neg_centered {α β : ℕ} (X : Matrix (Fin α) (Fin β) ℂ) (γ : ℂ) :
    constEntryMatrix α β γ = X + (-(X - constEntryMatrix α β γ)) := by ext i j; simp

/-- Spectral norm `‖P‖` equals `√(λ_max(Pᴴ * P))`. -/
theorem spectralNorm_eq_sqrt_dominantEigenvalue_conjTranspose_mul_self
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β] (P : Matrix α β ℂ) :
    ‖P‖ = Real.sqrt
      (dominantEigenvalue (Pᴴ * P) (Matrix.isHermitian_conjTranspose_mul_self P)) := by
  rw [dominantEigenvalue_def, ← Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self,
    Real.sqrt_sq (norm_nonneg P)]

/-- Spectral norm `‖P‖` equals `√(λ_max(P * Pᴴ))`. -/
theorem spectralNorm_eq_sqrt_dominantEigenvalue_mul_conjTranspose_self
    {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β]
    (P : Matrix α β ℂ) :
    ‖P‖ = Real.sqrt
      (dominantEigenvalue (P * Pᴴ) (Matrix.isHermitian_mul_conjTranspose_self P)) := by
  rw [← Matrix.l2_opNorm_conjTranspose P,
    spectralNorm_eq_sqrt_dominantEigenvalue_conjTranspose_mul_self Pᴴ]
  have hmul : (Pᴴ)ᴴ * Pᴴ = P * Pᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  congr 1; simp only [dominantEigenvalue_def, hmul]

/-- Triangle inequality `‖P + Q‖ ≤ ‖P‖ + ‖Q‖` for the `ℓ₂` spectral norm. -/
theorem spectralNorm_add_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P Q : Matrix α β ℂ) : ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ := norm_add_le P Q

/-- Every entry of `H * Hᴴ` equals `β * ‖γ‖²`. -/
theorem constEntryMatrix_mul_conjTranspose_apply (α β : ℕ) (γ : ℂ) (i j : Fin α) :
    (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ) i j =
      (((β : ℝ) * ‖γ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The matrix `H * Hᴴ` has rank at most `1`. -/
theorem rank_constEntryMatrix_mul_conjTranspose_le_one (α β : ℕ) (γ : ℂ) :
    (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ).rank ≤ 1 := by
  have heq : constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ =
      Matrix.vecMulVec (fun _ : Fin α ↦ (((β : ℝ) * ‖γ‖ ^ 2 : ℝ) : ℂ)) (fun _ ↦ 1) := by
    ext i j; simp [constEntryMatrix_mul_conjTranspose_apply, Matrix.vecMulVec_apply]
  rw [heq]; exact Matrix.rank_vecMulVec_le _ _

private lemma posSemidef_mul_conjTranspose {α β : ℕ} (A : Matrix (Fin α) (Fin β) ℂ) :
    (A * Aᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose]
    using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

/-- Because `H * Hᴴ` is PSD of rank `≤ 1`, all eigenvalues `λᵢ` for `i ≥ 1` vanish. -/
theorem eigenvalues₀_constEntryMatrix_mul_conjTranspose_of_pos (α β : ℕ) (γ : ℂ)
    (i : Fin (Fintype.card (Fin α))) (hi : 1 ≤ (i : ℕ)) :
    (Matrix.isHermitian_mul_conjTranspose_self (constEntryMatrix α β γ)).eigenvalues₀ i = 0 :=
  (posSemidef_mul_conjTranspose (constEntryMatrix α β γ)).eigenvalues₀_eq_zero_of_rank_le
    (rank_constEntryMatrix_mul_conjTranspose_le_one α β γ) i hi

/-- The dominant eigenvalue of `H * Hᴴ` is `α * β * ‖γ‖²`. -/
theorem dominantEigenvalue_constEntryMatrix_mul_conjTranspose (α β : ℕ) [NeZero α] (γ : ℂ) :
    dominantEigenvalue (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ)
        (Matrix.isHermitian_mul_conjTranspose_self _) =
      (α : ℝ) * (β : ℝ) * ‖γ‖ ^ 2 := by
  have hH := Matrix.isHermitian_mul_conjTranspose_self (constEntryMatrix α β γ)
  let i₀ : Fin (Fintype.card (Fin α)) := ⟨0, Fintype.card_pos⟩
  have htr_sum : Complex.re (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ).trace =
      dominantEigenvalue (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ) hH := by
    have htc : Complex.re (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ).trace =
        ∑ i : Fin α, hH.eigenvalues i := by
      have h := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using h
    have hsum_eig' : ∑ i : Fin α, hH.eigenvalues i =
        ∑ i : Fin (Fintype.card (Fin α)), hH.eigenvalues₀ i :=
      (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin α)))) _ _
        fun i ↦ by rw [hH.eigenvalues_apply_equivOfCardEq]).symm
    have hsum_single' : ∑ i : Fin (Fintype.card (Fin α)), hH.eigenvalues₀ i = hH.eigenvalues₀ i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj ↦
        eigenvalues₀_constEntryMatrix_mul_conjTranspose_of_pos α β γ j
          (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))
    rw [htc, hsum_eig', hsum_single', dominantEigenvalue_def]
  have htr_entry : Complex.re (constEntryMatrix α β γ * (constEntryMatrix α β γ)ᴴ).trace =
      (α : ℝ) * (β : ℝ) * ‖γ‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, constEntryMatrix_mul_conjTranspose_apply,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  exact htr_sum.symm.trans htr_entry

/-- Erratum #4 witness (`Sec. 3.2` of `arXiv:2303.13587v5`): for `α = 2`, `β = 1`,
`γ = 1`, every entry of `H * Hᴴ` equals `1`, yet its second eigenvalue is `0 ≠ 2`. -/
theorem erratum_constEntryMatrix_not_all_eigenvalues_eq :
    let H := constEntryMatrix 2 1 (1 : ℂ)
    (∀ i j : Fin 2, (H * Hᴴ) i j = (((1 : ℕ) : ℝ) * ‖(1 : ℂ)‖ ^ 2 : ℝ)) ∧
      (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
      (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues₀ ⟨1, by decide⟩ ≠
        ((2 : ℝ) * (1 : ℝ) * ‖(1 : ℂ)‖ ^ 2) := by
  refine ⟨fun i j ↦ by simpa using constEntryMatrix_mul_conjTranspose_apply 2 1 1 i j,
    eigenvalues₀_constEntryMatrix_mul_conjTranspose_of_pos 2 1 1 ⟨1, by decide⟩ le_rfl, ?_⟩
  rw [eigenvalues₀_constEntryMatrix_mul_conjTranspose_of_pos 2 1 1 ⟨1, by decide⟩ le_rfl]
  norm_num

private lemma sampleCovariance_eq_scaled_mul_conjTranspose {α β : ℕ}
    (M : Matrix (Fin α) (Fin β) ℂ) :
    Matrix.sampleCovariance M =
      (((Real.sqrt β)⁻¹ : ℂ) • M) * ((((Real.sqrt β)⁻¹ : ℂ) • M))ᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← wishartNormalized_eq_sampleCovariance]
  congr 1
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg β), Complex.ofReal_natCast]

private lemma sqrt_dominantEigenvalue_sampleCovariance_eq_norm {α β : ℕ} [NeZero α]
    (X : Matrix (Fin α) (Fin β) ℂ) :
    Real.sqrt (dominantEigenvalue (Matrix.sampleCovariance X)
        (Matrix.isHermitian_sampleCovariance X)) = ‖((Real.sqrt β)⁻¹ : ℂ) • X‖ := by
  rw [spectralNorm_eq_sqrt_dominantEigenvalue_mul_conjTranspose_self]
  have heq := (sampleCovariance_eq_scaled_mul_conjTranspose X).symm
  congr 1; simp only [dominantEigenvalue_def, heq]

private lemma norm_inv_sqrt_smul_constEntry {α β : ℕ} [NeZero α] (hβ : 0 < β) (γ : ℂ) :
    ‖((Real.sqrt β)⁻¹ : ℂ) • constEntryMatrix α β γ‖ = Real.sqrt α * ‖γ‖ := by
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hβ)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),
    spectralNorm_eq_sqrt_dominantEigenvalue_mul_conjTranspose_self,
    dominantEigenvalue_constEntryMatrix_mul_conjTranspose,
    Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg α) (Nat.cast_nonneg β)),
    Real.sqrt_mul (Nat.cast_nonneg α), Real.sqrt_sq (norm_nonneg γ)]
  field_simp [hsqrtβ_pos.ne']

/-- Deterministic upper bound `√(λ_max(Y_β)) ≤ √α ‖γ‖ + ‖(√β)⁻¹ • (X - H)‖`. -/
theorem sqrt_dominantEigenvalue_sampleCovariance_le {α β : ℕ} [NeZero α] (hβ : 0 < β)
    (X : Matrix (Fin α) (Fin β) ℂ) (γ : ℂ) :
    Real.sqrt (dominantEigenvalue (Matrix.sampleCovariance X)
        (Matrix.isHermitian_sampleCovariance X)) ≤
      Real.sqrt α * ‖γ‖ + ‖((Real.sqrt β)⁻¹ : ℂ) • (X - constEntryMatrix α β γ)‖ := by
  rw [sqrt_dominantEigenvalue_sampleCovariance_eq_norm, ← norm_inv_sqrt_smul_constEntry hβ γ,
    show ((Real.sqrt β)⁻¹ : ℂ) • X = ((Real.sqrt β)⁻¹ : ℂ) • constEntryMatrix α β γ +
      ((Real.sqrt β)⁻¹ : ℂ) • (X - constEntryMatrix α β γ) from by
        rw [← smul_add, ← matrix_eq_constEntry_add_centered]]
  exact norm_add_le _ _

/-- Deterministic lower bound `√α ‖γ‖ ≤ √(λ_max(Y_β)) + ‖(√β)⁻¹ • (X - H)‖`. -/
theorem sqrt_constEntry_le_sqrt_dominantEigenvalue_sampleCovariance {α β : ℕ} [NeZero α]
    (hβ : 0 < β) (X : Matrix (Fin α) (Fin β) ℂ) (γ : ℂ) :
    Real.sqrt α * ‖γ‖ ≤
      Real.sqrt (dominantEigenvalue (Matrix.sampleCovariance X)
        (Matrix.isHermitian_sampleCovariance X)) +
        ‖((Real.sqrt β)⁻¹ : ℂ) • (X - constEntryMatrix α β γ)‖ := by
  rw [sqrt_dominantEigenvalue_sampleCovariance_eq_norm, ← norm_inv_sqrt_smul_constEntry hβ γ,
    show ((Real.sqrt β)⁻¹ : ℂ) • constEntryMatrix α β γ = ((Real.sqrt β)⁻¹ : ℂ) • X +
      (-(((Real.sqrt β)⁻¹ : ℂ) • (X - constEntryMatrix α β γ))) from by
        rw [← smul_neg, ← smul_add, ← constEntry_eq_matrix_add_neg_centered]]
  have htri := norm_add_le (((Real.sqrt β)⁻¹ : ℂ) • X)
    (-(((Real.sqrt β)⁻¹ : ℂ) • (X - constEntryMatrix α β γ)))
  rwa [norm_neg] at htri

/-- Two-sided deterministic bound
`|√(λ_max(Y_β)) - √α ‖γ‖| ≤ ‖(√β)⁻¹ • (X - constEntryMatrix α β γ)‖`. -/
theorem abs_sqrt_dominantEigenvalue_sampleCovariance_sub_le {α β : ℕ} [NeZero α] (hβ : 0 < β)
    (X : Matrix (Fin α) (Fin β) ℂ) (γ : ℂ) :
    |Real.sqrt (dominantEigenvalue (Matrix.sampleCovariance X)
        (Matrix.isHermitian_sampleCovariance X)) - Real.sqrt α * ‖γ‖| ≤
      ‖((Real.sqrt β)⁻¹ : ℂ) • (X - constEntryMatrix α β γ)‖ :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (sqrt_dominantEigenvalue_sampleCovariance_le hβ X γ),
     sub_le_iff_le_add'.mpr (sqrt_constEntry_le_sqrt_dominantEigenvalue_sampleCovariance hβ X γ)⟩

private lemma l2_opNorm_sq_le_sum_norm_sq {α β : ℕ} (M : Matrix (Fin α) (Fin β) ℂ) :
    ‖M‖ ^ 2 ≤ ∑ i : Fin α, ∑ j : Fin β, ‖M i j‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  have hF : 0 ≤ ∑ i : Fin α, ∑ j : Fin β, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M‖ ≤
      Real.sqrt (∑ i : Fin α, ∑ j : Fin β, ‖M i j‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
      le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hF, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M x).ofLp i‖ ≤
        ∑ j : Fin β, ‖M i j‖ * ‖x.ofLp j‖ := by
      change ‖∑ j : Fin β, M i j * x.ofLp j‖ ≤ ∑ j : Fin β, ‖M i j‖ * ‖x.ofLp j‖
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x.ofLp j‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt hF)

private lemma min_one_div_three_le_of_abs_sq_div_sub_one {L A E ε : ℝ}
    (hA : 0 < A) (hbd : |L - A| ≤ E) (hge : ε ≤ |L ^ 2 / A ^ 2 - 1|) :
    min 1 (ε / 3) ≤ E / A := by
  have h1 : |L / A - 1| ≤ E / A := by
    rw [show L / A - 1 = (L - A) / A by field_simp [hA.ne'], abs_div, abs_of_pos hA]
    exact div_le_div_of_nonneg_right hbd hA.le
  have hid : L ^ 2 / A ^ 2 - 1 = (L / A - 1) ^ 2 + 2 * (L / A - 1) := by
    field_simp [hA.ne', (sq_pos_of_pos hA).ne']; ring
  have h2 : |L ^ 2 / A ^ 2 - 1| ≤ (E / A) ^ 2 + 2 * (E / A) := by
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_pow, abs_mul, Nat.abs_ofNat]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      (mul_le_mul_of_nonneg_left h1 zero_le_two)
  by_contra! hlt
  have hEA_nn : 0 ≤ E / A := div_nonneg ((abs_nonneg _).trans hbd) hA.le
  have hEA1 : E / A < 1 := hlt.trans_le (min_le_left _ _)
  have hEAe : E / A < ε / 3 := hlt.trans_le (min_le_right _ _)
  have hsq : (E / A) ^ 2 ≤ E / A := by nlinarith
  linarith [hge.trans h2]

private lemma event_dominantEigenvalue_subset_opNorm {α β : ℕ} [NeZero α] (hβ : 0 < β)
    (X_tilde : Matrix (Fin α) (Fin β) ℂ) {γ : ℂ} (hγ : γ ≠ 0) {ε : ℝ} :
    ε ≤ |dominantEigenvalue (Matrix.sampleCovariance (constEntryMatrix α β γ + X_tilde))
          (Matrix.isHermitian_sampleCovariance _) / ((α : ℝ) * ‖γ‖ ^ 2) - 1| →
      min 1 (ε / 3) ≤ ‖X_tilde‖ / (Real.sqrt ((α : ℝ) * β) * ‖γ‖) := by
  intro hge
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr (NeZero.pos α)
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hlam_nn := dominantEigenvalue_nonneg
    (Matrix.posSemidef_sampleCovariance (constEntryMatrix α β γ + X_tilde))
  have hbd := abs_sqrt_dominantEigenvalue_sampleCovariance_sub_le hβ
    (constEntryMatrix α β γ + X_tilde) γ
  rw [add_sub_cancel_left] at hbd
  have hE : ‖((Real.sqrt β)⁻¹ : ℂ) • X_tilde‖ / (Real.sqrt α * ‖γ‖) =
      ‖X_tilde‖ / (Real.sqrt ((α : ℝ) * β) * ‖γ‖) := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hα_pos.le]
    field_simp [(Real.sqrt_pos.mpr hα_pos).ne', (Real.sqrt_pos.mpr hβ_pos).ne', hγ_pos.ne']
  rw [← hE]
  refine min_one_div_three_le_of_abs_sq_div_sub_one
    (mul_pos (Real.sqrt_pos.mpr hα_pos) hγ_pos) hbd ?_
  rwa [Real.sq_sqrt hlam_nn, mul_pow, Real.sq_sqrt hα_pos.le]

/-- Convergence in probability `λ_max(Y_β(γ k)) / (α * ‖γ k‖²) → 1` for fixed `α, β ≥ 1` and
centered finite-variance noise `X_tilde` as `‖γ k‖ → ∞`. -/
theorem tendsto_dominantEigenvalue_decentralizedWishart_of_mean_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α β : ℕ} [NeZero α] (hβ : 0 < β) {σ : ℝ}
    {X_tilde : Ω → Matrix (Fin α) (Fin β) ℂ}
    (h_mem : ∀ i j, MemLp (fun ω ↦ X_tilde ω i j) 2 P)
    (h_mean : ∀ i j, ∫ ω, X_tilde ω i j ∂P = 0)
    (h_var : ∀ i j, ∫ ω, ‖X_tilde ω i j - ∫ ω', X_tilde ω' i j ∂P‖ ^ 2 ∂P = σ ^ 2)
    {γ : ℕ → ℂ} (hγ : Tendsto (fun k ↦ ‖γ k‖) atTop atTop) :
    ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun k ↦ P.real {ω : Ω |
        ε ≤ |dominantEigenvalue
              (Matrix.sampleCovariance (constEntryMatrix α β (γ k) + X_tilde ω))
              (Matrix.isHermitian_sampleCovariance _) / ((α : ℝ) * ‖γ k‖ ^ 2) - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  let S (k : ℕ) : Set Ω := {ω : Ω | ε ≤ |dominantEigenvalue
    (Matrix.sampleCovariance (constEntryMatrix α β (γ k) + X_tilde ω))
    (Matrix.isHermitian_sampleCovariance _) / ((α : ℝ) * ‖γ k‖ ^ 2) - 1|}
  change Tendsto (fun k ↦ P.real (S k)) atTop (𝓝 0)
  have h_sq_eq (i : Fin α) (j : Fin β) : ∫ ω, ‖X_tilde ω i j‖ ^ 2 ∂P = σ ^ 2 := by
    simpa [h_mean i j] using h_var i j
  let f : Ω → ℝ := fun ω ↦ ∑ i : Fin α, ∑ j : Fin β, ‖X_tilde ω i j‖ ^ 2
  have hf_int_ij (i : Fin α) (j : Fin β) : Integrable (fun ω ↦ ‖X_tilde ω i j‖ ^ 2) P := by
    have hn := (h_mem i j).norm
    simpa [sq_abs] using (memLp_two_iff_integrable_sq_norm hn.aestronglyMeasurable).1 hn
  have hf_int : Integrable f P :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hf_int_ij i j
  have hf_val : ∫ ω, f ω ∂P = (α : ℝ) * (β : ℝ) * σ ^ 2 := by
    simp only [f]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_int_ij i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hf_int_ij _ j, h_sq_eq, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    ring
  let η : ℝ := min 1 (ε / 3)
  have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr (NeZero.pos α)
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have hev : ∀ᶠ k in atTop, P.real (S k) ≤ σ ^ 2 / (η ^ 2 * ‖γ k‖ ^ 2) := by
    filter_upwards [hγ.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
    have hγ_pos : 0 < ‖γ k‖ := lt_of_lt_of_le zero_lt_one hk
    let t : ℝ := η ^ 2 * ((α : ℝ) * β) * ‖γ k‖ ^ 2
    have hsub : S k ⊆ {ω : Ω | t ≤ f ω} := fun ω hω ↦ by
      simp only [S, Set.mem_ofPred_eq] at hω ⊢
      have h1 := event_dominantEigenvalue_subset_opNorm hβ (X_tilde ω) (norm_pos_iff.mp hγ_pos) hω
      have h2 : η * (Real.sqrt ((α : ℝ) * β) * ‖γ k‖) ≤ ‖X_tilde ω‖ :=
        (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (mul_pos hα_pos hβ_pos)) hγ_pos)).mp h1
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα_pos.le hβ_pos.le)] at hsq
      exact (hsq.trans_eq' (by dsimp [t]; ring)).trans (l2_opNorm_sq_le_sum_norm_sq (X_tilde ω))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hf_int t
    have hdiv : P.real {ω : Ω | t ≤ f ω} ≤ ((α : ℝ) * β * σ ^ 2) / t := by
      rw [le_div_iff₀ (by positivity : 0 < t), mul_comm]; exact hmarkov.trans_eq hf_val
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hdiv.trans_eq ?_)
    dsimp [t]; field_simp [hα_pos.ne', hβ_pos.ne', hη_pos.ne', hγ_pos.ne']
  have hlim0 : Tendsto (fun k ↦ σ ^ 2 / (η ^ 2 * ‖γ k‖ ^ 2)) atTop (𝓝 0) := by
    have hpow := ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hγ).const_mul_atTop
      (pow_pos hη_pos 2)
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := σ ^ 2)).mul (tendsto_inv_atTop_zero.comp hpow)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev hlim0

/-- Under `IsMarchenkoPasturSchedule α β lam`, for `γ ≠ 0`, `0 ≤ σ`, and
`Z k ~ stdComplexGaussianMatrix (α k) (β k)`,
`λ_max(sampleCovariance (H_k + σ Z_k)) / (α_k ‖γ‖²) → 1` in probability. -/
theorem tendsto_dominantEigenvalue_decentralizedWishart_gaussian
    {α β : ℕ → ℕ} [∀ k, Nonempty (Fin (α k))] {lam : ℝ}
    (hS : IsMarchenkoPasturSchedule α β lam) {γ : ℂ} (hγ : γ ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real
        {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
          ε ≤ |dominantEigenvalue
                (Matrix.sampleCovariance (constEntryMatrix (α k) (β k) γ + (σ : ℂ) • Z))
                (Matrix.isHermitian_sampleCovariance _) / ((α k : ℝ) * ‖γ‖ ^ 2) - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  let S (k : ℕ) := {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
    ε ≤ |dominantEigenvalue
          (Matrix.sampleCovariance (constEntryMatrix (α k) (β k) γ + (σ : ℂ) • Z))
          (Matrix.isHermitian_sampleCovariance _) / ((α k : ℝ) * ‖γ‖ ^ 2) - 1|}
  change Tendsto (fun k ↦ (stdComplexGaussianMatrix (α k) (β k)).real (S k)) atTop (𝓝 0)
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hempty (k : ℕ) : S k = ∅ := Set.eq_empty_of_forall_notMem fun Z hZ ↦ by
      have hNe : NeZero (α k) := ⟨(hS.featureDim_pos k).ne'⟩
      have h1 := event_dominantEigenvalue_subset_opNorm (hS.sampleSize_pos k)
        (((0 : ℝ) : ℂ) • Z) hγ hZ
      rw [Complex.ofReal_zero, zero_smul, norm_zero, zero_div] at h1
      linarith [lt_min zero_lt_one (by linarith : 0 < ε / 3)]
    simp [hempty]
  · let η : ℝ := min 1 (ε / 3) * ‖γ‖ / σ
    have hη_pos : 0 < η := div_pos (mul_pos (lt_min zero_lt_one (by linarith)) hγ_pos) hσ_pos
    have hbd (k : ℕ) : (stdComplexGaussianMatrix (α k) (β k)).real (S k) ≤
        (stdComplexGaussianMatrix (α k) (β k)).real
          {Z : Matrix (Fin (α k)) (Fin (β k)) ℂ |
            η ≤ ‖Z‖ / Real.sqrt ((α k : ℝ) * (β k : ℝ))} := by
      refine measureReal_mono (fun Z hZ ↦ ?_) (measure_ne_top _ _)
      simp only [S, Set.mem_ofPred_eq] at hZ ⊢
      have hNe : NeZero (α k) := ⟨(hS.featureDim_pos k).ne'⟩
      have h1 := event_dominantEigenvalue_subset_opNorm (hS.sampleSize_pos k) ((σ : ℂ) • Z) hγ hZ
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ_pos] at h1
      have hdiv := div_le_div_of_nonneg_right h1 (div_nonneg hσ_pos.le hγ_pos.le)
      refine (show η ≤ min 1 (ε / 3) / (σ / ‖γ‖) from by
        dsimp [η]; rw [div_div_eq_mul_div]).trans (hdiv.trans_eq ?_)
      field_simp [hσ_pos.ne', hγ_pos.ne']
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbd
      (tendsto_opNorm_div_sqrt_stdComplexGaussianMatrix hS hη_pos)

end DecentralizedWishart

/-! ### Section 3: QFT Momentum Space Analysis (`Sec. 5.1`) -/

section QFTMomentumSpace

/-- Reindex `ψ : Fin (α * β) → ℂ` into a bipartite vector on `Fin α × Fin β`. -/
def bipartiteMulSplit (α β : ℕ) (ψ : Fin (α * β) → ℂ) : Fin α × Fin β → ℂ :=
  fun p ↦ ψ (finProdFinEquiv p)

theorem bipartiteMulSplit_def (α β : ℕ) (ψ : Fin (α * β) → ℂ) :
    bipartiteMulSplit α β ψ = fun p ↦ ψ (finProdFinEquiv p) := by rfl

@[simp] theorem bipartiteMulSplit_apply (α β : ℕ) (ψ : Fin (α * β) → ℂ)
    (a : Fin α) (b : Fin β) :
    bipartiteMulSplit α β ψ (a, b) = ψ (finProdFinEquiv (a, b)) := by rfl

/-- Total squared amplitude is preserved by `bipartiteMulSplit`. -/
theorem sum_normSq_bipartiteMulSplit (α β : ℕ) (ψ : Fin (α * β) → ℂ) :
    ∑ p : Fin α × Fin β, ‖bipartiteMulSplit α β ψ p‖ ^ 2 = ∑ k : Fin (α * β), ‖ψ k‖ ^ 2 :=
  Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl

/-- The `N`-point QFT matrix `qftUnitary N` preserves `∑ ‖ψ k‖²`. -/
theorem normSq_qftUnitary_mulVec (N : ℕ) (ψ : Fin N → ℂ) :
    ∑ k : Fin N, ‖(qftUnitary N *ᵥ ψ) k‖ ^ 2 = ∑ j : Fin N, ‖ψ j‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hdot : star (qftUnitary N *ᵥ ψ) ⬝ᵥ (qftUnitary N *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        qftUnitary_conjTranspose_mul hN, Matrix.vecMul_one]
    have hre := congr_arg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
      show ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) from fun z ↦ by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      Complex.ofReal_re] at hre
    exact hre

/-- Normalized QFT states yield density matrices under bipartite splitting. -/
theorem isDensityMatrix_reducedDensityMatrix_bipartiteMulSplit_qft (α β : ℕ) {ψ : Fin (α * β) → ℂ}
    (hψ : ∑ j : Fin (α * β), ‖ψ j‖ ^ 2 = 1) :
    (reducedDensityMatrix (bipartiteMulSplit α β (qftUnitary (α * β) *ᵥ ψ))).IsDensityMatrix :=
  isDensityMatrix_reducedDensityMatrix <| by
    rw [sum_normSq_bipartiteMulSplit, normSq_qftUnitary_mulVec, hψ]

private lemma sum_qftUnitary_row_zero (N : ℕ) [NeZero N] :
    ∑ j : Fin N, qftUnitary N 0 j = ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hterm (j : Fin N) : qftUnitary N 0 j = ((N : ℝ)⁻¹.sqrt : ℂ) := by simp [qftUnitary_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact_mod_cast (by
    rw [Real.sqrt_inv, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hN_pos).ne',
      Real.mul_self_sqrt hN_pos.le] : (N : ℝ) * (N : ℝ)⁻¹.sqrt = Real.sqrt (N : ℝ))

private lemma sum_qftUnitary_row_ne_zero {N : ℕ} [NeZero N] {k : Fin N} (hk : k ≠ 0) :
    ∑ j : Fin N, qftUnitary N k j = 0 := by
  have hterm (j : Fin N) : qftUnitary N k j =
      ((N : ℝ)⁻¹.sqrt : ℂ) * ZMod.stdAddChar (-((k : ℕ) : ZMod N) * ((j : ℕ) : ZMod N)) := by
    have hz : -((k : ℕ) : ZMod N) * ((j : ℕ) : ZMod N) =
        ((-(k.val : ℤ) * (j.val : ℤ) : ℤ) : ZMod N) := by push_cast; ring
    rw [hz, ZMod.stdAddChar_coe, qftUnitary_apply]; congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have heq : (∑ j : Fin N, ZMod.stdAddChar (-((k : ℕ) : ZMod N) * ((j : ℕ) : ZMod N))) =
      ∑ j : ZMod N, ZMod.stdAddChar (-((k : ℕ) : ZMod N) * j) :=
    Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun j ↦
      congr_arg (fun x ↦ ZMod.stdAddChar (-((k : ℕ) : ZMod N) * x)) <| by
        cases N with
        | zero => exact False.elim (NeZero.ne 0 rfl)
        | succ m => exact ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) j)
  have hne : -((k : ℕ) : ZMod N) ≠ 0 := fun h0 ↦ hk <| Fin.ext <| by
    have hval := congr_arg ZMod.val (neg_eq_zero.mp h0)
    rwa [ZMod.val_natCast_of_lt k.isLt, ZMod.val_zero] at hval
  rw [heq, show ∑ j : ZMod N, ZMod.stdAddChar (-((k : ℕ) : ZMod N) * j) = 0 from by
    simpa using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne), mul_zero]

private lemma memLp_qft_delta_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {δ : Fin N → Ω → ℂ} (hδ_mem : ∀ j, MemLp (δ j) 2 P) (k : Fin N) :
    MemLp (fun ω ↦ (qftUnitary N *ᵥ (fun j ↦ δ j ω)) k) 2 P :=
  memLp_finsetSum Finset.univ fun j _ ↦ (hδ_mem j).const_mul _

private lemma memLp_qft_mulVec_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (γ_c : ℂ) {δ : Fin N → Ω → ℂ}
    (hδ_mem : ∀ j, MemLp (δ j) 2 P) (k : Fin N) :
    MemLp (fun ω ↦ (qftUnitary N *ᵥ (fun j ↦ γ_c + δ j ω)) k) 2 P :=
  memLp_finsetSum Finset.univ fun j _ ↦ ((memLp_const γ_c).add (hδ_mem j)).const_mul _

private lemma integrable_reducedDensityMatrix_qft_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α β : ℕ) (γ_c : ℂ)
    {δ : Fin (α * β) → Ω → ℂ} (hδ_mem : ∀ j, MemLp (δ j) 2 P) (a₁ a₂ : Fin α) :
    Integrable (fun ω ↦ reducedDensityMatrix
      (bipartiteMulSplit α β (qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω))) a₁ a₂) P := by
  simp only [reducedDensityMatrix_apply, bipartiteMulSplit_apply]
  exact integrable_finsetSum Finset.univ fun b _ ↦
    (memLp_qft_mulVec_entry γ_c hδ_mem _).integrable_mul
      (memLp_qft_mulVec_entry γ_c hδ_mem _).star

private lemma integral_qft_mulVec_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (γ_c : ℂ) {δ : Fin N → Ω → ℂ}
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0) (k : Fin N) :
    ∫ ω, (qftUnitary N *ᵥ (fun j ↦ γ_c + δ j ω)) k ∂P =
      (∑ j : Fin N, qftUnitary N k j) * γ_c := by
  have hint : ∀ j ∈ Finset.univ, Integrable (fun ω ↦ qftUnitary N k j * (γ_c + δ j ω)) P :=
    fun j _ ↦ ((integrable_const γ_c).add (hδ_int j)).const_mul _
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ hint, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_add (integrable_const γ_c) (hδ_int j),
    integral_const, probReal_univ, one_smul, hδ_mean j, add_zero]

private lemma qft_mulVec_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (γ_c : ℂ) {δ : Fin N → Ω → ℂ}
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0)
    (ω : Ω) (k : Fin N) :
    (qftUnitary N *ᵥ (fun j ↦ γ_c + δ j ω)) k -
        ∫ ω', (qftUnitary N *ᵥ (fun j ↦ γ_c + δ j ω')) k ∂P =
      (qftUnitary N *ᵥ (fun j ↦ δ j ω)) k := by
  have hdecomp : (qftUnitary N *ᵥ (fun j ↦ γ_c + δ j ω)) k =
      (∑ j : Fin N, qftUnitary N k j) * γ_c + (qftUnitary N *ᵥ (fun j ↦ δ j ω)) k := by
    simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hdecomp, integral_qft_mulVec_eq_sum γ_c hδ_int hδ_mean k, add_sub_cancel_left]

section QFTMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (α β : ℕ) [NeZero α] [NeZero β] (γ_c : ℂ) {δ : Fin (α * β) → Ω → ℂ}

/-- Expected zero-momentum QFT coefficient: `𝔼[(QFT *ᵥ (γ_c + δ)) 0] = √(α β) · γ_c`. -/
theorem integral_qft_mulVec_zero (hδ_int : ∀ j, Integrable (δ j) P)
    (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0) :
    ∫ ω, (qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)) 0 ∂P =
      ((Real.sqrt ((α : ℝ) * β) : ℝ) : ℂ) * γ_c := by
  rw [integral_qft_mulVec_eq_sum γ_c hδ_int hδ_mean 0, sum_qftUnitary_row_zero (α * β),
    Nat.cast_mul]

/-- Expected nonzero-momentum QFT coefficients vanish:
`𝔼[(QFT *ᵥ (γ_c + δ)) k] = 0` for `k ≠ 0`. -/
theorem integral_qft_mulVec_ne_zero (hδ_int : ∀ j, Integrable (δ j) P)
    (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0) {k : Fin (α * β)} (hk : k ≠ 0) :
    ∫ ω, (qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)) k ∂P = 0 := by
  rw [integral_qft_mulVec_eq_sum γ_c hδ_int hδ_mean k, sum_qftUnitary_row_ne_zero hk, zero_mul]

/-- Covariance of QFT modes: uncorrelated mean-zero entries with variance `σQFT²` yield
uncorrelated QFT modes with variance `σQFT²`. -/
theorem integral_qft_mulVec_cov {σQFT : ℝ} (hδ_int : ∀ j, Integrable (δ j) P)
    (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0) (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) (k l : Fin (α * β)) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, (Q ω k - ∫ ω', Q ω' k ∂P) * star (Q ω l - ∫ ω', Q ω' l ∂P) ∂P =
      if k = l then ((σQFT ^ 2 : ℝ) : ℂ) else 0 := by
  intro Q; dsimp only [Q]
  simp_rw [qft_mulVec_sub_mean γ_c hδ_int hδ_mean]
  have hint (j₁ j₂ : Fin (α * β)) :
      Integrable (fun ω ↦ (qftUnitary (α * β) k j₁ * star (qftUnitary (α * β) l j₂)) *
        (δ j₁ ω * star (δ j₂ ω))) P :=
    ((hδ_mem j₁).integrable_mul (hδ_mem j₂).star).const_mul _
  have hexp (ω : Ω) :
      (qftUnitary (α * β) *ᵥ (fun j ↦ δ j ω)) k *
          star ((qftUnitary (α * β) *ᵥ (fun j ↦ δ j ω)) l) =
        ∑ j₁ : Fin (α * β), ∑ j₂ : Fin (α * β),
          (qftUnitary (α * β) k j₁ * star (qftUnitary (α * β) l j₂)) *
            (δ j₁ ω * star (δ j₂ ω)) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun j₁ _ ↦ integrable_finsetSum Finset.univ fun j₂ _ ↦
    hint j₁ j₂]
  have hdiag (j : Fin (α * β)) : ∫ ω, δ j ω * star (δ j ω) ∂P = ((σQFT ^ 2 : ℝ) : ℂ) := by
    have hpt : (fun ω ↦ δ j ω * star (δ j ω)) = fun ω ↦ ((‖δ j ω‖ ^ 2 : ℝ) : ℂ) :=
      funext fun ω ↦ by simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hpt, integral_complex_ofReal, hδ_var j]
  have hsum : ∑ j₁ : Fin (α * β), ∫ ω, ∑ j₂ : Fin (α * β),
      (qftUnitary (α * β) k j₁ * star (qftUnitary (α * β) l j₂)) * (δ j₁ ω * star (δ j₂ ω)) ∂P =
      ∑ j : Fin (α * β), (qftUnitary (α * β) k j * star (qftUnitary (α * β) l j)) *
        ((σQFT ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j₂ _ ↦ hint j₁ j₂, Finset.sum_eq_single j₁]
    · rw [integral_const_mul, hdiag j₁]
    · intro j₂ _ hj; rw [integral_const_mul, hδ_ortho hj.symm, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₁))
  rw [hsum, ← Finset.sum_mul]
  have hent := congr_fun (congr_fun
    (qftUnitary_mul_conjTranspose (Nat.mul_pos (NeZero.pos α) (NeZero.pos β))) k) l
  rw [Matrix.mul_apply] at hent
  simp only [Matrix.conjTranspose_apply] at hent
  rw [hent, Matrix.one_apply]
  split_ifs <;> simp

private lemma integral_qft_entry_mul_star {σQFT : ℝ} (hδ_int : ∀ j, Integrable (δ j) P)
    (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0) (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) (k l : Fin (α * β)) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, Q ω k * star (Q ω l) ∂P =
      (∫ ω, Q ω k ∂P) * star (∫ ω, Q ω l ∂P) +
        if k = l then ((σQFT ^ 2 : ℝ) : ℂ) else 0 := by
  intro Q
  let μk : ℂ := ∫ ω, Q ω k ∂P
  let μl : ℂ := ∫ ω, Q ω l ∂P
  let Δk : Ω → ℂ := fun ω ↦ (qftUnitary (α * β) *ᵥ (fun j ↦ δ j ω)) k
  let Δl : Ω → ℂ := fun ω ↦ (qftUnitary (α * β) *ᵥ (fun j ↦ δ j ω)) l
  have h1 : Integrable (fun _ : Ω ↦ μk * star μl) P := integrable_const _
  have h2 : Integrable (fun ω ↦ μk * star (Δl ω)) P :=
    ((memLp_qft_delta_entry hδ_mem l).star.integrable one_le_two).const_mul _
  have h3 : Integrable (fun ω ↦ Δk ω * star μl) P :=
    ((memLp_qft_delta_entry hδ_mem k).integrable one_le_two).mul_const _
  have h4 : Integrable (fun ω ↦ Δk ω * star (Δl ω)) P :=
    (memLp_qft_delta_entry hδ_mem k).integrable_mul (memLp_qft_delta_entry hδ_mem l).star
  have h12 : Integrable (fun ω ↦ μk * star μl + μk * star (Δl ω)) P := h1.add h2
  have h123 : Integrable (fun ω ↦ μk * star μl + μk * star (Δl ω) + Δk ω * star μl) P :=
    h12.add h3
  have hΔ_int0 (m : Fin (α * β)) :
      ∫ ω, (qftUnitary (α * β) *ᵥ (fun j ↦ δ j ω)) m ∂P = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hδ_int j).const_mul _]
    simp [integral_const_mul, hδ_mean]
  have hsplit (ω : Ω) : Q ω k * star (Q ω l) =
      μk * star μl + μk * star (Δl ω) + Δk ω * star μl + Δk ω * star (Δl ω) := by
    have hk' : Q ω k = μk + Δk ω := eq_add_of_sub_eq' (qft_mulVec_sub_mean γ_c hδ_int hδ_mean ω k)
    have hl' : Q ω l = μl + Δl ω := eq_add_of_sub_eq' (qft_mulVec_sub_mean γ_c hδ_int hδ_mean ω l)
    rw [hk', hl', star_add]; ring
  simp_rw [hsplit]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
    show (fun a ↦ star (Δl a)) = fun a ↦ starRingEnd ℂ (Δl a) from rfl, integral_conj,
    hΔ_int0 l, map_zero, hΔ_int0 k, mul_zero, zero_mul, add_zero, add_zero]
  congr 1
  simpa [qft_mulVec_sub_mean γ_c hδ_int hδ_mean] using
    integral_qft_mulVec_cov α β γ_c hδ_int hδ_mean hδ_mem hδ_ortho hδ_var k l

private lemma finProdFinEquiv_eq_zero_iff (a : Fin α) (b : Fin β) :
    finProdFinEquiv (a, b) = 0 ↔ a = 0 ∧ b = 0 := by
  have h0 : finProdFinEquiv ((0 : Fin α), (0 : Fin β)) = 0 := by ext; simp
  exact ⟨fun h ↦ Prod.ext_iff.mp (finProdFinEquiv.injective (h.trans h0.symm)),
    by rintro ⟨rfl, rfl⟩; exact h0⟩

/-- General expected entries of `ρ_QFT = reducedDensityMatrix (bipartiteMulSplit α β (Q ω))`. -/
theorem integral_reducedDensityMatrix_qft_apply {σQFT : ℝ} (hδ_int : ∀ j, Integrable (δ j) P)
    (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0) (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) (a₁ a₂ : Fin α) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) a₁ a₂ ∂P =
      if a₁ = 0 ∧ a₂ = 0 then (((α : ℝ) * (β : ℝ) * ‖γ_c‖ ^ 2 + (β : ℝ) * σQFT ^ 2 : ℝ) : ℂ)
      else if a₁ = a₂ then (((β : ℝ) * σQFT ^ 2 : ℝ) : ℂ)
      else 0 := by
  intro Q
  have hint_prod : ∀ b ∈ Finset.univ, Integrable
      (fun ω ↦ Q ω (finProdFinEquiv (a₁, b)) * star (Q ω (finProdFinEquiv (a₂, b)))) P :=
    fun b _ ↦ (memLp_qft_mulVec_entry γ_c hδ_mem _).integrable_mul
      (memLp_qft_mulVec_entry γ_c hδ_mem _).star
  simp only [reducedDensityMatrix_apply, bipartiteMulSplit_apply]
  rw [integral_finsetSum Finset.univ hint_prod]
  dsimp only [Q]
  simp_rw [integral_qft_entry_mul_star α β γ_c hδ_int hδ_mean hδ_mem hδ_ortho hδ_var]
  have hmean_entry (a : Fin α) (b : Fin β) :
      ∫ ω, (qftUnitary (α * β) *ᵥ fun j ↦ γ_c + δ j ω) (finProdFinEquiv (a, b)) ∂P =
        if a = 0 ∧ b = 0 then ((Real.sqrt ((α : ℝ) * β) : ℝ) : ℂ) * γ_c else 0 := by
    by_cases hab : finProdFinEquiv (a, b) = 0
    · rw [hab, integral_qft_mulVec_zero α β γ_c hδ_int hδ_mean,
        ite_eq_left_iff.mpr fun h ↦ absurd ((finProdFinEquiv_eq_zero_iff α β a b).mp hab) h]
    · rw [integral_qft_mulVec_ne_zero α β γ_c hδ_int hδ_mean hab,
        ite_eq_right_iff.mpr fun h ↦ absurd ((finProdFinEquiv_eq_zero_iff α β a b).mpr h) hab]
  have heq_iff (b : Fin β) : finProdFinEquiv (a₁, b) = finProdFinEquiv (a₂, b) ↔ a₁ = a₂ :=
    ⟨fun h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1, by rintro rfl; rfl⟩
  simp_rw [hmean_entry, heq_iff]
  by_cases hdiag : a₁ = a₂
  · subst hdiag
    by_cases ha0 : a₁ = 0
    · subst ha0
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_eq_single (0 : Fin β)]
      · simp only [↓reduceIte]
        rw [star_mul', RCLike.star_def, Complex.conj_ofReal, mul_mul_mul_comm,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; ring
      · intro b _ hb; simp [hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    · simp [ha0, Finset.sum_const, nsmul_eq_mul]
  · have hnot0 : ¬(a₁ = 0 ∧ a₂ = 0) := fun h ↦ hdiag (h.1.trans h.2.symm)
    simp only [hnot0, ↓reduceIte, hdiag, add_zero]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : b = 0 <;> simp [hb]
    by_cases ha1 : a₁ = 0
    · simp [ha1, show a₂ ≠ 0 from fun ha2 ↦ hdiag (ha1.trans ha2.symm)]
    · simp [ha1]

/-- Expected `(0, 0)` diagonal entry of `ρ_QFT`: `(ρ_QFT)_{0,0} = lam₀ + (1 - lam₀) / α`
(equals `lam₀ + β * σQFT ^ 2`, ensuring `𝔼[Tr(ρ_QFT)] = 1`). -/
theorem integral_reducedDensityMatrix_qft_eq_zero_zero {σQFT lam₀ : ℝ}
    (hγ_norm : ‖γ_c‖ ^ 2 = lam₀ / ((α : ℝ) * β))
    (hσ_var : σQFT ^ 2 = (1 - lam₀) / ((α : ℝ) * β))
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0)
    (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) 0 0 ∂P =
      ((lam₀ + (1 - lam₀) / (α : ℝ) : ℝ) : ℂ) := by
  intro Q
  have h := integral_reducedDensityMatrix_qft_apply α β γ_c hδ_int hδ_mean hδ_mem hδ_ortho hδ_var
    0 0
  rw [ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨rfl, rfl⟩ h0] at h
  rw [h, hγ_norm, hσ_var]
  have hα0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne α)
  have hβ0 : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne β)
  congr 1; field_simp [hα0, hβ0]

/-- Expected `(a, a)` diagonal entry (`a ≠ 0`) of `ρ_QFT`: `(ρ_QFT)_{a,a} = (1 - lam₀) / α`. -/
theorem integral_reducedDensityMatrix_qft_eq_diag_ne_zero {σQFT lam₀ : ℝ}
    (hσ_var : σQFT ^ 2 = (1 - lam₀) / ((α : ℝ) * β))
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0)
    (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) {a : Fin α} (ha : a ≠ 0) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) a a ∂P =
      (((1 - lam₀) / (α : ℝ) : ℝ) : ℂ) := by
  intro Q
  have h := integral_reducedDensityMatrix_qft_apply α β γ_c hδ_int hδ_mean hδ_mem hδ_ortho hδ_var
    a a
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0.1 ha,
    ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h
  rw [h, hσ_var]
  have hα0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne α)
  have hβ0 : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne β)
  congr 1; field_simp [hα0, hβ0]

/-- Expected off-diagonal entry (`a₁ ≠ a₂`) of `ρ_QFT` vanishes: `(ρ_QFT)_{a₁,a₂} = 0`. -/
theorem integral_reducedDensityMatrix_qft_eq_offDiag {σQFT : ℝ}
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0)
    (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) {a₁ a₂ : Fin α} (ha : a₁ ≠ a₂) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) a₁ a₂ ∂P = 0 := by
  intro Q
  have h := integral_reducedDensityMatrix_qft_apply α β γ_c hδ_int hδ_mean hδ_mem hδ_ortho hδ_var
    a₁ a₂
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (h0.1.trans h0.2.symm) ha,
    ite_eq_right_iff.mpr fun h ↦ absurd h ha] at h
  exact h

/-- Expected trace of `ρ_QFT` equals `1` under `‖γ_c‖² = lam₀ / (α β)` and
`σQFT² = (1 - lam₀) / (α β)`. -/
theorem integral_trace_reducedDensityMatrix_qft_eq_one {σQFT lam₀ : ℝ}
    (hγ_norm : ‖γ_c‖ ^ 2 = lam₀ / ((α : ℝ) * β))
    (hσ_var : σQFT ^ 2 = (1 - lam₀) / ((α : ℝ) * β))
    (hδ_int : ∀ j, Integrable (δ j) P) (hδ_mean : ∀ j, ∫ ω, δ j ω ∂P = 0)
    (hδ_mem : ∀ j, MemLp (δ j) 2 P)
    (hδ_ortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0))
    (hδ_var : ∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) :
    let Q := fun ω ↦ qftUnitary (α * β) *ᵥ (fun j ↦ γ_c + δ j ω)
    ∫ ω, (reducedDensityMatrix (bipartiteMulSplit α β (Q ω))).trace ∂P = 1 := by
  intro Q
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_reducedDensityMatrix_qft_entry α β γ_c hδ_mem a a,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin α)),
    integral_reducedDensityMatrix_qft_eq_zero_zero α β γ_c hγ_norm hσ_var hδ_int hδ_mean hδ_mem
      hδ_ortho hδ_var]
  have hrest : ∑ a ∈ Finset.univ.erase (0 : Fin α),
      ∫ ω, reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) a a ∂P =
      (((α : ℝ) - 1) * ((1 - lam₀) / (α : ℝ)) : ℝ) := by
    have hterm (a : Fin α) (ha : a ∈ Finset.univ.erase (0 : Fin α)) :
        ∫ ω, reducedDensityMatrix (bipartiteMulSplit α β (Q ω)) a a ∂P =
          (((1 - lam₀) / (α : ℝ) : ℝ) : ℂ) :=
      integral_reducedDensityMatrix_qft_eq_diag_ne_zero α β γ_c hσ_var hδ_int hδ_mean hδ_mem
        hδ_ortho hδ_var (Finset.ne_of_mem_erase ha)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos α), Nat.cast_one]
    push_cast; ring
  rw [hrest, ← Complex.ofReal_add]
  have hα0 : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne α)
  exact_mod_cast (by field_simp [hα0]; ring :
    lam₀ + (1 - lam₀) / (α : ℝ) + ((α : ℝ) - 1) * ((1 - lam₀) / (α : ℝ)) = 1)

end QFTMoments

/-- Deterministic diagonal bound for Hermitian matrices:
`(ρ a a).re ≤ dominantEigenvalue ρ hρ`. -/
theorem re_apply_le_dominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (a : α) :
    (ρ a a).re ≤ dominantEigenvalue ρ hρ := by
  let U : Matrix α α ℂ := (hρ.eigenvectorUnitary : Matrix α α ℂ)
  have hunit : U * Uᴴ = 1 := (Unitary.mem_iff.mp hρ.eigenvectorUnitary.prop).2
  have hsumU : ∑ k : α, ‖U a k‖ ^ 2 = 1 := by
    have haa := congr_arg Complex.re (congr_fun (congr_fun hunit a) a)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at haa
    simpa only [Matrix.conjTranspose_apply, Complex.re_sum, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] using haa
  have hre_aa : (ρ a a).re = ∑ k : α, hρ.eigenvalues k * ‖U a k‖ ^ 2 := by
    rw [hρ.apply_eq_sum_eigenvalues a a, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((hρ.eigenvalues k : ℂ) * U a k * star (U a k)).re = hρ.eigenvalues k * ‖U a k‖ ^ 2
    rw [mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_aa]
  calc ∑ k : α, hρ.eigenvalues k * ‖U a k‖ ^ 2
      ≤ ∑ k : α, dominantEigenvalue ρ hρ * ‖U a k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (eigenvalues_le_dominantEigenvalue hρ k) (sq_nonneg _)
    _ = dominantEigenvalue ρ hρ * ∑ k : α, ‖U a k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = dominantEigenvalue ρ hρ := by rw [hsumU, mul_one]

/-- Deterministic lower bound on `dominantEigenvalue` from any diagonal entry of a reduced density
matrix: `((reducedDensityMatrix φ) a a).re ≤ dominantEigenvalue (reducedDensityMatrix φ) _`. -/
theorem re_reducedDensityMatrix_diag_le_dominantEigenvalue {α β : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [Fintype β] (φ : α × β → ℂ) (a : α) :
    ((reducedDensityMatrix φ) a a).re ≤
      dominantEigenvalue (reducedDensityMatrix φ) (isHermitian_reducedDensityMatrix φ) :=
  re_apply_le_dominantEigenvalue (isHermitian_reducedDensityMatrix φ) a

/-- Concrete non-vacuity witness for the QFT momentum-space perturbation assumptions (`α = 2`,
`β = 2`, `lam₀ = 1 / 2`) using nonzero-frequency rows of `qftUnitary 5`. -/
theorem exists_qft_perturbation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (γ_c : ℂ) (σQFT : ℝ) (δ : Fin (2 * 2) → Ω → ℂ),
      ‖γ_c‖ ^ 2 = (1 / 2 : ℝ) / ((2 : ℝ) * 2) ∧
      σQFT ^ 2 = (1 - (1 / 2 : ℝ)) / ((2 : ℝ) * 2) ∧
      (∀ j, Integrable (δ j) P) ∧
      (∀ j, ∫ ω, δ j ω ∂P = 0) ∧
      (∀ j, MemLp (δ j) 2 P) ∧
      Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0) ∧
      (∀ j, ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2) := by
  let Ω := Fin 5
  let P : Measure Ω := ((5 : ℝ≥0∞)⁻¹) • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let σQFT : ℝ := Real.sqrt ((1 / 2 : ℝ) / 4)
  let γ_c : ℂ := ((σQFT : ℝ) : ℂ)
  let δ : Fin 4 → Ω → ℂ := fun j ω ↦ ((Real.sqrt 5 * σQFT : ℝ) : ℂ) * qftUnitary 5 j.succ ω
  have hσ_sq : σQFT ^ 2 = (1 - (1 / 2 : ℝ)) / ((2 : ℝ) * 2) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hγ_sq : ‖γ_c‖ ^ 2 = (1 / 2 : ℝ) / ((2 : ℝ) * 2) := by
    simp only [γ_c, Complex.norm_real, Real.norm_eq_abs, sq_abs, hσ_sq]; norm_num
  have hint_eq (f : Ω → ℂ) : ∫ ω, f ω ∂P = (5 : ℂ)⁻¹ * ∑ ω : Ω, f ω := by
    rw [integral_smul_measure, integral_fintype Integrable.of_finite]
    simp [Complex.real_smul]
  have hmean (j : Fin 4) : ∫ ω, δ j ω ∂P = 0 := by
    rw [hint_eq]; dsimp only [δ]
    rw [← Finset.mul_sum, sum_qftUnitary_row_ne_zero (Fin.succ_ne_zero j), mul_zero, mul_zero]
  have hortho : Pairwise (fun j₁ j₂ ↦ ∫ ω, δ j₁ ω * star (δ j₂ ω) ∂P = 0) := by
    intro j₁ j₂ hne
    rw [hint_eq]
    have hunit := congr_fun (congr_fun (qftUnitary_mul_conjTranspose (by norm_num : 0 < 5))
      j₁.succ) j₂.succ
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.succ_injective _ |>.ne hne)] at hunit
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hunit
    have hterm (ω : Ω) : δ j₁ ω * star (δ j₂ ω) = ((Real.sqrt 5 * σQFT : ℝ) : ℂ) ^ 2 *
        (qftUnitary 5 j₁.succ ω * starRingEnd ℂ (qftUnitary 5 j₂.succ ω)) := by
      dsimp only [δ]; rw [star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hunit, mul_zero, mul_zero]
  have hvar (j : Fin 4) : ∫ ω, ‖δ j ω‖ ^ 2 ∂P = σQFT ^ 2 := by
    have hpt (ω : Ω) : ‖δ j ω‖ ^ 2 = σQFT ^ 2 := by
      dsimp only [δ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        qftUnitary_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
      have hre : (-2 * ↑Real.pi * Complex.I * ((j.succ : ℕ) : ℂ) * ((ω : ℕ) : ℂ) /
          ((5 : ℕ) : ℂ)).re = 0 := by simp [Complex.mul_re]
      have h5 : Real.sqrt 5 * ((5 : ℕ) : ℝ)⁻¹.sqrt = 1 := by
        rw [Nat.cast_ofNat, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
      rw [hre, Real.exp_zero, mul_one, mul_right_comm, h5, one_mul]
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  exact ⟨Ω, inferInstance, P, hP_prob, γ_c, σQFT, δ, hγ_sq, hσ_sq,
    fun _ ↦ Integrable.of_finite, hmean, fun _ ↦ MemLp.of_discrete, hortho, hvar⟩

end QFTMomentumSpace

end Papers.arxiv_2303_13587
