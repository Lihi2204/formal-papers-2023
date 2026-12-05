module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.WeightedSpaces
public import PaperLib.Analysis.Matrix.HadamardProduct
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Diffusion Covariance Operators, Factorization, and Monte Carlo Randomization

Discrete diffusion covariance operators, symmetric factorization, diagonal normalization, Matérn
diffusivity coefficients, randomization and Monte Carlo estimators, two-level MLMC negativity
counterexample, iterative linear solves, and a 4-cell periodic 1D discrete Laplacian witness for
Briant et al. (2025), *A filtered multilevel Monte Carlo method for estimating the expectation of
cell-centered discretized random fields* (`arXiv:2311.06069`).

## Main declarations

- `diffusionCovarianceOp`, `diffusionSquareRootFactor`, `diagNormalize`, `normalizedCovarianceMat`,
  `maternDiffusivityCoeff`, `weightedVecInner_mulVec_iff`, `diffusionCovarianceOp_two_mul_eq`,
  `posDef_diffusionCovarianceOp_two_mul`, `posDef_diffusionCovarianceOp_of_mul_one_sub_posDef`,
  `diag_diagNormalize_mul_eq_one`, `diag_normalizedCovarianceMat_eq`,
  `posDef_normalizedCovarianceMat`, `diffusionCovarianceOp_diag_eq_basis_recovery`.
- `vecHadamard`, `replicateCol_vecHadamard_eq_hadamard`, `integral_vecHadamard_mulVec_eq_diag`,
  `secondMomentMatrix_mulVec_eq`, `cov_mulVec_factor_eq`,
  `randomization_variance_eq_diffusionDiag`, `mcDiffusionEstimator`,
  `mcDiffusionEstimator_nonneg`, `integral_mcDiffusionEstimator_eq_diag`,
  `mlmc_two_level_negative_counterexample`.
- `diffusionSolveIter`, `diffusionSolveIter_step_equations`, `diffusionSolveIter_eq_mulVec`,
  `eq_diffusionSquareRootFactor_mulVec_of_solve`, `periodicLaplacian1D`,
  `isSymm_periodicLaplacian1D`, `periodicLaplacian1D_four_diffusion_witness`.

## Source correspondence

- `body-final.tex`:
  `\label{eq:diffusion_op}`, lines 951–1020 (`diffusionCovarianceOp`, `maternDiffusivityCoeff`,
  `diagNormalize`, `normalizedCovarianceMat`, `vecHadamard`, `cov_mulVec_factor_eq`,
  `mcDiffusionEstimator`, `mlmc_two_level_negative_counterexample`, `diffusionSolveIter`);
  `\label{sec:1d_illustration}` (`periodicLaplacian1D`,
  `periodicLaplacian1D_four_diffusion_witness`).
- `appendices.tex`:
  `mul_one_sub_eq_transpose_mul`, `mul_one_sub_pow_eq_transpose_pow_mul`,
  `diffusionSquareRootFactor_eq_inv_mul`, `diffusionSquareRootFactor_eq_inv_mul_inv_transpose`,
  `diffusionCovarianceOp_two_mul_eq`, `posDef_diffusionCovarianceOp_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators ENNReal NNReal ProbabilityTheory
open Matrix MeasureTheory Finset

namespace Papers.arxiv_2311_06069

noncomputable section

private def uniformFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (uniformFinMeasure α) := ⟨by
  rw [uniformFinMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

private lemma integral_uniformFinMeasure {α E : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : α → E) :
    ∫ x, g x ∂(uniformFinMeasure α) = (Fintype.card α : ℝ)⁻¹ • ∑ x : α, g x := by
  have : IsProbabilityMeasure (uniformFinMeasure α) := isProbabilityMeasure_uniformFinMeasure α
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [measureReal_def, uniformFinMeasure, smul_apply, Measure.count_singleton, smul_eq_mul,
      mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma uniformFinMeasure_singleton_pos {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) : 0 < uniformFinMeasure α {x} := by
  rw [uniformFinMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.inv_pos]
  exact ENNReal.natCast_ne_top _

/-! ### Section 1: Diffusion Covariance Operator, Factorization, and Normalization -/

section DiffusionCovariance
variable {n : ℕ}

/-- Discrete diffusion covariance
$\mathbf{L} = ((\mathbf{I}-\mathbf{\Delta})^m)^{-1}\mathbf{W}^{-1}$. -/
def diffusionCovarianceOp (W Δ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := ((1 - Δ) ^ m)⁻¹ * W⁻¹
/-- Definitional expansion of `diffusionCovarianceOp`. -/
theorem diffusionCovarianceOp_def (W Δ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    diffusionCovarianceOp W Δ m = ((1 - Δ) ^ m)⁻¹ * W⁻¹ := rfl
/-- Entrywise evaluation of `diffusionCovarianceOp`. -/
@[simp, grind =] theorem diffusionCovarianceOp_apply (W Δ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (i j : Fin n) : diffusionCovarianceOp W Δ m i j = (((1 - Δ) ^ m)⁻¹ * W⁻¹) i j := rfl

/-- Square-root-like factor $\mathbf{A} = ((\mathbf{I}-\mathbf{\Delta})^q)^{-1}\mathbf{W}^{-1}$. -/
def diffusionSquareRootFactor (W Δ : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := ((1 - Δ) ^ q)⁻¹ * W⁻¹
/-- Definitional expansion of `diffusionSquareRootFactor`. -/
theorem diffusionSquareRootFactor_def (W Δ : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) :
    diffusionSquareRootFactor W Δ q = ((1 - Δ) ^ q)⁻¹ * W⁻¹ := rfl
/-- Entrywise evaluation of `diffusionSquareRootFactor`. -/
@[simp, grind =] theorem diffusionSquareRootFactor_apply (W Δ : Matrix (Fin n) (Fin n) ℝ)
    (q : ℕ) (i j : Fin n) :
    diffusionSquareRootFactor W Δ q i j = (((1 - Δ) ^ q)⁻¹ * W⁻¹) i j := rfl

/-- Diagonal normalization $\mathbf{\Gamma} = \mathrm{Diag}(\mathrm{diag}(\mathbf{L})^{-1/2})$. -/
def diagNormalize (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ (Real.sqrt (L k k))⁻¹
/-- Definitional expansion of `diagNormalize`. -/
theorem diagNormalize_def (L : Matrix (Fin n) (Fin n) ℝ) :
    diagNormalize L = Matrix.diagonal fun k ↦ (Real.sqrt (L k k))⁻¹ := rfl
/-- Entrywise evaluation of `diagNormalize`. -/
@[simp, grind =] theorem diagNormalize_apply (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    diagNormalize L i j = if i = j then (Real.sqrt (L i i))⁻¹ else 0 := by
  simp [diagNormalize_def, Matrix.diagonal_apply]

/-- Normalized covariance
$\mathbf{B} = \mathbf{D}\mathbf{\Gamma}\mathbf{L}\mathbf{\Gamma}\mathbf{D}$. -/
def normalizedCovarianceMat (D L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  D * diagNormalize L * L * diagNormalize L * D
/-- Definitional expansion of `normalizedCovarianceMat`. -/
theorem normalizedCovarianceMat_def (D L : Matrix (Fin n) (Fin n) ℝ) :
    normalizedCovarianceMat D L = D * diagNormalize L * L * diagNormalize L * D := rfl
/-- Entrywise evaluation of `normalizedCovarianceMat`. -/
@[simp, grind =] theorem normalizedCovarianceMat_apply (D L : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    normalizedCovarianceMat D L i j = (D * diagNormalize L * L * diagNormalize L * D) i j := rfl

/-- Matérn diffusion-tensor coefficient $K_{ii} = (2m - d - 2)^{-1} D^2$. -/
def maternDiffusivityCoeff (m d : ℕ) (D : ℝ) : ℝ := (2 * (m : ℝ) - (d : ℝ) - 2)⁻¹ * D ^ 2
/-- Definitional expansion of `maternDiffusivityCoeff`. -/
theorem maternDiffusivityCoeff_def (m d : ℕ) (D : ℝ) :
    maternDiffusivityCoeff m d D = (2 * (m : ℝ) - (d : ℝ) - 2)⁻¹ * D ^ 2 := rfl

/-- Strict positivity of `maternDiffusivityCoeff` when $m > d/2 + 1$ and $D \ne 0$. -/
theorem maternDiffusivityCoeff_pos {m d : ℕ} {D : ℝ} (hmd : (d : ℝ) / 2 + 1 < (m : ℝ))
    (hD : D ≠ 0) : 0 < maternDiffusivityCoeff m d D :=
  mul_pos (inv_pos.mpr (by linarith)) (sq_pos_of_ne_zero hD)

/-- Nonnegativity of `maternDiffusivityCoeff` when $m > d/2 + 1$. -/
theorem maternDiffusivityCoeff_nonneg {m d : ℕ} (D : ℝ) (hmd : (d : ℝ) / 2 + 1 < (m : ℝ)) :
    0 ≤ maternDiffusivityCoeff m d D :=
  mul_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg D)

/-- Self-adjointness of $\mathbf{\Delta}$ wrt `weightedVecInner W` is equivalent to
$\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top\mathbf{W}$. -/
theorem weightedVecInner_mulVec_iff {W Δ : Matrix (Fin n) (Fin n) ℝ} :
    (∀ u v : Fin n → ℝ, weightedVecInner W (Δ *ᵥ u) v = weightedVecInner W u (Δ *ᵥ v)) ↔
      W * Δ = Δᵀ * W := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h u v ↦ ?_⟩
  · have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [weightedVecInner_apply, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite,
      ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply] at hij ⊢
    rw [← hij]
  · rw [weightedVecInner_apply, weightedVecInner_apply, ← Matrix.vecMul_transpose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec]

/-- $\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top \mathbf{W}$ implies
$\mathbf{W}(\mathbf{I}-\mathbf{\Delta}) = (\mathbf{I}-\mathbf{\Delta})^\top \mathbf{W}$. -/
theorem mul_one_sub_eq_transpose_mul {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hWΔ : W * Δ = Δᵀ * W) : W * (1 - Δ) = (1 - Δ)ᵀ * W := by
  rw [mul_sub, mul_one, transpose_sub, transpose_one, sub_mul, one_mul, hWΔ]

/-- Self-adjointness wrt $\mathbf{W}$ propagates to $(\mathbf{I}-\mathbf{\Delta})^q$. -/
theorem mul_one_sub_pow_eq_transpose_pow_mul {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hWΔ : W * Δ = Δᵀ * W) (q : ℕ) : W * (1 - Δ) ^ q = ((1 - Δ) ^ q)ᵀ * W := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc W * (1 - Δ) ^ (q + 1) = (W * (1 - Δ)) * (1 - Δ) ^ q := by rw [pow_succ', Matrix.mul_assoc]
      _ = ((1 - Δ) ^ (q + 1))ᵀ * W := by
          rw [mul_one_sub_eq_transpose_mul hWΔ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
            ← transpose_mul, pow_succ]

/-- Alternative inverse expression
$\mathbf{A} = (\mathbf{W}(\mathbf{I}-\mathbf{\Delta})^q)^{-1}$. -/
theorem diffusionSquareRootFactor_eq_inv_mul (W Δ : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) :
    diffusionSquareRootFactor W Δ q = (W * (1 - Δ) ^ q)⁻¹ := by
  rw [diffusionSquareRootFactor_def, Matrix.mul_inv_rev]

/-- Under $\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top\mathbf{W}$,
$\mathbf{A} = \mathbf{W}^{-1}(((\mathbf{I}-\mathbf{\Delta})^q)^\top)^{-1} =
\mathbf{W}^{-1}(((\mathbf{I}-\mathbf{\Delta})^q)^{-1})^\top$. -/
theorem diffusionSquareRootFactor_eq_inv_mul_inv_transpose {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hWΔ : W * Δ = Δᵀ * W) (q : ℕ) :
    diffusionSquareRootFactor W Δ q = W⁻¹ * (((1 - Δ) ^ q)ᵀ)⁻¹ ∧
      diffusionSquareRootFactor W Δ q = W⁻¹ * (((1 - Δ) ^ q)⁻¹)ᵀ := by
  have h1 : diffusionSquareRootFactor W Δ q = W⁻¹ * (((1 - Δ) ^ q)ᵀ)⁻¹ := by
    rw [diffusionSquareRootFactor_eq_inv_mul, mul_one_sub_pow_eq_transpose_pow_mul hWΔ,
      Matrix.mul_inv_rev]
  exact ⟨h1, by rwa [Matrix.transpose_nonsing_inv]⟩

/-- Symmetry of $\mathbf{L}$ for all orders $m$ under symmetric $\mathbf{W}$ and
$\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top\mathbf{W}$. -/
theorem isSymm_diffusionCovarianceOp {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : W.IsSymm) (hWΔ : W * Δ = Δᵀ * W) (m : ℕ) :
    (diffusionCovarianceOp W Δ m).IsSymm := by
  rw [diffusionCovarianceOp_def, ← Matrix.mul_inv_rev, mul_one_sub_pow_eq_transpose_pow_mul hWΔ]
  change ((((1 - Δ) ^ m)ᵀ * W)⁻¹)ᵀ = (((1 - Δ) ^ m)ᵀ * W)⁻¹
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    hW_symm.eq, ← mul_one_sub_pow_eq_transpose_pow_mul hWΔ]

/-- Symmetric factorization $\mathbf{L} = \mathbf{A}\mathbf{W}\mathbf{A}^\top$ for $m = 2q$. -/
theorem diffusionCovarianceOp_two_mul_eq {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW_symm : W.IsSymm) (hW_unit : IsUnit W) (hWΔ : W * Δ = Δᵀ * W) (q : ℕ) :
    diffusionCovarianceOp W Δ (2 * q) =
      diffusionSquareRootFactor W Δ q * W * (diffusionSquareRootFactor W Δ q)ᵀ := by
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
  rw [show diffusionCovarianceOp W Δ (2 * q) = ((1 - Δ) ^ q)⁻¹ * diffusionSquareRootFactor W Δ q by
      rw [diffusionCovarianceOp_def, diffusionSquareRootFactor_def, two_mul, pow_add,
        Matrix.mul_inv_rev, Matrix.mul_assoc]]
  conv_lhs => rw [(diffusionSquareRootFactor_eq_inv_mul_inv_transpose hWΔ q).2]
  rw [show (diffusionSquareRootFactor W Δ q)ᵀ = W⁻¹ * (((1 - Δ) ^ q)⁻¹)ᵀ by
      rw [diffusionSquareRootFactor_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        hW_symm.eq], diffusionSquareRootFactor_def,
    show ((1 - Δ) ^ q)⁻¹ * (W⁻¹ * (((1 - Δ) ^ q)⁻¹)ᵀ) =
      ((1 - Δ) ^ q)⁻¹ * ((W⁻¹ * W) * (W⁻¹ * (((1 - Δ) ^ q)⁻¹)ᵀ)) by
        rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]

/-- Under $\mathbf{W} > 0$, $\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top\mathbf{W}$, and
invertible $\mathbf{I}-\mathbf{\Delta}$, $\mathbf{L}$ for $m = 2q$ is positive definite. -/
theorem posDef_diffusionCovarianceOp_two_mul {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hIΔ : IsUnit (1 - Δ)) (hWΔ : W * Δ = Δᵀ * W) (q : ℕ) :
    (diffusionCovarianceOp W Δ (2 * q)).PosDef ∧
      ∀ k : Fin n, 0 < diffusionCovarianceOp W Δ (2 * q) k k := by
  have hA_unit : IsUnit (diffusionSquareRootFactor W Δ q) := by
    rw [diffusionSquareRootFactor_def]
    exact (Matrix.isUnit_nonsing_inv_iff.mpr (hIΔ.pow q)).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit)
  have hpd : (diffusionCovarianceOp W Δ (2 * q)).PosDef := by
    rw [diffusionCovarianceOp_two_mul_eq hW.isHermitian.isSymm hW.isUnit hWΔ q]
    simpa [star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := W) hA_unit).mpr hW
  exact ⟨hpd, fun k ↦ hpd.diag_pos⟩

/-- When $\mathbf{W} > 0$ and $\mathbf{W}(\mathbf{I}-\mathbf{\Delta}) > 0$,
$\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top\mathbf{W}$, $\mathbf{I}-\mathbf{\Delta}$ is
invertible, $\mathbf{L} = \mathbf{A}\mathbf{W}\mathbf{A}^\top$, and $\mathbf{L} > 0$. -/
theorem posDef_diffusionCovarianceOp_of_mul_one_sub_posDef {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hWΔ_pd : (W * (1 - Δ)).PosDef) (q : ℕ) :
    W * Δ = Δᵀ * W ∧ IsUnit (1 - Δ) ∧
      diffusionCovarianceOp W Δ (2 * q) =
        diffusionSquareRootFactor W Δ q * W * (diffusionSquareRootFactor W Δ q)ᵀ ∧
      (diffusionCovarianceOp W Δ (2 * q)).PosDef ∧
      ∀ k : Fin n, 0 < diffusionCovarianceOp W Δ (2 * q) k k := by
  have hW_symm := hW.isHermitian.isSymm
  have hWΔ : W * Δ = Δᵀ * W := by
    have h1 : W * (1 - Δ) = (1 - Δ)ᵀ * W := by
      calc W * (1 - Δ) = (W * (1 - Δ))ᵀ := hWΔ_pd.isHermitian.isSymm.eq.symm
        _ = (1 - Δ)ᵀ * W := by rw [Matrix.transpose_mul, hW_symm.eq]
    rw [mul_sub, mul_one, transpose_sub, transpose_one, sub_mul, one_mul] at h1
    exact sub_right_inj.mp h1
  have hIΔ : IsUnit (1 - Δ) := by
    obtain ⟨u, hu⟩ := hW.isUnit; obtain ⟨v, hv⟩ := hWΔ_pd.isUnit
    exact ⟨u⁻¹ * v, by rw [Units.val_mul, hv, ← hu, ← Matrix.mul_assoc, Units.inv_mul, one_mul]⟩
  have hpd := posDef_diffusionCovarianceOp_two_mul hW hIΔ hWΔ q
  exact ⟨hWΔ, hIΔ, diffusionCovarianceOp_two_mul_eq hW_symm hW.isUnit hWΔ q, hpd.1, hpd.2⟩

/-- Diagonal variance normalization yields unit diagonal when $L_{kk} > 0$ for all $k$. -/
theorem diag_diagNormalize_mul_eq_one {L : Matrix (Fin n) (Fin n) ℝ} (hL : ∀ k : Fin n, 0 < L k k) :
    (diagNormalize L * L * diagNormalize L).diag = 1 ∧
      Matrix.diagonal (diagNormalize L * L * diagNormalize L).diag = 1 := by
  have hdiag : (diagNormalize L * L * diagNormalize L).diag = 1 := by
    ext k; simp only [Matrix.diag_apply, diagNormalize_def, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.one_apply]
    calc (Real.sqrt (L k k))⁻¹ * L k k * (Real.sqrt (L k k))⁻¹
        = L k k / (Real.sqrt (L k k) * Real.sqrt (L k k)) := by ring
      _ = 1 := by rw [Real.mul_self_sqrt (hL k).le, div_self (hL k).ne']
  exact ⟨hdiag, by rw [hdiag]; exact Matrix.diagonal_one⟩

/-- For diagonal $\mathbf{D}$ and $L_{kk} > 0$,
$\mathrm{diag}(\mathbf{D}\mathbf{\Gamma}\mathbf{L}\mathbf{\Gamma}\mathbf{D}) =
\mathrm{diag}(\mathbf{D}^2)$. -/
theorem diag_normalizedCovarianceMat_eq {D L : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsDiag) (hL : ∀ k : Fin n, 0 < L k k) :
    (normalizedCovarianceMat D L).diag = (D * D).diag ∧
      Matrix.diagonal (normalizedCovarianceMat D L).diag = D * D := by
  have hΓ := (diag_diagNormalize_mul_eq_one hL).1
  have hD_eq : D = Matrix.diagonal D.diag := hD.diagonal_diag.symm
  have hdiag : (normalizedCovarianceMat D L).diag = (D * D).diag := by
    ext k; simp only [normalizedCovarianceMat_def, Matrix.diag_apply]
    have h1 : (diagNormalize L * L * diagNormalize L) k k = 1 := by
      simpa [Matrix.diag_apply] using congrFun hΓ k
    have hDD : (D * D) k k = D.diag k * D.diag k := by
      nth_rw 1 [hD_eq]; nth_rw 2 [hD_eq]; simp
    calc (D * diagNormalize L * L * diagNormalize L * D) k k
        = (Matrix.diagonal D.diag * (diagNormalize L * L * diagNormalize L) *
            Matrix.diagonal D.diag) k k := by
          simp only [Matrix.mul_assoc]; nth_rw 1 [hD_eq]; nth_rw 2 [hD_eq]
      _ = (D * D) k k := by simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h1, hDD]
  refine ⟨hdiag, ?_⟩; rw [hdiag, hD_eq, Matrix.diagonal_mul_diagonal]
  exact (Matrix.isDiag_diagonal _).diagonal_diag

/-- For $\mathbf{L} > 0$ and invertible diagonal $\mathbf{D}$, $\mathbf{B}$ is positive definite. -/
theorem posDef_normalizedCovarianceMat {D L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosDef) (hD : D.IsDiag) (hD_nz : ∀ k : Fin n, D k k ≠ 0) :
    (normalizedCovarianceMat D L).PosDef := by
  have hΓ_unit : IsUnit (diagNormalize L) := by
    rw [diagNormalize_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      inv_ne_zero (Real.sqrt_pos.mpr hL.diag_pos).ne')
  have hD_unit : IsUnit D := by
    rw [← hD.diagonal_diag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hD_nz k)
  rw [normalizedCovarianceMat_def, show D * diagNormalize L * L * diagNormalize L * D =
    (D * diagNormalize L) * L * star (D * diagNormalize L) by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        diagNormalize_def, Matrix.diagonal_transpose, hD.isSymm.eq]; simp only [Matrix.mul_assoc]]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (hD_unit.mul hΓ_unit)).mpr hL

/-- Exact basis diagonal recovery: $(\mathbf{L}\mathbf{e}_k)_k = \mathbf{e}_k^\top \mathbf{L}
\mathbf{e}_k = L_{kk}$ for $\mathbf{L} = \mathrm{diffusionCovarianceOp}\ \mathbf{W}\
\mathbf{\Delta}\ m$. -/
theorem diffusionCovarianceOp_diag_eq_basis_recovery (W Δ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (k : Fin n) :
    let L := diffusionCovarianceOp W Δ m
    (L *ᵥ Pi.single k 1) k = L k k ∧ Pi.single k 1 ⬝ᵥ (L *ᵥ Pi.single k 1) = L k k := by
  simp [Matrix.mulVec_single, Matrix.col_apply]

end DiffusionCovariance

/-! ### Section 2: Randomization, MC, MLMC Negativity, and Iterative Solves -/

section RandomizationAndMC

/-- Elementwise (Hadamard / Schur) product of two vectors in $\mathbb{R}^n$. -/
def vecHadamard {n : ℕ} (u v : Fin n → ℝ) : Fin n → ℝ := fun k ↦ u k * v k
/-- Definitional expansion of `vecHadamard`. -/
theorem vecHadamard_def {n : ℕ} (u v : Fin n → ℝ) : vecHadamard u v = fun k ↦ u k * v k := rfl
/-- Entrywise evaluation of `vecHadamard`. -/
@[simp, grind =] theorem vecHadamard_apply {n : ℕ} (u v : Fin n → ℝ) (k : Fin n) :
    vecHadamard u v k = u k * v k := rfl

/-- Compatibility between `vecHadamard` and `Matrix.hadamard` (`⊙`) on single-column matrices. -/
theorem replicateCol_vecHadamard_eq_hadamard {n : ℕ} (u v : Fin n → ℝ) :
    Matrix.replicateCol (Fin 1) (vecHadamard u v) =
      Matrix.replicateCol (Fin 1) u ⊙ Matrix.replicateCol (Fin 1) v := by ext i j; simp

private lemma integral_pi_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {f : Ω → Fin n → ℝ} (hf : ∀ k : Fin n, Integrable (fun ω ↦ f ω k) μ) (k : Fin n) :
    (∫ ω, f ω ∂μ) k = ∫ ω, f ω k ∂μ := by
  rw [show f = fun ω ↦ ∑ j : Fin n, f ω j • Pi.single j (1 : ℝ) from by
    ext ω i; simp [Finset.sum_apply, Pi.single_apply],
    integral_finsetSum _ fun j _ ↦ (hf j).smul_const _]
  simp [integral_smul_const, Finset.sum_apply, Pi.single_apply]

/-- Randomization second-moment identity: for $\mathbb{E}[\mathbf{X}\mathbf{X}^\top] = \mathbf{W}$,
$\mathbb{E}[(\mathbf{A}\mathbf{X})_k(\mathbf{A}\mathbf{X})_l] =
(\mathbf{A}\mathbf{W}\mathbf{A}^\top)_{kl}$ and
$\mathbb{E}[\mathbf{A}\mathbf{X}\odot\mathbf{A}\mathbf{X}] =
\mathrm{diag}(\mathbf{A}\mathbf{W}\mathbf{A}^\top)$. -/
theorem integral_vecHadamard_mulVec_eq_diag {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Ω → Fin n → ℝ) (hInt : ∀ i j : Fin n, Integrable (fun ω ↦ X ω i * X ω j) μ)
    (hcov : ∀ i j : Fin n, ∫ ω, X ω i * X ω j ∂μ = W i j) :
    (∀ k l : Fin m, Integrable (fun ω ↦ (A *ᵥ X ω) k * (A *ᵥ X ω) l) μ) ∧
      (∀ k l : Fin m, ∫ ω, (A *ᵥ X ω) k * (A *ᵥ X ω) l ∂μ = (A * W * Aᵀ) k l) ∧
      (∀ k : Fin m, ∫ ω, vecHadamard (A *ᵥ X ω) (A *ᵥ X ω) k ∂μ = (A * W * Aᵀ) k k) ∧
      (∫ ω, vecHadamard (A *ᵥ X ω) (A *ᵥ X ω) ∂μ = (A * W * Aᵀ).diag) := by
  have hprod (k l : Fin m) (ω : Ω) : (A *ᵥ X ω) k * (A *ᵥ X ω) l =
      ∑ i : Fin n, ∑ j : Fin n, (A k i * A l j) * (X ω i * X ω j) := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hIntKL (k l : Fin m) : Integrable (fun ω ↦ (A *ᵥ X ω) k * (A *ᵥ X ω) l) μ := by
    simp_rw [hprod k l]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hInt i j).const_mul _
  have hcovKL (k l : Fin m) : ∫ ω, (A *ᵥ X ω) k * (A *ᵥ X ω) l ∂μ = (A * W * Aᵀ) k l := by
    simp_rw [hprod k l]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hInt i j).const_mul _,
      show ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (A k i * A l j) * (X ω i * X ω j) ∂μ =
        ∑ i : Fin n, ∑ j : Fin n, (A k i * A l j) * W i j from
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_finsetSum _ fun j _ ↦ (hInt i j).const_mul _]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hcov i j]]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hIntKL, hcovKL, fun k ↦ hcovKL k k, ?_⟩
  ext k; rw [integral_pi_apply (fun j ↦ by simpa only [vecHadamard_apply] using hIntKL j j) k]
  simpa only [vecHadamard_apply, Matrix.diag_apply] using hcovKL k k

/-- Matrix second-moment formulation of the randomization identity in terms of
`secondMomentMatrix`. -/
theorem secondMomentMatrix_mulVec_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Ω → Fin n → ℝ) (hInt : ∀ i j : Fin n, Integrable (fun ω ↦ X ω i * X ω j) μ)
    (hcov : secondMomentMatrix X μ = W) :
    secondMomentMatrix (fun ω ↦ A *ᵥ X ω) μ = A * W * Aᵀ ∧
      ∫ ω, vecHadamard (A *ᵥ X ω) (A *ᵥ X ω) ∂μ = (A * W * Aᵀ).diag := by
  have hrand := integral_vecHadamard_mulVec_eq_diag A W X hInt
    fun i j ↦ by simpa [secondMomentMatrix_apply] using congrFun (congrFun hcov i) j
  exact ⟨Matrix.ext fun k l ↦ hrand.2.1 k l, hrand.2.2.2⟩

/-- Linear covariance-factor construction: if $\mathbf{V}\mathbf{V}^\top = \mathbf{W}$ and
$\mathbf{Z}$ has zero mean and identity covariance $\mathbf{I}_n$, then $\mathbf{X} =
\mathbf{V}\mathbf{Z}$ is integrable with zero mean and covariance $\mathbf{W}$. -/
theorem cov_mulVec_factor_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (V W : Matrix (Fin n) (Fin n) ℝ) (hW : V * Vᵀ = W) (Z : Ω → Fin n → ℝ)
    (hZ_int : ∀ i : Fin n, Integrable (fun ω ↦ Z ω i) μ)
    (hZ_mean : ∀ i : Fin n, ∫ ω, Z ω i ∂μ = 0)
    (hZZ_int : ∀ i j : Fin n, Integrable (fun ω ↦ Z ω i * Z ω j) μ)
    (hZ_cov : ∀ i j : Fin n, ∫ ω, Z ω i * Z ω j ∂μ = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    let X : Ω → Fin n → ℝ := fun ω ↦ V *ᵥ Z ω
    (∀ i : Fin n, Integrable (fun ω ↦ X ω i) μ) ∧ (∀ i : Fin n, ∫ ω, X ω i ∂μ = 0) ∧
      (∀ i j : Fin n, Integrable (fun ω ↦ X ω i * X ω j) μ) ∧
      (∀ i j : Fin n, ∫ ω, X ω i * X ω j ∂μ = W i j) ∧
      secondMomentMatrix X μ = W ∧ covarianceMatrix X μ = W := by
  intro X
  have hX_int (i : Fin n) : Integrable (fun ω ↦ X ω i) μ := by
    simp only [X, Matrix.mulVec, dotProduct]
    exact integrable_finsetSum _ fun j _ ↦ (hZ_int j).const_mul _
  have hX_mean (i : Fin n) : ∫ ω, X ω i ∂μ = 0 := by
    simp only [X, Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ ↦ (hZ_int j).const_mul _]; simp [integral_const_mul, hZ_mean]
  have hrand := integral_vecHadamard_mulVec_eq_diag V 1 Z hZZ_int hZ_cov
  have hX_cov (i j : Fin n) : ∫ ω, X ω i * X ω j ∂μ = W i j := by
    rw [hrand.2.1 i j, Matrix.mul_one, hW]
  have hX_mean_vec : ∫ ω, X ω ∂μ = 0 := funext fun i ↦ by
    rw [integral_pi_apply hX_int i, hX_mean i, Pi.zero_apply]
  exact ⟨hX_int, hX_mean, hrand.1, hX_cov, Matrix.ext hX_cov, by
    ext i j; simp only [covarianceMatrix_apply, centeredRV_apply, hX_mean_vec, Pi.zero_apply,
      sub_zero]; exact hX_cov i j⟩

/-- Randomization identity with zero-mean variance: under $\mathbf{W} > 0$,
$\mathbf{W}\mathbf{\Delta} = \mathbf{\Delta}^\top\mathbf{W}$, and $\mathbb{E}[\mathbf{X}] =
\mathbf{0}$, $\mathbb{V}[(\mathbf{A}\mathbf{X})_k] =
\mathbb{E}[(\mathbf{A}\mathbf{X}\odot\mathbf{A}\mathbf{X})_k] = \mathbf{L}_{kk}$. -/
theorem randomization_variance_eq_diffusionDiag {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (W Δ : Matrix (Fin n) (Fin n) ℝ) (q : ℕ)
    (hW : W.PosDef) (hWΔ : W * Δ = Δᵀ * W)
    (X : Ω → Fin n → ℝ) (hX_int : ∀ i : Fin n, Integrable (fun ω ↦ X ω i) μ)
    (hX_mean : ∀ i : Fin n, ∫ ω, X ω i ∂μ = 0)
    (hXX_int : ∀ i j : Fin n, Integrable (fun ω ↦ X ω i * X ω j) μ)
    (hcov : ∀ i j : Fin n, ∫ ω, X ω i * X ω j ∂μ = W i j) (k : Fin n) :
    let A := diffusionSquareRootFactor W Δ q
    let L := diffusionCovarianceOp W Δ (2 * q)
    ProbabilityTheory.variance (fun ω ↦ (A *ᵥ X ω) k) μ = L k k ∧
      ∫ ω, vecHadamard (A *ᵥ X ω) (A *ᵥ X ω) k ∂μ = L k k := by
  intro A L
  have hL : L = A * W * Aᵀ := diffusionCovarianceOp_two_mul_eq hW.isHermitian.isSymm hW.isUnit hWΔ q
  have hrand := integral_vecHadamard_mulVec_eq_diag A W X hXX_int hcov
  have hAX_int : Integrable (fun ω ↦ (A *ᵥ X ω) k) μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum _ fun i _ ↦ (hX_int i).const_mul _
  have hAX_mean : ∫ ω, (A *ᵥ X ω) k ∂μ = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ (hX_int i).const_mul _]; simp [integral_const_mul, hX_mean]
  exact ⟨by
      rw [ProbabilityTheory.variance_of_integral_eq_zero hAX_int.aemeasurable hAX_mean]
      simpa [pow_two, hL] using hrand.2.2.1 k,
    hL ▸ hrand.2.2.1 k⟩

/-- Monte Carlo estimator $\hat{\boldsymbol{\theta}} = \frac{1}{M}\sum_{i=1}^M
(\mathbf{A}\mathbf{X}^{(i)}) \odot (\mathbf{A}\mathbf{X}^{(i)})$. -/
def mcDiffusionEstimator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℕ)
    (X : Fin M → Fin n → ℝ) : Fin n → ℝ :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, vecHadamard (A *ᵥ X i) (A *ᵥ X i)
/-- Definitional expansion of `mcDiffusionEstimator`. -/
theorem mcDiffusionEstimator_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℕ)
    (X : Fin M → Fin n → ℝ) :
    mcDiffusionEstimator A M X = (M : ℝ)⁻¹ • ∑ i : Fin M, vecHadamard (A *ᵥ X i) (A *ᵥ X i) := rfl
/-- Entrywise evaluation of `mcDiffusionEstimator`. -/
@[simp, grind =] theorem mcDiffusionEstimator_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : ℕ) (X : Fin M → Fin n → ℝ) (k : Fin n) :
    mcDiffusionEstimator A M X k = (M : ℝ)⁻¹ * ∑ i : Fin M, ((A *ᵥ X i) k) ^ 2 := by
  simp only [mcDiffusionEstimator_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    vecHadamard_apply, pow_two]

/-- `mcDiffusionEstimator` is entrywise nonnegative for all sample counts and realizations. -/
theorem mcDiffusionEstimator_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℕ)
    (X : Fin M → Fin n → ℝ) (k : Fin n) : 0 ≤ mcDiffusionEstimator A M X k := by
  rw [mcDiffusionEstimator_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unbiasedness of `mcDiffusionEstimator` for $M \ge 1$ when each sample has covariance
$\mathbf{W}$. -/
theorem integral_mcDiffusionEstimator_eq_diag {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n M : ℕ} (hM : 0 < M) (A W : Matrix (Fin n) (Fin n) ℝ) (X : Fin M → Ω → Fin n → ℝ)
    (hInt : ∀ m : Fin M, ∀ i j : Fin n, Integrable (fun ω ↦ X m ω i * X m ω j) μ)
    (hcov : ∀ m : Fin M, ∀ i j : Fin n, ∫ ω, X m ω i * X m ω j ∂μ = W i j) :
    ∫ ω, mcDiffusionEstimator A M (fun m ↦ X m ω) ∂μ = (A * W * Aᵀ).diag := by
  have hterm (m : Fin M) := integral_vecHadamard_mulVec_eq_diag A W (X m) (hInt m) (hcov m)
  have hcoord (k : Fin n) : Integrable (fun ω ↦ mcDiffusionEstimator A M (fun m ↦ X m ω) k) μ := by
    simp_rw [mcDiffusionEstimator_apply]; exact (integrable_finsetSum _ fun m _ ↦ by
      simpa only [pow_two] using (hterm m).1 k k).const_mul _
  ext k; rw [integral_pi_apply hcoord k, Matrix.diag_apply]; simp_rw [mcDiffusionEstimator_apply]
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ by
      simpa only [pow_two] using (hterm m).1 k k,
    Finset.sum_congr rfl fun m _ ↦ by
      simpa only [pow_two, vecHadamard_apply] using (hterm m).2.2.1 k,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

/-- Two-level MLMC negative-estimate counterexample: even for strictly positive definite
$\mathbf{L}_0, \mathbf{L}_1$ on $n_0 = 1, n_1 = 2$ with
$\mathbf{P}^\top \mathbf{W}_1 \mathbf{P} = \mathbf{W}_0$, the unbiased two-level MLMC estimator
takes strictly negative entries ($-8/9$ deterministically, and $-32/225 < 0$ with positive
probability under a zero-mean distribution of exact covariance $\mathbf{W}_1$). -/
theorem mlmc_two_level_negative_counterexample :
    ∃ (W₀ : Matrix (Fin 1) (Fin 1) ℝ) (W₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (Δ₀ : Matrix (Fin 1) (Fin 1) ℝ) (Δ₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (P : Matrix (Fin 2) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 2) ℝ),
      W₀.PosDef ∧ W₁.PosDef ∧ (W₀ * (1 - Δ₀)).PosDef ∧ (W₁ * (1 - Δ₁)).PosDef ∧
      R = Pᵀ ∧ Pᵀ * W₁ * P = W₀ ∧
      (diffusionCovarianceOp W₀ Δ₀ 2).PosDef ∧ (diffusionCovarianceOp W₁ Δ₁ 2).PosDef ∧
      (let A₀ := diffusionSquareRootFactor W₀ Δ₀ 1
       let A₁ := diffusionSquareRootFactor W₁ Δ₁ 1
       let f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ vecHadamard (A₀ *ᵥ x) (A₀ *ᵥ x)
       let f₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ vecHadamard (A₁ *ᵥ x) (A₁ *ᵥ x)
       (P *ᵥ f₀ (R *ᵥ ![1, 0]) + (f₁ ![1, 2] - P *ᵥ f₀ (R *ᵥ ![1, 2]))) 0 = -(8 / 9) ∧
       (P *ᵥ f₀ (R *ᵥ ![1, 0]) + (f₁ ![1, 2] - P *ᵥ f₀ (R *ᵥ ![1, 2]))) 0 < 0 ∧
       ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
         (X : Ω → Fin 2 → ℝ),
         (∀ i : Fin 2, Integrable (fun ω ↦ X ω i) μ) ∧ (∀ i : Fin 2, ∫ ω, X ω i ∂μ = 0) ∧
         (∀ i j : Fin 2, Integrable (fun ω ↦ X ω i * X ω j) μ) ∧
         (∀ i j : Fin 2, ∫ ω, X ω i * X ω j ∂μ = W₁ i j) ∧
         let θHat : Ω × Ω → Fin 2 → ℝ :=
           fun p ↦ P *ᵥ f₀ (R *ᵥ X p.1) + (f₁ (X p.2) - P *ᵥ f₀ (R *ᵥ X p.2))
         (∫ p, θHat p ∂(μ.prod μ) = (diffusionCovarianceOp W₁ Δ₁ 2).diag) ∧
         ∃ ω₀ ω₁ : Ω, 0 < (μ.prod μ) {(ω₀, ω₁)} ∧ θHat (ω₀, ω₁) 0 = -(32 / 225) ∧
           θHat (ω₀, ω₁) 0 < 0) := by
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := 1; let W₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • 1
  let Δ₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Δ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, -1]]
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]; let R := Pᵀ
  have h1Δ₁ : (1 - Δ₁).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Δ₁]) fun x hx ↦ ?_
    rw [show star x ⬝ᵥ ((1 - Δ₁) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, Δ₁, Matrix.of_apply]; norm_num; ring]
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ≠ 0 := by by_contra! h; exact hx (funext h)
    fin_cases i <;> dsimp at hi <;>
      linarith [sq_pos_of_ne_zero hi, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
  have hWΔ₁ : (W₁ * (1 - Δ₁)).PosDef := by
    simpa [W₁, Matrix.smul_mul] using h1Δ₁.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have hG₀ := posDef_diffusionCovarianceOp_of_mul_one_sub_posDef Matrix.PosDef.one
    (by simp [W₀, Δ₀, Matrix.PosDef.one] : (W₀ * (1 - Δ₀)).PosDef) 1
  have hG₁ := posDef_diffusionCovarianceOp_of_mul_one_sub_posDef
    (Matrix.PosDef.one.smul (by norm_num) : W₁.PosDef) hWΔ₁ 1
  have hA₁ : diffusionSquareRootFactor W₁ Δ₁ 1 = Matrix.of ![![4 / 3, 2 / 3], ![2 / 3, 4 / 3]] := by
    rw [diffusionSquareRootFactor_def, pow_one,
      show (1 - Δ₁)⁻¹ = Matrix.of ![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]] from
        Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
          (simp [Δ₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)),
      show W₁⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from
        Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [W₁])]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨W₀, W₁, Δ₀, Δ₁, P, R, Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num),
    by simp [W₀, Δ₀, Matrix.PosDef.one], hWΔ₁, rfl,
    (by ext i j; fin_cases i; fin_cases j
        simp [P, W₁, W₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num),
    hG₀.2.2.2.1, hG₁.2.2.2.1, ?_⟩
  dsimp only
  let f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦
    vecHadamard (diffusionSquareRootFactor W₀ Δ₀ 1 *ᵥ x) (diffusionSquareRootFactor W₀ Δ₀ 1 *ᵥ x)
  let f₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦
    vecHadamard (diffusionSquareRootFactor W₁ Δ₁ 1 *ᵥ x) (diffusionSquareRootFactor W₁ Δ₁ 1 *ᵥ x)
  have hf₀ (x : Fin 1 → ℝ) : f₀ x 0 = x 0 ^ 2 := by
    simp [f₀, diffusionSquareRootFactor_def, W₀, Δ₀, pow_two]
  have hf₁ (x : Fin 2 → ℝ) : f₁ x 0 = (4 / 3 * x 0 + 2 / 3 * x 1) ^ 2 := by
    simp [f₁, hA₁, dotProduct, Fin.sum_univ_two, pow_two]
  have hR (x : Fin 2 → ℝ) : (R *ᵥ x) 0 = x 0 + x 1 := by
    simp [R, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hP (y : Fin 1 → ℝ) : (P *ᵥ y) 0 = y 0 := by simp [P, dotProduct]
  have hdet_eq : (P *ᵥ f₀ (R *ᵥ ![1, 0]) + (f₁ ![1, 2] - P *ᵥ f₀ (R *ᵥ ![1, 2]))) 0 = -(8 / 9) := by
    rw [Pi.add_apply, Pi.sub_apply, hP, hP, hf₀, hf₀, hf₁, hR, hR]; norm_num
  refine ⟨hdet_eq, by linarith, ?_⟩
  let μ := uniformFinMeasure (Fin 4)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFinMeasure (Fin 4)
  let X : Fin 4 → Fin 2 → ℝ := fun ω ↦ match ω with
    | 0 => ![3 / 5, 4 / 5] | 1 => ![-(3 / 5), -(4 / 5)]
    | 2 => ![4 / 5, -(3 / 5)] | 3 => ![-(4 / 5), 3 / 5]
  have hcov (i j : Fin 2) : ∫ ω, X ω i * X ω j ∂μ = W₁ i j := by
    rw [integral_uniformFinMeasure]; fin_cases i <;> fin_cases j <;>
      (simp [X, W₁, Fin.sum_univ_four]; norm_num)
  refine ⟨Fin 4, inferInstance, μ, inferInstance, X, fun _ ↦ Integrable.of_finite,
    fun i ↦ by rw [integral_uniformFinMeasure]; fin_cases i <;> simp [X, Fin.sum_univ_four],
    fun _ _ ↦ Integrable.of_finite, hcov, ?_⟩
  let θHat : Fin 4 × Fin 4 → Fin 2 → ℝ :=
    fun p ↦ P *ᵥ f₀ (R *ᵥ X p.1) + (f₁ (X p.2) - P *ᵥ f₀ (R *ᵥ X p.2))
  have hmean_θHat : ∫ p, θHat p ∂(μ.prod μ) = (diffusionCovarianceOp W₁ Δ₁ 2).diag := by
    rw [congrArg Matrix.diag hG₁.2.2.1,
      ← (integral_vecHadamard_mulVec_eq_diag (diffusionSquareRootFactor W₁ Δ₁ 1) W₁ X
        (fun _ _ ↦ Integrable.of_finite) hcov).2.2.2,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
      Fintype.sum_prod_type]
    simp_rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ENNReal.toReal_mul, show ∀ x : Fin 4, (μ {x}).toReal = 4⁻¹ from
        fun x ↦ by simp [μ, uniformFinMeasure, smul_apply], θHat]
    ext k; simp [Fin.sum_univ_four, Finset.sum_add_distrib, f₁]; ring
  have h20 : θHat (2, 0) 0 = -(32 / 225) := by
    dsimp only [θHat]; rw [Pi.add_apply, Pi.sub_apply, hP, hP, hf₀, hf₀, hf₁, hR, hR]
    simp [X]; norm_num
  refine ⟨hmean_θHat, 2, 0, ?_, h20, by linarith⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  exact ENNReal.mul_pos (uniformFinMeasure_singleton_pos 2).ne'
    (uniformFinMeasure_singleton_pos 0).ne'

/-- Iterative SPD solve recurrence generating $(\mathbf{y}^{(j)})$ for
$\mathbf{W}(\mathbf{I}-\mathbf{\Delta})\mathbf{y}^{(j)} = \mathbf{z}^{(j)}$. -/
def diffusionSolveIter {n : ℕ} (W Δ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => W⁻¹ *ᵥ x
  | j + 1 => (W * (1 - Δ))⁻¹ *ᵥ (W *ᵥ diffusionSolveIter W Δ x j)
/-- Zero-step base case for `diffusionSolveIter`. -/
@[simp] theorem diffusionSolveIter_zero {n : ℕ} (W Δ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : diffusionSolveIter W Δ x 0 = W⁻¹ *ᵥ x := rfl
/-- Successor-step recurrence for `diffusionSolveIter`. -/
@[simp] theorem diffusionSolveIter_succ {n : ℕ} (W Δ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (j : ℕ) :
    diffusionSolveIter W Δ x (j + 1) = (W * (1 - Δ))⁻¹ *ᵥ (W *ᵥ diffusionSolveIter W Δ x j) := rfl

private lemma mul_nonsing_inv_one_sub {n : ℕ} {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) : (W * (1 - Δ))⁻¹ * W = (1 - Δ)⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det W).mp hW), Matrix.mul_one]

/-- Each step of `diffusionSolveIter` solves
$\mathbf{W}(\mathbf{I}-\mathbf{\Delta})\mathbf{y}^{(j)} = \mathbf{z}^{(j)}$ with
$\mathbf{z}^{(1)} = \mathbf{x}$ and $\mathbf{z}^{(j+1)} = \mathbf{W}\mathbf{y}^{(j)}$. -/
theorem diffusionSolveIter_step_equations {n : ℕ} {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (hIΔ : IsUnit (1 - Δ)) (x : Fin n → ℝ) :
    (W * (1 - Δ)) *ᵥ diffusionSolveIter W Δ x 1 = x ∧
      ∀ j : ℕ, (W * (1 - Δ)) *ᵥ diffusionSolveIter W Δ x (j + 2) =
        W *ᵥ diffusionSolveIter W Δ x (j + 1) := by
  have hprod_det : IsUnit (W * (1 - Δ)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hW.mul hIΔ)
  exact ⟨by rw [diffusionSolveIter_succ, diffusionSolveIter_zero, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hprod_det, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det W).mp hW), Matrix.one_mulVec],
    fun j ↦ by rw [diffusionSolveIter_succ, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hprod_det, Matrix.one_mulVec]⟩

/-- After $q$ iterative linear-system solves, `diffusionSolveIter W Δ x q = A *ᵥ x`. -/
theorem diffusionSolveIter_eq_mulVec {n : ℕ} {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (x : Fin n → ℝ) (q : ℕ) :
    diffusionSolveIter W Δ x q = diffusionSquareRootFactor W Δ q *ᵥ x := by
  induction q with
  | zero => simp [diffusionSquareRootFactor_def]
  | succ q ih =>
    simp only [diffusionSolveIter_succ, ih, Matrix.mulVec_mulVec, diffusionSquareRootFactor_def,
      ← Matrix.mul_assoc, mul_nonsing_inv_one_sub hW, ← Matrix.inv_pow', ← pow_succ']

/-- Any 1-indexed solution sequence $(\mathbf{y}^{(j)}, \mathbf{z}^{(j)})_{j=1}^q$ to
$\mathbf{W}(\mathbf{I}-\mathbf{\Delta})\mathbf{y}^{(j)} = \mathbf{z}^{(j)}$ with
$\mathbf{z}^{(1)} = \mathbf{x}$, $\mathbf{z}^{(j)} = \mathbf{W}\mathbf{y}^{(j-1)}$ satisfies
$\mathbf{y}^{(q)} = \mathbf{A}\mathbf{x}$ for $q \ge 1$. -/
theorem eq_diffusionSquareRootFactor_mulVec_of_solve {n : ℕ} {W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUnit W) (hIΔ : IsUnit (1 - Δ)) (x : Fin n → ℝ) {q : ℕ} (hq : 1 ≤ q)
    (y z : ℕ → Fin n → ℝ) (hz1 : z 1 = x)
    (hz_succ : ∀ j : ℕ, 2 ≤ j → j ≤ q → z j = W *ᵥ y (j - 1))
    (hsolve : ∀ j : ℕ, 1 ≤ j → j ≤ q → (W * (1 - Δ)) *ᵥ y j = z j) :
    y q = diffusionSquareRootFactor W Δ q *ᵥ x := by
  have hprod_det : IsUnit (W * (1 - Δ)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hW.mul hIΔ)
  have hiter : ∀ j : ℕ, 1 ≤ j → j ≤ q → y j = diffusionSolveIter W Δ x j := by
    intro j hj1 hjq; induction j with
    | zero => omega
    | succ k ih =>
      have hk_inv : y (k + 1) = (W * (1 - Δ))⁻¹ *ᵥ ((W * (1 - Δ)) *ᵥ y (k + 1)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hprod_det, Matrix.one_mulVec]
      rcases eq_or_ne k 0 with rfl | hk
      · rw [hk_inv, hsolve 1 le_rfl hq, hz1]
        simp [diffusionSolveIter_succ, diffusionSolveIter_zero, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det W).mp hW)]
      · rw [hk_inv, hsolve (k + 1) hj1 hjq, hz_succ (k + 1) (by omega) hjq, Nat.add_sub_cancel,
          ih (Nat.one_le_iff_ne_zero.mpr hk) (Nat.le_of_succ_le hjq)]; rfl
  rw [hiter q hq le_rfl, diffusionSolveIter_eq_mulVec hW x q]

/-- 1D periodic finite-difference discrete Laplacian $\mathbf{\Delta}_n$ ($[1,-2,1]$ mod $n$). -/
def periodicLaplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if (j.val + 1) % n = i.val then (1 : ℝ) else 0) +
      (if (i.val + 1) % n = j.val then 1 else 0) - (if i = j then 2 else 0)
/-- Definitional expansion of `periodicLaplacian1D`. -/
theorem periodicLaplacian1D_def (n : ℕ) :
    periodicLaplacian1D n = Matrix.of fun i j ↦
      (if (j.val + 1) % n = i.val then (1 : ℝ) else 0) +
        (if (i.val + 1) % n = j.val then 1 else 0) - (if i = j then 2 else 0) := rfl

/-- Symmetry of `periodicLaplacian1D n`. -/
theorem isSymm_periodicLaplacian1D (n : ℕ) : (periodicLaplacian1D n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, periodicLaplacian1D_def, Matrix.of_apply,
    eq_comm (a := j)]; ring

/-- Non-degenerate 1D periodic finite-difference diffusion witness on $n = 4$ cells with SPD
$\mathbf{L}_4 = \mathbf{A}_4\mathbf{W}_4\mathbf{A}_4^\top$, realization, and iterative solve. -/
theorem periodicLaplacian1D_four_diffusion_witness (q : ℕ) :
    let W : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ)⁻¹ • 1
    let Δ : Matrix (Fin 4) (Fin 4) ℝ := periodicLaplacian1D 4
    let A := diffusionSquareRootFactor W Δ q
    let L := diffusionCovarianceOp W Δ (2 * q)
    Δ ≠ 0 ∧ W.PosDef ∧ W * Δ = Δᵀ * W ∧ (1 - Δ).PosDef ∧ IsUnit (1 - Δ) ∧
      (W * (1 - Δ)).PosDef ∧ L = A * W * Aᵀ ∧ L.PosDef ∧ (∀ k : Fin 4, 0 < L k k) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin 4 → ℝ),
        (∀ i : Fin 4, Integrable (fun ω ↦ X ω i) μ) ∧ (∀ i : Fin 4, ∫ ω, X ω i ∂μ = 0) ∧
        (∀ i j : Fin 4, Integrable (fun ω ↦ X ω i * X ω j) μ) ∧
        (∀ i j : Fin 4, ∫ ω, X ω i * X ω j ∂μ = W i j) ∧
        ∫ ω, vecHadamard (A *ᵥ X ω) (A *ᵥ X ω) ∂μ = L.diag) ∧
      (∀ x : Fin 4 → ℝ, diffusionSolveIter W Δ x q = A *ᵥ x ∧
        (W * (1 - Δ)) *ᵥ diffusionSolveIter W Δ x 1 = x ∧
        ∀ j : ℕ, (W * (1 - Δ)) *ᵥ diffusionSolveIter W Δ x (j + 2) =
          W *ᵥ diffusionSolveIter W Δ x (j + 1)) := by
  intro W Δ A L
  have hW : W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have h1Δ_pd : (1 - Δ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_one, (isSymm_periodicLaplacian1D 4).eq]) fun x hx ↦ ?_
    rw [show star x ⬝ᵥ ((1 - Δ) *ᵥ x) = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
        ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3 - x 0) ^ 2) by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.sub_apply,
        Matrix.one_apply, Δ, periodicLaplacian1D_def, Matrix.of_apply]; norm_num; ring]
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, x i ≠ 0 := by by_contra! h; exact hx (funext h)
    fin_cases i <;> dsimp at hi <;> linarith [sq_pos_of_ne_zero hi, sq_nonneg (x 0),
      sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 0 - x 1),
      sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 3), sq_nonneg (x 3 - x 0)]
  have hWΔ_pd : (W * (1 - Δ)).PosDef := by
    simpa [W, Matrix.smul_mul] using h1Δ_pd.smul (by norm_num : (0 : ℝ) < 4⁻¹)
  have hG := posDef_diffusionCovarianceOp_of_mul_one_sub_posDef hW hWΔ_pd q
  let μ := uniformFinMeasure (Fin 4 × Bool)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFinMeasure (Fin 4 × Bool)
  let X : Fin 4 × Bool → Fin 4 → ℝ := fun p ↦ (if p.2 then (1 : ℝ) else -1) • Pi.single p.1 (1 : ℝ)
  have hcov (i j : Fin 4) : ∫ p, X p i * X p j ∂μ = W i j := by
    rw [integral_uniformFinMeasure, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [X, Fin.sum_univ_four, W] <;> norm_num
  have hrand := integral_vecHadamard_mulVec_eq_diag A W X (fun _ _ ↦ Integrable.of_finite) hcov
  exact ⟨fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; simp [Δ, periodicLaplacian1D_def] at h,
    hW, hG.1, h1Δ_pd, hG.2.1, hWΔ_pd, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2,
    ⟨Fin 4 × Bool, inferInstance, μ, inferInstance, X, fun _ ↦ Integrable.of_finite,
      fun i ↦ by rw [integral_uniformFinMeasure, Fintype.sum_prod_type]; fin_cases i <;> simp [X],
      fun _ _ ↦ Integrable.of_finite, hcov, by rw [hrand.2.2.2, ← hG.2.2.1]⟩,
    fun x ↦ ⟨diffusionSolveIter_eq_mulVec hW.isUnit x q,
      diffusionSolveIter_step_equations hW.isUnit hG.2.1 x⟩⟩

end RandomizationAndMC

end

end Papers.arxiv_2311_06069
