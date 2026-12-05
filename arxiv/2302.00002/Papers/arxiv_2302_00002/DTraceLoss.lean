module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Rayas, Rajasekhar Anguluri, Jiajun
   Cheng, and Gautam Dasarathy, "Differential Analysis for Networks Obeying Conservation Laws",
   arXiv:2302.00002 (v1), https://arxiv.org/abs/2302.00002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import Papers.arxiv_2302_00002.GaussianPotentials
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Square-Root Sample Covariance Estimators, D-Trace Loss, and Kronecker Hessian

This module formalizes the sample-covariance square-root congruence estimators, the D-trace loss
function, its Kronecker Hessian quadratic form, high-dimensional rank deficiency (`n < p`),
convexity, and population-level unique global optimality from Sections 2.1, 3, and 5 of Anirudh
Rayas, Rajasekhar Anguluri, Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis for
Networks Obeying Conservation Laws"* (`arXiv:2302.00002v1`), reusing `Matrix.frobInner`,
`Matrix.maxNorm`, `TauCeti.finiteMean`, `TauCeti.sampleSecondMoment`, and `Matrix.kronecker`.

## Main declarations

- **Frobenius inner product bridges and off-diagonal sparsity penalty**:
  `Papers.«arxiv-2302.00002».frobInner_eq_dotProduct_vec`,
  `Papers.«arxiv-2302.00002».frobInner_mul_left`, `Papers.«arxiv-2302.00002».frobInner_mul_right`,
  `Papers.«arxiv-2302.00002».offDiagL1Norm`, `Papers.«arxiv-2302.00002».convexOn_offDiagL1Norm`,
  `Papers.«arxiv-2302.00002».offDiagL1Norm_le_card_mul_maxNorm`.
- **Sample covariance, high-dimensional singularity, and square-root congruence estimator**:
  `Papers.«arxiv-2302.00002».sampleMean`, `Papers.«arxiv-2302.00002».sampleCov`,
  `Papers.«arxiv-2302.00002».posSemidef_sampleCov`,
  `Papers.«arxiv-2302.00002».exists_mulVec_sampleCov_eq_zero_of_lt`,
  `Papers.«arxiv-2302.00002».not_isUnit_sampleCov_of_lt`,
  `Papers.«arxiv-2302.00002».whitenedInvSqrtEst`,
  `Papers.«arxiv-2302.00002».posSemidef_whitenedInvSqrtEst`,
  `Papers.«arxiv-2302.00002».population_whitenedInvSqrtEst_eq_inv`.
- **D-trace loss, Kronecker Hessian, convexity, and population global optimality**:
  `Papers.«arxiv-2302.00002».dtraceLoss`, `Papers.«arxiv-2302.00002».dtraceHessOp`,
  `Papers.«arxiv-2302.00002».dtraceHessMatrix`,
  `Papers.«arxiv-2302.00002».dtraceHessMatrix_mulVec_vec`,
  `Papers.«arxiv-2302.00002».dtraceLoss_eq_quadratic`,
  `Papers.«arxiv-2302.00002».posSemidef_dtraceHessMatrix`,
  `Papers.«arxiv-2302.00002».posDef_dtraceHessMatrix`,
  `Papers.«arxiv-2302.00002».not_posDef_dtraceHessMatrix_of_lt`,
  `Papers.«arxiv-2302.00002».convexOn_dtraceLoss`,
  `Papers.«arxiv-2302.00002».unique_min_dtraceLoss_inv`,
  `Papers.«arxiv-2302.00002».unique_min_dtraceLoss_population`.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`):
  - Section 2.1 (line 299, high-dimensional non-invertibility of sample covariance for `p > nᵢ`):
    `exists_mulVec_sampleCov_eq_zero_of_lt`, `not_isUnit_sampleCov_of_lt`.
  - Section 3 (lines 314–336 & 341, Eq. `\eqref{eq: D-trace loss function}`, sample estimator
    `\widehat{\Psi}_i`, Hessian `H = (\widehat{\Psi}_1 \otimes \widehat{\Psi}_2 +
    \widehat{\Psi}_2 \otimes \widehat{\Psi}_1) / 2`, quadratic form at line 341):
    `whitenedInvSqrtEst`, `population_whitenedInvSqrtEst_eq_inv`, `dtraceLoss`,
    `dtraceHessMatrix`, `dtraceLoss_eq_quadratic`, `posSemidef_dtraceHessMatrix`,
    `not_posDef_dtraceHessMatrix_of_lt`, `convexOn_dtraceLoss`,
    `unique_min_dtraceLoss_population`.
  - Section 5 (line 450, entrywise maximum error norm `\|A\|_\infty = \max_{i,j} |a_{i,j}|`):
    `Matrix.maxNorm`, `offDiagL1Norm_le_card_mul_maxNorm`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Kronecker Matrix MatrixOrder

/-! ### 1. Frobenius Inner Product Bridges and Off-Diagonal `ℓ₁` Penalty -/

section MatrixInnerAndNorms

/-- Vectorized inner product identity `Matrix.frobInner A B = A.vec ⬝ᵥ B.vec`. -/
theorem frobInner_eq_dotProduct_vec {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner A B = A.vec ⬝ᵥ B.vec := by
  rw [Matrix.frobInner_eq_sum, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Left multiplication adjoint identity
`Matrix.frobInner (C * A) B = Matrix.frobInner A (Cᵀ * B)`. -/
theorem frobInner_mul_left {p : ℕ} (C A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner (C * A) B = Matrix.frobInner A (Cᵀ * B) := by
  rw [Matrix.frobInner_def, Matrix.frobInner_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc A Bᵀ C, Matrix.mul_assoc C A Bᵀ,
    Matrix.trace_mul_comm]

/-- Right multiplication adjoint identity
`Matrix.frobInner (A * C) B = Matrix.frobInner A (B * Cᵀ)`. -/
theorem frobInner_mul_right {p : ℕ} (A C B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner (A * C) B = Matrix.frobInner A (B * Cᵀ) := by
  rw [Matrix.frobInner_def, Matrix.frobInner_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Quadratic polarization expansion of `Matrix.frobInner (A - B) (A - B)`. -/
theorem frobInner_sub_self {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner (A - B) (A - B) =
      Matrix.frobInner A A - 2 * Matrix.frobInner A B + Matrix.frobInner B B := by
  simp only [Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_comm B A]
  ring

/-- Off-diagonal `ℓ₁` penalty `‖Δ‖_{1,off} = ∑_{i ≠ j} |Δ_{ij}|`. -/
def offDiagL1Norm {p : ℕ} (Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p, if i = j then 0 else |Δ i j|

/-- Definitional formula for `offDiagL1Norm`. -/
theorem offDiagL1Norm_def {p : ℕ} (Δ : Matrix (Fin p) (Fin p) ℝ) :
    offDiagL1Norm Δ = ∑ i : Fin p, ∑ j : Fin p, if i = j then 0 else |Δ i j| :=
  by rfl

/-- Nonnegativity of `offDiagL1Norm Δ`. -/
theorem offDiagL1Norm_nonneg {p : ℕ} (Δ : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ offDiagL1Norm Δ := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

@[simp, grind =]
theorem offDiagL1Norm_zero {p : ℕ} :
    offDiagL1Norm (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  simp [offDiagL1Norm]

@[simp, grind =]
theorem offDiagL1Norm_diagonal {p : ℕ} (d : Fin p → ℝ) :
    offDiagL1Norm (Matrix.diagonal d) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- Adding a diagonal matrix leaves `offDiagL1Norm` invariant. -/
theorem offDiagL1Norm_add_diagonal {p : ℕ}
    (Δ : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ) :
    offDiagL1Norm (Δ + Matrix.diagonal d) = offDiagL1Norm Δ := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

/-- Positive homogeneity of `offDiagL1Norm`:
`offDiagL1Norm (c • Δ) = |c| * offDiagL1Norm Δ`. -/
theorem offDiagL1Norm_smul {p : ℕ} (c : ℝ) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    offDiagL1Norm (c • Δ) = |c| * offDiagL1Norm Δ := by
  simp only [offDiagL1Norm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, abs_mul]

/-- Subadditivity of `offDiagL1Norm`:
`offDiagL1Norm (A + B) ≤ offDiagL1Norm A + offDiagL1Norm B`. -/
theorem offDiagL1Norm_add_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    offDiagL1Norm (A + B) ≤ offDiagL1Norm A + offDiagL1Norm B := by
  simp only [offDiagL1Norm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, Matrix.add_apply]
    exact abs_add_le (A i j) (B i j)

/-- Convexity of `offDiagL1Norm` on `Matrix (Fin p) (Fin p) ℝ`. -/
theorem convexOn_offDiagL1Norm {p : ℕ} :
    ConvexOn ℝ Set.univ (offDiagL1Norm (p := p)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc offDiagL1Norm (a • A + b • B)
    _ ≤ offDiagL1Norm (a • A) + offDiagL1Norm (b • B) := offDiagL1Norm_add_le _ _
    _ = a * offDiagL1Norm A + b * offDiagL1Norm B := by
      rw [offDiagL1Norm_smul, offDiagL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a • offDiagL1Norm A + b • offDiagL1Norm B := rfl

/-- Entrywise comparison between `offDiagL1Norm` and the matrix elementwise supremum norm
`Matrix.maxNorm`: `offDiagL1Norm Δ ≤ (p ^ 2 : ℝ) * Matrix.maxNorm Δ`. -/
theorem offDiagL1Norm_le_card_mul_maxNorm {p : ℕ} (Δ : Matrix (Fin p) (Fin p) ℝ) :
    offDiagL1Norm Δ ≤ (p ^ 2 : ℝ) * Matrix.maxNorm Δ := by
  have hterm : ∀ i j : Fin p, (if i = j then 0 else |Δ i j|) ≤ Matrix.maxNorm Δ := fun i j ↦ by
    split_ifs
    · exact Matrix.maxNorm_nonneg Δ
    · exact Matrix.abs_apply_le_maxNorm Δ i j
  calc offDiagL1Norm Δ
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin p, Matrix.maxNorm Δ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (p ^ 2 : ℝ) * Matrix.maxNorm Δ := by
        simp [sq]
        ring

end MatrixInnerAndNorms

/-! ### 2. Sample Covariance, High-Dimensional Singularity, and Square-Root Congruence Estimator -/

section SampleAndPopulationEstimates

/-- Empirical sample mean vector `n⁻¹ ∑ k, Y k` of `n` observations `Y : Fin n → Fin p → ℝ`,
defined via `TauCeti.finiteMean`. -/
noncomputable def sampleMean {p n : ℕ} (Y : Fin n → Fin p → ℝ) : Fin p → ℝ :=
  TauCeti.finiteMean ℝ Y

/-- Coordinate formula for `sampleMean`: `sampleMean Y j = (n : ℝ)⁻¹ * ∑ k, Y k j`. -/
theorem sampleMean_apply {p n : ℕ} (Y : Fin n → Fin p → ℝ) (j : Fin p) :
    sampleMean Y j = (n : ℝ)⁻¹ * ∑ k : Fin n, Y k j := by
  simp [sampleMean, TauCeti.finiteMean_eq_inv_smul_sum]

/-- Empirical centered sample covariance matrix
`S̃ = n⁻¹ ∑ k, (Y k - sampleMean Y)(Y k - sampleMean Y)ᵀ` defined via
`TauCeti.sampleSecondMoment`. -/
noncomputable def sampleCov {p n : ℕ} (Y : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.sampleSecondMoment (fun k ↦ Y k - sampleMean Y)

/-- Definitional expansion of `sampleCov` in terms of `TauCeti.sampleSecondMoment`. -/
theorem sampleCov_def {p n : ℕ} (Y : Fin n → Fin p → ℝ) :
    sampleCov Y = TauCeti.sampleSecondMoment (fun k ↦ Y k - sampleMean Y) :=
  by rfl

/-- Explicit outer-product sum representation of `sampleCov Y`. -/
theorem sampleCov_eq_inv_smul_sum {p n : ℕ} (Y : Fin n → Fin p → ℝ) :
    sampleCov Y = (n : ℝ)⁻¹ • ∑ k : Fin n,
      Matrix.vecMulVec (Y k - sampleMean Y) (Y k - sampleMean Y) := by
  simp [sampleCov, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum]

/-- For any sample `Y : Fin n → Fin p → ℝ`, `sampleCov Y` is positive semidefinite, so its
matrix square root `Matrix.covSqrt (sampleCov Y)` is well-defined even when `p > n`. -/
theorem posSemidef_sampleCov {p n : ℕ} (Y : Fin n → Fin p → ℝ) :
    (sampleCov Y).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment _

/-- In the high-dimensional regime `n < p`, `sampleCov Y` always has a nontrivial nullvector
`x ≠ 0` satisfying `sampleCov Y *ᵥ x = 0`. -/
theorem exists_mulVec_sampleCov_eq_zero_of_lt {p n : ℕ} (hnp : n < p)
    (Y : Fin n → Fin p → ℝ) :
    ∃ x : Fin p → ℝ, x ≠ 0 ∧ sampleCov Y *ᵥ x = 0 := by
  let C : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun k j ↦ (Y k - sampleMean Y) j
  have hnot_inj : ¬ Function.Injective C.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨x, hx_ker, hx_ne⟩ := hnot_inj
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx_ker
  refine ⟨x, hx_ne, ?_⟩
  rw [sampleCov_eq_inv_smul_sum, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hterm : ∀ k : Fin n, Matrix.vecMulVec (Y k - sampleMean Y) (Y k - sampleMean Y) *ᵥ x = 0 :=
    fun k ↦ by
      have hk0 : (Y k - sampleMean Y) ⬝ᵥ x = 0 := by
        simpa [C, Matrix.mulVec, dotProduct] using congrFun hx_ker k
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
      calc ∑ j : Fin p, (Y k - sampleMean Y) i * (Y k - sampleMean Y) j * x j
        _ = (Y k - sampleMean Y) i * ((Y k - sampleMean Y) ⬝ᵥ x) := by
          simp only [dotProduct, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hk0, mul_zero]
  simp [hterm]

/-- In the high-dimensional regime `n < p`, the sample covariance matrix `sampleCov Y` is never
invertible (`¬ IsUnit (sampleCov Y)`). -/
theorem not_isUnit_sampleCov_of_lt {p n : ℕ} (hnp : n < p) (Y : Fin n → Fin p → ℝ) :
    ¬ IsUnit (sampleCov Y) := by
  obtain ⟨x, hx_ne, hx0⟩ := exists_mulVec_sampleCov_eq_zero_of_lt hnp Y
  intro hunit
  have hdet : IsUnit (sampleCov Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  apply hx_ne
  calc x = ((sampleCov Y)⁻¹ * sampleCov Y) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (sampleCov Y)⁻¹ *ᵥ (sampleCov Y *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hx0, Matrix.mulVec_zero]

/-- Congruence square-root estimator `Ψ(M, S) = M⁻¹ * S^{1/2} * M⁻¹` applied to `M = M_X` and
a covariance matrix `S`. -/
noncomputable def whitenedInvSqrtEst {p : ℕ}
    (M S : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  M⁻¹ * Matrix.covSqrt S * M⁻¹

/-- Definitional formula for `whitenedInvSqrtEst`. -/
theorem whitenedInvSqrtEst_def {p : ℕ} (M S : Matrix (Fin p) (Fin p) ℝ) :
    whitenedInvSqrtEst M S = M⁻¹ * Matrix.covSqrt S * M⁻¹ :=
  by rfl

/-- For symmetric `M` and arbitrary `S`, `whitenedInvSqrtEst M S` is positive semidefinite. -/
theorem posSemidef_whitenedInvSqrtEst {p : ℕ} {M S : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) : (whitenedInvSqrtEst M S).PosSemidef := by
  have hC : (Matrix.covSqrt S).PosSemidef := Matrix.posSemidef_covSqrt S
  have hMinv : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · have hC_sym : ∀ r s, Matrix.covSqrt S r s = Matrix.covSqrt S s r := fun r s ↦ by
      simpa using hC.isHermitian.apply s r
    have hMinv_sym : ∀ r s, M⁻¹ r s = M⁻¹ s r := fun r s ↦ hMinv.apply s r
    ext i j
    simp only [whitenedInvSqrtEst_def, Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hMinv_sym j k, hC_sym k l, hMinv_sym l i]
    ring
  · have hquad : star x ⬝ᵥ (whitenedInvSqrtEst M S *ᵥ x) =
        (M⁻¹ *ᵥ x) ⬝ᵥ (Matrix.covSqrt S *ᵥ (M⁻¹ *ᵥ x)) := by
      calc star x ⬝ᵥ ((M⁻¹ * Matrix.covSqrt S * M⁻¹) *ᵥ x)
        _ = x ⬝ᵥ (M⁻¹ *ᵥ (Matrix.covSqrt S *ᵥ (M⁻¹ *ᵥ x))) := by
          simp only [star_trivial, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (x ᵥ* M⁻¹) ⬝ᵥ (Matrix.covSqrt S *ᵥ (M⁻¹ *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
        _ = (x ᵥ* (M⁻¹)ᵀ) ⬝ᵥ (Matrix.covSqrt S *ᵥ (M⁻¹ *ᵥ x)) := by rw [hMinv.eq]
        _ = (M⁻¹ *ᵥ x) ⬝ᵥ (Matrix.covSqrt S *ᵥ (M⁻¹ *ᵥ x)) := by rw [Matrix.vecMul_transpose]
    rw [hquad]
    simpa using hC.dotProduct_mulVec_nonneg (M⁻¹ *ᵥ x)

/-- At the population covariance `S = Cov[Ỹ]` of `whitenedPotentialLaw B SigmaX`,
`whitenedInvSqrtEst (Matrix.covSqrt SigmaX) S` recovers `B⁻¹`. -/
theorem population_whitenedInvSqrtEst_eq_inv {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    whitenedInvSqrtEst (Matrix.covSqrt SigmaX)
        (TauCeti.covMatrix (whitenedPotentialLaw B SigmaX)) =
      B⁻¹ := by
  have hM := hSigma.posDef_covSqrt
  have hMinv : IsUnit (Matrix.covSqrt SigmaX).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hR : (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX).PosDef :=
    posDef_conj_of_posDef hM hB.inv
  have hRR : (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX *
      (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX)).PosDef := by
    simpa [Matrix.mul_one] using posDef_conj_of_posDef hR Matrix.PosDef.one
  have hsqrt : Matrix.covSqrt (TauCeti.covMatrix (whitenedPotentialLaw B SigmaX)) =
      Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX := by
    rw [covMatrix_whitenedPotentialLaw hB hSigma]
    exact ((hRR.posSemidef.eq_covSqrt_iff hR.posSemidef).mpr rfl).symm
  rw [whitenedInvSqrtEst_def, hsqrt]
  calc (Matrix.covSqrt SigmaX)⁻¹ * (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) *
        (Matrix.covSqrt SigmaX)⁻¹
    _ = ((Matrix.covSqrt SigmaX)⁻¹ * Matrix.covSqrt SigmaX) * B⁻¹ *
          (Matrix.covSqrt SigmaX * (Matrix.covSqrt SigmaX)⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = B⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hMinv, Matrix.mul_nonsing_inv _ hMinv,
        Matrix.one_mul, Matrix.mul_one]

end SampleAndPopulationEstimates

/-! ### 3. D-Trace Loss, Kronecker Hessian, Convexity, and Population Optimality -/

section DTraceLossSection

private lemma isSymm_of_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : A.IsSymm :=
  (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq

/-- Symmetrized quadratic D-trace loss
`L(Δ, Ψ₁, Ψ₂) = (1 / 4) * (⟨Ψ₁ Δ, Δ Ψ₂⟩ + ⟨Ψ₂ Δ, Δ Ψ₁⟩) - ⟨Δ, Ψ₁ - Ψ₂⟩` defined using
`Matrix.frobInner`. -/
noncomputable def dtraceLoss {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (1 / 4 : ℝ) *
      (Matrix.frobInner (Psi₁ * Δ) (Δ * Psi₂) + Matrix.frobInner (Psi₂ * Δ) (Δ * Psi₁)) -
    Matrix.frobInner Δ (Psi₁ - Psi₂)

/-- Definitional formula for `dtraceLoss`. -/
theorem dtraceLoss_def {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceLoss Psi₁ Psi₂ Δ =
      (1 / 4 : ℝ) *
          (Matrix.frobInner (Psi₁ * Δ) (Δ * Psi₂) + Matrix.frobInner (Psi₂ * Δ) (Δ * Psi₁)) -
        Matrix.frobInner Δ (Psi₁ - Psi₂) :=
  by rfl

/-- Matrix-valued Hessian linear operator
`dtraceHessOp Psi₁ Psi₂ Δ = (1 / 2) • (Ψ₁ * Δ * Ψ₂ + Ψ₂ * Δ * Ψ₁)`. -/
noncomputable def dtraceHessOp {p : ℕ}
    (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (Psi₁ * Δ * Psi₂ + Psi₂ * Δ * Psi₁)

/-- Definitional formula for `dtraceHessOp`. -/
theorem dtraceHessOp_def {p : ℕ} (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessOp Psi₁ Psi₂ Δ = (1 / 2 : ℝ) • (Psi₁ * Δ * Psi₂ + Psi₂ * Δ * Psi₁) :=
  by rfl

@[simp, grind =]
theorem dtraceHessOp_zero {p : ℕ} (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessOp Psi₁ Psi₂ 0 = 0 := by
  simp [dtraceHessOp]

/-- Additivity of `dtraceHessOp` in `Δ`. -/
theorem dtraceHessOp_add {p : ℕ} (Psi₁ Psi₂ Δ₁ Δ₂ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessOp Psi₁ Psi₂ (Δ₁ + Δ₂) =
      dtraceHessOp Psi₁ Psi₂ Δ₁ + dtraceHessOp Psi₁ Psi₂ Δ₂ := by
  simp only [dtraceHessOp, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

/-- Scalar homogeneity of `dtraceHessOp` in `Δ`. -/
theorem dtraceHessOp_smul {p : ℕ} (c : ℝ) (Psi₁ Psi₂ Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessOp Psi₁ Psi₂ (c • Δ) = c • dtraceHessOp Psi₁ Psi₂ Δ := by
  simp only [dtraceHessOp, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
  ring_nf

/-- Kronecker Hessian matrix `H = (1 / 2) • (Ψ₁ ⊗ₖ Ψ₂ + Ψ₂ ⊗ₖ Ψ₁)`. -/
noncomputable def dtraceHessMatrix {p : ℕ} (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  (1 / 2 : ℝ) • (Psi₁ ⊗ₖ Psi₂ + Psi₂ ⊗ₖ Psi₁)

/-- Definitional formula for `dtraceHessMatrix`. -/
theorem dtraceHessMatrix_def {p : ℕ} (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessMatrix Psi₁ Psi₂ = (1 / 2 : ℝ) • (Psi₁ ⊗ₖ Psi₂ + Psi₂ ⊗ₖ Psi₁) :=
  by rfl

/-- Action of the Kronecker Hessian matrix `H` on `Δ.vec`: for symmetric `Ψ₁, Ψ₂`,
`dtraceHessMatrix Psi₁ Psi₂ *ᵥ Δ.vec = (dtraceHessOp Psi₁ Psi₂ Δ).vec`. -/
theorem dtraceHessMatrix_mulVec_vec {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessMatrix Psi₁ Psi₂ *ᵥ Δ.vec = (dtraceHessOp Psi₁ Psi₂ Δ).vec := by
  rw [dtraceHessMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, hPsi₁.eq, hPsi₂.eq,
    ← Matrix.vec_add, ← Matrix.vec_smul, add_comm, dtraceHessOp_def]

/-- Frobenius adjoint identity linking `dtraceHessOp` with the bilinear D-trace form for symmetric
`Ψ₁, Ψ₂`. -/
theorem frobInner_dtraceHessOp_eq {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ E : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ) E =
      (1 / 2 : ℝ) *
        (Matrix.frobInner (Psi₁ * Δ) (E * Psi₂) + Matrix.frobInner (Psi₂ * Δ) (E * Psi₁)) := by
  rw [dtraceHessOp_def, Matrix.frobInner_smul_left, Matrix.frobInner_add_left]
  congr 1
  rw [frobInner_mul_right (Psi₁ * Δ) Psi₂ E, hPsi₂.eq,
    frobInner_mul_right (Psi₂ * Δ) Psi₁ E, hPsi₁.eq]

/-- Self-adjointness of `dtraceHessOp` under `Matrix.frobInner` when `Ψ₁, Ψ₂` are symmetric. -/
theorem frobInner_dtraceHessOp_comm {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ E : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ) E =
      Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) Δ := by
  rw [frobInner_dtraceHessOp_eq hPsi₁ hPsi₂, frobInner_dtraceHessOp_eq hPsi₁ hPsi₂]
  have h1 : Matrix.frobInner (Psi₁ * Δ) (E * Psi₂) = Matrix.frobInner (Psi₁ * E) (Δ * Psi₂) := by
    rw [frobInner_mul_left, hPsi₁.eq, ← Matrix.mul_assoc, Matrix.frobInner_comm,
      frobInner_mul_right, hPsi₂.eq]
  have h2 : Matrix.frobInner (Psi₂ * Δ) (E * Psi₁) = Matrix.frobInner (Psi₂ * E) (Δ * Psi₁) := by
    rw [frobInner_mul_left, hPsi₂.eq, ← Matrix.mul_assoc, Matrix.frobInner_comm,
      frobInner_mul_right, hPsi₁.eq]
  rw [h1, h2]

/-- Representation of `dtraceLoss` via `dtraceHessOp` for symmetric `Ψ₁, Ψ₂`. -/
theorem dtraceLoss_eq_dtraceHessOp {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceLoss Psi₁ Psi₂ Δ =
      (1 / 2 : ℝ) * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ) Δ -
        Matrix.frobInner Δ (Psi₁ - Psi₂) := by
  rw [dtraceLoss_def, frobInner_dtraceHessOp_eq hPsi₁ hPsi₂]
  ring

/-- Vectorized quadratic-form identity for the D-trace loss: for symmetric `Ψ₁, Ψ₂`,
`dtraceLoss Psi₁ Psi₂ Δ = (1 / 2) * (Δ.vec ⬝ᵥ (dtraceHessMatrix Psi₁ Psi₂ *ᵥ Δ.vec)) -
Δ.vec ⬝ᵥ (Psi₁ - Psi₂).vec`. -/
theorem dtraceLoss_eq_quadratic {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceLoss Psi₁ Psi₂ Δ =
      (1 / 2 : ℝ) * (Δ.vec ⬝ᵥ (dtraceHessMatrix Psi₁ Psi₂ *ᵥ Δ.vec)) -
        Δ.vec ⬝ᵥ (Psi₁ - Psi₂).vec := by
  rw [dtraceLoss_eq_dtraceHessOp hPsi₁ hPsi₂, dtraceHessMatrix_mulVec_vec hPsi₁ hPsi₂,
    Matrix.frobInner_comm (dtraceHessOp Psi₁ Psi₂ Δ) Δ, frobInner_eq_dotProduct_vec,
    frobInner_eq_dotProduct_vec]

/-- Exact second-order Taylor expansion of `dtraceLoss` around `Δ` for symmetric `Ψ₁, Ψ₂`. -/
theorem dtraceLoss_add {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ E : Matrix (Fin p) (Fin p) ℝ) :
    dtraceLoss Psi₁ Psi₂ (Δ + E) =
      dtraceLoss Psi₁ Psi₂ Δ +
        Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) E +
        (1 / 2 : ℝ) * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E := by
  rw [dtraceLoss_eq_dtraceHessOp hPsi₁ hPsi₂ (Δ + E),
    dtraceLoss_eq_dtraceHessOp hPsi₁ hPsi₂ Δ, dtraceHessOp_add, Matrix.frobInner_add_left,
    Matrix.frobInner_add_right, Matrix.frobInner_add_right, Matrix.frobInner_add_left,
    frobInner_dtraceHessOp_comm hPsi₁ hPsi₂ E Δ, Matrix.frobInner_sub_left,
    Matrix.frobInner_comm (dtraceHessOp Psi₁ Psi₂ Δ) E, Matrix.frobInner_comm (Psi₁ - Psi₂) E]
  ring

/-- Exact convex combination identity for `dtraceLoss` when `a + b = 1` and `Ψ₁, Ψ₂` are symmetric.
-/
theorem dtraceLoss_convex_comb {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (Δ₁ Δ₂ : Matrix (Fin p) (Fin p) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    dtraceLoss Psi₁ Psi₂ (a • Δ₁ + b • Δ₂) =
      a * dtraceLoss Psi₁ Psi₂ Δ₁ + b * dtraceLoss Psi₁ Psi₂ Δ₂ -
        (1 / 2 : ℝ) * a * b *
          Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (Δ₁ - Δ₂)) (Δ₁ - Δ₂) := by
  have hdiff : dtraceHessOp Psi₁ Psi₂ (Δ₁ - Δ₂) =
      dtraceHessOp Psi₁ Psi₂ Δ₁ - dtraceHessOp Psi₁ Psi₂ Δ₂ := by
    rw [sub_eq_add_neg, dtraceHessOp_add, ← neg_one_smul ℝ Δ₂, dtraceHessOp_smul, neg_one_smul,
      ← sub_eq_add_neg]
  have hquad_diff : Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (Δ₁ - Δ₂)) (Δ₁ - Δ₂) =
      Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ₁) Δ₁ -
        2 * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ₁) Δ₂ +
        Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ₂) Δ₂ := by
    rw [hdiff, Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_sub_right,
      frobInner_dtraceHessOp_comm hPsi₁ hPsi₂ Δ₂ Δ₁]
    ring
  rw [dtraceLoss_eq_dtraceHessOp hPsi₁ hPsi₂ (a • Δ₁ + b • Δ₂),
    dtraceLoss_eq_dtraceHessOp hPsi₁ hPsi₂ Δ₁, dtraceLoss_eq_dtraceHessOp hPsi₁ hPsi₂ Δ₂,
    hquad_diff, dtraceHessOp_add, dtraceHessOp_smul, dtraceHessOp_smul,
    Matrix.frobInner_add_left, Matrix.frobInner_add_right, Matrix.frobInner_add_right,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_right, Matrix.frobInner_smul_left,
    Matrix.frobInner_smul_right, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_right, Matrix.frobInner_add_left,
    Matrix.frobInner_smul_left, Matrix.frobInner_smul_left,
    frobInner_dtraceHessOp_comm hPsi₁ hPsi₂ Δ₂ Δ₁]
  have ha2 : a ^ 2 = a - a * b := by
    calc a ^ 2 = a * (a + b) - a * b := by ring
      _ = a - a * b := by rw [hab, mul_one]
  have hb2 : b ^ 2 = b - a * b := by
    calc b ^ 2 = b * (a + b) - a * b := by ring
      _ = b - a * b := by rw [hab, mul_one]
  set q11 := Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ₁) Δ₁
  set q12 := Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ₁) Δ₂
  set q22 := Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ₂) Δ₂
  calc (1 / 2 : ℝ) * (a * (a * q11) + a * (b * q12) + (b * (a * q12) + b * (b * q22))) -
      (a * Matrix.frobInner Δ₁ (Psi₁ - Psi₂) + b * Matrix.frobInner Δ₂ (Psi₁ - Psi₂))
    _ = (1 / 2 : ℝ) * (a ^ 2 * q11 + 2 * a * b * q12 + b ^ 2 * q22) -
        (a * Matrix.frobInner Δ₁ (Psi₁ - Psi₂) + b * Matrix.frobInner Δ₂ (Psi₁ - Psi₂)) := by ring
    _ = a * ((1 / 2 : ℝ) * q11 - Matrix.frobInner Δ₁ (Psi₁ - Psi₂)) +
        b * ((1 / 2 : ℝ) * q22 - Matrix.frobInner Δ₂ (Psi₁ - Psi₂)) -
        (1 / 2 : ℝ) * a * b * (q11 - 2 * q12 + q22) := by
      rw [ha2, hb2]
      ring

/-- When `Ψ₁, Ψ₂ ≻= 0`, the Kronecker Hessian matrix `dtraceHessMatrix Psi₁ Psi₂` is positive
semidefinite. -/
theorem posSemidef_dtraceHessMatrix {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) :
    (dtraceHessMatrix Psi₁ Psi₂).PosSemidef := by
  rw [dtraceHessMatrix_def]
  exact ((hPsi₁.kronecker hPsi₂).add (hPsi₂.kronecker hPsi₁)).smul (by norm_num)

/-- When `Ψ₁, Ψ₂ ≻ 0`, the Kronecker Hessian matrix `dtraceHessMatrix Psi₁ Psi₂` is strictly
positive definite. -/
theorem posDef_dtraceHessMatrix {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosDef) (hPsi₂ : Psi₂.PosDef) :
    (dtraceHessMatrix Psi₁ Psi₂).PosDef := by
  rw [dtraceHessMatrix_def]
  exact ((hPsi₁.kronecker hPsi₂).add_posSemidef (hPsi₂.kronecker hPsi₁).posSemidef).smul
    (by norm_num : (0 : ℝ) < 1 / 2)

/-- High-dimensional Hessian rank deficiency: when `n₁ < p`, `SigmaX₁` is positive definite, and
`Ψ₂` is symmetric, the sample-based Kronecker Hessian `dtraceHessMatrix Ψ̂₁ Ψ₂` is never positive
definite (for `x ≠ 0` in `Ker(Ψ̂₁)`, the rank-one matrix `x xᵀ ≠ 0` lies in `Ker(H)`). -/
theorem not_posDef_dtraceHessMatrix_of_lt {p n₁ : ℕ} (hnp : n₁ < p)
    {SigmaX₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ} (hSigma₁ : SigmaX₁.PosDef) (hPsi₂ : Psi₂.IsSymm)
    (Y₁ : Fin n₁ → Fin p → ℝ) :
    ¬ (dtraceHessMatrix (whitenedInvSqrtEst (Matrix.covSqrt SigmaX₁) (sampleCov Y₁)) Psi₂).PosDef :=
  fun hH ↦ by
  set S₁ := sampleCov Y₁
  set Q₁ := Matrix.covSqrt S₁
  set M₁ := Matrix.covSqrt SigmaX₁
  set Psi₁ := whitenedInvSqrtEst M₁ S₁
  obtain ⟨u, hu_ne, hu0⟩ := exists_mulVec_sampleCov_eq_zero_of_lt hnp Y₁
  have hQ₁_sym : Q₁ᵀ = Q₁ := Matrix.isSymm_covSqrt S₁
  have hQ₁_sq : Q₁ * Q₁ = S₁ := (posSemidef_sampleCov Y₁).covSqrt_mul_self
  have hQu_dot : (Q₁ *ᵥ u) ⬝ᵥ (Q₁ *ᵥ u) = 0 := by
    calc (Q₁ *ᵥ u) ⬝ᵥ (Q₁ *ᵥ u)
      _ = (u ᵥ* Q₁ᵀ) ⬝ᵥ (Q₁ *ᵥ u) := by rw [Matrix.vecMul_transpose]
      _ = (u ᵥ* Q₁) ⬝ᵥ (Q₁ *ᵥ u) := by rw [hQ₁_sym]
      _ = u ⬝ᵥ (Q₁ *ᵥ (Q₁ *ᵥ u)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u ⬝ᵥ (S₁ *ᵥ u) := by rw [Matrix.mulVec_mulVec, hQ₁_sq]
      _ = 0 := by rw [hu0, dotProduct_zero]
  have hQu0 : Q₁ *ᵥ u = 0 := dotProduct_self_eq_zero.mp hQu_dot
  have hM₁_det : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hSigma₁.posDef_covSqrt.det_pos.ne'
  set x : Fin p → ℝ := M₁ *ᵥ u
  have hx_ne : x ≠ 0 := fun h ↦ hu_ne <| by
    simpa [x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM₁_det] using congrArg (M₁⁻¹ *ᵥ ·) h
  have hPsi₁_x : Psi₁ *ᵥ x = 0 := by
    have hinv_x : M₁⁻¹ *ᵥ x = u := by
      simp [x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM₁_det]
    calc (M₁⁻¹ * Q₁ * M₁⁻¹) *ᵥ x
      _ = M₁⁻¹ *ᵥ (Q₁ *ᵥ (M₁⁻¹ *ᵥ x)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hinv_x, hQu0, Matrix.mulVec_zero]
  set D : Matrix (Fin p) (Fin p) ℝ := Matrix.vecMulVec x x
  have hD_ne : D ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
    intro hD0
    have hii : x i * x i = 0 := by
      simpa [D, Matrix.vecMulVec_apply] using congrFun (congrFun hD0 i) i
    exact hi (mul_self_eq_zero.mp hii)
  have hPsi₁_sym : Psi₁.IsSymm :=
    isSymm_of_posSemidef (posSemidef_whitenedInvSqrtEst (Matrix.isSymm_covSqrt SigmaX₁))
  have hPsi₁_D : Psi₁ * D = 0 := by
    ext i k
    simp only [D, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    calc ∑ l : Fin p, Psi₁ i l * (x l * x k)
      _ = (∑ l : Fin p, Psi₁ i l * x l) * x k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (Psi₁ *ᵥ x) i * x k := rfl
      _ = 0 := by simp [hPsi₁_x]
  have hD_sym : Dᵀ = D := by
    ext i k; simp [D, Matrix.vecMulVec_apply, mul_comm]
  have hD_Psi₁ : D * Psi₁ = 0 := by
    calc D * Psi₁ = (Psi₁ᵀ * Dᵀ)ᵀ := (Matrix.transpose_mul Psi₁ᵀ Dᵀ).symm
      _ = (Psi₁ * D)ᵀ := by rw [hPsi₁_sym.eq, hD_sym]
      _ = 0 := by rw [hPsi₁_D, Matrix.transpose_zero]
  have hmul1 : Psi₁ * D * Psi₂ = 0 := by rw [hPsi₁_D, Matrix.zero_mul]
  have hmul2 : Psi₂ * D * Psi₁ = 0 := by rw [Matrix.mul_assoc, hD_Psi₁, Matrix.mul_zero]
  have hvec_ne : D.vec ≠ 0 := fun h ↦ hD_ne (Matrix.vec_inj.mp (by simpa using h))
  have hHv : dtraceHessMatrix Psi₁ Psi₂ *ᵥ D.vec = 0 := by
    rw [dtraceHessMatrix_mulVec_vec hPsi₁_sym hPsi₂, dtraceHessOp_def, hmul1, hmul2,
      add_zero, smul_zero, Matrix.vec_zero]
  have hpos := hH.dotProduct_mulVec_pos hvec_ne
  rw [hHv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Nonnegativity of `Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E` when `Ψ₁, Ψ₂ ≻= 0`. -/
theorem frobInner_dtraceHessOp_self_nonneg {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) (E : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E := by
  have hH := posSemidef_dtraceHessMatrix hPsi₁ hPsi₂
  rw [Matrix.frobInner_comm, frobInner_eq_dotProduct_vec,
    ← dtraceHessMatrix_mulVec_vec (isSymm_of_posSemidef hPsi₁) (isSymm_of_posSemidef hPsi₂)]
  simpa using hH.dotProduct_mulVec_nonneg E.vec

/-- Strict positivity of `Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E` for `E ≠ 0` when
`Ψ₁, Ψ₂ ≻ 0`. -/
theorem frobInner_dtraceHessOp_self_pos {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosDef) (hPsi₂ : Psi₂.PosDef) {E : Matrix (Fin p) (Fin p) ℝ} (hE : E ≠ 0) :
    0 < Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E := by
  have hH := posDef_dtraceHessMatrix hPsi₁ hPsi₂
  have hEvec : E.vec ≠ 0 := fun h ↦ hE (Matrix.vec_inj.mp (by simpa using h))
  rw [Matrix.frobInner_comm, frobInner_eq_dotProduct_vec,
    ← dtraceHessMatrix_mulVec_vec (isSymm_of_posSemidef hPsi₁.posSemidef)
      (isSymm_of_posSemidef hPsi₂.posSemidef)]
  simpa using hH.dotProduct_mulVec_pos hEvec

/-- Nullspace characterization for positive semidefinite `Ψ₁, Ψ₂ ≻= 0`:
`dtraceHessOp Psi₁ Psi₂ D = 0 ↔ Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ D) D = 0`. -/
theorem dtraceHessOp_eq_zero_iff_frobInner_eq_zero {p : ℕ}
    {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ} (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    (D : Matrix (Fin p) (Fin p) ℝ) :
    dtraceHessOp Psi₁ Psi₂ D = 0 ↔ Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ D) D = 0 := by
  constructor
  · intro h
    rw [h, Matrix.frobInner_zero_left]
  · intro hzero
    have hH := posSemidef_dtraceHessMatrix hPsi₁ hPsi₂
    set M := Matrix.covSqrt (dtraceHessMatrix Psi₁ Psi₂)
    have hMT : Mᵀ = M := Matrix.isSymm_covSqrt _
    have hMM : M * M = dtraceHessMatrix Psi₁ Psi₂ := hH.covSqrt_mul_self
    have hdot : D.vec ⬝ᵥ (dtraceHessMatrix Psi₁ Psi₂ *ᵥ D.vec) = 0 := by
      rwa [dtraceHessMatrix_mulVec_vec (isSymm_of_posSemidef hPsi₁) (isSymm_of_posSemidef hPsi₂),
        ← frobInner_eq_dotProduct_vec, Matrix.frobInner_comm]
    have hMvec : (M *ᵥ D.vec) ⬝ᵥ (M *ᵥ D.vec) = 0 := by
      calc (M *ᵥ D.vec) ⬝ᵥ (M *ᵥ D.vec)
        _ = (D.vec ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ D.vec) := by rw [Matrix.vecMul_transpose]
        _ = (D.vec ᵥ* M) ⬝ᵥ (M *ᵥ D.vec) := by rw [hMT]
        _ = D.vec ⬝ᵥ (M *ᵥ (M *ᵥ D.vec)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = D.vec ⬝ᵥ (dtraceHessMatrix Psi₁ Psi₂ *ᵥ D.vec) := by
          rw [Matrix.mulVec_mulVec, hMM]
        _ = 0 := hdot
    have hMv0 : M *ᵥ D.vec = 0 := dotProduct_self_eq_zero.mp hMvec
    have hHv0 : dtraceHessMatrix Psi₁ Psi₂ *ᵥ D.vec = 0 := by
      rw [← hMM, ← Matrix.mulVec_mulVec, hMv0, Matrix.mulVec_zero]
    rw [dtraceHessMatrix_mulVec_vec (isSymm_of_posSemidef hPsi₁) (isSymm_of_posSemidef hPsi₂)]
      at hHv0
    exact Matrix.vec_inj.mp (by simpa using hHv0)

/-- Convexity of the D-trace loss `Δ ↦ dtraceLoss Psi₁ Psi₂ Δ` on `Set.univ` for all positive
semidefinite `Ψ₁, Ψ₂ ≻= 0`. -/
theorem convexOn_dtraceLoss {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) :
    ConvexOn ℝ Set.univ (dtraceLoss Psi₁ Psi₂) := by
  refine ⟨convex_univ, fun Δ₁ _ Δ₂ _ a b ha hb hab ↦ ?_⟩
  rw [dtraceLoss_convex_comb (isSymm_of_posSemidef hPsi₁) (isSymm_of_posSemidef hPsi₂) Δ₁ Δ₂ hab]
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * b *
      Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (Δ₁ - Δ₂)) (Δ₁ - Δ₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb)
      (frobInner_dtraceHessOp_self_nonneg hPsi₁ hPsi₂ (Δ₁ - Δ₂))
  simp only [smul_eq_mul]
  linarith

/-- First-order gradient vanishing at the population difference `B₂ - B₁`:
`dtraceHessOp B₁⁻¹ B₂⁻¹ (B₂ - B₁) = B₁⁻¹ - B₂⁻¹`. -/
theorem dtraceHessOp_inv_sub_eq {p : ℕ} {B₁ B₂ : Matrix (Fin p) (Fin p) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    dtraceHessOp B₁⁻¹ B₂⁻¹ (B₂ - B₁) = B₁⁻¹ - B₂⁻¹ := by
  have h1 : IsUnit B₁.det := isUnit_iff_ne_zero.mpr hB₁.det_pos.ne'
  have h2 : IsUnit B₂.det := isUnit_iff_ne_zero.mpr hB₂.det_pos.ne'
  have ht1 : B₁⁻¹ * (B₂ - B₁) * B₂⁻¹ = B₁⁻¹ - B₂⁻¹ := by
    calc B₁⁻¹ * (B₂ - B₁) * B₂⁻¹
      _ = B₁⁻¹ * (B₂ * B₂⁻¹) - (B₁⁻¹ * B₁) * B₂⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
      _ = B₁⁻¹ - B₂⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ h2, Matrix.nonsing_inv_mul _ h1,
          Matrix.mul_one, Matrix.one_mul]
  have ht2 : B₂⁻¹ * (B₂ - B₁) * B₁⁻¹ = B₁⁻¹ - B₂⁻¹ := by
    calc B₂⁻¹ * (B₂ - B₁) * B₁⁻¹
      _ = (B₂⁻¹ * B₂) * B₁⁻¹ - B₂⁻¹ * (B₁ * B₁⁻¹) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
      _ = B₁⁻¹ - B₂⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ h2, Matrix.mul_nonsing_inv _ h1,
          Matrix.one_mul, Matrix.mul_one]
  rw [dtraceHessOp_def, ht1, ht2, ← two_smul ℝ (B₁⁻¹ - B₂⁻¹), smul_smul]
  norm_num

/-- For positive definite `B₁, B₂ ≻ 0`, `B₂ - B₁` is the unique global minimizer of
`Δ ↦ dtraceLoss B₁⁻¹ B₂⁻¹ Δ` on `Set.univ`. -/
theorem unique_min_dtraceLoss_inv {p : ℕ} {B₁ B₂ : Matrix (Fin p) (Fin p) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    IsMinOn (dtraceLoss B₁⁻¹ B₂⁻¹) Set.univ (B₂ - B₁) ∧
      (∀ Δ, dtraceLoss B₁⁻¹ B₂⁻¹ Δ ≤ dtraceLoss B₁⁻¹ B₂⁻¹ (B₂ - B₁) → Δ = B₂ - B₁) := by
  have hsym₁ := isSymm_of_posSemidef hB₁.inv.posSemidef
  have hsym₂ := isSymm_of_posSemidef hB₂.inv.posSemidef
  have hexp : ∀ Δ : Matrix (Fin p) (Fin p) ℝ,
      dtraceLoss B₁⁻¹ B₂⁻¹ Δ =
        dtraceLoss B₁⁻¹ B₂⁻¹ (B₂ - B₁) +
          (1 / 2 : ℝ) *
            Matrix.frobInner (dtraceHessOp B₁⁻¹ B₂⁻¹ (Δ - (B₂ - B₁))) (Δ - (B₂ - B₁)) := by
    intro Δ
    conv_lhs => rw [show Δ = (B₂ - B₁) + (Δ - (B₂ - B₁)) by abel]
    rw [dtraceLoss_add hsym₁ hsym₂ (B₂ - B₁) (Δ - (B₂ - B₁)),
      dtraceHessOp_inv_sub_eq hB₁ hB₂, sub_self, Matrix.frobInner_zero_left, add_zero]
  refine ⟨fun Δ _ ↦ ?_, fun Δ hle ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, hexp Δ]
    have hnn := frobInner_dtraceHessOp_self_nonneg hB₁.inv.posSemidef hB₂.inv.posSemidef
      (Δ - (B₂ - B₁))
    linarith
  · by_contra hne
    rw [hexp Δ] at hle
    have hpos := frobInner_dtraceHessOp_self_pos hB₁.inv hB₂.inv (sub_ne_zero.mpr hne)
    linarith

/-- Population-level global optimality and uniqueness of `B₂ - B₁` for `dtraceLoss` evaluated at
the transformed precision square-root matrices induced by `whitenedPotentialLaw B₁ SigmaX₁` and
`whitenedPotentialLaw B₂ SigmaX₂`. -/
theorem unique_min_dtraceLoss_population {p : ℕ}
    {B₁ B₂ SigmaX₁ SigmaX₂ : Matrix (Fin p) (Fin p) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hSigma₁ : SigmaX₁.PosDef) (hSigma₂ : SigmaX₂.PosDef) :
    let Psi₁ := whitenedInvSqrtEst (Matrix.covSqrt SigmaX₁)
      (TauCeti.covMatrix (whitenedPotentialLaw B₁ SigmaX₁))
    let Psi₂ := whitenedInvSqrtEst (Matrix.covSqrt SigmaX₂)
      (TauCeti.covMatrix (whitenedPotentialLaw B₂ SigmaX₂))
    IsMinOn (dtraceLoss Psi₁ Psi₂) Set.univ (B₂ - B₁) ∧
      (∀ Δ, dtraceLoss Psi₁ Psi₂ Δ ≤ dtraceLoss Psi₁ Psi₂ (B₂ - B₁) → Δ = B₂ - B₁) := by
  dsimp only
  rw [population_whitenedInvSqrtEst_eq_inv hB₁ hSigma₁,
    population_whitenedInvSqrtEst_eq_inv hB₂ hSigma₂]
  exact unique_min_dtraceLoss_inv hB₁ hB₂

end DTraceLossSection

end Papers.arxiv_2302_00002
