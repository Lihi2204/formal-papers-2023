module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SchurMultiplier
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Moments.SubgaussianCovariance

import Mathlib.Probability.Independence.Integration

/-!
# Robust Covariance Estimation with Missing Values and Cell-Wise Contamination: Core Definitions

Core matrix operators, effective rank, empirical and debiased MCAR/MAR covariance estimators, and
population covariance identities under missingness and cell-wise contamination (including the
repaired sign in the contamination correction formula and its explicit `p = 1` counterexample) for
`arXiv:2306.00752v1`, proved under standard Lean axioms.

## Main declarations

* **Matrix operators & effective rank**: `outerProd`, `outerProd_def`, `outerProd_apply`,
  `outerProd_self_isSymm`, `outerProd_self_posSemidef`, `trace_outerProd_self`,
  `outerProd_toEuclideanLin_inner`, `diagPart`, `diagPart_def`, `diagPart_apply_diag`,
  `diagPart_apply_ne`, `offDiag`, `offDiag_def`, `offDiag_eq_offDiagPart`, `offDiag_apply_diag`,
  `offDiag_apply_ne`, `diagPart_add_offDiag`, `l2_opNorm_diagPart_le`, `l2_opNorm_offDiag_le`,
  `hadamardVec`, `hadamardVec_def`, `hadamardVec_apply`, `outerProd_hadamardVec`,
  `effectiveRank`, `effectiveRank_def`, `effectiveRank_eq_intrinsicDim`,
  `effectiveRank_nonneg_of_posSemidef`, `effectiveRank_le_rank_of_posSemidef`,
  `effectiveRank_eq_integral_norm_sq_div_norm`, `psdEffectiveRankClass`,
  `psdEffectiveRankClass_def`, `mem_psdEffectiveRankClass`.
* **Estimators**: `sampleCov`, `sampleCov_def`, `mcarDebias`, `mcarDebias_def`, `mcarDebias_apply`,
  `mcarCovEst`, `mcarCovEst_def`, `marDebias`, `marDebias_def`, `marDebias_apply`, `marCovEst`,
  `marCovEst_def`, `marDebias_const_eq_mcarDebias`, `mcarDebias_sub_eq`,
  `l2_opNorm_mcarDebias_sub_le`, `l2_opNorm_marDebias_sub_le`.
* **Population formulas**: `mcarObs`, `mcarObs_def`, `mcarObs_apply`, `contaminatedObs`,
  `contaminatedObs_def`, `contaminatedObs_apply`, `covMatrix_marObs`, `marDebias_covMatrix_marObs`,
  `mcarDebias_covMatrix_mcarObs`, `covMatrix_contaminatedObs`,
  `mcarDebias_covMatrix_contaminatedObs`, `covMatrix_eq_mcarDebias_sub_contaminatedObs`,
  `mcarDebias_contaminated_sign_erratum_counterexample`,
  `l2_opNorm_mcarCovEst_sub_le_contaminated`.

## Source correspondence

* `\label{eqn:missing_values}`, `\label{eqn:contaminated}`: `mcarObs`, `contaminatedObs`.
* `\label{eqn:mvcorrection}`, `\label{eq:debiased_Covest}`, `\label{eq:corr_hetero}`:
  `sampleCov`, `mcarDebias`, `mcarCovEst`, `marDebias`, `marCovEst`,
  `mcarDebias_covMatrix_mcarObs`, `marDebias_covMatrix_marObs`.
* `\label{sec:missing_values}`: `effectiveRank`, `psdEffectiveRankClass`,
  `effectiveRank_nonneg_of_posSemidef`, `effectiveRank_le_rank_of_posSemidef`,
  `effectiveRank_eq_integral_norm_sq_div_norm`.
* Appendix F.1 (`\label{def:psinorm}`, `main.tex:719-723`, `\label{def:subgaussian}`):
  re-exports `ProbabilityTheory.psiOrliczNorm`, `ProbabilityTheory.vecPsiOrliczNorm`, and
  `ProbabilityTheory.IsSubgaussianCovVec` via
  `PaperLib.Probability.Moments.SubgaussianCovariance`.
* `\label{eq:decomp-first}`: `l2_opNorm_marDebias_sub_le`, `l2_opNorm_mcarDebias_sub_le`.
* Appendix H.1 (`\label{proof:formula_contaminated}`): `covMatrix_contaminatedObs`,
  `mcarDebias_covMatrix_contaminatedObs`, `covMatrix_eq_mcarDebias_sub_contaminatedObs`,
  `mcarDebias_contaminated_sign_erratum_counterexample`,
  `l2_opNorm_mcarCovEst_sub_le_contaminated`.

## Formalization notes

* **Sign discrepancy in Appendix H.1**: `\label{proof:formula_contaminated}` (`main.tex:1377`)
  prints `+ (\varepsilon (1 - \delta) / \delta) \Lambda` on the right-hand side for `\Sigma`,
  whereas the preceding coordinatewise step (`main.tex:1371`) gives a minus sign
  (`covMatrix_eq_mcarDebias_sub_contaminatedObs`); the printed plus sign is refuted in
  `mcarDebias_contaminated_sign_erratum_counterexample`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Matrix operators and effective rank -/

section MatrixOperators

variable {p : ℕ}

/-- Outer product `x ⊗ y = x yᵀ` of two Euclidean vectors `x, y ∈ EuclideanSpace ℝ (Fin p)`. -/
def outerProd (x y : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ x j * y k

lemma outerProd_def (x y : EuclideanSpace ℝ (Fin p)) :
    outerProd x y = Matrix.of fun j k ↦ x j * y k := by rfl

@[simp, grind =] lemma outerProd_apply (x y : EuclideanSpace ℝ (Fin p)) (j k : Fin p) :
    outerProd x y j k = x j * y k := by rfl

/-- The self outer product `outerProd x x` is symmetric. -/
theorem outerProd_self_isSymm (x : EuclideanSpace ℝ (Fin p)) : (outerProd x x).IsSymm := by
  ext j k; simp [mul_comm]

/-- The self outer product `outerProd x x` is positive semidefinite. -/
theorem outerProd_self_posSemidef (x : EuclideanSpace ℝ (Fin p)) : (outerProd x x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (outerProd_self_isSymm x)) fun v ↦ ?_
  have hq : star v ⬝ᵥ outerProd x x *ᵥ v = (∑ j : Fin p, v j * x j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, outerProd_apply, star_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hq]; exact sq_nonneg (∑ j : Fin p, v j * x j)

/-- The trace of `outerProd x x` equals the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp, grind =] theorem trace_outerProd_self (x : EuclideanSpace ℝ (Fin p)) :
    (outerProd x x).trace = ‖x‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq]

/-- Bilinear evaluation `⟪u, (outerProd x y).toEuclideanLin v⟫ = ⟪x, u⟫ * ⟪y, v⟫`. -/
theorem outerProd_toEuclideanLin_inner (x y u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, (outerProd x y).toEuclideanLin v⟫ = ⟪x, u⟫ * ⟪y, v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, outerProd_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Diagonal part `diag(A)` of a square real matrix `A`. -/
def diagPart (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (Matrix.diag A)

lemma diagPart_def (A : Matrix (Fin p) (Fin p) ℝ) :
    diagPart A = Matrix.diagonal (Matrix.diag A) := by rfl

@[simp, grind =] lemma diagPart_apply_diag (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    diagPart A j j = A j j := by simp [diagPart_def]

@[simp, grind =] lemma diagPart_apply_ne (A : Matrix (Fin p) (Fin p) ℝ) {j k : Fin p} (h : j ≠ k) :
    diagPart A j k = 0 := by simp [diagPart_def, Matrix.diagonal_apply_ne _ h]

/-- Off-diagonal part `off(A) = A - diag(A)` of a square real matrix `A`. -/
def offDiag (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := A - diagPart A

lemma offDiag_def (A : Matrix (Fin p) (Fin p) ℝ) : offDiag A = A - diagPart A := by rfl

/-- `offDiag A` coincides with `Matrix.offDiagPart A`. -/
theorem offDiag_eq_offDiagPart (A : Matrix (Fin p) (Fin p) ℝ) : offDiag A = A.offDiagPart := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [offDiag_def]
  · simp [offDiag_def, hjk]

@[simp, grind =] lemma offDiag_apply_diag (A : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    offDiag A j j = 0 := by simp [offDiag_def]

@[simp, grind =] lemma offDiag_apply_ne (A : Matrix (Fin p) (Fin p) ℝ) {j k : Fin p} (h : j ≠ k) :
    offDiag A j k = A j k := by simp [offDiag_def, h]

/-- Splitting `A` into its diagonal and off-diagonal parts: `diagPart A + offDiag A = A`. -/
theorem diagPart_add_offDiag (A : Matrix (Fin p) (Fin p) ℝ) : diagPart A + offDiag A = A := by
  rw [offDiag_def, add_sub_cancel]

/-- Contraction bound `‖diagPart A‖ ≤ ‖A‖` in the Euclidean operator norm. -/
theorem l2_opNorm_diagPart_le (A : Matrix (Fin p) (Fin p) ℝ) : ‖diagPart A‖ ≤ ‖A‖ := by
  rw [diagPart_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun j ↦ Matrix.norm_apply_le_l2_opNorm A j j

/-- Off-diagonal operator-norm bound `‖offDiag A‖ ≤ 2 * ‖A‖`. -/
theorem l2_opNorm_offDiag_le (A : Matrix (Fin p) (Fin p) ℝ) : ‖offDiag A‖ ≤ 2 * ‖A‖ := by
  rw [offDiag_def]; linarith [norm_sub_le A (diagPart A), l2_opNorm_diagPart_le A]

/-- Entrywise (Hadamard) product of two vectors in `EuclideanSpace ℝ (Fin p)`. -/
def hadamardVec (u v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ u j * v j

lemma hadamardVec_def (u v : EuclideanSpace ℝ (Fin p)) :
    hadamardVec u v = WithLp.toLp 2 fun j ↦ u j * v j := by rfl

@[simp, grind =] lemma hadamardVec_apply (u v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    hadamardVec u v j = u j * v j := by rfl

/-- Outer product of entrywise products factors as `outerProd d d' ⊙ outerProd x y`. -/
theorem outerProd_hadamardVec (d d' x y : EuclideanSpace ℝ (Fin p)) :
    outerProd (hadamardVec d x) (hadamardVec d' y) = outerProd d d' ⊙ outerProd x y := by
  ext j k; simp only [outerProd_apply, hadamardVec_apply, Matrix.hadamard_apply]; ring

/-- Effective rank `r(S) = tr(S) / ‖S‖` (`Matrix.intrinsicDim S`, `0` at `S = 0`). -/
def effectiveRank (S : Matrix (Fin p) (Fin p) ℝ) : ℝ := S.intrinsicDim

lemma effectiveRank_def (S : Matrix (Fin p) (Fin p) ℝ) : effectiveRank S = S.intrinsicDim := by rfl

@[simp, grind =] lemma effectiveRank_eq_intrinsicDim (S : Matrix (Fin p) (Fin p) ℝ) :
    effectiveRank S = S.intrinsicDim := by rfl

/-- The effective rank of a positive-semidefinite matrix is nonnegative. -/
theorem effectiveRank_nonneg_of_posSemidef {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    0 ≤ effectiveRank S := hS.intrinsicDim_nonneg

/-- For every positive-semidefinite matrix `S`, `effectiveRank S ≤ S.rank`. -/
theorem effectiveRank_le_rank_of_posSemidef {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    effectiveRank S ≤ (S.rank : ℝ) := by
  by_cases hS0 : S = 0
  · subst hS0; simp
  · have hH := hS.isHermitian
    rw [effectiveRank_def, Matrix.intrinsicDim_def, div_le_iff₀ (norm_pos_iff.mpr hS0),
      hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p ↦ hH.eigenvalues i ≠ 0),
      Finset.sum_eq_zero fun j hj ↦ not_not.mp (Finset.mem_filter.mp hj).2, add_zero]
    exact (Finset.sum_le_sum fun j _ ↦
      hS.lambdaMax_eq_norm ▸ hH.le_lambdaMax_eigenvalues j).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])

/-- For zero-mean `L²` vector `X`, `effectiveRank (covMatrix (μ.map X)) = (∫ ‖X‖ ^ 2 ∂μ) / ‖Σ‖`. -/
theorem effectiveRank_eq_integral_norm_sq_div_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    effectiveRank (TauCeti.covMatrix (μ.map X)) =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) / ‖TauCeti.covMatrix (μ.map X)‖ := by
  rw [effectiveRank_def, Matrix.intrinsicDim_def, integral_norm_sq_eq_trace_covMatrix hX hmean]

/-- Class `C_{r̄}` of `p × p` positive-semidefinite matrices with effective rank at most `rBar`. -/
def psdEffectiveRankClass (p : ℕ) (rBar : ℝ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {S | S.PosSemidef ∧ effectiveRank S ≤ rBar}

lemma psdEffectiveRankClass_def (p : ℕ) (rBar : ℝ) :
    psdEffectiveRankClass p rBar = {S | S.PosSemidef ∧ effectiveRank S ≤ rBar} := by rfl

@[simp, grind =] lemma mem_psdEffectiveRankClass {rBar : ℝ} {S : Matrix (Fin p) (Fin p) ℝ} :
    S ∈ psdEffectiveRankClass p rBar ↔ S.PosSemidef ∧ effectiveRank S ≤ rBar := by rfl

end MatrixOperators

/-! ### Section 2: Empirical and debiased covariance estimators -/

section Estimators

variable {p n : ℕ}

/-- Classical empirical covariance `n⁻¹ ∑ i, Y i ⊗ Y i`. -/
def sampleCov (Y : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, outerProd (Y i) (Y i)

lemma sampleCov_def (Y : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCov Y = (n : ℝ)⁻¹ • ∑ i : Fin n, outerProd (Y i) (Y i) := by rfl

/-- Homogeneous MCAR debiasing operator `M ↦ δ⁻² M + (δ⁻¹ - δ⁻²) diag(M)`. -/
def mcarDebias (δ : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  δ⁻¹ ^ 2 • M + (δ⁻¹ - δ⁻¹ ^ 2) • diagPart M

lemma mcarDebias_def (δ : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    mcarDebias δ M = δ⁻¹ ^ 2 • M + (δ⁻¹ - δ⁻¹ ^ 2) • diagPart M := by rfl

@[simp, grind =] lemma mcarDebias_apply (δ : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) (j k : Fin p) :
    mcarDebias δ M j k = if j = k then δ⁻¹ * M j k else δ⁻¹ ^ 2 * M j k := by
  by_cases hjk : j = k
  · subst hjk; simp only [mcarDebias_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagPart_apply_diag, ↓reduceIte]; ring
  · simp [mcarDebias_def, hjk]

/-- Debiased MCAR covariance estimator `mcarDebias δ (sampleCov Y)`. -/
def mcarCovEst (δ : ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  mcarDebias δ (sampleCov Y)

lemma mcarCovEst_def (δ : ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin p)) :
    mcarCovEst δ Y = mcarDebias δ (sampleCov Y) := by rfl

/-- Heterogeneous MAR debiasing operator `Δ_inv ⊙ M + (diag(δ_inv) - Δ_inv) ⊙ diag(M)`. -/
def marDebias (δ : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.of fun j k ↦ (δ j)⁻¹ * (δ k)⁻¹) ⊙ M +
    (Matrix.diagonal (fun j ↦ (δ j)⁻¹) - Matrix.of fun j k ↦ (δ j)⁻¹ * (δ k)⁻¹) ⊙ diagPart M

lemma marDebias_def (δ : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    marDebias δ M = (Matrix.of fun j k ↦ (δ j)⁻¹ * (δ k)⁻¹) ⊙ M +
      (Matrix.diagonal (fun j ↦ (δ j)⁻¹) - Matrix.of fun j k ↦ (δ j)⁻¹ * (δ k)⁻¹) ⊙ diagPart M := by
  rfl

@[simp, grind =]
lemma marDebias_apply (δ : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) (j k : Fin p) :
    marDebias δ M j k = if j = k then (δ j)⁻¹ * M j k else (δ j)⁻¹ * (δ k)⁻¹ * M j k := by
  by_cases hjk : j = k
  · subst hjk; simp only [marDebias_def, Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.diagonal_apply_eq, diagPart_apply_diag, ↓reduceIte]; ring
  · simp [marDebias_def, hjk]

/-- Debiased MAR covariance estimator `marDebias δ (sampleCov Y)`. -/
def marCovEst (δ : Fin p → ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  marDebias δ (sampleCov Y)

lemma marCovEst_def (δ : Fin p → ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin p)) :
    marCovEst δ Y = marDebias δ (sampleCov Y) := by rfl

/-- Constant observation probabilities reduce `marDebias` to `mcarDebias`. -/
theorem marDebias_const_eq_mcarDebias (δ₀ : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    marDebias (fun _ ↦ δ₀) M = mcarDebias δ₀ M := by
  ext j k; by_cases hjk : j = k <;> simp [hjk, sq]

/-- Exact diagonal/off-diagonal decomposition of `mcarDebias δ M - mcarDebias δ N`. -/
theorem mcarDebias_sub_eq (δ : ℝ) (M N : Matrix (Fin p) (Fin p) ℝ) :
    mcarDebias δ M - mcarDebias δ N = δ⁻¹ ^ 2 • offDiag (M - N) + δ⁻¹ • diagPart (M - N) := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp only [Matrix.sub_apply, mcarDebias_apply, ↓reduceIte, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, offDiag_apply_diag, mul_zero, zero_add,
      diagPart_apply_diag]; ring
  · simp only [Matrix.sub_apply, mcarDebias_apply, hjk, ↓reduceIte, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [offDiag_apply_ne _ hjk, diagPart_apply_ne _ hjk, Matrix.sub_apply]; ring

/-- Operator-norm Lipschitz bound `‖mcarDebias δ M - mcarDebias δ N‖ ≤ 2 * δ⁻¹ ^ 2 * ‖M - N‖`
for `0 < δ ≤ 1`. -/
theorem l2_opNorm_mcarDebias_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M N : Matrix (Fin p) (Fin p) ℝ) :
    ‖mcarDebias δ M - mcarDebias δ N‖ ≤ 2 * δ⁻¹ ^ 2 * ‖M - N‖ := by
  have h1_le : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
  have hdiff : mcarDebias δ M - mcarDebias δ N =
      δ⁻¹ ^ 2 • (M - N) + (δ⁻¹ - δ⁻¹ ^ 2) • diagPart (M - N) := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [mcarDebias_def]; ring
    · simp [mcarDebias_def, hjk]; ring
  rw [hdiff]
  have htri := norm_add_le (δ⁻¹ ^ 2 • (M - N)) ((δ⁻¹ - δ⁻¹ ^ 2) • diagPart (M - N))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    show |δ⁻¹ - δ⁻¹ ^ 2| = δ⁻¹ ^ 2 - δ⁻¹ by
      rw [abs_of_nonpos (by nlinarith : δ⁻¹ - δ⁻¹ ^ 2 ≤ 0)]; ring] at htri
  linarith [mul_le_mul_of_nonneg_left (l2_opNorm_diagPart_le (M - N))
      (by nlinarith : 0 ≤ δ⁻¹ ^ 2 - δ⁻¹),
    mul_nonneg (inv_nonneg.mpr hδ0.le) (norm_nonneg (M - N))]

/-- Heterogeneous Hadamard-Schur bound (`0 < δ_min ≤ δ j`):
`‖marDebias δ M - marDebias δ N‖ ≤ δ_min⁻¹ ^ 2 * ‖offDiag (M - N)‖ +
δ_min⁻¹ * ‖diagPart (M - N)‖`. -/
theorem l2_opNorm_marDebias_sub_le {δ : Fin p → ℝ} {δ_min : ℝ} (hδmin : 0 < δ_min)
    (hδ : ∀ j, δ_min ≤ δ j) (M N : Matrix (Fin p) (Fin p) ℝ) :
    ‖marDebias δ M - marDebias δ N‖ ≤
      δ_min⁻¹ ^ 2 * ‖offDiag (M - N)‖ + δ_min⁻¹ * ‖diagPart (M - N)‖ := by
  let v : Fin p → ℝ := fun j ↦ (δ j)⁻¹
  have hv_norm : ‖v‖ ≤ δ_min⁻¹ :=
    (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδmin.le)).mpr fun j ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hδmin (hδ j)))]
      exact inv_anti₀ hδmin (hδ j)
  have hsplit : marDebias δ M - marDebias δ N =
      Matrix.vecMulVec v v ⊙ offDiag (M - N) + Matrix.diagonal v * diagPart (M - N) := by
    ext j k; by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.sub_apply, marDebias_apply, ↓reduceIte, Matrix.add_apply,
        Matrix.hadamard_apply, offDiag_apply_diag, mul_zero, zero_add, Matrix.diagonal_mul,
        diagPart_apply_diag, v]; ring
    · simp only [Matrix.sub_apply, marDebias_apply, hjk, ↓reduceIte, Matrix.add_apply,
        Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.diagonal_mul, v]
      rw [offDiag_apply_ne _ hjk, diagPart_apply_ne _ hjk, Matrix.sub_apply]; ring
  rw [hsplit]
  have hsq : ‖v‖ * ‖v‖ ≤ δ_min⁻¹ ^ 2 := by
    rw [sq]; exact mul_le_mul hv_norm hv_norm (norm_nonneg v) (inv_nonneg.mpr hδmin.le)
  have h1 : ‖Matrix.vecMulVec v v ⊙ offDiag (M - N)‖ ≤ δ_min⁻¹ ^ 2 * ‖offDiag (M - N)‖ :=
    (Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ((Matrix.schurMultiplierNorm_vecMulVec_le v v).trans hsq)
        (norm_nonneg _))
  have h2 : ‖Matrix.diagonal v * diagPart (M - N)‖ ≤ δ_min⁻¹ * ‖diagPart (M - N)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (Matrix.l2_opNorm_diagonal v ▸ mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Estimators

/-! ### Section 3: Population MCAR, MAR, and cell-wise contamination covariance formulas -/

section PopulationFormulas

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- Observation model under MCAR/MAR missingness: `Y^(j) = d^(j) X^(j)`. -/
def mcarObs (d X : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) := hadamardVec d X

lemma mcarObs_def (d X : EuclideanSpace ℝ (Fin p)) : mcarObs d X = hadamardVec d X := by rfl

@[simp, grind =] lemma mcarObs_apply (d X : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    mcarObs d X j = d j * X j := by rfl

/-- Observation model under missing values and cell-wise contamination:
`Y^(j) = d^(j) X^(j) + (1 - d^(j)) e^(j) ξ^(j)`. -/
def contaminatedObs (d e X ξ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ d j * X j + (1 - d j) * e j * ξ j

lemma contaminatedObs_def (d e X ξ : EuclideanSpace ℝ (Fin p)) :
    contaminatedObs d e X ξ = WithLp.toLp 2 fun j ↦ d j * X j + (1 - d j) * e j * ξ j := by rfl

@[simp, grind =] lemma contaminatedObs_apply (d e X ξ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    contaminatedObs d e X ξ j = d j * X j + (1 - d j) * e j * ξ j := by rfl

private lemma proj_meas (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma memLp_coord {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (j : Fin p) : MemLp (fun ω ↦ X ω j) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX

private lemma integral_coord_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (j : Fin p) :
    ∫ ω, X ω j ∂μ = 0 := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, hmean, map_zero] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hX.integrable one_le_two)

private lemma memLp_of_coord_memLp {μ : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin p)}
    (hY : ∀ j : Fin p, MemLp (fun ω ↦ Y ω j) 2 μ) : MemLp Y 2 μ := by
  have hmeas : AEStronglyMeasurable Y μ := by
    have hpi := AEMeasurable.of_eval fun j : Fin p ↦ (hY j).aestronglyMeasurable.aemeasurable
    rw [show Y = fun ω ↦ WithLp.toLp 2 (fun j : Fin p ↦ Y ω j) by ext ω j; rfl]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp_aemeasurable
      hpi).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas,
    show (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ ∑ j : Fin p, (Y ω j) ^ 2 from funext fun ω ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hY j).integrable_sq

private lemma memLp_bounded_mul {μ : Measure Ω} {b f : Ω → ℝ} {C : ℝ}
    (hb_m : AEStronglyMeasurable b μ) (hb_le : ∀ᵐ ω ∂μ, |b ω| ≤ C)
    (hf : MemLp f 2 μ) : MemLp (fun ω ↦ b ω * f ω) 2 μ := by
  refine (hf.const_mul (max C 0)).mono (hb_m.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb_le] with ω hω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left _ _)) (abs_nonneg _)

private lemma abs_le_one_of_mem_zero_one {x : ℝ} (hx : x = 0 ∨ x = 1) : |x| ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma sq_eq_self_of_mem_zero_one {x : ℝ} (hx : x = 0 ∨ x = 1) : x * x = x := by
  rcases hx with rfl | rfl <;> norm_num

private lemma integral_vec_eq_zero_of_coords {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : MemLp Y 2 μ)
    (hcoord : ∀ j : Fin p, ∫ ω, Y ω j ∂μ = 0) : ∫ ω, Y ω ∂μ = 0 := by
  ext j; simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.zero_apply, hcoord j] using
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY.integrable one_le_two)).symm

private lemma integral_bernoulli_mul_signal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d X : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ}
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0)
    (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j k : Fin p) :
    ∫ ω, (d ω j * X ω j) * (d ω k * X ω k) ∂μ =
      if j = k then δ j * TauCeti.covMatrix (μ.map X) j j
      else δ j * δ k * TauCeti.covMatrix (μ.map X) j k := by
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have hprod : IndepFun (fun ω ↦ d ω j * d ω k) (fun ω ↦ X ω j * X ω k) μ :=
    hd_indepX.comp ((proj_meas j).mul (proj_meas k)) ((proj_meas j).mul (proj_meas k))
  rw [show (fun ω ↦ (d ω j * X ω j) * (d ω k * X ω k)) =
        fun ω ↦ (d ω j * d ω k) * (X ω j * X ω k) by ext ω; ring,
    hprod.integral_fun_mul_eq_mul_integral ((hd_m j).mul (hd_m k)).aestronglyMeasurable
      ((memLp_coord hX j).aestronglyMeasurable.mul (memLp_coord hX k).aestronglyMeasurable),
    ← covMatrix_map_apply_eq_integral_mul hX hXmean j k]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    rw [integral_congr_ae ((hd_bool j).mono fun _ h ↦ sq_eq_self_of_mem_zero_one h), hd_mean j]
  · simp only [hjk, ↓reduceIte]
    rw [(hd_iIndep.indepFun hjk).integral_fun_mul_eq_mul_integral
      (hd_m j).aestronglyMeasurable (hd_m k).aestronglyMeasurable, hd_mean j, hd_mean k]

/-- **Population covariance under MAR missingness**: if `X` is a zero-mean `L²` random vector with
covariance `Σ = TauCeti.covMatrix (μ.map X)` and `d` has independent `{0, 1}`-valued coordinates
with means `δ j`, independent of `X`, then the covariance matrix `Σ^Y` of `Y = mcarObs d X` has
diagonal entries `δ j * Σ j j` and off-diagonal entries `δ j * δ k * Σ j k`. -/
theorem covMatrix_marObs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ}
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0)
    (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j k : Fin p) :
    TauCeti.covMatrix (μ.map (fun ω ↦ mcarObs (d ω) (X ω))) j k =
      if j = k then δ j * TauCeti.covMatrix (μ.map X) j j
      else δ j * δ k * TauCeti.covMatrix (μ.map X) j k := by
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have hY_memLp : MemLp (fun ω ↦ mcarObs (d ω) (X ω)) 2 μ := memLp_of_coord_memLp fun r ↦
    memLp_bounded_mul (hd_m r).aestronglyMeasurable
      ((hd_bool r).mono fun _ h ↦ abs_le_one_of_mem_zero_one h) (memLp_coord hX r)
  have hY_mean : ∫ ω, mcarObs (d ω) (X ω) ∂μ = 0 :=
    integral_vec_eq_zero_of_coords hY_memLp fun r ↦ by
      have hind : IndepFun (fun ω ↦ d ω r) (fun ω ↦ X ω r) μ :=
        hd_indepX.comp (proj_meas r) (proj_meas r)
      rw [show (fun ω ↦ mcarObs (d ω) (X ω) r) = fun ω ↦ d ω r * X ω r by rfl,
        hind.integral_fun_mul_eq_mul_integral (hd_m r).aestronglyMeasurable
          (memLp_coord hX r).aestronglyMeasurable, integral_coord_zero hX hXmean r, mul_zero]
  rw [covMatrix_map_apply_eq_integral_mul hY_memLp hY_mean j k]
  exact integral_bernoulli_mul_signal hX hXmean hd_meas hd_indepX hd_iIndep hd_bool hd_mean j k

/-- **Unbiasedness of MAR debiasing**: if `∀ j, δ j ≠ 0`, then
`marDebias δ (TauCeti.covMatrix (μ.map (fun ω ↦ mcarObs (d ω) (X ω)))) =
TauCeti.covMatrix (μ.map X)`. -/
theorem marDebias_covMatrix_marObs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ} (hδ : ∀ j, δ j ≠ 0)
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0) (hd_meas : Measurable d)
    (hd_indepX : IndepFun d X μ) (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) :
    marDebias δ (TauCeti.covMatrix (μ.map (fun ω ↦ mcarObs (d ω) (X ω)))) =
      TauCeti.covMatrix (μ.map X) := by
  ext j k
  rw [marDebias_apply, covMatrix_marObs hX hXmean hd_meas hd_indepX hd_iIndep hd_bool hd_mean j k]
  by_cases hjk : j = k
  · subst hjk; simp [hδ j]
  · simp only [hjk, ↓reduceIte]; field_simp [hδ j, hδ k]

/-- **Unbiasedness of MCAR debiasing**: specialization of `marDebias_covMatrix_marObs` to a
constant observation probability `δ ≠ 0`. -/
theorem mcarDebias_covMatrix_mcarObs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {δ : ℝ} (hδ : δ ≠ 0) (hX : MemLp X 2 μ)
    (hXmean : ∫ ω, X ω ∂μ = 0) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) :
    mcarDebias δ (TauCeti.covMatrix (μ.map (fun ω ↦ mcarObs (d ω) (X ω)))) =
      TauCeti.covMatrix (μ.map X) := by
  rw [← marDebias_const_eq_mcarDebias]
  exact marDebias_covMatrix_marObs (fun _ ↦ hδ) hX hXmean hd_meas hd_indepX hd_iIndep hd_bool
    hd_mean

private lemma integral_contaminated_noise_term {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ d e : Ω → EuclideanSpace ℝ (Fin p)} {δ ε : ℝ}
    (hξ : MemLp ξ 2 μ) (hξmean : ∫ ω, ξ ω ∂μ = 0)
    (hΛ_diag : ∀ j k : Fin p, j ≠ k → TauCeti.covMatrix (μ.map ξ) j k = 0)
    (hd_meas : Measurable d) (he_meas : Measurable e)
    (hind_de_ξ : IndepFun (fun ω ↦ (d ω, e ω)) ξ μ) (hind_d_e : IndepFun d e μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) (he_mean : ∀ j, ∫ ω, e ω j ∂μ = ε) (j k : Fin p) :
    ∫ ω, ((1 - d ω j) * e ω j * ξ ω j) * ((1 - d ω k) * e ω k * ξ ω k) ∂μ =
      if j = k then (ε * (1 - δ)) * TauCeti.covMatrix (μ.map ξ) j j else 0 := by
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have he_m (r : Fin p) : Measurable (fun ω ↦ e ω r) := (proj_meas r).comp he_meas
  have hφ : Measurable (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      (1 - q.1 j) * (1 - q.1 k) * (q.2 j * q.2 k)) :=
    ((measurable_const.sub ((proj_meas j).comp measurable_fst)).mul
      (measurable_const.sub ((proj_meas k).comp measurable_fst))).mul
      (((proj_meas j).comp measurable_snd).mul ((proj_meas k).comp measurable_snd))
  have hprod : IndepFun (fun ω ↦ (1 - d ω j) * (1 - d ω k) * (e ω j * e ω k))
      (fun ω ↦ ξ ω j * ξ ω k) μ := hind_de_ξ.comp hφ ((proj_meas j).mul (proj_meas k))
  rw [show (fun ω ↦ ((1 - d ω j) * e ω j * ξ ω j) * ((1 - d ω k) * e ω k * ξ ω k)) =
        fun ω ↦ ((1 - d ω j) * (1 - d ω k) * (e ω j * e ω k)) * (ξ ω j * ξ ω k) by ext ω; ring,
    hprod.integral_fun_mul_eq_mul_integral
      (((measurable_const.sub (hd_m j)).mul (measurable_const.sub (hd_m k))).mul
        ((he_m j).mul (he_m k))).aestronglyMeasurable
      ((memLp_coord hξ j).aestronglyMeasurable.mul (memLp_coord hξ k).aestronglyMeasurable),
    ← covMatrix_map_apply_eq_integral_mul hξ hξmean j k]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hind_jj : IndepFun (fun ω ↦ (1 - d ω j) * (1 - d ω j)) (fun ω ↦ e ω j * e ω j) μ :=
      hind_d_e.comp ((measurable_const.sub (proj_meas j)).mul (measurable_const.sub (proj_meas j)))
        ((proj_meas j).mul (proj_meas j))
    have hd_int : Integrable (fun ω ↦ d ω j) μ :=
      Integrable.of_bound (hd_m j).aestronglyMeasurable 1
        ((hd_bool j).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using abs_le_one_of_mem_zero_one h)
    have h1md_sq : (fun ω ↦ (1 - d ω j) * (1 - d ω j)) =ᵐ[μ] fun ω ↦ 1 - d ω j :=
      (hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> simp [h]
    have he_sq : (fun ω ↦ e ω j * e ω j) =ᵐ[μ] fun ω ↦ e ω j :=
      (he_bool j).mono fun _ h ↦ sq_eq_self_of_mem_zero_one h
    rw [hind_jj.integral_fun_mul_eq_mul_integral
        ((measurable_const.sub (hd_m j)).mul (measurable_const.sub (hd_m j))).aestronglyMeasurable
        ((he_m j).mul (he_m j)).aestronglyMeasurable,
      integral_congr_ae h1md_sq, integral_congr_ae he_sq,
      integral_sub (integrable_const (1 : ℝ)) hd_int, integral_const, probReal_univ, one_smul,
      hd_mean j, he_mean j]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), hΛ_diag j k hjk, mul_zero]

/-- **Population covariance identity under cell-wise contamination**: for zero-mean `L²` signal `X`
with covariance `Σ`, zero-mean `L²` noise `ξ` with diagonal covariance `Λ`, and Bernoulli masks
`d_j ~ Bern(δ)` and `e_j ~ Bern(ε)` with mutual independence of `(X, ξ, d, e)` and independent
coordinates in `d`, the covariance matrix `Σ^Y` of `Y = contaminatedObs d e X ξ` satisfies
`Σ^Y = δ ^ 2 • Σ + (δ - δ ^ 2) • diagPart Σ + (ε * (1 - δ)) • Λ`. -/
theorem covMatrix_contaminatedObs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)} {δ ε : ℝ}
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0) (hξ : MemLp ξ 2 μ) (hξmean : ∫ ω, ξ ω ∂μ = 0)
    (hΛ_diag : ∀ j k : Fin p, j ≠ k → TauCeti.covMatrix (μ.map ξ) j k = 0)
    (hd_meas : Measurable d) (he_meas : Measurable e) (h_mutual : iIndepFun ![X, ξ, d, e] μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) (he_mean : ∀ j, ∫ ω, e ω j ∂μ = ε) :
    TauCeti.covMatrix (μ.map (fun ω ↦ contaminatedObs (d ω) (e ω) (X ω) (ξ ω))) =
      δ ^ 2 • TauCeti.covMatrix (μ.map X) +
        (δ - δ ^ 2) • diagPart (TauCeti.covMatrix (μ.map X)) +
        (ε * (1 - δ)) • TauCeti.covMatrix (μ.map ξ) := by
  have h_aem : ∀ i : Fin 4, AEMeasurable (![X, ξ, d, e] i) μ := fun i ↦ by
    fin_cases i
    exacts [hX.aestronglyMeasurable.aemeasurable, hξ.aestronglyMeasurable.aemeasurable,
      hd_meas.aemeasurable, he_meas.aemeasurable]
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have he_m (r : Fin p) : Measurable (fun ω ↦ e ω r) := (proj_meas r).comp he_meas
  have hA_memLp (r : Fin p) : MemLp (fun ω ↦ d ω r * X ω r) 2 μ :=
    memLp_bounded_mul (hd_m r).aestronglyMeasurable
      ((hd_bool r).mono fun _ h ↦ abs_le_one_of_mem_zero_one h) (memLp_coord hX r)
  have hB_memLp (r : Fin p) : MemLp (fun ω ↦ (1 - d ω r) * e ω r * ξ ω r) 2 μ :=
    memLp_bounded_mul (C := 1) ((measurable_const.sub (hd_m r)).mul (he_m r)).aestronglyMeasurable
      (by filter_upwards [hd_bool r, he_bool r] with ω hd he
          rcases hd with hd | hd <;> rcases he with he | he <;> simp [hd, he])
      (memLp_coord hξ r)
  have hY_memLp : MemLp (fun ω ↦ contaminatedObs (d ω) (e ω) (X ω) (ξ ω)) 2 μ :=
    memLp_of_coord_memLp fun r ↦ (hA_memLp r).add (hB_memLp r)
  have hind_d_X : IndepFun d X μ :=
    h_mutual.indepFun (i := (2 : Fin 4)) (j := (0 : Fin 4)) (by decide)
  have hind_de_ξ : IndepFun (fun ω ↦ (d ω, e ω)) ξ μ :=
    h_mutual.indepFun_prodMk₀ h_aem (2 : Fin 4) (3 : Fin 4) (1 : Fin 4) (by decide) (by decide)
  have hind_d_e : IndepFun d e μ :=
    h_mutual.indepFun (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide)
  have hind_X_ξde : IndepFun X (fun ω ↦ ((ξ ω, d ω), e ω)) μ :=
    (h_mutual.indepFun_finset₀ (S := ({0} : Finset (Fin 4)))
      (T := ({1, 2, 3} : Finset (Fin 4))) (by decide) h_aem).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 4))))
      (((measurable_pi_apply (⟨1, by simp⟩ : ({1, 2, 3} : Finset (Fin 4)))).prodMk
        (measurable_pi_apply (⟨2, by simp⟩ : ({1, 2, 3} : Finset (Fin 4))))).prodMk
        (measurable_pi_apply (⟨3, by simp⟩ : ({1, 2, 3} : Finset (Fin 4)))))
  have hY_mean : ∫ ω, contaminatedObs (d ω) (e ω) (X ω) (ξ ω) ∂μ = 0 :=
    integral_vec_eq_zero_of_coords hY_memLp fun r ↦ by
      have hind1 : IndepFun (fun ω ↦ d ω r) (fun ω ↦ X ω r) μ :=
        hind_d_X.comp (proj_meas r) (proj_meas r)
      have hind2 : IndepFun (fun ω ↦ (1 - d ω r) * e ω r) (fun ω ↦ ξ ω r) μ :=
        hind_de_ξ.comp ((measurable_const.sub ((proj_meas r).comp measurable_fst)).mul
          ((proj_meas r).comp measurable_snd)) (proj_meas r)
      rw [show (fun ω ↦ contaminatedObs (d ω) (e ω) (X ω) (ξ ω) r) =
            fun ω ↦ d ω r * X ω r + (1 - d ω r) * e ω r * ξ ω r by rfl,
        integral_add ((hA_memLp r).integrable one_le_two) ((hB_memLp r).integrable one_le_two),
        hind1.integral_fun_mul_eq_mul_integral (hd_m r).aestronglyMeasurable
          (memLp_coord hX r).aestronglyMeasurable,
        hind2.integral_fun_mul_eq_mul_integral
          ((measurable_const.sub (hd_m r)).mul (he_m r)).aestronglyMeasurable
          (memLp_coord hξ r).aestronglyMeasurable,
        integral_coord_zero hX hXmean r, integral_coord_zero hξ hξmean r, mul_zero, mul_zero,
        add_zero]
  have hcross (r s : Fin p) : ∫ ω, (d ω r * X ω r) * ((1 - d ω s) * e ω s * ξ ω s) ∂μ = 0 := by
    have hind : IndepFun (fun ω ↦ X ω r) (fun ω ↦ d ω r * (1 - d ω s) * e ω s * ξ ω s) μ :=
      hind_X_ξde.comp (proj_meas r)
        (((((proj_meas r).comp (measurable_snd.comp measurable_fst)).mul
          (measurable_const.sub ((proj_meas s).comp (measurable_snd.comp measurable_fst)))).mul
          ((proj_meas s).comp measurable_snd)).mul
          ((proj_meas s).comp (measurable_fst.comp measurable_fst)))
    rw [show (fun ω ↦ (d ω r * X ω r) * ((1 - d ω s) * e ω s * ξ ω s)) =
          fun ω ↦ X ω r * (d ω r * (1 - d ω s) * e ω s * ξ ω s) by ext ω; ring,
      hind.integral_fun_mul_eq_mul_integral (memLp_coord hX r).aestronglyMeasurable
        ((((hd_m r).mul (measurable_const.sub (hd_m s))).mul (he_m s)).aestronglyMeasurable.mul
          (memLp_coord hξ s).aestronglyMeasurable),
      integral_coord_zero hX hXmean r, zero_mul]
  ext j k
  rw [covMatrix_map_apply_eq_integral_mul hY_memLp hY_mean j k]
  have hsplit : ∫ ω, contaminatedObs (d ω) (e ω) (X ω) (ξ ω) j *
        contaminatedObs (d ω) (e ω) (X ω) (ξ ω) k ∂μ =
      ∫ ω, (d ω j * X ω j) * (d ω k * X ω k) ∂μ +
      ∫ ω, ((1 - d ω j) * e ω j * ξ ω j) * ((1 - d ω k) * e ω k * ξ ω k) ∂μ := by
    have hAA : Integrable (fun ω ↦ (d ω j * X ω j) * (d ω k * X ω k)) μ :=
      (hA_memLp j).integrable_mul (hA_memLp k)
    have hAB : Integrable (fun ω ↦ (d ω j * X ω j) * ((1 - d ω k) * e ω k * ξ ω k)) μ :=
      (hA_memLp j).integrable_mul (hB_memLp k)
    have hBA : Integrable (fun ω ↦ ((1 - d ω j) * e ω j * ξ ω j) * (d ω k * X ω k)) μ :=
      (hB_memLp j).integrable_mul (hA_memLp k)
    have hBB : Integrable
        (fun ω ↦ ((1 - d ω j) * e ω j * ξ ω j) * ((1 - d ω k) * e ω k * ξ ω k)) μ :=
      (hB_memLp j).integrable_mul (hB_memLp k)
    have h12 : Integrable (fun ω ↦ (d ω j * X ω j) * (d ω k * X ω k) +
        (d ω j * X ω j) * ((1 - d ω k) * e ω k * ξ ω k)) μ := hAA.add hAB
    have h34 : Integrable (fun ω ↦ ((1 - d ω j) * e ω j * ξ ω j) * (d ω k * X ω k) +
        ((1 - d ω j) * e ω j * ξ ω j) * ((1 - d ω k) * e ω k * ξ ω k)) μ := hBA.add hBB
    rw [show (fun ω ↦ contaminatedObs (d ω) (e ω) (X ω) (ξ ω) j *
          contaminatedObs (d ω) (e ω) (X ω) (ξ ω) k) = fun ω ↦
          ((d ω j * X ω j) * (d ω k * X ω k) +
            (d ω j * X ω j) * ((1 - d ω k) * e ω k * ξ ω k)) +
          (((1 - d ω j) * e ω j * ξ ω j) * (d ω k * X ω k) +
            ((1 - d ω j) * e ω j * ξ ω j) * ((1 - d ω k) * e ω k * ξ ω k)) from funext fun ω ↦ by
          simp only [contaminatedObs_apply]; ring,
      integral_add h12 h34, integral_add hAA hAB, integral_add hBA hBB, hcross j k,
      show ∫ ω, ((1 - d ω j) * e ω j * ξ ω j) * (d ω k * X ω k) ∂μ =
        ∫ ω, (d ω k * X ω k) * ((1 - d ω j) * e ω j * ξ ω j) ∂μ from
        integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _), hcross k j, add_zero, zero_add]
  rw [hsplit,
    integral_bernoulli_mul_signal hX hXmean hd_meas hind_d_X hd_iIndep hd_bool hd_mean j k,
    integral_contaminated_noise_term hξ hξmean hΛ_diag hd_meas he_meas hind_de_ξ hind_d_e hd_bool
      he_bool hd_mean he_mean j k]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagPart_apply_diag]; ring
  · simp only [hjk, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_zero]
    rw [diagPart_apply_ne _ hjk, hΛ_diag j k hjk, mul_zero, mul_zero, add_zero, add_zero, sq]

/-- **Debiasing bias formula under cell-wise contamination** (repaired sign): when `δ ≠ 0`, `L` is
diagonal, and `SY = δ ^ 2 • S + (δ - δ ^ 2) • diagPart S + (ε * (1 - δ)) • L`,
`mcarDebias δ SY - S = ((ε * (1 - δ)) / δ) • L`. -/
theorem mcarDebias_covMatrix_contaminatedObs {δ ε : ℝ} (hδ : δ ≠ 0)
    {S L SY : Matrix (Fin p) (Fin p) ℝ} (hL_diag : ∀ j k : Fin p, j ≠ k → L j k = 0)
    (hSY : SY = δ ^ 2 • S + (δ - δ ^ 2) • diagPart S + (ε * (1 - δ)) • L) :
    mcarDebias δ SY - S = ((ε * (1 - δ)) / δ) • L := by
  subst hSY; ext j k; by_cases hjk : j = k
  · subst hjk; simp only [Matrix.sub_apply, mcarDebias_apply, ↓reduceIte, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, diagPart_apply_diag]; field_simp [hδ]; ring
  · simp only [Matrix.sub_apply, mcarDebias_apply, hjk, ↓reduceIte, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hL_diag j k hjk, mul_zero, add_zero]
    rw [diagPart_apply_ne _ hjk, mul_zero, add_zero]; field_simp [hδ]; ring

/-- **Repaired population correction formula under cell-wise contamination**:
`S = mcarDebias δ SY - ((ε * (1 - δ)) / δ) • L`. -/
theorem covMatrix_eq_mcarDebias_sub_contaminatedObs {δ ε : ℝ} (hδ : δ ≠ 0)
    {S L SY : Matrix (Fin p) (Fin p) ℝ} (hL_diag : ∀ j k : Fin p, j ≠ k → L j k = 0)
    (hSY : SY = δ ^ 2 • S + (δ - δ ^ 2) • diagPart S + (ε * (1 - δ)) • L) :
    S = mcarDebias δ SY - ((ε * (1 - δ)) / δ) • L := by
  rw [← mcarDebias_covMatrix_contaminatedObs hδ hL_diag hSY, sub_sub_cancel]

/-- **Sign erratum counterexample**: for `p = 1`, `δ = 1 / 2`, `ε = 1 / 2`, `S = 1`, `L = 1`,
`S ≠ mcarDebias δ SY + ((ε * (1 - δ)) / δ) • L`, refuting the printed plus sign in Appendix H.1. -/
theorem mcarDebias_contaminated_sign_erratum_counterexample :
    let δ : ℝ := 1 / 2; let ε : ℝ := 1 / 2
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1; let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SY : Matrix (Fin 1) (Fin 1) ℝ := δ ^ 2 • S + (δ - δ ^ 2) • diagPart S + (ε * (1 - δ)) • L
    S ≠ mcarDebias δ SY + ((ε * (1 - δ)) / δ) • L := by
  intro δ ε S L SY heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp only [δ, ε, S, L, SY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mcarDebias_apply,
    ↓reduceIte, diagPart_apply_diag, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- **Deterministic triangle inequality for contaminated MCAR covariance estimation**:
for `0 < δ ≤ 1`, `0 ≤ ε`, diagonal `L`, and
`SY = δ ^ 2 • S + (δ - δ ^ 2) • diagPart S + (ε * (1 - δ)) • L`,
`‖mcarDebias δ S_hat - S‖ ≤ 2 * δ⁻¹ ^ 2 * ‖S_hat - SY‖ + (ε * (1 - δ) / δ) * ‖L‖`. -/
theorem l2_opNorm_mcarCovEst_sub_le_contaminated {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) {S_hat S L SY : Matrix (Fin p) (Fin p) ℝ}
    (hL_diag : ∀ j k : Fin p, j ≠ k → L j k = 0)
    (hSY : SY = δ ^ 2 • S + (δ - δ ^ 2) • diagPart S + (ε * (1 - δ)) • L) :
    ‖mcarDebias δ S_hat - S‖ ≤ 2 * δ⁻¹ ^ 2 * ‖S_hat - SY‖ + (ε * (1 - δ) / δ) * ‖L‖ := by
  rw [show mcarDebias δ S_hat - S =
      (mcarDebias δ S_hat - mcarDebias δ SY) + (mcarDebias δ SY - S) by abel,
    mcarDebias_covMatrix_contaminatedObs hδ0.ne' hL_diag hSY]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hδ1)) hδ0.le)]
  linarith [l2_opNorm_mcarDebias_sub_le hδ0 hδ1 S_hat SY]

end PopulationFormulas

end Papers.arxiv_2306_00752
