module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CarlemanRegression
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Empirical RKHS Estimation, Coordinate Representations, and GCV Tuning

This module formalizes Section 4 ("Estimation") of Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`, lines 633–695): coordinate representations of
finite-dimensional linear operators, empirical RKHS moments, centering and Gram matrices, the
Tikhonov-regularized empirical Fréchet regression objective and its matrix formula, and the
generalized cross-validation (GCV) tuning criterion.

## Main declarations

* `coordRep_apply`, `coordRep_comp`, `spanCoordMap`, `spanCoordMap_def`, `spanCoordMap_apply`,
  `spanCoordMap_basis_repr`, `map_spanCoordMap_of_matrix`.
* `empFeatureMean`, `empCenteredFeature`, `empCenteredCovOp`, `empCenteredCrossCovVec`,
  `empCenteredCrossCovOp`, `empCenteredCrossCovOp_apply_one`,
  `empFeatureMean_eq_featureMean_uniformOn`, `empCenteredCovOp_eq_centeredCovOp_uniformOn`,
  `empCenteredCrossCovOp_eq_centeredCrossCovOp_uniformOn`, `isPositive_empCenteredCovOp`,
  `isSelfAdjoint_empCenteredCovOp`, `empCenteredCovOp_eq_uncentered_sub_rankOne`.
* `centeringMatrix`, `centeringMatrix_isSymm`, `centeringMatrix_mul_self`,
  `centeringMatrix_mulVec_const_one`, `gramMatrix`, `centeredGramMatrix`,
  `centeredGramMatrix_apply_eq_inner`, `centeredGramMatrix_isSymm`, `centeredGramMatrix_posSemidef`,
  `empCenteredCovOp_spanCoordMap`, `posDef_centeredGramMatrix_add_smul_one`,
  `isUnit_centeredGramMatrix_add_smul_one`.
* `empTikhonovObjective`, `empTikhonovWeights`, `empTikhonovObjective_eq_sum_weights`,
  `sum_empTikhonovWeights_eq_one`, `empTikhonovObjective_eq_matrix_form`,
  `empTikhonovObjective_eq_matrix_form_of_span`.
* `gcvSmootherMatrix`, `gcvCriterion`, `gcvCriterion_nonneg`.

## Source correspondence

In `draft3.tex`:
* Section 4.1 (`\label{sec:coord_rep}`, lines 636–646): `coordRep_apply`, `coordRep_comp`,
  `spanCoordMap`, `spanCoordMap_basis_repr`, `map_spanCoordMap_of_matrix`.
* Section 4.2 (`\label{sec:model:fit}`, lines 647–686):
  `empFeatureMean`, `empCenteredFeature`, `empCenteredCovOp`, `empCenteredCrossCovVec`,
  `empCenteredCrossCovOp`, `centeringMatrix`, `gramMatrix`, `centeredGramMatrix`,
  `empCenteredCovOp_spanCoordMap`, `empTikhonovObjective`, `empTikhonovWeights`,
  `empTikhonovObjective_eq_sum_weights`, `sum_empTikhonovWeights_eq_one`,
  `empTikhonovObjective_eq_matrix_form`, `empTikhonovObjective_eq_matrix_form_of_span`.
* Section 4.3 (`\label{sec:tuning}`, lines 687–695):
  `gcvSmootherMatrix`, `gcvCriterion`, `gcvCriterion_nonneg`.

## Formalization Notes

In `draft3.tex` Section 4.2:
* Line 660 writes $[\hat{\Sigma}_{XU(y)}]_{B_X} = n^{-1} G_X$ (for $n^{-1} h_Y$) and
  ${}_{B_X}[\hat{\Sigma}_{XX}^\dagger]_{B_X} = n^{-1} G_X^\dagger$ (for $n G_X^\dagger$).
* Line 683 writes $G_X (G_X + \epsilon_X I_n)^{-1}$ instead of
  $G_X (G_X + n \epsilon_X I_n)^{-1}$; `empTikhonovObjective_eq_matrix_form` proves the exact
  identity with `(n : ℝ) * ε` (see `README.md#formalization-notes`, Item 8, and
  `exists_sec42_matrix_scaling_mismatch_counterexample` in `ErrataRates.lean`).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2310_07817

/-! ### 1. Coordinate Representation of Finite-Dimensional Linear Maps (Section 4.1) -/

section CoordRep

variable {L₁ L₂ L₃ : Type*} [AddCommGroup L₁] [Module ℝ L₁]
  [AddCommGroup L₂] [Module ℝ L₂] [AddCommGroup L₃] [Module ℝ L₃]

/-- Coordinate action of a finite-dimensional linear map `A : L₁ →ₗ[ℝ] L₂` with respect to bases
`B` and `C`: `[A ξ]_C = (C[A]_B) [ξ]_B`. -/
theorem coordRep_apply {p q : ℕ} (B : Module.Basis (Fin p) ℝ L₁) (C : Module.Basis (Fin q) ℝ L₂)
    (A : L₁ →ₗ[ℝ] L₂) (ξ : L₁) :
    C.repr (A ξ) = (LinearMap.toMatrix B C A).mulVec (B.repr ξ) :=
  (LinearMap.toMatrix_mulVec_repr B C A ξ).symm

/-- Composition compatibility of coordinate representations:
`D[A₂ ∘ A₁]_B = (D[A₂]_C) * (C[A₁]_B)`. -/
theorem coordRep_comp {p q r : ℕ} (B : Module.Basis (Fin p) ℝ L₁) (C : Module.Basis (Fin q) ℝ L₂)
    (D : Module.Basis (Fin r) ℝ L₃) (A₂ : L₂ →ₗ[ℝ] L₃) (A₁ : L₁ →ₗ[ℝ] L₂) :
    LinearMap.toMatrix B D (A₂.comp A₁) =
      LinearMap.toMatrix C D A₂ * LinearMap.toMatrix B C A₁ :=
  LinearMap.toMatrix_comp B C D A₂ A₁

/-- Spanning-system coordinate synthesis map sending `a : Fin n → ℝ` to `∑ i, a i • φ i`. -/
def spanCoordMap {M : Type*} [AddCommMonoid M] [Module ℝ M] {n : ℕ} (φ : Fin n → M) :
    (Fin n → ℝ) →ₗ[ℝ] M where
  toFun a := ∑ i : Fin n, a i • φ i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

/-- Definitional formula for `spanCoordMap`. -/
theorem spanCoordMap_def {M : Type*} [AddCommMonoid M] [Module ℝ M] {n : ℕ} (φ : Fin n → M) :
    (spanCoordMap φ : (Fin n → ℝ) → M) = fun a ↦ ∑ i : Fin n, a i • φ i := by rfl

/-- Evaluation formula for `spanCoordMap`. -/
@[simp, grind =]
theorem spanCoordMap_apply {M : Type*} [AddCommMonoid M] [Module ℝ M] {n : ℕ} (φ : Fin n → M)
    (a : Fin n → ℝ) :
    spanCoordMap φ a = ∑ i : Fin n, a i • φ i := by rfl

/-- When `φ` is a basis `B`, `spanCoordMap B` is the inverse of `B.repr`. -/
theorem spanCoordMap_basis_repr {p : ℕ} (B : Module.Basis (Fin p) ℝ L₁) (ξ : L₁) :
    spanCoordMap B (B.repr ξ) = ξ := by
  rw [spanCoordMap_apply, B.sum_repr]

/-- Compatibility of `spanCoordMap` with a linear map represented by a matrix `T` on the
spanning family `φ`: if `A (φ j) = ∑ i, T i j • ψ i` for all `j`, then
`A (spanCoordMap φ a) = spanCoordMap ψ (T *ᵥ a)`. -/
theorem map_spanCoordMap_of_matrix {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module ℝ M₁]
    [AddCommMonoid M₂] [Module ℝ M₂] {p q : ℕ} (φ : Fin p → M₁) (ψ : Fin q → M₂)
    (A : M₁ →ₗ[ℝ] M₂) (T : Matrix (Fin q) (Fin p) ℝ)
    (hT : ∀ j : Fin p, A (φ j) = ∑ i : Fin q, T i j • ψ i) (a : Fin p → ℝ) :
    A (spanCoordMap φ a) = spanCoordMap ψ (T *ᵥ a) := by
  simp only [spanCoordMap_apply, map_sum, map_smul, hT, Matrix.mulVec, dotProduct,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

end CoordRep

/-! ### 2. Empirical RKHS Moments, Centering, and Gram Matrices (Section 4.2) -/

section EmpiricalRKHS

variable {Ω_X Ω_Y : Type*}
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Empirical RKHS feature mean `μ̂_X = n⁻¹ ∑ i, k(·, X_i)`. -/
def empFeatureMean {n : ℕ} (X : Fin n → Ω_X) : M :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, RKHS.kerFun M (X i) 1

theorem empFeatureMean_def {n : ℕ} (X : Fin n → Ω_X) :
    empFeatureMean M X = (n : ℝ)⁻¹ • ∑ i : Fin n, RKHS.kerFun M (X i) 1 := by rfl

/-- Empirical centered RKHS feature vector `φ_i = k(·, X_i) - μ̂_X`. -/
def empCenteredFeature {n : ℕ} (X : Fin n → Ω_X) (i : Fin n) : M :=
  RKHS.kerFun M (X i) 1 - empFeatureMean M X

theorem empCenteredFeature_def {n : ℕ} (X : Fin n → Ω_X) (i : Fin n) :
    empCenteredFeature M X i = RKHS.kerFun M (X i) 1 - empFeatureMean M X := by rfl

/-- The empirical centered features sum to zero whenever `0 < n`. -/
theorem sum_empCenteredFeature {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X) :
    ∑ i : Fin n, empCenteredFeature M X i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [empCenteredFeature_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, empFeatureMean_def]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul, sub_self]

/-- Empirical centered RKHS covariance operator
`Σ̂_XX = n⁻¹ ∑ i, (k(·, X_i) - μ̂_X) ⊗ (k(·, X_i) - μ̂_X)`. -/
def empCenteredCovOp {n : ℕ} (X : Fin n → Ω_X) : M →L[ℝ] M :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ (empCenteredFeature M X i) (empCenteredFeature M X i)

theorem empCenteredCovOp_def {n : ℕ} (X : Fin n → Ω_X) :
    empCenteredCovOp M X = (n : ℝ)⁻¹ • ∑ i : Fin n,
      InnerProductSpace.rankOne ℝ (empCenteredFeature M X i) (empCenteredFeature M X i) := by rfl

/-- Action of `empCenteredCovOp M X` on a vector `f : M`. -/
theorem empCenteredCovOp_apply {n : ℕ} (X : Fin n → Ω_X) (f : M) :
    empCenteredCovOp M X f =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ⟪empCenteredFeature M X i, f⟫_ℝ • empCenteredFeature M X i := by
  simp [empCenteredCovOp_def, sum_apply, InnerProductSpace.rankOne_apply]

/-- Empirical centered cross-covariance vector `Σ̂_{Xu} = n⁻¹ ∑ i, u_i (k(·, X_i) - μ̂_X)`. -/
def empCenteredCrossCovVec {n : ℕ} (X : Fin n → Ω_X) (u : Fin n → ℝ) : M :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, u i • empCenteredFeature M X i

theorem empCenteredCrossCovVec_def {n : ℕ} (X : Fin n → Ω_X) (u : Fin n → ℝ) :
    empCenteredCrossCovVec M X u = (n : ℝ)⁻¹ • ∑ i : Fin n, u i • empCenteredFeature M X i := by rfl

/-- Empirical centered cross-covariance operator `ℝ →L[ℝ] M`. -/
def empCenteredCrossCovOp {n : ℕ} (X : Fin n → Ω_X) (u : Fin n → ℝ) : ℝ →L[ℝ] M :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (empCenteredFeature M X i) (u i)

theorem empCenteredCrossCovOp_def {n : ℕ} (X : Fin n → Ω_X) (u : Fin n → ℝ) :
    empCenteredCrossCovOp M X u =
      (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (empCenteredFeature M X i) (u i) := by
  rfl

/-- Evaluating `empCenteredCrossCovOp M X u` at `1 : ℝ` recovers `empCenteredCrossCovVec M X u`. -/
@[simp, grind =]
theorem empCenteredCrossCovOp_apply_one {n : ℕ} (X : Fin n → Ω_X) (u : Fin n → ℝ) :
    empCenteredCrossCovOp M X u 1 = empCenteredCrossCovVec M X u := by
  simp only [empCenteredCrossCovOp_def, empCenteredCrossCovVec_def, smul_apply,
    sum_apply, InnerProductSpace.rankOne_apply, RCLike.inner_apply, conj_trivial, one_mul]

/-- Helper evaluating a Bochner integral on `Fin n` against `uniformOn Set.univ`. -/
private lemma integral_uniformOn_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (f : Fin n → E) :
    ∫ i : Fin n, f i ∂(uniformOn (Set.univ : Set (Fin n))) = (n : ℝ)⁻¹ • ∑ i : Fin n, f i := by
  have hunif : (uniformOn (Set.univ : Set (Fin n)) : Measure (Fin n)) =
      ((n : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin n)) := by
    ext s _
    rw [uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul, Fintype.card_fin]
  rw [hunif, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Uniform-measure representation: `empFeatureMean M X` equals
`RKHS.featureMean M X (uniformOn Set.univ)`. -/
theorem empFeatureMean_eq_featureMean_uniformOn {n : ℕ} (X : Fin n → Ω_X) :
    empFeatureMean M X = RKHS.featureMean M X (uniformOn (Set.univ : Set (Fin n))) := by
  rw [RKHS.featureMean_def, integral_uniformOn_fin, empFeatureMean_def]

/-- Uniform-measure representation: `empCenteredCovOp M X` equals
`RKHS.centeredCovOp M X (uniformOn Set.univ)`. -/
theorem empCenteredCovOp_eq_centeredCovOp_uniformOn {n : ℕ} (X : Fin n → Ω_X) :
    empCenteredCovOp M X = RKHS.centeredCovOp M X (uniformOn (Set.univ : Set (Fin n))) := by
  rw [RKHS.centeredCovOp_def, integral_uniformOn_fin, empCenteredCovOp_def]
  simp_rw [← empFeatureMean_eq_featureMean_uniformOn, ← empCenteredFeature_def]

/-- Uniform-measure representation: for `0 < n`, `empCenteredCrossCovOp M X u` equals
`RKHS.centeredCrossCovOp M X u (uniformOn Set.univ)`. -/
theorem empCenteredCrossCovOp_eq_centeredCrossCovOp_uniformOn {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω_X) (u : Fin n → ℝ) :
    empCenteredCrossCovOp M X u =
      RKHS.centeredCrossCovOp M X u (uniformOn (Set.univ : Set (Fin n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hker : Integrable (fun i : Fin n ↦ RKHS.kerFun M (X i) 1)
      (uniformOn (Set.univ : Set (Fin n))) := Integrable.of_finite
  have hcross : Integrable
      (fun i : Fin n ↦ InnerProductSpace.rankOne ℝ
        (RKHS.kerFun M (X i) 1 - RKHS.featureMean M X (uniformOn (Set.univ : Set (Fin n)))) (u i))
      (uniformOn (Set.univ : Set (Fin n))) := Integrable.of_finite
  rw [RKHS.centeredCrossCovOp_eq_uncentered_right M hker hcross, integral_uniformOn_fin,
    empCenteredCrossCovOp_def]
  simp_rw [← empFeatureMean_eq_featureMean_uniformOn, ← empCenteredFeature_def]

/-- The empirical centered covariance operator `empCenteredCovOp M X` is positive. -/
theorem isPositive_empCenteredCovOp {n : ℕ} (X : Fin n → Ω_X) :
    (empCenteredCovOp M X).IsPositive := by
  rw [empCenteredCovOp_eq_centeredCovOp_uniformOn]
  exact RKHS.isPositive_centeredCovOp M Integrable.of_finite

/-- The empirical centered covariance operator `empCenteredCovOp M X` is self-adjoint. -/
theorem isSelfAdjoint_empCenteredCovOp {n : ℕ} (X : Fin n → Ω_X) :
    IsSelfAdjoint (empCenteredCovOp M X) :=
  (isPositive_empCenteredCovOp M X).isSelfAdjoint

/-- Mean-subtraction identity for the empirical centered covariance operator (`0 < n`):
`Σ̂_XX = n⁻¹ ∑ i, k(·, X_i) ⊗ k(·, X_i) - μ̂_X ⊗ μ̂_X`. -/
theorem empCenteredCovOp_eq_uncentered_sub_rankOne {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X) :
    empCenteredCovOp M X =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
          InnerProductSpace.rankOne ℝ (RKHS.kerFun M (X i) 1) (RKHS.kerFun M (X i) 1) -
        InnerProductSpace.rankOne ℝ (empFeatureMean M X) (empFeatureMean M X) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empCenteredCovOp_eq_centeredCovOp_uniformOn,
    RKHS.centeredCovOp_eq_uncenteredCovOp_sub_rankOne M Integrable.of_finite Integrable.of_finite,
    RKHS.uncenteredCovOp_def, integral_uniformOn_fin, ← empFeatureMean_eq_featureMean_uniformOn]

end EmpiricalRKHS

section GramAndCentering

/-- The `n × n` centering matrix `Q = I_n - n⁻¹ 1_n 1_nᵀ`. -/
def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))

theorem centeringMatrix_def (n : ℕ) :
    centeringMatrix n = 1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- The centering matrix `Q` is symmetric. -/
theorem centeringMatrix_isSymm (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j; simp [eq_comm]

/-- The centering matrix `Q` is idempotent (`Q * Q = Q`) whenever `0 < n`. -/
theorem centeringMatrix_mul_self {n : ℕ} (hn : 0 < n) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  rw [Matrix.mul_apply]
  simp only [centeringMatrix_apply, mul_sub, sub_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']; ring

/-- The centering matrix annihilates the all-ones vector (`Q *ᵥ 1 = 0`) whenever `0 < n`. -/
theorem centeringMatrix_mulVec_const_one {n : ℕ} (hn : 0 < n) :
    (centeringMatrix n).mulVec (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  field_simp [hn']; ring

/-- Action of `centeringMatrix n` on a vector `v : Fin n → ℝ`: subtracts the sample average. -/
theorem centeringMatrix_mulVec_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ((centeringMatrix n).mulVec v) i = v i - (n : ℝ)⁻¹ * ∑ j : Fin n, v j := by
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

variable {Ω_X : Type*}
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Sample Gram matrix `K_X` with `(i, j)`-entry `k(X_i, X_j)`. -/
def gramMatrix {n : ℕ} (X : Fin n → Ω_X) : Matrix (Fin n) (Fin n) ℝ :=
  RKHS.sampleGramMatrix M X

theorem gramMatrix_def {n : ℕ} (X : Fin n → Ω_X) :
    gramMatrix M X = RKHS.sampleGramMatrix M X := by rfl

@[simp, grind =]
theorem gramMatrix_apply {n : ℕ} (X : Fin n → Ω_X) (i j : Fin n) :
    gramMatrix M X i j = RKHS.kernel M (X i) (X j) 1 :=
  RKHS.sampleGramMatrix_apply M X i j

/-- Centered Gram matrix `G_X = Q K_X Q`. -/
def centeredGramMatrix {n : ℕ} (X : Fin n → Ω_X) : Matrix (Fin n) (Fin n) ℝ :=
  centeringMatrix n * gramMatrix M X * centeringMatrix n

theorem centeredGramMatrix_def {n : ℕ} (X : Fin n → Ω_X) :
    centeredGramMatrix M X = centeringMatrix n * gramMatrix M X * centeringMatrix n := by rfl

/-- Inner-product identity for the centered Gram matrix:
`(G_X)_{ij} = ⟪k(·, X_i) - μ̂_X, k(·, X_j) - μ̂_X⟫_M`. -/
theorem centeredGramMatrix_apply_eq_inner {n : ℕ} (X : Fin n → Ω_X) (i j : Fin n) :
    centeredGramMatrix M X i j = ⟪empCenteredFeature M X i, empCenteredFeature M X j⟫_ℝ := by
  have hker (a b : Fin n) :
      ⟪RKHS.kerFun M (X a) 1, RKHS.kerFun M (X b) 1⟫_ℝ = gramMatrix M X a b := by
    rw [RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, gramMatrix_apply]
    have hsym : (gramMatrix M X).IsSymm := RKHS.sampleGramMatrix_isSymm M X
    have h := congrFun (congrFun hsym.eq a) b
    simpa [Matrix.transpose_apply, gramMatrix_apply] using h
  rw [empCenteredFeature_def, empCenteredFeature_def, empFeatureMean_def,
    inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, sum_inner]
  simp_rw [inner_sum, hker]
  rw [centeredGramMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, centeringMatrix_apply, mul_sub, sub_mul, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ x : Fin n, gramMatrix M X i x * (n : ℝ)⁻¹ =
      ∑ x : Fin n, (n : ℝ)⁻¹ * gramMatrix M X i x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ x : Fin n, ∑ y : Fin n, (n : ℝ)⁻¹ * gramMatrix M X y x * (n : ℝ)⁻¹ =
      ∑ x : Fin n, ∑ y : Fin n, (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * gramMatrix M X x y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h1, h2]
  ring

/-- The centered Gram matrix `G_X` is symmetric. -/
theorem centeredGramMatrix_isSymm {n : ℕ} (X : Fin n → Ω_X) :
    (centeredGramMatrix M X).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, centeredGramMatrix_apply_eq_inner, centeredGramMatrix_apply_eq_inner,
    real_inner_comm]

/-- The centered Gram matrix `G_X` is positive semidefinite. -/
theorem centeredGramMatrix_posSemidef {n : ℕ} (X : Fin n → Ω_X) :
    (centeredGramMatrix M X).PosSemidef := by
  have hQ : (centeringMatrix n)ᴴ = centeringMatrix n := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (centeringMatrix_isSymm n).eq
  rw [centeredGramMatrix_def, gramMatrix_def]
  simpa only [hQ] using
    (RKHS.sampleGramMatrix_posSemidef M X).conjTranspose_mul_mul_same (centeringMatrix n)

/-- Coordinate representation of `Σ̂_XX` relative to the centered spanning family
`B_X = {k(·, X_i) - μ̂_X}`: acting on `∑ j, a_j φ_j`, `Σ̂_XX` multiplies coordinates
by `n⁻¹ G_X`. -/
theorem empCenteredCovOp_spanCoordMap {n : ℕ} (X : Fin n → Ω_X) (a : Fin n → ℝ) :
    empCenteredCovOp M X (spanCoordMap (empCenteredFeature M X) a) =
      spanCoordMap (empCenteredFeature M X)
        (((n : ℝ)⁻¹ • centeredGramMatrix M X).mulVec a) := by
  rw [spanCoordMap_apply, empCenteredCovOp_apply, spanCoordMap_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, smul_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, real_inner_smul_right,
    Finset.mul_sum, centeredGramMatrix_apply_eq_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `0 < n` and `0 < ε`, the regularized Gram matrix `G_X + (n * ε) • I_n` is positive
definite. -/
theorem posDef_centeredGramMatrix_add_smul_one {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X)
    {ε : ℝ} (hε : 0 < ε) :
    (centeredGramMatrix M X + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hpos : 0 < (n : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hn) hε
  exact Matrix.PosDef.posSemidef_add (centeredGramMatrix_posSemidef M X)
    (Matrix.PosDef.one.smul hpos)

/-- For `0 < n` and `0 < ε`, the regularized Gram matrix `G_X + (n * ε) • I_n` is invertible. -/
theorem isUnit_centeredGramMatrix_add_smul_one {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X)
    {ε : ℝ} (hε : 0 < ε) :
    IsUnit (centeredGramMatrix M X + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (posDef_centeredGramMatrix_add_smul_one M hn X hε).isUnit

end GramAndCentering

/-! ### 3. Empirical Tikhonov Objective, Weights, and Exact Matrix Formulas (Section 4.2) -/

section EmpiricalTikhonov

variable {Ω_X Ω_Y : Type*} [PseudoMetricSpace Ω_Y]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]

/-- Empirical Tikhonov-regularized Fréchet objective `J_n(y; x)`:
`n⁻¹ ∑ i, d(Y_i, y)² + ⟪k(·, x) - μ̂_X, (Σ̂_XX + ε I)⁻¹ Σ̂_{XU(y)}⟫_M`. -/
def empTikhonovObjective {n : ℕ} (X : Fin n → Ω_X) (Y : Fin n → Ω_Y) {ε : ℝ} (hε : 0 < ε)
    (x : Ω_X) (y : Ω_Y) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y i) y ^ 2 +
    ⟪RKHS.kerFun M x 1 - empFeatureMean M X,
      (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) hε).symm
        (empCenteredCrossCovVec M X (fun i ↦ dist (Y i) y ^ 2))⟫_ℝ

/-- Definitional formula for `empTikhonovObjective`. -/
theorem empTikhonovObjective_def {n : ℕ} (X : Fin n → Ω_X) (Y : Fin n → Ω_Y) {ε : ℝ} (hε : 0 < ε)
    (x : Ω_X) (y : Ω_Y) :
    empTikhonovObjective M X Y hε x y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y i) y ^ 2 +
        ⟪RKHS.kerFun M x 1 - empFeatureMean M X,
          (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
            (isPositive_empCenteredCovOp M X) hε).symm
            (empCenteredCrossCovVec M X (fun i ↦ dist (Y i) y ^ 2))⟫_ℝ := by rfl

/-- Empirical Tikhonov regression weights `w_i(x)` satisfying
`J_n(y; x) = ∑ i, w_i(x) * dist (Y i) y ^ 2`. -/
def empTikhonovWeights {n : ℕ} (X : Fin n → Ω_X) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) : Fin n → ℝ :=
  fun i ↦ (n : ℝ)⁻¹ +
    ⟪RKHS.kerFun M x 1 - empFeatureMean M X,
      (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) hε).symm
        ((n : ℝ)⁻¹ • empCenteredFeature M X i)⟫_ℝ

/-- Definitional formula for `empTikhonovWeights`. -/
theorem empTikhonovWeights_def {n : ℕ} (X : Fin n → Ω_X) {ε : ℝ} (hε : 0 < ε) (x : Ω_X)
    (i : Fin n) :
    empTikhonovWeights M X hε x i =
      (n : ℝ)⁻¹ +
        ⟪RKHS.kerFun M x 1 - empFeatureMean M X,
          (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
            (isPositive_empCenteredCovOp M X) hε).symm
            ((n : ℝ)⁻¹ • empCenteredFeature M X i)⟫_ℝ := by rfl

/-- Weighted-sum representation of `empTikhonovObjective`:
`J_n(y; x) = ∑ i, empTikhonovWeights M X hε x i * dist (Y i) y ^ 2`. -/
theorem empTikhonovObjective_eq_sum_weights {n : ℕ} (X : Fin n → Ω_X) (Y : Fin n → Ω_Y)
    {ε : ℝ} (hε : 0 < ε) (x : Ω_X) (y : Ω_Y) :
    empTikhonovObjective M X Y hε x y =
      ∑ i : Fin n, empTikhonovWeights M X hε x i * dist (Y i) y ^ 2 := by
  set R := ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
    (isPositive_empCenteredCovOp M X) hε
  rw [empTikhonovObjective_def, empCenteredCrossCovVec_def]
  have hlin : R.symm ((n : ℝ)⁻¹ • ∑ i : Fin n, dist (Y i) y ^ 2 • empCenteredFeature M X i) =
      ∑ i : Fin n, dist (Y i) y ^ 2 • R.symm ((n : ℝ)⁻¹ • empCenteredFeature M X i) := by
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_comm]
  rw [hlin, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empTikhonovWeights_def, add_mul, real_inner_smul_right, mul_comm (dist (Y i) y ^ 2)]

/-- The empirical Tikhonov weights sum to `1` whenever `0 < n`. -/
theorem sum_empTikhonovWeights_eq_one {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X) {ε : ℝ} (hε : 0 < ε)
    (x : Ω_X) :
    ∑ i : Fin n, empTikhonovWeights M X hε x i = 1 := by
  set R := ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
    (isPositive_empCenteredCovOp M X) hε
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [empTikhonovWeights_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn']
  rw [← inner_sum, ← map_sum, ← Finset.smul_sum, sum_empCenteredFeature M hn X, smul_zero,
    map_zero, inner_zero_right, add_zero]

/-- Exact finite-dimensional coordinate solution for the Tikhonov linear system
`(Σ̂_XX + ε I)⁻¹ Σ̂_{Xu} = ∑ j, b_j (k(·, X_j) - μ̂_X)` where
`b = (G_X + (n * ε) • I_n)⁻¹ u`. -/
theorem posAddSmulEquiv_symm_empCenteredCrossCovVec_eq_spanCoordMap {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω_X) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
        (isPositive_empCenteredCovOp M X) hε).symm (empCenteredCrossCovVec M X u) =
      spanCoordMap (empCenteredFeature M X)
        ((centeredGramMatrix M X + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec u) := by
  set R := ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
    (isPositive_empCenteredCovOp M X) hε
  set A : Matrix (Fin n) (Fin n) ℝ :=
    centeredGramMatrix M X + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hunit : IsUnit A := isUnit_centeredGramMatrix_add_smul_one M hn X hε
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply R.injective
  rw [R.apply_symm_apply, ContinuousLinearMap.posAddSmulEquiv_apply, empCenteredCovOp_spanCoordMap,
    ← map_smul, ← map_add]
  have hvec :
      (((n : ℝ)⁻¹ • centeredGramMatrix M X).mulVec (A⁻¹.mulVec u)) + ε • (A⁻¹.mulVec u) =
        (n : ℝ)⁻¹ • u := by
    have hA_eq : (n : ℝ)⁻¹ • A = (n : ℝ)⁻¹ • centeredGramMatrix M X + ε • 1 := by
      simp only [A, smul_add, smul_smul, inv_mul_cancel_left₀ hn']
    calc (((n : ℝ)⁻¹ • centeredGramMatrix M X).mulVec (A⁻¹.mulVec u)) + ε • (A⁻¹.mulVec u)
        = (((n : ℝ)⁻¹ • centeredGramMatrix M X + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec
            (A⁻¹.mulVec u)) := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((n : ℝ)⁻¹ • A).mulVec (A⁻¹.mulVec u) := by rw [← hA_eq]
      _ = (n : ℝ)⁻¹ • ((A * A⁻¹).mulVec u) := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      _ = (n : ℝ)⁻¹ • u := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  rw [hvec, empCenteredCrossCovVec_def, spanCoordMap_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, smul_smul]

/-- **Exact Matrix Formula for the Empirical Tikhonov Objective** (Section 4.2):
with `h_Y(i) = d(Y_i, y)²` and `d_x(j) = ⟪k(·, x) - μ̂_X, k(·, X_j) - μ̂_X⟫_M`,
`J_n(y; x) = n⁻¹ ∑ i, h_Y(i) + d_x ⬝ᵥ (G_X + (n * ε) I_n)⁻¹ h_Y`. -/
theorem empTikhonovObjective_eq_matrix_form {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X)
    (Y : Fin n → Ω_Y) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) (y : Ω_Y) :
    empTikhonovObjective M X Y hε x y =
      (n : ℝ)⁻¹ * (∑ i : Fin n, dist (Y i) y ^ 2) +
        dotProduct (fun j ↦ ⟪RKHS.kerFun M x 1 - empFeatureMean M X, empCenteredFeature M X j⟫_ℝ)
          ((centeredGramMatrix M X +
              ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec
            (fun i ↦ dist (Y i) y ^ 2)) := by
  rw [empTikhonovObjective_def,
    posAddSmulEquiv_symm_empCenteredCrossCovVec_eq_spanCoordMap M hn X hε,
    spanCoordMap_apply, inner_sum]
  congr 1
  simp only [dotProduct, real_inner_smul_right, mul_comm]

/-- **Exact Matrix Formula in Spanning Coordinates** (matching Eq. after `estimator_final` with the
exact scaling `(n : ℝ) * ε`): if `k(·, x) - μ̂_X = ∑ j, c_x(j) (k(·, X_j) - μ̂_X)`, then
`J_n(y; x) = n⁻¹ ∑ i, h_Y(i) + h_Y ⬝ᵥ (G_X (G_X + (n * ε) I_n)⁻¹ c_x)`. -/
theorem empTikhonovObjective_eq_matrix_form_of_span {n : ℕ} (hn : 0 < n) (X : Fin n → Ω_X)
    (Y : Fin n → Ω_Y) {ε : ℝ} (hε : 0 < ε) (x : Ω_X) (y : Ω_Y) {c_x : Fin n → ℝ}
    (hcx : RKHS.kerFun M x 1 - empFeatureMean M X =
      spanCoordMap (empCenteredFeature M X) c_x) :
    empTikhonovObjective M X Y hε x y =
      (n : ℝ)⁻¹ * (∑ i : Fin n, dist (Y i) y ^ 2) +
        dotProduct (fun i ↦ dist (Y i) y ^ 2)
          ((centeredGramMatrix M X *
              (centeredGramMatrix M X + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).mulVec
            c_x) := by
  rw [empTikhonovObjective_eq_matrix_form M hn X Y hε x y]
  congr 1
  set G := centeredGramMatrix M X
  set A := G + ((n : ℝ) * ε) • (1 : Matrix (Fin n) (Fin n) ℝ)
  set hY : Fin n → ℝ := fun i ↦ dist (Y i) y ^ 2
  have hd : (fun j ↦ ⟪RKHS.kerFun M x 1 - empFeatureMean M X, empCenteredFeature M X j⟫_ℝ) =
      G.mulVec c_x := by
    ext j
    rw [hcx, spanCoordMap_apply, sum_inner, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, ← centeredGramMatrix_apply_eq_inner, mul_comm]
    have hsym : G.IsSymm := centeredGramMatrix_isSymm M X
    have hkj := congrFun (congrFun hsym.eq k) j
    simpa [Matrix.transpose_apply] using congrArg (· * c_x k) hkj.symm
  have hGsym : Gᵀ = G := (centeredGramMatrix_isSymm M X).eq
  have hAsym : A.IsSymm := (centeredGramMatrix_isSymm M X).add (Matrix.isSymm_one.smul _)
  have hAinv_sym : A⁻¹ᵀ = A⁻¹ := hAsym.inv.eq
  have hstep : (G *ᵥ c_x) ⬝ᵥ (A⁻¹ *ᵥ hY) = hY ⬝ᵥ ((A⁻¹ * G) *ᵥ c_x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_sym,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have hcomm : A⁻¹ * G = G * A⁻¹ := by
    have hunit : IsUnit A := isUnit_centeredGramMatrix_add_smul_one M hn X hε
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    have hGA : G * A = A * G := by
      simp [A, mul_add, add_mul]
    calc A⁻¹ * G = A⁻¹ * G * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hdet, mul_one]
      _ = A⁻¹ * (G * A) * A⁻¹ := by simp [Matrix.mul_assoc]
      _ = A⁻¹ * (A * G) * A⁻¹ := by rw [hGA]
      _ = (A⁻¹ * A) * G * A⁻¹ := by simp [Matrix.mul_assoc]
      _ = G * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hdet, one_mul]
  rw [hd, hstep, hcomm]

end EmpiricalTikhonov


/-! ### 5. GCV Tuning Criterion (Section 4.3, Eq. `gcv:tuning`) -/

section GCV

/-- The `n × n` GCV smoother matrix `S_n(ε) = Q G_X (G_X + ε I_n)⁻¹ + n⁻¹ 1_n 1_nᵀ` appearing
in Eq. `gcv:tuning` (line 692). -/
def gcvSmootherMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeringMatrix n * G * (G + ε • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ +
    (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))

/-- Definitional formula for `gcvSmootherMatrix`. -/
theorem gcvSmootherMatrix_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    gcvSmootherMatrix G ε =
      centeringMatrix n * G * (G + ε • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ +
        (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) := by rfl

/-- Generalized Cross-Validation (GCV) tuning criterion (Eq. `gcv:tuning`, line 692):
`GCV(ε) = n⁻¹ ∑ i, d(Y_i, Ŷ_i)² / (1 - tr(S_n(ε)) / n)²` (mathematically defined for `1 < n`,
`0 < ε`, and `1 - tr(S_n(ε)) / n ≠ 0`; see `one_sub_trace_gcvSmootherMatrix_div_pos`). -/
def gcvCriterion {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (Y Yhat : Fin n → Ω_Y) (ε : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    dist (Y i) (Yhat i) ^ 2 / (1 - (gcvSmootherMatrix G ε).trace / (n : ℝ)) ^ 2

/-- Definitional formula for `gcvCriterion`. -/
theorem gcvCriterion_def {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (Y Yhat : Fin n → Ω_Y) (ε : ℝ) :
    gcvCriterion G Y Yhat ε =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        dist (Y i) (Yhat i) ^ 2 / (1 - (gcvSmootherMatrix G ε).trace / (n : ℝ)) ^ 2 := by rfl

/-- For `1 < n`, positive semidefinite `G`, and `0 < ε`, the trace of the GCV smoother matrix
`gcvSmootherMatrix G ε` is strictly less than `n`:
`tr(S_n(ε)) = n - ε * tr(Q (G + ε I_n)⁻¹ Q) < n`. -/
theorem trace_gcvSmootherMatrix_lt_of_posSemidef {n : ℕ} (hn : 1 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (gcvSmootherMatrix G ε).trace < (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  let Q : Matrix (Fin n) (Fin n) ℝ := centeringMatrix n
  let A : Matrix (Fin n) (Fin n) ℝ := G + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA_pd : A.PosDef := Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul hε)
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit
  have hGA : G * A⁻¹ = 1 - ε • A⁻¹ := by
    have hG_eq : G = A - ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by simp [A]
    rw [hG_eq, sub_mul, Matrix.mul_nonsing_inv A hA_det, Matrix.smul_mul, Matrix.one_mul]
  have hS_eq : gcvSmootherMatrix G ε =
      Q - ε • (Q * A⁻¹) + (n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) := by
    rw [gcvSmootherMatrix_def, Matrix.mul_assoc, hGA, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul]
  have hQ_trace : Q.trace = (n : ℝ) - 1 := by
    simp only [Q, Matrix.trace, Matrix.diag, centeringMatrix_apply, ↓reduceIte,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [mul_inv_cancel₀ hnr]
  have hOne_trace : ((n : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ hnr
  have hQA_eq : (Q * A⁻¹).trace = (Q * A⁻¹ * Q).trace := by
    calc (Q * A⁻¹).trace = (Q * Q * A⁻¹).trace := by rw [centeringMatrix_mul_self hn0]
      _ = (Q * (Q * A⁻¹)).trace := by rw [Matrix.mul_assoc]
      _ = (Q * A⁻¹ * Q).trace := Matrix.trace_mul_comm Q (Q * A⁻¹)
  have hAinv_pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A⁻¹ *ᵥ x) := fun x hx ↦ by
    let y : Fin n → ℝ := A⁻¹ *ᵥ x
    have hy_eq : A *ᵥ y = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
    have hy0 : y ≠ 0 := fun hy ↦ hx (by rw [← hy_eq, hy, Matrix.mulVec_zero])
    have hid : x ⬝ᵥ y = y ⬝ᵥ (A *ᵥ y) := by
      rw [dotProduct_comm, hy_eq]
    rw [show x ⬝ᵥ (A⁻¹ *ᵥ x) = x ⬝ᵥ y from rfl, hid]
    simpa using hA_pd.dotProduct_mulVec_pos hy0
  have hQsymm : Qᵀ = Q := (centeringMatrix_isSymm n).eq
  have hdiag_val (i : Fin n) : (Q * A⁻¹ * Q) i i = (Q i) ⬝ᵥ (A⁻¹ *ᵥ Q i) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hli : Q l i = Q i l := congrFun (congrFun hQsymm i) l
    rw [hli]; ring
  have hdiag_nn (i : Fin n) : 0 ≤ (Q * A⁻¹ * Q) i i := by
    rw [hdiag_val i]
    by_cases hi : Q i = 0
    · simp [hi]
    · exact (hAinv_pos (Q i) hi).le
  have hQ0_ne : Q ⟨0, hn0⟩ ≠ 0 := by
    intro h0
    have h00 : Q ⟨0, hn0⟩ ⟨0, hn0⟩ = 0 := congrFun h0 ⟨0, hn0⟩
    have hval : Q ⟨0, hn0⟩ ⟨0, hn0⟩ = 1 - (n : ℝ)⁻¹ := by
      simp [Q, centeringMatrix_apply]
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hinv_lt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn1
    linarith
  have hdiag0_pos : 0 < (Q * A⁻¹ * Q) ⟨0, hn0⟩ ⟨0, hn0⟩ := by
    rw [hdiag_val]; exact hAinv_pos (Q ⟨0, hn0⟩) hQ0_ne
  have hQA_pos : 0 < (Q * A⁻¹).trace := by
    rw [hQA_eq, Matrix.trace]
    exact Finset.sum_pos' (fun i _ ↦ hdiag_nn i) ⟨⟨0, hn0⟩, Finset.mem_univ _, hdiag0_pos⟩
  rw [hS_eq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hQ_trace,
    hOne_trace]
  nlinarith

/-- For `1 < n`, positive semidefinite `G`, and `0 < ε`, the GCV denominator factor
`1 - tr(S_n(ε)) / n` is strictly positive (in particular nonzero). -/
theorem one_sub_trace_gcvSmootherMatrix_div_pos {n : ℕ} (hn : 1 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    0 < 1 - (gcvSmootherMatrix G ε).trace / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact sub_pos.mpr ((div_lt_one hn_pos).mpr
    (trace_gcvSmootherMatrix_lt_of_posSemidef hn hG hε))

/-- For `1 < n`, positive semidefinite `G`, and `0 < ε`, the GCV criterion is nonnegative and
free of denominator division by zero. -/
theorem gcvCriterion_nonneg {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] {n : ℕ} (hn : 1 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) (Y Yhat : Fin n → Ω_Y)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ gcvCriterion G Y Yhat ε := by
  rw [gcvCriterion_def]
  have hden := one_sub_trace_gcvSmootherMatrix_div_pos hn hG hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_pos_of_pos hden).le)

/-- General nonnegativity of `gcvCriterion` when `0 < n` and the denominator `1 - tr(S_n(ε))/n`
is nonzero. -/
theorem gcvCriterion_nonneg_of_ne_zero {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin n) (Fin n) ℝ) (Y Yhat : Fin n → Ω_Y) (ε : ℝ)
    (hden : 1 - (gcvSmootherMatrix G ε).trace / (n : ℝ) ≠ 0) :
    0 ≤ gcvCriterion G Y Yhat ε := by
  rw [gcvCriterion_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_pos_of_ne_zero hden).le)

/-- Strict positivity of `gcvCriterion` for `1 < n`, PSD `G`, and `0 < ε` whenever some prediction
residual is strictly positive (which fails at `n = 1` due to `1 - 1 / 1 = 0`). -/
theorem gcvCriterion_pos_of_posSemidef {Ω_Y : Type*} [PseudoMetricSpace Ω_Y] {n : ℕ} (hn : 1 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) (Y Yhat : Fin n → Ω_Y)
    {ε : ℝ} (hε : 0 < ε) (hne : ∃ i : Fin n, 0 < dist (Y i) (Yhat i)) :
    0 < gcvCriterion G Y Yhat ε := by
  rw [gcvCriterion_def]
  have hden := one_sub_trace_gcvSmootherMatrix_div_pos hn hG hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  refine mul_pos (inv_pos.mpr hn_pos) ?_
  exact Finset.sum_pos'
    (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_pos_of_pos hden).le)
    ⟨i₀, Finset.mem_univ _, div_pos (sq_pos_of_pos hi₀) (sq_pos_of_pos hden)⟩

end GCV

end Papers.arxiv_2310_07817
