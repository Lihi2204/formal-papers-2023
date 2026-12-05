module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2308_16858.Losses
public import Papers.arxiv_2308_16858.Regularization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrix-Vector Reformulation and Fréchet Gradients for Sparse SVMs

This module formalizes the augmented parameter splitting, signed design matrix operator,
matrix-vector reformulation of the sparse-SVM training objective, and exact Fréchet gradients from
Section 2.3 of Benfenati et al., *Majorization-Minimization for sparse SVMs* (`arXiv:2308.16858v1`).

## Main declarations

- **Parameter splitting**: `thetaW`, `thetaBeta`, `thetaSplitEquiv`, `thetaSplitCLE`, `thetaWCLM`,
  `thetaBetaCLM`, `inner_eq_thetaW_add_thetaBeta`, `norm_sq_eq_thetaW_add_thetaBeta`.
- **Signed design matrix & objective**: `designMatrix`, `designMatrix_eq_diagonal_mul`,
  `designMatrixCLM`, `adjoint_designMatrixCLM`, `dataFidelity`, `extRegFunctional`,
  `svmObjective`, `svmObjective_eq`, `convexOn_svmObjective`.
- **Fréchet gradients & regularity**: `dataFidelityGrad`, `lipschitzWith_dataFidelityGrad`,
  `hasGradientAt_dataFidelity`, `extRegGrad`, `hasGradientAt_extRegFunctional`, `svmGrad`,
  `hasGradientAt_svmObjective`, `gradient_svmObjective`, `contDiff_svmObjective`,
  `source_grad_dataFidelity_ne_grad`.

## Source correspondence

- Section 2.2, Eq. (6) & Section 2.3, Eq. (10): `thetaSplitEquiv`, `designMatrix`,
  `designMatrixCLM`, `dataFidelity`, `extRegFunctional`, `svmObjective`, `svmObjective_eq`,
  `convexOn_svmObjective`.
- Section 2.3, Eqs. (11)–(13): `svmGrad`, `dataFidelityGrad`, `extRegGrad`,
  `hasGradientAt_dataFidelity`, `hasGradientAt_extRegFunctional`, `hasGradientAt_svmObjective`,
  `contDiff_svmObjective`, `source_grad_dataFidelity_ne_grad`.

## Mathematical notes

- Section 2.3, Eq. (12): The coordinatewise derivative of `dataFidelity` is
  `min (2 * (v k - 1)) 0 = -2 * hingeLoss (v k)` rather than `max (2 * (v k - 1)) 0`
  (`hasGradientAt_dataFidelity`, `source_grad_dataFidelity_ne_grad`).
-/

public section

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2308_16858

/-! ### Matrix-Vector Reformulation and Fréchet Gradients -/

section MatrixVectorAndGradient

/-- Feature-weight component `w ∈ EuclideanSpace ℝ (Fin N)` of an augmented parameter vector
`θ ∈ EuclideanSpace ℝ (Fin (N + 1))`. -/
@[expose] noncomputable def thetaW {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ θ i.castSucc)

/-- Definitional unfolding of `thetaW`. -/
theorem thetaW_def {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaW θ = WithLp.toLp 2 (fun i : Fin N ↦ θ i.castSucc) := rfl

@[simp, grind =] theorem thetaW_apply {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    thetaW θ i = θ i.castSucc := rfl

/-- Bias component `β ∈ ℝ` of an augmented parameter vector
`θ ∈ EuclideanSpace ℝ (Fin (N + 1))`. -/
@[expose] def thetaBeta {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) : ℝ := θ (Fin.last N)

/-- Definitional unfolding of `thetaBeta`. -/
theorem thetaBeta_def {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaBeta θ = θ (Fin.last N) := rfl

/-- Orthogonal `L²` decomposition `EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ]
WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)` splitting `θ` into `(w, β)` while preserving norms and
inner products. -/
@[expose] noncomputable def thetaSplitEquiv (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) where
  toLinearEquiv :=
    { toFun := fun θ ↦ WithLp.toLp 2 (thetaW θ, thetaBeta θ)
      invFun := fun p ↦
        WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2)
      left_inv := fun θ ↦ by
        ext j; induction j using Fin.lastCases with
        | last => simp [thetaBeta_def]
        | cast i => simp [thetaW_apply]
      right_inv := fun p ↦ by
        apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin N) × ℝ)).injective
        refine Prod.ext ?_ ?_
        · ext i; simp [thetaW_apply]
        · simp [thetaBeta_def]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun θ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [PiLp.norm_sq_eq_of_L2, thetaBeta_def, Real.norm_eq_abs, sq_abs]
    exact (Fin.sum_univ_castSucc fun j ↦ (θ j) ^ 2).symm

/-- Definitional unfolding of `thetaSplitEquiv`. -/
theorem thetaSplitEquiv_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaSplitEquiv N θ = WithLp.toLp 2 (thetaW θ, thetaBeta θ) := rfl

@[simp, grind =] theorem thetaSplitEquiv_apply_fst {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (thetaSplitEquiv N θ).fst = thetaW θ := rfl

@[simp, grind =] theorem thetaSplitEquiv_apply_snd {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    (thetaSplitEquiv N θ).snd = thetaBeta θ := rfl

@[simp, grind =]
theorem thetaSplitEquiv_symm_apply_castSucc {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (i : Fin N) :
    (thetaSplitEquiv N).symm (WithLp.toLp 2 (w, β)) i.castSucc = w i := by
  change (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp w) β) : EuclideanSpace ℝ (Fin (N + 1)))
    i.castSucc = w i
  simp

@[simp, grind =]
theorem thetaSplitEquiv_symm_apply_last {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ) :
    (thetaSplitEquiv N).symm (WithLp.toLp 2 (w, β)) (Fin.last N) = β := by
  change (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp w) β) : EuclideanSpace ℝ (Fin (N + 1)))
    (Fin.last N) = β
  simp

/-- Topological linear equivalence `EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ]
EuclideanSpace ℝ (Fin N) × ℝ` splitting `θ` into `(w, β)`. -/
@[expose] noncomputable def thetaSplitCLE (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin N) × ℝ :=
  (thetaSplitEquiv N).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N)) ℝ)

/-- Definitional unfolding of `thetaSplitCLE`. -/
theorem thetaSplitCLE_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaSplitCLE N θ = (thetaW θ, thetaBeta θ) := rfl

@[simp, grind =] theorem thetaSplitCLE_apply {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaSplitCLE N θ = (thetaW θ, thetaBeta θ) := rfl

@[simp, grind =]
theorem thetaSplitCLE_symm_apply_castSucc {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (i : Fin N) :
    (thetaSplitCLE N).symm (w, β) i.castSucc = w i := by
  simp [thetaSplitCLE, WithLp.prodContinuousLinearEquiv_symm_apply]

@[simp, grind =]
theorem thetaSplitCLE_symm_apply_last {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ) :
    (thetaSplitCLE N).symm (w, β) (Fin.last N) = β := by
  simp [thetaSplitCLE, WithLp.prodContinuousLinearEquiv_symm_apply]

/-- Continuous linear projection `θ ↦ thetaW θ`. -/
@[expose] noncomputable def thetaWCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
    (thetaSplitCLE N).toContinuousLinearMap

@[simp, grind =] theorem thetaWCLM_apply {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaWCLM N θ = thetaW θ := rfl

/-- Continuous linear projection `θ ↦ thetaBeta θ`. -/
@[expose] noncomputable def thetaBetaCLM (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
    (thetaSplitCLE N).toContinuousLinearMap

@[simp, grind =] theorem thetaBetaCLM_apply {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaBetaCLM N θ = thetaBeta θ := rfl

/-- Inner product splitting on `EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem inner_eq_thetaW_add_thetaBeta {N : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪θ₁, θ₂⟫_ℝ = ⟪thetaW θ₁, thetaW θ₂⟫_ℝ + thetaBeta θ₁ * thetaBeta θ₂ := by
  have h := (thetaSplitEquiv N).inner_map_map θ₁ θ₂
  rw [WithLp.prod_inner_apply] at h
  simpa [thetaSplitEquiv_def, RCLike.inner_apply, mul_comm] using h.symm

/-- Squared Euclidean norm splitting on `EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem norm_sq_eq_thetaW_add_thetaBeta {N : ℕ} (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖θ‖ ^ 2 = ‖thetaW θ‖ ^ 2 + (thetaBeta θ) ^ 2 := by
  have h := (thetaSplitEquiv N).norm_map θ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2] at h
  simpa [thetaSplitEquiv_def] using h.symm

/-- Signed design matrix `L ∈ Matrix (Fin K) (Fin (N + 1)) ℝ` with `k`-th row
`[y k * x k 0, ..., y k * x k (N - 1), y k]`. -/
def designMatrix {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    Matrix (Fin K) (Fin (N + 1)) ℝ :=
  Matrix.of fun k ↦ Fin.snoc (fun i : Fin N ↦ y k * x k i) (y k)

/-- Definitional unfolding of `designMatrix`. -/
theorem designMatrix_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    designMatrix x y = Matrix.of fun k ↦ Fin.snoc (fun i : Fin N ↦ y k * x k i) (y k) := by rfl

@[simp, grind =]
theorem designMatrix_apply_castSucc {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (k : Fin K) (i : Fin N) :
    designMatrix x y k i.castSucc = y k * x k i := by simp [designMatrix_def]

@[simp, grind =]
theorem designMatrix_apply_last {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) (k : Fin K) :
    designMatrix x y k (Fin.last N) = y k := by simp [designMatrix_def]

/-- Factorization `designMatrix x y = Matrix.diagonal y * [X | 1]`. -/
theorem designMatrix_eq_diagonal_mul {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) :
    designMatrix x y =
      Matrix.diagonal y * Matrix.of (fun k : Fin K ↦ Fin.snoc (fun i : Fin N ↦ x k i) 1) := by
  ext k j
  induction j using Fin.lastCases with
  | last => simp [Matrix.diagonal_mul]
  | cast i => simp [Matrix.diagonal_mul]

/-- Continuous linear operator induced by `designMatrix x y` from `EuclideanSpace ℝ (Fin (N + 1))`
to `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def designMatrixCLM {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  (designMatrix x y).toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `designMatrixCLM`. -/
theorem designMatrixCLM_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    designMatrixCLM x y = (designMatrix x y).toEuclideanLin.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem designMatrixCLM_apply {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) (k : Fin K) :
    designMatrixCLM x y θ k = y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ) := by
  rw [designMatrixCLM_def]
  change ((designMatrix x y).toEuclideanLin θ) k = _
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [designMatrix_apply_castSucc, designMatrix_apply_last, thetaBeta_def]
  have hinner : ⟪thetaW θ, x k⟫_ℝ = ∑ i : Fin N, thetaW θ i * x k i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [hinner, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [thetaW_apply]; ring

/-- The Hilbert-space adjoint of `designMatrixCLM x y` is induced by `(designMatrix x y)ᵀ`. -/
theorem adjoint_designMatrixCLM {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) :
    (designMatrixCLM x y).adjoint =
      ((designMatrix x y)ᵀ).toEuclideanLin.toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  change ((designMatrixCLM x y).adjoint :
      EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1))) =
    ((designMatrix x y)ᵀ).toEuclideanLin
  rw [designMatrixCLM_def, ← LinearMap.adjoint_eq_toCLM_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Squared hinge data fidelity functional `v ↦ ∑ k, sqHingeLoss (v k)` on
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def dataFidelity {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ k : Fin K, sqHingeLoss (v k)

/-- Definitional unfolding of `dataFidelity`. -/
theorem dataFidelity_def {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    dataFidelity v = ∑ k : Fin K, sqHingeLoss (v k) := by rfl

@[simp, grind =] theorem dataFidelity_zero {K : ℕ} :
    dataFidelity (0 : EuclideanSpace ℝ (Fin K)) = K := by simp [dataFidelity_def]

/-- `dataFidelity` is everywhere nonnegative. -/
theorem dataFidelity_nonneg {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) : 0 ≤ dataFidelity v :=
  Finset.sum_nonneg fun k _ ↦ sqHingeLoss_nonneg (v k)

/-- `dataFidelity` is convex on `EuclideanSpace ℝ (Fin K)`. -/
theorem convexOn_dataFidelity {K : ℕ} : ConvexOn ℝ Set.univ (dataFidelity (K := K)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [dataFidelity_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    ∑ k : Fin K, sqHingeLoss (a * u k + b * v k)
      ≤ ∑ k : Fin K, (a * sqHingeLoss (u k) + b * sqHingeLoss (v k)) :=
        Finset.sum_le_sum fun k _ ↦
          @convexOn_sqHingeLoss.2 (u k) trivial (v k) trivial a b ha hb hab
    _ = a • ∑ k : Fin K, sqHingeLoss (u k) + b • ∑ k : Fin K, sqHingeLoss (v k) := by
        simp only [smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Extended regularization functional `θ ↦ regFunctional φ η (thetaW θ)` acting only on the
feature weights `w = thetaW θ`. -/
noncomputable def extRegFunctional {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  regFunctional φ η (thetaW θ)

/-- Definitional unfolding of `extRegFunctional`. -/
theorem extRegFunctional_def {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    extRegFunctional φ η θ = regFunctional φ η (thetaW θ) := by rfl

@[simp, grind =]
theorem extRegFunctional_zero {N : ℕ} (φ : ℝ → ℝ) (η : ℝ) :
    extRegFunctional φ η (0 : EuclideanSpace ℝ (Fin (N + 1))) = (N : ℝ) * φ 0 := by
  have hw0 : thetaW (0 : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by ext i; simp
  rw [extRegFunctional_def, hw0, regFunctional_zero]

/-- When `φ` is convex on `ℝ` and `η ≥ 0`, `extRegFunctional φ η` is convex on
`EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem convexOn_extRegFunctional {N : ℕ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ Set.univ (extRegFunctional φ η (N := N)) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : thetaW (a • θ₁ + b • θ₂) = a • thetaW θ₁ + b • thetaW θ₂ := by ext i; simp
  rw [extRegFunctional_def, hlin, extRegFunctional_def, extRegFunctional_def]
  exact @(convexOn_regFunctional hφ hη).2 (thetaW θ₁) trivial (thetaW θ₂) trivial a b ha hb hab

/-- Full sparse-SVM objective
`Φ(θ) = dataFidelity (designMatrixCLM x y θ) + extRegFunctional φ η θ`. -/
noncomputable def svmObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  dataFidelity (designMatrixCLM x y θ) + extRegFunctional φ η θ

/-- Definitional unfolding of `svmObjective`. -/
theorem svmObjective_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    svmObjective x y φ η θ = dataFidelity (designMatrixCLM x y θ) + extRegFunctional φ η θ := by rfl

/-- Equivalence between the matrix-vector objective `svmObjective` and the explicit sample-sum
formulation. -/
theorem svmObjective_eq {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    svmObjective x y φ η θ =
      ∑ k : Fin K, sqHingeLoss (y k * (⟪thetaW θ, x k⟫_ℝ + thetaBeta θ)) +
        regFunctional φ η (thetaW θ) := by
  simp [svmObjective_def, dataFidelity_def, extRegFunctional_def]

/-- When `φ` is convex on `ℝ` and `η ≥ 0`, `svmObjective x y φ η` is convex on
`EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem convexOn_svmObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ Set.univ (svmObjective x y φ η) := by
  have hdata : ConvexOn ℝ Set.univ (fun θ ↦ dataFidelity (designMatrixCLM x y θ)) := by
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only; rw [map_add, map_smul, map_smul]
    exact @convexOn_dataFidelity.2 (designMatrixCLM x y θ₁) trivial (designMatrixCLM x y θ₂)
      trivial a b ha hb hab
  exact hdata.add (convexOn_extRegFunctional hφ hη)

/-- Coordinatewise gradient of `dataFidelity`: `(dataFidelityGrad v) k = min (2 * (v k - 1)) 0`. -/
noncomputable def dataFidelityGrad {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k : Fin K ↦ min (2 * (v k - 1)) 0)

/-- Definitional unfolding of `dataFidelityGrad`. -/
theorem dataFidelityGrad_def {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    dataFidelityGrad v = WithLp.toLp 2 (fun k : Fin K ↦ min (2 * (v k - 1)) 0) := by rfl

@[simp, grind =]
theorem dataFidelityGrad_apply {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    dataFidelityGrad v k = min (2 * (v k - 1)) 0 := by rfl

/-- Alternative form `dataFidelityGrad v k = -2 * hingeLoss (v k)`. -/
theorem dataFidelityGrad_apply_eq {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    dataFidelityGrad v k = -2 * hingeLoss (v k) := by
  rw [dataFidelityGrad_apply, ← deriv_sqHingeLoss, deriv_sqHingeLoss_eq_min]

/-- `dataFidelityGrad` is `2`-Lipschitz on `EuclideanSpace ℝ (Fin K)`. -/
theorem lipschitzWith_dataFidelityGrad {K : ℕ} :
    LipschitzWith 2 (dataFidelityGrad (K := K)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, dist_eq_norm, dist_eq_norm,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [dataFidelityGrad_apply_eq u k, dataFidelityGrad_apply_eq v k, ← deriv_sqHingeLoss (u k),
    ← deriv_sqHingeLoss (v k)]
  have hlip := lipschitzWith_deriv_sqHingeLoss.dist_le_mul (u k) (v k)
  rw [Real.dist_eq, Real.dist_eq] at hlip
  norm_num at hlip ⊢
  have hsq : |deriv sqHingeLoss (u k) - deriv sqHingeLoss (v k)| ^ 2 ≤
      (2 * |u k - v k|) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (deriv sqHingeLoss (u k) - deriv sqHingeLoss (v k))]) hlip
  rw [sq_abs, mul_pow, sq_abs] at hsq
  linarith

/-- Exact Fréchet gradient of `dataFidelity` at every `v : EuclideanSpace ℝ (Fin K)`. -/
theorem hasGradientAt_dataFidelity {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt dataFidelity (dataFidelityGrad v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let proj : Fin K → (EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) :=
    fun k ↦ PiLp.proj 2 (fun _ : Fin K ↦ ℝ) k
  have hterm : ∀ k : Fin K,
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin K) ↦ sqHingeLoss (u k))
        ((dataFidelityGrad v k) • proj k) v := by
    intro k
    have hd : HasDerivAt sqHingeLoss (dataFidelityGrad v k) (v k) := by
      rw [dataFidelityGrad_apply_eq]; exact hasDerivAt_sqHingeLoss (v k)
    exact hd.comp_hasFDerivAt v (proj k).hasFDerivAt
  convert HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k using 1
  · ext u; simp [dataFidelity_def]
  · ext d
    simp [proj, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm]

/-- Explicit `gradient` identity for `dataFidelity`. -/
theorem gradient_dataFidelity {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    gradient dataFidelity v = dataFidelityGrad v :=
  (hasGradientAt_dataFidelity v).gradient

/-- Fréchet gradient of `extRegFunctional φ η` at `θ`: `(deriv φ (w i) + η * w i)` on the first
`N` coordinates and `0` on the bias coordinate. -/
noncomputable def extRegGrad {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin N ↦ deriv φ (thetaW θ i) + η * thetaW θ i) 0)

/-- Definitional unfolding of `extRegGrad`. -/
theorem extRegGrad_def {N : ℕ} (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    extRegGrad φ η θ =
      WithLp.toLp 2 (Fin.snoc (fun i : Fin N ↦ deriv φ (thetaW θ i) + η * thetaW θ i) 0) := by rfl

@[simp, grind =]
theorem extRegGrad_apply_castSucc {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    extRegGrad φ η θ i.castSucc = deriv φ (thetaW θ i) + η * thetaW θ i := by
  simp [extRegGrad_def]

@[simp, grind =]
theorem extRegGrad_apply_last {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    extRegGrad φ η θ (Fin.last N) = 0 := by
  simp [extRegGrad_def]

@[simp, grind =]
theorem thetaBeta_extRegGrad {N : ℕ} (φ : ℝ → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    thetaBeta (extRegGrad φ η θ) = 0 := by
  simp [thetaBeta_def]

/-- Exact Fréchet gradient of `extRegFunctional φ η` whenever `φ` is differentiable on `ℝ`. -/
theorem hasGradientAt_extRegFunctional {N : ℕ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    HasGradientAt (extRegFunctional φ η) (extRegGrad φ η θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let proj : Fin (N + 1) → (EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin (N + 1) ↦ ℝ) j
  have hterm : ∀ i : Fin N,
      HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin (N + 1)) ↦
          φ (ϑ i.castSucc) + (η / 2) * (ϑ i.castSucc) ^ 2)
        ((deriv φ (thetaW θ i) + η * thetaW θ i) • proj i.castSucc) θ := by
    intro i
    have hd1 : HasDerivAt φ (deriv φ (thetaW θ i)) (θ i.castSucc) :=
      (hφ (θ i.castSucc)).hasDerivAt
    have hd2 : HasDerivAt (fun u : ℝ ↦ (η / 2) * u ^ 2) (η * thetaW θ i) (θ i.castSucc) := by
      refine ((hasDerivAt_pow 2 (θ i.castSucc)).const_mul (η / 2)).congr_deriv ?_
      rw [thetaW_apply]; ring
    exact (hd1.fun_add hd2).comp_hasFDerivAt θ (proj i.castSucc).hasFDerivAt
  convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i using 1
  · ext ϑ; rw [extRegFunctional_def, regFunctional_eq_sum]; simp [thetaW_apply]
  · ext d
    simp only [proj, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      PiLp.proj_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [extRegGrad_apply_castSucc, extRegGrad_apply_last, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Explicit `gradient` identity for `extRegFunctional φ η`. -/
theorem gradient_extRegFunctional {N : ℕ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gradient (extRegFunctional φ η) θ = extRegGrad φ η θ :=
  (hasGradientAt_extRegFunctional hφ η θ).gradient

/-- Fréchet gradient of `svmObjective x y φ η`:
`Lᵀ (dataFidelityGrad (L θ)) + extRegGrad φ η θ`. -/
noncomputable def svmGrad {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  ((designMatrix x y)ᵀ).toEuclideanLin.toContinuousLinearMap
    (dataFidelityGrad (designMatrixCLM x y θ)) + extRegGrad φ η θ

/-- Definitional unfolding of `svmGrad`. -/
theorem svmGrad_def {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    svmGrad x y φ η θ =
      ((designMatrix x y)ᵀ).toEuclideanLin.toContinuousLinearMap
        (dataFidelityGrad (designMatrixCLM x y θ)) + extRegGrad φ η θ := by rfl

@[simp, grind =]
theorem svmGrad_apply_castSucc {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    svmGrad x y φ η θ i.castSucc =
      (∑ k : Fin K, y k * x k i * dataFidelityGrad (designMatrixCLM x y θ) k) +
        (deriv φ (thetaW θ i) + η * thetaW θ i) := by
  rw [svmGrad_def, PiLp.add_apply, extRegGrad_apply_castSucc]
  congr 1
  change (((designMatrix x y)ᵀ).toEuclideanLin
    (dataFidelityGrad (designMatrixCLM x y θ))) i.castSucc = _
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, designMatrix_apply_castSucc]

@[simp, grind =]
theorem svmGrad_apply_last {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    (φ : ℝ → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    svmGrad x y φ η θ (Fin.last N) =
      ∑ k : Fin K, y k * dataFidelityGrad (designMatrixCLM x y θ) k := by
  rw [svmGrad_def, PiLp.add_apply, extRegGrad_apply_last, add_zero]
  change (((designMatrix x y)ᵀ).toEuclideanLin
    (dataFidelityGrad (designMatrixCLM x y θ))) (Fin.last N) = _
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, designMatrix_apply_last]

/-- Exact Fréchet gradient of `svmObjective x y φ η` whenever `φ` is differentiable on `ℝ`. -/
theorem hasGradientAt_svmObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N))
    (y : Fin K → ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    HasGradientAt (svmObjective x y φ η) (svmGrad x y φ η θ) θ := by
  have hg := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_dataFidelity (designMatrixCLM x y θ)))
  have hcomp := hg.comp θ (designMatrixCLM x y).hasFDerivAt
  have hadj :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
        (dataFidelityGrad (designMatrixCLM x y θ))).comp (designMatrixCLM x y) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))
        (((designMatrix x y)ᵀ).toEuclideanLin.toContinuousLinearMap
          (dataFidelityGrad (designMatrixCLM x y θ))) := by
    ext d
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_designMatrixCLM]
  rw [hadj] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp.add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_extRegFunctional hφ η θ)) using 1
  · rfl
  · rw [svmGrad_def, map_add]

/-- Explicit `gradient` identity for `svmObjective x y φ η`. -/
theorem gradient_svmObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin (N + 1))) :
    gradient (svmObjective x y φ η) θ = svmGrad x y φ η θ :=
  (hasGradientAt_svmObjective x y hφ η θ).gradient

private theorem contDiff_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `dataFidelity` is continuously differentiable (`C¹`) on `EuclideanSpace ℝ (Fin K)`. -/
theorem contDiff_dataFidelity {K : ℕ} : ContDiff ℝ 1 (dataFidelity (K := K)) := by
  let proj : Fin K → (EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) :=
    fun k ↦ PiLp.proj 2 (fun _ : Fin K ↦ ℝ) k
  exact contDiff_finset_sum Finset.univ
    (fun k (v : EuclideanSpace ℝ (Fin K)) ↦ sqHingeLoss (v k))
    fun k _ ↦ contDiff_sqHingeLoss.comp ((proj k).contDiff.of_le le_top)

/-- When `φ` is `C¹` on `ℝ`, `extRegFunctional φ η` is `C¹` on
`EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem contDiff_extRegFunctional {N : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (η : ℝ) :
    ContDiff ℝ 1 (extRegFunctional φ η (N := N)) := by
  have heq : extRegFunctional φ η =
      fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦
        ∑ i : Fin N, (φ (θ i.castSucc) + (η / 2) * (θ i.castSucc) ^ 2) := by
    ext θ; rw [extRegFunctional_def, regFunctional_eq_sum, thetaW_def]
  rw [heq]
  let proj : Fin (N + 1) → (EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin (N + 1) ↦ ℝ) j
  refine contDiff_finset_sum Finset.univ _ fun i _ ↦ ?_
  have hproj : ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin (N + 1)) ↦ θ i.castSucc) :=
    (proj i.castSucc).contDiff.of_le le_top
  exact (hφ.comp hproj).add (contDiff_const.mul (hproj.pow 2))

/-- When `φ` is `C¹` on `ℝ`, `svmObjective x y φ η` is `C¹` on
`EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem contDiff_svmObjective {K N : ℕ} (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (η : ℝ) :
    ContDiff ℝ 1 (svmObjective x y φ η) :=
  (contDiff_dataFidelity.comp ((designMatrixCLM x y).contDiff.of_le le_top)).add
    (contDiff_extRegFunctional hφ η)

/-- Counterexample showing that `v ↦ (max (2 * (v k - 1)) 0)_k` fails to be the gradient of
`dataFidelity` at `v = 0` (where the true derivative is `-2` rather than `0`). -/
theorem source_grad_dataFidelity_ne_grad :
    ¬ HasGradientAt (dataFidelity (K := 1))
      (WithLp.toLp 2 (fun k : Fin 1 ↦
        max (2 * ((0 : EuclideanSpace ℝ (Fin 1)) k - 1)) 0)) 0 := by
  intro hgrad
  have htrue := (hasGradientAt_dataFidelity (0 : EuclideanSpace ℝ (Fin 1))).unique hgrad
  have h0 := congr_fun (congr_arg WithLp.ofLp htrue) 0
  simp [dataFidelityGrad_apply] at h0

end MatrixVectorAndGradient

end Papers.arxiv_2308_16858
