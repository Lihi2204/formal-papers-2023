module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Aldirany, Régis Cottereau, Marc
   Laforest, and Serge Prudhomme, "Multi-level Neural Networks for Accurate Solutions of
   Boundary-Value Problems", arXiv:2308.11503, https://arxiv.org/abs/2308.11503. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2308_11503.FourierNetworks
public import Papers.arxiv_2308_11503.MultiLevelPINN

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Extreme Learning Method (ELM) Output-Layer Least Squares and Scale-Independent Normalization

This module formalizes the Extreme Learning Method (ELM) coarse correction predictor and
scale-independent residual amplitude normalization from Section 4 (`\label{sec:multi-nets}`) and
Section 3.1 (`\label{sec:normalize}`) of Ziad Aldirany, Régis Cottereau, Marc Laforest, and
Serge Prudhomme, *Multi-level Neural Networks for Accurate Solutions of Boundary-Value Problems*
(`arXiv:2308.11503`).

## Main declarations

- **ELM output-layer linear expansion**:
  `elmTrial`, `elmTrial_def`, `elmTrial_zero`, `elmTrial_add`, `elmTrial_neg`, `elmTrial_sub`,
  `elmTrial_smul`, `elmTrial_single`, `map_elmTrial`, `boundary_elmTrial_eq_zero`,
  `pinnResidual_elmTrial`, `sineFourierTrial_linear_eq_elmTrial`.
- **Continuous $L^2(\Omega)$ ELM least-squares loss, Gram matrix, and normal equations**:
  `elmStrongLoss`, `elmGramMatrix`, `elmMomentVec`, `elmGramMatrix_transpose`,
  `elmGramMatrix_isHermitian`, `dotProduct_elmGramMatrix_mulVec`,
  `dotProduct_elmGramMatrix_mulVec_self`, `elmGramMatrix_posSemidef`, `elmStrongLoss_add_sub`,
  `isMinOn_elmStrongLoss_iff_normalEq`, `eq_of_isMinOn_elmStrongLoss_of_posDef`,
  `elmNormalSol`, `existsUnique_isMinOn_elmStrongLoss_of_posDef`.
- **Discrete collocation ELM least squares via `Matrix.IsLeastSquaresSol`**:
  `elmCollocMatrix`, `elmCollocTarget`, `IsELMCollocMinimizer`,
  `isELMCollocMinimizer_iff_isLeastSquaresSol`, `isELMCollocMinimizer_iff_normal_mulVec`,
  `elmCollocPinvWeights`, `elmCollocPinvWeights_isLeastSquaresSol`,
  `isELMCollocMinimizer_pinvWeights`, `existsUnique_isELMCollocMinimizer_norm_eq`.
- **Scale-independence of ELM amplitude normalization**:
  `elmNormalEq_smul`, `elmNormalSol_smul`, `elmCollocPinvWeights_smul`, `elmAmplitudeScale`,
  `elmNormalizedSource_smul_pos`, `norm_elmNormalizedTrial_eq_one`,
  `elmNormalizedSource_normalSol_smul_pos`, `elmNormalizedSource_collocPinv_smul_pos`,
  `elmLevelScale`, `elmLevelScale_ne_zero`, `norm_elmNormalizedLevelPred_eq_one`,
  `elmLevelNormalizedSource_invariant`, `pinnResidual_multiLevelApprox_elm_eq`,
  `norm_sub_multiLevelApprox_elm_le_of_coercive`.
- **Concrete 1D non-vacuity witness on $(0, 1)$**:
  `unitIntervalDomain`, `unitIntervalC2`, `unitIntervalNegLaplacianFun`,
  `unitIntervalBoundaryEval`, `elmUnitIntervalBasis`, `elmUnitInterval_witness`.

## Source correspondence

From `ms.tex`:

- Section 3.1 (`\label{sec:normalize}`, Example `\label{example:normalization}`, lines 270–307):
  `elmNormalEq_smul`, `elmNormalSol_smul`, `elmAmplitudeScale`,
  `elmNormalizedSource_smul_pos`.
- Section 4 (`\label{sec:multi-nets}`, lines 528–558, Extreme Learning Method amplitude
  normalization): `elmTrial`, `boundary_elmTrial_eq_zero`, `elmStrongLoss`, `elmGramMatrix`,
  `elmMomentVec`, `isMinOn_elmStrongLoss_iff_normalEq`,
  `existsUnique_isMinOn_elmStrongLoss_of_posDef`, `elmCollocMatrix`, `elmCollocTarget`,
  `isELMCollocMinimizer_iff_isLeastSquaresSol`, `elmCollocPinvWeights_isLeastSquaresSol`,
  `norm_elmNormalizedTrial_eq_one`, `elmLevelScale`, `elmLevelNormalizedSource_invariant`,
  `pinnResidual_multiLevelApprox_elm_eq`, `norm_sub_multiLevelApprox_elm_le_of_coercive`,
  `elmUnitInterval_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_11503

open Bornology Filter Laplacian MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction InnerProductSpace Matrix Real Topology

/-! ### 1. ELM Output-Layer Linear Expansion -/

section ELMExpansion

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Output-layer linear expansion `∑ j : Fin m, α j • ψ j` of a single-hidden-layer Extreme
Learning Machine (ELM) with fixed hidden-layer feature basis `ψ : Fin m → U` and output-layer
weights `α : Fin m → ℝ`. -/
def elmTrial {m : ℕ} (ψ : Fin m → U) (α : Fin m → ℝ) : U :=
  ∑ j : Fin m, α j • ψ j

/-- Definitional expansion of `elmTrial`. -/
theorem elmTrial_def {m : ℕ} (ψ : Fin m → U) (α : Fin m → ℝ) :
    elmTrial ψ α = ∑ j : Fin m, α j • ψ j := rfl

/-- Zero output weights produce the zero ELM trial function. -/
@[simp]
theorem elmTrial_zero {m : ℕ} (ψ : Fin m → U) : elmTrial ψ 0 = 0 := by
  simp [elmTrial_def]

/-- Additivity of `elmTrial` in the output-layer weight vector. -/
@[simp]
theorem elmTrial_add {m : ℕ} (ψ : Fin m → U) (α β : Fin m → ℝ) :
    elmTrial ψ (α + β) = elmTrial ψ α + elmTrial ψ β := by
  simp [elmTrial_def, add_smul, Finset.sum_add_distrib]

/-- Negation of output-layer weights negates `elmTrial`. -/
@[simp]
theorem elmTrial_neg {m : ℕ} (ψ : Fin m → U) (α : Fin m → ℝ) :
    elmTrial ψ (-α) = -elmTrial ψ α := by
  simp [elmTrial_def, Finset.sum_neg_distrib]

/-- Subtraction of output-layer weight vectors in `elmTrial`. -/
@[simp]
theorem elmTrial_sub {m : ℕ} (ψ : Fin m → U) (α β : Fin m → ℝ) :
    elmTrial ψ (α - β) = elmTrial ψ α - elmTrial ψ β := by
  simp [sub_eq_add_neg]

/-- Scalar homogeneity of `elmTrial` in the output-layer weights. -/
@[simp]
theorem elmTrial_smul {m : ℕ} (ψ : Fin m → U) (c : ℝ) (α : Fin m → ℝ) :
    elmTrial ψ (c • α) = c • elmTrial ψ α := by
  simp [elmTrial_def, mul_smul, Finset.smul_sum]

/-- Evaluating `elmTrial` on a single basis coordinate `Pi.single j c` yields `c • ψ j`. -/
@[simp]
theorem elmTrial_single {m : ℕ} (ψ : Fin m → U) (j : Fin m) (c : ℝ) :
    elmTrial ψ (Pi.single j c) = c • ψ j := by
  classical
  simp [elmTrial_def, Pi.single_apply]

/-- Applying a linear map `T` distributes across `elmTrial`. -/
theorem map_elmTrial {m : ℕ} (T : U →ₗ[ℝ] V) (ψ : Fin m → U) (α : Fin m → ℝ) :
    T (elmTrial ψ α) = ∑ j : Fin m, α j • T (ψ j) := by
  rw [elmTrial_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul T (α j) (ψ j)

/-- **Strong boundary preservation for ELM trial functions.** If every fixed hidden-layer basis
function `ψ j` strongly satisfies the homogeneous boundary condition `B (ψ j) = 0`, then
`B (elmTrial ψ α) = 0` for every output weight vector `α : Fin m → ℝ`. -/
theorem boundary_elmTrial_eq_zero {m : ℕ} (B : U →ₗ[ℝ] W) (ψ : Fin m → U)
    (hB : ∀ j, B (ψ j) = 0) (α : Fin m → ℝ) :
    B (elmTrial ψ α) = 0 := by
  rw [map_elmTrial]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hB j, smul_zero]

/-- **PDE residual linearity for ELM trial functions.** -/
theorem pinnResidual_elmTrial {m : ℕ} (A : U →ₗ[ℝ] V) (f : V) (ψ : Fin m → U)
    (α : Fin m → ℝ) :
    pinnResidual A f (elmTrial ψ α) = f - ∑ j : Fin m, α j • A (ψ j) := by
  rw [pinnResidual_apply, map_elmTrial]

/-- A sine-modulated Fourier-feature trial function with linear output weights `α : Fin M → ℝ`
and zero output bias is an `elmTrial` of the fixed hidden-layer sine-modulated features. -/
theorem sineFourierTrial_linear_eq_elmTrial {d M : ℕ} (ω : Fin M → ℝ)
    (h : (Fin d → ℝ) → Fin M → ℝ) (α : Fin M → ℝ) (x : Fin d → ℝ) :
    (M : ℝ)⁻¹ * ∑ m : Fin M, sineFeatureVec ω x m * (α m * h x m) =
      elmTrial (fun m y ↦ (M : ℝ)⁻¹ * sineFeatureVec ω y m * h y m) α x := by
  rw [elmTrial_def, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end ELMExpansion

/-! ### 2. Continuous $L^2(\Omega)$ ELM Least-Squares Loss, Gram Matrix, and Normal Equations -/

section ContinuousELMLeastSquares

private lemma integrableOn_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {ι : Type*} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {ι : Type*} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    ∫ x in s, ∑ i ∈ I, f i x ∂μ = ∑ i ∈ I, ∫ x in s, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a I))
        (integrableOn_finset_sum' I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

variable {d m : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- Continuous strong-BC $L^2(\Omega)$ ELM least-squares objective
`∫ x in Ω, (pinnResidual A f (elmTrial ψ α) x) ^ 2` with fixed hidden features `ψ : Fin m → U`
and output weights `α : Fin m → ℝ`. -/
def elmStrongLoss (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (α : Fin m → ℝ) : ℝ :=
  strongPinnLoss Ω (pinnResidual A f (elmTrial ψ α))

/-- Definitional expansion of `elmStrongLoss`. -/
theorem elmStrongLoss_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (α : Fin m → ℝ) :
    elmStrongLoss Ω A f ψ α = strongPinnLoss Ω (pinnResidual A f (elmTrial ψ α)) := rfl

/-- Nonnegativity of `elmStrongLoss`. -/
theorem elmStrongLoss_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (α : Fin m → ℝ) :
    0 ≤ elmStrongLoss Ω A f ψ α :=
  strongPinnLoss_nonneg Ω _

/-- Evaluating `elmStrongLoss` at `α = 0` yields `strongPinnLoss Ω f`. -/
@[simp]
theorem elmStrongLoss_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) :
    elmStrongLoss Ω A f ψ 0 = strongPinnLoss Ω f := by
  simp [elmStrongLoss_def]

/-- The `m × m` continuous $L^2(\Omega)$ ELM Gram matrix
`(j, k) ↦ ∫ x in Ω, A (ψ j) x * A (ψ k) x`. -/
def elmGramMatrix (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), A (ψ j) x * A (ψ k) x

/-- Definitional formula for `elmGramMatrix`. -/
theorem elmGramMatrix_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U) :
    elmGramMatrix Ω A ψ =
      Matrix.of fun j k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), A (ψ j) x * A (ψ k) x :=
  rfl

/-- Entrywise evaluation of `elmGramMatrix`. -/
theorem elmGramMatrix_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U) (j k : Fin m) :
    elmGramMatrix Ω A ψ j k =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), A (ψ j) x * A (ψ k) x := rfl

/-- Symmetry (`Gᵀ = G`) of `elmGramMatrix`. -/
@[simp]
theorem elmGramMatrix_transpose (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U) :
    (elmGramMatrix Ω A ψ)ᵀ = elmGramMatrix Ω A ψ := by
  ext j k
  simp [elmGramMatrix_apply, mul_comm]

/-- Over `ℝ`, `elmGramMatrix` is Hermitian. -/
theorem elmGramMatrix_isHermitian (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U) :
    (elmGramMatrix Ω A ψ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact elmGramMatrix_transpose Ω A ψ

/-- The continuous $L^2(\Omega)$ ELM moment vector `j ↦ ∫ x in Ω, f x * A (ψ j) x`. -/
def elmMomentVec (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (j : Fin m) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * A (ψ j) x

/-- Definitional formula for `elmMomentVec`. -/
theorem elmMomentVec_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) :
    elmMomentVec Ω A f ψ =
      fun j ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * A (ψ j) x := rfl

/-- Coordinate evaluation of `elmMomentVec`. -/
theorem elmMomentVec_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (j : Fin m) :
    elmMomentVec Ω A f ψ j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * A (ψ j) x := rfl

/-- Zero source term gives zero `elmMomentVec`. -/
@[simp]
theorem elmMomentVec_zero_rhs (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U) :
    elmMomentVec Ω A 0 ψ = 0 := by
  ext j
  simp [elmMomentVec_apply]

/-- Linear scaling of `elmMomentVec` in the PDE source term `f`. -/
@[simp]
theorem elmMomentVec_smul_rhs (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) :
    elmMomentVec Ω A (c • f) ψ = c • elmMomentVec Ω A f ψ := by
  ext j
  simp [elmMomentVec_apply, mul_assoc, integral_const_mul]

/-- Bilinear evaluation `dotProduct δ (elmGramMatrix Ω A ψ *ᵥ α)` as the $L^2(\Omega)$ inner
product `∫ x in Ω, A (elmTrial ψ δ) x * A (elmTrial ψ α) x`. -/
theorem dotProduct_elmGramMatrix_mulVec (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U)
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (δ α : Fin m → ℝ) :
    dotProduct δ (elmGramMatrix Ω A ψ *ᵥ α) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        A (elmTrial ψ δ) x * A (elmTrial ψ α) x := by
  have hint (j k : Fin m) : IntegrableOn (fun x ↦ (δ j * α k) * (A (ψ j) x * A (ψ k) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (hAA j k).const_mul (δ j * α k)
  have hsum (j : Fin m) : IntegrableOn
      (fun x ↦ ∑ k : Fin m, (δ j * α k) * (A (ψ j) x * A (ψ k) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    integrableOn_finset_sum' Finset.univ fun k _ ↦ hint j k
  have heq : (fun x ↦ A (elmTrial ψ δ) x * A (elmTrial ψ α) x) =
      fun x ↦ ∑ j : Fin m, ∑ k : Fin m, (δ j * α k) * (A (ψ j) x * A (ψ k) x) := by
    ext x
    rw [map_elmTrial, map_elmTrial, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, integral_finset_sum' Finset.univ fun j _ ↦ hsum j]
  simp only [dotProduct, Matrix.mulVec, elmGramMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum' Finset.univ fun k _ ↦ hint j k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring

/-- Quadratic form `dotProduct δ (elmGramMatrix Ω A ψ *ᵥ δ) = strongPinnLoss Ω (A (elmTrial ψ δ))`.
-/
theorem dotProduct_elmGramMatrix_mulVec_self (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U)
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (δ : Fin m → ℝ) :
    dotProduct δ (elmGramMatrix Ω A ψ *ᵥ δ) = strongPinnLoss Ω (A (elmTrial ψ δ)) := by
  simpa only [strongPinnLoss_def, sq] using dotProduct_elmGramMatrix_mulVec Ω A ψ hAA δ δ

/-- Positive semidefiniteness of `elmGramMatrix`. -/
theorem elmGramMatrix_posSemidef (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U)
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (elmGramMatrix Ω A ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (elmGramMatrix_isHermitian Ω A ψ)
    fun δ ↦ ?_
  rw [star_trivial, dotProduct_elmGramMatrix_mulVec_self Ω A ψ hAA]
  exact strongPinnLoss_nonneg Ω _

private lemma dotProduct_elmMomentVec (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hfA : ∀ j, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (δ : Fin m → ℝ) :
    dotProduct δ (elmMomentVec Ω A f ψ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * A (elmTrial ψ δ) x := by
  have hint (j : Fin m) : IntegrableOn (fun x ↦ δ j * (f x * A (ψ j) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (hfA j).const_mul (δ j)
  have heq : (fun x ↦ f x * A (elmTrial ψ δ) x) =
      fun x ↦ ∑ j : Fin m, δ j * (f x * A (ψ j) x) := by
    ext x
    rw [map_elmTrial, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, integral_finset_sum' Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [elmMomentVec_apply, integral_const_mul]

private lemma integrableOn_sq_pinnResidual_elmTrial (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfA : ∀ j, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (α : Fin m → ℝ) :
    IntegrableOn (fun x ↦ (pinnResidual A f (elmTrial ψ α) x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hcross : IntegrableOn
      (fun x ↦ ∑ j : Fin m, (-2 * α j) * (f x * A (ψ j) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    integrableOn_finset_sum' Finset.univ fun j _ ↦ (hfA j).const_mul (-2 * α j)
  have hquad : IntegrableOn
      (fun x ↦ ∑ j : Fin m, ∑ k : Fin m, (α j * α k) * (A (ψ j) x * A (ψ k) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    integrableOn_finset_sum' Finset.univ fun j _ ↦
      integrableOn_finset_sum' Finset.univ fun k _ ↦ (hAA j k).const_mul (α j * α k)
  have heq : (fun x ↦ (pinnResidual A f (elmTrial ψ α) x) ^ 2) =
      fun x ↦ (f x) ^ 2 + (∑ j : Fin m, (-2 * α j) * (f x * A (ψ j) x)) +
        (∑ j : Fin m, ∑ k : Fin m, (α j * α k) * (A (ψ j) x * A (ψ k) x)) := by
    ext x
    rw [pinnResidual_elmTrial, Pi.sub_apply, Finset.sum_apply]
    have hsq : (∑ j : Fin m, (α j • A (ψ j)) x) ^ 2 =
        ∑ j : Fin m, ∑ k : Fin m, (α j * α k) * (A (ψ j) x * A (ψ k) x) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hlin : f x * (∑ j : Fin m, (α j • A (ψ j)) x) =
        ∑ j : Fin m, α j * (f x * A (ψ j) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    calc (f x - ∑ j : Fin m, (α j • A (ψ j)) x) ^ 2
        = (f x) ^ 2 - 2 * (f x * (∑ j : Fin m, (α j • A (ψ j)) x)) +
            (∑ j : Fin m, (α j • A (ψ j)) x) ^ 2 := by ring
      _ = (f x) ^ 2 + (∑ j : Fin m, (-2 * α j) * (f x * A (ψ j) x)) +
            (∑ j : Fin m, ∑ k : Fin m, (α j * α k) * (A (ψ j) x * A (ψ k) x)) := by
          rw [hlin, hsq, Finset.mul_sum]
          congr 1
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact (hf2.add hcross).add hquad

/-- **Exact quadratic perturbation identity for `elmStrongLoss`.** Shifting the output-layer
weights `α` by `δ` changes the continuous $L^2(\Omega)$ ELM loss by the linear normal-equation
residual pairing plus the quadratic energy `strongPinnLoss Ω (A (elmTrial ψ δ))`. -/
theorem elmStrongLoss_add_sub (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfA : ∀ j, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (α δ : Fin m → ℝ) :
    elmStrongLoss Ω A f ψ (α + δ) - elmStrongLoss Ω A f ψ α =
      2 * dotProduct δ (elmGramMatrix Ω A ψ *ᵥ α - elmMomentVec Ω A f ψ) +
        strongPinnLoss Ω (A (elmTrial ψ δ)) := by
  have hint_ad := integrableOn_sq_pinnResidual_elmTrial Ω A f ψ hf2 hAA hfA (α + δ)
  have hint_a := integrableOn_sq_pinnResidual_elmTrial Ω A f ψ hf2 hAA hfA α
  have hda : IntegrableOn (fun x ↦ A (elmTrial ψ δ) x * A (elmTrial ψ α) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun x ↦ A (elmTrial ψ δ) x * A (elmTrial ψ α) x) =
        fun x ↦ ∑ j : Fin m, ∑ k : Fin m, (δ j * α k) * (A (ψ j) x * A (ψ k) x) := by
      ext x
      rw [map_elmTrial, map_elmTrial, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact integrableOn_finset_sum' Finset.univ fun j _ ↦
      integrableOn_finset_sum' Finset.univ fun k _ ↦ (hAA j k).const_mul (δ j * α k)
  have hfd : IntegrableOn (fun x ↦ f x * A (elmTrial ψ δ) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun x ↦ f x * A (elmTrial ψ δ) x) =
        fun x ↦ ∑ j : Fin m, δ j * (f x * A (ψ j) x) := by
      ext x
      rw [map_elmTrial, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact integrableOn_finset_sum' Finset.univ fun j _ ↦ (hfA j).const_mul (δ j)
  have hd2 : IntegrableOn (fun x ↦ (A (elmTrial ψ δ) x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun x ↦ (A (elmTrial ψ δ) x) ^ 2) =
        fun x ↦ ∑ j : Fin m, ∑ k : Fin m, (δ j * δ k) * (A (ψ j) x * A (ψ k) x) := by
      ext x
      rw [sq, map_elmTrial, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact integrableOn_finset_sum' Finset.univ fun j _ ↦
      integrableOn_finset_sum' Finset.univ fun k _ ↦ (hAA j k).const_mul (δ j * δ k)
  have hcross : IntegrableOn
      (fun x ↦ 2 * (A (elmTrial ψ δ) x * A (elmTrial ψ α) x - f x * A (elmTrial ψ δ) x))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (hda.sub hfd).const_mul 2
  have hid : (fun x ↦ (pinnResidual A f (elmTrial ψ (α + δ)) x) ^ 2 -
      (pinnResidual A f (elmTrial ψ α) x) ^ 2) =
      fun x ↦ 2 * (A (elmTrial ψ δ) x * A (elmTrial ψ α) x - f x * A (elmTrial ψ δ) x) +
        (A (elmTrial ψ δ) x) ^ 2 := by
    ext x
    simp only [pinnResidual_apply, Pi.sub_apply, elmTrial_add, map_add, Pi.add_apply]
    ring
  rw [elmStrongLoss_def, elmStrongLoss_def, strongPinnLoss_def, strongPinnLoss_def,
    ← integral_sub hint_ad hint_a, hid, integral_add hcross hd2, integral_const_mul,
    integral_sub hda hfd, ← dotProduct_elmGramMatrix_mulVec Ω A ψ hAA δ α,
    ← dotProduct_elmMomentVec Ω A f ψ hfA δ, ← dotProduct_sub, ← strongPinnLoss_def]

/-- **Normal Equation Equivalence for Continuous ELM Least Squares.** An output weight vector
`α : Fin m → ℝ` globally minimizes `elmStrongLoss Ω A f ψ` if and only if it satisfies the ELM
normal equations `elmGramMatrix Ω A ψ *ᵥ α = elmMomentVec Ω A f ψ`. -/
theorem isMinOn_elmStrongLoss_iff_normalEq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfA : ∀ j, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (α : Fin m → ℝ) :
    IsMinOn (elmStrongLoss Ω A f ψ) Set.univ α ↔
      elmGramMatrix Ω A ψ *ᵥ α = elmMomentVec Ω A f ψ := by
  refine ⟨fun hmin ↦ ?_, fun hnorm β _ ↦ ?_⟩
  · set r : Fin m → ℝ := elmGramMatrix Ω A ψ *ᵥ α - elmMomentVec Ω A f ψ
    set C : ℝ := strongPinnLoss Ω (A (elmTrial ψ r))
    have hC : 0 ≤ C := strongPinnLoss_nonneg Ω _
    have hquad : ∀ t : ℝ, 0 ≤ -2 * t * dotProduct r r + t ^ 2 * C := by
      intro t
      have hle : elmStrongLoss Ω A f ψ α ≤ elmStrongLoss Ω A f ψ (α + (-t • r)) :=
        hmin trivial
      have hsub := elmStrongLoss_add_sub Ω A f ψ hf2 hAA hfA α (-t • r)
      have hdot : dotProduct (-t • r) r = -t * dotProduct r r := by
        rw [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
      have hloss : strongPinnLoss Ω (A (elmTrial ψ (-t • r))) = t ^ 2 * C := by
        rw [elmTrial_smul, map_smul, strongPinnLoss_smul, neg_sq]
      rw [hdot, hloss] at hsub
      linarith
    have hrr_nonneg : 0 ≤ dotProduct r r := dotProduct_self_star_nonneg r
    have hrr_zero : dotProduct r r = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct r r := lt_of_le_of_ne hrr_nonneg (Ne.symm hne)
      have hC1 : 0 < C + 1 := by linarith
      have ht := hquad (dotProduct r r / (C + 1))
      have hcalc : -2 * (dotProduct r r / (C + 1)) * dotProduct r r +
          (dotProduct r r / (C + 1)) ^ 2 * C =
          -((dotProduct r r) ^ 2 * (C + 2)) / (C + 1) ^ 2 := by
        field_simp
        ring
      rw [hcalc] at ht
      have hnum : 0 < (dotProduct r r) ^ 2 * (C + 2) :=
        mul_pos (sq_pos_of_pos hpos) (by linarith)
      have hden : 0 < (C + 1) ^ 2 := sq_pos_of_pos hC1
      have hneg : -((dotProduct r r) ^ 2 * (C + 2)) / (C + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
      linarith
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hrr_zero)
  · have hsub := elmStrongLoss_add_sub Ω A f ψ hf2 hAA hfA α (β - α)
    rw [add_sub_cancel, hnorm, sub_self, dotProduct_zero, mul_zero, zero_add] at hsub
    have hnonneg : 0 ≤ strongPinnLoss Ω (A (elmTrial ψ (β - α))) :=
      strongPinnLoss_nonneg Ω _
    change elmStrongLoss Ω A f ψ α ≤ elmStrongLoss Ω A f ψ β
    linarith

/-- Uniqueness of continuous $L^2(\Omega)$ ELM minimizers when `elmGramMatrix Ω A ψ` is
positive definite. -/
theorem eq_of_isMinOn_elmStrongLoss_of_posDef (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfA : ∀ j, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hG : (elmGramMatrix Ω A ψ).PosDef) {α₁ α₂ : Fin m → ℝ}
    (h₁ : IsMinOn (elmStrongLoss Ω A f ψ) Set.univ α₁)
    (h₂ : IsMinOn (elmStrongLoss Ω A f ψ) Set.univ α₂) :
    α₁ = α₂ :=
  hG.mulVec_injective <|
    ((isMinOn_elmStrongLoss_iff_normalEq Ω A f ψ hf2 hAA hfA α₁).mp h₁).trans
      ((isMinOn_elmStrongLoss_iff_normalEq Ω A f ψ hf2 hAA hfA α₂).mp h₂).symm

/-- Closed-form normal-equation ELM weight vector
`(elmGramMatrix Ω A ψ)⁻¹ *ᵥ elmMomentVec Ω A f ψ`. -/
def elmNormalSol (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) : Fin m → ℝ :=
  (elmGramMatrix Ω A ψ)⁻¹ *ᵥ elmMomentVec Ω A f ψ

/-- Definitional formula for `elmNormalSol`. -/
theorem elmNormalSol_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) :
    elmNormalSol Ω A f ψ = (elmGramMatrix Ω A ψ)⁻¹ *ᵥ elmMomentVec Ω A f ψ := rfl

/-- When `elmGramMatrix Ω A ψ` is positive definite, `elmNormalSol Ω A f ψ` solves the ELM
normal equations. -/
theorem elmGramMatrix_mulVec_elmNormalSol (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hG : (elmGramMatrix Ω A ψ).PosDef) :
    elmGramMatrix Ω A ψ *ᵥ elmNormalSol Ω A f ψ = elmMomentVec Ω A f ψ := by
  rw [elmNormalSol_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
    Matrix.one_mulVec]

/-- **Unique existence of continuous $L^2(\Omega)$ ELM least-squares weights** when
`elmGramMatrix Ω A ψ` is positive definite, attained by `elmNormalSol Ω A f ψ`. -/
theorem existsUnique_isMinOn_elmStrongLoss_of_posDef (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (hf2 : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hAA : ∀ j k, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfA : ∀ j, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hG : (elmGramMatrix Ω A ψ).PosDef) :
    ∃! α : Fin m → ℝ, IsMinOn (elmStrongLoss Ω A f ψ) Set.univ α := by
  have hmin : IsMinOn (elmStrongLoss Ω A f ψ) Set.univ (elmNormalSol Ω A f ψ) :=
    (isMinOn_elmStrongLoss_iff_normalEq Ω A f ψ hf2 hAA hfA _).mpr
      (elmGramMatrix_mulVec_elmNormalSol Ω A f ψ hG)
  exact ⟨elmNormalSol Ω A f ψ, hmin, fun α' hα' ↦
    eq_of_isMinOn_elmStrongLoss_of_posDef Ω A f ψ hf2 hAA hfA hG hα' hmin⟩

end ContinuousELMLeastSquares

/-! ### 3. Discrete Collocation ELM Least Squares via `Matrix.IsLeastSquaresSol` -/

section CollocationELMLeastSquares

variable {d Q m : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- The `Q × m` ELM collocation design matrix `(q, j) ↦ A (ψ j) (pts q)` at interior
collocation points `pts : Fin Q → EuclideanSpace ℝ (Fin d)`. -/
def elmCollocMatrix (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) : Matrix (Fin Q) (Fin m) ℝ :=
  Matrix.of fun q j ↦ A (ψ j) (pts q)

/-- Definitional formula for `elmCollocMatrix`. -/
theorem elmCollocMatrix_def (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    elmCollocMatrix A ψ pts = Matrix.of fun q j ↦ A (ψ j) (pts q) := rfl

/-- Entrywise evaluation of `elmCollocMatrix`. -/
theorem elmCollocMatrix_apply (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (q : Fin Q) (j : Fin m) :
    elmCollocMatrix A ψ pts q j = A (ψ j) (pts q) := rfl

/-- Matrix-vector multiplication by `elmCollocMatrix` evaluates `A (elmTrial ψ α)` at the
collocation points `pts`. -/
theorem elmCollocMatrix_mulVec_apply (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (ψ : Fin m → U) (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (q : Fin Q) :
    (elmCollocMatrix A ψ pts *ᵥ α) q = A (elmTrial ψ α) (pts q) := by
  rw [Matrix.mulVec, dotProduct, map_elmTrial, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [elmCollocMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The collocation right-hand-side target vector `WithLp.toLp 2 (fun q ↦ f (pts q))` in
`EuclideanSpace ℝ (Fin Q)`. -/
def elmCollocTarget (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 fun q ↦ f (pts q)

/-- Definitional formula for `elmCollocTarget`. -/
theorem elmCollocTarget_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    elmCollocTarget f pts = WithLp.toLp 2 fun q ↦ f (pts q) := rfl

/-- Coordinate evaluation of `elmCollocTarget`. -/
theorem elmCollocTarget_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (q : Fin Q) :
    elmCollocTarget f pts q = f (pts q) := rfl

/-- Predicate asserting that `α : Fin m → ℝ` minimizes the discrete collocation ELM squared
residual loss `∑ q, (pinnResidual A f (elmTrial ψ α) (pts q)) ^ 2`. -/
def IsELMCollocMinimizer (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) : Prop :=
  ∀ β : Fin m → ℝ,
    ∑ q : Fin Q, (pinnResidual A f (elmTrial ψ α) (pts q)) ^ 2 ≤
      ∑ q : Fin Q, (pinnResidual A f (elmTrial ψ β) (pts q)) ^ 2

/-- Definitional unfolding of `IsELMCollocMinimizer`. -/
theorem isELMCollocMinimizer_def (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    IsELMCollocMinimizer A f ψ pts α ↔
      ∀ β : Fin m → ℝ,
        ∑ q : Fin Q, (pinnResidual A f (elmTrial ψ α) (pts q)) ^ 2 ≤
          ∑ q : Fin Q, (pinnResidual A f (elmTrial ψ β) (pts q)) ^ 2 := Iff.rfl

private lemma norm_sq_elmColloc_sub (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    ‖(elmCollocMatrix A ψ pts).toEuclideanLin (WithLp.toLp 2 α) -
        elmCollocTarget f pts‖ ^ 2 =
      ∑ q : Fin Q, (pinnResidual A f (elmTrial ψ α) (pts q)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : ((elmCollocMatrix A ψ pts).toEuclideanLin (WithLp.toLp 2 α) -
      elmCollocTarget f pts) q = -pinnResidual A f (elmTrial ψ α) (pts q) := by
    change (elmCollocMatrix A ψ pts *ᵥ α) q - elmCollocTarget f pts q =
      -pinnResidual A f (elmTrial ψ α) (pts q)
    rw [elmCollocMatrix_mulVec_apply, elmCollocTarget_apply, pinnResidual_apply, Pi.sub_apply]
    ring
  rw [hq, Real.norm_eq_abs, sq_abs, neg_sq]

/-- **Bridge to `Matrix.IsLeastSquaresSol`.** An output weight vector `α : Fin m → ℝ` minimizes
the discrete collocation ELM loss if and only if `WithLp.toLp 2 α` is a Euclidean least-squares
solution to `(elmCollocMatrix A ψ pts, elmCollocTarget f pts)`. -/
theorem isELMCollocMinimizer_iff_isLeastSquaresSol
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    IsELMCollocMinimizer A f ψ pts α ↔
      (elmCollocMatrix A ψ pts).IsLeastSquaresSol (elmCollocTarget f pts)
        (WithLp.toLp 2 α) := by
  rw [isELMCollocMinimizer_def, Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h β ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy : y = WithLp.toLp 2 y.ofLp := rfl
    rw [hy, norm_sq_elmColloc_sub, norm_sq_elmColloc_sub]
    exact h y.ofLp
  · have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h (WithLp.toLp 2 β))
    rwa [norm_sq_elmColloc_sub, norm_sq_elmColloc_sub] at hle

/-- **Discrete Collocation Normal Equations.** `α` minimizes the collocation ELM squared
residual if and only if `((elmCollocMatrix A ψ pts)ᵀ * elmCollocMatrix A ψ pts) *ᵥ α =
(elmCollocMatrix A ψ pts)ᵀ *ᵥ (fun q ↦ f (pts q))`. -/
theorem isELMCollocMinimizer_iff_normal_mulVec
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    IsELMCollocMinimizer A f ψ pts α ↔
      ((elmCollocMatrix A ψ pts)ᵀ * elmCollocMatrix A ψ pts) *ᵥ α =
        (elmCollocMatrix A ψ pts)ᵀ *ᵥ (fun q ↦ f (pts q)) := by
  rw [isELMCollocMinimizer_iff_isLeastSquaresSol, Matrix.isLeastSquaresSol_iff_normal_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Minimum-norm Moore–Penrose pseudoinverse collocation ELM weights
`(elmCollocMatrix A ψ pts).pinv *ᵥ (fun q ↦ f (pts q))`. -/
def elmCollocPinvWeights (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  ((elmCollocMatrix A ψ pts).pinv.toEuclideanLin (elmCollocTarget f pts)).ofLp

/-- Definitional formula for `elmCollocPinvWeights`. -/
theorem elmCollocPinvWeights_def (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    elmCollocPinvWeights A f ψ pts =
      ((elmCollocMatrix A ψ pts).pinv.toEuclideanLin (elmCollocTarget f pts)).ofLp := rfl

/-- Coordinate `mulVec` representation of `elmCollocPinvWeights`. -/
theorem elmCollocPinvWeights_eq_mulVec (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    elmCollocPinvWeights A f ψ pts =
      (elmCollocMatrix A ψ pts).pinv *ᵥ (fun q ↦ f (pts q)) := rfl

/-- `WithLp.toLp 2 (elmCollocPinvWeights A f ψ pts)` is a Euclidean least-squares solution for
`(elmCollocMatrix A ψ pts, elmCollocTarget f pts)`. -/
theorem elmCollocPinvWeights_isLeastSquaresSol
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    (elmCollocMatrix A ψ pts).IsLeastSquaresSol (elmCollocTarget f pts)
      (WithLp.toLp 2 (elmCollocPinvWeights A f ψ pts)) :=
  Matrix.isLeastSquaresSol_pinv (elmCollocMatrix A ψ pts) (elmCollocTarget f pts)

/-- `elmCollocPinvWeights A f ψ pts` minimizes the discrete collocation ELM loss. -/
theorem isELMCollocMinimizer_pinvWeights (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    IsELMCollocMinimizer A f ψ pts (elmCollocPinvWeights A f ψ pts) :=
  (isELMCollocMinimizer_iff_isLeastSquaresSol A f ψ pts _).mpr
    (elmCollocPinvWeights_isLeastSquaresSol A f ψ pts)

/-- **Unique minimum-norm discrete collocation ELM weights.** Among all collocation
least-squares minimizers, `WithLp.toLp 2 (elmCollocPinvWeights A f ψ pts)` is the unique one of
minimal Euclidean norm. -/
theorem existsUnique_isELMCollocMinimizer_norm_eq
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) :
    ∃! α : Fin m → ℝ,
      IsELMCollocMinimizer A f ψ pts α ∧
        ∀ β : Fin m → ℝ, IsELMCollocMinimizer A f ψ pts β →
          ‖WithLp.toLp 2 α‖ ≤ ‖WithLp.toLp 2 β‖ := by
  obtain ⟨x, ⟨hx, hmin⟩, huniq⟩ :=
    Matrix.existsUnique_isLeastSquaresSol_norm_eq (elmCollocMatrix A ψ pts)
      (elmCollocTarget f pts)
  refine ⟨x.ofLp, ⟨(isELMCollocMinimizer_iff_isLeastSquaresSol A f ψ pts x.ofLp).mpr hx,
    fun β hβ ↦ hmin (WithLp.toLp 2 β)
      ((isELMCollocMinimizer_iff_isLeastSquaresSol A f ψ pts β).mp hβ)⟩, ?_⟩
  rintro α ⟨hα, hαmin⟩
  have hxα : x = WithLp.toLp 2 α :=
    (huniq (WithLp.toLp 2 α)
      ⟨(isELMCollocMinimizer_iff_isLeastSquaresSol A f ψ pts α).mp hα,
        fun y hy ↦ hαmin y.ofLp
          ((isELMCollocMinimizer_iff_isLeastSquaresSol A f ψ pts y.ofLp).mpr hy)⟩).symm
  exact congrArg WithLp.ofLp hxα.symm

end CollocationELMLeastSquares

/-! ### 4. Scale-Independence of ELM Amplitude Normalization -/

section ScaleIndependence

section Homogeneity

variable {d Q m : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- **Linear homogeneity of the continuous ELM normal equations.** If `α` solves the normal
equations for source `f`, then `c • α` solves the normal equations for scaled source `c • f`. -/
theorem elmNormalEq_smul (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (α : Fin m → ℝ) (c : ℝ)
    (h : elmGramMatrix Ω A ψ *ᵥ α = elmMomentVec Ω A f ψ) :
    elmGramMatrix Ω A ψ *ᵥ (c • α) = elmMomentVec Ω A (c • f) ψ := by
  rw [Matrix.mulVec_smul, h, elmMomentVec_smul_rhs]

/-- Linear scaling of `elmNormalSol` under rescaling of `f`. -/
theorem elmNormalSol_smul (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (c : ℝ) :
    elmNormalSol Ω A (c • f) ψ = c • elmNormalSol Ω A f ψ := by
  rw [elmNormalSol_def, elmNormalSol_def, elmMomentVec_smul_rhs, Matrix.mulVec_smul]

/-- Linear scaling of the continuous ELM trial prediction under rescaling of `f`. -/
theorem elmTrial_elmNormalSol_smul (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) (c : ℝ) :
    elmTrial ψ (elmNormalSol Ω A (c • f) ψ) = c • elmTrial ψ (elmNormalSol Ω A f ψ) := by
  rw [elmNormalSol_smul, elmTrial_smul]

/-- Linear scaling of discrete collocation `elmCollocPinvWeights` under rescaling of `f`. -/
theorem elmCollocPinvWeights_smul (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    elmCollocPinvWeights A (c • f) ψ pts = c • elmCollocPinvWeights A f ψ pts := by
  rw [elmCollocPinvWeights_eq_mulVec, elmCollocPinvWeights_eq_mulVec]
  have htarget : (fun q ↦ (c • f) (pts q)) = c • (fun q ↦ f (pts q)) := by
    ext q
    simp
  rw [htarget, Matrix.mulVec_smul]

/-- Linear scaling of the discrete collocation ELM trial prediction under rescaling of `f`. -/
theorem elmTrial_elmCollocPinvWeights_smul (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    elmTrial ψ (elmCollocPinvWeights A (c • f) ψ pts) =
      c • elmTrial ψ (elmCollocPinvWeights A f ψ pts) := by
  rw [elmCollocPinvWeights_smul, elmTrial_smul]

end Homogeneity

section SeminormedDefs

variable {U : Type*} [SeminormedAddCommGroup U]

/-- ELM amplitude normalization factor `μ = ‖v‖⁻¹` computed from the amplitude `‖v‖` of a
coarse ELM prediction `v`. -/
def elmAmplitudeScale (v : U) : ℝ := ‖v‖⁻¹

/-- Definitional formula for `elmAmplitudeScale`. -/
theorem elmAmplitudeScale_def (v : U) : elmAmplitudeScale v = ‖v‖⁻¹ := rfl

/-- Zero coarse prediction has zero `elmAmplitudeScale` (by `0⁻¹ = 0`). -/
@[simp]
theorem elmAmplitudeScale_zero : elmAmplitudeScale (0 : U) = 0 := by
  simp [elmAmplitudeScale_def]

/-- Nonnegativity of `elmAmplitudeScale`. -/
theorem elmAmplitudeScale_nonneg (v : U) : 0 ≤ elmAmplitudeScale v :=
  inv_nonneg.mpr (norm_nonneg v)

/-- Positivity of `elmAmplitudeScale v` whenever `‖v‖ ≠ 0`. -/
theorem elmAmplitudeScale_pos {v : U} (hv : ‖v‖ ≠ 0) : 0 < elmAmplitudeScale v :=
  inv_pos.mpr (lt_of_le_of_ne (norm_nonneg v) hv.symm)

/-- Nonvanishing of `elmAmplitudeScale v` whenever `‖v‖ ≠ 0`. -/
theorem elmAmplitudeScale_ne_zero {v : U} (hv : ‖v‖ ≠ 0) : elmAmplitudeScale v ≠ 0 :=
  (elmAmplitudeScale_pos hv).ne'

/-- Multi-level ELM amplitude normalization schedule `μ_i = elmAmplitudeScale (vPred i)` from
coarse ELM error predictions `vPred : ℕ → U` across levels `i : ℕ`. -/
def elmLevelScale (vPred : ℕ → U) (i : ℕ) : ℝ :=
  elmAmplitudeScale (vPred i)

/-- Definitional formula for `elmLevelScale`. -/
theorem elmLevelScale_def (vPred : ℕ → U) (i : ℕ) :
    elmLevelScale vPred i = elmAmplitudeScale (vPred i) := rfl

/-- Evaluation of `elmLevelScale` at level `i`. -/
theorem elmLevelScale_apply (vPred : ℕ → U) (i : ℕ) :
    elmLevelScale vPred i = elmAmplitudeScale (vPred i) := rfl

/-- Nonvanishing of `elmLevelScale vPred i` when `‖vPred i‖ ≠ 0`. -/
theorem elmLevelScale_ne_zero {vPred : ℕ → U} {i : ℕ} (hv : ‖vPred i‖ ≠ 0) :
    elmLevelScale vPred i ≠ 0 :=
  elmAmplitudeScale_ne_zero hv

/-- Positivity of `elmLevelScale vPred i` when `‖vPred i‖ ≠ 0`. -/
theorem elmLevelScale_pos {vPred : ℕ → U} {i : ℕ} (hv : ‖vPred i‖ ≠ 0) :
    0 < elmLevelScale vPred i :=
  elmAmplitudeScale_pos hv

end SeminormedDefs

section NormedAmplitudeScale

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- General scalar rescaling law `elmAmplitudeScale (c • v) = |c|⁻¹ * elmAmplitudeScale v`. -/
theorem elmAmplitudeScale_smul (c : ℝ) (v : U) :
    elmAmplitudeScale (c • v) = |c|⁻¹ * elmAmplitudeScale v := by
  rw [elmAmplitudeScale_def, elmAmplitudeScale_def, norm_smul, Real.norm_eq_abs, mul_inv_rev,
    mul_comm]

/-- Positive scalar rescaling law `elmAmplitudeScale (c • v) = c⁻¹ * elmAmplitudeScale v` for
`0 < c`. -/
theorem elmAmplitudeScale_smul_pos {c : ℝ} (hc : 0 < c) (v : U) :
    elmAmplitudeScale (c • v) = c⁻¹ * elmAmplitudeScale v := by
  rw [elmAmplitudeScale_smul, abs_of_pos hc]

/-- **Scale-Independence of the ELM-Normalized PDE Source.** Rescaling the PDE source term `f`
by any `c > 0` scales the linear ELM prediction `v` to `c • v`, and leaves the normalized source
`elmAmplitudeScale (c • v) • (c • f) = elmAmplitudeScale v • f` strictly invariant. -/
theorem elmNormalizedSource_smul_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : U) (f : V) {c : ℝ} (hc : 0 < c) :
    elmAmplitudeScale (c • v) • (c • f) = elmAmplitudeScale v • f := by
  rw [elmAmplitudeScale_smul_pos hc, smul_smul, mul_comm (c⁻¹), inv_mul_cancel_right₀ hc.ne']

/-- **Exact Unit Amplitude of the Normalized ELM Prediction.** Whenever `‖v‖ ≠ 0`, the
normalized ELM prediction `elmAmplitudeScale v • v` has exact norm `1`. -/
theorem norm_elmNormalizedTrial_eq_one {v : U} (hv : ‖v‖ ≠ 0) :
    ‖elmAmplitudeScale v • v‖ = 1 := by
  rw [elmAmplitudeScale_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hv]

/-- **End-to-End Scale-Independence for Continuous $L^2(\Omega)$ ELM Normalization.** For any
`c > 0`, the normalized source computed from the continuous ELM normal solution for `c • f`
coincides identically with that computed for `f`. -/
theorem elmNormalizedSource_normalSol_smul_pos {d m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U) {c : ℝ} (hc : 0 < c) :
    elmAmplitudeScale (elmTrial ψ (elmNormalSol Ω A (c • f) ψ)) • (c • f) =
      elmAmplitudeScale (elmTrial ψ (elmNormalSol Ω A f ψ)) • f := by
  rw [elmTrial_elmNormalSol_smul]
  exact elmNormalizedSource_smul_pos _ f hc

/-- **End-to-End Scale-Independence for Discrete Collocation ELM Normalization.** For any
`c > 0`, the normalized source computed from the pseudoinverse collocation ELM weights for
`c • f` coincides identically with that computed for `f`. -/
theorem elmNormalizedSource_collocPinv_smul_pos {d Q m : ℕ}
    (A : U →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin m → U)
    (pts : Fin Q → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    elmAmplitudeScale (elmTrial ψ (elmCollocPinvWeights A (c • f) ψ pts)) • (c • f) =
      elmAmplitudeScale (elmTrial ψ (elmCollocPinvWeights A f ψ pts)) • f := by
  rw [elmTrial_elmCollocPinvWeights_smul]
  exact elmNormalizedSource_smul_pos _ f hc

/-- Unit amplitude of the normalized level-`i` ELM prediction `elmLevelScale vPred i • vPred i`.
-/
theorem norm_elmNormalizedLevelPred_eq_one {vPred : ℕ → U} {i : ℕ} (hv : ‖vPred i‖ ≠ 0) :
    ‖elmLevelScale vPred i • vPred i‖ = 1 :=
  norm_elmNormalizedTrial_eq_one hv

/-- Scale-invariance of the level-`i` normalized residual source `μ_i • S` when `S` is rescaled
by any `c > 0`. -/
theorem elmLevelNormalizedSource_invariant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vPred : ℕ → U) (i : ℕ) (S : V) {c : ℝ} (hc : 0 < c) :
    elmAmplitudeScale (c • vPred i) • (c • S) = elmLevelScale vPred i • S :=
  elmNormalizedSource_smul_pos (vPred i) S hc

/-- **Multi-level telescoping residual identity under ELM amplitude normalization.** Whenever
each coarse ELM prediction `vPred i` (`i ≤ L`) has nonzero norm, the ELM scaling schedule
`μ := elmLevelScale vPred` satisfies the fundamental telescoping identity
`pinnResidual A f (multiLevelApprox μ uTilde L) = (scaleProd μ L)⁻¹ • levelResidual A f μ uTilde L`.
-/
theorem pinnResidual_multiLevelApprox_elm_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : U →ₗ[ℝ] V) (f : V) (vPred uTilde : ℕ → U) {L : ℕ}
    (hv : ∀ i ≤ L, ‖vPred i‖ ≠ 0) :
    pinnResidual A f (multiLevelApprox (elmLevelScale vPred) uTilde L) =
      (scaleProd (elmLevelScale vPred) L)⁻¹ •
        levelResidual A f (elmLevelScale vPred) uTilde L :=
  pinnResidual_multiLevelApprox_eq A f (elmLevelScale vPred) uTilde
    fun i hi ↦ elmLevelScale_ne_zero (hv i hi)

/-- **Geometric multi-level error convergence under ELM amplitude normalization.** Under operator
stability `‖v‖ ≤ C * ‖A v‖` on `ker B` and per-level residual contraction factors `ρ i`, the
multi-level approximation using the ELM amplitude schedule `μ := elmLevelScale vPred` converges
geometrically in `‖u - multiLevelApprox μ uTilde L‖`. -/
theorem norm_sub_multiLevelApprox_elm_le_of_coercive {V W : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : U →ₗ[ℝ] V) (B : U →ₗ[ℝ] W) (f : V) (vPred uTilde : ℕ → U) (ρ : ℕ → ℝ) {L : ℕ}
    {u : U} {C : ℝ} (hAu : A u = f) (hBu : B u = 0)
    (hBuTilde : ∀ i ≤ L, B (uTilde i) = 0) (hv : ∀ i ≤ L, ‖vPred i‖ ≠ 0)
    (hρ_nonneg : ∀ i ≤ L, 0 ≤ ρ i)
    (hρ : ∀ i ≤ L, ‖levelResidual A f (elmLevelScale vPred) uTilde i‖ ≤
      ρ i * ‖elmLevelScale vPred i • levelSource A f (elmLevelScale vPred) uTilde i‖)
    (hC_nonneg : 0 ≤ C) (hstab : ∀ v : U, B v = 0 → ‖v‖ ≤ C * ‖A v‖) :
    ‖u - multiLevelApprox (elmLevelScale vPred) uTilde L‖ ≤
      C * (∏ i ∈ Finset.range (L + 1), ρ i) * ‖f‖ :=
  norm_sub_multiLevelApprox_le_of_coercive A B f (elmLevelScale vPred) uTilde ρ hAu hBu hBuTilde
    (fun i hi ↦ elmLevelScale_ne_zero (hv i hi)) hρ_nonneg hρ hC_nonneg hstab

end NormedAmplitudeScale

end ScaleIndependence

/-! ### 5. Concrete Non-Vacuity Witness on $(0, 1)$ -/

section UnitIntervalWitness

open TauCeti.PDE

/-- The 1D unit interval `(0, 1)` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)

/-- Definitional expansion of `unitIntervalDomain`. -/
theorem unitIntervalDomain_def :
    unitIntervalDomain = openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl

/-- Closure `[0, 1]` of `unitIntervalDomain` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalClosure : Set (EuclideanSpace ℝ (Fin 1)) :=
  closure (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))

/-- Compactness of `unitIntervalClosure`. -/
theorem isCompact_unitIntervalClosure : IsCompact unitIntervalClosure := by
  rw [unitIntervalClosure, unitIntervalDomain_def]
  exact (isBounded_openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)).isCompact_closure

private lemma mem_unitIntervalDomain_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) ↔ 0 < x 0 ∧ x 0 < 1 := by
  rw [unitIntervalDomain_def, coe_openBox, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- Space of continuous functions on `unitIntervalClosure` admitting a global $C^2$ extension
on `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalC2 : Submodule ℝ (↥unitIntervalClosure →ᵇ ℝ) where
  carrier := {u | ∃ F : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ 2 F ∧
    ∀ x : unitIntervalClosure, F x = u x}
  zero_mem' := ⟨0, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := fun ⟨F₁, hF₁, h1⟩ ⟨F₂, hF₂, h2⟩ ↦
    ⟨F₁ + F₂, hF₁.add hF₂, fun x ↦ by simp [h1 x, h2 x]⟩
  smul_mem' := fun c _ ⟨F, hF, h⟩ ↦ ⟨c • F, hF.const_smul c, fun x ↦ by simp [h x]⟩

/-- Embed a global $C^2$ function on `EuclideanSpace ℝ (Fin 1)` into `unitIntervalC2`. -/
def unitIntervalC2OfContDiff (F : EuclideanSpace ℝ (Fin 1) → ℝ) (hF : ContDiff ℝ 2 F) :
    unitIntervalC2 :=
  ⟨⟨⟨fun x : unitIntervalClosure ↦ F x, hF.continuous.comp continuous_subtype_val⟩, by
    obtain ⟨M, hM⟩ := isCompact_unitIntervalClosure.exists_bound_of_continuousOn
      hF.continuous.continuousOn
    exact ⟨2 * M, fun x y ↦ BoundedContinuousFunction.dist_le_two_norm'
      (fun z : unitIntervalClosure ↦ hM z.1 z.2) x y⟩⟩, F, hF, fun _ ↦ rfl⟩

/-- Pointwise evaluation of `unitIntervalC2OfContDiff`. -/
@[simp]
theorem unitIntervalC2OfContDiff_apply (F : EuclideanSpace ℝ (Fin 1) → ℝ) (hF : ContDiff ℝ 2 F)
    (x : unitIntervalClosure) :
    (unitIntervalC2OfContDiff F hF : ↥unitIntervalClosure →ᵇ ℝ) x = F x := rfl

/-- Zero extension of `u : ↥unitIntervalClosure →ᵇ ℝ` off `unitIntervalClosure`. -/
def unitIntervalExt (u : ↥unitIntervalClosure →ᵇ ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  Function.extend Subtype.val u 0

private lemma unitIntervalExt_apply_mem (u : ↥unitIntervalClosure →ᵇ ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ unitIntervalClosure) :
    unitIntervalExt u x = u ⟨x, hx⟩ :=
  Subtype.coe_injective.extend_apply u 0 ⟨x, hx⟩

private lemma unitIntervalExt_eq_nhds (u : unitIntervalC2) {F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF_eq : ∀ x : unitIntervalClosure, F x = u.1 x) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) :
    unitIntervalExt u.1 =ᶠ[𝓝 x] F := by
  filter_upwards [unitIntervalDomain.isOpen.mem_nhds hx] with y hy
  have hyc : y ∈ unitIntervalClosure := subset_closure hy
  rw [unitIntervalExt_apply_mem u.1 hyc, hF_eq ⟨y, hyc⟩]

/-- On `(0, 1)`, the Laplacian of `unitIntervalExt u.1` matches any global $C^2$ representative. -/
theorem laplacian_unitIntervalExt_eq (u : unitIntervalC2)
    {F : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hF_eq : ∀ x : unitIntervalClosure, F x = u.1 x) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) :
    Δ (unitIntervalExt u.1) x = Δ F x :=
  (InnerProductSpace.laplacian_congr_nhds (unitIntervalExt_eq_nhds u hF_eq hx)).eq_of_nhds

/-- Continuity and boundedness of `-Δ (unitIntervalExt u.1)` on `(0, 1)`. -/
theorem neg_laplacian_unitIntervalExt_continuous_bounded (u : unitIntervalC2) :
    Continuous (fun x : ↥(unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) ↦
        -Δ (unitIntervalExt u.1) x) ∧
      ∃ M : ℝ, ∀ x : ↥(unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))),
        ‖-Δ (unitIntervalExt u.1) x‖ ≤ M := by
  obtain ⟨F, hF, hF_eq⟩ := u.2
  have hpt : ∀ x : ↥(unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))),
      -Δ (unitIntervalExt u.1) x = -Δ F x.1 := fun x ↦ by
    rw [laplacian_unitIntervalExt_eq u hF_eq x.2]
  have hcontF : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ -Δ F x) :=
    hF.continuous_laplacian.neg
  obtain ⟨M, hM⟩ := isCompact_unitIntervalClosure.exists_bound_of_continuousOn
    hcontF.continuousOn
  refine ⟨(funext hpt).symm ▸ hcontF.comp continuous_subtype_val, M, fun x ↦ ?_⟩
  rw [hpt x]
  exact hM x (subset_closure x.2)

/-- Negative 1D Laplacian `-Δ : unitIntervalC2 →ₗ[ℝ] (unitIntervalDomain →ᵇ ℝ)` on `(0, 1)`. -/
def unitIntervalNegLaplacian : unitIntervalC2 →ₗ[ℝ] (unitIntervalDomain →ᵇ ℝ) where
  toFun u :=
    ⟨⟨fun x : unitIntervalDomain ↦ -Δ (unitIntervalExt u.1) x,
      (neg_laplacian_unitIntervalExt_continuous_bounded u).1⟩, by
      obtain ⟨M, hM⟩ := (neg_laplacian_unitIntervalExt_continuous_bounded u).2
      exact ⟨2 * M, fun x y ↦ BoundedContinuousFunction.dist_le_two_norm' hM x y⟩⟩
  map_add' u₁ u₂ := by
    obtain ⟨F₁, hF₁, h1⟩ := u₁.2
    obtain ⟨F₂, hF₂, h2⟩ := u₂.2
    have h12 : ∀ x : unitIntervalClosure, (F₁ + F₂) x = (u₁ + u₂).1 x := fun x ↦ by
      simp [h1 x, h2 x]
    ext x
    change -Δ (unitIntervalExt (u₁ + u₂).1) x.1 =
      -Δ (unitIntervalExt u₁.1) x.1 + -Δ (unitIntervalExt u₂.1) x.1
    rw [laplacian_unitIntervalExt_eq (u₁ + u₂) h12 x.2,
      laplacian_unitIntervalExt_eq u₁ h1 x.2, laplacian_unitIntervalExt_eq u₂ h2 x.2,
      hF₁.contDiffAt.laplacian_add hF₂.contDiffAt]
    ring
  map_smul' c u := by
    obtain ⟨F, hF, h⟩ := u.2
    have hcu : ∀ x : unitIntervalClosure, (c • F) x = (c • u).1 x := fun x ↦ by simp [h x]
    ext x
    change -Δ (unitIntervalExt (c • u).1) x.1 = c • -Δ (unitIntervalExt u.1) x.1
    rw [laplacian_unitIntervalExt_eq (c • u) hcu x.2, laplacian_unitIntervalExt_eq u h x.2,
      InnerProductSpace.laplacian_smul c hF.contDiffAt, smul_eq_mul, smul_eq_mul]
    ring

private lemma not_mem_range_unitInterval_val {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) :
    x ∉ Set.range (Subtype.val : unitIntervalDomain → EuclideanSpace ℝ (Fin 1)) :=
  fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)

/-- Pointwise negative 1D Laplacian extended by `0` off `(0, 1)`, for evaluating
`elmStrongLoss` and `elmGramMatrix`. -/
def unitIntervalNegLaplacianFun : unitIntervalC2 →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) → ℝ) where
  toFun u := Function.extend Subtype.val (unitIntervalNegLaplacian u) 0
  map_add' u₁ u₂ := by
    ext x
    by_cases hx : x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))
    · simp only [Pi.add_apply]
      rw [map_add, Subtype.coe_injective.extend_apply
          (⇑(unitIntervalNegLaplacian u₁ + unitIntervalNegLaplacian u₂)) 0
          (⟨x, hx⟩ : unitIntervalDomain),
        Subtype.coe_injective.extend_apply (unitIntervalNegLaplacian u₁) 0 ⟨x, hx⟩,
        Subtype.coe_injective.extend_apply (unitIntervalNegLaplacian u₂) 0 ⟨x, hx⟩]
      rfl
    · simp [Function.extend_apply' _ _ _ (not_mem_range_unitInterval_val hx)]
  map_smul' c u := by
    ext x
    by_cases hx : x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [map_smul, Subtype.coe_injective.extend_apply
          (⇑(c • unitIntervalNegLaplacian u)) 0 (⟨x, hx⟩ : unitIntervalDomain),
        Subtype.coe_injective.extend_apply (unitIntervalNegLaplacian u) 0 ⟨x, hx⟩]
      rfl
    · simp [Function.extend_apply' _ _ _ (not_mem_range_unitInterval_val hx)]

/-- Pointwise evaluation of `unitIntervalNegLaplacianFun` on `unitIntervalC2OfContDiff` inside
`(0, 1)`. -/
theorem unitIntervalNegLaplacianFun_ofContDiff_apply_of_mem (F : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hF : ContDiff ℝ 2 F) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) :
    unitIntervalNegLaplacianFun (unitIntervalC2OfContDiff F hF) x = -Δ F x := by
  change Function.extend Subtype.val
    (unitIntervalNegLaplacian (unitIntervalC2OfContDiff F hF)) 0 x = -Δ F x
  rw [Subtype.coe_injective.extend_apply (unitIntervalNegLaplacian (unitIntervalC2OfContDiff F hF))
    0 (⟨x, hx⟩ : unitIntervalDomain)]
  change -Δ (unitIntervalExt (unitIntervalC2OfContDiff F hF).1) x = -Δ F x
  rw [laplacian_unitIntervalExt_eq (unitIntervalC2OfContDiff F hF) (fun _ ↦ rfl) hx]

/-- Boundary restriction operator on `frontier unitIntervalDomain`. -/
def unitIntervalBoundaryEval :
    unitIntervalC2 →ₗ[ℝ]
      (↥(frontier (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) → ℝ) where
  toFun u x := u.1 ⟨x.1, frontier_subset_closure x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `unitIntervalBoundaryEval`. -/
@[simp]
theorem unitIntervalBoundaryEval_apply (u : unitIntervalC2)
    (x : ↥(frontier (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))) :
    unitIntervalBoundaryEval u x = u.1 ⟨x.1, frontier_subset_closure x.2⟩ := rfl

/-- Two-feature sine ELM basis `ψ₀(x) = sin(π x)` and `ψ₁(x) = sin(2π x)` in `unitIntervalC2`. -/
def elmUnitIntervalBasis : Fin 2 → unitIntervalC2 :=
  ![unitIntervalC2OfContDiff (boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1))
      ((contDiff_boxSineMode _ _ _).of_le le_top),
    unitIntervalC2OfContDiff (boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2))
      ((contDiff_boxSineMode _ _ _).of_le le_top)]

private def elmUnitIntervalModeFreq : Fin 2 → ℕ := ![1, 2]

private lemma elmUnitIntervalBasis_eq (j : Fin 2) :
    elmUnitIntervalBasis j =
      unitIntervalC2OfContDiff
        (boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ elmUnitIntervalModeFreq j))
        ((contDiff_boxSineMode _ _ _).of_le le_top) := by
  fin_cases j <;> rfl

private lemma unitIntervalNegLaplacianFun_basis_apply (j : Fin 2)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) :
    unitIntervalNegLaplacianFun (elmUnitIntervalBasis j) x =
      ((elmUnitIntervalModeFreq j : ℝ) * π) ^ 2 *
        boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
          (fun _ ↦ elmUnitIntervalModeFreq j) x := by
  rw [elmUnitIntervalBasis_eq, unitIntervalNegLaplacianFun_ofContDiff_apply_of_mem _ _ hx,
    laplacian_boxSineMode]
  simp only [Fin.sum_univ_one, sub_zero, div_one]
  ring

private lemma elmUnitIntervalGram_eq_diagonal :
    elmGramMatrix unitIntervalDomain unitIntervalNegLaplacianFun elmUnitIntervalBasis =
      Matrix.diagonal ![π ^ 4 / 2, 8 * π ^ 4] := by
  ext j k
  rw [elmGramMatrix_apply]
  have hcongr : ∫ x in (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))),
      unitIntervalNegLaplacianFun (elmUnitIntervalBasis j) x *
        unitIntervalNegLaplacianFun (elmUnitIntervalBasis k) x =
      ∫ x in (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))),
        (((elmUnitIntervalModeFreq j : ℝ) * π) ^ 2 *
          ((elmUnitIntervalModeFreq k : ℝ) * π) ^ 2) *
          (boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
            (fun _ ↦ elmUnitIntervalModeFreq j) x *
           boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
            (fun _ ↦ elmUnitIntervalModeFreq k) x) := by
    refine setIntegral_congr_fun unitIntervalDomain.isOpen.measurableSet fun x hx ↦ ?_
    rw [unitIntervalNegLaplacianFun_basis_apply j hx,
      unitIntervalNegLaplacianFun_basis_apply k hx]
    ring
  rw [hcongr, integral_const_mul, unitIntervalDomain_def,
    setIntegral_boxSineMode_mul (fun _ ↦ zero_lt_one)
      (fun _ ↦ by fin_cases j <;> decide) (fun _ ↦ by fin_cases k <;> decide)]
  fin_cases j <;> fin_cases k
  · simp [elmUnitIntervalModeFreq]
    ring
  · have hne : (fun _ : Fin 1 ↦ elmUnitIntervalModeFreq 0) ≠
        fun _ : Fin 1 ↦ elmUnitIntervalModeFreq 1 := fun h ↦ by
      simpa [elmUnitIntervalModeFreq] using congrFun h 0
    simp [hne]
  · have hne : (fun _ : Fin 1 ↦ elmUnitIntervalModeFreq 1) ≠
        fun _ : Fin 1 ↦ elmUnitIntervalModeFreq 0 := fun h ↦ by
      simpa [elmUnitIntervalModeFreq] using congrFun h 0
    simp [hne]
  · simp [elmUnitIntervalModeFreq]
    ring

private lemma norm_elmUnitIntervalBasis_zero : ‖elmUnitIntervalBasis 0‖ = 1 := by
  change ‖(elmUnitIntervalBasis 0).1‖ = 1
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ ?_) ?_
  · dsimp only [elmUnitIntervalBasis, Matrix.cons_val_zero]
    rw [unitIntervalC2OfContDiff_apply, boxSineMode_apply, Fin.prod_univ_one,
      Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    have hx₀ : x₀ ∈ unitIntervalClosure :=
      subset_closure ((mem_unitIntervalDomain_iff x₀).mpr ⟨by norm_num, by norm_num⟩)
    have heval : (elmUnitIntervalBasis 0).1 ⟨x₀, hx₀⟩ = 1 := by
      dsimp only [elmUnitIntervalBasis, Matrix.cons_val_zero]
      rw [unitIntervalC2OfContDiff_apply, boxSineMode_apply, Fin.prod_univ_one]
      have hx₀0 : x₀ 0 = 1 / 2 := rfl
      rw [hx₀0, Nat.cast_one]
      have harg : (1 : ℝ) * π * (1 / 2 - 0) / (1 - 0) = π / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
    calc (1 : ℝ) = ‖(elmUnitIntervalBasis 0).1 ⟨x₀, hx₀⟩‖ := by rw [heval, norm_one]
      _ ≤ ‖(elmUnitIntervalBasis 0).1‖ :=
          (elmUnitIntervalBasis 0).1.norm_coe_le_norm ⟨x₀, hx₀⟩

/-- **Concrete 1D ELM Non-Vacuity and Scale-Independence Witness on $(0, 1)$.**
For the 2-feature sine basis `ψ = [sin(π x), sin(2π x)]` on `(0, 1)` under `-Δ`:
1. Every `elmTrial ψ α` satisfies the homogeneous Dirichlet boundary condition
   `B (elmTrial ψ α) = 0`.
2. `elmGramMatrix` equals `diag(π⁴ / 2, 8 π⁴)` and is positive definite.
3. For `f(x) = π² sin(π x)`, `α* = ![1, 0]` is the unique global minimizer of `elmStrongLoss` and
   `elmTrial ψ α*` recovers the exact solution `ψ₀`.
4. The ELM amplitude scale `elmAmplitudeScale (elmTrial ψ α*)` equals `1`, and the normalized
   source `elmAmplitudeScale (elmTrial ψ (elmNormalSol ... (c • f) ...)) • (c • f)` is strictly
   invariant (`= f`) for every `c > 0`. -/
theorem elmUnitInterval_witness :
    let A := unitIntervalNegLaplacianFun
    let B := unitIntervalBoundaryEval
    let ψ := elmUnitIntervalBasis
    let f := A (ψ 0)
    let αStar : Fin 2 → ℝ := ![1, 0]
    (∀ α : Fin 2 → ℝ, B (elmTrial ψ α) = 0) ∧
      (elmGramMatrix unitIntervalDomain A ψ).PosDef ∧
      (∃! α : Fin 2 → ℝ, IsMinOn (elmStrongLoss unitIntervalDomain A f ψ) Set.univ α) ∧
      elmNormalSol unitIntervalDomain A f ψ = αStar ∧
      elmTrial ψ αStar = ψ 0 ∧
      elmAmplitudeScale (elmTrial ψ αStar) = 1 ∧
      ∀ c : ℝ, 0 < c →
        elmAmplitudeScale (elmTrial ψ (elmNormalSol unitIntervalDomain A (c • f) ψ)) • (c • f) =
          f := by
  intro A B ψ f αStar
  have hB_basis : ∀ j : Fin 2, B (ψ j) = 0 := fun j ↦ by
    ext x
    dsimp only [B, ψ]
    rw [unitIntervalBoundaryEval_apply, elmUnitIntervalBasis_eq,
      unitIntervalC2OfContDiff_apply]
    exact boxSineMode_eq_zero_on_frontier (fun _ ↦ zero_lt_one) _
      (by rw [← unitIntervalDomain_def]; exact x.2)
  have hG_posDef : (elmGramMatrix unitIntervalDomain A ψ).PosDef := by
    rw [elmUnitIntervalGram_eq_diagonal]
    refine Matrix.PosDef.diagonal fun j ↦ ?_
    fin_cases j <;> dsimp <;> positivity
  have hmom : elmMomentVec unitIntervalDomain A f ψ = ![π ^ 4 / 2, 0] := by
    ext j
    have hmul : elmMomentVec unitIntervalDomain A f ψ j =
        elmGramMatrix unitIntervalDomain A ψ j 0 := by
      rw [elmMomentVec_apply, elmGramMatrix_apply]
      refine setIntegral_congr_fun unitIntervalDomain.isOpen.measurableSet fun x _ ↦ ?_
      dsimp only [f]
      ring
    rw [hmul, elmUnitIntervalGram_eq_diagonal]
    fin_cases j <;> simp
  have hnorm_eq : elmGramMatrix unitIntervalDomain A ψ *ᵥ αStar =
      elmMomentVec unitIntervalDomain A f ψ := by
    rw [elmUnitIntervalGram_eq_diagonal, hmom]
    ext j
    fin_cases j <;> simp [αStar, Matrix.mulVec_diagonal]
  have hsol : elmNormalSol unitIntervalDomain A f ψ = αStar :=
    hG_posDef.mulVec_injective
      ((elmGramMatrix_mulVec_elmNormalSol unitIntervalDomain A f ψ hG_posDef).trans
        hnorm_eq.symm)
  have htrial : elmTrial ψ αStar = ψ 0 := by
    rw [elmTrial_def, Fin.sum_univ_two]
    simp [αStar]
  have hscale_one : elmAmplitudeScale (elmTrial ψ αStar) = 1 := by
    rw [htrial, elmAmplitudeScale_def, norm_elmUnitIntervalBasis_zero, inv_one]
  have hAA : ∀ j k : Fin 2, IntegrableOn (fun x ↦ A (ψ j) x * A (ψ k) x)
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) := fun j k ↦ by
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      (((elmUnitIntervalModeFreq j : ℝ) * π) ^ 2 *
        boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
          (fun _ ↦ elmUnitIntervalModeFreq j) x) *
      (((elmUnitIntervalModeFreq k : ℝ) * π) ^ 2 *
        boxSineMode (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
          (fun _ ↦ elmUnitIntervalModeFreq k) x)
    have hg_cont : Continuous g :=
      (continuous_const.mul (contDiff_boxSineMode _ _ _).continuous).mul
        (continuous_const.mul (contDiff_boxSineMode _ _ _).continuous)
    have hg_int : IntegrableOn g (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) :=
      (hg_cont.continuousOn.integrableOn_compact isCompact_unitIntervalClosure).mono_set
        subset_closure
    refine hg_int.congr_fun (fun x hx ↦ ?_) unitIntervalDomain.isOpen.measurableSet
    dsimp only [g, A, ψ]
    rw [unitIntervalNegLaplacianFun_basis_apply j hx,
      unitIntervalNegLaplacianFun_basis_apply k hx]
  have hf2 : IntegrableOn (fun x ↦ (f x) ^ 2)
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
    simpa only [sq] using hAA 0 0
  have hfA : ∀ j : Fin 2, IntegrableOn (fun x ↦ f x * A (ψ j) x)
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) := fun j ↦ hAA 0 j
  refine ⟨fun α ↦ boundary_elmTrial_eq_zero B ψ hB_basis α, hG_posDef,
    existsUnique_isMinOn_elmStrongLoss_of_posDef unitIntervalDomain A f ψ hf2 hAA hfA hG_posDef,
    hsol, htrial, hscale_one, fun c hc ↦ ?_⟩
  rw [elmNormalizedSource_normalSol_smul_pos unitIntervalDomain A f ψ hc, hsol, hscale_one,
    one_smul]

end UnitIntervalWitness

end Papers.arxiv_2308_11503

end
