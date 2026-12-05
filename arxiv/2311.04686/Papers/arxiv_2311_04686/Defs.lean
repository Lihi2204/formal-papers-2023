module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Core Definitions for RF-TCA and FedRF-TCA (`arXiv:2311.04686`)

This module defines the mathematical objects of Zhanbo Feng, Yuanjie Wang, Jie Li, Fan Yang,
Jiong Lou, Tiebin Mi, Robert C. Qiu, and Zhenyu Liao, *Robust and Communication-Efficient
Federated Domain Adaptation via Random Features* (`arXiv:2311.04686`), on canonical `Mathlib`
and `TauCeti` matrix and probability carriers.

## Main definitions

* `centeringMatrix`: the centering projection `H = I_n - (1 / n) 1_n 1_nᵀ` (§2.2).
* `tcaLabelVec`: the normalized source/target MMD label vector `ℓ` (`eq:def_ell`).
* `vanillaTcaLoss`, `regularizedTcaLoss`, `rfTcaLoss`: the objective functions of vanilla TCA
  (`eq:vanilla_TCA`), Regularized TCA (`eq:alternative_TCA`), and RF-TCA (`eq:RF_TCA`).
* `vanillaTcaMatrix`, `schurTcaKernel`, `rTcaOperator`, `rfTcaOperator`: the equivalent
  Sherman–Morrison operators `A`, `A_R`, and `A_RF` (`eq:def_A`, `eq:R_TCA_solution_eigen_sym`,
  `eq:def_A_RF`, `eq:RF_TCA_1`).
* `gaussianKernelMatrix` and `intrinsicDim`: the Gaussian RBF kernel matrix `K_Gauss` and its
  intrinsic dimension `dim(K) = tr(K) / ‖K‖₂` (§1.2, §3.2).
* `rffMatrix`, `rffGramMatrix`, and `rffMeasure`: the Random Fourier Features matrix
  `Σ ∈ ℝ^{2N × n}`, its Gram matrix `Σᵀ Σ`, and its i.i.d. Gaussian law (`def:RFF`, `eq:def_RFF`).
* `UfdaSystem`, `fedRfTcaMmdLoss`, and `fedSourceLoss`: the Unsupervised Federated Domain
  Adaptation setup (`def:UFDA` §2.4) and pairwise FedRF-TCA losses (`eq:def_mmd_loss`,
  `eq:source_loss`).

## Main results

* Symmetry, idempotence, positive semidefiniteness, and operator-norm bounds for
  `centeringMatrix`.
* Norm-squared and centering identities for `tcaLabelVec` (`‖ℓ‖₂² = n / (n_S n_T)`, `H ℓ = ℓ`).
* Cosine-sum representation, symmetry, unit diagonal, and positive semidefiniteness of
  `rffGramMatrix` and `gaussianKernelMatrix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2311_04686

/-! ### 1. Centering Matrix `H` and Label Vector `ℓ` -/

section CenteringAndLabel

/-- The all-ones vector `1_n ∈ ℝ^n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Evaluation of `onesVec`. -/
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- The `n × n` centering matrix `H = I_n - (1 / n) 1_n 1_nᵀ` (§2.2). -/
def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - ((n : ℝ)⁻¹) • Matrix.vecMulVec (onesVec n) (onesVec n)

/-- Entrywise formula for `centeringMatrix`. -/
theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
  simp [centeringMatrix, Matrix.one_apply, Matrix.vecMulVec_apply, onesVec]

/-- `centeringMatrix n` is symmetric. -/
theorem centeringMatrix_isSymm (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j
  simp [centeringMatrix_apply, eq_comm]

/-- Transpose of `centeringMatrix n`. -/
@[simp]
theorem centeringMatrix_transpose (n : ℕ) : (centeringMatrix n)ᵀ = centeringMatrix n :=
  centeringMatrix_isSymm n

/-- `centeringMatrix n` is Hermitian. -/
theorem centeringMatrix_isHermitian (n : ℕ) : (centeringMatrix n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (centeringMatrix_isSymm n)

/-- `centeringMatrix n` annihilates the all-ones vector for `n ≥ 1`. -/
theorem centeringMatrix_mulVec_ones (n : ℕ) (hn : 1 ≤ n) :
    centeringMatrix n *ᵥ onesVec n = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, onesVec, mul_one,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  field_simp [hn0]
  ring

/-- `centeringMatrix n` is idempotent: `H * H = H`. -/
@[simp]
theorem centeringMatrix_mul_self (n : ℕ) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    ext i j
    simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
    ring

/-- Action of `centeringMatrix n` on any vector `v : Fin n → ℝ`: subtracts its mean. -/
theorem centeringMatrix_mulVec_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (centeringMatrix n *ᵥ v) i = v i - (n : ℝ)⁻¹ * ∑ j : Fin n, v j := by
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

/-- `centeringMatrix n` fixes every zero-sum vector. -/
theorem centeringMatrix_mulVec_of_sum_eq_zero {n : ℕ} {v : Fin n → ℝ}
    (hv : ∑ i : Fin n, v i = 0) : centeringMatrix n *ᵥ v = v := by
  ext i
  rw [centeringMatrix_mulVec_apply, hv, mul_zero, sub_zero]

/-- `centeringMatrix n` is positive semidefinite. -/
theorem centeringMatrix_posSemidef (n : ℕ) : (centeringMatrix n).PosSemidef := by
  have hsq : centeringMatrix n = (centeringMatrix n)ᴴ * centeringMatrix n := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, centeringMatrix_transpose,
      centeringMatrix_mul_self]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (centeringMatrix n)

/-- Euclidean quadratic form of `centeringMatrix n` is bounded above by `‖v‖₂²`. -/
theorem dotProduct_centeringMatrix_mulVec_le (n : ℕ) (v : Fin n → ℝ) :
    v ⬝ᵥ (centeringMatrix n *ᵥ v) ≤ v ⬝ᵥ v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    have hsum : v ⬝ᵥ (centeringMatrix n *ᵥ v) =
        v ⬝ᵥ v - (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 := by
      simp only [dotProduct, centeringMatrix_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
      congr 1
      calc
        ∑ i : Fin n, v i * ((n : ℝ)⁻¹ * ∑ j : Fin n, v j)
          = (∑ i : Fin n, v i) * ((n : ℝ)⁻¹ * ∑ j : Fin n, v j) := (Finset.sum_mul ..).symm
        _ = (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 := by ring
    rw [hsum]
    have hnn : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, v i) ^ 2 := mul_nonneg hpos (sq_nonneg _)
    linarith

/-- The spectral operator norm of `centeringMatrix n` is at most `1`. -/
theorem norm_centeringMatrix_le_one (n : ℕ) : ‖centeringMatrix n‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h1 : ‖(Matrix.toEuclideanLin (centeringMatrix n)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hH : ∀ i, ‖((centeringMatrix n).toEuclideanLin x) i‖ ^ 2 =
        ((centeringMatrix n *ᵥ x.ofLp) i) ^ 2 := fun i ↦ by
      simp [Real.norm_eq_abs, Matrix.toLpLin_apply]
    simp_rw [hH, Real.norm_eq_abs, sq_abs]
    have hlhs : ∑ i : Fin n, ((centeringMatrix n *ᵥ x.ofLp) i) ^ 2 =
        x.ofLp ⬝ᵥ (centeringMatrix n *ᵥ x.ofLp) := by
      have hmul : (centeringMatrix n *ᵥ x.ofLp) ⬝ᵥ (centeringMatrix n *ᵥ x.ofLp) =
          x.ofLp ⬝ᵥ (centeringMatrix n *ᵥ x.ofLp) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose,
          Matrix.mulVec_mulVec, centeringMatrix_mul_self, dotProduct_comm]
      simpa [dotProduct, sq] using hmul
    rw [hlhs]
    simpa [dotProduct, sq] using dotProduct_centeringMatrix_mulVec_le n x.ofLp
  have hclm : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (centeringMatrix n)) x = (Matrix.toEuclideanLin (centeringMatrix n)) x := rfl
  rw [hclm]
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin (centeringMatrix n)) x), norm_nonneg x]

/-- For `n ≥ 2`, the spectral operator norm of `centeringMatrix n` equals `1`. -/
theorem norm_centeringMatrix_eq_one {n : ℕ} (hn : 2 ≤ n) : ‖centeringMatrix n‖ = 1 := by
  refine le_antisymm (norm_centeringMatrix_le_one n) ?_
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v : Fin n → ℝ := fun i ↦ if i = i0 then 1 else if i = i1 then -1 else 0
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair h01]
      simp [v, h01.symm]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [v, hx.1, hx.2]
  have hv_fix : centeringMatrix n *ᵥ v = v := centeringMatrix_mulVec_of_sum_eq_zero hv_sum
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 : x i0 = 0 := by simp [hx0]
    simp [x, v] at h0
  have hmul : (Matrix.toEuclideanLin (centeringMatrix n)) x = x := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply, x] using hv_fix
  have hle : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (centeringMatrix n)) x‖ ≤
      ‖centeringMatrix n‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (centeringMatrix n)) x
  rw [Matrix.toEuclideanCLM_apply, hmul] at hle
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  nlinarith

/-- Number of source samples indexed by `isSource : Fin n → Bool`. -/
def sourceCount {n : ℕ} (isSource : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ isSource i = true).card

/-- Number of target samples indexed by `isSource : Fin n → Bool`. -/
def targetCount {n : ℕ} (isSource : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ isSource i = false).card

/-- Filtered-cardinality formula for `sourceCount`. -/
theorem sourceCount_eq_card {n : ℕ} (isSource : Fin n → Bool) :
    sourceCount isSource = (Finset.univ.filter fun i ↦ isSource i = true).card := by rfl

/-- Filtered-cardinality formula for `targetCount`. -/
theorem targetCount_eq_card {n : ℕ} (isSource : Fin n → Bool) :
    targetCount isSource = (Finset.univ.filter fun i ↦ isSource i = false).card := by rfl

/-- `sourceCount + targetCount = n`. -/
theorem sourceCount_add_targetCount {n : ℕ} (isSource : Fin n → Bool) :
    sourceCount isSource + targetCount isSource = n := by
  unfold sourceCount targetCount
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ isSource i = true)
      (Finset.univ.filter fun i ↦ isSource i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i ↦ isSource i = true) ∪
      (Finset.univ.filter fun i ↦ isSource i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases isSource i <;> simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- The normalized source/target label vector `ℓ ∈ ℝ^n` (`eq:def_ell`):
`ℓ_i = 1 / n_S` for source indices and `ℓ_i = -1 / n_T` for target indices. -/
def tcaLabelVec {n : ℕ} (isSource : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦
    if isSource i then ((sourceCount isSource : ℝ)⁻¹)
    else -((targetCount isSource : ℝ)⁻¹)

/-- Entrywise formula for `tcaLabelVec`. -/
theorem tcaLabelVec_apply {n : ℕ} (isSource : Fin n → Bool) (i : Fin n) :
    tcaLabelVec isSource i =
      if isSource i then ((sourceCount isSource : ℝ)⁻¹)
      else -((targetCount isSource : ℝ)⁻¹) := by rfl

/-- The sum of entries of `tcaLabelVec` is zero when both source and target are nonempty. -/
theorem sum_tcaLabelVec {n : ℕ} {isSource : Fin n → Bool}
    (hS : 0 < sourceCount isSource) (hT : 0 < targetCount isSource) :
    ∑ i : Fin n, tcaLabelVec isSource i = 0 := by
  have hS0 : (sourceCount isSource : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hT0 : (targetCount isSource : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hsplit : ∑ i : Fin n, tcaLabelVec isSource i =
      (∑ i ∈ Finset.univ.filter (fun i ↦ isSource i = true), ((sourceCount isSource : ℝ)⁻¹)) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ isSource i = false),
        -((targetCount isSource : ℝ)⁻¹)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ isSource i = true)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have ht : isSource i = true := (Finset.mem_filter.mp hi).2
      simp [tcaLabelVec, ht]
    · have hfilt : Finset.univ.filter (fun i ↦ ¬isSource i = true) =
          Finset.univ.filter (fun i ↦ isSource i = false) := by
        ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hf : isSource i = false := (Finset.mem_filter.mp hi).2
      simp [tcaLabelVec, hf]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change (sourceCount isSource : ℝ) * (sourceCount isSource : ℝ)⁻¹ +
      (targetCount isSource : ℝ) * -((targetCount isSource : ℝ)⁻¹) = 0
  field_simp [hS0, hT0]
  ring

/-- `H *ᵥ ℓ = ℓ` whenever both source and target are nonempty. -/
theorem centeringMatrix_mulVec_tcaLabelVec {n : ℕ} {isSource : Fin n → Bool}
    (hS : 0 < sourceCount isSource) (hT : 0 < targetCount isSource) :
    centeringMatrix n *ᵥ tcaLabelVec isSource = tcaLabelVec isSource :=
  centeringMatrix_mulVec_of_sum_eq_zero (sum_tcaLabelVec hS hT)

/-- Exact squared Euclidean norm `‖ℓ‖₂² = n / (n_S * n_T)` (`eq:def_ell`,
`rem:regu_vanilla_TCA`). -/
theorem tcaLabelVec_dotProduct_self {n : ℕ} {isSource : Fin n → Bool}
    (hS : 0 < sourceCount isSource) (hT : 0 < targetCount isSource) :
    tcaLabelVec isSource ⬝ᵥ tcaLabelVec isSource =
      (n : ℝ) / ((sourceCount isSource : ℝ) * (targetCount isSource : ℝ)) := by
  have hS0 : (sourceCount isSource : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hT0 : (targetCount isSource : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hsum_card : (sourceCount isSource : ℝ) + (targetCount isSource : ℝ) = (n : ℝ) := by
    exact_mod_cast sourceCount_add_targetCount isSource
  have hsplit : tcaLabelVec isSource ⬝ᵥ tcaLabelVec isSource =
      (∑ i ∈ Finset.univ.filter (fun i ↦ isSource i = true),
        ((sourceCount isSource : ℝ)⁻¹) ^ 2) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ isSource i = false),
        ((targetCount isSource : ℝ)⁻¹) ^ 2) := by
    unfold dotProduct
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ isSource i = true)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have ht : isSource i = true := (Finset.mem_filter.mp hi).2
      simp [tcaLabelVec, ht, sq]
    · have hfilt : Finset.univ.filter (fun i ↦ ¬isSource i = true) =
          Finset.univ.filter (fun i ↦ isSource i = false) := by
        ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hf : isSource i = false := (Finset.mem_filter.mp hi).2
      simp [tcaLabelVec, hf, sq]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change (sourceCount isSource : ℝ) * ((sourceCount isSource : ℝ)⁻¹) ^ 2 +
      (targetCount isSource : ℝ) * ((targetCount isSource : ℝ)⁻¹) ^ 2 =
      (n : ℝ) / ((sourceCount isSource : ℝ) * (targetCount isSource : ℝ))
  rw [← hsum_card]
  field_simp [hS0, hT0]
  ring

end CenteringAndLabel

/-! ### 2. Vanilla TCA, R-TCA, and RF-TCA Objectives and Operators -/

section TcaDefinitions

/-- Vanilla TCA objective function
`L_γ(W) = tr(Wᵀ K ℓ ℓᵀ K W) + γ tr(Wᵀ W)` (`eq:vanilla_TCA`). -/
def vanillaTcaLoss {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (Wᵀ * K * Matrix.vecMulVec ℓ ℓ * K * W).trace + γ * (Wᵀ * W).trace

/-- Regularized TCA (R-TCA) objective function
`L̃_γ(W) = tr(Wᵀ K ℓ ℓᵀ K W) + γ tr(Wᵀ K W)` (`eq:alternative_TCA`). -/
def regularizedTcaLoss {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (Wᵀ * K * Matrix.vecMulVec ℓ ℓ * K * W).trace + γ * (Wᵀ * K * W).trace

/-- Feasibility constraint for vanilla TCA and R-TCA: `Wᵀ K H K W = I_m`
(`eq:vanilla_TCA`, `eq:alternative_TCA`). -/
def IsTcaFeasible {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Wᵀ * K * centeringMatrix n * K * W = 1

/-- RF-TCA objective function
`tr(Wᵀ Φ ℓ ℓᵀ Φᵀ W) + γ tr(Wᵀ W)` (`eq:RF_TCA`). -/
def rfTcaLoss {N n m : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) : ℝ :=
  (Wᵀ * Φ * Matrix.vecMulVec ℓ ℓ * Φᵀ * W).trace + γ * (Wᵀ * W).trace

/-- Feasibility constraint for RF-TCA: `Wᵀ Φ H Φᵀ W = I_m` (`eq:RF_TCA`). -/
def IsRfTcaFeasible {N n m : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) : Prop :=
  Wᵀ * Φ * centeringMatrix n * Φᵀ * W = 1

/-- The symmetric matrix `A = H (K² - K² ℓ ℓᵀ K² / (γ + ℓᵀ K² ℓ)) H` of Lemma 1 (`eq:def_A`). -/
def vanillaTcaMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let K2 := K * K
  let H := centeringMatrix n
  H * (K2 - (γ + ℓ ⬝ᵥ (K2 *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (K2 *ᵥ ℓ) (K2 *ᵥ ℓ)) * H

/-- The regularized Schur-complement kernel map
`f_γ(M) = M - (M ℓ ℓᵀ M) / (γ + ℓᵀ M ℓ)` appearing in `eq:R_TCA_solution_eigen_sym`,
`eq:RF_TCA_1`, and Corollary 1 (`coro:RF_TCA_concentration`). -/
def schurTcaKernel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M - (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (M *ᵥ ℓ) (M *ᵥ ℓ)

/-- The symmetric R-TCA eigenproblem matrix
`A_R = γ⁻¹ H (K - K ℓ ℓᵀ K / (γ + ℓᵀ K ℓ)) H` (`eq:R_TCA_solution_eigen_sym`,
`theo:perf_RF_TCA`). -/
def rTcaOperator {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  γ⁻¹ • (centeringMatrix n * schurTcaKernel K ℓ γ * centeringMatrix n)

/-- The symmetric RF-TCA eigenproblem matrix
`A_RF = γ⁻¹ H (Φᵀ Φ - Φᵀ Φ ℓ ℓᵀ Φᵀ Φ / (γ + ℓᵀ Φᵀ Φ ℓ)) H` (`eq:def_A_RF`, `eq:RF_TCA_1`). -/
def rfTcaOperator {N n : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  rTcaOperator (Φᵀ * Φ) ℓ γ

/-- Expansion of `vanillaTcaLoss` as MMD trace plus scaled Frobenius penalty. -/
theorem vanillaTcaLoss_eq_add {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    vanillaTcaLoss K ℓ γ W =
      (Wᵀ * K * Matrix.vecMulVec ℓ ℓ * K * W).trace + γ * (Wᵀ * W).trace := by rfl

/-- Expansion of `regularizedTcaLoss` as MMD trace plus RKHS penalty. -/
theorem regularizedTcaLoss_eq_add {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    regularizedTcaLoss K ℓ γ W =
      (Wᵀ * K * Matrix.vecMulVec ℓ ℓ * K * W).trace + γ * (Wᵀ * K * W).trace := by rfl

/-- Expansion of `rfTcaLoss` as MMD trace plus scaled Frobenius penalty. -/
theorem rfTcaLoss_eq_add {N n m : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ) (ℓ : Fin n → ℝ)
    (γ : ℝ) (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) :
    rfTcaLoss Φ ℓ γ W =
      (Wᵀ * Φ * Matrix.vecMulVec ℓ ℓ * Φᵀ * W).trace + γ * (Wᵀ * W).trace := by rfl

/-- Characterization of `IsTcaFeasible`. -/
theorem isTcaFeasible_iff {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    IsTcaFeasible K W ↔ Wᵀ * K * centeringMatrix n * K * W = 1 := by rfl

/-- Characterization of `IsRfTcaFeasible`. -/
theorem isRfTcaFeasible_iff {N n m : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) :
    IsRfTcaFeasible Φ W ↔ Wᵀ * Φ * centeringMatrix n * Φᵀ * W = 1 := by rfl

/-- Expansion of `vanillaTcaMatrix` in terms of `centeringMatrix` and `K²`. -/
theorem vanillaTcaMatrix_eq_mul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    vanillaTcaMatrix K ℓ γ =
      centeringMatrix n *
        (K * K - (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ •
          Matrix.vecMulVec ((K * K) *ᵥ ℓ) ((K * K) *ᵥ ℓ)) *
        centeringMatrix n := by rfl

/-- Rank-one subtraction formula for `schurTcaKernel`. -/
theorem schurTcaKernel_eq_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    schurTcaKernel M ℓ γ =
      M - (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (M *ᵥ ℓ) (M *ᵥ ℓ) := by rfl

/-- Centered-Schur formula for `rTcaOperator`. -/
theorem rTcaOperator_eq_smul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (γ : ℝ) :
    rTcaOperator K ℓ γ =
      γ⁻¹ • (centeringMatrix n * schurTcaKernel K ℓ γ * centeringMatrix n) := by rfl

/-- Identification of `rfTcaOperator Φ ℓ γ` with `rTcaOperator (Φᵀ * Φ) ℓ γ`. -/
theorem rfTcaOperator_eq_rTcaOperator {N n : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (γ : ℝ) :
    rfTcaOperator Φ ℓ γ = rTcaOperator (Φᵀ * Φ) ℓ γ := by rfl

/-- `schurTcaKernel M ℓ γ` is symmetric whenever `M` is symmetric. -/
theorem schurTcaKernel_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (ℓ : Fin n → ℝ) (γ : ℝ) : (schurTcaKernel M ℓ γ).IsSymm := by
  unfold schurTcaKernel
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  rw [show M j i = M i j from congrFun (congrFun hM i) j, mul_comm ((M *ᵥ ℓ) j)]

/-- `schurTcaKernel M ℓ γ` is Hermitian whenever `M` is Hermitian. -/
theorem schurTcaKernel_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (ℓ : Fin n → ℝ) (γ : ℝ) : (schurTcaKernel M ℓ γ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (schurTcaKernel_isSymm hM.isSymm ℓ γ)

/-- `rTcaOperator K ℓ γ` is symmetric whenever `K` is symmetric. -/
theorem rTcaOperator_isSymm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) (γ : ℝ) : (rTcaOperator K ℓ γ).IsSymm := by
  unfold rTcaOperator
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    centeringMatrix_transpose, schurTcaKernel_isSymm hK ℓ γ, Matrix.mul_assoc]

/-- `rTcaOperator K ℓ γ` is Hermitian whenever `K` is Hermitian. -/
theorem rTcaOperator_isHermitian {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (ℓ : Fin n → ℝ) (γ : ℝ) : (rTcaOperator K ℓ γ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (rTcaOperator_isSymm hK.isSymm ℓ γ)

/-- `rfTcaOperator Φ ℓ γ` is always Hermitian. -/
theorem rfTcaOperator_isHermitian {N n : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (γ : ℝ) : (rfTcaOperator Φ ℓ γ).IsHermitian := by
  apply rTcaOperator_isHermitian
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `vanillaTcaMatrix K ℓ γ` is symmetric whenever `K` is symmetric. -/
theorem vanillaTcaMatrix_isSymm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) (γ : ℝ) : (vanillaTcaMatrix K ℓ γ).IsSymm := by
  have hK2 : (K * K).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hK]
  change (centeringMatrix n * schurTcaKernel (K * K) ℓ γ * centeringMatrix n).IsSymm
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, centeringMatrix_transpose,
    schurTcaKernel_isSymm hK2 ℓ γ, Matrix.mul_assoc]

end TcaDefinitions

/-! ### 3. Gaussian Kernel Matrix, Intrinsic Dimension, and Random Fourier Features -/

section GaussianKernelAndRFF

/-- The Gaussian (RBF) kernel matrix
`K_Gauss(i, j) = exp(-‖x_i - x_j‖₂² / (2 σ²))` for data matrix `X ∈ ℝ^{p × n}` (§3.2). -/
def gaussianKernelMatrix {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-(∑ k : Fin p, (X k i - X k j) ^ 2) / (2 * σ ^ 2))

/-- Entrywise formula for `gaussianKernelMatrix`. -/
theorem gaussianKernelMatrix_apply {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ)
    (i j : Fin n) :
    gaussianKernelMatrix σ X i j =
      Real.exp (-(∑ k : Fin p, (X k i - X k j) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- `gaussianKernelMatrix σ X` is symmetric. -/
theorem gaussianKernelMatrix_isSymm {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (gaussianKernelMatrix σ X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussianKernelMatrix_apply]
  congr 2
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- `gaussianKernelMatrix σ X` is Hermitian. -/
theorem gaussianKernelMatrix_isHermitian {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (gaussianKernelMatrix σ X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (gaussianKernelMatrix_isSymm σ X)

/-- Every diagonal entry of `gaussianKernelMatrix σ X` equals `1`. -/
@[simp]
theorem gaussianKernelMatrix_diag {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ) (i : Fin n) :
    gaussianKernelMatrix σ X i i = 1 := by
  simp [gaussianKernelMatrix_apply]

/-- The trace of `gaussianKernelMatrix σ X` equals `n`. -/
@[simp]
theorem trace_gaussianKernelMatrix {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (gaussianKernelMatrix σ X).trace = (n : ℝ) := by
  simp [Matrix.trace]

/-- Intrinsic dimension `dim(K) = tr(K) / ‖K‖₂` of a PSD matrix `K` (§1.2). -/
def intrinsicDim {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  K.trace / ‖K‖

/-- For `K = gaussianKernelMatrix σ X`, `intrinsicDim K = n / ‖K‖₂`. -/
theorem intrinsicDim_gaussianKernelMatrix {p n : ℕ} (σ : ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    intrinsicDim (gaussianKernelMatrix σ X) = (n : ℝ) / ‖gaussianKernelMatrix σ X‖ := by
  rw [intrinsicDim, trace_gaussianKernelMatrix]

/-- Random Fourier Feature matrix `Σ ∈ ℝ^{2N × n}` (`def:RFF`, `eq:def_RFF`), indexed by
`Fin N ⊕ Fin N` for the `cos` and `sin` blocks:
`Σ = N^{-1/2} [cos(Ω X); sin(Ω X)]`. -/
def rffMatrix {N p n : ℕ} (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl k => (Real.sqrt (N : ℝ))⁻¹ * Real.cos ((Ω * X) k j)
    | Sum.inr k => (Real.sqrt (N : ℝ))⁻¹ * Real.sin ((Ω * X) k j)

/-- The RFF Gram matrix `K̂ = Σᵀ Σ ∈ ℝ^{n × n}`. -/
def rffGramMatrix {N p n : ℕ} (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (rffMatrix Ω X)ᵀ * rffMatrix Ω X

/-- Entrywise formula for `rffMatrix` on the cosine (`Sum.inl`) block. -/
theorem rffMatrix_inl_apply {N p n : ℕ} (Ω : Matrix (Fin N) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) (k : Fin N) (j : Fin n) :
    rffMatrix Ω X (Sum.inl k) j = (Real.sqrt (N : ℝ))⁻¹ * Real.cos ((Ω * X) k j) := by rfl

/-- Entrywise formula for `rffMatrix` on the sine (`Sum.inr`) block. -/
theorem rffMatrix_inr_apply {N p n : ℕ} (Ω : Matrix (Fin N) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) (k : Fin N) (j : Fin n) :
    rffMatrix Ω X (Sum.inr k) j = (Real.sqrt (N : ℝ))⁻¹ * Real.sin ((Ω * X) k j) := by rfl

/-- Gram-product formula for `rffGramMatrix`. -/
theorem rffGramMatrix_eq_mul {N p n : ℕ} (Ω : Matrix (Fin N) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) :
    rffGramMatrix Ω X = (rffMatrix Ω X)ᵀ * rffMatrix Ω X := by rfl

/-- Single-feature rank-two cosine kernel matrix
`S(ω, X)_{ij} = cos(ωᵀ (x_i - x_j))`. -/
def rffAtomMatrix {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.cos (∑ k : Fin p, ω k * (X k i - X k j))

/-- Entrywise formula for `rffAtomMatrix`. -/
theorem rffAtomMatrix_apply {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ)
    (i j : Fin n) :
    rffAtomMatrix ω X i j = Real.cos (∑ k : Fin p, ω k * (X k i - X k j)) := by rfl

/-- `rffAtomMatrix ω X` equals `c cᵀ + s sᵀ` where `c_i = cos(ωᵀ x_i)` and `s_i = sin(ωᵀ x_i)`. -/
theorem rffAtomMatrix_eq_vecMulVec_add {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    rffAtomMatrix ω X =
      Matrix.vecMulVec (fun i ↦ Real.cos (∑ k : Fin p, ω k * X k i))
        (fun i ↦ Real.cos (∑ k : Fin p, ω k * X k i)) +
      Matrix.vecMulVec (fun i ↦ Real.sin (∑ k : Fin p, ω k * X k i))
        (fun i ↦ Real.sin (∑ k : Fin p, ω k * X k i)) := by
  ext i j
  simp only [rffAtomMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  have hsub : ∑ k : Fin p, ω k * (X k i - X k j) =
      (∑ k : Fin p, ω k * X k i) - (∑ k : Fin p, ω k * X k j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, Real.cos_sub]

/-- `rffAtomMatrix ω X` is positive semidefinite. -/
theorem rffAtomMatrix_posSemidef {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (rffAtomMatrix ω X).PosSemidef := by
  rw [rffAtomMatrix_eq_vecMulVec_add]
  refine Matrix.PosSemidef.add ?_ ?_
  · simpa [Matrix.vecMulVec_eq] using
      (Matrix.posSemidef_vecMulVec_self_star (fun i ↦ Real.cos (∑ k : Fin p, ω k * X k i)))
  · simpa [Matrix.vecMulVec_eq] using
      (Matrix.posSemidef_vecMulVec_self_star (fun i ↦ Real.sin (∑ k : Fin p, ω k * X k i)))

/-- `rffAtomMatrix ω X` is symmetric. -/
theorem rffAtomMatrix_isSymm {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (rffAtomMatrix ω X).IsSymm :=
  (rffAtomMatrix_posSemidef ω X).isHermitian.isSymm

/-- Every diagonal entry of `rffAtomMatrix ω X` equals `1`. -/
@[simp]
theorem rffAtomMatrix_diag {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) (i : Fin n) :
    rffAtomMatrix ω X i i = 1 := by
  simp [rffAtomMatrix_apply]

/-- The trace of `rffAtomMatrix ω X` equals `n`. -/
@[simp]
theorem trace_rffAtomMatrix {p n : ℕ} (ω : Fin p → ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (rffAtomMatrix ω X).trace = (n : ℝ) := by
  simp [Matrix.trace]

/-- Average-of-atoms representation of `rffGramMatrix`:
`Σᵀ Σ = N⁻¹ ∑_{r : Fin N} rffAtomMatrix (Ω r) X`. -/
theorem rffGramMatrix_eq_avg_atoms {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    rffGramMatrix Ω X = ((N : ℝ)⁻¹) • ∑ r : Fin N, rffAtomMatrix (Ω r) X := by
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  ext i j
  simp only [rffGramMatrix, Matrix.mul_apply, Matrix.transpose_apply, rffMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, rffAtomMatrix_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hNnn]
  have hsub : ∑ k : Fin p, Ω r k * (X k i - X k j) = (Ω * X) r i - (Ω * X) r j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, Real.cos_sub]
  calc
    (Real.sqrt (N : ℝ))⁻¹ * Real.cos ((Ω * X) r i) *
        ((Real.sqrt (N : ℝ))⁻¹ * Real.cos ((Ω * X) r j)) +
      (Real.sqrt (N : ℝ))⁻¹ * Real.sin ((Ω * X) r i) *
        ((Real.sqrt (N : ℝ))⁻¹ * Real.sin ((Ω * X) r j))
      = ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
          (Real.cos ((Ω * X) r i) * Real.cos ((Ω * X) r j) +
            Real.sin ((Ω * X) r i) * Real.sin ((Ω * X) r j)) := by ring
    _ = (N : ℝ)⁻¹ * (Real.cos ((Ω * X) r i) * Real.cos ((Ω * X) r j) +
          Real.sin ((Ω * X) r i) * Real.sin ((Ω * X) r j)) := by rw [hsq]

/-- `rffGramMatrix Ω X` is positive semidefinite. -/
theorem rffGramMatrix_posSemidef {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (rffGramMatrix Ω X).PosSemidef := by
  simpa [rffGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (rffMatrix Ω X)

/-- `rffGramMatrix Ω X` is symmetric. -/
theorem rffGramMatrix_isSymm {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (rffGramMatrix Ω X).IsSymm :=
  (rffGramMatrix_posSemidef Ω X).isHermitian.isSymm

/-- `rffGramMatrix Ω X` is Hermitian. -/
theorem rffGramMatrix_isHermitian {N p n : ℕ}
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) :
    (rffGramMatrix Ω X).IsHermitian :=
  (rffGramMatrix_posSemidef Ω X).isHermitian

/-- Diagonal entries of `rffGramMatrix Ω X` equal `1` for `N ≥ 1`. -/
@[simp]
theorem rffGramMatrix_diag {N p n : ℕ} (hN : 1 ≤ N)
    (Ω : Matrix (Fin N) (Fin p) ℝ) (X : Matrix (Fin p) (Fin n) ℝ) (i : Fin n) :
    rffGramMatrix Ω X i i = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rffGramMatrix_eq_avg_atoms]
  simp [Matrix.sum_apply, hN0]

/-- Probability measure of a single RFF frequency row `ω ~ N(0, σ⁻² I_p)` (`def:RFF`). -/
def rffRowMeasure (p : ℕ) (σ : ℝ) : Measure (Fin p → ℝ) :=
  Measure.pi fun _ : Fin p ↦ gaussianReal 0 ((σ ^ 2)⁻¹).toNNReal

/-- Product-measure formula for `rffRowMeasure`. -/
theorem rffRowMeasure_eq_pi (p : ℕ) (σ : ℝ) :
    rffRowMeasure p σ = Measure.pi fun _ : Fin p ↦ gaussianReal 0 ((σ ^ 2)⁻¹).toNNReal := by rfl

/-- `rffRowMeasure p σ` is a probability measure. -/
instance instIsProbabilityMeasureRffRowMeasure (p : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rffRowMeasure p σ) := by
  unfold rffRowMeasure
  infer_instance

/-- `rffRowMeasure p σ` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_rffRowMeasure (p : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rffRowMeasure p σ) :=
  inferInstance

/-- Probability measure of the RFF frequency matrix `Ω ∈ ℝ^{N × p}` with i.i.d.
`N(0, σ⁻²)` entries (`def:RFF`). -/
def rffMeasure (N p : ℕ) (σ : ℝ) : Measure (Matrix (Fin N) (Fin p) ℝ) :=
  (Measure.pi fun _ : Fin N ↦ rffRowMeasure p σ).map Matrix.of

/-- Pushforward formula for `rffMeasure`. -/
theorem rffMeasure_eq_map (N p : ℕ) (σ : ℝ) :
    rffMeasure N p σ = (Measure.pi fun _ : Fin N ↦ rffRowMeasure p σ).map Matrix.of := by rfl

/-- `Matrix.of` is measure-preserving from the product row measure to `rffMeasure`. -/
theorem measurePreserving_of_rffMeasure (N p : ℕ) (σ : ℝ) :
    MeasurePreserving Matrix.of
      (Measure.pi fun _ : Fin N ↦ rffRowMeasure p σ) (rffMeasure N p σ) := by
  exact ⟨Matrix.measurable_of (Fin N) (Fin p) ℝ, rfl⟩

/-- `rffMeasure N p σ` is a probability measure. -/
instance instIsProbabilityMeasureRffMeasure (N p : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rffMeasure N p σ) := by
  refine ⟨?_⟩
  rw [rffMeasure, Measure.map_apply (Matrix.measurable_of (Fin N) (Fin p) ℝ) MeasurableSet.univ,
    Set.preimage_univ,
    show (Set.univ : Set (Fin N → Fin p → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp,
    Measure.pi_pi]
  simp

/-- `rffMeasure N p σ` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_rffMeasure (N p : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rffMeasure N p σ) :=
  inferInstance

/-- Integration bridge rewriting `rffMeasure N p σ` as a product measure over the `N` rows. -/
theorem integral_rffMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N p : ℕ) (σ : ℝ) {f : Matrix (Fin N) (Fin p) ℝ → E}
    (hf : AEStronglyMeasurable f (rffMeasure N p σ)) :
    ∫ Ω, f Ω ∂(rffMeasure N p σ) =
      ∫ Ω : Fin N → Fin p → ℝ, f (Matrix.of Ω) ∂(Measure.pi fun _ : Fin N ↦ rffRowMeasure p σ) :=
  MeasureTheory.integral_map (Matrix.measurable_of (Fin N) (Fin p) ℝ).aemeasurable hf

/-- Exact expectation of `cos(ωᵀ v)` under `rffRowMeasure p σ` (`σ ≠ 0`):
`E[cos(ωᵀ v)] = exp(-‖v‖₂² / (2 σ²))`. -/
theorem integral_cos_rffRowMeasure {p : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (v : Fin p → ℝ) :
    ∫ ω : Fin p → ℝ, Real.cos (∑ k : Fin p, ω k * v k) ∂(rffRowMeasure p σ) =
      Real.exp (-(∑ k : Fin p, (v k) ^ 2) / (2 * σ ^ 2)) := by
  have hpi :
      ∫ ω : Fin p → ℝ, Complex.exp (Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ))
        ∂(rffRowMeasure p σ) =
      ∏ k : Fin p, Complex.exp (-(v k : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) := by
    have hprod : (fun ω : Fin p → ℝ ↦
        Complex.exp (Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ))) =
        fun ω : Fin p → ℝ ↦ ∏ k : Fin p, Complex.exp (Complex.I * ((ω k * v k : ℝ) : ℂ)) := by
      ext ω
      rw [← Complex.exp_sum, Finset.mul_sum]
    rw [hprod]
    unfold rffRowMeasure
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun k (x : ℝ) ↦ Complex.exp (Complex.I * ((x * v k : ℝ) : ℂ)))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := ((σ ^ 2)⁻¹).toNNReal) (v k)
    rw [MeasureTheory.charFun_apply_real] at hcf
    have harg : ∀ x : ℝ, Complex.exp (Complex.I * ((x * v k : ℝ) : ℂ)) =
        Complex.exp ((v k : ℂ) * (x : ℂ) * Complex.I) := by
      intro x; congr 1; push_cast; ring
    simp_rw [harg]
    rw [hcf]
    have hnn : (((σ ^ 2)⁻¹).toNNReal : ℝ) = (σ ^ 2)⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg σ))
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hnn, Complex.ofReal_inv,
      Complex.ofReal_pow]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    field_simp [hσc]
  have _ : IsProbabilityMeasure (rffRowMeasure p σ) := isProbabilityMeasure_rffRowMeasure p σ
  have hint : Integrable (fun ω : Fin p → ℝ ↦
      Complex.exp (Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ))) (rffRowMeasure p σ) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with ω
    rw [show Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ) =
        ((∑ k : Fin p, ω k * v k : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_sum, mul_comm]]
    rw [Complex.norm_exp_ofReal_mul_I]
  have hre := congrArg Complex.re hpi
  have hcomm : (∫ ω : Fin p → ℝ,
      Complex.exp (Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ)) ∂(rffRowMeasure p σ)).re =
      ∫ ω : Fin p → ℝ,
        (Complex.exp (Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ))).re
        ∂(rffRowMeasure p σ) :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hcomm] at hre
  have hlhs : (fun ω : Fin p → ℝ ↦
      (Complex.exp (Complex.I * ∑ k : Fin p, ((ω k * v k : ℝ) : ℂ))).re) =
      fun ω : Fin p → ℝ ↦ Real.cos (∑ k : Fin p, ω k * v k) := by
    ext ω
    have hsum : (∑ k : Fin p, ((ω k * v k : ℝ) : ℂ)) = ((∑ k : Fin p, ω k * v k : ℝ) : ℂ) :=
      (Complex.ofReal_sum Finset.univ (fun k ↦ ω k * v k)).symm
    rw [hsum, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hlhs] at hre
  rw [hre, ← Complex.exp_sum]
  have hrhs : ∑ k : Fin p, -(v k : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) =
      ((-(∑ k : Fin p, (v k) ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) := by
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    push_cast
    rfl
  rw [hrhs, Complex.exp_ofReal_re]

/-- Every `gaussianKernelMatrix σ X` is positive semidefinite (for `σ ≠ 0`) because it equals
the expectation of the PSD random matrix `rffAtomMatrix ω X`. -/
theorem gaussianKernelMatrix_posSemidef_of_ne_zero {p n : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (X : Matrix (Fin p) (Fin n) ℝ) : (gaussianKernelMatrix σ X).PosSemidef := by
  have _ : IsProbabilityMeasure (rffRowMeasure p σ) := isProbabilityMeasure_rffRowMeasure p σ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gaussianKernelMatrix_isHermitian σ X, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (gaussianKernelMatrix σ X *ᵥ x) =
      ∫ ω : Fin p → ℝ, star x ⬝ᵥ (rffAtomMatrix ω X *ᵥ x) ∂(rffRowMeasure p σ) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    have hent_int : ∀ i j : Fin n,
        Integrable (fun ω : Fin p → ℝ ↦ x i * (rffAtomMatrix ω X i j * x j))
          (rffRowMeasure p σ) := fun i j ↦ by
      simp_rw [rffAtomMatrix_apply]
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (|x i| * |x j|) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hc : |Real.cos (∑ k : Fin p, ω k * (X k i - X k j))| ≤ 1 := Real.abs_cos_le_one _
      calc
        |x i| * (|Real.cos (∑ k : Fin p, ω k * (X k i - X k j))| * |x j|)
          ≤ |x i| * (1 * |x j|) := by gcongr
        _ = |x i| * |x j| := by ring
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hent_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hent_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
    congr 2
    simpa [gaussianKernelMatrix_apply, rffAtomMatrix_apply] using
      (integral_cos_rffRowMeasure hσ (fun k ↦ X k i - X k j)).symm
  rw [hquad]
  exact integral_nonneg fun ω ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (rffAtomMatrix_posSemidef ω X)).2 x

/-- The spectral operator norm of `gaussianKernelMatrix σ X` is at least `1` when `n ≥ 1`. -/
theorem one_le_norm_gaussianKernelMatrix {p n : ℕ} (hn : 1 ≤ n) (σ : ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) : 1 ≤ ‖gaussianKernelMatrix σ X‖ := by
  let i0 : Fin n := ⟨0, by omega⟩
  have h := Matrix.norm_apply_le_l2_opNorm (gaussianKernelMatrix σ X) i0 i0
  simpa [gaussianKernelMatrix_diag] using h

/-- For `n ≥ 1`, the spectral operator norm of `gaussianKernelMatrix σ X` is strictly positive. -/
theorem norm_gaussianKernelMatrix_pos {p n : ℕ} (hn : 1 ≤ n) (σ : ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) : 0 < ‖gaussianKernelMatrix σ X‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_gaussianKernelMatrix hn σ X)

/-- For `n ≥ 1`, `intrinsicDim (gaussianKernelMatrix σ X) ≥ 1`. -/
theorem one_le_intrinsicDim_gaussianKernelMatrix {p n : ℕ} (hn : 1 ≤ n) (σ : ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) : 1 ≤ intrinsicDim (gaussianKernelMatrix σ X) := by
  rw [intrinsicDim_gaussianKernelMatrix, one_le_div (norm_gaussianKernelMatrix_pos hn σ X)]
  let K := gaussianKernelMatrix σ X
  have hf : ∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hent : ∀ i j : Fin n, ‖K i j‖ ^ 2 ≤ 1 := fun i j ↦ by
      rw [Real.norm_eq_abs, sq_abs, show K i j = gaussianKernelMatrix σ X i j from rfl,
        gaussianKernelMatrix_apply]
      have hpos : 0 ≤ Real.exp (-(∑ k : Fin p, (X k i - X k j) ^ 2) / (2 * σ ^ 2)) :=
        (Real.exp_pos _).le
      have hle1 : Real.exp (-(∑ k : Fin p, (X k i - X k j) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)) (by positivity)
      nlinarith
    calc
      ∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent i j
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hS_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_sq : ‖K‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2 := by
    rw [Matrix.l2_opNorm_def]
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K‖ ≤
        Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) K) x‖ ^ 2 ≤
          (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ K i j) (fun j ↦ x j)
        simpa [Real.norm_eq_abs, sq_abs] using hcs
      have hsqrt : (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2) * ‖x‖) ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS_nn]
      nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) K) x),
        mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2)) (norm_nonneg x)]
    have hsq2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K‖ ^ 2 ≤
        (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2)) ^ 2 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) K),
        Real.sqrt_nonneg (∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ^ 2)]
    rwa [Real.sq_sqrt hS_nn] at hsq2
  nlinarith [norm_nonneg K, Nat.cast_nonneg (α := ℝ) n]

end GaussianKernelAndRFF

/-! ### 4. Federated Domain Adaptation (UFDA) and FedRF-TCA Losses (§2.4, §4) -/

section FederatedDA

/-- Unsupervised Federated Domain Adaptation (UFDA) system with `K` source domains and one
unlabeled target domain (Definition 1, §2.4). -/
structure UfdaSystem (K : ℕ) (Data Label : Type*) [MeasurableSpace Data]
    [MeasurableSpace Label] where
  /-- Source joint distributions `D_S^{(i)}` on `(Data × Label)` for `i : Fin K`. -/
  sourceDist : Fin K → Measure (Data × Label)
  /-- Each source domain distribution is a probability measure. -/
  isProb_source : ∀ i, IsProbabilityMeasure (sourceDist i)
  /-- Target joint distribution `D_T` on `(Data × Label)` (target labels unobserved at training). -/
  targetDist : Measure (Data × Label)
  /-- The target domain distribution is a probability measure. -/
  isProb_target : IsProbabilityMeasure targetDist

/-- Compressed RFF message `Φ_S ℓ_S ∈ ℝ^{2N}` transmitted by a source client (§4.1, §4.2),
where `ℓ_S = (1 / n_S) 1_{n_S}`. -/
def compressedSourceMessage {N nS : ℕ} (ΦS : Matrix (Fin N ⊕ Fin N) (Fin nS) ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  ΦS *ᵥ (((nS : ℝ)⁻¹) • onesVec nS)

/-- Compressed RFF message `Φ_T ℓ_T ∈ ℝ^{2N}` broadcast by the target client (§4.1, §4.2),
where `ℓ_T = -(1 / n_T) 1_{n_T}`. -/
def compressedTargetMessage {N nT : ℕ} (ΦT : Matrix (Fin N ⊕ Fin N) (Fin nT) ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  ΦT *ᵥ ((-((nT : ℝ)⁻¹)) • onesVec nT)

/-- Pairwise FedRF-TCA MMD loss (`eq:def_mmd_loss`):
`L_MMD(Φ_S, Φ_T, W_RF) = (Φ_S ℓ_S + Φ_T ℓ_T)ᵀ W_RF W_RFᵀ (Φ_S ℓ_S + Φ_T ℓ_T)`. -/
def fedRfTcaMmdLoss {N nS nT m : ℕ}
    (ΦS : Matrix (Fin N ⊕ Fin N) (Fin nS) ℝ)
    (ΦT : Matrix (Fin N ⊕ Fin N) (Fin nT) ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) : ℝ :=
  let v := compressedSourceMessage ΦS + compressedTargetMessage ΦT
  v ⬝ᵥ ((W * Wᵀ) *ᵥ v)

/-- Hybrid source-client loss `L_S^{(i)} = L_C^{(i)} + λ L_MMD^{(i)}` (`eq:source_loss`). -/
def fedSourceLoss (clsLoss mmdLoss lam : ℝ) : ℝ :=
  clsLoss + lam * mmdLoss

/-- Formula for `compressedSourceMessage`. -/
theorem compressedSourceMessage_eq {N nS : ℕ} (ΦS : Matrix (Fin N ⊕ Fin N) (Fin nS) ℝ) :
    compressedSourceMessage ΦS = ΦS *ᵥ (((nS : ℝ)⁻¹) • onesVec nS) := by rfl

/-- Formula for `compressedTargetMessage`. -/
theorem compressedTargetMessage_eq {N nT : ℕ} (ΦT : Matrix (Fin N ⊕ Fin N) (Fin nT) ℝ) :
    compressedTargetMessage ΦT = ΦT *ᵥ ((-((nT : ℝ)⁻¹)) • onesVec nT) := by rfl

/-- Formula for `fedRfTcaMmdLoss`. -/
theorem fedRfTcaMmdLoss_eq_quad {N nS nT m : ℕ}
    (ΦS : Matrix (Fin N ⊕ Fin N) (Fin nS) ℝ)
    (ΦT : Matrix (Fin N ⊕ Fin N) (Fin nT) ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) :
    fedRfTcaMmdLoss ΦS ΦT W =
      (compressedSourceMessage ΦS + compressedTargetMessage ΦT) ⬝ᵥ
        ((W * Wᵀ) *ᵥ (compressedSourceMessage ΦS + compressedTargetMessage ΦT)) := by rfl

end FederatedDA

end Papers.arxiv_2311_04686
