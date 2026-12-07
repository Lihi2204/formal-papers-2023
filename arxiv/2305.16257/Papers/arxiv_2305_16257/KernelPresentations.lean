module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v2),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.Defs
import Mathlib.Algebra.Order.Star.Real

/-!
# Basic Kernel Presentations and Spectral Bounds (`arXiv:2305.16257v2`)

Spectral properties of weighted Laplacians and normalized adjacency (`normAdj`), positive
definiteness and invertibility of basic kernels (`symBasicKernelNorm`, `basicKernelUnnorm`,
`basicKernelUnnormScaled`), Sherman-Morrison (`sherman_morrison_vecMulVec`,
`sherman_morrison_allOnesMatrix`), all six basic kernel presentations
(`regularizedKernel_kernelInv1`–`regularizedKernel_kernelInv6`), truncated geometric series
(`one_sub_mul_geom_sum`, `regularizedKernel_kernelInv2_sub_geom_sum`), error-residual
decompositions, and eigenvalue and trace bounds (`eigenvalues_symBasicKernelNorm_mem_Icc`,
`spectrum_basicKernelNorm_subset_Icc`, `eigenvalues_basicKernelUnnorm_mem_Icc`,
`trace_regularizedKernel_kernelInv3_rpow_le`, `trace_regularizedKernel_kernelInv4_rpow_le`).
-/

public section
namespace Papers.arxiv_2305_16257
open Matrix BigOperators

section Helpers
variable {V : Type*}

private lemma isHermitian_of_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
private lemma posSemidef_conj_of_isSymm [Fintype V] {L D : Matrix V V ℝ} (hL : L.PosSemidef)
    (hD : D.IsSymm) : (D * L * D).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial, hD.eq] using hL.conjTranspose_mul_mul_same D

variable [Fintype V] [DecidableEq V]

private lemma mul_inv_1 {A : Matrix V V ℝ} (h : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h)
private lemma inv_mul_1 {A : Matrix V V ℝ} (h : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp h)
private lemma conj_cancel {P Q X : Matrix V V ℝ} (hPQ : P * Q = 1) : P * (Q * X * P) * Q = X := by
  simp only [Matrix.mul_assoc]; rw [hPQ, mul_one, ← Matrix.mul_assoc, hPQ, one_mul]
private lemma conj_inv_of_isUnit {P Q A : Matrix V V ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : IsUnit A) : IsUnit (P * A * Q) ∧ (P * A * Q)⁻¹ = P * A⁻¹ * Q := by
  have hmul : (P * A * Q) * (P * A⁻¹ * Q) = 1 := by simp only [Matrix.mul_assoc]; rw [←
    Matrix.mul_assoc Q P, hQP, one_mul, ← Matrix.mul_assoc A, mul_inv_1 hA, one_mul, hPQ]
  exact ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hmul), inv_eq_right_inv hmul⟩
private lemma dotProduct_eigenvectorBasis_self {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    dotProduct (⇑(hA.eigenvectorBasis i)) (⇑(hA.eigenvectorBasis i)) = 1 := by
  have h := congr_arg (· ^ 2) (hA.eigenvectorBasis.orthonormal.1 i)
  rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    one_pow] at h
private lemma eigenvalues_le_of_dotProduct_le {A : Matrix V V ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hhigh : ∀ x : V → ℝ, dotProduct x (A *ᵥ x) ≤ M * dotProduct x x) (i : V) :
    hA.eigenvalues i ≤ M := by
  have hv := hhigh (⇑(hA.eigenvectorBasis i)); rw [dotProduct_eigenvectorBasis_self hA i,
    mul_one] at hv
  simpa only [RCLike.re_to_real, star_trivial] using (hA.eigenvalues_eq i).symm ▸ hv
private lemma eigenvalues_mem_Icc_of_mul_eq_smul_one {A B : Matrix V V ℝ} (hB : B.PosDef)
    {c m M : ℝ} (hm : 0 < m) (hAB : A * B = c • 1)
    (hq : ∀ v : V → ℝ, dotProduct v v = 1 → dotProduct v (A *ᵥ v) ∈ Set.Icc m M) (i : V) :
    hB.isHermitian.eigenvalues i ∈ Set.Icc (c / M) (c / m) := by
  let v := ⇑(hB.isHermitian.eigenvectorBasis i); have hμ := hB.eigenvalues_pos i
  have hv := dotProduct_eigenvectorBasis_self hB.isHermitian i
  have h2 := congr_arg (dotProduct v) (hAB ▸ show (A * B) *ᵥ v = hB.isHermitian.eigenvalues i •
    (A *ᵥ v) by rw [← mulVec_mulVec, hB.isHermitian.mulVec_eigenvectorBasis i, mulVec_smul])
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hv, mul_one, dotProduct_smul,
    smul_eq_mul] at h2
  obtain ⟨hl, hu⟩ := hq v hv
  exact ⟨(div_le_iff₀ (hm.trans_le (hl.trans hu))).mpr (by nlinarith),
    (le_div_iff₀ hm).mpr (by nlinarith)⟩
end Helpers

namespace EdgeWeightedGraph
/-! ### 1. Laplacian and normalized adjacency spectral properties -/
section LaplacianAndNormAdj
variable {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)

private lemma isSymm_invSqrtDegDiag : G.invSqrtDegDiag.IsSymm :=
  G.invSqrtDegDiag_def ▸ isSymm_invSqrtDiag G.weightedDeg
private lemma sum_weight_mul_right (f : V → ℝ) :
    (∑ u : V, ∑ v : V, G.weight u v * f v) = ∑ u : V, ∑ v : V, G.weight u v * f u := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [G.weight_comm]
/-- Edge-sum quadratic-form identity for `G.unnormLaplacian` (`appendix.tex:588`). -/
theorem dotProduct_unnormLaplacian_mulVec (x : V → ℝ) :
    dotProduct x (G.unnormLaplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
  classical
  have hD : dotProduct x (G.degDiag *ᵥ x) = ∑ u : V, ∑ v : V, G.weight u v * x u ^ 2 := by
    simp only [dotProduct, G.degDiag_def, mulVec_diagonal, G.weightedDeg_def, Finset.sum_mul,
      Finset.mul_sum]; congr! 2 with u _ v _; ring
  have hW : dotProduct x (G.weight *ᵥ x) = ∑ u : V, ∑ v : V, G.weight u v * x u * x v := by
    simp only [dotProduct, mulVec, Finset.mul_sum]; congr! 2 with u _ v _; ring
  have hrhs : (∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2) =
      (∑ u : V, ∑ v : V, G.weight u v * x u ^ 2) - 2 * (∑ u : V, ∑ v : V,
        G.weight u v * x u * x v) + ∑ u : V, ∑ v : V, G.weight u v * x v ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr! 2 with u _ v _; ring
  rw [G.unnormLaplacian_def, sub_mulVec, dotProduct_sub, hD, hW, hrhs,
    G.sum_weight_mul_right (fun u ↦ x u ^ 2)]; ring
/-- Symmetry of `G.unnormLaplacian`. -/
theorem isSymm_unnormLaplacian : G.unnormLaplacian.IsSymm := by
  classical
  rw [G.unnormLaplacian_def, G.degDiag_def]; exact (isSymm_diagonal _).sub G.isSymm_weight
/-- Hermitian symmetry of `G.unnormLaplacian`. -/
theorem isHermitian_unnormLaplacian : G.unnormLaplacian.IsHermitian :=
  isHermitian_of_isSymm G.isSymm_unnormLaplacian
/-- Positive semidefiniteness of `G.unnormLaplacian`. -/
theorem posSemidef_unnormLaplacian : G.unnormLaplacian.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg G.isHermitian_unnormLaplacian fun x ↦ ?_
  rw [star_trivial, G.dotProduct_unnormLaplacian_mulVec]; exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.weight_nonneg u v)
      (sq_nonneg _))
/-- Upper quadratic bound `xᵀ ℒ x ≤ 2 D_max xᵀ x` (`appendix.tex:592`). -/
theorem dotProduct_unnormLaplacian_mulVec_le (x : V → ℝ) :
    dotProduct x (G.unnormLaplacian *ᵥ x) ≤ 2 * G.maxWeightedDeg * dotProduct x x := by
  rw [G.dotProduct_unnormLaplacian_mulVec]
  have h1 : (∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2) ≤ 2 * (∑ u : V, ∑ v : V,
      G.weight u v * x u ^ 2) + 2 * ∑ u : V, ∑ v : V, G.weight u v * x v ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ ↦
      Finset.sum_le_sum fun v _ ↦ by nlinarith [G.weight_nonneg u v, sq_nonneg (x u + x v)]
  have h2 : (∑ u : V, ∑ v : V, G.weight u v * x u ^ 2) ≤ G.maxWeightedDeg * dotProduct x x := by
    rw [dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_mul, ← G.weightedDeg_def, sq]
    exact mul_le_mul_of_nonneg_right (G.weightedDeg_le_maxWeightedDeg u) (mul_self_nonneg (x u))
  linarith [G.sum_weight_mul_right (fun u ↦ x u ^ 2)]
/-- The all-ones vector lies in the kernel of `G.unnormLaplacian`. -/
theorem unnormLaplacian_mulVec_one : G.unnormLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  classical ext u; rw [G.unnormLaplacian_def, sub_mulVec, Pi.sub_apply, G.degDiag_def,
    mulVec_diagonal, mul_one, G.weightedDeg_def, mulVec, dotProduct]; simp
/-- Normalized weighted adjacency matrix `D^{-1/2} W D^{-1/2}` (`main.tex:214, 351`). -/
noncomputable def normAdj : Matrix V V ℝ := G.invSqrtDegDiag * G.weight * G.invSqrtDegDiag
/-- Unfolding identity for `normAdj`. -/
theorem normAdj_def : G.normAdj = G.invSqrtDegDiag * G.weight * G.invSqrtDegDiag := by rfl
/-- Symmetry of `G.normAdj`. -/
theorem isSymm_normAdj : G.normAdj.IsSymm := by
  rw [Matrix.IsSymm, G.normAdj_def, transpose_mul, transpose_mul, G.isSymm_invSqrtDegDiag.eq,
    G.isSymm_weight.eq, Matrix.mul_assoc]
/-- Hermitian symmetry of `G.normAdj`. -/
theorem isHermitian_normAdj : G.normAdj.IsHermitian := isHermitian_of_isSymm G.isSymm_normAdj
/-- Symmetry of `G.normLaplacian`. -/
theorem isSymm_normLaplacian : G.normLaplacian.IsSymm := by
  rw [Matrix.IsSymm, G.normLaplacian_def, transpose_mul, transpose_mul,
    G.isSymm_invSqrtDegDiag.eq, G.isSymm_unnormLaplacian.eq, Matrix.mul_assoc]
/-- Hermitian symmetry of `G.normLaplacian`. -/
theorem isHermitian_normLaplacian : G.normLaplacian.IsHermitian :=
  isHermitian_of_isSymm G.isSymm_normLaplacian
/-- On a graph with strictly positive weighted degrees, `L = I - D^{-1/2} W D^{-1/2}`. -/
theorem normLaplacian_eq_one_sub_normAdj [DecidableEq V] (hG : G.HasPosDegrees) :
    G.normLaplacian = 1 - G.normAdj := by
  rw [G.normLaplacian_def, G.unnormLaplacian_def, Matrix.mul_sub, Matrix.sub_mul, G.normAdj_def]
  congr 1; rw [G.invSqrtDegDiag_def, G.degDiag_def, invSqrtDiag_def, diagonal_mul_diagonal,
    diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext u
  have hu := G.hasPosDegrees_iff.mp hG u
  field_simp [Real.sqrt_ne_zero'.mpr hu]; linarith [Real.mul_self_sqrt hu.le]
private lemma normAdj_rayleigh_aux (s : ℝ) (hs : s ^ 2 = 1) (y : V → ℝ) :
    0 ≤ dotProduct y y + s * dotProduct y (G.normAdj *ᵥ y) := by
  classical
  set z : V → ℝ := G.invSqrtDegDiag *ᵥ y
  have hquad : dotProduct y (G.normAdj *ᵥ y) = ∑ u : V, ∑ v : V, G.weight u v * z u * z v := by
    rw [G.normAdj_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      G.isSymm_invSqrtDegDiag.eq, ← mulVec_mulVec]; change dotProduct z (G.weight *ᵥ z) = _
    simp only [dotProduct, mulVec, Finset.mul_sum]; congr! 2 with u _ v _; ring
  have hdiag : (∑ u : V, ∑ v : V, G.weight u v * z u ^ 2) ≤ dotProduct y y := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_mul, ← G.weightedDeg_def, show z u = (Real.sqrt (G.weightedDeg u))⁻¹ * y u by
      simp [z, G.invSqrtDegDiag_def, invSqrtDiag_def, mulVec_diagonal]]
    by_cases hu : G.weightedDeg u = 0
    · rw [hu, zero_mul]; exact mul_self_nonneg (y u)
    · rw [mul_pow, inv_pow, Real.sq_sqrt (G.weightedDeg_nonneg u), ← mul_assoc,
        mul_inv_cancel₀ hu, one_mul, sq]
  have h1 : (∑ u : V, ∑ v : V, G.weight u v * (z u + s * z v) ^ 2) =
      (∑ u : V, ∑ v : V, G.weight u v * z u ^ 2) + 2 * s * dotProduct y (G.normAdj *ᵥ y) +
        ∑ u : V, ∑ v : V, G.weight u v * z v ^ 2 := by
    rw [hquad]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr! 2 with u _ v _; linear_combination G.weight u v * z v ^ 2 * hs
  have h0 : 0 ≤ ∑ u : V, ∑ v : V, G.weight u v * (z u + s * z v) ^ 2 := Finset.sum_nonneg
    fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.weight_nonneg u v) (sq_nonneg _)
  linarith [G.sum_weight_mul_right (fun u ↦ z u ^ 2)]
/-- Lower Rayleigh bound `-yᵀ y ≤ yᵀ (D^{-1/2} W D^{-1/2}) y` for `G.normAdj`. -/
theorem neg_dotProduct_le_normAdj_mulVec (y : V → ℝ) : -dotProduct y y ≤
    dotProduct y (G.normAdj *ᵥ y) := by linarith [G.normAdj_rayleigh_aux 1 (by norm_num) y]
/-- Upper Rayleigh bound `yᵀ (D^{-1/2} W D^{-1/2}) y ≤ yᵀ y` for `G.normAdj`. -/
theorem dotProduct_normAdj_mulVec_le (y : V → ℝ) : dotProduct y (G.normAdj *ᵥ y) ≤
    dotProduct y y := by linarith [G.normAdj_rayleigh_aux (-1) (by norm_num) y]
/-- Positive semidefiniteness of `G.normLaplacian`. -/
theorem posSemidef_normLaplacian : G.normLaplacian.PosSemidef := G.normLaplacian_def ▸
  posSemidef_conj_of_isSymm G.posSemidef_unnormLaplacian G.isSymm_invSqrtDegDiag
end LaplacianAndNormAdj

/-! ### 2. Positive definiteness and invertibility of basic kernels -/
section BasicKernels
variable {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)

private lemma sqrtDegDiag_mul_inv [DecidableEq V] (hG : G.HasPosDegrees) :
    G.sqrtDegDiag * G.invSqrtDegDiag = 1 := G.sqrtDegDiag_def ▸ G.invSqrtDegDiag_def ▸
  sqrtDiag_mul_invSqrtDiag (G.hasPosDegrees_iff.mp hG)
private lemma invSqrtDegDiag_mul_sqrt [DecidableEq V] (hG : G.HasPosDegrees) :
    G.invSqrtDegDiag * G.sqrtDegDiag = 1 := G.sqrtDegDiag_def ▸ G.invSqrtDegDiag_def ▸
  invSqrtDiag_mul_sqrtDiag (G.hasPosDegrees_iff.mp hG)
/-- Symmetrized Personalized PageRank kernel `D^{-1/2} X_L D^{1/2}` (`main.tex:305`). -/
noncomputable def symBasicKernelNorm (α : ℝ) : Matrix V V ℝ :=
  G.invSqrtDegDiag * G.basicKernelNorm α * G.sqrtDegDiag
/-- Unfolding identity for `symBasicKernelNorm`. -/
theorem symBasicKernelNorm_def (α : ℝ) : G.symBasicKernelNorm α =
    G.invSqrtDegDiag * G.basicKernelNorm α * G.sqrtDegDiag := by rfl
/-- Positive definiteness of `I - (1 - α) D^{-1/2} W D^{-1/2}` for `α ∈ (0, 1)`. -/
theorem posDef_one_sub_smul_normAdj [DecidableEq V] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_isSymm (isSymm_one.sub (G.isSymm_normAdj.smul _))) fun x hx ↦ ?_
  rw [star_trivial, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hxpos : 0 < dotProduct x x := by
    simpa using (PosDef.one (n := V) (R := ℝ)).dotProduct_mulVec_pos hx
  nlinarith [G.dotProduct_normAdj_mulVec_le x, hα.1, sub_pos.mpr hα.2]
/-- Invertibility of `I - (1 - α) D^{-1/2} W D^{-1/2}` for `α ∈ (0, 1)`. -/
theorem isUnit_one_sub_smul_normAdj [DecidableEq V] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsUnit ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj) := (G.posDef_one_sub_smul_normAdj hα).isUnit
private lemma one_sub_smul_weight_mul_invDegDiag_inv_aux [DecidableEq V] (hG : G.HasPosDegrees)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsUnit ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) ∧
      ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))⁻¹ =
        G.sqrtDegDiag * ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj)⁻¹ * G.invSqrtDegDiag := by
  have hs := G.hasPosDegrees_iff.mp hG
  rw [show (1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag) =
      G.sqrtDegDiag * ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj) * G.invSqrtDegDiag by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, G.sqrtDegDiag_mul_inv hG, Matrix.mul_smul,
      Matrix.smul_mul, G.normAdj_def, G.sqrtDegDiag_def, G.invSqrtDegDiag_def, G.invDegDiag_def]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (sqrtDiag _),
      sqrtDiag_mul_invSqrtDiag hs, one_mul, invSqrtDiag_mul_invSqrtDiag fun u ↦ (hs u).le]]
  exact conj_inv_of_isUnit (G.sqrtDegDiag_mul_inv hG) (G.invSqrtDegDiag_mul_sqrt hG)
    (G.isUnit_one_sub_smul_normAdj hα)
/-- Invertibility of `I - (1 - α) W D⁻¹` for `α ∈ (0, 1)` under `G.HasPosDegrees`. -/
theorem isUnit_one_sub_smul_weight_mul_invDegDiag [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : IsUnit ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) :=
  (G.one_sub_smul_weight_mul_invDegDiag_inv_aux hG hα).1
/-- Conjugation formula for `(I - (1 - α) W D⁻¹)⁻¹`. -/
theorem one_sub_smul_weight_mul_invDegDiag_inv_eq [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))⁻¹ =
      G.sqrtDegDiag * ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj)⁻¹ * G.invSqrtDegDiag :=
  (G.one_sub_smul_weight_mul_invDegDiag_inv_aux hG hα).2
/-- Right-inverse cancellation `(I - (1 - α) W D⁻¹) (I - (1 - α) W D⁻¹)⁻¹ = I`. -/
theorem one_sub_smul_weight_mul_invDegDiag_mul_inv [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) *
      ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))⁻¹ = 1 :=
  mul_inv_1 (G.isUnit_one_sub_smul_weight_mul_invDegDiag hG hα)
/-- Left-inverse cancellation `(I - (1 - α) W D⁻¹)⁻¹ (I - (1 - α) W D⁻¹) = I`. -/
theorem inv_mul_one_sub_smul_weight_mul_invDegDiag [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))⁻¹ *
      ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) = 1 :=
  inv_mul_1 (G.isUnit_one_sub_smul_weight_mul_invDegDiag hG hα)
/-- Right linear-invariant cancellation `(I - (1 - α) W D⁻¹) X_L = α I`. -/
theorem one_sub_smul_weight_mul_invDegDiag_mul_basicKernelNorm [DecidableEq V]
    (hG : G.HasPosDegrees) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : ((1 : Matrix V V ℝ) -
      (1 - α) • (G.weight * G.invDegDiag)) * G.basicKernelNorm α = α • (1 : Matrix V V ℝ) := by
  rw [G.basicKernelNorm_def, Matrix.mul_smul, G.one_sub_smul_weight_mul_invDegDiag_mul_inv hG hα]
/-- Left linear-invariant cancellation `X_L (I - (1 - α) W D⁻¹) = α I`. -/
theorem basicKernelNorm_mul_one_sub_smul_weight_mul_invDegDiag [DecidableEq V]
    (hG : G.HasPosDegrees) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : G.basicKernelNorm α *
      ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) = α • (1 : Matrix V V ℝ) := by
  rw [G.basicKernelNorm_def, Matrix.smul_mul, G.inv_mul_one_sub_smul_weight_mul_invDegDiag hG hα]
/-- Symmetrized PPR identity `D^{-1/2} X_L D^{1/2} = α (I - (1 - α) D^{-1/2} W D^{-1/2})⁻¹`. -/
theorem symBasicKernelNorm_eq [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : G.symBasicKernelNorm α =
      α • ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj)⁻¹ := by
  rw [G.symBasicKernelNorm_def, G.basicKernelNorm_def, Matrix.mul_smul, Matrix.smul_mul,
    G.one_sub_smul_weight_mul_invDegDiag_inv_eq hG hα, conj_cancel (G.invSqrtDegDiag_mul_sqrt hG)]
/-- Positive definiteness of `G.symBasicKernelNorm α` for `α ∈ (0, 1)` under `G.HasPosDegrees`. -/
theorem posDef_symBasicKernelNorm (hG : G.HasPosDegrees) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (G.symBasicKernelNorm α).PosDef := by
  classical
  rw [G.symBasicKernelNorm_eq hG hα]; exact (G.posDef_one_sub_smul_normAdj hα).inv.smul hα.1
/-- Positive definiteness of `α I + ℒ` for `0 < α`. -/
theorem posDef_smul_one_add_unnormLaplacian [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix V V ℝ) + G.unnormLaplacian).PosDef :=
  (PosDef.one.smul hα).add_posSemidef G.posSemidef_unnormLaplacian
/-- Invertibility of `α I + ℒ` for `0 < α`. -/
theorem isUnit_smul_one_add_unnormLaplacian [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    IsUnit (α • (1 : Matrix V V ℝ) + G.unnormLaplacian) :=
  (G.posDef_smul_one_add_unnormLaplacian hα).isUnit
/-- Right-inverse identity `(α I + ℒ) X_ℒ = I` for `0 < α`. -/
theorem smul_one_add_unnormLaplacian_mul_basicKernelUnnorm [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix V V ℝ) + G.unnormLaplacian) * G.basicKernelUnnorm α = 1 :=
  G.basicKernelUnnorm_def α ▸ mul_inv_1 (G.isUnit_smul_one_add_unnormLaplacian hα)
/-- Left-inverse identity `X_ℒ (α I + ℒ) = I` for `0 < α`. -/
theorem basicKernelUnnorm_mul_smul_one_add_unnormLaplacian [DecidableEq V] {α : ℝ} (hα : 0 < α) :
    G.basicKernelUnnorm α * (α • (1 : Matrix V V ℝ) + G.unnormLaplacian) = 1 :=
  G.basicKernelUnnorm_def α ▸ inv_mul_1 (G.isUnit_smul_one_add_unnormLaplacian hα)
/-- Positive definiteness of `G.basicKernelUnnorm α` for `0 < α`. -/
theorem posDef_basicKernelUnnorm {α : ℝ} (hα : 0 < α) : (G.basicKernelUnnorm α).PosDef := by
  classical
  rw [G.basicKernelUnnorm_def]; exact (G.posDef_smul_one_add_unnormLaplacian hα).inv
/-- Action of `G.basicKernelUnnorm α` on the all-ones vector (`appendix.tex:115`). -/
theorem basicKernelUnnorm_mulVec_one {α : ℝ} (hα : 0 < α) :
    G.basicKernelUnnorm α *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ α⁻¹ := by
  classical
  have h1 : (α • (1 : Matrix V V ℝ) + G.unnormLaplacian) *ᵥ (fun _ : V ↦ α⁻¹) = fun _ ↦ 1 := by
    rw [show (fun _ : V ↦ α⁻¹) = α⁻¹ • fun _ : V ↦ (1 : ℝ) by ext; simp, mulVec_smul,
      add_mulVec, G.unnormLaplacian_mulVec_one, add_zero, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ hα.ne', one_smul]
  rw [← h1, mulVec_mulVec, G.basicKernelUnnorm_mul_smul_one_add_unnormLaplacian hα, one_mulVec]
/-- Right multiplication of `G.basicKernelUnnorm α` by `allOnesMatrix V` (`appendix.tex:115`). -/
theorem basicKernelUnnorm_mul_allOnesMatrix {α : ℝ} (hα : 0 < α) :
    G.basicKernelUnnorm α * allOnesMatrix V = α⁻¹ • allOnesMatrix V := by
  ext u v; simpa [Matrix.mul_apply, mulVec, dotProduct] using
    congr_fun (G.basicKernelUnnorm_mulVec_one hα) u
/-- Left multiplication of `G.basicKernelUnnorm α` by `allOnesMatrix V` (`appendix.tex:121`). -/
theorem allOnesMatrix_mul_basicKernelUnnorm {α : ℝ} (hα : 0 < α) :
    allOnesMatrix V * G.basicKernelUnnorm α = α⁻¹ • allOnesMatrix V := by
  classical
  have hJ : (allOnesMatrix V).IsSymm := by ext; simp
  have hX : (G.basicKernelUnnorm α).IsSymm :=
    G.basicKernelUnnorm_def α ▸ (isSymm_one.smul α |>.add G.isSymm_unnormLaplacian).inv
  rw [← transpose_inj, transpose_mul, hJ.eq, hX.eq, G.basicKernelUnnorm_mul_allOnesMatrix hα,
    transpose_smul, hJ.eq]
/-- Positive definiteness of `α I + S^{-1/2} ℒ S^{-1/2}` for `0 < α`. -/
theorem posDef_smul_one_add_invSqrtDiag_mul_unnormLaplacian_mul_invSqrtDiag [DecidableEq V]
    {α : ℝ} (hα : 0 < α) (s : V → ℝ) :
    (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s).PosDef :=
  (PosDef.one.smul hα).add_posSemidef
    (posSemidef_conj_of_isSymm G.posSemidef_unnormLaplacian (isSymm_invSqrtDiag s))
private lemma smul_one_add_unnormLaplacian_mul_invDiag_inv_aux [DecidableEq V] {α : ℝ}
    (hα : 0 < α) {s : V → ℝ} (hs : ∀ u, 0 < s u) :
    IsUnit (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) ∧
      (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s)⁻¹ = sqrtDiag s *
        (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s)⁻¹ *
          invSqrtDiag s := by
  rw [show α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s = sqrtDiag s *
      (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s) *
        invSqrtDiag s by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      sqrtDiag_mul_invSqrtDiag hs]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sqrtDiag s), sqrtDiag_mul_invSqrtDiag hs, one_mul,
      invSqrtDiag_mul_invSqrtDiag fun u ↦ (hs u).le]]
  exact conj_inv_of_isUnit (sqrtDiag_mul_invSqrtDiag hs) (invSqrtDiag_mul_sqrtDiag hs)
    (G.posDef_smul_one_add_invSqrtDiag_mul_unnormLaplacian_mul_invSqrtDiag hα s).isUnit
/-- Invertibility of `α I + ℒ S⁻¹` for `0 < α` and strictly positive vertex weights `s`. -/
theorem isUnit_smul_one_add_unnormLaplacian_mul_invDiag [DecidableEq V] {α : ℝ} (hα : 0 < α)
    {s : V → ℝ} (hs : ∀ u, 0 < s u) :
    IsUnit (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) :=
  (G.smul_one_add_unnormLaplacian_mul_invDiag_inv_aux hα hs).1
/-- Right-inverse identity `(α I + ℒ S⁻¹) (α I + ℒ S⁻¹)⁻¹ = I`. -/
theorem smul_one_add_unnormLaplacian_mul_invDiag_mul_basicKernelUnnormScaled [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ∀ u, 0 < s u) : (α • (1 : Matrix V V ℝ) +
      G.unnormLaplacian * invDiag s) * G.basicKernelUnnormScaled α s = 1 :=
  G.basicKernelUnnormScaled_def α s ▸ mul_inv_1
    (G.isUnit_smul_one_add_unnormLaplacian_mul_invDiag hα hs)
/-- Left-inverse identity `(α I + ℒ S⁻¹)⁻¹ (α I + ℒ S⁻¹) = I`. -/
theorem basicKernelUnnormScaled_mul_smul_one_add_unnormLaplacian_mul_invDiag [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ∀ u, 0 < s u) : G.basicKernelUnnormScaled α s *
      (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) = 1 :=
  G.basicKernelUnnormScaled_def α s ▸ inv_mul_1
    (G.isUnit_smul_one_add_unnormLaplacian_mul_invDiag hα hs)
/-- Symmetrized identity `S^{-1/2} (α I + ℒ S⁻¹)⁻¹ S^{1/2} = (α I + S^{-1/2} ℒ S^{-1/2})⁻¹`. -/
theorem invSqrtDiag_mul_basicKernelUnnormScaled_mul_sqrtDiag [DecidableEq V] {α : ℝ} (hα : 0 < α)
    {s : V → ℝ} (hs : ∀ u, 0 < s u) : invSqrtDiag s * G.basicKernelUnnormScaled α s * sqrtDiag s =
      (α • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s)⁻¹ := by
  rw [G.basicKernelUnnormScaled_def, (G.smul_one_add_unnormLaplacian_mul_invDiag_inv_aux hα hs).2,
    conj_cancel (invSqrtDiag_mul_sqrtDiag hs)]
end BasicKernels

/-! ### 3. Eigenvalue bounds for the basic kernels (`appendix.tex:568-600`) -/
section EigenvalueBounds
variable {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)

/-- Every eigenvalue of `G.symBasicKernelNorm α` lies in `[α / (2 - α), 1]`. -/
theorem eigenvalues_symBasicKernelNorm_mem_Icc [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hH : (G.symBasicKernelNorm α).PosDef) (i : V) :
    hH.isHermitian.eigenvalues i ∈ Set.Icc (α / (2 - α)) 1 := by
  have hAB : ((1 : Matrix V V ℝ) - (1 - α) • G.normAdj) * G.symBasicKernelNorm α = α • 1 := by
    rw [G.symBasicKernelNorm_eq hG hα, Matrix.mul_smul,
      mul_inv_1 (G.isUnit_one_sub_smul_normAdj hα)]
  simpa only [div_self hα.1.ne'] using eigenvalues_mem_Icc_of_mul_eq_smul_one hH hα.1 hAB
    (fun v hv ↦ by
      simp only [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hv]
      exact ⟨by nlinarith [G.dotProduct_normAdj_mulVec_le v, sub_pos.mpr hα.2],
        by nlinarith [G.neg_dotProduct_le_normAdj_mulVec v, sub_pos.mpr hα.2]⟩) i
/-- Real spectrum enclosure `spectrum ℝ (G.basicKernelNorm α) ⊆ [α / (2 - α), 1]`. -/
theorem spectrum_basicKernelNorm_subset_Icc [DecidableEq V] (hG : G.HasPosDegrees) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : spectrum ℝ (G.basicKernelNorm α) ⊆ Set.Icc (α / (2 - α)) 1 := by
  intro μ hμ; have hmem : μ ∈ spectrum ℝ (G.symBasicKernelNorm α) := by
    rw [spectrum.mem_iff] at hμ ⊢; intro hunit; apply hμ
    rw [show algebraMap ℝ (Matrix V V ℝ) μ - G.basicKernelNorm α = G.sqrtDegDiag *
        (algebraMap ℝ (Matrix V V ℝ) μ - G.symBasicKernelNorm α) * G.invSqrtDegDiag by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, G.sqrtDegDiag_mul_inv hG, G.symBasicKernelNorm_def,
        conj_cancel (G.sqrtDegDiag_mul_inv hG)]]
    exact (conj_inv_of_isUnit (G.sqrtDegDiag_mul_inv hG) (G.invSqrtDegDiag_mul_sqrt hG) hunit).1
  have hH := G.posDef_symBasicKernelNorm hG hα
  rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  rcases hmem with ⟨i, rfl⟩; exact G.eigenvalues_symBasicKernelNorm_mem_Icc hG hα hH i
/-- Every eigenvalue of `G.basicKernelUnnorm α` lies in `[1 / (α + 2 D_max), 1 / α]`. -/
theorem eigenvalues_basicKernelUnnorm_mem_Icc [DecidableEq V] {α : ℝ} (hα : 0 < α)
    (hU : (G.basicKernelUnnorm α).PosDef) (i : V) :
    hU.isHermitian.eigenvalues i ∈ Set.Icc (1 / (α + 2 * G.maxWeightedDeg)) (1 / α) :=
  eigenvalues_mem_Icc_of_mul_eq_smul_one hU hα
    (by simpa using G.smul_one_add_unnormLaplacian_mul_basicKernelUnnorm hα)
    (fun v hv ↦ by
      simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hv, mul_one]
      have h0 := G.posSemidef_unnormLaplacian.dotProduct_mulVec_nonneg v
      have h1 := G.dotProduct_unnormLaplacian_mulVec_le v
      simp only [star_trivial, hv, mul_one] at h0 h1; exact ⟨by linarith, by linarith⟩) i
end EigenvalueBounds
end EdgeWeightedGraph

/-! ### 4. Sherman-Morrison formula and basic kernel presentations (`main.tex` §4.1, Table 1) -/
section PresentationsAndTraceBounds
variable {V : Type*} [Fintype V]
local notation "nV" => (Fintype.card V : ℝ)

/-- Rank-one Sherman-Morrison inverse formula (`appendix.tex:113`). -/
theorem sherman_morrison_vecMulVec [DecidableEq V] {X : Matrix V V ℝ} (hX : IsUnit X)
    (u v : V → ℝ) (h1 : 1 + dotProduct v (X⁻¹ *ᵥ u) ≠ 0) : (X + vecMulVec u v)⁻¹ =
      X⁻¹ - (1 / (1 + dotProduct v (X⁻¹ *ᵥ u))) • (X⁻¹ * vecMulVec u v * X⁻¹) := by
  apply inv_eq_right_inv; set c := 1 + dotProduct v (X⁻¹ *ᵥ u)
  have hvv : vecMulVec u v * X⁻¹ * vecMulVec u v = (c - 1) • vecMulVec u v := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, c,
      add_sub_cancel_left, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; congr! 2 with _ _ _ _; ring
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, mul_inv_1 hX, Matrix.mul_smul,
    Matrix.mul_smul, ← Matrix.mul_assoc X, ← Matrix.mul_assoc X, mul_inv_1 hX, one_mul,
    ← Matrix.mul_assoc (vecMulVec u v), ← Matrix.mul_assoc (vecMulVec u v), hvv, Matrix.smul_mul,
    smul_smul]
  have hsc : 1 - 1 / c - 1 / c * (c - 1) = 0 := by field_simp [h1]; ring
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (vecMulVec u v * X⁻¹) i j * hsc
/-- Sherman-Morrison rank-one update for `allOnesMatrix V` (`appendix.tex:113`). -/
theorem sherman_morrison_allOnesMatrix [DecidableEq V] {X : Matrix V V ℝ} (hX : IsUnit X)
    (h1 : 1 + dotProduct (fun _ ↦ (1 : ℝ)) (X⁻¹ *ᵥ (fun _ ↦ 1)) ≠ 0) :
    (X + allOnesMatrix V)⁻¹ = X⁻¹ - (1 / (1 + dotProduct (fun _ ↦ (1 : ℝ))
      (X⁻¹ *ᵥ (fun _ ↦ 1)))) • (X⁻¹ * allOnesMatrix V * X⁻¹) := by
  rw [show allOnesMatrix V = vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) by ext; simp [vecMulVec_apply]]
  exact sherman_morrison_vecMulVec hX _ _ h1
/-- Basic kernel presentation for Instance 1: `K⁻¹ = ℒ` (`appendix.tex:52-59`). -/
theorem regularizedKernel_kernelInv1 [Nonempty V] (G : EdgeWeightedGraph V)
    {lam : ℝ} (hlam : 0 < lam) :
    regularizedKernel G.kernelInv1 lam = (2 * lam) • G.basicKernelUnnorm (lam / nV) := by
  classical
  have hn : 0 < nV := Nat.cast_pos.mpr Fintype.card_pos
  rw [regularizedKernel_def, G.kernelInv1_def]; apply inv_eq_right_inv
  rw [show (1 / (2 * lam)) • G.unnormLaplacian + (1 / (2 * nV)) • (1 : Matrix V V ℝ) =
      (1 / (2 * lam)) • ((lam / nV) • (1 : Matrix V V ℝ) + G.unnormLaplacian) by
      rw [smul_add, smul_smul, add_comm]; congr 2; field_simp [hlam.ne', hn.ne'],
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    G.smul_one_add_unnormLaplacian_mul_basicKernelUnnorm (div_pos hlam hn),
    one_div_mul_cancel (by positivity), one_smul]
private lemma kernelInv3_denom_eq [DecidableEq V] [Nonempty V] (G : EdgeWeightedGraph V)
    {β lam : ℝ} (hlam : 0 < lam) : (1 / (2 * lam)) • G.kernelInv3 β + (1 / (2 * nV)) •
      (1 : Matrix V V ℝ) = ((nV + lam) / (2 * lam * nV)) •
        ((1 : Matrix V V ℝ) - (1 - (nV + lam - β * nV) / (nV + lam)) • G.normAdj) := by
  have hn : 0 < nV := Nat.cast_pos.mpr Fintype.card_pos; have hd : 0 < nV + lam := by linarith
  rw [G.kernelInv3_def, ← G.normAdj_def]; ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hlam.ne', hn.ne', hd.ne']; ring
/-- Basic kernel presentation for Instance 3: `K_β⁻¹ = I - β D^{-1/2} W D^{-1/2}`. -/
theorem regularizedKernel_kernelInv3 [Nonempty V] (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {β lam : ℝ} (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β * nV < nV + lam) :
    regularizedKernel (G.kernelInv3 β) lam = (2 * lam * nV / (nV + lam - β * nV)) •
      (G.invSqrtDegDiag * G.basicKernelNorm ((nV + lam - β * nV) / (nV + lam)) *
        G.sqrtDegDiag) := by
  classical
  have hn : 0 < nV := Nat.cast_pos.mpr Fintype.card_pos; have hden : 0 < nV + lam := by linarith
  have hnum : 0 < nV + lam - β * nV := sub_pos.mpr hβ1
  set α : ℝ := (nV + lam - β * nV) / (nV + lam)
  have hα : α ∈ Set.Ioo 0 1 := ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩
  rw [regularizedKernel_def, kernelInv3_denom_eq G hlam, ← G.symBasicKernelNorm_def,
    G.symBasicKernelNorm_eq hG hα]; apply inv_eq_right_inv
  rw [smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_1 (G.isUnit_one_sub_smul_normAdj hα),
    show ((nV + lam) / (2 * lam * nV)) * ((2 * lam * nV / (nV + lam - β * nV)) * α) = 1 by
      dsimp only [α]; field_simp [hlam.ne', hn.ne', hden.ne', hnum.ne']
      exact div_self (by linarith), one_smul]
/-- Basic kernel presentation for Instance 2: `K⁻¹ = L` (`appendix.tex:61-69`). -/
theorem regularizedKernel_kernelInv2 [Nonempty V] (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {lam : ℝ} (hlam : 0 < lam) : regularizedKernel G.kernelInv2 lam =
      (2 * nV) • (G.invSqrtDegDiag * G.basicKernelNorm (lam / (nV + lam)) * G.sqrtDegDiag) := by
  classical
  rw [show G.kernelInv2 = G.kernelInv3 1 by rw [G.kernelInv2_def,
      G.normLaplacian_eq_one_sub_normAdj hG, G.kernelInv3_def, ← G.normAdj_def, one_smul],
    regularizedKernel_kernelInv3 G hG hlam one_pos (by linarith),
    show nV + lam - 1 * nV = lam by ring, show 2 * lam * nV / lam = 2 * nV by field_simp]
private lemma kernelInv4_denom_eq [DecidableEq V] [Nonempty V] (G : EdgeWeightedGraph V)
    {β lam : ℝ} (hlam : 0 < lam) (s : V → ℝ) : (1 / (2 * lam)) • G.kernelInv4 β s + (1 / (2 * nV))
      • (1 : Matrix V V ℝ) = (1 / (2 * lam)) • (((nV * β + lam) / nV) • (1 : Matrix V V ℝ) +
        invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s) := by
  have hn : 0 < nV := Nat.cast_pos.mpr Fintype.card_pos; rw [G.kernelInv4_def]; ext u v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hlam.ne', hn.ne']; ring
/-- Basic kernel presentation for Instance 4: `K_β⁻¹ = β I + S^{-1/2} ℒ S^{-1/2}`. -/
theorem regularizedKernel_kernelInv4 [Nonempty V] (G : EdgeWeightedGraph V)
    {β lam : ℝ} {s : V → ℝ} (hlam : 0 < lam) (hs : ∀ u, 0 < s u) (hα_num : 0 < nV * β + lam) :
    regularizedKernel (G.kernelInv4 β s) lam = (2 * lam) •
      (invSqrtDiag s * G.basicKernelUnnormScaled ((nV * β + lam) / nV) s * sqrtDiag s) := by
  classical
  have hα : 0 < (nV * β + lam) / nV := div_pos hα_num (Nat.cast_pos.mpr Fintype.card_pos)
  rw [regularizedKernel_def, kernelInv4_denom_eq G hlam s,
    G.invSqrtDiag_mul_basicKernelUnnormScaled_mul_sqrtDiag hα hs]; apply inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_1 (G.posDef_smul_one_add_invSqrtDiag_mul_unnormLaplacian_mul_invSqrtDiag hα s).isUnit,
    one_div_mul_cancel (by positivity), one_smul]
/-- Basic kernel presentation for Instance 5: `K_β⁻¹ = S^{-1/2} (β I + ℒ) S^{-1/2}`. -/
theorem regularizedKernel_kernelInv5 [DecidableEq V] [Nonempty V] (G : EdgeWeightedGraph V)
    {β lam : ℝ} {s : V → ℝ} (hlam : 0 < lam) (hs : ∀ u, 0 < s u) (hβ : 0 ≤ β) :
    let sTilde := fun u ↦ β / (2 * lam) + s u / (2 * nV)
    regularizedKernel (G.kernelInv5 β s) lam =
      ((1 / (4 * nV * lam)) • sqrtDiag s + (β / (4 * lam ^ 2)) • invSqrtDiag s)⁻¹ *
        G.basicKernelUnnormScaled (2 * lam) sTilde * sqrtDiag s := by
  intro sTilde; have h2lam : 0 < 2 * lam := by positivity
  have hsT : ∀ u, 0 < sTilde u := fun u ↦
    add_pos_of_nonneg_of_pos (div_nonneg hβ h2lam.le) (div_pos (hs u) (by positivity))
  have hT1 : invDiag sTilde * diagonal sTilde = 1 := by
    rw [invDiag_def, diagonal_mul_diagonal, ← diagonal_one]; congr 1
    ext u; exact inv_mul_cancel₀ (hsT u).ne'
  have hC : ((1 / (4 * nV * lam)) • sqrtDiag s + (β / (4 * lam ^ 2)) • invSqrtDiag s)⁻¹ =
      (2 * lam) • (sqrtDiag s * invDiag sTilde) := by
    apply inv_eq_right_inv; rw [sqrtDiag_def, invSqrtDiag_def, invDiag_def, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal]; ext u v
    rcases eq_or_ne u v with rfl | h
    · simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
        one_apply_eq, sTilde]
      have hden : nV * β + lam * s u ≠ 0 := by have := hs u; positivity
      field_simp [Real.sqrt_ne_zero'.mpr (hs u), hlam.ne', (hsT u).ne', hden]
      rw [Real.sq_sqrt (hs u).le]; ring
    · simp [h]
  rw [hC, regularizedKernel_def, G.kernelInv5_def]; apply inv_eq_left_inv
  set Ltilde := (2 * lam) • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag sTilde
  have hinner : (1 / (2 * lam)) • (β • (1 : Matrix V V ℝ) + G.unnormLaplacian) +
      (1 / (2 * nV)) • diagonal s = (1 / (2 * lam)) • (Ltilde * diagonal sTilde) := by
    rw [Matrix.add_mul, Matrix.smul_mul, one_mul, Matrix.mul_assoc, hT1, mul_one]; ext u v
    by_cases h : u = v <;> simp [h, sTilde]; field_simp [hlam.ne']; ring
  have hA : (1 / (2 * lam)) • (invSqrtDiag s * (β • (1 : Matrix V V ℝ) + G.unnormLaplacian) *
        invSqrtDiag s) + (1 / (2 * nV)) • (1 : Matrix V V ℝ) =
      (1 / (2 * lam)) • (invSqrtDiag s * (Ltilde * diagonal sTilde) * invSqrtDiag s) := by
    nth_rw 2 [show (1 : Matrix V V ℝ) = invSqrtDiag s * diagonal s * invSqrtDiag s by
      rw [invSqrtDiag_def, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]; congr 1
      ext u; field_simp [Real.sqrt_ne_zero'.mpr (hs u)]; linarith [Real.mul_self_sqrt (hs u).le]]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.add_mul, ← Matrix.mul_add, hinner, Matrix.mul_smul, Matrix.smul_mul]
  rw [hA, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    one_div_mul_cancel h2lam.ne', one_smul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sqrtDiag s) (invSqrtDiag s), sqrtDiag_mul_invSqrtDiag hs, one_mul,
    ← Matrix.mul_assoc (G.basicKernelUnnormScaled _ _),
    G.basicKernelUnnormScaled_mul_smul_one_add_unnormLaplacian_mul_invDiag h2lam hsT, one_mul,
    ← Matrix.mul_assoc (invDiag sTilde), hT1, one_mul, sqrtDiag_mul_invSqrtDiag hs]
/-- Basic kernel presentation for Instance 6: `K_β⁻¹ = ℒ + b · 1 1ᵀ + β I`. -/
theorem regularizedKernel_kernelInv6 [DecidableEq V] [Nonempty V] (G : EdgeWeightedGraph V)
    {β b lam : ℝ} (hlam : 0 < lam) (hα : 0 < β + lam / nV) (hαb : 0 < (β + lam / nV) + nV * b) :
    let α := β + lam / nV
    regularizedKernel (G.kernelInv6 β b) lam =
      (2 * lam) • (G.basicKernelUnnorm α * (1 - (b / (α + nV * b)) • allOnesMatrix V)) := by
  intro α; have hn : 0 < nV := Nat.cast_pos.mpr Fintype.card_pos
  rw [regularizedKernel_def, G.kernelInv6_def]; apply inv_eq_right_inv
  have hA : (1 / (2 * lam)) • (G.unnormLaplacian + b • allOnesMatrix V + β • (1 : Matrix V V ℝ))
        + (1 / (2 * nV)) • (1 : Matrix V V ℝ) = (1 / (2 * lam)) • ((α • (1 : Matrix V V ℝ) +
        G.unnormLaplacian) + b • allOnesMatrix V) := by
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, α]
    field_simp [hlam.ne', hn.ne']; ring
  have hJJ : allOnesMatrix V * allOnesMatrix V = nV • allOnesMatrix V := by
    ext; simp [Matrix.mul_apply]
  rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_cancel (by positivity),
    one_smul, ← Matrix.mul_assoc, Matrix.add_mul,
    G.smul_one_add_unnormLaplacian_mul_basicKernelUnnorm hα, Matrix.smul_mul,
    G.allOnesMatrix_mul_basicKernelUnnorm hα, smul_smul, Matrix.add_mul, one_mul, Matrix.mul_sub,
    mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJJ, smul_smul]
  have hsc : b * α⁻¹ - b / (α + nV * b) - (b * α⁻¹ * (b / (α + nV * b))) * nV = 0 := by
    rw [div_eq_mul_inv, show b * α⁻¹ - b * (α + nV * b)⁻¹ - b * α⁻¹ * (b * (α + nV * b)⁻¹) * nV =
      b * (α⁻¹ - (1 + α⁻¹ * (nV * b)) * (α + nV * b)⁻¹) by ring,
      show 1 + α⁻¹ * (nV * b) = α⁻¹ * (α + nV * b) by rw [mul_add, inv_mul_cancel₀ hα.ne'],
      mul_assoc, mul_inv_cancel₀ hαb.ne', mul_one, sub_self, mul_zero]
  ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination allOnesMatrix V u v * hsc

/-! ### 5. Truncated geometric series and Table 2 error-residual decompositions -/
/-- Exact truncated Neumann / geometric series identity `(I - A) ∑_{i=0}^p A^i = I - A^{p+1}`. -/
theorem one_sub_mul_geom_sum [DecidableEq V] (A : Matrix V V ℝ) (p : ℕ) :
    ((1 : Matrix V V ℝ) - A) * (∑ i ∈ Finset.range (p + 1), A ^ i) = 1 - A ^ (p + 1) := by
  rw [show (1 : Matrix V V ℝ) - A = -(A - 1) by abel, neg_mul, mul_geom_sum, neg_sub]
/-- Truncated power-iteration remainder identity for Instance 2 (`main.tex:350-352`). -/
theorem regularizedKernel_kernelInv2_sub_geom_sum [DecidableEq V] [Nonempty V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) {lam : ℝ} (hlam : 0 < lam) (p : ℕ) :
    regularizedKernel G.kernelInv2 lam - (2 * nV * lam / (nV + lam)) •
        (∑ i ∈ Finset.range (p + 1), ((nV / (nV + lam)) • G.normAdj) ^ i) =
      regularizedKernel G.kernelInv2 lam * (((nV / (nV + lam)) • G.normAdj) ^ (p + 1)) := by
  have hn : 0 < nV := Nat.cast_pos.mpr Fintype.card_pos; have hden : 0 < nV + lam := by linarith
  set α : ℝ := lam / (nV + lam); set A := (nV / (nV + lam)) • G.normAdj
  have hα : α ∈ Set.Ioo 0 1 := ⟨div_pos hlam hden, (div_lt_one hden).mpr (by linarith)⟩
  have h1α : 1 - α = nV / (nV + lam) := by simp only [α]; field_simp [hden.ne']; ring
  have hM : regularizedKernel G.kernelInv2 lam = (2 * nV * lam / (nV + lam)) • (1 - A)⁻¹ := by
    rw [regularizedKernel_kernelInv2 G hG hlam, ← G.symBasicKernelNorm_def,
      G.symBasicKernelNorm_eq hG hα, h1α, smul_smul]; congr 1; simp only [α]; ring
  rw [hM, show (∑ i ∈ Finset.range (p + 1), A ^ i) = (1 - A)⁻¹ * (1 - A ^ (p + 1)) by
      rw [← one_sub_mul_geom_sum A p, ← Matrix.mul_assoc,
        inv_mul_1 (by dsimp only [A]; rw [← h1α]; exact G.isUnit_one_sub_smul_normAdj hα),
        one_mul], ← smul_sub, Matrix.mul_sub, mul_one, sub_sub_cancel, Matrix.smul_mul]
/-- Error-residual decomposition `M = M_ε + E_ε` for Instance 1 (`appendix.tex:532, 552`). -/
theorem regularizedKernel_kernelInv1_approx [Nonempty V] (G : EdgeWeightedGraph V) {lam : ℝ}
    (hlam : 0 < lam) {Xε Rε : Matrix V V ℝ} (hXε : G.basicKernelUnnorm (lam / nV) =
      Xε + (lam / nV) • (G.basicKernelUnnorm (lam / nV) * Rε)) :
    regularizedKernel G.kernelInv1 lam =
      (2 * lam) • Xε + (2 * lam * (lam / nV)) • (G.basicKernelUnnorm (lam / nV) * Rε) := by
  rw [regularizedKernel_kernelInv1 G hlam]; nth_rw 1 [hXε]; rw [smul_add, smul_smul]
/-- Error-residual decomposition `M = M_ε + E_ε` for Instance 2 (`appendix.tex:533, 558`). -/
theorem regularizedKernel_kernelInv2_approx [Nonempty V] (G : EdgeWeightedGraph V)
    (hG : G.HasPosDegrees) {lam : ℝ} (hlam : 0 < lam) {Xε Rε : Matrix V V ℝ} (hXε :
      G.basicKernelNorm (lam / (nV + lam)) = Xε + G.basicKernelNorm (lam / (nV + lam)) * Rε) :
    regularizedKernel G.kernelInv2 lam = (2 * nV) • (G.invSqrtDegDiag * Xε * G.sqrtDegDiag) +
      (2 * nV) • (G.invSqrtDegDiag * (G.basicKernelNorm (lam / (nV + lam)) * Rε) *
        G.sqrtDegDiag) := by
  rw [regularizedKernel_kernelInv2 G hG hlam]; nth_rw 1 [hXε]
  simp [Matrix.mul_add, Matrix.add_mul]
/-- Error-residual decomposition `M = M_ε + E_ε` for Instance 3 (`appendix.tex:535`). -/
theorem regularizedKernel_kernelInv3_approx [Nonempty V] (G : EdgeWeightedGraph V)
    (hG : G.HasPosDegrees) {β lam : ℝ} (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β * nV < nV + lam)
    {Xε Rε : Matrix V V ℝ} (hXε : G.basicKernelNorm ((nV + lam - β * nV) / (nV + lam)) =
      Xε + G.basicKernelNorm ((nV + lam - β * nV) / (nV + lam)) * Rε) :
    let α := (nV + lam - β * nV) / (nV + lam); let c := 2 * lam * nV / (nV + lam - β * nV)
    regularizedKernel (G.kernelInv3 β) lam = c • (G.invSqrtDegDiag * Xε * G.sqrtDegDiag) +
      c • (G.invSqrtDegDiag * (G.basicKernelNorm α * Rε) * G.sqrtDegDiag) := by
  intro α c; rw [regularizedKernel_kernelInv3 G hG hlam hβ0 hβ1]; dsimp only [α, c] at hXε ⊢
  nth_rw 1 [hXε]; simp [Matrix.mul_add, Matrix.add_mul]
/-- Error-residual decomposition `M = M_ε + E_ε` for Instance 4 (`appendix.tex:536`). -/
theorem regularizedKernel_kernelInv4_approx [Nonempty V] (G : EdgeWeightedGraph V) {β lam : ℝ}
    {s : V → ℝ} (hlam : 0 < lam) (hs : ∀ u, 0 < s u) (hα_num : 0 < nV * β + lam)
    {Xε Rε : Matrix V V ℝ} (hXε : G.basicKernelUnnormScaled ((nV * β + lam) / nV) s =
      Xε + ((nV * β + lam) / nV) • (G.basicKernelUnnormScaled ((nV * β + lam) / nV) s * Rε)) :
    let α := (nV * β + lam) / nV
    regularizedKernel (G.kernelInv4 β s) lam = (2 * lam) • (invSqrtDiag s * Xε * sqrtDiag s) +
      (2 * lam * α) • (invSqrtDiag s * (G.basicKernelUnnormScaled α s * Rε) * sqrtDiag s) := by
  intro α; rw [regularizedKernel_kernelInv4 G hlam hs hα_num]; dsimp only [α] at hXε ⊢
  nth_rw 1 [hXε]; simp [Matrix.mul_add, Matrix.add_mul, smul_smul]
/-- Error-residual decomposition `M = M_ε + E_ε` for Instance 5 (`appendix.tex:537`). -/
theorem regularizedKernel_kernelInv5_approx [DecidableEq V] [Nonempty V] (G : EdgeWeightedGraph V)
    {β lam : ℝ} {s : V → ℝ} (hlam : 0 < lam) (hs : ∀ u, 0 < s u) (hβ : 0 ≤ β)
    {Xε Rε : Matrix V V ℝ}
    (hXε : G.basicKernelUnnormScaled (2 * lam) (fun u ↦ β / (2 * lam) + s u / (2 * nV)) = Xε +
      (2 * lam) • (G.basicKernelUnnormScaled (2 * lam) (fun u ↦ β / (2 * lam) + s u / (2 * nV)) *
        Rε)) :
    let sTilde := fun u ↦ β / (2 * lam) + s u / (2 * nV)
    let C := (1 / (4 * nV * lam)) • sqrtDiag s + (β / (4 * lam ^ 2)) • invSqrtDiag s
    regularizedKernel (G.kernelInv5 β s) lam = C⁻¹ * Xε * sqrtDiag s +
      (2 * lam) • (C⁻¹ * (G.basicKernelUnnormScaled (2 * lam) sTilde * Rε) * sqrtDiag s) := by
  intro sTilde C; rw [regularizedKernel_kernelInv5 G hlam hs hβ]; dsimp only [sTilde, C] at hXε ⊢
  nth_rw 1 [hXε]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
/-- Error-residual decomposition `M = M_ε + E_ε` for Instance 6 (`appendix.tex:538`). -/
theorem regularizedKernel_kernelInv6_approx [DecidableEq V] [Nonempty V] (G : EdgeWeightedGraph V)
    {β b lam : ℝ} (hlam : 0 < lam) (hα : 0 < β + lam / nV) (hαb : 0 < (β + lam / nV) + nV * b)
    {Xε Rε : Matrix V V ℝ} (hXε : G.basicKernelUnnorm (β + lam / nV) =
      Xε + (β + lam / nV) • (G.basicKernelUnnorm (β + lam / nV) * Rε)) :
    let α := β + lam / nV; let P := (1 : Matrix V V ℝ) - (b / (α + nV * b)) • allOnesMatrix V
    regularizedKernel (G.kernelInv6 β b) lam =
      (2 * lam) • (Xε * P) + (2 * lam * α) • (G.basicKernelUnnorm α * Rε * P) := by
  intro α P; rw [regularizedKernel_kernelInv6 G hlam hα hαb]; dsimp only [α, P] at hXε ⊢
  nth_rw 1 [hXε]; rw [Matrix.add_mul, Matrix.smul_mul, smul_add, smul_smul]

/-! ### 6. Eigenvalue, quadratic, and trace bounds for parameterized kernels 3 and 4 -/
private lemma posDef_inv_and_quad_le [DecidableEq V] {K B : Matrix V V ℝ} {c m lam : ℝ}
    (hK : K = (c • B)⁻¹) (hB : B.PosDef) (hc : 0 < c) (hm : 0 < m) (hcm : c * m = 1 / (2 * lam))
    (hlow : ∀ y : V → ℝ, m * dotProduct y y ≤ dotProduct y (B *ᵥ y)) :
    K.PosDef ∧ ∀ x : V → ℝ, dotProduct x (K *ᵥ x) ≤ 2 * lam * dotProduct x x := by
  subst hK; refine ⟨(hB.smul hc).inv, fun x ↦ ?_⟩; let y := (c • B)⁻¹ *ᵥ x
  have hy : c * m * dotProduct y y ≤ dotProduct x y := calc
    c * m * dotProduct y y = c * (m * dotProduct y y) := mul_assoc _ _ _
    _ ≤ c * dotProduct y (B *ᵥ y) := mul_le_mul_of_nonneg_left (hlow y) hc.le
    _ = dotProduct y ((c • B) *ᵥ y) := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = dotProduct x y := by rw [dotProduct_comm, mulVec_mulVec, mul_inv_1 (hB.smul hc).isUnit,
        one_mulVec]
  have hxy : 0 ≤ dotProduct x y := by
    simpa [y] using (hB.smul hc).inv.posSemidef.dotProduct_mulVec_nonneg x
  have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u)
  have hcs : (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
    simpa [sq] using (PosDef.one (n := V) (R := ℝ)).star_dotProduct_mulVec_mul_le x y
  have hlam : 0 < lam := by nlinarith [one_div_pos.mp (hcm ▸ mul_pos hc hm)]
  rcases eq_or_lt_of_le hxy with h0 | _
  · rw [← h0]; exact mul_nonneg (mul_nonneg zero_le_two hlam.le) hxx
  · have h1 := mul_le_mul_of_nonneg_left hcs (mul_pos hc hm).le
    have h2 := mul_le_mul_of_nonneg_right hy hxx; rw [hcm] at h1 h2
    have hstep : dotProduct x y * (1 / (2 * lam)) ≤ dotProduct x x := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * lam by linarith)
    nlinarith [one_div_mul_cancel (show (2 * lam) ≠ 0 by linarith)]
private lemma trace_le_rpow {M : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V) (γ : ℝ)
    (h : M.PosDef ∧ ∀ x : V → ℝ, dotProduct x (M *ᵥ x) ≤ 2 * nV ^ γ * dotProduct x x) :
    M.trace ≤ 2 * nV ^ (1 + γ) := by
  classical
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega); rw [h.1.isHermitian.trace_eq_sum_eigenvalues]
  calc (∑ i : V, h.1.isHermitian.eigenvalues i) ≤ ∑ _i : V, (2 * nV ^ γ) :=
        Finset.sum_le_sum fun i _ ↦ eigenvalues_le_of_dotProduct_le h.1.isHermitian h.2 i
    _ = 2 * nV ^ (1 + γ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.rpow_add hn 1 γ, Real.rpow_one]; ring
private lemma kernelInv3_rpow_aux (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V) (γ : ℝ) :
    (regularizedKernel (G.kernelInv3 (nV ^ (γ - 1))) (nV ^ γ)).PosDef ∧ ∀ x : V → ℝ,
      dotProduct x (regularizedKernel (G.kernelInv3 (nV ^ (γ - 1))) (nV ^ γ) *ᵥ x) ≤
        2 * nV ^ γ * dotProduct x x := by
  classical
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega); have : Nonempty V := Fintype.card_pos_iff.mp
    (by omega); set lam : ℝ := nV ^ γ; have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hden : 0 < nV + lam := by linarith
  set α : ℝ := (nV + lam - nV ^ (γ - 1) * nV) / (nV + lam)
  have hα_eq : α = nV / (nV + lam) := by
    have hβn : nV ^ (γ - 1) * nV = lam := by rw [← Real.rpow_add_one hn.ne']; simp [lam]
    dsimp only [α]; rw [hβn]; ring
  have hα : α ∈ Set.Ioo 0 1 := hα_eq ▸ ⟨div_pos hn hden, (div_lt_one hden).mpr (by linarith)⟩
  refine posDef_inv_and_quad_le ((regularizedKernel_def _ lam).trans (congr_arg Inv.inv
    (kernelInv3_denom_eq G hlam))) (G.posDef_one_sub_smul_normAdj hα) (by positivity) hα.1
    (by rw [hα_eq]; field_simp [hlam.ne', hn.ne', hden.ne']) fun y ↦ ?_
  rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  nlinarith [G.dotProduct_normAdj_mulVec_le y, sub_pos.mpr hα.2]
/-- Positive definiteness of parameterized Kernel 3 at `λ = n^γ`, `β = n^{γ - 1}`. -/
theorem posDef_regularizedKernel_kernelInv3_rpow (G : EdgeWeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (γ : ℝ) : (regularizedKernel (G.kernelInv3 (nV ^ (γ - 1)))
      (nV ^ γ)).PosDef := (kernelInv3_rpow_aux G hcard γ).1
/-- Quadratic upper bound `xᵀ M_{n^γ, n^{γ-1}} x ≤ 2 n^γ xᵀ x` for Kernel 3. -/
theorem dotProduct_regularizedKernel_kernelInv3_rpow_mulVec_le (G : EdgeWeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (γ : ℝ) (x : V → ℝ) : dotProduct x (regularizedKernel
      (G.kernelInv3 (nV ^ (γ - 1))) (nV ^ γ) *ᵥ x) ≤ 2 * nV ^ γ * dotProduct x x :=
  (kernelInv3_rpow_aux G hcard γ).2 x
/-- Eigenvalue upper bound `λ_i(M_{n^γ, n^{γ-1}}) ≤ 2 n^γ` for Kernel 3. -/
theorem eigenvalues_regularizedKernel_kernelInv3_rpow_le [DecidableEq V]
    (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V) (γ : ℝ)
    (hM : (regularizedKernel (G.kernelInv3 (nV ^ (γ - 1))) (nV ^ γ)).PosDef) (i : V) :
    hM.isHermitian.eigenvalues i ≤ 2 * nV ^ γ :=
  eigenvalues_le_of_dotProduct_le hM.isHermitian (kernelInv3_rpow_aux G hcard γ).2 i
/-- Trace upper bound `tr(M_{n^γ, n^{γ-1}}) ≤ 2 n^{1 + γ}` for Kernel 3 (`appendix.tex:935`). -/
theorem trace_regularizedKernel_kernelInv3_rpow_le (G : EdgeWeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (γ : ℝ) : (regularizedKernel (G.kernelInv3 (nV ^ (γ - 1)))
      (nV ^ γ)).trace ≤ 2 * nV ^ (1 + γ) := trace_le_rpow hcard γ (kernelInv3_rpow_aux G hcard γ)
private lemma kernelInv4_rpow_aux (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    (γ : ℝ) (s : V → ℝ) :
    (regularizedKernel (G.kernelInv4 (1 - nV ^ γ / nV) s) (nV ^ γ)).PosDef ∧ ∀ x : V → ℝ,
      dotProduct x (regularizedKernel (G.kernelInv4 (1 - nV ^ γ / nV) s) (nV ^ γ) *ᵥ x) ≤
        2 * nV ^ γ * dotProduct x x := by
  classical
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega); have : Nonempty V := Fintype.card_pos_iff.mp
    (by omega); set lam : ℝ := nV ^ γ; have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hα1 : (nV * (1 - lam / nV) + lam) / nV = 1 := by field_simp [hn.ne']; ring
  refine posDef_inv_and_quad_le (by rw [regularizedKernel_def, kernelInv4_denom_eq G hlam s, hα1])
    (G.posDef_smul_one_add_invSqrtDiag_mul_unnormLaplacian_mul_invSqrtDiag zero_lt_one s)
    (by positivity) zero_lt_one (mul_one _) fun y ↦ ?_
  rw [add_mulVec, one_smul, one_mulVec, dotProduct_add]
  have h0 := (posSemidef_conj_of_isSymm G.posSemidef_unnormLaplacian
    (isSymm_invSqrtDiag s)).dotProduct_mulVec_nonneg y
  rw [star_trivial] at h0; linarith
/-- Positive definiteness of parameterized Kernel 4 at `λ = n^γ`, `β = 1 - λ / n`. -/
theorem posDef_regularizedKernel_kernelInv4_rpow (G : EdgeWeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (γ : ℝ) (s : V → ℝ) :
    (regularizedKernel (G.kernelInv4 (1 - nV ^ γ / nV) s) (nV ^ γ)).PosDef :=
  (kernelInv4_rpow_aux G hcard γ s).1
/-- Quadratic upper bound `xᵀ M_{n^γ, 1 - n^γ/n} x ≤ 2 n^γ xᵀ x` for Kernel 4. -/
theorem dotProduct_regularizedKernel_kernelInv4_rpow_mulVec_le (G : EdgeWeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (γ : ℝ) (s : V → ℝ) (x : V → ℝ) : dotProduct x (regularizedKernel
      (G.kernelInv4 (1 - nV ^ γ / nV) s) (nV ^ γ) *ᵥ x) ≤ 2 * nV ^ γ * dotProduct x x :=
  (kernelInv4_rpow_aux G hcard γ s).2 x
/-- Eigenvalue upper bound `λ_i(M_{n^γ, 1 - n^γ/n}) ≤ 2 n^γ` for Kernel 4. -/
theorem eigenvalues_regularizedKernel_kernelInv4_rpow_le [DecidableEq V]
    (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V) (γ : ℝ) (s : V → ℝ)
    (hM : (regularizedKernel (G.kernelInv4 (1 - nV ^ γ / nV) s) (nV ^ γ)).PosDef) (i : V) :
    hM.isHermitian.eigenvalues i ≤ 2 * nV ^ γ :=
  eigenvalues_le_of_dotProduct_le hM.isHermitian (kernelInv4_rpow_aux G hcard γ s).2 i
/-- Trace upper bound `tr(M_{n^γ, 1 - n^γ/n}) ≤ 2 n^{1 + γ}` for Kernel 4 (`appendix.tex:951`). -/
theorem trace_regularizedKernel_kernelInv4_rpow_le (G : EdgeWeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) (γ : ℝ) (s : V → ℝ) :
    (regularizedKernel (G.kernelInv4 (1 - nV ^ γ / nV) s) (nV ^ γ)).trace ≤ 2 * nV ^ (1 + γ) :=
  trace_le_rpow hcard γ (kernelInv4_rpow_aux G hcard γ s)
end PresentationsAndTraceBounds
end Papers.arxiv_2305_16257
