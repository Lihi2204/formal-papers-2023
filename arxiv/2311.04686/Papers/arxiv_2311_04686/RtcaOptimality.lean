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

public import Papers.arxiv_2311_04686.Defs
public import Papers.arxiv_2311_04686.LinearAlgebra
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# R-TCA Operator Bounds and Canonical Rayleigh–Ritz Optimality (`arXiv:2311.04686`)

This module formalizes the deterministic spectral properties of the R-TCA operator `A_R` and the
global optimality of the canonical R-TCA solution `W_R` (`eq:alternative_TCA`,
`eq:TCA_solution_eigen_sym`):

* **Operator positivity & spectral bounds**: `rTcaOperator_posSemidef`, `norm_rTcaOperator_le`,
  and `hermitianEigVal_rTcaOperator_bounds` (`0 ≤ λ_i(A_R) ≤ γ⁻¹ ‖K‖₂`).
* **Feasibility-orthonormality equivalences**: `isTcaFeasible_iff_orthonormalCols` and
  `isRfTcaFeasible_iff_orthonormalCols`.
* **Canonical R-TCA Rayleigh–Ritz optimality (`exists_optimal_rtca_solution`)**:
  For positive definite `K`, `γ > 0`, and `λ_{m-1}(A_R) > 0`, the explicit matrix
  `W_R = (γ K + K ℓ ℓᵀ K)⁻¹ K H U_R Λ_R⁻¹` is TCA-feasible, satisfies `H K W_R = U_R`, satisfies
  `A_R (H K W_R) = (H K W_R) Λ_R`, and globally minimizes `regularizedTcaLoss K ℓ γ` over all
  TCA-feasible `W ∈ ℝ^{n × m}`.
-/

public section

noncomputable section

open Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2311_04686

/-! ### 1. R-TCA Operator Bounds and Feasibility Characterizations -/

section RtcaBounds

/-- `rTcaOperator K ℓ γ` is positive semidefinite for `K.PosSemidef` and `γ > 0`. -/
theorem rTcaOperator_posSemidef {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) : (rTcaOperator K ℓ γ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rTcaOperator_isHermitian hK.isHermitian ℓ γ, fun u ↦ ?_⟩
  simp only [star_trivial]
  rw [rTcaOperator_eq_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr hγ.le) ?_
  have heq : u ⬝ᵥ ((centeringMatrix n * schurTcaKernel K ℓ γ * centeringMatrix n) *ᵥ u) =
      (centeringMatrix n *ᵥ u) ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ (centeringMatrix n *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose,
      dotProduct_comm]
  rw [heq]
  simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (schurTcaKernel_posSemidef hK ℓ hγ)).2 (centeringMatrix n *ᵥ u)

/-- Operator norm bound `‖rTcaOperator K ℓ γ‖₂ ≤ γ⁻¹ ‖K‖₂` for `K.PosSemidef` and `γ > 0`. -/
theorem norm_rTcaOperator_le {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ‖rTcaOperator K ℓ γ‖ ≤ γ⁻¹ * ‖K‖ := by
  have hF_psd := schurTcaKernel_posSemidef hK ℓ hγ
  have hF_le : ‖schurTcaKernel K ℓ γ‖ ≤ ‖K‖ := by
    apply norm_le_of_abs_dotProduct_mulVec_le hF_psd.isHermitian (norm_nonneg K)
    intro u
    have hnn : 0 ≤ u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u) := by
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF_psd).2 u
    rw [abs_of_nonneg hnn]
    exact le_trans (schurTcaKernel_quad_le hK ℓ u hγ)
      (le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm K u))
  rw [rTcaOperator_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hγ).le
  have h1 := norm_mul_le (centeringMatrix n * schurTcaKernel K ℓ γ) (centeringMatrix n)
  have h2 := norm_mul_le (centeringMatrix n) (schurTcaKernel K ℓ γ)
  have hH := norm_centeringMatrix_le_one n
  calc
    ‖centeringMatrix n * schurTcaKernel K ℓ γ * centeringMatrix n‖
      ≤ ‖centeringMatrix n * schurTcaKernel K ℓ γ‖ * ‖centeringMatrix n‖ := h1
    _ ≤ (‖centeringMatrix n‖ * ‖schurTcaKernel K ℓ γ‖) * ‖centeringMatrix n‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ (1 * ‖K‖) * 1 := by gcongr
    _ = ‖K‖ := by ring

/-- Helper extracting `A *ᵥ (b i).ofLp = hermitianEigVal hA i • (b i).ofLp` for the canonical
ordered eigenbasis `b` of a Hermitian matrix `A`. -/
private lemma mulVec_orderedEigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    A *ᵥ ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i).ofLp =
      Matrix.OrderedSVD.hermitianEigVal hA i •
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i).ofLp := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) i
  have hval := congrArg WithLp.ofLp h
  rw [Matrix.OrderedSVD.hermitianEigVal_def]
  exact hval

/-- Every ordered eigenvalue of `rTcaOperator K ℓ γ` lies in `[0, γ⁻¹ ‖K‖₂]`. -/
theorem hermitianEigVal_rTcaOperator_bounds {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) (i : Fin n) :
    0 ≤ Matrix.OrderedSVD.hermitianEigVal (rTcaOperator_isHermitian hK.isHermitian ℓ γ) i ∧
      Matrix.OrderedSVD.hermitianEigVal (rTcaOperator_isHermitian hK.isHermitian ℓ γ) i ≤
        γ⁻¹ * ‖K‖ := by
  have hAR_psd := rTcaOperator_posSemidef hK ℓ hγ
  have hAR_herm := rTcaOperator_isHermitian hK.isHermitian ℓ γ
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR_herm
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hnorm1 : ‖b i‖ = 1 := b.norm_eq_one i
  have hdot1 : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq (b i)
    rw [hnorm1, one_pow] at h
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
  have heig : rTcaOperator K ℓ γ *ᵥ (b i).ofLp =
      Matrix.OrderedSVD.hermitianEigVal hAR_herm i • (b i).ofLp :=
    mulVec_orderedEigenvectorBasis hAR_herm i
  have hquad : (b i).ofLp ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ (b i).ofLp) =
      Matrix.OrderedSVD.hermitianEigVal hAR_herm i := by
    rw [heig, dotProduct_smul, hdot1, smul_eq_mul, mul_one]
  have hnn : 0 ≤ Matrix.OrderedSVD.hermitianEigVal hAR_herm i := by
    rw [← hquad]
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAR_psd).2 _
  have hle : Matrix.OrderedSVD.hermitianEigVal hAR_herm i ≤ γ⁻¹ * ‖K‖ := by
    have h1 := abs_dotProduct_mulVec_le_norm (rTcaOperator K ℓ γ) (b i).ofLp
    rw [hquad, hdot1, mul_one, abs_of_nonneg hnn] at h1
    exact le_trans h1 (norm_rTcaOperator_le hK ℓ hγ)
  exact ⟨hnn, hle⟩

/-- TCA feasibility `Wᵀ K H K W = I_m` is equivalent to orthonormality of the columns of
`H K W`. -/
theorem isTcaFeasible_iff_orthonormalCols {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    IsTcaFeasible K W ↔ (centeringMatrix n * K * W)ᵀ * (centeringMatrix n * K * W) = 1 := by
  rw [isTcaFeasible_iff, Matrix.transpose_mul, Matrix.transpose_mul, centeringMatrix_transpose, hK]
  have heq : Wᵀ * (K * centeringMatrix n) * (centeringMatrix n * K * W) =
      Wᵀ * K * centeringMatrix n * K * W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (centeringMatrix n), centeringMatrix_mul_self]
  rw [heq]

/-- RF-TCA feasibility `Wᵀ Σ H Σᵀ W = I_m` is equivalent to orthonormality of the columns of
`H Σᵀ W`. -/
theorem isRfTcaFeasible_iff_orthonormalCols {N n m : ℕ}
    (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ) (W : Matrix (Fin N ⊕ Fin N) (Fin m) ℝ) :
    IsRfTcaFeasible Φ W ↔ (centeringMatrix n * Φᵀ * W)ᵀ * (centeringMatrix n * Φᵀ * W) = 1 := by
  rw [isRfTcaFeasible_iff, Matrix.transpose_mul, Matrix.transpose_mul, centeringMatrix_transpose,
    Matrix.transpose_transpose]
  have heq : Wᵀ * (Φ * centeringMatrix n) * (centeringMatrix n * Φᵀ * W) =
      Wᵀ * Φ * centeringMatrix n * Φᵀ * W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (centeringMatrix n), centeringMatrix_mul_self]
  rw [heq]

end RtcaBounds

/-! ### 2. Canonical R-TCA Solution and Global Optimality (`eq:TCA_solution_eigen_sym`) -/

section CanonicalRtca

/-- Helper: `K * vecMulVec ℓ ℓ * K = vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ)` for symmetric `K`. -/
private lemma mul_vecMulVec_mul_eq' {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) :
    K * Matrix.vecMulVec ℓ ℓ * K = Matrix.vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  have hKj : ∀ k, K k j = K j k := fun k ↦ congrFun (congrFun hK j) k
  simp_rw [hKj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Helper: `regularizedTcaLoss K ℓ γ W` equals the column sum of quadratic forms of
`M = γ K + K ℓ ℓᵀ K`. -/
private lemma regularizedTcaLoss_eq_sum_quad {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (γ : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    regularizedTcaLoss K ℓ γ W =
      ∑ j : Fin m,
        (fun i ↦ W i j) ⬝ᵥ ((γ • K + K * Matrix.vecMulVec ℓ ℓ * K) *ᵥ (fun i ↦ W i j)) := by
  rw [regularizedTcaLoss_eq_add]
  have htr : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (Wᵀ * A * W).trace = ∑ j : Fin m, (fun i ↦ W i j) ⬝ᵥ (A *ᵥ (fun i ↦ W i j)) := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ k : Fin n, (∑ i : Fin n, W i j * A i k) * W k j
        = ∑ k : Fin n, ∑ i : Fin n, W i j * A i k * W k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
      _ = ∑ i : Fin n, ∑ k : Fin n, W i j * A i k * W k j := Finset.sum_comm
      _ = ∑ i : Fin n, W i j * ∑ k : Fin n, A i k * W k j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 : (Wᵀ * K * Matrix.vecMulVec ℓ ℓ * K * W).trace =
      (Wᵀ * (K * Matrix.vecMulVec ℓ ℓ * K) * W).trace := by
    simp [Matrix.mul_assoc]
  rw [h1, htr, htr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Helper: Bessel's inequality for an orthonormal family `u : Fin m → EuclideanSpace ℝ (Fin n)`. -/
private lemma bessel_sum_sq_le_one {n m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin n)}
    (horth : ∀ j k : Fin m, ⟪u j, u k⟫_ℝ = if j = k then 1 else 0)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    ∑ j : Fin m, ⟪u j, e⟫_ℝ ^ 2 ≤ 1 := by
  let proj : EuclideanSpace ℝ (Fin n) := ∑ j : Fin m, ⟪u j, e⟫_ℝ • u j
  have hnn : 0 ≤ ⟪e - proj, e - proj⟫_ℝ := real_inner_self_nonneg
  have hpp : ⟪proj, proj⟫_ℝ = ∑ j : Fin m, ⟪u j, e⟫_ℝ ^ 2 := by
    dsimp only [proj]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, conj_trivial, horth j j]
      simp [sq]
    · intro k _ hkj
      rw [inner_smul_left, inner_smul_right, conj_trivial, horth j k]
      simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hep : ⟪e, proj⟫_ℝ = ∑ j : Fin m, ⟪u j, e⟫_ℝ ^ 2 := by
    dsimp only [proj]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm e (u j), sq]
  have hpe : ⟪proj, e⟫_ℝ = ⟪e, proj⟫_ℝ := real_inner_comm _ _
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hee, hep, hpe, hep, hpp] at hnn
  linarith

/-- **Canonical R-TCA Rayleigh–Ritz Optimality** (`eq:alternative_TCA`,
`eq:TCA_solution_eigen_sym`):
For positive definite `K ∈ ℝ^{n × n}`, `ℓ ∈ ℝ^n`, `γ > 0`, and `1 ≤ m < n` such that the `m`-th
ordered eigenvalue `λ_{m-1}(A_R)` is strictly positive, the explicit matrix
`W_R = (γ K + K ℓ ℓᵀ K)⁻¹ K H U_R Λ_R⁻¹` (where `U_R` has the top `m` canonical orthonormal
eigenvectors of `A_R`) is TCA-feasible, satisfies `H K W_R = U_R`, satisfies the R-TCA
eigenproblem `A_R (H K W_R) = (H K W_R) Λ_R`, and globally minimizes `regularizedTcaLoss K ℓ γ`
over all TCA-feasible `W ∈ ℝ^{n × m}`. -/
theorem exists_optimal_rtca_solution {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) (hm0 : 1 ≤ m) (hmn : m < n)
    (hlam_pos : 0 < Matrix.OrderedSVD.hermitianEigVal
      (rTcaOperator_isHermitian hK.isHermitian ℓ γ) ⟨m - 1, by omega⟩) :
    let hAR := rTcaOperator_isHermitian hK.isHermitian ℓ γ
    let b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR).eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    ∃ WR : Matrix (Fin n) (Fin m) ℝ,
      IsTcaFeasible K WR ∧
      (∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
        regularizedTcaLoss K ℓ γ WR ≤ regularizedTcaLoss K ℓ γ W) ∧
      (∀ j : Fin m, (fun i : Fin n ↦ (centeringMatrix n * K * WR) i j) =
        (b ⟨(j : ℕ), by omega⟩).ofLp) ∧
      LinearMap.range (Matrix.toEuclideanLin (centeringMatrix n * K * WR)) =
        Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m} ∧
      rTcaOperator K ℓ γ * (centeringMatrix n * K * WR) =
        (centeringMatrix n * K * WR) *
          Matrix.diagonal (fun j : Fin m ↦
            Matrix.OrderedSVD.hermitianEigVal hAR ⟨(j : ℕ), by omega⟩) := by
  dsimp only
  let hAR := rTcaOperator_isHermitian hK.isHermitian ℓ γ
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAR
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  let lam : Fin n → ℝ := Matrix.OrderedSVD.hermitianEigVal hAR
  have hlam_anti : Antitone lam := Matrix.OrderedSVD.hermitianEigVal_antitone hAR
  have hlam_nn : ∀ k : Fin n, 0 ≤ lam k := fun k ↦
    (hermitianEigVal_rTcaOperator_bounds hK.posSemidef ℓ hγ k).1
  have hlam_top_pos : ∀ j : Fin m, 0 < lam ⟨(j : ℕ), by omega⟩ := fun j ↦
    lt_of_lt_of_le hlam_pos (hlam_anti (Fin.le_def.mpr (by dsimp; omega)))
  let M : Matrix (Fin n) (Fin n) ℝ := γ • K + K * Matrix.vecMulVec ℓ ℓ * K
  have hM_pd : M.PosDef := by
    have h1 : (γ • K).PosDef := hK.smul hγ
    have h2 : (K * Matrix.vecMulVec ℓ ℓ * K).PosSemidef := by
      rw [mul_vecMulVec_mul_eq' hK.isHermitian.isSymm]
      simpa [Matrix.vecMulVec_eq] using Matrix.posSemidef_vecMulVec_self_star (K *ᵥ ℓ)
    exact h1.add_posSemidef h2
  have hM_sym : M.IsSymm := hM_pd.isHermitian.isSymm
  have hM_unit : IsUnit M := hM_pd.isUnit
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  have hM_inv_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  have hM_inv_sym : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM_sym]
  have hAR_inv : centeringMatrix n * K * M⁻¹ * K * centeringMatrix n = rTcaOperator K ℓ γ :=
    rTcaOperator_eq_inv_form hK ℓ hγ
  have hb_eig : ∀ k : Fin n, rTcaOperator K ℓ γ *ᵥ (b k).ofLp = lam k • (b k).ofLp :=
    fun k ↦ mulVec_orderedEigenvectorBasis hAR k
  let UR : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (b ⟨(j : ℕ), by omega⟩).ofLp i
  let Linv : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun j : Fin m ↦ (lam ⟨(j : ℕ), by omega⟩)⁻¹
  let WR : Matrix (Fin n) (Fin m) ℝ := M⁻¹ * K * centeringMatrix n * UR * Linv
  have hARUR_ent : ∀ (i : Fin n) (j : Fin m),
      (rTcaOperator K ℓ γ * UR) i j = lam ⟨(j : ℕ), by omega⟩ * UR i j := fun i j ↦ by
    have h := congrFun (hb_eig ⟨(j : ℕ), by omega⟩) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, UR, Pi.smul_apply, smul_eq_mul] using h
  have hHKWR : centeringMatrix n * K * WR = UR := by
    have h1 : centeringMatrix n * K * WR = rTcaOperator K ℓ γ * UR * Linv := by
      dsimp only [WR]
      rw [← hAR_inv]
      simp [Matrix.mul_assoc]
    rw [h1]
    ext i j
    rw [Matrix.mul_diagonal]
    rw [hARUR_ent i j, mul_comm (lam _), mul_assoc, mul_inv_cancel₀ (hlam_top_pos j).ne', mul_one]
  have hUR_orth : URᵀ * UR = 1 := by
    ext a b'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, UR, Matrix.of_apply, Matrix.one_apply]
    have hinn : ⟪b ⟨(a : ℕ), by omega⟩, b ⟨(b' : ℕ), by omega⟩⟫_ℝ =
        ∑ i : Fin n, (b ⟨(a : ℕ), by omega⟩).ofLp i * (b ⟨(b' : ℕ), by omega⟩).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [← hinn, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  have hWR_feas : IsTcaFeasible K WR := by
    rw [isTcaFeasible_iff_orthonormalCols hK.isHermitian.isSymm, hHKWR, hUR_orth]
  have hWR_cols : ∀ j : Fin m, (fun i : Fin n ↦ (centeringMatrix n * K * WR) i j) =
      (b ⟨(j : ℕ), by omega⟩).ofLp := fun j ↦ by
    rw [hHKWR]; rfl
  have hWR_range : LinearMap.range (Matrix.toEuclideanLin (centeringMatrix n * K * WR)) =
      Matrix.OrderedSVD.hermitianEigenSpan hAR {j : Fin n | (j : ℕ) < m} := by
    rw [hHKWR, Matrix.OrderedSVD.hermitianEigenSpan_def]
    have hle : LinearMap.range (Matrix.toEuclideanLin UR) ≤
        hsym.eigenvectorSpan (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
          {j : Fin n | (j : ℕ) < m} := by
      rintro _ ⟨y, rfl⟩
      have hy : Matrix.toEuclideanLin UR y =
          ∑ j : Fin m, y.ofLp j • b ⟨(j : ℕ), by omega⟩ := by
        apply WithLp.ofLp_injective 2
        ext i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, UR, mul_comm]
      rw [hy]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      exact (hsym.eigenvectorBasis_mem_eigenvectorSpan_iff
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ⟨(j : ℕ), by omega⟩).mpr (by simp)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hcard : ({j : Fin n | (j : ℕ) < m} : Set (Fin n)).ncard = m := by
      have hfin : ({j : Fin n | (j : ℕ) < m} : Set (Fin n)) =
          ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m) : Set (Fin n)) := by
        ext j; simp
      rw [hfin, Set.ncard_coe_finset]
      have hcm : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m).card =
          (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun j hj ↦ (⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ c _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
        intro j _
        exact ⟨⟨(j : ℕ), by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
      simpa using hcm
    have hfin_span : Module.finrank ℝ (hsym.eigenvectorSpan
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) {j : Fin n | (j : ℕ) < m}) = m := by
      rw [hsym.finrank_eigenvectorSpan, hcard]
    have hinj : Function.Injective (Matrix.toEuclideanLin UR) := by
      intro x y hxy
      have h1 : Matrix.toEuclideanLin (URᵀ * UR) x = Matrix.toEuclideanLin (URᵀ * UR) y := by
        have hmul : ∀ z, Matrix.toEuclideanLin (URᵀ * UR) z =
            Matrix.toEuclideanLin URᵀ (Matrix.toEuclideanLin UR z) := fun z ↦ by
          apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hmul, hmul, hxy]
      rw [hUR_orth] at h1
      simpa using h1
    rw [hfin_span, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hWR_eig : rTcaOperator K ℓ γ * (centeringMatrix n * K * WR) =
      (centeringMatrix n * K * WR) *
        Matrix.diagonal (fun j : Fin m ↦ lam ⟨(j : ℕ), by omega⟩) := by
    rw [hHKWR]
    ext i j
    rw [Matrix.mul_diagonal, hARUR_ent i j, mul_comm]
  have hWR_loss : regularizedTcaLoss K ℓ γ WR = ∑ j : Fin m, (lam ⟨(j : ℕ), by omega⟩)⁻¹ := by
    have hMW : WRᵀ * M * WR = Linv := by
      have hLinvT : Linvᵀ = Linv := Matrix.diagonal_transpose _
      have h1 : WRᵀ * M * WR =
          Linv * URᵀ * (centeringMatrix n * K * M⁻¹ * M * M⁻¹ * K * centeringMatrix n) *
            UR * Linv := by
        dsimp only [WR]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          hLinvT, centeringMatrix_transpose, hK.isHermitian.isSymm, hM_inv_sym]
        simp [Matrix.mul_assoc]
      rw [h1, show centeringMatrix n * K * M⁻¹ * M * M⁻¹ * K * centeringMatrix n =
          centeringMatrix n * K * M⁻¹ * K * centeringMatrix n by
        calc
          centeringMatrix n * K * M⁻¹ * M * M⁻¹ * K * centeringMatrix n
            = centeringMatrix n * K * (M⁻¹ * M) * M⁻¹ * K * centeringMatrix n := by
              simp [Matrix.mul_assoc]
          _ = centeringMatrix n * K * M⁻¹ * K * centeringMatrix n := by
              rw [hM_inv_mul, Matrix.mul_one]]
      rw [hAR_inv]
      have hARUR : rTcaOperator K ℓ γ * UR =
          UR * Matrix.diagonal (fun j : Fin m ↦ lam ⟨(j : ℕ), by omega⟩) := by
        rw [← hHKWR]; exact hWR_eig
      calc
        Linv * URᵀ * rTcaOperator K ℓ γ * UR * Linv
          = Linv * URᵀ * (rTcaOperator K ℓ γ * UR) * Linv := by simp [Matrix.mul_assoc]
        _ = Linv * (URᵀ * UR) * Matrix.diagonal (fun j : Fin m ↦ lam ⟨(j : ℕ), by omega⟩) *
              Linv := by rw [hARUR]; simp [Matrix.mul_assoc]
        _ = Linv * Matrix.diagonal (fun j : Fin m ↦ lam ⟨(j : ℕ), by omega⟩) * Linv := by
              rw [hUR_orth, Matrix.mul_one]
        _ = Linv := by
              ext a b'
              simp only [Linv, Matrix.mul_diagonal, Matrix.diagonal_apply]
              by_cases hab : a = b'
              · subst hab
                simp [inv_mul_cancel₀ (hlam_top_pos a).ne']
              · simp [hab]
    rw [regularizedTcaLoss_eq_sum_quad]
    have htr : (WRᵀ * M * WR).trace =
        ∑ j : Fin m, (fun i ↦ WR i j) ⬝ᵥ (M *ᵥ (fun i ↦ WR i j)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        ∑ k : Fin n, (∑ i : Fin n, WR i j * M i k) * WR k j
          = ∑ k : Fin n, ∑ i : Fin n, WR i j * M i k * WR k j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
        _ = ∑ i : Fin n, ∑ k : Fin n, WR i j * M i k * WR k j := Finset.sum_comm
        _ = ∑ i : Fin n, WR i j * ∑ k : Fin n, M i k * WR k j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← htr, hMW]
    simp [Matrix.trace, Linv]
  have hWR_opt : ∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
      regularizedTcaLoss K ℓ γ WR ≤ regularizedTcaLoss K ℓ γ W := by
    intro W hWfeas
    rw [hWR_loss, regularizedTcaLoss_eq_sum_quad]
    have hker : ∀ k : Fin n, lam k = 0 → centeringMatrix n *ᵥ (b k).ofLp = 0 := by
      intro k hk0
      have hAR0 : rTcaOperator K ℓ γ *ᵥ (b k).ofLp = 0 := by rw [hb_eig, hk0, zero_smul]
      set y : Fin n → ℝ := K *ᵥ (centeringMatrix n *ᵥ (b k).ofLp)
      have hquad0 : y ⬝ᵥ (M⁻¹ *ᵥ y) = 0 := by
        have hq : (b k).ofLp ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ (b k).ofLp) = y ⬝ᵥ (M⁻¹ *ᵥ y) := by
          rw [← hAR_inv]
          have h1 : (centeringMatrix n * K * M⁻¹ * K * centeringMatrix n) *ᵥ (b k).ofLp =
              centeringMatrix n *ᵥ (K *ᵥ (M⁻¹ *ᵥ y)) := by
            simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          calc
            (b k).ofLp ⬝ᵥ ((centeringMatrix n * K * M⁻¹ * K * centeringMatrix n) *ᵥ (b k).ofLp)
              = (b k).ofLp ⬝ᵥ (centeringMatrix n *ᵥ (K *ᵥ (M⁻¹ *ᵥ y))) := by rw [h1]
            _ = (centeringMatrix n *ᵥ (b k).ofLp) ⬝ᵥ (K *ᵥ (M⁻¹ *ᵥ y)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose]
            _ = y ⬝ᵥ (M⁻¹ *ᵥ y) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isHermitian.isSymm]
        rw [← hq, hAR0, dotProduct_zero]
      have hMinvy0 : M⁻¹ *ᵥ y = 0 := by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pd).2 hne
        simp only [star_trivial] at hpos
        have hMmy : M *ᵥ (M⁻¹ *ᵥ y) = y := by
          rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
        rw [hMmy, dotProduct_comm] at hpos
        linarith
      have hy0 : y = 0 := by
        have := congrArg (M *ᵥ ·) hMinvy0
        rwa [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      by_contra hHne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hK).2 hHne
      simp only [star_trivial] at hpos
      have hy0' : K *ᵥ (centeringMatrix n *ᵥ (b k).ofLp) = 0 := hy0
      rw [hy0', dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    let U : Matrix (Fin n) (Fin m) ℝ := centeringMatrix n * K * W
    have hUorth : Uᵀ * U = 1 :=
      (isTcaFeasible_iff_orthonormalCols hK.isHermitian.isSymm W).mp hWfeas
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ U i j)
    have hu_orth : ∀ j₁ j₂ : Fin m, ⟪u j₁, u j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
      have h := congrFun (congrFun hUorth j₁) j₂
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, u,
        mul_comm] using h
    have hc_zero : ∀ j : Fin m, ∀ k : Fin n, lam k = 0 → ⟪u j, b k⟫_ℝ = 0 := by
      intro j k hk0
      have hu_eq : (u j).ofLp = centeringMatrix n *ᵥ (K *ᵥ (fun i ↦ W i j)) := by
        ext i
        simp only [u, U, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        calc
          ∑ r : Fin n, (∑ s : Fin n, centeringMatrix n i s * K s r) * W r j
            = ∑ r : Fin n, ∑ s : Fin n, centeringMatrix n i s * K s r * W r j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
          _ = ∑ s : Fin n, ∑ r : Fin n, centeringMatrix n i s * K s r * W r j := Finset.sum_comm
          _ = ∑ s : Fin n, centeringMatrix n i s * ∑ r : Fin n, K s r * W r j :=
              Finset.sum_congr rfl fun s _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [hu_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose,
        hker k hk0, zero_dotProduct]
    let Spos : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 0 < lam k
    have hcol_lb : ∀ j : Fin m,
        ∑ k ∈ Spos, ⟪u j, b k⟫_ℝ ^ 2 / lam k ≤
          (fun i ↦ W i j) ⬝ᵥ (M *ᵥ (fun i ↦ W i j)) := by
      intro j
      let w : Fin n → ℝ := fun i ↦ W i j
      let zvec : EuclideanSpace ℝ (Fin n) := ∑ k ∈ Spos, (⟪u j, b k⟫_ℝ / lam k) • b k
      let z : Fin n → ℝ := zvec.ofLp
      have hARz : rTcaOperator K ℓ γ *ᵥ z = (u j).ofLp := by
        have h1 : Matrix.toEuclideanLin (rTcaOperator K ℓ γ) zvec = u j := by
          dsimp only [zvec]
          rw [map_sum]
          have hterm : ∀ k ∈ Spos,
              Matrix.toEuclideanLin (rTcaOperator K ℓ γ) ((⟪u j, b k⟫_ℝ / lam k) • b k) =
                ⟪u j, b k⟫_ℝ • b k := fun k hk ↦ by
            have hkpos : 0 < lam k := (Finset.mem_filter.mp hk).2
            rw [map_smul, show Matrix.toEuclideanLin (rTcaOperator K ℓ γ) (b k) = lam k • b k by
              apply WithLp.ofLp_injective 2
              simpa [Matrix.toLpLin_apply] using hb_eig k, smul_smul,
              div_mul_cancel₀ _ hkpos.ne']
          rw [Finset.sum_congr rfl hterm]
          have hall : ∑ k ∈ Spos, ⟪u j, b k⟫_ℝ • b k = ∑ k : Fin n, ⟪u j, b k⟫_ℝ • b k := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
            have hk0 : lam k = 0 := by
              have hnot : ¬ 0 < lam k := by simpa [Spos] using hk
              linarith [hlam_nn k]
            rw [hc_zero j k hk0, zero_smul]
          rw [hall]
          have hrepr := b.sum_repr (u j)
          simpa [OrthonormalBasis.repr_apply_apply, real_inner_comm] using hrepr
        exact congrArg WithLp.ofLp h1
      have hz_quad : z ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ z) = ∑ k ∈ Spos, ⟪u j, b k⟫_ℝ ^ 2 / lam k := by
        rw [hARz]
        have hinn : z ⬝ᵥ (u j).ofLp = ⟪zvec, u j⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, z, mul_comm]
        rw [hinn]
        dsimp only [zvec]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_left, conj_trivial, real_inner_comm (b k) (u j)]
        ring
      have hHKw : centeringMatrix n *ᵥ (K *ᵥ w) = (u j).ofLp := by
        ext i
        simp only [u, U, w, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        calc
          ∑ k : Fin n, centeringMatrix n i k * ∑ r : Fin n, K k r * W r j
            = ∑ k : Fin n, ∑ r : Fin n, centeringMatrix n i k * K k r * W r j :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ r : Fin n, ∑ k : Fin n, centeringMatrix n i k * K k r * W r j := Finset.sum_comm
          _ = ∑ r : Fin n, (∑ k : Fin n, centeringMatrix n i k * K k r) * W r j :=
              Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul ..).symm
      let d : Fin n → ℝ := w - M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))
      have hd_nn : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by
        simpa only [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_pd.posSemidef).2 d
      have hMd : M *ᵥ (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))) =
          K *ᵥ (centeringMatrix n *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      have hterm1 : w ⬝ᵥ (K *ᵥ (centeringMatrix n *ᵥ z)) = z ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ z) := by
        rw [hARz, ← hHKw]
        calc
          w ⬝ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))
            = (K *ᵥ w) ⬝ᵥ (centeringMatrix n *ᵥ z) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isHermitian.isSymm]
          _ = (centeringMatrix n *ᵥ (K *ᵥ w)) ⬝ᵥ z := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMatrix_transpose]
          _ = z ⬝ᵥ (centeringMatrix n *ᵥ (K *ᵥ w)) := dotProduct_comm _ _
      have hterm2 : (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))) ⬝ᵥ (M *ᵥ w) =
          z ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ z) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym, hMd, dotProduct_comm]
        exact hterm1
      have hterm3 : (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))) ⬝ᵥ (K *ᵥ (centeringMatrix n *ᵥ z)) =
          z ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ z) := by
        rw [← hAR_inv]
        have h1 : (centeringMatrix n * K * M⁻¹ * K * centeringMatrix n) *ᵥ z =
            centeringMatrix n *ᵥ (K *ᵥ (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z)))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        calc
          (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))) ⬝ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))
            = (centeringMatrix n *ᵥ z) ⬝ᵥ (K *ᵥ (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z)))) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.isHermitian.isSymm,
                dotProduct_comm]
          _ = z ⬝ᵥ (centeringMatrix n *ᵥ (K *ᵥ (M⁻¹ *ᵥ (K *ᵥ (centeringMatrix n *ᵥ z))))) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                centeringMatrix_transpose, dotProduct_comm]
          _ = z ⬝ᵥ ((centeringMatrix n * K * M⁻¹ * K * centeringMatrix n) *ᵥ z) := by rw [h1]
      have hexp : d ⬝ᵥ (M *ᵥ d) = w ⬝ᵥ (M *ᵥ w) - z ⬝ᵥ (rTcaOperator K ℓ γ *ᵥ z) := by
        dsimp only [d]
        rw [Matrix.mulVec_sub, hMd, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          hterm1, hterm2, hterm3]
        ring
      rw [hexp, hz_quad] at hd_nn
      linarith
    let p : Fin n → ℝ := fun k ↦ ∑ j : Fin m, ⟪u j, b k⟫_ℝ ^ 2
    have hp_nn : ∀ k : Fin n, 0 ≤ p k := fun k ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hp_le1 : ∀ k : Fin n, p k ≤ 1 := fun k ↦
      bessel_sum_sq_le_one hu_orth (b k) (b.norm_eq_one k)
    have hp_sum : ∑ k ∈ Spos, p k = (m : ℝ) := by
      calc
        ∑ k ∈ Spos, p k = ∑ k : Fin n, p k := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
          have hk0 : lam k = 0 := by
            have hnot : ¬ 0 < lam k := by simpa [Spos] using hk
            linarith [hlam_nn k]
          simp [p, hc_zero _ k hk0]
        _ = ∑ j : Fin m, ∑ k : Fin n, ⟪u j, b k⟫_ℝ ^ 2 := Finset.sum_comm
        _ = ∑ j : Fin m, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hn1 : ‖u j‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, hu_orth j j]
            simp
          have hparseval : ∑ k : Fin n, ⟪u j, b k⟫_ℝ ^ 2 = ‖u j‖ ^ 2 := by
            rw [← b.repr.norm_map (u j), EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
          rw [hparseval, hn1]
        _ = (m : ℝ) := by simp
    let Stop : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < m
    have hStop_sub : Stop ⊆ Spos := by
      intro k hk
      have hkm : (k : ℕ) < m := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlam_top_pos ⟨(k : ℕ), hkm⟩⟩
    have hStop_card : (Stop.card : ℝ) = (m : ℝ) := by
      have hcard : Stop.card = (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun j hj ↦ (⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ c _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
        intro j _
        exact ⟨⟨(j : ℕ), by omega⟩, by simp [Stop, j.isLt], Fin.ext rfl⟩
      have hcard' : Stop.card = m := by simpa using hcard
      exact_mod_cast hcard'
    have hStop_sum : ∑ j : Fin m, (lam ⟨(j : ℕ), by omega⟩)⁻¹ = ∑ k ∈ Stop, (lam k)⁻¹ := by
      refine Finset.sum_bij (fun j _ ↦ (⟨(j : ℕ), by omega⟩ : Fin n))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun a _ c _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun k hk ↦ ⟨⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    set μ := (lam ⟨m - 1, by omega⟩)⁻¹
    have hbath : ∑ k ∈ Stop, (lam k)⁻¹ ≤ ∑ k ∈ Spos, p k / lam k := by
      have h1 : ∑ k ∈ Stop, (p k - 1) * μ ≤ ∑ k ∈ Stop, (p k / lam k - (lam k)⁻¹) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm : (k : ℕ) < m := (Finset.mem_filter.mp hk).2
        have hle : lam ⟨m - 1, by omega⟩ ≤ lam k :=
          hlam_anti (Fin.le_def.mpr (by dsimp; omega))
        have hinv : (lam k)⁻¹ ≤ μ := inv_anti₀ hlam_pos hle
        have hdiff : (p k - 1) * μ ≤ (p k - 1) * (lam k)⁻¹ := by
          have : 0 ≤ 1 - p k := by linarith [hp_le1 k]
          nlinarith
        calc
          (p k - 1) * μ ≤ (p k - 1) * (lam k)⁻¹ := hdiff
          _ = p k / lam k - (lam k)⁻¹ := by ring
      have h2 : ∑ k ∈ Spos \ Stop, p k * μ ≤ ∑ k ∈ Spos \ Stop, p k / lam k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkpos : 0 < lam k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
        have hkge : m ≤ (k : ℕ) := by
          have hnot : ¬ (k : ℕ) < m := by simpa [Stop] using (Finset.mem_sdiff.mp hk).2
          omega
        have hle : lam k ≤ lam ⟨m - 1, by omega⟩ :=
          hlam_anti (Fin.le_def.mpr (by dsimp; omega))
        have hinv : μ ≤ (lam k)⁻¹ := inv_anti₀ hkpos hle
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (hp_nn k)
      have hsplit_lhs : ∑ k ∈ Spos, p k / lam k =
          ∑ k ∈ Stop, p k / lam k + ∑ k ∈ Spos \ Stop, p k / lam k :=
        (Finset.sum_sdiff hStop_sub).symm.trans (add_comm _ _)
      have hsplit_p : ∑ k ∈ Spos, p k = ∑ k ∈ Stop, p k + ∑ k ∈ Spos \ Stop, p k :=
        (Finset.sum_sdiff hStop_sub).symm.trans (add_comm _ _)
      have hsum1 : ∑ k ∈ Stop, (p k - 1) * μ = (∑ k ∈ Stop, p k - (m : ℝ)) * μ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hStop_card]
      have hsum2 : ∑ k ∈ Spos \ Stop, p k * μ = (∑ k ∈ Spos \ Stop, p k) * μ := by
        rw [← Finset.sum_mul]
      have hzero : (∑ k ∈ Stop, p k - (m : ℝ)) * μ + (∑ k ∈ Spos \ Stop, p k) * μ = 0 := by
        rw [← add_mul]
        have hadd : ∑ k ∈ Stop, p k - (m : ℝ) + ∑ k ∈ Spos \ Stop, p k = 0 := by linarith
        rw [hadd, zero_mul]
      rw [Finset.sum_sub_distrib] at h1
      linarith
    calc
      ∑ j : Fin m, (lam ⟨(j : ℕ), by omega⟩)⁻¹
        = ∑ k ∈ Stop, (lam k)⁻¹ := hStop_sum
      _ ≤ ∑ k ∈ Spos, p k / lam k := hbath
      _ = ∑ j : Fin m, ∑ k ∈ Spos, ⟪u j, b k⟫_ℝ ^ 2 / lam k := by
          simp_rw [p, Finset.sum_div]
          exact Finset.sum_comm
      _ ≤ ∑ j : Fin m, (fun i ↦ W i j) ⬝ᵥ (M *ᵥ (fun i ↦ W i j)) :=
          Finset.sum_le_sum fun j _ ↦ hcol_lb j
  exact ⟨WR, hWR_feas, hWR_opt, hWR_cols, hWR_range, hWR_eig⟩

end CanonicalRtca

end Papers.arxiv_2311_04686
