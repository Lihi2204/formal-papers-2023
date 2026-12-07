module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Generalizing the SVD of a matrix
   under non-standard inner product and its applications to linear ill-posed problems",
   arXiv:2312.10403, https://arxiv.org/abs/2312.10403. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2312_10403.WeightedSVD
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Weighted Tikhonov Regularization, Subspace Projection Regularization, and Fredholm Quadrature

This module formalizes Section 5 (Theorem 5.1 (Eq. (5.1)), Subspace
Projection Regularization (Eq. (5.2)), Remarks 5.1 and 5.2, and Truncated WSVD) and the
quadrature discretization and benchmark kernels of Section 6
of Haibo Li, *Generalizing the SVD of a matrix under non-standard inner product and its
applications to linear ill-posed problems* (`arXiv:2312.10403v1`), under standard Lean axioms.

## Main declarations

* `weightedTikhonovObjective`, `weightedTikhonovObjective_eq_tikhonovObjective`: the weighted
  Tikhonov objective `‖A x - b‖₂² + λ ‖x‖_M²` (Eq. 1.7) and its Cholesky
  equivalence to standard-form Tikhonov regularization for `A L⁻¹`.
* `weightedTikhonovSol`, `isLeast_weightedTikhonovObjective`, `weightedTikhonovObjective_eq_iff`:
  Theorem 5.1, proving global optimality and uniqueness of the filtered WSVD
  expansion `x_λ = ∑_{i=1}^r (σᵢ² / (σᵢ² + λ)) ((uᵢᵀ b) / σᵢ) vᵢ` for `λ > 0`.
* `IsSPRSol`, `IsMOrthonormalCols`, `colSubmodule`, `sprBasisSol`, `isSPRSol_sprBasisSol`,
  `existsUnique_isSPRSol_of_isMOrthonormalCols`, `isSPRSol_eye_krylov_iff`: Subspace Projection
  Regularization (Eq. (5.2)) and Remarks 5.1–5.2.
* `twsvdSol`, `WeightedSVD.rightLeadingCols`, `isMOrthonormalCols_rightLeadingCols`,
  `sprBasisSol_rightLeadingCols_eq_twsvdSol`, `isSPRSol_wsvd_subspace_twsvdSol`: Truncated WSVD
  (TWSVD) regularization as SPR on the leading right weighted singular subspace.
* `simpsonCoeff`, `simpsonWeights`, `simpsonWeightMatrix`, `simpsonWeightMatrix_posDef`,
  `simpsonWeights_sum`, `uniformGrid`, `fredholmQuadMatrix`, `shawKernel`, `phillipsKernel`,
  `expProdKernel`, `greenKernel`: composite Simpson quadrature discretization and the four
  Fredholm integral equation test problems of Section 6.
-/

namespace Papers.arxiv_2312_10403

open Matrix
open scoped ComplexOrder

public section

/-! ### 1. Weighted Tikhonov Regularization (Eq. (1.7) & Theorem 5.1) -/

/-- The weighted Tikhonov regularization objective `‖A x - b‖₂² + λ ‖x‖_M²`
(Eq. 1.7). -/
noncomputable def weightedTikhonovObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) : ℝ :=
  euclidNorm (A *ᵥ x - b) ^ 2 + lam * weightedNorm M x ^ 2

/-- Definitional expansion of `weightedTikhonovObjective`. -/
theorem weightedTikhonovObjective_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    weightedTikhonovObjective A M b lam x =
      euclidNorm (A *ᵥ x - b) ^ 2 + lam * weightedNorm M x ^ 2 := by
  rfl

@[simp] theorem weightedTikhonovObjective_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    weightedTikhonovObjective A M b lam x =
      euclidNorm (A *ᵥ x - b) ^ 2 + lam * weightedNorm M x ^ 2 := by
  rfl

/-- At `λ = 0`, `weightedTikhonovObjective` reduces to the squared residual `‖A x - b‖₂²`. -/
theorem weightedTikhonovObjective_zero_param {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    weightedTikhonovObjective A M b 0 x = euclidNorm (A *ᵥ x - b) ^ 2 := by
  simp [weightedTikhonovObjective]

/-- At `x = 0`, `weightedTikhonovObjective` evaluates to `‖b‖₂²`. -/
theorem weightedTikhonovObjective_at_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) :
    weightedTikhonovObjective A M b lam 0 = euclidNorm b ^ 2 := by
  have hneg : euclidNorm (-b) = euclidNorm b := by
    rw [← neg_one_smul ℝ b, euclidNorm_smul]; simp
  rw [weightedTikhonovObjective_def, Matrix.mulVec_zero, zero_sub, hneg, weightedNorm_zero]
  ring

/-- Cholesky transformation of weighted Tikhonov regularization into standard-form Tikhonov
regularization for `A L⁻¹` under `x̄ = L x` (Section 5, lines 602–603). -/
theorem weightedTikhonovObjective_eq_tikhonovObjective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {M L : Matrix (Fin n) (Fin n) ℝ}
    (hML : M = Lᵀ * L) (hL : IsUnit L) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    weightedTikhonovObjective A M b lam x =
      (A * L⁻¹).tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 (L *ᵥ x)) := by
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hmul : (A * L⁻¹) *ᵥ (L *ᵥ x) = A *ᵥ x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL_det, Matrix.mul_one]
  rw [weightedTikhonovObjective_def, Matrix.tikhonovObjective_def,
    weightedNorm_eq_euclidNorm_mulVec hML, euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp]
  congr 2
  rw [← WithLp.toLp_sub, ← hmul]
  rfl

/-- The filtered WSVD solution
`x_λ = ∑_{i : σᵢ > 0} (σᵢ² / (σᵢ² + λ)) ((uᵢᵀ b) / σᵢ) vᵢ` (Theorem 5.1). -/
noncomputable def weightedTikhonovSol {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ)
    (lam : ℝ) : Fin n → ℝ :=
  ∑ i : Fin (min m n),
    if 0 < D.s i then
      ((D.s i ^ 2 / (D.s i ^ 2 + lam)) *
        (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i)) •
        (fun c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
    else 0

/-- Definitional expansion of `weightedTikhonovSol`. -/
theorem weightedTikhonovSol_def {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) (lam : ℝ) :
    weightedTikhonovSol D b lam =
      ∑ i : Fin (min m n),
        if 0 < D.s i then
          ((D.s i ^ 2 / (D.s i ^ 2 + lam)) *
            (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i)) •
            (fun c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        else 0 := by rfl

@[simp] theorem weightedTikhonovSol_apply {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ)
    (lam : ℝ) (c : Fin n) :
    weightedTikhonovSol D b lam c =
      (∑ i : Fin (min m n),
        if 0 < D.s i then
          ((D.s i ^ 2 / (D.s i ^ 2 + lam)) *
            (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i)) •
            (fun col ↦ D.V col ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        else 0) c := by rfl

/-- Rank-indexed form of `weightedTikhonovSol` summing over `i < A.rank`
(Eq. (5.1)). -/
theorem weightedTikhonovSol_eq_sum_range_rank {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) (lam : ℝ) :
    weightedTikhonovSol D b lam =
      ∑ i : Fin (min m n),
        if (i : ℕ) < A.rank then
          ((D.s i ^ 2 / (D.s i ^ 2 + lam)) *
            (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i)) •
            (fun c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        else 0 := by
  rw [weightedTikhonovSol_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hD.pos_singularValue_iff_lt_rank hM i]

private lemma dotProduct_mulVec_comm_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : dotProduct x (A *ᵥ y) = dotProduct y (Aᵀ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma normal_eq_weightedTikhonovSol {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Aᵀ *ᵥ (A *ᵥ weightedTikhonovSol D b lam - b) +
      lam • (M *ᵥ weightedTikhonovSol D b lam) = 0 := by
  let x_lam := weightedTikhonovSol D b lam
  let uCol : Fin (min m n) → (Fin m → ℝ) :=
    fun i r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩
  let vCol : Fin (min m n) → (Fin n → ℝ) :=
    fun i c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, _, hs, _, _⟩
  have hAx : A *ᵥ x_lam =
      ∑ i : Fin (min m n),
        if 0 < D.s i then
          ((D.s i ^ 2 / (D.s i ^ 2 + lam)) * dotProduct (uCol i) b) • uCol i
        else 0 := by
    dsimp [x_lam]; rw [weightedTikhonovSol_def, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Matrix.mulVec_smul, hD.mulVec_col_V_of_lt_min hM i, smul_smul]
      dsimp [uCol]; congr 1; field_simp [ne_of_gt hi]
    · exact Matrix.mulVec_zero A
  have hAtAx_add : Aᵀ *ᵥ (A *ᵥ x_lam) + lam • (M *ᵥ x_lam) =
      ∑ i : Fin (min m n), dotProduct (uCol i) b • (Aᵀ *ᵥ uCol i) := by
    rw [hAx, Matrix.mulVec_sum]
    have hMx : lam • (M *ᵥ x_lam) =
        ∑ i : Fin (min m n),
          if 0 < D.s i then
            (lam * ((D.s i ^ 2 / (D.s i ^ 2 + lam)) *
              (dotProduct (uCol i) b / D.s i))) • (M *ᵥ vCol i)
          else 0 := by
      dsimp [x_lam]; rw [weightedTikhonovSol_def, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [Matrix.mulVec_smul, smul_smul]
      · simp
    rw [hMx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · dsimp [uCol, vCol]
      rw [Matrix.mulVec_smul, hD.transpose_mulVec_col_U_of_lt_min hM i, smul_smul, ← add_smul,
        smul_smul]
      congr 1
      have hden : D.s i ^ 2 + lam ≠ 0 := ne_of_gt (add_pos (sq_pos_of_pos hi) hlam)
      have hsne : D.s i ≠ 0 := ne_of_gt hi
      field_simp [hden, hsne]
    · have hs0 : D.s i = 0 := le_antisymm (not_lt.mp hi) (hs i)
      rw [Matrix.mulVec_zero, add_zero, hD.transpose_mulVec_col_U_of_lt_min hM i, hs0,
        zero_smul, smul_zero]
  let y₀ : Fin m → ℝ := ∑ i : Fin (min m n), dotProduct (uCol i) b • uCol i
  have hAt_y₀ : Aᵀ *ᵥ y₀ = Aᵀ *ᵥ b := by
    have hMt : Mᵀ = M := hM.1.eq
    have hAt : Aᵀ = M * D.V * D.sigmaMatrixᵀ * D.Uᵀ := by
      rw [hD.eq_eval, WeightedSVD.eval_def]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMt, Matrix.mul_assoc]
    have hu_ortho : ∀ i j : Fin (min m n),
        dotProduct (uCol i) (uCol j) = if i = j then 1 else 0 := by
      intro i j
      have hentry := congrFun
        (congrFun hU ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
        ⟨j.1, lt_of_lt_of_le j.2 (min_le_left m n)⟩
      have hval : (⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩ : Fin m) =
          ⟨j.1, lt_of_lt_of_le j.2 (min_le_left m n)⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simpa [uCol, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply,
        hval] using hentry
    have hproj : ∀ i : Fin (min m n), dotProduct (uCol i) y₀ = dotProduct (uCol i) b := by
      intro i; dsimp [y₀]; rw [dotProduct_sum, Finset.sum_eq_single i]
      · rw [dotProduct_smul, hu_ortho i i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          smul_eq_mul, mul_one]
      · intro j _ hj; rw [dotProduct_smul, hu_ortho i j,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj.symm), smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsigU : (D.sigmaMatrixᵀ * D.Uᵀ) *ᵥ y₀ = (D.sigmaMatrixᵀ * D.Uᵀ) *ᵥ b := by
      ext c
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        WeightedSVD.sigmaMatrix_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcomm : (∑ x : Fin m, ∑ x_1 : Fin m,
          (if h : x_1.1 = c.1 then D.s ⟨x_1.1, Nat.lt_min.2 ⟨x_1.2, h ▸ c.2⟩⟩ else 0) *
            D.U x x_1 * b x) =
          ∑ x_1 : Fin m, ∑ x : Fin m,
            (if h : x_1.1 = c.1 then D.s ⟨x_1.1, Nat.lt_min.2 ⟨x_1.2, h ▸ c.2⟩⟩ else 0) *
              D.U x x_1 * b x := Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrc : r.1 = c.1
      · have hmin : r.1 < min m n := Nat.lt_min.2 ⟨r.2, hrc ▸ c.2⟩
        simp only [hrc, ↓reduceDIte]
        have hp := hproj ⟨r.1, hmin⟩
        simp only [uCol, dotProduct] at hp
        have hsum_eq : (∑ x : Fin m, D.U x r * y₀ x) = ∑ x : Fin m, D.U x r * b x := hp
        simp only [mul_assoc, ← Finset.mul_sum, hsum_eq]
      · simp [hrc]
    calc Aᵀ *ᵥ y₀
        = (M * D.V * D.sigmaMatrixᵀ * D.Uᵀ) *ᵥ y₀ := by rw [hAt]
      _ = (M * D.V) *ᵥ ((D.sigmaMatrixᵀ * D.Uᵀ) *ᵥ y₀) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (M * D.V) *ᵥ ((D.sigmaMatrixᵀ * D.Uᵀ) *ᵥ b) := by rw [hsigU]
      _ = Aᵀ *ᵥ b := by
          rw [hAt]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_sub, sub_add_eq_add_sub, hAtAx_add]
  have hsum_y₀ : (∑ i : Fin (min m n), dotProduct (uCol i) b • (Aᵀ *ᵥ uCol i)) = Aᵀ *ᵥ y₀ := by
    dsimp [y₀]; rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul]
  rw [hsum_y₀, hAt_y₀, sub_self]

/-- Exact quadratic expansion of `weightedTikhonovObjective A M b lam x` around
`weightedTikhonovSol D b lam` (Theorem 5.1, lines 611–623). -/
theorem weightedTikhonovObjective_sub_weightedTikhonovSol {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : Fin n → ℝ) :
    weightedTikhonovObjective A M b lam x =
      weightedTikhonovObjective A M b lam (weightedTikhonovSol D b lam) +
        euclidNorm (A *ᵥ (x - weightedTikhonovSol D b lam)) ^ 2 +
        lam * weightedNorm M (x - weightedTikhonovSol D b lam) ^ 2 := by
  let x_lam := weightedTikhonovSol D b lam
  let d := x - x_lam
  have hx : x = x_lam + d := (add_sub_cancel x_lam x).symm
  have hM_symm : M.IsSymm := hM.1.eq
  have hres : euclidNorm (A *ᵥ x - b) ^ 2 =
      euclidNorm (A *ᵥ x_lam - b) ^ 2 + 2 * dotProduct (A *ᵥ x_lam - b) (A *ᵥ d) +
        euclidNorm (A *ᵥ d) ^ 2 := by
    rw [hx, Matrix.mulVec_add, add_sub_right_comm, euclidNorm_sq, euclidNorm_sq, euclidNorm_sq,
      dotProduct_add, dotProduct_comm (A *ᵥ x_lam - b + A *ᵥ d) (A *ᵥ x_lam - b),
      dotProduct_comm (A *ᵥ x_lam - b + A *ᵥ d) (A *ᵥ d),
      dotProduct_add, dotProduct_add, dotProduct_comm (A *ᵥ d) (A *ᵥ x_lam - b)]
    ring
  have hreg : weightedNorm M x ^ 2 =
      weightedNorm M x_lam ^ 2 + 2 * weightedInner M x_lam d + weightedNorm M d ^ 2 := by
    rw [hx, weightedNorm_sq hM.posSemidef, weightedNorm_sq hM.posSemidef,
      weightedNorm_sq hM.posSemidef, weightedInner_add_left, weightedInner_add_right,
      weightedInner_add_right, weightedInner_symm hM_symm d x_lam]
    ring
  have hnorm_eq := normal_eq_weightedTikhonovSol hM hD b hlam
  have hcross : dotProduct (A *ᵥ x_lam - b) (A *ᵥ d) + lam * weightedInner M x_lam d = 0 := by
    have h1 : dotProduct (A *ᵥ x_lam - b) (A *ᵥ d) = dotProduct d (Aᵀ *ᵥ (A *ᵥ x_lam - b)) :=
      dotProduct_mulVec_comm_local A (A *ᵥ x_lam - b) d
    have h2 : lam * weightedInner M x_lam d = dotProduct d (lam • (M *ᵥ x_lam)) := by
      rw [weightedInner_apply, dotProduct_mulVec_comm_local M x_lam d, hM_symm.eq,
        dotProduct_smul, smul_eq_mul]
    rw [h1, h2, ← dotProduct_add, hnorm_eq, dotProduct_zero]
  simp only [weightedTikhonovObjective_apply]
  change euclidNorm (A *ᵥ x - b) ^ 2 + lam * weightedNorm M x ^ 2 =
    euclidNorm (A *ᵥ x_lam - b) ^ 2 + lam * weightedNorm M x_lam ^ 2 +
      euclidNorm (A *ᵥ d) ^ 2 + lam * weightedNorm M d ^ 2
  rw [hres, hreg]
  linarith [hcross]

/-- **Theorem 5.1 (Eq. (5.1), global optimality)**: for `M.PosDef`,
`D.IsWeightedSVD M A`, and `0 < lam`, `weightedTikhonovSol D b lam` attains the global minimum of
`weightedTikhonovObjective A M b lam` on `ℝⁿ`. -/
theorem isLeast_weightedTikhonovObjective {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (weightedTikhonovObjective A M b lam))
      (weightedTikhonovObjective A M b lam (weightedTikhonovSol D b lam)) := by
  refine ⟨⟨weightedTikhonovSol D b lam, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [weightedTikhonovObjective_sub_weightedTikhonovSol hM hD b hlam x]
  have h1 : 0 ≤ euclidNorm (A *ᵥ (x - weightedTikhonovSol D b lam)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * weightedNorm M (x - weightedTikhonovSol D b lam) ^ 2 :=
    mul_nonneg (le_of_lt hlam) (sq_nonneg _)
  linarith

/-- **Theorem 5.1 (Eq. (5.1), uniqueness)**: for `M.PosDef`, `D.IsWeightedSVD M A`, and
`0 < lam`, `weightedTikhonovSol D b lam` is the unique global minimizer of
`weightedTikhonovObjective A M b lam`. -/
theorem weightedTikhonovObjective_eq_iff {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : Fin n → ℝ) :
    weightedTikhonovObjective A M b lam x =
        weightedTikhonovObjective A M b lam (weightedTikhonovSol D b lam) ↔
      x = weightedTikhonovSol D b lam := by
  refine ⟨fun heq ↦ ?_, fun hx ↦ by rw [hx]⟩
  rw [weightedTikhonovObjective_sub_weightedTikhonovSol hM hD b hlam x] at heq
  have h1 : 0 ≤ euclidNorm (A *ᵥ (x - weightedTikhonovSol D b lam)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * weightedNorm M (x - weightedTikhonovSol D b lam) ^ 2 :=
    mul_nonneg (le_of_lt hlam) (sq_nonneg _)
  have hreg0 : weightedNorm M (x - weightedTikhonovSol D b lam) ^ 2 = 0 := by
    nlinarith
  have hnorm0 : weightedNorm M (x - weightedTikhonovSol D b lam) = 0 := sq_eq_zero_iff.mp hreg0
  exact sub_eq_zero.mp ((weightedNorm_eq_zero_iff hM (x - weightedTikhonovSol D b lam)).mp hnorm0)

/-! ### 2. Subspace Projection Regularization (SPR, Eq. (5.2) & Remarks 5.1–5.2) -/

/-- Subspace projection regularization (SPR) solution predicate: `x ∈ S` minimizes
`‖A y - b‖₂` over `y ∈ S`, and among all such `S`-constrained least-squares minimizers has
minimum `M`-norm `‖x‖_M` (Eq. 5.2). -/
def IsSPRSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (S : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  x ∈ S ∧ (∀ y ∈ S, euclidNorm (A *ᵥ x - b) ≤ euclidNorm (A *ᵥ y - b)) ∧
    (∀ z ∈ S, (∀ y ∈ S, euclidNorm (A *ᵥ z - b) ≤ euclidNorm (A *ᵥ y - b)) →
      weightedNorm M x ≤ weightedNorm M z)

/-- Definitional expansion of `IsSPRSol`. -/
theorem isSPRSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (S : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsSPRSol A M b S x ↔
      x ∈ S ∧ (∀ y ∈ S, euclidNorm (A *ᵥ x - b) ≤ euclidNorm (A *ᵥ y - b)) ∧
        (∀ z ∈ S, (∀ y ∈ S, euclidNorm (A *ᵥ z - b) ≤ euclidNorm (A *ᵥ y - b)) →
          weightedNorm M x ≤ weightedNorm M z) := by
  rfl

@[simp] theorem isSPRSol_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (S : Submodule ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    IsSPRSol A M b S x ↔
      x ∈ S ∧ (∀ y ∈ S, euclidNorm (A *ᵥ x - b) ≤ euclidNorm (A *ᵥ y - b)) ∧
        (∀ z ∈ S, (∀ y ∈ S, euclidNorm (A *ᵥ z - b) ≤ euclidNorm (A *ᵥ y - b)) →
          weightedNorm M x ≤ weightedNorm M z) := by
  rfl

/-- A matrix `W ∈ ℝ^{n × k}` has `M`-orthonormal columns if `Wᵀ * M * W = 1` (Remark 5.2). -/
def IsMOrthonormalCols {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Wᵀ * M * W = 1

/-- Definitional expansion of `IsMOrthonormalCols`. -/
theorem isMOrthonormalCols_def {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    IsMOrthonormalCols M W ↔ Wᵀ * M * W = 1 := by
  rfl

@[simp] theorem isMOrthonormalCols_iff {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    IsMOrthonormalCols M W ↔ Wᵀ * M * W = 1 := by
  rfl

/-- An `M`-orthonormal column basis preserves inner products: `⟨W y₁, W y₂⟩_M = ⟨y₁, y₂⟩₂`. -/
theorem IsMOrthonormalCols.weightedInner_mulVec {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin k) ℝ} (hW : IsMOrthonormalCols M W) (y₁ y₂ : Fin k → ℝ) :
    weightedInner M (W *ᵥ y₁) (W *ᵥ y₂) = dotProduct y₁ y₂ := by
  rw [weightedInner_apply, dotProduct_comm,
    dotProduct_mulVec_comm_local W (M *ᵥ (W *ᵥ y₂)) y₁,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (isMOrthonormalCols_iff M W).mp hW, Matrix.one_mulVec]

/-- An `M`-orthonormal column basis is an isometry `(ℝ^k, ‖·‖₂) → (ℝⁿ, ‖·‖_M)`. -/
theorem IsMOrthonormalCols.weightedNorm_mulVec {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin k) ℝ} (hW : IsMOrthonormalCols M W) (y : Fin k → ℝ) :
    weightedNorm M (W *ᵥ y) = euclidNorm y := by
  rw [weightedNorm_apply, hW.weightedInner_mulVec, euclidNorm_apply]

/-- The column space `span {W_1, ..., W_k} ⊆ ℝⁿ` of a matrix `W ∈ ℝ^{n × k}`. -/
def colSubmodule {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin k ↦ fun i : Fin n ↦ W i j)

/-- Definitional expansion of `colSubmodule`. -/
theorem colSubmodule_def {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) :
    colSubmodule W = Submodule.span ℝ (Set.range fun j : Fin k ↦ fun i : Fin n ↦ W i j) := by
  rfl

/-- Membership in `colSubmodule W` is equivalent to lying in the column range `{W *ᵥ y | y}`. -/
theorem mem_colSubmodule_iff {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) :
    x ∈ colSubmodule W ↔ ∃ y : Fin k → ℝ, W *ᵥ y = x := by
  rw [colSubmodule_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · ext i; rw [← hy]; simp [Matrix.mulVec, dotProduct, mul_comm]
  · ext i; rw [← hy]; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The SPR solution `x_k = W *ᵥ ((A * W).pinv *ᵥ b)` in an `M`-orthonormal basis `W`
(Remark 5.2, line 647). -/
noncomputable def sprBasisSol {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (b : Fin m → ℝ) : Fin n → ℝ :=
  W *ᵥ ((A * W).pinv *ᵥ b)

/-- Definitional expansion of `sprBasisSol`. -/
theorem sprBasisSol_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (b : Fin m → ℝ) :
    sprBasisSol A W b = W *ᵥ ((A * W).pinv *ᵥ b) := by
  rfl

@[simp] theorem sprBasisSol_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (b : Fin m → ℝ) (i : Fin n) :
    sprBasisSol A W b i = (W *ᵥ ((A * W).pinv *ᵥ b)) i := by
  rfl

/-- **Remark 5.2 (existence & formula)**: when `M.PosDef` and `W` has `M`-orthonormal columns,
`sprBasisSol A W b = W *ᵥ ((A * W).pinv *ᵥ b)` solves the SPR problem on `colSubmodule W`. -/
theorem isSPRSol_sprBasisSol {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin n) (Fin k) ℝ}
    (hW : IsMOrthonormalCols M W) (b : Fin m → ℝ) :
    IsSPRSol A M b (colSubmodule W) (sprBasisSol A W b) := by
  let B : Matrix (Fin m) (Fin k) ℝ := A * W
  let y₀ : Fin k → ℝ := B.pinv *ᵥ b
  have hy₀_toLp : WithLp.toLp 2 y₀ = B.pinv.toEuclideanLin (WithLp.toLp 2 b) := rfl
  have hy₀_ls : B.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 y₀) := by
    rw [hy₀_toLp]; exact Matrix.isLeastSquaresSol_pinv B (WithLp.toLp 2 b)
  refine ⟨(mem_colSubmodule_iff W _).mpr ⟨y₀, rfl⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := (mem_colSubmodule_iff W z).mp hz
    have hstep := (Matrix.isLeastSquaresSol_iff.mp hy₀_ls) (WithLp.toLp 2 y)
    rw [← euclidNorm_eq_norm_toLp, ← euclidNorm_eq_norm_toLp] at hstep
    simpa [sprBasisSol_def, B, y₀, Matrix.mulVec_mulVec] using hstep
  · intro z hz hz_min
    obtain ⟨y, rfl⟩ := (mem_colSubmodule_iff W z).mp hz
    have hy_ls : B.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 y) := by
      rw [Matrix.isLeastSquaresSol_iff]; intro y'
      have hmin := hz_min (W *ᵥ y'.ofLp) ((mem_colSubmodule_iff W _).mpr ⟨y'.ofLp, rfl⟩)
      rw [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp] at hmin
      have hlin : B.toEuclideanLin y' = WithLp.toLp 2 ((A * W) *ᵥ y'.ofLp) := rfl
      have hlin0 : B.toEuclideanLin (WithLp.toLp 2 y) = WithLp.toLp 2 ((A * W) *ᵥ y) := rfl
      rw [hlin, hlin0]
      simpa only [← WithLp.toLp_sub, Matrix.mulVec_mulVec] using hmin
    have hnorm := Matrix.norm_pinv_toEuclideanLin_le hy_ls
    rw [← hy₀_toLp, ← euclidNorm_eq_norm_toLp, ← euclidNorm_eq_norm_toLp] at hnorm
    rw [sprBasisSol_def, hW.weightedNorm_mulVec y₀, hW.weightedNorm_mulVec y]
    exact hnorm

/-- **Remark 5.2 (uniqueness)**: when `W` has `M`-orthonormal columns, `sprBasisSol A W b` is the
unique SPR solution in `colSubmodule W`. -/
theorem existsUnique_isSPRSol_of_isMOrthonormalCols {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin n) (Fin k) ℝ}
    (hW : IsMOrthonormalCols M W) (b : Fin m → ℝ) :
    ∃! x : Fin n → ℝ, IsSPRSol A M b (colSubmodule W) x := by
  let B : Matrix (Fin m) (Fin k) ℝ := A * W
  let y₀ : Fin k → ℝ := B.pinv *ᵥ b
  have hy₀_toLp : WithLp.toLp 2 y₀ = B.pinv.toEuclideanLin (WithLp.toLp 2 b) := rfl
  refine ⟨sprBasisSol A W b, isSPRSol_sprBasisSol A hW b, ?_⟩
  rintro x ⟨hx_mem, hx_min, hx_norm⟩
  obtain ⟨y, rfl⟩ := (mem_colSubmodule_iff W x).mp hx_mem
  have hy_ls : B.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 y) := by
    rw [Matrix.isLeastSquaresSol_iff]; intro y'
    have hmin := hx_min (W *ᵥ y'.ofLp) ((mem_colSubmodule_iff W _).mpr ⟨y'.ofLp, rfl⟩)
    rw [euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp] at hmin
    have hlin : B.toEuclideanLin y' = WithLp.toLp 2 ((A * W) *ᵥ y'.ofLp) := rfl
    have hlin0 : B.toEuclideanLin (WithLp.toLp 2 y) = WithLp.toLp 2 ((A * W) *ᵥ y) := rfl
    rw [hlin, hlin0]
    simpa only [← WithLp.toLp_sub, Matrix.mulVec_mulVec] using hmin
  have hle₁ : euclidNorm y ≤ euclidNorm y₀ := by
    have hle := hx_norm (sprBasisSol A W b)
      ((mem_colSubmodule_iff W _).mpr ⟨y₀, rfl⟩)
      (isSPRSol_sprBasisSol A hW b).2.1
    rwa [sprBasisSol_def, hW.weightedNorm_mulVec y, hW.weightedNorm_mulVec y₀] at hle
  have hle₂ : euclidNorm y₀ ≤ euclidNorm y := by
    have hnorm := Matrix.norm_pinv_toEuclideanLin_le hy_ls
    rwa [← hy₀_toLp, ← euclidNorm_eq_norm_toLp, ← euclidNorm_eq_norm_toLp] at hnorm
  have hnorm_eq : ‖WithLp.toLp 2 y‖ = ‖B.pinv.toEuclideanLin (WithLp.toLp 2 b)‖ := by
    rw [← hy₀_toLp, ← euclidNorm_eq_norm_toLp, ← euclidNorm_eq_norm_toLp]
    exact le_antisymm hle₁ hle₂
  have hy_eq : WithLp.toLp 2 y = B.pinv.toEuclideanLin (WithLp.toLp 2 b) :=
    (Matrix.norm_eq_norm_pinv_iff_eq hy_ls).mp hnorm_eq
  have hy_vec : y = y₀ := congrArg WithLp.ofLp hy_eq
  rw [hy_vec, sprBasisSol_def]

/-- For `M = 1`, `IsSPRSol A 1 b S x` specializes to minimum Euclidean norm `‖x‖₂` among
`S`-constrained least-squares minimizers (Remark 5.1). -/
theorem isSPRSol_one_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (S : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsSPRSol A 1 b S x ↔
      x ∈ S ∧ (∀ y ∈ S, euclidNorm (A *ᵥ x - b) ≤ euclidNorm (A *ᵥ y - b)) ∧
        (∀ z ∈ S, (∀ y ∈ S, euclidNorm (A *ᵥ z - b) ≤ euclidNorm (A *ᵥ y - b)) →
          euclidNorm x ≤ euclidNorm z) := by
  have hw1 : ∀ v : Fin n → ℝ, weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) v = euclidNorm v :=
    fun v ↦ by simp [weightedNorm_apply, weightedInner_apply, euclidNorm_apply]
  simp only [isSPRSol_iff, hw1]

private lemma pow_mulVecLin_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (j : ℕ) :
    ∃ w : Fin m → ℝ, Aᵀ *ᵥ w = ((Matrix.mulVecLin (Aᵀ * A)) ^ j) (Aᵀ *ᵥ b) := by
  induction j with
  | zero => exact ⟨b, rfl⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(A * Aᵀ) *ᵥ w, ?_⟩
    rw [pow_succ']
    change Aᵀ *ᵥ ((A * Aᵀ) *ᵥ w) =
      Matrix.mulVecLin (Aᵀ * A) (((Matrix.mulVecLin (Aᵀ * A)) ^ j) (Aᵀ *ᵥ b))
    rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec]

private lemma mem_krylovSubspace_mulVecLin_transpose_mul_self {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) {z : Fin n → ℝ}
    (hz : z ∈ Module.End.krylovSubspace (Matrix.mulVecLin (Aᵀ * A)) (Aᵀ *ᵥ b) k) :
    ∃ w : Fin m → ℝ, Aᵀ *ᵥ w = z := by
  rw [Module.End.krylovSubspace_def] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, _, rfl⟩
    exact pow_mulVecLin_transpose_mul_self A b j
  | zero => exact ⟨0, Matrix.mulVec_zero Aᵀ⟩
  | add u v _ _ hu hv =>
    obtain ⟨w₁, rfl⟩ := hu; obtain ⟨w₂, rfl⟩ := hv
    exact ⟨w₁ + w₂, Matrix.mulVec_add Aᵀ w₁ w₂⟩
  | smul c u _ hu =>
    obtain ⟨w, rfl⟩ := hu
    exact ⟨c • w, Matrix.mulVec_smul Aᵀ c w⟩

/-- **Remark 5.1**: for `M = I_n` and the Krylov subspace `S = 𝒦_k(Aᵀ A, Aᵀ b)`,
`IsSPRSol A 1 b S x` characterizes the `k`-th standard LSQR subspace minimizer
`x ∈ 𝒦_k(Aᵀ A, Aᵀ b)` minimizing `‖A y - b‖₂` over `y ∈ 𝒦_k(Aᵀ A, Aᵀ b)`. -/
theorem isSPRSol_eye_krylov_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (x : Fin n → ℝ) :
    IsSPRSol A 1 b (Module.End.krylovSubspace (Matrix.mulVecLin (Aᵀ * A)) (Aᵀ *ᵥ b) k) x ↔
      x ∈ Module.End.krylovSubspace (Matrix.mulVecLin (Aᵀ * A)) (Aᵀ *ᵥ b) k ∧
        ∀ y ∈ Module.End.krylovSubspace (Matrix.mulVecLin (Aᵀ * A)) (Aᵀ *ᵥ b) k,
          euclidNorm (A *ᵥ x - b) ≤ euclidNorm (A *ᵥ y - b) := by
  rw [isSPRSol_one_iff]
  refine ⟨fun ⟨hxS, hmin, _⟩ ↦ ⟨hxS, hmin⟩, fun ⟨hxS, hmin⟩ ↦ ⟨hxS, hmin, ?_⟩⟩
  intro z hzS hz_min
  let S := Module.End.krylovSubspace (Matrix.mulVecLin (Aᵀ * A)) (Aᵀ *ᵥ b) k
  have horth : ∀ (u : Fin n → ℝ), u ∈ S →
      (∀ y ∈ S, euclidNorm (A *ᵥ u - b) ≤ euclidNorm (A *ᵥ y - b)) →
      ∀ v ∈ S, dotProduct (A *ᵥ u - b) (A *ᵥ v) = 0 := by
    intro u huS hu_min v hvS
    by_contra hne
    let c := dotProduct (A *ᵥ u - b) (A *ᵥ v)
    have hc_ne : c ≠ 0 := hne
    have hAv_ne : euclidNorm (A *ᵥ v) ≠ 0 := by
      intro h0
      have hv0 : A *ᵥ v = 0 := (euclidNorm_eq_zero_iff _).mp h0
      exact hc_ne (by simp [c, hv0])
    let t := -c / euclidNorm (A *ᵥ v) ^ 2
    have hyS : u + t • v ∈ S := S.add_mem huS (S.smul_mem t hvS)
    have hle := hu_min (u + t • v) hyS
    have hsq : euclidNorm (A *ᵥ u - b) ^ 2 ≤ euclidNorm (A *ᵥ (u + t • v) - b) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (euclidNorm_nonneg _), abs_of_nonneg (euclidNorm_nonneg _)]
        exact hle)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_sub_right_comm, euclidNorm_sq, euclidNorm_sq,
      dotProduct_add, dotProduct_comm (A *ᵥ u - b + t • A *ᵥ v) (A *ᵥ u - b),
      dotProduct_comm (A *ᵥ u - b + t • A *ᵥ v) (t • A *ᵥ v),
      dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_comm (A *ᵥ v) (A *ᵥ u - b)] at hsq
    simp only [smul_eq_mul] at hsq
    have hiden : 2 * (t * c) + t * (t * dotProduct (A *ᵥ v) (A *ᵥ v)) =
        -(c ^ 2 / euclidNorm (A *ᵥ v) ^ 2) := by
      dsimp [t, c]; rw [← euclidNorm_sq]
      field_simp [hAv_ne]
      ring
    have hpos : 0 < c ^ 2 / euclidNorm (A *ᵥ v) ^ 2 :=
      div_pos (sq_pos_of_ne_zero hc_ne) (sq_pos_of_ne_zero hAv_ne)
    linarith
  have hdS : z - x ∈ S := S.sub_mem hzS hxS
  have hd1 := horth x hxS hmin (z - x) hdS
  have hd2 := horth z hzS hz_min (z - x) hdS
  have hAd0 : dotProduct (A *ᵥ (z - x)) (A *ᵥ (z - x)) = 0 := by
    have hsub : dotProduct ((A *ᵥ z - b) - (A *ᵥ x - b)) (A *ᵥ (z - x)) = 0 := by
      rw [sub_dotProduct, hd2, hd1, sub_self]
    have heq : (A *ᵥ z - b) - (A *ᵥ x - b) = A *ᵥ (z - x) := by
      rw [Matrix.mulVec_sub]; abel
    rwa [heq] at hsub
  have hAd_vec : A *ᵥ (z - x) = 0 := dotProduct_self_eq_zero.mp hAd0
  obtain ⟨w, hw⟩ := mem_krylovSubspace_mulVecLin_transpose_mul_self A b k hdS
  have hd_dot : dotProduct (z - x) (z - x) = 0 := by
    calc dotProduct (z - x) (z - x)
        = dotProduct (Aᵀ *ᵥ w) (z - x) := by rw [hw]
      _ = dotProduct (z - x) (Aᵀ *ᵥ w) := dotProduct_comm _ _
      _ = dotProduct w (A *ᵥ (z - x)) := (dotProduct_mulVec_comm_local A w (z - x)).symm
      _ = 0 := by rw [hAd_vec, dotProduct_zero]
  have hzx : z = x := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd_dot)
  rw [hzx]

/-! ### 3. Truncated WSVD (TWSVD) Regularization (Section 5, lines 650–657) -/

/-- The truncated weighted SVD (TWSVD) regularized solution
`x_k = ∑_{i < k, σᵢ > 0} ((uᵢᵀ b) / σᵢ) vᵢ` (Section 5, line 655). -/
noncomputable def twsvdSol {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  ∑ i : Fin (min m n),
    if (i : ℕ) < k ∧ 0 < D.s i then
      (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
        (fun c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
    else 0

/-- Definitional expansion of `twsvdSol`. -/
theorem twsvdSol_def {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) (k : ℕ) :
    twsvdSol D b k =
      ∑ i : Fin (min m n),
        if (i : ℕ) < k ∧ 0 < D.s i then
          (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
            (fun c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        else 0 := by rfl

@[simp] theorem twsvdSol_apply {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) (k : ℕ)
    (c : Fin n) :
    twsvdSol D b k c =
      (∑ i : Fin (min m n),
        if (i : ℕ) < k ∧ 0 < D.s i then
          (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
            (fun col ↦ D.V col ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        else 0) c := by rfl

/-- At truncation index `k = 0`, `twsvdSol D b 0 = 0`. -/
@[simp] theorem twsvdSol_zero {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) :
    twsvdSol D b 0 = 0 := by
  simp [twsvdSol]

/-- When `A.rank ≤ k`, `twsvdSol D b k` recovers the minimum-`M`-norm least-squares solution
`weightedMinNormLS D b` (Section 5, line 656). -/
theorem twsvdSol_eq_weightedMinNormLS_of_rank_le {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {k : ℕ} (hk : A.rank ≤ k) :
    twsvdSol D b k = weightedMinNormLS D b := by
  rw [twsvdSol_def, weightedMinNormLS_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < D.s i
  · have hik : (i : ℕ) < k :=
      lt_of_lt_of_le ((hD.pos_singularValue_iff_lt_rank hM i).mp hi) hk
    simp [hi, hik]
  · simp [hi]

/-- Matrix `V_k ∈ ℝ^{n × k}` formed by the first `k` right weighted singular vectors of `D`
(for `hk : k ≤ min m n`). -/
def WeightedSVD.rightLeadingCols {m n : ℕ} (D : WeightedSVD m n) {k : ℕ}
    (hk : k ≤ min m n) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i (j : Fin k) ↦
    D.V i ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk (min_le_right m n))⟩

/-- Definitional expansion of `WeightedSVD.rightLeadingCols`. -/
theorem WeightedSVD.rightLeadingCols_def {m n : ℕ} (D : WeightedSVD m n) {k : ℕ}
    (hk : k ≤ min m n) :
    D.rightLeadingCols hk =
      Matrix.of fun i (j : Fin k) ↦
        D.V i ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk (min_le_right m n))⟩ := by rfl

@[simp] theorem WeightedSVD.rightLeadingCols_apply {m n : ℕ} (D : WeightedSVD m n) {k : ℕ}
    (hk : k ≤ min m n) (i : Fin n) (j : Fin k) :
    D.rightLeadingCols hk i j =
      D.V i ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk (min_le_right m n))⟩ := by rfl

/-- The leading `k` right weighted singular vectors form an `M`-orthonormal matrix `V_k`. -/
theorem isMOrthonormalCols_rightLeadingCols {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) {k : ℕ} (hk : k ≤ min m n) :
    IsMOrthonormalCols M (D.rightLeadingCols hk) := by
  have hVMV : D.Vᵀ * M * D.V = 1 :=
    (isMOrthogonal_iff M D.V).mp ((WeightedSVD.isWeightedSVD_iff D M A).mp hD).2.1
  rw [isMOrthonormalCols_iff]; ext j₁ j₂
  have hentry := congrFun
    (congrFun hVMV ⟨j₁.1, lt_of_lt_of_le j₁.2 (le_trans hk (min_le_right m n))⟩)
    ⟨j₂.1, lt_of_lt_of_le j₂.2 (le_trans hk (min_le_right m n))⟩
  have hval : (⟨j₁.1, lt_of_lt_of_le j₁.2 (le_trans hk (min_le_right m n))⟩ : Fin n) =
      ⟨j₂.1, lt_of_lt_of_le j₂.2 (le_trans hk (min_le_right m n))⟩ ↔ j₁ = j₂ := by
    simp [Fin.ext_iff]
  simpa [Matrix.mul_apply, Matrix.transpose_apply,
    WeightedSVD.rightLeadingCols_apply, Matrix.one_apply, hval] using hentry

/-- For `k ≤ A.rank`, the SPR basis formula `sprBasisSol A V_k b` coincides with `twsvdSol D b k`
(Section 5, lines 650–655). -/
theorem sprBasisSol_rightLeadingCols_eq_twsvdSol {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {k : ℕ} (hk : k ≤ A.rank) :
    sprBasisSol A (D.rightLeadingCols (le_trans hk (le_min
      (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)))) b =
      twsvdSol D b k := by
  have hr_le : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  have hk_min : k ≤ min m n := le_trans hk hr_le
  let Vk := D.rightLeadingCols hk_min
  let B : Matrix (Fin m) (Fin k) ℝ := A * Vk
  let idxM : Fin k → Fin (min m n) := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk_min⟩
  let yk : Fin k → ℝ := fun j ↦
    dotProduct (fun r ↦ D.U r ⟨j.1, lt_of_lt_of_le (idxM j).2 (min_le_left m n)⟩) b /
      D.s (idxM j)
  have hVk_yk : Vk *ᵥ yk = twsvdSol D b k := by
    rw [twsvdSol_def]
    have hsum_k : Vk *ᵥ yk =
        ∑ j : Fin k, yk j •
          (fun i ↦ D.V i ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk_min (min_le_right m n))⟩) := by
      ext i; simp only [Vk, Matrix.mulVec, dotProduct, WeightedSVD.rightLeadingCols_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum_k]
    let f : ℕ → (Fin n → ℝ) := fun idx ↦
      if h : idx < min m n then
        if idx < k ∧ 0 < D.s ⟨idx, h⟩ then
          (dotProduct (fun r ↦ D.U r ⟨idx, lt_of_lt_of_le h (min_le_left m n)⟩) b /
              D.s ⟨idx, h⟩) •
            (fun c ↦ D.V c ⟨idx, lt_of_lt_of_le h (min_le_right m n)⟩)
        else 0
      else 0
    have hL : (∑ j : Fin k, yk j •
        (fun i ↦ D.V i ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk_min (min_le_right m n))⟩)) =
        ∑ idx ∈ Finset.range k, f idx := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_min : j.1 < min m n := lt_of_lt_of_le j.2 hk_min
      have hj_pos : 0 < D.s ⟨j.1, hj_min⟩ :=
        (hD.pos_singularValue_iff_lt_rank hM ⟨j.1, hj_min⟩).mpr (lt_of_lt_of_le j.2 hk)
      dsimp [f, yk, idxM]
      simp only [hj_min, j.2, hj_pos, and_self, ↓reduceDIte, ↓reduceIte]
    have hR : (∑ i : Fin (min m n),
        if (i : ℕ) < k ∧ 0 < D.s i then
          (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
            (fun c ↦ D.V c ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        else 0) = ∑ idx ∈ Finset.range (min m n), f idx := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [f]; simp only [i.2, ↓reduceDIte]
    rw [hL, hR]
    refine Finset.sum_subset (Finset.range_mono hk_min) fun idx _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    dsimp [f]; split_ifs with h1 h2
    · exact absurd h2.1 (not_lt.mpr hnot)
    · rfl
    · rfl
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, _, _, _, _⟩
  have hB_col : ∀ j : Fin k, (fun r ↦ B r j) =
      D.s (idxM j) • (fun r ↦ D.U r ⟨j.1, lt_of_lt_of_le (idxM j).2 (min_le_left m n)⟩) := by
    intro j
    have hcol : (fun r ↦ B r j) =
        A *ᵥ (fun i ↦ D.V i ⟨j.1, lt_of_lt_of_le (idxM j).2 (min_le_right m n)⟩) := by
      ext r; simp [B, Vk, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]; exact hD.mulVec_col_V_of_lt_min hM (idxM j)
  have hBtB : Bᵀ * B = Matrix.diagonal fun j : Fin k ↦ D.s (idxM j) ^ 2 := by
    ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hentry := congrFun
      (congrFun hU ⟨j₁.1, lt_of_lt_of_le (idxM j₁).2 (min_le_left m n)⟩)
      ⟨j₂.1, lt_of_lt_of_le (idxM j₂).2 (min_le_left m n)⟩
    have hval : (⟨j₁.1, lt_of_lt_of_le (idxM j₁).2 (min_le_left m n)⟩ : Fin m) =
        ⟨j₂.1, lt_of_lt_of_le (idxM j₂).2 (min_le_left m n)⟩ ↔ j₁ = j₂ := by
      simp [Fin.ext_iff]
    have hu_dot : (∑ r : Fin m,
        D.U r ⟨j₁.1, lt_of_lt_of_le (idxM j₁).2 (min_le_left m n)⟩ *
          D.U r ⟨j₂.1, lt_of_lt_of_le (idxM j₂).2 (min_le_left m n)⟩) =
        if j₁ = j₂ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hval] using hentry
    have hsum : (∑ r : Fin m, B r j₁ * B r j₂) =
        D.s (idxM j₁) * D.s (idxM j₂) *
          ∑ r : Fin m, D.U r ⟨j₁.1, lt_of_lt_of_le (idxM j₁).2 (min_le_left m n)⟩ *
            D.U r ⟨j₂.1, lt_of_lt_of_le (idxM j₂).2 (min_le_left m n)⟩ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 := congrFun (hB_col j₁) r; have h2 := congrFun (hB_col j₂) r
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]; ring
    rw [hsum, hu_dot]; split_ifs with h
    · subst h; ring
    · ring
  have hyk_normal : (Bᵀ * B) *ᵥ yk = Bᵀ *ᵥ b := by
    rw [hBtB]; ext j
    rw [Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, yk]
    have hpos : 0 < D.s (idxM j) :=
      (hD.pos_singularValue_iff_lt_rank hM (idxM j)).mpr (lt_of_lt_of_le j.2 hk)
    have hrhs : (∑ r : Fin m, B r j * b r) =
        D.s (idxM j) * ∑ r : Fin m,
          D.U r ⟨j.1, lt_of_lt_of_le (idxM j).2 (min_le_left m n)⟩ * b r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 := congrFun (hB_col j) r; simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1]; ring
    rw [hrhs]
    have hsne : D.s (idxM j) ≠ 0 := ne_of_gt hpos
    field_simp [hsne]
  have hyk_ls : B.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 yk) := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hyk_normal
  have hyk_min : ∀ y : Fin k → ℝ,
      B.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 y) → y = yk := by
    intro y hy
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hy
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hy
    have hdiff : (Bᵀ * B) *ᵥ (y - yk) = 0 := by rw [Matrix.mulVec_sub, hy, hyk_normal, sub_self]
    rw [hBtB] at hdiff
    ext j
    have hj := congrFun hdiff j
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.zero_apply] at hj
    have hpos : 0 < D.s (idxM j) :=
      (hD.pos_singularValue_iff_lt_rank hM (idxM j)).mpr (lt_of_lt_of_le j.2 hk)
    have hsq_ne : D.s (idxM j) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpos)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hsq_ne)
  have hpinv_ls : B.IsLeastSquaresSol (WithLp.toLp 2 b)
      (WithLp.toLp 2 (B.pinv *ᵥ b)) :=
    Matrix.isLeastSquaresSol_pinv B (WithLp.toLp 2 b)
  change Vk *ᵥ (B.pinv *ᵥ b) = twsvdSol D b k
  rw [hyk_min (B.pinv *ᵥ b) hpinv_ls, hVk_yk]

/-- **Section 5 (TWSVD as SPR, lines 650–657)**: for `k ≤ A.rank`, `twsvdSol D b k`
solves the Subspace Projection Regularization problem on `span {v_1, ..., v_k}`. -/
theorem isSPRSol_wsvd_subspace_twsvdSol {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) {k : ℕ} (hk : k ≤ A.rank) :
    let hk_min : k ≤ min m n :=
      le_trans hk (le_min (by simpa using A.rank_le_card_height)
        (by simpa using A.rank_le_card_width))
    IsSPRSol A M b (colSubmodule (D.rightLeadingCols hk_min)) (twsvdSol D b k) := by
  intro hk_min
  rw [← sprBasisSol_rightLeadingCols_eq_twsvdSol hM hD b hk]
  exact isSPRSol_sprBasisSol A (isMOrthonormalCols_rightLeadingCols hD hk_min) b

/-! ### 4. Composite Simpson Quadrature & Fredholm Test Kernels (Section 6, lines 732–819) -/

/-- Integer Simpson weight pattern `{1, 4, 2, 4, ..., 2, 4, 1}` on `2 * l + 1` nodes
(Section 6, line 798). -/
def simpsonCoeff (l : ℕ) (j : Fin (2 * l + 1)) : ℝ :=
  if j.1 = 0 ∨ j.1 = 2 * l then 1 else if Odd j.1 then 4 else 2

/-- Definitional expansion of `simpsonCoeff`. -/
theorem simpsonCoeff_def (l : ℕ) (j : Fin (2 * l + 1)) :
    simpsonCoeff l j = if j.1 = 0 ∨ j.1 = 2 * l then 1 else if Odd j.1 then 4 else 2 := by
  rfl

@[simp] theorem simpsonCoeff_apply (l : ℕ) (j : Fin (2 * l + 1)) :
    simpsonCoeff l j = if j.1 = 0 ∨ j.1 = 2 * l then 1 else if Odd j.1 then 4 else 2 := by
  rfl

/-- Every entry of `simpsonCoeff l` is strictly positive. -/
theorem simpsonCoeff_pos (l : ℕ) (j : Fin (2 * l + 1)) : 0 < simpsonCoeff l j := by
  rw [simpsonCoeff_def]; split_ifs <;> norm_num

/-- For `1 ≤ l`, the Simpson weight coefficients on `2 * l + 1` nodes sum to `6 * l`. -/
theorem simpsonCoeff_sum {l : ℕ} (hl : 1 ≤ l) :
    (∑ j : Fin (2 * l + 1), simpsonCoeff l j) = 6 * (l : ℝ) := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_three]
    norm_num [simpsonCoeff_def]
  | succ k hk ih =>
    have hsplit : (∑ j : Fin (2 * (k + 1) + 1), simpsonCoeff (k + 1) j) =
        (∑ j : Fin (2 * k + 1), simpsonCoeff (k + 1) j.castSucc.castSucc) +
          simpsonCoeff (k + 1) (Fin.last (2 * k + 1)).castSucc +
          simpsonCoeff (k + 1) (Fin.last (2 * (k + 1))) := by
      calc (∑ j : Fin (2 * (k + 1) + 1), simpsonCoeff (k + 1) j)
          = (∑ j : Fin ((2 * k + 1) + 1), simpsonCoeff (k + 1) j.castSucc) +
              simpsonCoeff (k + 1) (Fin.last (2 * (k + 1))) := Fin.sum_univ_castSucc _
        _ = (∑ j : Fin (2 * k + 1), simpsonCoeff (k + 1) j.castSucc.castSucc) +
              simpsonCoeff (k + 1) (Fin.last (2 * k + 1)).castSucc +
              simpsonCoeff (k + 1) (Fin.last (2 * (k + 1))) := by
            rw [Fin.sum_univ_castSucc
              (fun j : Fin ((2 * k + 1) + 1) ↦ simpsonCoeff (k + 1) j.castSucc)]
    have hcast_sum : (∑ j : Fin (2 * k + 1), simpsonCoeff (k + 1) j.castSucc.castSucc) =
        (∑ j : Fin (2 * k + 1), simpsonCoeff k j) + 1 := by
      rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have heq_init : (∑ j : Fin (2 * k), simpsonCoeff (k + 1) j.castSucc.castSucc.castSucc) =
          ∑ j : Fin (2 * k), simpsonCoeff k j.castSucc := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < 2 * k := j.2
        simp only [simpsonCoeff_def, Fin.val_castSucc]
        have h1 : ((j : ℕ) = 0 ∨ (j : ℕ) = 2 * (k + 1)) ↔
            ((j : ℕ) = 0 ∨ (j : ℕ) = 2 * k) := by omega
        simp only [h1]
      have hc1 : simpsonCoeff k (Fin.last (2 * k)) = 1 := by
        rw [simpsonCoeff_def]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by simp [Fin.last])) h
      have hc2 : simpsonCoeff (k + 1) (Fin.last (2 * k)).castSucc.castSucc = 2 := by
        rw [simpsonCoeff_def]
        have hne0 : ¬ ((Fin.last (2 * k)).castSucc.castSucc.1 = 0 ∨
            (Fin.last (2 * k)).castSucc.castSucc.1 = 2 * (k + 1)) := by
          simp only [Fin.val_castSucc, Fin.val_last]; omega
        have hnot_odd : ¬ Odd (Fin.last (2 * k)).castSucc.castSucc.1 := by
          simp only [Fin.val_castSucc, Fin.val_last]
          exact Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_odd)]
      rw [heq_init, hc1, hc2]; ring
    have hodd : simpsonCoeff (k + 1) (Fin.last (2 * k + 1)).castSucc = 4 := by
      rw [simpsonCoeff_def]
      have hne0 : ¬ ((Fin.last (2 * k + 1)).castSucc.1 = 0 ∨
          (Fin.last (2 * k + 1)).castSucc.1 = 2 * (k + 1)) := by
        simp only [Fin.val_castSucc, Fin.val_last]; omega
      have hodd' : Odd (Fin.last (2 * k + 1)).castSucc.1 := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact ⟨k, rfl⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hodd' h)]
    have hend : simpsonCoeff (k + 1) (Fin.last (2 * (k + 1))) = 1 := by
      rw [simpsonCoeff_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by simp [Fin.last])) h
    rw [hsplit, hcast_sum, ih, hodd, hend, Nat.cast_succ]
    ring

/-- Composite Simpson quadrature weights on `[t₁, t₂]` with `2 * l` subintervals (`n = 2 * l + 1`
nodes, step `h = (t₂ - t₁) / (2 * l)`): `w_j = (h / 3) * simpsonCoeff l j`
(Section 6, lines 781–799). -/
noncomputable def simpsonWeights (l : ℕ) (t₁ t₂ : ℝ) (j : Fin (2 * l + 1)) : ℝ :=
  (((t₂ - t₁) / (2 * (l : ℝ))) / 3) * simpsonCoeff l j

/-- Definitional expansion of `simpsonWeights`. -/
theorem simpsonWeights_def (l : ℕ) (t₁ t₂ : ℝ) :
    simpsonWeights l t₁ t₂ =
      fun j : Fin (2 * l + 1) ↦ (((t₂ - t₁) / (2 * (l : ℝ))) / 3) * simpsonCoeff l j := by
  rfl

@[simp] theorem simpsonWeights_apply (l : ℕ) (t₁ t₂ : ℝ) (j : Fin (2 * l + 1)) :
    simpsonWeights l t₁ t₂ j = (((t₂ - t₁) / (2 * (l : ℝ))) / 3) * simpsonCoeff l j := by
  rfl

/-- For `0 < l` and `t₁ < t₂`, every composite Simpson quadrature weight is strictly positive. -/
theorem simpsonWeights_pos {l : ℕ} (hl : 0 < l) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (j : Fin (2 * l + 1)) : 0 < simpsonWeights l t₁ t₂ j := by
  rw [simpsonWeights_apply]
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hh : 0 < ((t₂ - t₁) / (2 * (l : ℝ))) / 3 := by positivity
  exact mul_pos hh (simpsonCoeff_pos l j)

/-- For `0 < l`, the composite Simpson quadrature weights on `[t₁, t₂]` sum to `t₂ - t₁`
(exactness on constants). -/
theorem simpsonWeights_sum {l : ℕ} (hl : 0 < l) (t₁ t₂ : ℝ) :
    (∑ j : Fin (2 * l + 1), simpsonWeights l t₁ t₂ j) = t₂ - t₁ := by
  simp only [simpsonWeights_apply, ← Finset.mul_sum]
  rw [simpsonCoeff_sum hl]
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl)
  field_simp [hl']
  ring

/-- The diagonal composite Simpson weight matrix `M = diag(w_1, ..., w_n)`
(Section 6, line 817). -/
noncomputable def simpsonWeightMatrix (l : ℕ) (t₁ t₂ : ℝ) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℝ :=
  Matrix.diagonal (simpsonWeights l t₁ t₂)

/-- Definitional expansion of `simpsonWeightMatrix`. -/
theorem simpsonWeightMatrix_def (l : ℕ) (t₁ t₂ : ℝ) :
    simpsonWeightMatrix l t₁ t₂ = Matrix.diagonal (simpsonWeights l t₁ t₂) := by
  rfl

@[simp] theorem simpsonWeightMatrix_apply (l : ℕ) (t₁ t₂ : ℝ) (i j : Fin (2 * l + 1)) :
    simpsonWeightMatrix l t₁ t₂ i j = if i = j then simpsonWeights l t₁ t₂ i else 0 := by
  simp [simpsonWeightMatrix_def, Matrix.diagonal_apply]

/-- For `0 < l` and `t₁ < t₂`, the composite Simpson weight matrix is symmetric positive definite
(Section 6, line 817). -/
theorem simpsonWeightMatrix_posDef {l : ℕ} (hl : 0 < l) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (simpsonWeightMatrix l t₁ t₂).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (simpsonWeights_pos hl ht)

/-- Uniform grid points `p_i = a + i * (b - a) / (n - 1)` on `[a, b]`
(Section 6, lines 781 & 800). -/
noncomputable def uniformGrid (n : ℕ) (a b : ℝ) (i : Fin n) : ℝ :=
  a + (i : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ))

/-- Definitional expansion of `uniformGrid`. -/
theorem uniformGrid_def (n : ℕ) (a b : ℝ) :
    uniformGrid n a b = fun i : Fin n ↦ a + (i : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ)) := by
  rfl

@[simp] theorem uniformGrid_apply (n : ℕ) (a b : ℝ) (i : Fin n) :
    uniformGrid n a b i = a + (i : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ)) := by
  rfl

/-- The initial uniform grid node equals the left endpoint `a`. -/
theorem uniformGrid_zero {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    uniformGrid n a b ⟨0, hn⟩ = a := by
  simp [uniformGrid_apply]

/-- For `2 ≤ n`, the final uniform grid node equals the right endpoint `b`. -/
theorem uniformGrid_last {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) :
    uniformGrid n a b ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = b := by
  rw [uniformGrid_apply]
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]
  ring

/-- For `a ≤ b`, `uniformGrid n a b` is monotone increasing. -/
theorem uniformGrid_monotone (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    Monotone (uniformGrid n a b) := by
  intro i j hij
  simp only [uniformGrid_apply]
  have hstep : 0 ≤ (b - a) / ((n - 1 : ℕ) : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  gcongr

/-- For `2 ≤ n` and `a ≤ b`, every uniform grid node lies in `[a, b]`. -/
theorem uniformGrid_mem_Icc {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hab : a ≤ b) (i : Fin n) :
    uniformGrid n a b i ∈ Set.Icc a b := by
  have h0 : (⟨0, by omega⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.zero_le i.1)
  have hlast : i ≤ ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2)
  refine ⟨?_, ?_⟩
  · have hle := uniformGrid_monotone n hab h0
    rwa [uniformGrid_zero (by omega : 0 < n) a b] at hle
  · have hle := uniformGrid_monotone n hab hlast
    rwa [uniformGrid_last hn a b] at hle

/-- Quadrature discretization matrix `A_{i,j} = K(s_i, p_j) w_j` of a Fredholm integral operator
of the first kind (Section 6, Eq. (6.2), line 805). -/
def fredholmQuadMatrix {m n : ℕ} (K : ℝ → ℝ → ℝ) (s : Fin m → ℝ) (p w : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ K (s i) (p j) * w j

/-- Definitional expansion of `fredholmQuadMatrix`. -/
theorem fredholmQuadMatrix_def {m n : ℕ} (K : ℝ → ℝ → ℝ) (s : Fin m → ℝ) (p w : Fin n → ℝ) :
    fredholmQuadMatrix K s p w = Matrix.of fun i j ↦ K (s i) (p j) * w j := by
  rfl

@[simp] theorem fredholmQuadMatrix_apply {m n : ℕ} (K : ℝ → ℝ → ℝ) (s : Fin m → ℝ)
    (p w : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    fredholmQuadMatrix K s p w i j = K (s i) (p j) * w j := by
  rfl

/-- Matrix-vector product `(A f)_i = ∑_j w_j K(s_i, p_j) f_j` for `fredholmQuadMatrix`
(Eq. (1.4), line 794). -/
theorem fredholmQuadMatrix_mulVec_apply {m n : ℕ} (K : ℝ → ℝ → ℝ) (s : Fin m → ℝ)
    (p w f : Fin n → ℝ) (i : Fin m) :
    (fredholmQuadMatrix K s p w *ᵥ f) i = ∑ j : Fin n, w j * K (s i) (p j) * f j := by
  simp only [Matrix.mulVec, dotProduct, fredholmQuadMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Example 1 (`shaw`) kernel**:
`K(s, t) = (cos s + cos t)² sinc(π (sin s + sin t))²`, extending `sin u / u` continuously by `1`
at `u = 0` (`s + t = 0`, etc.) (Section 6, lines 738–739). -/
noncomputable def shawKernel (s t : ℝ) : ℝ :=
  (Real.cos s + Real.cos t) ^ 2 *
    Real.sinc (Real.pi * (Real.sin s + Real.sin t)) ^ 2

/-- Definitional expansion of `shawKernel`. -/
theorem shawKernel_def (s t : ℝ) :
    shawKernel s t =
      (Real.cos s + Real.cos t) ^ 2 *
        Real.sinc (Real.pi * (Real.sin s + Real.sin t)) ^ 2 := by
  rfl

@[simp] theorem shawKernel_apply (s t : ℝ) :
    shawKernel s t =
      (Real.cos s + Real.cos t) ^ 2 *
        Real.sinc (Real.pi * (Real.sin s + Real.sin t)) ^ 2 := by
  rfl

/-- Nonnegativity of `shawKernel`. -/
theorem shawKernel_nonneg (s t : ℝ) : 0 ≤ shawKernel s t :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Symmetry of `shawKernel`. -/
theorem shawKernel_symm (s t : ℝ) : shawKernel s t = shawKernel t s := by
  simp only [shawKernel_apply, add_comm]

/-- Continuous extension along the anti-diagonal `t = -s`: `shawKernel s (-s) = 4 cos² s`. -/
theorem shawKernel_neg_self (s : ℝ) : shawKernel s (-s) = 4 * Real.cos s ^ 2 := by
  simp only [shawKernel_apply, Real.cos_neg, Real.sin_neg, add_neg_cancel, mul_zero,
    Real.sinc_zero, one_pow, mul_one]
  ring

/-- Non-degenerate value at the midpoint `(0, 0)` of `[-π/2, π/2]²`: `shawKernel 0 0 = 4`. -/
theorem shawKernel_zero_zero : shawKernel 0 0 = 4 := by
  simpa using shawKernel_neg_self 0

/-- **Example 1 (`shaw`) exact solution** `f(t) = 2 exp(-6(t - 0.8)²) + exp(-2(t + 0.5)²)`
(Section 6, line 740). -/
noncomputable def shawSol (t : ℝ) : ℝ :=
  2 * Real.exp (-6 * (t - 0.8) ^ 2) + Real.exp (-2 * (t + 0.5) ^ 2)

/-- Definitional expansion of `shawSol`. -/
theorem shawSol_def (t : ℝ) :
    shawSol t = 2 * Real.exp (-6 * (t - 0.8) ^ 2) + Real.exp (-2 * (t + 0.5) ^ 2) := by
  rfl

@[simp] theorem shawSol_apply (t : ℝ) :
    shawSol t = 2 * Real.exp (-6 * (t - 0.8) ^ 2) + Real.exp (-2 * (t + 0.5) ^ 2) := by
  rfl

/-- Strict positivity of `shawSol`. -/
theorem shawSol_pos (t : ℝ) : 0 < shawSol t := by
  rw [shawSol_apply]; positivity

/-- **Example 2 (Phillips)** profile function `φ(x) = 1 + cos(π x / 3)` for `|x| < 3` and `0`
otherwise (Section 6, lines 747–751). -/
noncomputable def phillipsPhi (x : ℝ) : ℝ :=
  if |x| < 3 then 1 + Real.cos (Real.pi * x / 3) else 0

/-- Definitional expansion of `phillipsPhi`. -/
theorem phillipsPhi_def (x : ℝ) :
    phillipsPhi x = if |x| < 3 then 1 + Real.cos (Real.pi * x / 3) else 0 := by
  rfl

@[simp] theorem phillipsPhi_apply (x : ℝ) :
    phillipsPhi x = if |x| < 3 then 1 + Real.cos (Real.pi * x / 3) else 0 := by
  rfl

/-- Nonnegativity of `phillipsPhi`. -/
theorem phillipsPhi_nonneg (x : ℝ) : 0 ≤ phillipsPhi x := by
  rw [phillipsPhi_apply]; split_ifs
  · linarith [Real.neg_one_le_cos (Real.pi * x / 3)]
  · exact le_rfl

/-- Evenness of `phillipsPhi`. -/
theorem phillipsPhi_even (x : ℝ) : phillipsPhi (-x) = phillipsPhi x := by
  simp only [phillipsPhi_apply, abs_neg, mul_neg, neg_div, Real.cos_neg]

/-- **Example 2 (Phillips) kernel** `K(s, t) = φ(s - t)` (Section 6, line 755). -/
noncomputable def phillipsKernel (s t : ℝ) : ℝ :=
  phillipsPhi (s - t)

/-- Definitional expansion of `phillipsKernel`. -/
theorem phillipsKernel_def (s t : ℝ) : phillipsKernel s t = phillipsPhi (s - t) := by
  rfl

@[simp] theorem phillipsKernel_apply (s t : ℝ) : phillipsKernel s t = phillipsPhi (s - t) := by
  rfl

/-- Nonnegativity of `phillipsKernel`. -/
theorem phillipsKernel_nonneg (s t : ℝ) : 0 ≤ phillipsKernel s t :=
  phillipsPhi_nonneg (s - t)

/-- Symmetry of `phillipsKernel`. -/
theorem phillipsKernel_symm (s t : ℝ) : phillipsKernel s t = phillipsKernel t s := by
  rw [phillipsKernel_apply, phillipsKernel_apply, ← neg_sub t s, phillipsPhi_even]

/-- **Example 2 (Phillips) exact solution** `f(t) = φ(t)` (Section 6, line 756). -/
noncomputable def phillipsSol (t : ℝ) : ℝ :=
  phillipsPhi t

/-- Definitional expansion of `phillipsSol`. -/
theorem phillipsSol_def (t : ℝ) : phillipsSol t = phillipsPhi t := by
  rfl

@[simp] theorem phillipsSol_apply (t : ℝ) : phillipsSol t = phillipsPhi t := by
  rfl

/-- **Example 3 kernel** `K(s, t) = exp(s * t)` on `[0, 1]²` (Section 6, line 764). -/
noncomputable def expProdKernel (s t : ℝ) : ℝ :=
  Real.exp (s * t)

/-- Definitional expansion of `expProdKernel`. -/
theorem expProdKernel_def (s t : ℝ) : expProdKernel s t = Real.exp (s * t) := by
  rfl

@[simp] theorem expProdKernel_apply (s t : ℝ) : expProdKernel s t = Real.exp (s * t) := by
  rfl

/-- Strict positivity of `expProdKernel`. -/
theorem expProdKernel_pos (s t : ℝ) : 0 < expProdKernel s t :=
  Real.exp_pos (s * t)

/-- Nonnegativity of `expProdKernel`. -/
theorem expProdKernel_nonneg (s t : ℝ) : 0 ≤ expProdKernel s t :=
  Real.exp_nonneg (s * t)

/-- Symmetry of `expProdKernel`. -/
theorem expProdKernel_symm (s t : ℝ) : expProdKernel s t = expProdKernel t s := by
  simp only [expProdKernel_apply, mul_comm]

/-- **Example 3 exact solution** `f(t) = exp(t) * cos(t)` on `[0, 1]` (Section 6, line 765). -/
noncomputable def expProdSol (t : ℝ) : ℝ :=
  Real.exp t * Real.cos t

/-- Definitional expansion of `expProdSol`. -/
theorem expProdSol_def (t : ℝ) : expProdSol t = Real.exp t * Real.cos t := by
  rfl

@[simp] theorem expProdSol_apply (t : ℝ) : expProdSol t = Real.exp t * Real.cos t := by
  rfl

/-- **Example 4 Green's function kernel** `K(s, t) = s (1 - t)` for `s < t` and `t (1 - s)` for
`s ≥ t` on `[0, 1]²` (Section 6, lines 772–776). -/
noncomputable def greenKernel (s t : ℝ) : ℝ :=
  if s < t then s * (1 - t) else t * (1 - s)

/-- Definitional expansion of `greenKernel`. -/
theorem greenKernel_def (s t : ℝ) :
    greenKernel s t = if s < t then s * (1 - t) else t * (1 - s) := by
  rfl

@[simp] theorem greenKernel_apply (s t : ℝ) :
    greenKernel s t = if s < t then s * (1 - t) else t * (1 - s) := by
  rfl

/-- Symmetry of `greenKernel`. -/
theorem greenKernel_symm (s t : ℝ) : greenKernel s t = greenKernel t s := by
  rw [greenKernel_apply, greenKernel_apply]
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · simp [hlt, not_lt.mpr (le_of_lt hlt)]
  · simp
  · simp [hgt, not_lt.mpr (le_of_lt hgt)]

/-- Nonnegativity of `greenKernel` on `[0, 1] × [0, 1]`. -/
theorem greenKernel_nonneg {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ greenKernel s t := by
  rw [greenKernel_apply]; split_ifs
  · exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)
  · exact mul_nonneg ht.1 (sub_nonneg.mpr hs.2)

/-- **Example 4 exact solution** `f(t) = t - 2 t² + t³` on `[0, 1]` (Section 6, line 777). -/
def greenSol (t : ℝ) : ℝ :=
  t - 2 * t ^ 2 + t ^ 3

/-- Definitional expansion of `greenSol`. -/
theorem greenSol_def (t : ℝ) : greenSol t = t - 2 * t ^ 2 + t ^ 3 := by
  rfl

@[simp] theorem greenSol_apply (t : ℝ) : greenSol t = t - 2 * t ^ 2 + t ^ 3 := by
  rfl

/-- Left boundary vanishing `greenSol 0 = 0`. -/
theorem greenSol_zero : greenSol 0 = 0 := by simp [greenSol_apply]

/-- Right boundary vanishing `greenSol 1 = 0`. -/
theorem greenSol_one : greenSol 1 = 0 := by norm_num [greenSol_apply]

end

end Papers.arxiv_2312_10403
