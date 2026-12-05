module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Striegel, Göran Kauermann, Jonas
   Biehler, "Weighted high dimensional data reduction of finite Element Features -- An
   Application on High Pressure of an Abdominal Aortic Aneurysm", arXiv:2305.03732,
   https://arxiv.org/abs/2305.03732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_03732.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Sequential Orthogonal Deflation and Four-Way Tensor Contraction

Formalization of Section 4.1.2 (sequential orthogonal basis deflation from $p$ to $p + 1$) of
`paper_arxiv.tex` and the quartic sphere / 4-way mode-product reformulation of
`reformulation_tensor_decomposition.tex` (`arXiv:2305.03732v1`) using canonical
`Matrix.IsOrthonormalCols` and `Matrix.multilinearContract`.

## Main declarations

- `Papers.arxiv_2305_03732.rankOneProj_mul_proj_eq_zero`,
  `Papers.arxiv_2305_03732.appendBasisCol_mul_transpose`,
  `Papers.arxiv_2305_03732.appendBasisCol_isOrthonormalCols`: orthogonal column augmentation
  preserving `Matrix.IsOrthonormalCols` and decomposing `(B ∣ b)(B ∣ b)ᵀ = B Bᵀ + b bᵀ`.
- `Papers.arxiv_2305_03732.deflatedCov_isSymm`,
  `Papers.arxiv_2305_03732.deflatedCov_posSemidef`,
  `Papers.arxiv_2305_03732.stepResidualCov_eq_residualCov_deflatedCov`,
  `Papers.arxiv_2305_03732.deflatedCov_appendBasisCol`,
  `Papers.arxiv_2305_03732.step_residual_vector_eq`: invariance of symmetry and positive
  semidefiniteness under deflation, equivalence of step-`p` residual covariance with rank-1
  deflation of `S_p`, and vector-level residual projection reduction.
- `Papers.arxiv_2305_03732.weightedRiskObj_eq_trace_add_weightedQuarticForm`,
  `Papers.arxiv_2305_03732.multilinearContract_weightedRiskTensor_eq`,
  `Papers.arxiv_2305_03732.multilinearContract_weightedRiskTensor_eq_eight_mul_sub`,
  `Papers.arxiv_2305_03732.weightedRiskTensor_finTwo_not_superdiagonal_under_orthonormal`:
  quartic sphere form, 4-mode contraction identity `T ×₁ bᵀ ×₂ bᵀ ×₃ bᵀ ×₄ bᵀ = 8 Q(b, b, b, b)`,
  and non-superdiagonality of the 4-way core tensor in dimension 2 under orthonormal bases.
-/

public section

namespace Papers.arxiv_2305_03732

open Finset Matrix

/-! ### 1. Sequential Orthogonal Deflation (`paper_arxiv.tex`, Section 4.1.2) -/

/-- When `b` is orthogonal to every column of `B` (`Bᵀ *ᵥ b = 0`), the rank-1 projection
`b bᵀ` annihilates `B Bᵀ` on both sides: `b bᵀ * (B Bᵀ) = 0` and `(B Bᵀ) * b bᵀ = 0`. -/
theorem rankOneProj_mul_proj_eq_zero {V P : Type*} [Fintype V] [Fintype P]
    {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0) :
    rankOneProj b * (B * Bᵀ) = 0 ∧ (B * Bᵀ) * rankOneProj b = 0 := by
  have hcol : ∀ g : P, (∑ k : V, B k g * b k) = 0 := by
    intro g
    have hg := congrFun horth g
    simpa [Matrix.mulVec, dotProduct] using hg
  constructor
  · ext i j
    simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.transpose_apply, Matrix.zero_apply]
    calc ∑ k : V, b i * b k * ∑ g : P, B k g * B j g
      _ = ∑ k : V, ∑ g : P, b i * b k * (B k g * B j g) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ g : P, b i * (B j g * ∑ k : V, B k g * b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by simp [hcol]
  · ext i j
    simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.transpose_apply, Matrix.zero_apply]
    calc ∑ k : V, (∑ g : P, B i g * B k g) * (b k * b j)
      _ = ∑ k : V, ∑ g : P, B i g * B k g * (b k * b j) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
      _ = ∑ g : P, b j * (B i g * ∑ k : V, B k g * b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by simp [hcol]

/-- Appending column `b` to `B` decomposes the outer product `(B ∣ b)(B ∣ b)ᵀ = B Bᵀ + b bᵀ`. -/
theorem appendBasisCol_mul_transpose {V P : Type*} [Fintype P]
    (B : Matrix V P ℝ) (b : V → ℝ) :
    appendBasisCol B b * (appendBasisCol B b)ᵀ = B * Bᵀ + rankOneProj b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, rankOneProj_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, appendBasisCol_inl]
  rw [show (default : Unit) = () from rfl, appendBasisCol_inr, appendBasisCol_inr]

/-- Appending a unit vector `b` orthogonal to every column of `B` preserves
`Matrix.IsOrthonormalCols`. -/
theorem appendBasisCol_isOrthonormalCols {V P : Type*} [Fintype V] [DecidableEq P]
    {B : Matrix V P ℝ} (hB : B.IsOrthonormalCols) {b : V → ℝ} (hb : b ⬝ᵥ b = 1)
    (horth : Bᵀ *ᵥ b = 0) :
    (appendBasisCol B b).IsOrthonormalCols := by
  have hBB : Bᵀ * B = 1 := Matrix.isOrthonormalCols_iff.mp hB
  rw [Matrix.isOrthonormalCols_iff]
  ext x y
  rcases x with g₁ | u <;> rcases y with g₂ | v
  · have hg := congrFun (congrFun hBB g₁) g₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using hg
  · obtain rfl : v = () := rfl
    have hg := congrFun horth g₁
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using hg
  · obtain rfl : u = () := rfl
    have hg := congrFun horth g₂
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, mul_comm] using hg
  · obtain rfl : u = () := rfl
    obtain rfl : v = () := rfl
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hb

/-- If `S` is symmetric, then the deflated covariance matrix `deflatedCov S B` is symmetric. -/
theorem deflatedCov_isSymm {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    {S : Matrix V V ℝ} (hS : S.IsSymm) (B : Matrix V P ℝ) :
    (deflatedCov S B).IsSymm := by
  rw [deflatedCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

/-- If `S` is positive semidefinite, then `deflatedCov S B` is positive semidefinite. -/
theorem deflatedCov_posSemidef {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (B : Matrix V P ℝ) :
    (deflatedCov S B).PosSemidef := by
  have hP : (1 - B * Bᵀ : Matrix V V ℝ)ᴴ = 1 - B * Bᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have h := hS.mul_mul_conjTranspose_same (1 - B * Bᵀ)
  rwa [hP, ← deflatedCov_def] at h

/-- Step-`p` residual covariance equals the rank-1 residual covariance of `deflatedCov S B`. -/
theorem stepResidualCov_eq_residualCov_deflatedCov {V P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] (S : Matrix V V ℝ) (B : Matrix V P ℝ) (b : V → ℝ) :
    stepResidualCov S B b = residualCov (deflatedCov S B) b := by
  simp only [stepResidualCov_def, residualCov_def, deflatedCov_def, Matrix.mul_assoc]

/-- Under orthogonality `Bᵀ *ᵥ b = 0`, `(I - b bᵀ)(I - B Bᵀ) = I - (B Bᵀ + b bᵀ)`. -/
theorem one_sub_rankOneProj_mul_one_sub_proj_eq {V P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0) :
    (1 - rankOneProj b) * (1 - B * Bᵀ) = 1 - (B * Bᵀ + rankOneProj b) := by
  have h0 := (rankOneProj_mul_proj_eq_zero horth).1
  calc (1 - rankOneProj b) * (1 - B * Bᵀ)
    _ = 1 - B * Bᵀ - rankOneProj b + rankOneProj b * (B * Bᵀ) := by noncomm_ring
    _ = 1 - (B * Bᵀ + rankOneProj b) := by
      rw [h0, add_zero]
      abel

private lemma one_sub_proj_mul_one_sub_rankOneProj_eq {V P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0) :
    (1 - B * Bᵀ) * (1 - rankOneProj b) = 1 - (B * Bᵀ + rankOneProj b) := by
  have h0 := (rankOneProj_mul_proj_eq_zero horth).2
  calc (1 - B * Bᵀ) * (1 - rankOneProj b)
    _ = 1 - rankOneProj b - B * Bᵀ + (B * Bᵀ) * rankOneProj b := by noncomm_ring
    _ = 1 - (B * Bᵀ + rankOneProj b) := by
      rw [h0, add_zero]
      abel

/-- Sequential deflation update: deflating by `appendBasisCol B b` when `Bᵀ *ᵥ b = 0` coincides
with `stepResidualCov S B b`. -/
theorem deflatedCov_appendBasisCol {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (S : Matrix V V ℝ) {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0) :
    deflatedCov S (appendBasisCol B b) = stepResidualCov S B b := by
  rw [deflatedCov_def, stepResidualCov_def, appendBasisCol_mul_transpose,
    Matrix.mul_assoc (((1 - rankOneProj b) * (1 - B * Bᵀ)) * S),
    one_sub_rankOneProj_mul_one_sub_proj_eq horth,
    one_sub_proj_mul_one_sub_rankOneProj_eq horth]

/-- Residual vector identity for sequential deflation: when `Bᵀ *ᵥ b = 0`, subtracting the
rank-1 projection of the remainder `y - orthProject B y` onto `b` equals subtracting
`rankOneProj b *ᵥ y`. -/
theorem step_residual_vector_eq {V P : Type*} [Fintype V] [Fintype P]
    {B : Matrix V P ℝ} {b : V → ℝ} (horth : Bᵀ *ᵥ b = 0) (y : V → ℝ) :
    (y - orthProject B y) - rankOneProj b *ᵥ (y - orthProject B y) =
      y - orthProject B y - rankOneProj b *ᵥ y := by
  have hBB : orthProject B y = (B * Bᵀ) *ᵥ y := by
    rw [orthProject_def, Matrix.mulVec_mulVec]
  have hproj : rankOneProj b *ᵥ orthProject B y = 0 := by
    rw [hBB, Matrix.mulVec_mulVec, (rankOneProj_mul_proj_eq_zero horth).1, Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub, hproj, sub_zero]

/-! ### 2. Quartic Sphere Form and 4-Way Tensor Contraction -/

/-- On the unit sphere `b ⬝ᵥ b = 1`,
`R(b) = tr(diagonal w * S) + weightedQuarticForm w S b b b b`. -/
theorem weightedRiskObj_eq_trace_add_weightedQuarticForm {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (S : Matrix V V ℝ) {b : V → ℝ} (hb : b ⬝ᵥ b = 1) :
    weightedRiskObj w S b =
      (Matrix.diagonal w * S).trace + weightedQuarticForm w S b b b b := by
  rw [weightedRiskObj_def, weightedQuarticForm_def, hb]
  ring

private def finFourFunEquiv (V : Type*) : (Fin 4 → V) ≃ (V × V) × (V × V) where
  toFun θ := ((θ 0, θ 1), (θ 2, θ 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv θ := by
    ext k
    fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl

private lemma finFourFunEquiv_apply {V : Type*} (θ : Fin 4 → V) :
    finFourFunEquiv V θ = ((θ 0, θ 1), (θ 2, θ 3)) :=
  rfl

private lemma quadForm_eq_sum {V : Type*} [Fintype V] (b : V → ℝ) (A : Matrix V V ℝ) :
    b ⬝ᵥ (A *ᵥ b) = ∑ p : V × V, b p.1 * b p.2 * A p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_finFour_two_vecs {V : Type*} [Fintype V]
    (u v : V → ℝ) (A B : Matrix V V ℝ) :
    (∑ θ : Fin 4 → V,
      (u (θ 0) * u (θ 1) * v (θ 2) * v (θ 3)) * (A (θ 0) (θ 1) * B (θ 2) (θ 3))) =
      (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (B *ᵥ v)) := by
  have h1 : (∑ θ : Fin 4 → V,
      (u (θ 0) * u (θ 1) * v (θ 2) * v (θ 3)) * (A (θ 0) (θ 1) * B (θ 2) (θ 3))) =
      ∑ p : (V × V) × (V × V),
        (u p.1.1 * u p.1.2 * A p.1.1 p.1.2) * (v p.2.1 * v p.2.2 * B p.2.1 p.2.2) := by
    refine Fintype.sum_equiv (finFourFunEquiv V) _ _ fun θ ↦ ?_
    rw [finFourFunEquiv_apply]
    ring
  rw [h1, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, quadForm_eq_sum, quadForm_eq_sum]

private lemma sum_finFour_mul_matrix {V : Type*} [Fintype V]
    (b : V → ℝ) (A B : Matrix V V ℝ) :
    (∑ θ : Fin 4 → V, (∏ k : Fin 4, b (θ k)) * (A (θ 0) (θ 1) * B (θ 2) (θ 3))) =
      (b ⬝ᵥ (A *ᵥ b)) * (b ⬝ᵥ (B *ᵥ b)) := by
  simpa [Fin.prod_univ_four, mul_assoc] using sum_finFour_two_vecs b b A B

/-- Contracting all four modes of `weightedRiskTensor w S` with row vector `b` yields
`8 * weightedQuarticForm w S b b b b` for every symmetric `S`. -/
theorem multilinearContract_weightedRiskTensor_eq {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) (b : V → ℝ) :
    Matrix.multilinearContract (fun _ : Fin 4 ↦ Matrix.of fun (_ : Unit) j ↦ b j)
      (weightedRiskTensor w S) (fun _ ↦ ()) = 8 * weightedQuarticForm w S b b b b := by
  set W : Matrix V V ℝ := Matrix.diagonal w
  set M : Matrix V V ℝ := W * S + S * W
  have hprod : ∀ θ : Fin 4 → V,
      (∏ k : Fin 4, (Matrix.of fun (_ : Unit) j ↦ b j) () (θ k)) = ∏ k : Fin 4, b (θ k) :=
    fun _ ↦ rfl
  have hsplit : ∀ θ : Fin 4 → V,
      (∏ k : Fin 4, b (θ k)) * weightedRiskTensor w S θ =
        -4 * ((∏ k : Fin 4, b (θ k)) * ((1 : Matrix V V ℝ) (θ 0) (θ 1) * M (θ 2) (θ 3))) -
        4 * ((∏ k : Fin 4, b (θ k)) * (M (θ 0) (θ 1) * (1 : Matrix V V ℝ) (θ 2) (θ 3))) +
        4 * ((∏ k : Fin 4, b (θ k)) * (W (θ 0) (θ 1) * S (θ 2) (θ 3))) +
        4 * ((∏ k : Fin 4, b (θ k)) * (S (θ 0) (θ 1) * W (θ 2) (θ 3))) := by
    intro θ
    rw [weightedRiskTensor_def]
    dsimp only [W, M]
    ring
  rw [Matrix.multilinearContract_apply]
  simp_rw [hprod, hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_finFour_mul_matrix, Matrix.one_mulVec]
  have hSW : b ⬝ᵥ ((S * W) *ᵥ b) = b ⬝ᵥ ((W * S) *ᵥ b) := by
    have hW : W.IsSymm := Matrix.isSymm_diagonal w
    have htr : (W * S)ᵀ = S * W := by rw [Matrix.transpose_mul, hW.eq, hS.eq]
    rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hM : b ⬝ᵥ (M *ᵥ b) = 2 * (b ⬝ᵥ ((W * S) *ᵥ b)) := by
    simp only [M, Matrix.add_mulVec, dotProduct_add, hSW]
    ring
  rw [hM, weightedQuarticForm_def]
  dsimp only [W]
  ring

/-- On the unit sphere `b ⬝ᵥ b = 1`, the 4-mode contraction of `weightedRiskTensor w S` with `b`
equals `8 * (weightedRiskObj w S b - (Matrix.diagonal w * S).trace)`. -/
theorem multilinearContract_weightedRiskTensor_eq_eight_mul_sub {V : Type*} [Fintype V]
    [DecidableEq V] (w : V → ℝ) {S : Matrix V V ℝ} (hS : S.IsSymm) {b : V → ℝ}
    (hb : b ⬝ᵥ b = 1) :
    Matrix.multilinearContract (fun _ : Fin 4 ↦ Matrix.of fun (_ : Unit) j ↦ b j)
      (weightedRiskTensor w S) (fun _ ↦ ()) =
      8 * (weightedRiskObj w S b - (Matrix.diagonal w * S).trace) := by
  rw [multilinearContract_weightedRiskTensor_eq w hS b,
    weightedRiskObj_eq_trace_add_weightedQuarticForm w S hb]
  ring

/-- In dimension 2 with probability-normalized uniform weights `w = (1/2, 1/2)` and identity
covariance `S = 1`, contracting `weightedRiskTensor w S` along all four modes with any orthonormal
matrix `Uᵀ` produces the off-superdiagonal entry `-4 ≠ 0` at index `![0, 0, 1, 1]`. -/
theorem weightedRiskTensor_finTwo_not_superdiagonal_under_orthonormal
    (U : Matrix (Fin 2) (Fin 2) ℝ) (hU : U.IsOrthonormalCols) :
    Matrix.multilinearContract (fun _ : Fin 4 ↦ Uᵀ)
      (weightedRiskTensor (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ![0, 0, 1, 1] = -4 := by
  have hUU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hdiag : Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hterm : ∀ θ : Fin 4 → Fin 2,
      (∏ k : Fin 4, Uᵀ ((![0, 0, 1, 1] : Fin 4 → Fin 2) k) (θ k)) *
        weightedRiskTensor (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) θ =
        -4 * ((Uᵀ 0 (θ 0) * Uᵀ 0 (θ 1) * Uᵀ 1 (θ 2) * Uᵀ 1 (θ 3)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) (θ 0) (θ 1) *
            (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ 2) (θ 3))) := by
    intro θ
    rw [Fin.prod_univ_four, weightedRiskTensor_def, hdiag]
    simp only [Matrix.mul_smul, Matrix.mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : (![0, 0, 1, 1] : Fin 4 → Fin 2) 0 = 0 := rfl
    have h1 : (![0, 0, 1, 1] : Fin 4 → Fin 2) 1 = 0 := rfl
    have h2 : (![0, 0, 1, 1] : Fin 4 → Fin 2) 2 = 1 := rfl
    have h3 : (![0, 0, 1, 1] : Fin 4 → Fin 2) 3 = 1 := rfl
    rw [h0, h1, h2, h3]
    ring
  rw [Matrix.multilinearContract_apply]
  simp_rw [hterm, ← Finset.mul_sum,
    sum_finFour_two_vecs (Uᵀ 0) (Uᵀ 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1, Matrix.one_mulVec]
  have hdot : ∀ r : Fin 2, Uᵀ r ⬝ᵥ Uᵀ r = 1 := by
    intro r
    have hentry := congrFun (congrFun hUU r) r
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hentry
  rw [hdot 0, hdot 1]
  ring

/-- Consequently, under all standing hypotheses (`0 ≤ w`, `∑ j, w j = 1`, `S.PosDef`),
`weightedRiskTensor w S` does not admit a superdiagonal orthogonal decomposition
`Λ ×₁ U ×₂ U ×₃ U ×₄ U` in general. -/
theorem weightedRiskTensor_finTwo_not_exists_superdiagonal_mlsvd :
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ j : Fin 2, 0 ≤ w j) ∧ (∑ j : Fin 2, w j = 1) ∧ S.PosDef ∧
      ¬ ∃ (Λ : (Fin 4 → Fin 2) → ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ),
        U.IsOrthonormalCols ∧
        (∀ idx : Fin 4 → Fin 2,
          ¬ (idx 0 = idx 1 ∧ idx 1 = idx 2 ∧ idx 2 = idx 3) → Λ idx = 0) ∧
        weightedRiskTensor w S = Matrix.multilinearContract (fun _ : Fin 4 ↦ U) Λ := by
  intro w S
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsq : 0 < x i * x i := mul_self_pos.mpr hi
    have hle : x i * x i ≤ ∑ j : Fin 2, x j * x j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    simpa [S, dotProduct] using lt_of_lt_of_le hsq hle
  refine ⟨fun _ ↦ by norm_num [w], by simp [w], hS_pd, ?_⟩
  rintro ⟨Λ, U, hU, hdiag, hT⟩
  have hcontract : Matrix.multilinearContract (fun _ : Fin 4 ↦ Uᵀ) (weightedRiskTensor w S) =
    Λ := by
    rw [hT, Matrix.multilinearContract_multilinearContract]
    have hUU : (fun _ : Fin 4 ↦ Uᵀ * U) = fun _ : Fin 4 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext _ i j
      rw [Matrix.isOrthonormalCols_iff.mp hU]
    rw [hUU, Matrix.multilinearContract_one]
  have hval := congrFun hcontract ![0, 0, 1, 1]
  have hlhs : Matrix.multilinearContract (fun _ : Fin 4 ↦ Uᵀ) (weightedRiskTensor w S)
      ![0, 0, 1, 1] = -4 := weightedRiskTensor_finTwo_not_superdiagonal_under_orthonormal U hU
  have hrhs : Λ ![0, 0, 1, 1] = 0 := hdiag ![0, 0, 1, 1] (by decide)
  linarith

end Papers.arxiv_2305_03732
