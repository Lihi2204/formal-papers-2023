module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifted `LDLᵀ` Factorization, Diagonal Gram Approximation, and Modified Shift (Phase 1)

Formalization of Sections 2.3–2.6 and Appendix A of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"* (`arXiv:2312.06884v1`).

## Main declarations and source correspondence

- **Section 2.3, eq. `\label{eq:Bplussig}`**: `shifted_conj_eq`, `shifted_ldlt_eq`,
  `posDef_shifted_diag_gram_of_pos_of_nonneg`, `posDef_shifted_diag_gram_of_nonneg_of_pos`,
  `posDef_shifted_ldlt_of_pos_of_nonneg`, `posDef_shifted_ldlt_of_nonneg_of_pos`.
- **Section 2.3 eq. `\label{eq:Ek}` & Sections 2.4–2.5**: `diagGramDiag`, `diagGram`,
  `diagGramDiag_eq_sum_sq`, `diagGramDiag_nonneg`, `diagGramDiag_pos_of_isUnit`,
  `diagGramDiag_pos_of_transpose_mul_eq_one`, `diagGram_posDef_of_isUnit`,
  `norm_toEuclideanLin_toContinuousLinearMap_diag_le`,
  `norm_toEuclideanLin_toContinuousLinearMap_diagGram_le`, `norm_toEuclideanCLM_diagGram_le`.
- **Section 2.3 (Algorithm 2), Section 2.6 & Appendix A**: `modShiftStep`, `modShiftDeriv`,
  `modShiftSecular`, `hasDerivAt_modShiftStep`, `hasDerivAt_modShiftSecular`,
  `modShiftNewtonStep_eq`, `modShiftAlg2Step`, `modShiftAlg2Iter`, `modShiftAlg2Step_eq_newton`,
  `continuousOn_norm_modShiftStep`, `tendsto_norm_modShiftStep_atTop`.
- **Section 2.3 eq. `\label{eq:modoptim}`**: `IsModShiftKKT`, `modShiftStep_solves`,
  `modShiftStep_solves_iff`, `modShiftDeriv_solves_alg2`, `modShiftDeriv_solves_diff_system`,
  `modShiftStep_trPredDec_eq`, `modShiftStep_trPredDec_pos`, `exists_isModShiftKKT_of_pos`,
  `exists_isModShiftKKT`, `isModShiftKKT_witness`, `exists_modShift_pos_inner_deriv_witness`,
  `isModShiftKKT_indefinite_witness`, `modShift_inv_dotProduct_deriv_ne_secular_deriv`.

## Formalization Notes

- In `arXiv:2312.06884v1` (`article.tex`, Appendix A, line 1136), the intermediate step of the
  secular derivative writes `(1 / ((s⁺)ᵀ s⁺))'` in place of `(1 / √((s⁺)ᵀ s⁺))'`; the final
  derivative `-((q⁺)ᵀ s⁺) / ‖s⁺‖₂³` is unaffected (`hasDerivAt_modShiftSecular`,
  `modShift_inv_dotProduct_deriv_ne_secular_deriv`).
-/

public section

namespace Papers.arxiv_2312_06884

open Filter Matrix Optimization Set
open scoped Topology

section PrivateHelpers
private lemma norm_toLp_two_sq {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, pow_two]
private lemma norm_toLp_two_eq_sqrt {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ = Real.sqrt (dotProduct z z) := by
  rw [← norm_toLp_two_sq, Real.sqrt_sq (norm_nonneg _)]
private lemma norm_toLp_two_ne_zero_of_ne_zero {m : Type*} [Fintype m] {z : m → ℝ} (hz : z ≠ 0) :
    ‖WithLp.toLp 2 z‖ ≠ 0 := fun h ↦ hz (by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp h))
private lemma norm_toLp_two_pos_of_ne_zero {m : Type*} [Fintype m] {z : m → ℝ} (hz : z ≠ 0) :
    0 < ‖WithLp.toLp 2 z‖ :=
  lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_toLp_two_ne_zero_of_ne_zero hz))
private lemma dotProduct_self_pos_of_ne_zero {m : Type*} [Fintype m] {z : m → ℝ} (hz : z ≠ 0) :
    0 < dotProduct z z := norm_toLp_two_sq z ▸ sq_pos_of_pos (norm_toLp_two_pos_of_ne_zero hz)
private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1) : T * Lᵀ = 1 ∧ Tᵀ * L = 1 ∧ L * Tᵀ = 1 := by
  have hTtL : Tᵀ * L = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hLT
  exact ⟨mul_eq_one_comm.mp hLT, hTtL, mul_eq_one_comm.mp hTtL⟩
private lemma isHermitian_real_iff_transpose {m : Type*} (A : Matrix m m ℝ) :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma quad_ldlt_eq {m : Type*} [Fintype m] (L D : Matrix m m ℝ) (x : m → ℝ) :
    dotProduct x ((L * D * Lᵀ) *ᵥ x) = dotProduct (Lᵀ *ᵥ x) (D *ᵥ (Lᵀ *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, ← mulVec_mulVec,
    mulVec_transpose]
private lemma quad_gram_eq {m : Type*} [Fintype m] (T : Matrix m m ℝ) (x : m → ℝ) :
    dotProduct x ((Tᵀ * T) *ᵥ x) = dotProduct (T *ᵥ x) (T *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
private lemma hasDerivAt_one_div_norm_toLp_two {m : Type*} [Fintype m] {f : ℝ → m → ℝ}
    {f' : m → ℝ} {σ : ℝ} (hf : HasDerivAt f f' σ) (hf0 : f σ ≠ 0) :
    HasDerivAt (fun t ↦ 1 / ‖WithLp.toLp 2 (f t)‖)
      (-(dotProduct f' (f σ)) / ‖WithLp.toLp 2 (f σ)‖ ^ 3) σ := by
  have hpi := hasDerivAt_pi.mp hf
  have hdot : HasDerivAt (fun t ↦ dotProduct (f t) (f t)) (2 * dotProduct f' (f σ)) σ := by
    refine (HasDerivAt.fun_sum fun i _ ↦ (hpi i).mul (hpi i)).congr_deriv ?_
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot_ne : dotProduct (f σ) (f σ) ≠ 0 := (dotProduct_self_pos_of_ne_zero hf0).ne'
  have hn : ‖WithLp.toLp 2 (f σ)‖ ≠ 0 := norm_toLp_two_ne_zero_of_ne_zero hf0
  have hnorm : HasDerivAt (fun t ↦ ‖WithLp.toLp 2 (f t)‖)
      (dotProduct f' (f σ) / ‖WithLp.toLp 2 (f σ)‖) σ := by
    rw [show (fun t ↦ ‖WithLp.toLp 2 (f t)‖) = Real.sqrt ∘ fun t ↦ dotProduct (f t) (f t) from
      funext fun t ↦ norm_toLp_two_eq_sqrt (f t)]
    refine ((Real.hasDerivAt_sqrt hdot_ne).comp σ hdot).congr_deriv ?_
    rw [← norm_toLp_two_eq_sqrt]; field_simp [hn]
  rw [show (fun t ↦ 1 / ‖WithLp.toLp 2 (f t)‖) = fun t ↦ (‖WithLp.toLp 2 (f t)‖)⁻¹ from
    funext fun _ ↦ one_div _]
  exact (hnorm.inv hn).congr_deriv (by field_simp [hn])
end PrivateHelpers

/-! ### Shifted `LDLᵀ` Factorization Identity -/
section ShiftedLDLT
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- General shifted congruence identity: if `Lᵀ * T = 1`, then
`L * D * Lᵀ + σ • 1 = L * (D + σ • (Tᵀ * T)) * Lᵀ`. -/
theorem shifted_conj_eq {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1) (D : Matrix m m ℝ) (σ : ℝ) :
    L * D * Lᵀ + σ • (1 : Matrix m m ℝ) = L * (D + σ • (Tᵀ * T)) * Lᵀ := by
  obtain ⟨hTLt, -, hLTt⟩ := mul_transpose_eq_one_of_transpose_mul_eq_one hLT
  have hgram : L * (Tᵀ * T) * Lᵀ = 1 := by
    calc
      L * (Tᵀ * T) * Lᵀ = (L * Tᵀ) * (T * Lᵀ) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hLTt, hTLt, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hgram]
/-- Shifted diagonal `LDLᵀ` factorization identity when `Lᵀ * T = 1`. -/
theorem shifted_ldlt_eq {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1) (d : m → ℝ) (σ : ℝ) :
    L * Matrix.diagonal d * Lᵀ + σ • (1 : Matrix m m ℝ) =
      L * (Matrix.diagonal d + σ • (Tᵀ * T)) * Lᵀ :=
  shifted_conj_eq hLT (Matrix.diagonal d) σ
/-- Positive definiteness of `diagonal d + σ • (Tᵀ * T)` when `d > 0` and `0 ≤ σ`. -/
theorem posDef_shifted_diag_gram_of_pos_of_nonneg (T : Matrix m m ℝ)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) :
    (Matrix.diagonal d + σ • (Tᵀ * T)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_real_iff_transpose _).mpr
    (by simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]), fun x hx ↦ ?_⟩
  have h1 : 0 < dotProduct x (Matrix.diagonal d *ᵥ x) := by
    simpa using (Matrix.posDef_diagonal_iff.mpr hd).dotProduct_mulVec_pos hx
  have h2 : 0 ≤ σ * dotProduct (T *ᵥ x) (T *ᵥ x) := by
    rw [← norm_toLp_two_sq]; exact mul_nonneg hσ (sq_nonneg _)
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quad_gram_eq]; linarith
/-- Positive definiteness of `diagonal d + σ • (Tᵀ * T)` when `Lᵀ * T = 1`, `d ≥ 0`, and `0 < σ`. -/
theorem posDef_shifted_diag_gram_of_nonneg_of_pos {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) {σ : ℝ} (hσ : 0 < σ) :
    (Matrix.diagonal d + σ • (Tᵀ * T)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_real_iff_transpose _).mpr
    (by simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]), fun x hx ↦ ?_⟩
  have h1 : 0 ≤ dotProduct x (Matrix.diagonal d *ᵥ x) := by
    simpa using (Matrix.posSemidef_diagonal_iff.mpr hd).dotProduct_mulVec_nonneg x
  have hTx : T *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    rw [← one_mulVec x, ← hLT, ← mulVec_mulVec, h0, mulVec_zero])
  have h2 : 0 < σ * dotProduct (T *ᵥ x) (T *ᵥ x) := mul_pos hσ (dotProduct_self_pos_of_ne_zero hTx)
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quad_gram_eq]; linarith
private lemma posDef_ldlt_of_inner {L T M : Matrix m m ℝ} (hLT : Lᵀ * T = 1) (hM : M.PosDef) :
    (L * M * Lᵀ).PosDef := by
  obtain ⟨-, hTtL, hLTt⟩ := mul_transpose_eq_one_of_transpose_mul_eq_one hLT
  have hL : IsUnit L := ⟨⟨L, Tᵀ, hLTt, hTtL⟩, rfl⟩
  have hstar : Lᵀ = star L := by ext i j; simp
  rwa [hstar, hL.posDef_star_right_conjugate_iff]
/-- Positive definiteness of `L * (diagonal d + σ • (Tᵀ * T)) * Lᵀ` when `d > 0` and `0 ≤ σ`. -/
theorem posDef_shifted_ldlt_of_pos_of_nonneg {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 < d i) {σ : ℝ} (hσ : 0 ≤ σ) :
    (L * (Matrix.diagonal d + σ • (Tᵀ * T)) * Lᵀ).PosDef :=
  posDef_ldlt_of_inner hLT (posDef_shifted_diag_gram_of_pos_of_nonneg T hd hσ)
/-- Positive definiteness of `L * (diagonal d + σ • (Tᵀ * T)) * Lᵀ` when `d ≥ 0` and `0 < σ`. -/
theorem posDef_shifted_ldlt_of_nonneg_of_pos {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) {σ : ℝ} (hσ : 0 < σ) :
    (L * (Matrix.diagonal d + σ • (Tᵀ * T)) * Lᵀ).PosDef :=
  posDef_ldlt_of_inner hLT (posDef_shifted_diag_gram_of_nonneg_of_pos hLT hd hσ)
end ShiftedLDLT

/-! ### Diagonal Gram Approximation `E = diag(Tᵀ T)` and Spectral-Norm Bound -/

section DiagGram
variable {m : Type*} [Fintype m]
/-- Diagonal entries `i ↦ (Tᵀ * T) i i` of the Gram matrix `Tᵀ * T`. -/
def diagGramDiag (T : Matrix m m ℝ) : m → ℝ := fun i ↦ (Tᵀ * T) i i
lemma diagGramDiag_def (T : Matrix m m ℝ) : diagGramDiag T = fun i ↦ (Tᵀ * T) i i := by rfl
@[simp, grind =] lemma diagGramDiag_apply (T : Matrix m m ℝ) (i : m) :
    diagGramDiag T i = (Tᵀ * T) i i := by rfl
@[simp, grind =] lemma diagGramDiag_zero : diagGramDiag (0 : Matrix m m ℝ) = 0 := by ext i; simp
/-- Each entry `diagGramDiag T i` equals the sum of squared entries in column `i` of `T`. -/
theorem diagGramDiag_eq_sum_sq (T : Matrix m m ℝ) (i : m) :
    diagGramDiag T i = ∑ j : m, (T j i) ^ 2 := by simp [Matrix.mul_apply, pow_two]
/-- Every diagonal entry of `Tᵀ * T` is nonnegative. -/
theorem diagGramDiag_nonneg (T : Matrix m m ℝ) (i : m) : 0 ≤ diagGramDiag T i := by
  rw [diagGramDiag_eq_sum_sq]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (T j i)
variable [DecidableEq m]
@[simp, grind =] lemma diagGramDiag_one : diagGramDiag (1 : Matrix m m ℝ) = fun _ ↦ 1 := by
  ext i; simp
/-- Diagonal matrix `diagonal (diagGramDiag T)` formed from the diagonal of `Tᵀ * T`. -/
def diagGram (T : Matrix m m ℝ) : Matrix m m ℝ := Matrix.diagonal (diagGramDiag T)
lemma diagGram_def (T : Matrix m m ℝ) : diagGram T = Matrix.diagonal (diagGramDiag T) := by rfl
@[simp, grind =] lemma diagGram_apply (T : Matrix m m ℝ) (i j : m) :
    diagGram T i j = if i = j then (Tᵀ * T) i i else 0 := by
  rw [diagGram_def, Matrix.diagonal_apply, diagGramDiag_apply]
@[simp, grind =] lemma diagGram_zero : diagGram (0 : Matrix m m ℝ) = 0 := by simp [diagGram_def]
@[simp, grind =] lemma diagGram_one : diagGram (1 : Matrix m m ℝ) = 1 := by
  simp [diagGram_def, Matrix.diagonal_one]
lemma diagGram_isHermitian (T : Matrix m m ℝ) : (diagGram T).IsHermitian := by
  rw [isHermitian_real_iff_transpose]; simp [diagGram_def]
lemma diagGram_posSemidef (T : Matrix m m ℝ) : (diagGram T).PosSemidef := by
  rw [diagGram_def]; exact Matrix.posSemidef_diagonal_iff.mpr (diagGramDiag_nonneg T)
/-- If `T` is invertible, then every diagonal entry of `Tᵀ * T` is strictly positive. -/
theorem diagGramDiag_pos_of_isUnit {T : Matrix m m ℝ} (hT : IsUnit T) (i : m) :
    0 < diagGramDiag T i := by
  refine lt_of_le_of_ne (diagGramDiag_nonneg T i) (Ne.symm fun h0 ↦ ?_)
  rw [diagGramDiag_eq_sum_sq] at h0
  have hcol : ∀ j : m, T j i = 0 := fun j ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (T k i)).mp h0 j (Finset.mem_univ j))
  let e : m → ℝ := Pi.single i (1 : ℝ)
  have hmul : T *ᵥ e = 0 := by ext j; simp [e, mulVec_single, hcol j]
  obtain ⟨U, hUT⟩ := hT
  have hsingle : e = 0 := by
    rw [← one_mulVec e, ← Units.inv_mul U, hUT, ← mulVec_mulVec, hmul, mulVec_zero]
  exact one_ne_zero (α := ℝ) (by simpa [e] using congrFun hsingle i)
/-- If `Lᵀ * T = 1`, then every diagonal entry of `Tᵀ * T` is strictly positive. -/
theorem diagGramDiag_pos_of_transpose_mul_eq_one {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1) (i : m) :
    0 < diagGramDiag T i :=
  diagGramDiag_pos_of_isUnit
    ⟨⟨T, Lᵀ, (mul_transpose_eq_one_of_transpose_mul_eq_one hLT).1, hLT⟩, rfl⟩ i
/-- If `T` is invertible, then `diagGram T` is symmetric positive definite. -/
theorem diagGram_posDef_of_isUnit {T : Matrix m m ℝ} (hT : IsUnit T) : (diagGram T).PosDef := by
  rw [diagGram_def]; exact Matrix.posDef_diagonal_iff.mpr (diagGramDiag_pos_of_isUnit hT)
/-- The Euclidean operator norm of the diagonal part of any square matrix is at most the Euclidean
operator norm of the matrix itself. -/
theorem norm_toEuclideanLin_toContinuousLinearMap_diag_le (A : Matrix m m ℝ) :
    ‖(Matrix.diagonal (Matrix.diag A)).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  change ‖Matrix.diagonal (Matrix.diag A)‖ ≤ ‖A‖
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg A)]; intro i
  let e : EuclideanSpace ℝ m := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [norm_toLp_two_sq]; simp [dotProduct_single]
    nlinarith [norm_nonneg e]
  have hcoord : (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) A e).ofLp i = Matrix.diag A i := by
    simp [e, mulVec_single, Matrix.diag]
  calc
    ‖Matrix.diag A i‖ = ‖(Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) A e).ofLp i‖ := by rw [hcoord]
    _ ≤ ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) A e‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) A‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
    _ = ‖A‖ := by rw [he_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM]
/-- Exact Euclidean operator-norm bound `‖diagGram T‖₂ ≤ ‖Tᵀ * T‖₂`. -/
theorem norm_toEuclideanLin_toContinuousLinearMap_diagGram_le (T : Matrix m m ℝ) :
    ‖(diagGram T).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(Tᵀ * T).toEuclideanLin.toContinuousLinearMap‖ := by
  rw [diagGram_def]; exact norm_toEuclideanLin_toContinuousLinearMap_diag_le (Tᵀ * T)
/-- Exact Euclidean operator-norm bound `‖diagGram T‖₂ ≤ ‖Tᵀ * T‖₂` via `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_diagGram_le (T : Matrix m m ℝ) :
    ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) (diagGram T)‖ ≤
      ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) (Tᵀ * T)‖ :=
  norm_toEuclideanLin_toContinuousLinearMap_diagGram_le T
end DiagGram

/-! ### Modified Step, Secular Equation, and Newton Iteration -/

section ModifiedShiftStepAndSecular
variable {m : Type*} [Fintype m]
/-- Inverse-factor formula `T *ᵥ (fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i))` for the modified
shifted `LDLᵀ` step. -/
noncomputable def modShiftStep (T : Matrix m m ℝ) (d e g : m → ℝ) (σ : ℝ) : m → ℝ :=
  T *ᵥ (fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i))
lemma modShiftStep_def (T : Matrix m m ℝ) (d e g : m → ℝ) (σ : ℝ) :
    modShiftStep T d e g σ = T *ᵥ (fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i)) := by rfl
@[simp, grind =] lemma modShiftStep_apply (T : Matrix m m ℝ) (d e g : m → ℝ) (σ : ℝ) (i : m) :
    modShiftStep T d e g σ i = (T *ᵥ (fun j ↦ (-(Tᵀ *ᵥ g) j) / (d j + σ * e j))) i := by rfl
@[simp, grind =] lemma modShiftStep_zero_grad (T : Matrix m m ℝ) (d e : m → ℝ) (σ : ℝ) :
    modShiftStep T d e 0 σ = 0 := by
  rw [modShiftStep_def]
  have h0 : (fun i : m ↦ (-(Tᵀ *ᵥ (0 : m → ℝ)) i) / (d i + σ * e i)) = 0 := by ext i; simp
  rw [h0, mulVec_zero]
@[simp, grind =] lemma modShiftStep_zero_matrix (d e g : m → ℝ) (σ : ℝ) :
    modShiftStep (0 : Matrix m m ℝ) d e g σ = 0 := by simp [modShiftStep_def]
lemma modShiftStep_at_zero (T : Matrix m m ℝ) (d e g : m → ℝ) :
    modShiftStep T d e g 0 = T *ᵥ (fun i ↦ (-(Tᵀ *ᵥ g) i) / d i) := by simp [modShiftStep_def]
private lemma modShiftStep_coord_fun (T : Matrix m m ℝ) (d e g : m → ℝ) (k : m) :
    (fun σ ↦ modShiftStep T d e g σ k) =
      fun σ ↦ ∑ i : m, T k i * ((-(Tᵀ *ᵥ g) i) / (d i + σ * e i)) := by
  ext σ; simp [mulVec, dotProduct]
/-- Derivative vector `-(T *ᵥ (fun i ↦ e i * (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) ^ 2))` of
`modShiftStep T d e g` with respect to `σ`. -/
noncomputable def modShiftDeriv (T : Matrix m m ℝ) (d e g : m → ℝ) (σ : ℝ) : m → ℝ :=
  -(T *ᵥ (fun i ↦ e i * (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) ^ 2))
lemma modShiftDeriv_def (T : Matrix m m ℝ) (d e g : m → ℝ) (σ : ℝ) :
    modShiftDeriv T d e g σ =
      -(T *ᵥ (fun i ↦ e i * (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) ^ 2)) := by rfl
@[simp, grind =] lemma modShiftDeriv_apply (T : Matrix m m ℝ) (d e g : m → ℝ) (σ : ℝ) (i : m) :
    modShiftDeriv T d e g σ i =
      -(T *ᵥ (fun j ↦ e j * (-(Tᵀ *ᵥ g) j) / (d j + σ * e j) ^ 2)) i := by rfl
@[simp, grind =] lemma modShiftDeriv_zero_grad (T : Matrix m m ℝ) (d e : m → ℝ) (σ : ℝ) :
    modShiftDeriv T d e 0 σ = 0 := by
  rw [modShiftDeriv_def]
  have h0 : (fun i : m ↦ e i * (-(Tᵀ *ᵥ (0 : m → ℝ)) i) / (d i + σ * e i) ^ 2) = 0 := by ext i; simp
  rw [h0, mulVec_zero, neg_zero]
@[simp, grind =] lemma modShiftDeriv_zero_matrix (d e g : m → ℝ) (σ : ℝ) :
    modShiftDeriv (0 : Matrix m m ℝ) d e g σ = 0 := by simp [modShiftDeriv_def]
@[simp, grind =] lemma modShiftDeriv_zero_e (T : Matrix m m ℝ) (d g : m → ℝ) (σ : ℝ) :
    modShiftDeriv T d 0 g σ = 0 := by
  rw [modShiftDeriv_def]
  have h0 : (fun i : m ↦ (0 : m → ℝ) i * (-(Tᵀ *ᵥ g) i) / (d i + σ * (0 : m → ℝ) i) ^ 2) = 0 := by
    ext i; simp
  rw [h0, mulVec_zero, neg_zero]
/-- Modified secular function `1 / ‖modShiftStep T d e g σ‖₂ - 1 / Δ`. -/
noncomputable def modShiftSecular (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ : ℝ) : ℝ :=
  1 / ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ - 1 / Δ
lemma modShiftSecular_def (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ : ℝ) :
    modShiftSecular T d e g Δ σ = 1 / ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ - 1 / Δ := by rfl
@[simp, grind =] lemma modShiftSecular_zero_grad (T : Matrix m m ℝ) (d e : m → ℝ) (Δ σ : ℝ) :
    modShiftSecular T d e 0 Δ σ = -(1 / Δ) := by simp [modShiftSecular_def]
/-- `modShiftSecular T d e g Δ σ = 0` holds if and only if `‖modShiftStep T d e g σ‖₂ = Δ`. -/
theorem modShiftSecular_eq_zero_iff (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ : ℝ) :
    modShiftSecular T d e g Δ σ = 0 ↔ ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ = Δ := by
  rw [modShiftSecular_def, sub_eq_zero, one_div, one_div, _root_.inv_inj]
/-- Derivative of `modShiftStep T d e g` at `σ` whenever `∀ i, d i + σ * e i ≠ 0`. -/
theorem hasDerivAt_modShiftStep (T : Matrix m m ℝ) {d e : m → ℝ} (g : m → ℝ) {σ : ℝ}
    (hden : ∀ i, d i + σ * e i ≠ 0) :
    HasDerivAt (modShiftStep T d e g) (modShiftDeriv T d e g σ) σ := by
  rw [hasDerivAt_pi]; intro k; rw [modShiftStep_coord_fun]
  have hsum : HasDerivAt (fun t ↦ ∑ i : m, T k i * ((-(Tᵀ *ᵥ g) i) / (d i + t * e i)))
      (∑ i : m, -(T k i * (e i * (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) ^ 2))) σ :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hlin : HasDerivAt (fun t ↦ d i + t * e i) (e i) σ :=
        ((hasDerivAt_const σ (d i)).add ((hasDerivAt_id σ).mul_const (e i))).congr_deriv (by ring)
      have hdiv : HasDerivAt (fun t ↦ (-(Tᵀ *ᵥ g) i) / (d i + t * e i))
          (-(e i * (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) ^ 2)) σ :=
        ((hasDerivAt_const σ (-(Tᵀ *ᵥ g) i)).div hlin (hden i)).congr_deriv (by ring)
      exact (hdiv.const_mul (T k i)).congr_deriv (by ring)
  exact hsum.congr_deriv (by simp [mulVec, dotProduct])
/-- Derivative of `modShiftSecular T d e g Δ` at `σ` when `∀ i, d i + σ * e i ≠ 0` and
`modShiftStep T d e g σ ≠ 0`. -/
theorem hasDerivAt_modShiftSecular (T : Matrix m m ℝ) {d e : m → ℝ} (g : m → ℝ) (Δ : ℝ) {σ : ℝ}
    (hden : ∀ i, d i + σ * e i ≠ 0) (hs : modShiftStep T d e g σ ≠ 0) :
    HasDerivAt (modShiftSecular T d e g Δ)
      (-(dotProduct (modShiftDeriv T d e g σ) (modShiftStep T d e g σ)) /
        ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ ^ 3) σ :=
  ((hasDerivAt_one_div_norm_toLp_two (hasDerivAt_modShiftStep T g hden) hs).sub
    (hasDerivAt_const σ (1 / Δ))).congr_deriv (sub_zero _)
/-- Algebraic identity rewriting the secular Newton ratio `σ - ϕ(σ) / ϕ'(σ)` in terms of
`‖s⁺‖₂`, `s⁺ ⬝ᵥ q⁺`, and `Δ`. -/
theorem modShiftNewtonStep_eq (T : Matrix m m ℝ) (d e g : m → ℝ) {Δ σ : ℝ}
    (hs : modShiftStep T d e g σ ≠ 0)
    (hq : dotProduct (modShiftStep T d e g σ) (modShiftDeriv T d e g σ) ≠ 0) (hΔ : Δ ≠ 0) :
    σ - modShiftSecular T d e g Δ σ /
        (-(dotProduct (modShiftDeriv T d e g σ) (modShiftStep T d e g σ)) /
          ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ ^ 3) =
      σ - (‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ ^ 2 /
          dotProduct (modShiftStep T d e g σ) (modShiftDeriv T d e g σ)) *
        ((‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ - Δ) / Δ) := by
  have hns : ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖ ≠ 0 := norm_toLp_two_ne_zero_of_ne_zero hs
  rw [modShiftSecular_def, dotProduct_comm (modShiftDeriv T d e g σ) (modShiftStep T d e g σ)]
  field_simp [hΔ, hns, hq]; ring
/-- Single secular Newton update step for the modified shift parameter `σ`. -/
noncomputable def modShiftAlg2Step (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ : ℝ) : ℝ :=
  let s := modShiftStep T d e g σ
  let q := modShiftDeriv T d e g σ
  σ - (‖WithLp.toLp 2 s‖ ^ 2 / dotProduct s q) * ((‖WithLp.toLp 2 s‖ - Δ) / Δ)
theorem modShiftAlg2Step_def (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ : ℝ) :
    modShiftAlg2Step T d e g Δ σ =
      let s := modShiftStep T d e g σ
      let q := modShiftDeriv T d e g σ
      σ - (‖WithLp.toLp 2 s‖ ^ 2 / dotProduct s q) * ((‖WithLp.toLp 2 s‖ - Δ) / Δ) := by rfl
/-- Iteration sequence generated by `modShiftAlg2Step` starting from `σ₀`. -/
noncomputable def modShiftAlg2Iter (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ₀ : ℝ) : ℕ → ℝ
  | 0 => σ₀
  | k + 1 => modShiftAlg2Step T d e g Δ (modShiftAlg2Iter T d e g Δ σ₀ k)
@[simp, grind =] theorem modShiftAlg2Iter_zero (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ₀ : ℝ) :
    modShiftAlg2Iter T d e g Δ σ₀ 0 = σ₀ := by rfl
@[simp, grind =] theorem modShiftAlg2Iter_succ (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ₀ : ℝ)
    (k : ℕ) : modShiftAlg2Iter T d e g Δ σ₀ (k + 1) =
      modShiftAlg2Step T d e g Δ (modShiftAlg2Iter T d e g Δ σ₀ k) := by rfl
theorem modShiftAlg2Iter_def (T : Matrix m m ℝ) (d e g : m → ℝ) (Δ σ₀ : ℝ) (k : ℕ) :
    modShiftAlg2Iter T d e g Δ σ₀ k = (modShiftAlg2Step T d e g Δ)^[k] σ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [modShiftAlg2Iter_succ, ih, Function.iterate_succ_apply']
/-- Equivalence between `modShiftAlg2Step` and the calculus Newton step `σ - ϕ(σ) / ϕ'(σ)` on
`modShiftSecular` when `∀ i, d i + σ * e i ≠ 0`, `s⁺ ≠ 0`, `s⁺ ⬝ᵥ q⁺ ≠ 0`, and `Δ ≠ 0`. -/
theorem modShiftAlg2Step_eq_newton (T : Matrix m m ℝ) {d e : m → ℝ} (g : m → ℝ) {Δ σ : ℝ}
    (hden : ∀ i, d i + σ * e i ≠ 0) (hs : modShiftStep T d e g σ ≠ 0)
    (hq : dotProduct (modShiftStep T d e g σ) (modShiftDeriv T d e g σ) ≠ 0) (hΔ : Δ ≠ 0) :
    modShiftAlg2Step T d e g Δ σ =
      σ - modShiftSecular T d e g Δ σ / deriv (modShiftSecular T d e g Δ) σ := by
  rw [(hasDerivAt_modShiftSecular T g Δ hden hs).deriv, modShiftNewtonStep_eq T d e g hs hq hΔ,
    modShiftAlg2Step_def]
private lemma continuousOn_norm_modShiftStep_of_ne_zero (T : Matrix m m ℝ) {d e : m → ℝ}
    (g : m → ℝ) {S : Set ℝ} (hS : ∀ σ ∈ S, ∀ i, d i + σ * e i ≠ 0) :
    ContinuousOn (fun σ ↦ ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖) S := by
  refine (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ))).comp_continuousOn ?_
  rw [continuousOn_pi]; intro k; rw [modShiftStep_coord_fun]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
    (continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun σ hσ ↦ hS σ hσ i)
/-- Continuity of `σ ↦ ‖modShiftStep T d e g σ‖₂` on `[0, ∞)` when `d > 0` and `e > 0`. -/
theorem continuousOn_norm_modShiftStep (T : Matrix m m ℝ) {d e : m → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (g : m → ℝ) :
    ContinuousOn (fun σ ↦ ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖) (Ici 0) :=
  continuousOn_norm_modShiftStep_of_ne_zero T g fun _ hσ i ↦
    ne_of_gt (add_pos_of_pos_of_nonneg (hd i) (mul_nonneg hσ (he i).le))
/-- As `σ → +∞`, `‖modShiftStep T d e g σ‖₂` converges to `0` whenever `∀ i, 0 < e i`. -/
theorem tendsto_norm_modShiftStep_atTop (T : Matrix m m ℝ) (d : m → ℝ) {e : m → ℝ}
    (he : ∀ i, 0 < e i) (g : m → ℝ) :
    Tendsto (fun σ ↦ ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖) atTop (𝓝 0) := by
  have hstep : Tendsto (modShiftStep T d e g) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro k; rw [modShiftStep_coord_fun]
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ show
        Tendsto (fun σ ↦ T k i * ((-(Tᵀ *ᵥ g) i) / (d i + σ * e i))) atTop (𝓝 0) from by
      have hden : Tendsto (fun σ ↦ d i + σ * e i) atTop atTop :=
        tendsto_atTop_add_const_left atTop (d i) (tendsto_id.atTop_mul_const (he i))
      simpa using (tendsto_const_nhds.div_atTop hden).const_mul (T k i)
  have htoLp : Continuous (fun v : m → ℝ ↦ ‖WithLp.toLp 2 v‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ))
  have hcomp : Tendsto (fun σ ↦ ‖WithLp.toLp 2 (modShiftStep T d e g σ)‖) atTop
      (𝓝 ‖WithLp.toLp 2 (0 : m → ℝ)‖) := (htoLp.tendsto (0 : m → ℝ)).comp hstep
  simpa using hcomp
end ModifiedShiftStepAndSecular

/-! ### Modified Optimality Conditions, Predicted Decrease, and Indefinite-`d` Existence -/

section ModifiedShiftKKT
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Modified trust-region optimality conditions for a shifted `LDLᵀ` step `(sPlus, σPlus)`:
`0 ≤ σPlus`, `‖sPlus‖₂ ≤ Δ`, `(L * diagonal (d + σPlus • e) * Lᵀ) *ᵥ sPlus = -g`,
`σPlus * (‖sPlus‖₂ - Δ) = 0`, and `∀ i, 0 ≤ d i + σPlus * e i`. -/
def IsModShiftKKT (L : Matrix m m ℝ) (d e g : m → ℝ) (Δ : ℝ) (sPlus : m → ℝ) (σPlus : ℝ) : Prop :=
  0 ≤ σPlus ∧ ‖WithLp.toLp 2 sPlus‖ ≤ Δ ∧
    (L * Matrix.diagonal (fun i ↦ d i + σPlus * e i) * Lᵀ) *ᵥ sPlus = -g ∧
    σPlus * (‖WithLp.toLp 2 sPlus‖ - Δ) = 0 ∧ (∀ i, 0 ≤ d i + σPlus * e i)
lemma isModShiftKKT_def (L : Matrix m m ℝ) (d e g : m → ℝ) (Δ : ℝ) (sPlus : m → ℝ) (σPlus : ℝ) :
    IsModShiftKKT L d e g Δ sPlus σPlus =
      (0 ≤ σPlus ∧ ‖WithLp.toLp 2 sPlus‖ ≤ Δ ∧
        (L * Matrix.diagonal (fun i ↦ d i + σPlus * e i) * Lᵀ) *ᵥ sPlus = -g ∧
        σPlus * (‖WithLp.toLp 2 sPlus‖ - Δ) = 0 ∧ (∀ i, 0 ≤ d i + σPlus * e i)) := by rfl
@[simp, grind =] lemma isModShiftKKT_iff (L : Matrix m m ℝ) (d e g : m → ℝ) (Δ : ℝ)
    (sPlus : m → ℝ) (σPlus : ℝ) : IsModShiftKKT L d e g Δ sPlus σPlus ↔
      0 ≤ σPlus ∧ ‖WithLp.toLp 2 sPlus‖ ≤ Δ ∧
        (L * Matrix.diagonal (fun i ↦ d i + σPlus * e i) * Lᵀ) *ᵥ sPlus = -g ∧
        σPlus * (‖WithLp.toLp 2 sPlus‖ - Δ) = 0 ∧ (∀ i, 0 ≤ d i + σPlus * e i) := by rfl
lemma IsModShiftKKT.sigma_nonneg {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ}
    {σPlus : ℝ} (h : IsModShiftKKT L d e g Δ sPlus σPlus) : 0 ≤ σPlus := by exact h.1
lemma IsModShiftKKT.norm_le {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ} {σPlus : ℝ}
    (h : IsModShiftKKT L d e g Δ sPlus σPlus) : ‖WithLp.toLp 2 sPlus‖ ≤ Δ := by exact h.2.1
lemma IsModShiftKKT.stationarity {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ}
    {σPlus : ℝ} (h : IsModShiftKKT L d e g Δ sPlus σPlus) :
    (L * Matrix.diagonal (fun i ↦ d i + σPlus * e i) * Lᵀ) *ᵥ sPlus = -g := by exact h.2.2.1
lemma IsModShiftKKT.compl {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ} {σPlus : ℝ}
    (h : IsModShiftKKT L d e g Δ sPlus σPlus) :
    σPlus * (‖WithLp.toLp 2 sPlus‖ - Δ) = 0 := by exact h.2.2.2.1
lemma IsModShiftKKT.diag_nonneg {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ}
    {σPlus : ℝ} (h : IsModShiftKKT L d e g Δ sPlus σPlus) :
    ∀ i, 0 ≤ d i + σPlus * e i := by exact h.2.2.2.2
lemma IsModShiftKKT.norm_eq_of_pos {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ}
    {σPlus : ℝ} (h : IsModShiftKKT L d e g Δ sPlus σPlus) (hσ : 0 < σPlus) :
    ‖WithLp.toLp 2 sPlus‖ = Δ := by linarith [(mul_eq_zero.mp h.compl).resolve_left hσ.ne']
lemma IsModShiftKKT.diag_posSemidef {L : Matrix m m ℝ} {d e g : m → ℝ} {Δ : ℝ} {sPlus : m → ℝ}
    {σPlus : ℝ} (h : IsModShiftKKT L d e g Δ sPlus σPlus) :
    (Matrix.diagonal (fun i ↦ d i + σPlus * e i)).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr h.diag_nonneg
/-- `modShiftStep T d e g σ` solves `(L * diagonal (d + σ • e) * Lᵀ) *ᵥ s⁺ = -g` whenever
`Lᵀ * T = 1` and `∀ i, d i + σ * e i ≠ 0`. -/
theorem modShiftStep_solves {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d e : m → ℝ} (g : m → ℝ) {σ : ℝ} (hden : ∀ i, d i + σ * e i ≠ 0) :
    (L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ modShiftStep T d e g σ = -g := by
  obtain ⟨-, -, hLTt⟩ := mul_transpose_eq_one_of_transpose_mul_eq_one hLT; rw [modShiftStep_def]
  calc
    (L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ
        (T *ᵥ fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i))
        = L *ᵥ (Matrix.diagonal (fun i ↦ d i + σ * e i) *ᵥ
            ((Lᵀ * T) *ᵥ fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i))) := by
          simp [Matrix.mul_assoc, mulVec_mulVec]
    _ = L *ᵥ (-(Tᵀ *ᵥ g)) := by
          rw [hLT, one_mulVec]; congr 1; ext i; rw [mulVec_diagonal]
          exact mul_div_cancel₀ _ (hden i)
    _ = -g := by rw [mulVec_neg, mulVec_mulVec, hLTt, one_mulVec]
/-- Equivalence between solving `(L * diagonal (d + σ • e) * Lᵀ) *ᵥ sPlus = -g` and
`sPlus = modShiftStep T d e g σ` when `Lᵀ * T = 1` and `∀ i, d i + σ * e i ≠ 0`. -/
theorem modShiftStep_solves_iff {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d e : m → ℝ} (g sPlus : m → ℝ) {σ : ℝ} (hden : ∀ i, d i + σ * e i ≠ 0) :
    (L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ sPlus = -g ↔
      sPlus = modShiftStep T d e g σ := by
  refine ⟨fun hsol ↦ ?_, fun h ↦ h ▸ modShiftStep_solves hLT g hden⟩
  obtain ⟨hTLt, hTtL, -⟩ := mul_transpose_eq_one_of_transpose_mul_eq_one hLT
  have hdiag : Matrix.diagonal (fun i ↦ d i + σ * e i) *ᵥ (Lᵀ *ᵥ sPlus) = -(Tᵀ *ᵥ g) := by
    calc
      Matrix.diagonal (fun i ↦ d i + σ * e i) *ᵥ (Lᵀ *ᵥ sPlus)
          = Tᵀ *ᵥ ((L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ sPlus) := by
            simp [Matrix.mul_assoc, ← mulVec_mulVec, mulVec_mulVec _ Tᵀ L, hTtL]
      _ = -(Tᵀ *ᵥ g) := by rw [hsol, mulVec_neg]
  have hLts : Lᵀ *ᵥ sPlus = fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) := by
    ext i; have hi := congrFun hdiag i; rw [mulVec_diagonal] at hi
    exact eq_div_of_mul_eq (hden i) (by rw [mul_comm]; exact hi)
  rw [← one_mulVec sPlus, ← hTLt, ← mulVec_mulVec, hLts, modShiftStep_def]
/-- Reduced sensitivity linear system `(diagonal (d + σ • e) * Lᵀ) *ᵥ q⁺ = -(diagonal e * Lᵀ) *ᵥ s⁺`
when `Lᵀ * T = 1` and `∀ i, d i + σ * e i ≠ 0`. -/
theorem modShiftDeriv_solves_alg2 {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d e : m → ℝ} (g : m → ℝ) {σ : ℝ} (hden : ∀ i, d i + σ * e i ≠ 0) :
    (Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ modShiftDeriv T d e g σ =
      -((Matrix.diagonal e * Lᵀ) *ᵥ modShiftStep T d e g σ) := by
  have hLts : Lᵀ *ᵥ modShiftStep T d e g σ = fun i ↦ (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) := by
    rw [modShiftStep_def, mulVec_mulVec, hLT, one_mulVec]
  have hLtq : Lᵀ *ᵥ modShiftDeriv T d e g σ =
      -(fun i ↦ e i * (-(Tᵀ *ᵥ g) i) / (d i + σ * e i) ^ 2) := by
    rw [modShiftDeriv_def, mulVec_neg, mulVec_mulVec, hLT, one_mulVec]
  rw [← mulVec_mulVec, hLtq, ← mulVec_mulVec, hLts, mulVec_neg]
  congr 1; ext i; rw [mulVec_diagonal, mulVec_diagonal]; have hne := hden i; field_simp [hne]
/-- Differentiated shifted linear system `(L * diagonal e * Lᵀ) *ᵥ s⁺ +
(L * diagonal (d + σ • e) * Lᵀ) *ᵥ q⁺ = 0` when `Lᵀ * T = 1` and `∀ i, d i + σ * e i ≠ 0`. -/
theorem modShiftDeriv_solves_diff_system {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d e : m → ℝ} (g : m → ℝ) {σ : ℝ} (hden : ∀ i, d i + σ * e i ≠ 0) :
    (L * Matrix.diagonal e * Lᵀ) *ᵥ modShiftStep T d e g σ +
      (L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ modShiftDeriv T d e g σ = 0 := by
  simp only [Matrix.mul_assoc, ← mulVec_mulVec _ L, modShiftDeriv_solves_alg2 hLT g hden,
    mulVec_neg, add_neg_cancel]
/-- Exact predicted model decrease identity for `(L * diagonal (d + σ • e) * Lᵀ) *ᵥ sPlus = -g`. -/
theorem modShiftStep_trPredDec_eq {L : Matrix m m ℝ} {d e g sPlus : m → ℝ} {σ : ℝ}
    (hsol : (L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ sPlus = -g) :
    trPredDec (L * Matrix.diagonal d * Lᵀ) g sPlus =
      (1 / 2) * dotProduct (Lᵀ *ᵥ sPlus) (Matrix.diagonal d *ᵥ (Lᵀ *ᵥ sPlus)) +
        σ * dotProduct (Lᵀ *ᵥ sPlus) (Matrix.diagonal e *ᵥ (Lᵀ *ᵥ sPlus)) := by
  have hlin : -(dotProduct g sPlus) =
      dotProduct (Lᵀ *ᵥ sPlus) (Matrix.diagonal (fun i ↦ d i + σ * e i) *ᵥ (Lᵀ *ᵥ sPlus)) := by
    rw [← neg_dotProduct, ← hsol, dotProduct_comm, quad_ldlt_eq]
  have hsplit : Matrix.diagonal (fun i ↦ d i + σ * e i) *ᵥ (Lᵀ *ᵥ sPlus) =
      Matrix.diagonal d *ᵥ (Lᵀ *ᵥ sPlus) + σ • (Matrix.diagonal e *ᵥ (Lᵀ *ᵥ sPlus)) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]; ring
  rw [trPredDec_eq_neg_dotProduct_sub, hlin, hsplit, dotProduct_add, dotProduct_smul, smul_eq_mul,
    quad_ldlt_eq]; ring
/-- Strict positivity of the predicted model decrease when `d > 0`, `e ≥ 0`, `0 ≤ σ`, `g ≠ 0`, and
`(L * diagonal (d + σ • e) * Lᵀ) *ᵥ sPlus = -g`. -/
theorem modShiftStep_trPredDec_pos {L : Matrix m m ℝ} {d e g sPlus : m → ℝ} {σ : ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 ≤ e i) (hσ : 0 ≤ σ) (hg : g ≠ 0)
    (hsol : (L * Matrix.diagonal (fun i ↦ d i + σ * e i) * Lᵀ) *ᵥ sPlus = -g) :
    0 < trPredDec (L * Matrix.diagonal d * Lᵀ) g sPlus := by
  rw [modShiftStep_trPredDec_eq hsol]
  have hLts : Lᵀ *ᵥ sPlus ≠ 0 := fun h0 ↦ hg <| neg_eq_zero.mp <| by
    rw [← hsol, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h0, mulVec_zero, mulVec_zero]
  have h1 : 0 < dotProduct (Lᵀ *ᵥ sPlus) (Matrix.diagonal d *ᵥ (Lᵀ *ᵥ sPlus)) := by
    simpa using (Matrix.posDef_diagonal_iff.mpr hd).dotProduct_mulVec_pos hLts
  have h2 : 0 ≤ σ * dotProduct (Lᵀ *ᵥ sPlus) (Matrix.diagonal e *ᵥ (Lᵀ *ᵥ sPlus)) := mul_nonneg hσ
    (by simpa using (Matrix.posSemidef_diagonal_iff.mpr he).dotProduct_mulVec_nonneg (Lᵀ *ᵥ sPlus))
  linarith
private lemma exists_kkt_of_ext {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d e : m → ℝ} (he : ∀ i, 0 < e i) (g : m → ℝ) {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 ≤ a)
    (hpos : ∀ {σ : ℝ}, a < σ → ∀ i, 0 < d i + σ * e i) {sExt : ℝ → m → ℝ}
    (heq : ∀ {σ : ℝ}, a < σ → sExt σ = modShiftStep T d e g σ)
    (hcont : ∀ M : ℝ, a ≤ M → ContinuousOn (fun σ ↦ ‖WithLp.toLp 2 (sExt σ)‖) (Icc a M))
    (hgt : Δ < ‖WithLp.toLp 2 (sExt a)‖) :
    ∃ sPlus σPlus, IsModShiftKKT L d e g Δ sPlus σPlus := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_norm_modShiftStep_atTop T d he g).eventually (gt_mem_nhds hΔ))
  set M : ℝ := max M₀ (a + 1); have haM : a < M := (lt_add_one a).trans_le (le_max_right M₀ (a + 1))
  have hM_lt : ‖WithLp.toLp 2 (sExt M)‖ < Δ := heq haM ▸ hM₀ M (le_max_left M₀ (a + 1))
  obtain ⟨σPlus, hσ_mem, hσ_eq⟩ :=
    intermediate_value_Icc' haM.le (hcont M haM.le) ⟨hM_lt.le, hgt.le⟩
  dsimp only at hσ_eq
  have hσ_gt : a < σPlus := lt_of_le_of_ne hσ_mem.1 (Ne.symm fun heq' ↦ by subst heq'; linarith)
  rw [heq hσ_gt] at hσ_eq
  exact ⟨modShiftStep T d e g σPlus, σPlus, ha.trans hσ_gt.le, hσ_eq.le,
    modShiftStep_solves hLT g fun i ↦ (hpos hσ_gt i).ne', by rw [hσ_eq, sub_self, mul_zero],
    fun i ↦ (hpos hσ_gt i).le⟩
/-- Existence of `(sPlus, σPlus)` satisfying `IsModShiftKKT` when `∀ i, 0 < d i`. -/
theorem exists_isModShiftKKT_of_pos {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    {d e : m → ℝ} (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (g : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ sPlus σPlus, IsModShiftKKT L d e g Δ sPlus σPlus := by
  by_cases h0 : ‖WithLp.toLp 2 (modShiftStep T d e g 0)‖ ≤ Δ
  · refine ⟨modShiftStep T d e g 0, 0, le_rfl, h0, ?_, by simp, fun i ↦ by simpa using (hd i).le⟩
    exact modShiftStep_solves hLT g fun i ↦ by simpa using (hd i).ne'
  · exact exists_kkt_of_ext hLT he g hΔ le_rfl
      (fun hσ i ↦ add_pos_of_pos_of_nonneg (hd i) (mul_nonneg hσ.le (he i).le)) (fun _ ↦ rfl)
      (fun M _ ↦ (continuousOn_norm_modShiftStep T hd he g).mono fun _ hx ↦ hx.1) (lt_of_not_ge h0)
/-- Full modified-shift existence theorem: for arbitrary diagonal `d : m → ℝ`, invertible factor
pair `Lᵀ * T = 1`, positive diagonal `e > 0`, gradient `g`, and radius `Δ > 0`, there exists a pair
`(sPlus, σPlus)` satisfying `IsModShiftKKT L d e g Δ sPlus σPlus`. -/
theorem exists_isModShiftKKT {L T : Matrix m m ℝ} (hLT : Lᵀ * T = 1)
    (d : m → ℝ) {e : m → ℝ} (he : ∀ i, 0 < e i) (g : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ sPlus σPlus, IsModShiftKKT L d e g Δ sPlus σPlus := by
  rcases isEmpty_or_nonempty m with hempty | _
  · exact ⟨0, 0, le_rfl, by simp [hΔ.le], funext fun i ↦ hempty.elim i, zero_mul _, hempty.elim⟩
  by_cases hd_pos : ∀ i, 0 < d i
  · exact exists_isModShiftKKT_of_pos hLT hd_pos he g hΔ
  push Not at hd_pos; obtain ⟨i_neg, hi_neg⟩ := hd_pos
  set σMin : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -d i / e i)
  have hσMin_nonneg : 0 ≤ σMin := (div_nonneg (neg_nonneg.mpr hi_neg) (he i_neg).le).trans
    (Finset.le_sup' (fun i ↦ -d i / e i) (Finset.mem_univ i_neg))
  have hdiag_nonneg : ∀ i, 0 ≤ d i + σMin * e i := fun i ↦ by
    linarith [(div_le_iff₀ (he i)).mp (Finset.le_sup' (fun j ↦ -d j / e j) (Finset.mem_univ i))]
  have hdiag_pos : ∀ {σ : ℝ}, σMin < σ → ∀ i, 0 < d i + σ * e i := fun hσ i ↦ by
    linarith [hdiag_nonneg i, mul_pos (sub_pos.mpr hσ) (he i)]
  obtain ⟨i_star, -, hi_star_sup⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ -d i / e i)
  have hi_star_zero : d i_star + σMin * e i_star = 0 := by
    have hmul : σMin * e i_star = -d i_star := by
      rw [show σMin = -d i_star / e i_star from hi_star_sup, div_mul_cancel₀ _ (he i_star).ne']
    linarith
  set h : m → ℝ := -(Tᵀ *ᵥ g)
  by_cases hsing : ∃ i₀ : m, d i₀ + σMin * e i₀ = 0 ∧ h i₀ ≠ 0
  · obtain ⟨i₀, hi₀_zero, hi₀_ne⟩ := hsing
    let B_Lt : ℝ := ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) Lᵀ‖
    have hBLt_pos : 0 < B_Lt + 1 := by
      linarith [norm_nonneg (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) Lᵀ)]
    have hhi₀_pos : 0 < |h i₀| := abs_pos.mpr hi₀_ne
    let δ : ℝ := |h i₀| / (2 * e i₀ * (B_Lt + 1) * Δ)
    have hδ_pos : 0 < δ :=
      div_pos hhi₀_pos (mul_pos (mul_pos (mul_pos two_pos (he i₀)) hBLt_pos) hΔ)
    let σ₁ : ℝ := σMin + δ; have hσ₁_gt : σMin < σ₁ := lt_add_of_pos_right σMin hδ_pos
    have hLts₁ : Lᵀ *ᵥ modShiftStep T d e g σ₁ = fun i ↦ h i / (d i + σ₁ * e i) := by
      rw [modShiftStep_def, mulVec_mulVec, hLT, one_mulVec]; rfl
    have hden_i₀ : d i₀ + σ₁ * e i₀ = δ * e i₀ := by simp only [σ₁]; linarith
    have hcoord_eq : |(Lᵀ *ᵥ modShiftStep T d e g σ₁) i₀| = 2 * (B_Lt + 1) * Δ := by
      rw [hLts₁]; dsimp only; rw [hden_i₀, abs_div, abs_of_pos (mul_pos hδ_pos (he i₀))]
      simp only [δ]; field_simp [(he i₀).ne', hBLt_pos.ne', hΔ.ne', hhi₀_pos.ne']
    have hcoord_le : |(Lᵀ *ᵥ modShiftStep T d e g σ₁) i₀| ≤
        (B_Lt + 1) * ‖WithLp.toLp 2 (modShiftStep T d e g σ₁)‖ := by
      let x₁ : EuclideanSpace ℝ m := WithLp.toLp 2 (modShiftStep T d e g σ₁)
      have happ : (Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) Lᵀ x₁).ofLp i₀ =
          (Lᵀ *ᵥ modShiftStep T d e g σ₁) i₀ := by simp [x₁]
      have h1 : |(Lᵀ *ᵥ modShiftStep T d e g σ₁) i₀| ≤ B_Lt * ‖x₁‖ := by
        rw [← Real.norm_eq_abs, ← happ]
        exact (PiLp.norm_apply_le _ i₀).trans (ContinuousLinearMap.le_opNorm _ x₁)
      nlinarith [norm_nonneg x₁]
    exact exists_kkt_of_ext hLT he g hΔ (hσMin_nonneg.trans hσ₁_gt.le)
      (fun hσ ↦ hdiag_pos (hσ₁_gt.trans hσ)) (fun _ ↦ rfl)
      (fun M _ ↦ continuousOn_norm_modShiftStep_of_ne_zero T g fun _ hσ i ↦
        (hdiag_pos (hσ₁_gt.trans_le hσ.1) i).ne') (by nlinarith)
  · have hvanish : ∀ i, d i + σMin * e i = 0 → h i = 0 :=
      fun i hi ↦ by_contra fun hne ↦ hsing ⟨i, hi, hne⟩
    let wFun : ℝ → m → ℝ := fun σ i ↦ if d i + σMin * e i = 0 then 0 else h i / (d i + σ * e i)
    let sExt : ℝ → m → ℝ := fun σ ↦ T *ᵥ wFun σ; let s0 : m → ℝ := sExt σMin
    have hsExt_eq : ∀ {σ : ℝ}, σMin < σ → sExt σ = modShiftStep T d e g σ := by
      intro σ _; rw [modShiftStep_def]; dsimp only [sExt, wFun]; congr 1; ext i; split_ifs with hz
      · change 0 = h i / _; rw [hvanish i hz, zero_div]
      · rfl
    by_cases hs0 : Δ < ‖WithLp.toLp 2 s0‖
    · refine exists_kkt_of_ext hLT he g hΔ hσMin_nonneg hdiag_pos hsExt_eq (fun M _ ↦ ?_) hs0
      refine (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ))).comp_continuousOn ?_
      rw [continuousOn_pi]; intro k
      rw [show (fun σ ↦ sExt σ k) = fun σ ↦ ∑ i : m, T k i * wFun σ i from by
        ext σ; simp [sExt, mulVec, dotProduct]]
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
      change ContinuousOn (fun σ ↦ if d i + σMin * e i = 0 then 0 else h i / (d i + σ * e i)) _
      split_ifs with hz
      · exact continuousOn_const
      · exact continuousOn_const.div
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun _ hσ ↦ ne_of_gt
            (by linarith [lt_of_le_of_ne (hdiag_nonneg i) (Ne.symm hz),
              mul_nonneg (sub_nonneg.mpr hσ.1) (he i).le])
    · push Not at hs0; let u : m → ℝ := T *ᵥ Pi.single i_star 1
      have hLtu : Lᵀ *ᵥ u = Pi.single i_star 1 := by
        change Lᵀ *ᵥ (T *ᵥ Pi.single i_star 1) = _; rw [mulVec_mulVec, hLT, one_mulVec]
      have hu_ne : u ≠ 0 := fun hu0 ↦ one_ne_zero (α := ℝ) <| by
        have h1 := congrFun hLtu i_star; rw [hu0, mulVec_zero] at h1; simpa using h1.symm
      have hu_pos : 0 < ‖WithLp.toLp 2 u‖ := norm_toLp_two_pos_of_ne_zero hu_ne
      let x0 : EuclideanSpace ℝ m := WithLp.toLp 2 s0
      let xu : EuclideanSpace ℝ m := WithLp.toLp 2 u
      let Mτ : ℝ := (Δ + ‖x0‖) / ‖xu‖
      have hMτ_pos : 0 < Mτ := div_pos (add_pos_of_pos_of_nonneg hΔ (norm_nonneg x0)) hu_pos
      have hMτ_ge : Δ ≤ ‖x0 + Mτ • xu‖ := by
        have hsub : ‖Mτ • xu‖ ≤ ‖x0 + Mτ • xu‖ + ‖x0‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (x0 + Mτ • xu) x0
        have hmul : ‖Mτ • xu‖ = Δ + ‖x0‖ := by
          rw [norm_smul, Real.norm_of_nonneg hMτ_pos.le, div_mul_cancel₀ _ hu_pos.ne']
        linarith
      obtain ⟨τ, -, hτ_eq⟩ := intermediate_value_Icc hMτ_pos.le
        ((continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn)
        ⟨by simpa [x0] using hs0, hMτ_ge⟩
      have hnorm_τ : ‖WithLp.toLp 2 (s0 + τ • u)‖ = Δ := by simpa [x0, xu] using hτ_eq
      obtain ⟨-, -, hLTt⟩ := mul_transpose_eq_one_of_transpose_mul_eq_one hLT
      have hLts0 : Lᵀ *ᵥ s0 = wFun σMin := by
        change Lᵀ *ᵥ (T *ᵥ wFun σMin) = wFun σMin; rw [mulVec_mulVec, hLT, one_mulVec]
      have hsol_τ :
          (L * Matrix.diagonal (fun i ↦ d i + σMin * e i) * Lᵀ) *ᵥ (s0 + τ • u) = -g := by
        have hdiag_sum : Matrix.diagonal (fun i ↦ d i + σMin * e i) *ᵥ
            (wFun σMin + τ • Pi.single i_star 1) = h := by
          ext i; rw [mulVec_diagonal]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          dsimp only [wFun]; split_ifs with hz
          · rw [hz, zero_mul, hvanish i hz]
          · rw [Pi.single_eq_of_ne fun heq ↦ hz (by rw [heq, hi_star_zero]), mul_zero, add_zero,
              mul_div_cancel₀ _ hz]
        calc
          (L * Matrix.diagonal (fun i ↦ d i + σMin * e i) * Lᵀ) *ᵥ (s0 + τ • u)
              = L *ᵥ (Matrix.diagonal (fun i ↦ d i + σMin * e i) *ᵥ
                  (wFun σMin + τ • Pi.single i_star 1)) := by
                simp [Matrix.mul_assoc, mulVec_mulVec, mulVec_add, mulVec_smul, ← hLts0, ← hLtu]
          _ = -g := by rw [hdiag_sum]; simp [h, mulVec_neg, mulVec_mulVec, hLTt]
      exact ⟨s0 + τ • u, σMin, hσMin_nonneg, hnorm_τ.le, hsol_τ,
        by rw [hnorm_τ, sub_self, mul_zero], hdiag_nonneg⟩

end ModifiedShiftKKT

/-! ### Concrete `Fin 2` Witnesses -/
section Witnesses
private lemma norm_three_four_eq_five : ‖WithLp.toLp 2 (![(3 : ℝ), 4])‖ = 5 := by
  have hsq : ‖WithLp.toLp 2 (![(3 : ℝ), 4])‖ ^ 2 = 25 := by
    rw [norm_toLp_two_sq]; norm_num [dotProduct, Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 (![(3 : ℝ), 4]))]
private lemma fin2_upper_pair :
    (Matrix.of ![![(1 : ℝ), 0], ![-1, 1]])ᵀ * Matrix.of ![![1, 1], ![0, 1]] = 1 ∧
      diagGramDiag (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) = ![1, 2] := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; rw [diagGramDiag_eq_sum_sq, Fin.sum_univ_two]; fin_cases i <;> simp; norm_num
/-- Concrete `Fin 2` witness for `IsModShiftKKT` with non-diagonal upper-triangular `T`,
`E = diag(1, 2)`, positive `d = ![1, 1]`, `σ⁺ = 1`, `Δ = 5`, and `s⁺ = ![3, 4]`. -/
theorem isModShiftKKT_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let d : Fin 2 → ℝ := ![1, 1]; let g : Fin 2 → ℝ := ![2, -14]
    Lᵀ * T = 1 ∧ T 0 1 ≠ 0 ∧ T 1 0 = 0 ∧
      IsModShiftKKT L d (diagGramDiag T) g 5 ![3, 4] 1 := by
  intro L T d g; obtain ⟨hLT, he⟩ := fin2_upper_pair
  refine ⟨hLT, by simp [T], by simp [T], by norm_num, norm_three_four_eq_five.le, ?_,
    by rw [norm_three_four_eq_five]; norm_num, ?_⟩
  · rw [he]; have hstep : modShiftStep T d (![1, 2]) g 1 = ![3, 4] := by
      ext i; fin_cases i <;> simp [T, d, g, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [← hstep]; exact modShiftStep_solves hLT g fun i ↦ by fin_cases i <;> simp [d]; norm_num
  · rw [he]; intro i; fin_cases i <;> simp [d]; norm_num
/-- Concrete `Fin 2` witness showing that for non-orthogonal upper-triangular `T`,
`E = diag(Tᵀ T)`, and `d > 0`, `s⁺(0) ⬝ᵥ (s⁺)'(0)` can be strictly positive. -/
theorem exists_modShift_pos_inner_deriv_witness :
    ∃ (L T : Matrix (Fin 2) (Fin 2) ℝ) (d g : Fin 2 → ℝ),
      Lᵀ * T = 1 ∧ T 0 1 ≠ 0 ∧ T 1 0 = 0 ∧ (∀ i, 0 < d i) ∧
        0 < dotProduct (modShiftStep T d (diagGramDiag T) g 0)
          (modShiftDeriv T d (diagGramDiag T) g 0) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-2, 1]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let d : Fin 2 → ℝ := ![1, 1]; let g : Fin 2 → ℝ := ![6, -13]
  have hLT : Lᵀ * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, T, Matrix.mul_apply, Fin.sum_univ_two]
  have he : diagGramDiag T = ![1, 5] := by
    ext i; rw [diagGramDiag_eq_sum_sq, Fin.sum_univ_two]; fin_cases i <;> simp [T]; norm_num
  have hstep : modShiftStep T d (diagGramDiag T) g 0 = ![-4, 1] := by
    rw [he]; ext i; fin_cases i <;> simp [T, d, g, mulVec, dotProduct, Fin.sum_univ_two]
    all_goals norm_num
  have hderiv : modShiftDeriv T d (diagGramDiag T) g 0 = ![-4, -5] := by
    rw [he]; ext i; fin_cases i <;> simp [T, d, g, mulVec, dotProduct, Fin.sum_univ_two]
    all_goals norm_num
  refine ⟨L, T, d, g, hLT, by simp [T], by simp [T], fun i ↦ by fin_cases i <;> simp [d], ?_⟩
  rw [hstep, hderiv]; norm_num [dotProduct, Fin.sum_univ_two]
/-- Concrete `Fin 2` witness for `IsModShiftKKT` with genuinely indefinite diagonal `d = ![-1, 2]`
(`¬ (L * diagonal d * Lᵀ).PosSemidef`), non-diagonal `T`, `σ⁺ = 2`, `Δ = 5`, and `s⁺ = ![3, 4]`. -/
theorem isModShiftKKT_indefinite_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let d : Fin 2 → ℝ := ![-1, 2]; let g : Fin 2 → ℝ := ![1, -25]
    Lᵀ * T = 1 ∧ d 0 < 0 ∧ 0 < d 1 ∧ ¬ (L * Matrix.diagonal d * Lᵀ).PosSemidef ∧
      IsModShiftKKT L d (diagGramDiag T) g 5 ![3, 4] 2 := by
  intro L T d g; obtain ⟨hLT, he⟩ := fin2_upper_pair
  have hnot_psd : ¬ (L * Matrix.diagonal d * Lᵀ).PosSemidef := fun hpsd ↦ by
    have hnn : 0 ≤ dotProduct (![(1 : ℝ), 0])
        ((L * Matrix.diagonal d * Lᵀ) *ᵥ (![(1 : ℝ), 0])) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (![(1 : ℝ), 0])
    rw [quad_ldlt_eq] at hnn; norm_num [L, d, mulVec, dotProduct, Fin.sum_univ_two] at hnn
  refine ⟨hLT, by simp [d], by simp [d], hnot_psd, by norm_num, norm_three_four_eq_five.le, ?_,
    by rw [norm_three_four_eq_five]; norm_num, ?_⟩
  · rw [he]; have hstep : modShiftStep T d (![1, 2]) g 2 = ![3, 4] := by
      ext i; fin_cases i <;> simp [T, d, g, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [← hstep]; exact modShiftStep_solves hLT g fun i ↦ by fin_cases i <;> simp [d] <;> norm_num
  · rw [he]; intro i; fin_cases i <;> simp [d]; norm_num
/-- Concrete `Fin 2` witness (`T = 1`, `d = ![1, 1]`, `g = ![-1, 0]`, `Δ = 1`, `σ = 0`) showing
that `1 / (s⁺(σ) ⬝ᵥ s⁺(σ))` has derivative `2` at `0`, whereas `modShiftSecular` has derivative `1`
(`deriv (fun σ ↦ 1 / (s⁺(σ) ⬝ᵥ s⁺(σ))) 0 ≠ deriv (modShiftSecular T d e g 1) 0`). -/
theorem modShift_inv_dotProduct_deriv_ne_secular_deriv :
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1; let d : Fin 2 → ℝ := ![1, 1]
    let e : Fin 2 → ℝ := diagGramDiag T; let g : Fin 2 → ℝ := ![-1, 0]
    let s := modShiftStep T d e g
    HasDerivAt (fun σ ↦ 1 / dotProduct (s σ) (s σ)) 2 0 ∧
      HasDerivAt (modShiftSecular T d e g 1) 1 0 ∧
      deriv (fun σ ↦ 1 / dotProduct (s σ) (s σ)) 0 ≠ deriv (modShiftSecular T d e g 1) 0 := by
  intro T d e g s
  have hden0 : ∀ i, d i + (0 : ℝ) * e i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [d, e, T]
  have hs0 : modShiftStep T d e g 0 = ![1, 0] := by
    ext i; fin_cases i <;> simp [T, d, e, g, mulVec, dotProduct]
  have hd0 : modShiftDeriv T d e g 0 = ![-1, 0] := by
    ext i; fin_cases i <;> simp [T, d, e, g, mulVec, dotProduct]
  have hpi := hasDerivAt_pi.mp (hasDerivAt_modShiftStep T (d := d) (e := e) g hden0)
  have hdot : HasDerivAt (fun σ ↦ dotProduct (s σ) (s σ)) (-2) 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hpi i).mul (hpi i)).congr_deriv
      (by rw [Fin.sum_univ_two, hs0, hd0]; norm_num)
  have hd_inv : HasDerivAt (fun σ ↦ 1 / dotProduct (s σ) (s σ)) 2 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).div hdot (by rw [show s 0 = ![1, 0] from hs0]; norm_num [
      dotProduct, Fin.sum_univ_two])).congr_deriv
      (by rw [show s 0 = ![1, 0] from hs0]; norm_num [dotProduct, Fin.sum_univ_two])
  have hd_sec : HasDerivAt (modShiftSecular T d e g 1) 1 0 :=
    (hasDerivAt_modShiftSecular T g 1 hden0 fun h ↦ by
      have h0 := congrFun h 0; rw [hs0] at h0; norm_num at h0).congr_deriv
      (by rw [hs0, hd0, norm_toLp_two_eq_sqrt]; norm_num [dotProduct, Fin.sum_univ_two])
  exact ⟨hd_inv, hd_sec, by rw [hd_inv.deriv, hd_sec.deriv]; norm_num⟩
end Witnesses
end Papers.arxiv_2312_06884
