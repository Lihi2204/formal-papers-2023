module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuigen Liu, Sebastian Reich, Xin T. Tong,
   "Dropout Ensemble Kalman Inversion for High Dimensional Inverse Problems", arXiv:2308.16784,
   https://arxiv.org/abs/2308.16784, DOI: https://doi.org/10.1137/23m159860x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2308_16784.Defs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Singular-Value Truncation and Reduced-QR Linearization Implementation

Formalization of the singular-value truncation operator, its `L²` operator-norm bound and
Frobenius-norm optimality over the spectral ball `{G | ‖G‖ ≤ M_G}`, and the reduced-QR
implementation of the truncated linearized forward operator in Shuigen Liu, Sebastian Reich, and
Xin T. Tong, *Dropout ensemble Kalman inversion for high dimensional inverse problems*
(`arXiv:2308.16784`, SIAM J. Numer. Anal., 2025).

## Main declarations

- Squared Frobenius norm and singular-value truncation:
  `Papers.arxiv_2308_16784.frobeniusSq`, `Papers.arxiv_2308_16784.frobeniusSq_def`,
  `Papers.arxiv_2308_16784.frobeniusSq_eq_trace_transpose_mul`,
  `Papers.arxiv_2308_16784.svdTrunc`, `Papers.arxiv_2308_16784.svdTrunc_def`,
  `Papers.arxiv_2308_16784.l2_opNorm_svdTrunc_le`,
  `Papers.arxiv_2308_16784.frobeniusSq_sub_svdTrunc_le`.
- Reduced-QR optimality and action identity:
  `Papers.arxiv_2308_16784.reducedQRTruncOp`, `Papers.arxiv_2308_16784.reducedQRTruncOp_def`,
  `Papers.arxiv_2308_16784.l2_opNorm_reducedQRTruncOp_le`,
  `Papers.arxiv_2308_16784.frobeniusSq_sub_reducedQRTruncOp_le`,
  `Papers.arxiv_2308_16784.frobeniusSq_stacked_sub_reducedQRTruncOp_le`,
  `Papers.arxiv_2308_16784.reducedQRTruncOp_mul_eq`,
  `Papers.arxiv_2308_16784.reducedQR_truncation_equiv`.

## Source correspondence

From `DEKI.tex` (`arXiv:2308.16784`):
- Section 2 (`\label{eq:linearize}`, lines 189–199) and Appendix C (`\label{app:linearize}`,
  lines 1286–1328).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_16784

open Finset
open scoped Matrix Matrix.Norms.L2Operator

section FrobeniusAndTruncation

/-- Squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` of a real matrix `A`. -/
def frobeniusSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

lemma frobeniusSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq A = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  unfold frobeniusSq; rfl

/-- Trace representation `frobeniusSq A = (Aᵀ * A).trace`. -/
theorem frobeniusSq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq A = (Aᵀ * A).trace := by
  rw [frobeniusSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma orthogonalGroup_mul_transpose {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : U * Uᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hU

private lemma orthogonalGroup_transpose_mul {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Uᵀ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hU

private lemma frobeniusSq_orthogonal_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq (Uᵀ * A * V) = frobeniusSq A := by
  have hU_mul : U * Uᵀ = 1 := orthogonalGroup_mul_transpose hU
  have hV_mul : V * Vᵀ = 1 := orthogonalGroup_mul_transpose hV
  rw [frobeniusSq_eq_trace_transpose_mul, frobeniusSq_eq_trace_transpose_mul]
  have htr : (Uᵀ * A * V)ᵀ * (Uᵀ * A * V) = Vᵀ * (Aᵀ * A) * V := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Vᵀ * (Aᵀ * U) * (Uᵀ * A * V)
        = Vᵀ * Aᵀ * (U * Uᵀ) * A * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (Aᵀ * A) * V := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace_mul_cycle, hV_mul, Matrix.one_mul]

private lemma l2_opNorm_orthogonal_mul_le {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Uᵀ * A * V‖ ≤ ‖A‖ := by
  have hU' : (Uᵀ)ᵀ * Uᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact orthogonalGroup_mul_transpose hU
  have hV' : (Vᵀ)ᵀ * Vᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact orthogonalGroup_mul_transpose hV
  have h1 : ‖Uᵀ * A * V‖ = ‖A‖ := by
    simpa only [Matrix.transpose_transpose] using l2_opNorm_orth_mul_orth A hV' hU'
  exact h1.le

private lemma abs_apply_le_l2_opNorm {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |B i j| ≤ ‖B‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hvec := B.l2_opNorm_mulVec ej
  rw [hej, mul_one] at hvec
  have hcoord : |B i j| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (B *ᵥ ej.ofLp)‖ := by
    have h := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℝ).symm (B *ᵥ ej.ofLp)) i
    have hmul : (B *ᵥ ej.ofLp) i = B i j := by
      simp [ej, EuclideanSpace.single, Matrix.mulVec_single]
    simpa [Real.norm_eq_abs, hmul] using h
  exact hcoord.trans hvec

/-- Singular-value truncation operator `T_M(A) = U * min(Σ, M) * Vᵀ` constructed from the
canonical full SVD of `A`. -/
noncomputable def svdTrunc {m n : ℕ} (M : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let D := Matrix.canonicalFullSVD A
  (⟨D.U, fun k ↦ min (D.s k) M, D.V⟩ : Matrix.FullSVD m n).eval

lemma svdTrunc_def {m n : ℕ} (M : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    svdTrunc M A =
      let D := Matrix.canonicalFullSVD A
      (⟨D.U, fun k ↦ min (D.s k) M, D.V⟩ : Matrix.FullSVD m n).eval := by
  unfold svdTrunc; rfl

private lemma isFullSVD_svdTrunc {m n : ℕ} {M : ℝ} (hM : 0 ≤ M) (A : Matrix (Fin m) (Fin n) ℝ) :
    let D := Matrix.canonicalFullSVD A
    (⟨D.U, fun k ↦ min (D.s k) M, D.V⟩ : Matrix.FullSVD m n).IsFullSVD (svdTrunc M A) := by
  intro D
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  rw [Matrix.FullSVD.isFullSVD_iff] at hD ⊢
  rcases hD with ⟨hU, hV, hs0, hanti, _⟩
  refine ⟨hU, hV, fun k ↦ le_min (hs0 k) hM, fun i j hij ↦ ?_, svdTrunc_def M A⟩
  exact min_le_min_right M (hanti hij)

/-- The `L²` operator norm of `svdTrunc M A` is bounded by `M` whenever `0 ≤ M`. -/
theorem l2_opNorm_svdTrunc_le {m n : ℕ} {M : ℝ} (hM : 0 ≤ M) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖svdTrunc M A‖ ≤ M := by
  by_cases h0 : 0 < min m n
  · have hSVD := (isFullSVD_svdTrunc hM A).toOrderedThinSVD
    have hnorm := hSVD.singularValues_zero_eq_l2_opNorm h0
    change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (svdTrunc M A))‖ ≤ M
    rw [← hnorm]
    exact min_le_right _ _
  · have hzero : svdTrunc M A = 0 := by
      have hm_or_n : m = 0 ∨ n = 0 := by omega
      ext i j
      rcases hm_or_n with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    rw [hzero, norm_zero]
    exact hM

/-- Frobenius optimality of singular-value truncation: for every `M` and every matrix `B`
with `‖B‖ ≤ M`, `frobeniusSq (A - svdTrunc M A) ≤ frobeniusSq (A - B)`. -/
theorem frobeniusSq_sub_svdTrunc_le {m n : ℕ} {M : ℝ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (hB : ‖B‖ ≤ M) :
    frobeniusSq (A - svdTrunc M A) ≤ frobeniusSq (A - B) := by
  let D := Matrix.canonicalFullSVD A
  let D' : Matrix.FullSVD m n := ⟨D.U, fun k ↦ min (D.s k) M, D.V⟩
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  rw [Matrix.FullSVD.isFullSVD_iff] at hD
  rcases hD with ⟨hU, hV, _, _, hAeq⟩
  have hU' : D.Uᵀ * D.U = 1 := orthogonalGroup_transpose_mul hU
  have hV' : D.Vᵀ * D.V = 1 := orthogonalGroup_transpose_mul hV
  have hrotA : D.Uᵀ * A * D.V = D.sigmaMatrix := by
    rw [hAeq, Matrix.FullSVD.eval_def]
    calc D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
        = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
  have hrotT : D.Uᵀ * svdTrunc M A * D.V = D'.sigmaMatrix := by
    rw [svdTrunc_def]
    change D.Uᵀ * D'.eval * D.V = D'.sigmaMatrix
    rw [Matrix.FullSVD.eval_def]
    calc D.Uᵀ * (D.U * D'.sigmaMatrix * D.Vᵀ) * D.V
        = (D.Uᵀ * D.U) * D'.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D'.sigmaMatrix := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
  let Btilde : Matrix (Fin m) (Fin n) ℝ := D.Uᵀ * B * D.V
  have hBtilde_norm : ‖Btilde‖ ≤ M := (l2_opNorm_orthogonal_mul_le hU hV B).trans hB
  have hLHS : frobeniusSq (A - svdTrunc M A) = frobeniusSq (D.sigmaMatrix - D'.sigmaMatrix) := by
    rw [← frobeniusSq_orthogonal_mul hU hV (A - svdTrunc M A), Matrix.mul_sub, Matrix.sub_mul,
      hrotA, hrotT]
  have hRHS : frobeniusSq (A - B) = frobeniusSq (D.sigmaMatrix - Btilde) := by
    rw [← frobeniusSq_orthogonal_mul hU hV (A - B), Matrix.mul_sub, Matrix.sub_mul, hrotA]
  rw [hLHS, hRHS, frobeniusSq_def, frobeniusSq_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.FullSVD.sigmaMatrix_apply]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceDIte]
    let k : Fin (min m n) := ⟨j.1, Nat.lt_min.2 ⟨hij ▸ i.2, j.2⟩⟩
    change (D.s k - min (D.s k) M) ^ 2 ≤ (D.s k - Btilde i j) ^ 2
    by_cases hle : D.s k ≤ M
    · rw [min_eq_left hle, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [min_eq_right (le_of_not_ge hle)]
      have hBij : Btilde i j ≤ M := (le_abs_self _).trans
        ((abs_apply_le_l2_opNorm Btilde i j).trans hBtilde_norm)
      have hdiff1 : 0 ≤ D.s k - M := by linarith
      have hdiff2 : D.s k - M ≤ D.s k - Btilde i j := by linarith
      nlinarith
  · simp only [hij, ↓reduceDIte, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

end FrobeniusAndTruncation

section ReducedQRTruncation

/-- Reduced-QR truncated linear operator `G_n = W * svdTrunc M_G K * Vᵀ`. -/
noncomputable def reducedQRTruncOp {d_y d_u r' r : ℕ} (M_G : ℝ)
    (W : Matrix (Fin d_y) (Fin r') ℝ) (K : Matrix (Fin r') (Fin r) ℝ)
    (V : Matrix (Fin d_u) (Fin r) ℝ) : Matrix (Fin d_y) (Fin d_u) ℝ :=
  W * svdTrunc M_G K * Vᵀ

lemma reducedQRTruncOp_def {d_y d_u r' r : ℕ} (M_G : ℝ)
    (W : Matrix (Fin d_y) (Fin r') ℝ) (K : Matrix (Fin r') (Fin r) ℝ)
    (V : Matrix (Fin d_u) (Fin r) ℝ) :
    reducedQRTruncOp M_G W K V = W * svdTrunc M_G K * Vᵀ := by
  unfold reducedQRTruncOp; rfl

/-- Spectral feasibility of the reduced-QR truncated operator: when `W` and `V` have orthonormal
columns and `0 ≤ M_G`, `‖reducedQRTruncOp M_G W K V‖ ≤ M_G`. -/
theorem l2_opNorm_reducedQRTruncOp_le {d_y d_u r' r : ℕ} {M_G : ℝ} (hM : 0 ≤ M_G)
    {W : Matrix (Fin d_y) (Fin r') ℝ} {V : Matrix (Fin d_u) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) (hV : Vᵀ * V = 1) (K : Matrix (Fin r') (Fin r) ℝ) :
    ‖reducedQRTruncOp M_G W K V‖ ≤ M_G := by
  rw [reducedQRTruncOp_def, l2_opNorm_orth_mul_orth (svdTrunc M_G K) hV hW]
  exact l2_opNorm_svdTrunc_le hM K

private lemma frobeniusSq_orth_mul_orth {d_y d_u r' r : ℕ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {V : Matrix (Fin d_u) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) (hV : Vᵀ * V = 1) (A : Matrix (Fin r') (Fin r) ℝ) :
    frobeniusSq (W * A * Vᵀ) = frobeniusSq A := by
  rw [frobeniusSq_eq_trace_transpose_mul, frobeniusSq_eq_trace_transpose_mul]
  have hmul : (W * A * Vᵀ)ᵀ * (W * A * Vᵀ) = V * (Aᵀ * A) * Vᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc V * (Aᵀ * Wᵀ) * (W * A * Vᵀ)
        = V * Aᵀ * (Wᵀ * W) * A * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Aᵀ * A) * Vᵀ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

private lemma l2_opNorm_orth_transpose_mul_le {d_y d_u r' r : ℕ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {V : Matrix (Fin d_u) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) (hV : Vᵀ * V = 1) (G : Matrix (Fin d_y) (Fin d_u) ℝ) :
    ‖Wᵀ * G * V‖ ≤ ‖G‖ := by
  have hWnorm : ‖Wᵀ‖ ≤ 1 := by
    have hsq : ‖W‖ ^ 2 = ‖(1 : Matrix (Fin r') (Fin r') ℝ)‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self W,
        Matrix.conjTranspose_eq_transpose_of_trivial, hW]
    have h1 : ‖W‖ ^ 2 ≤ 1 := hsq.le.trans Matrix.l2_opNorm_one_le
    have hWle : ‖W‖ ≤ 1 := by nlinarith [norm_nonneg W]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose W).le.trans hWle
  have hVnorm : ‖V‖ ≤ 1 := by
    have hsq : ‖V‖ ^ 2 = ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self V,
        Matrix.conjTranspose_eq_transpose_of_trivial, hV]
    have h1 : ‖V‖ ^ 2 ≤ 1 := hsq.le.trans Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg V]
  calc ‖Wᵀ * G * V‖
      ≤ ‖Wᵀ * G‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Wᵀ‖ * ‖G‖) * ‖V‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg V)
    _ ≤ (1 * ‖G‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hWnorm (norm_nonneg G)) hVnorm
          (norm_nonneg V) (by positivity)
    _ = ‖G‖ := by ring

private lemma frobeniusSq_pythagoras_orth_proj {d_y d_u r' r : ℕ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {V : Matrix (Fin d_u) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) (hV : Vᵀ * V = 1)
    (K : Matrix (Fin r') (Fin r) ℝ) (G : Matrix (Fin d_y) (Fin d_u) ℝ) :
    frobeniusSq (K - Wᵀ * G * V) ≤ frobeniusSq (W * K * Vᵀ - G) := by
  let P : Matrix (Fin d_y) (Fin d_u) ℝ := W * (Wᵀ * G * V) * Vᵀ
  let X : Matrix (Fin d_y) (Fin d_u) ℝ := W * (K - Wᵀ * G * V) * Vᵀ
  let Y : Matrix (Fin d_y) (Fin d_u) ℝ := P - G
  have hsplit : W * K * Vᵀ - G = X + Y := by
    simp only [X, Y, P, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hcross : (Xᵀ * Y).trace = 0 := by
    have hXY : Xᵀ * Y = V * (K - Wᵀ * G * V)ᵀ * (Wᵀ * (P - G)) := by
      simp only [X, Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hmid : (Wᵀ * (P - G)) * V = 0 := by
      simp only [P, Matrix.mul_sub, Matrix.sub_mul]
      calc Wᵀ * (W * (Wᵀ * G * V) * Vᵀ) * V - Wᵀ * G * V
          = (Wᵀ * W) * (Wᵀ * G * V) * (Vᵀ * V) - Wᵀ * G * V := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hW, hV, Matrix.one_mul, Matrix.mul_one, sub_self]
    rw [hXY, Matrix.trace_mul_cycle, hmid, Matrix.zero_mul, Matrix.trace_zero]
  have hcross' : (Yᵀ * X).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hcross]
  have hexpand : frobeniusSq (X + Y) = frobeniusSq X + frobeniusSq Y := by
    rw [frobeniusSq_eq_trace_transpose_mul, frobeniusSq_eq_trace_transpose_mul,
      frobeniusSq_eq_trace_transpose_mul, Matrix.transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      hcross, hcross']
    ring
  have hY_nonneg : 0 ≤ frobeniusSq Y := by
    rw [frobeniusSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hsplit, hexpand, frobeniusSq_orth_mul_orth hW hV]
  linarith

/-- Frobenius-norm optimality of `reducedQRTruncOp M_G W K V` over the spectral ball
`{G | ‖G‖ ≤ M_G}`: for orthonormal-column factors `W, V` and any `G` with `‖G‖ ≤ M_G`,
`frobeniusSq (W * K * Vᵀ - reducedQRTruncOp M_G W K V) ≤ frobeniusSq (W * K * Vᵀ - G)`. -/
theorem frobeniusSq_sub_reducedQRTruncOp_le {d_y d_u r' r : ℕ} {M_G : ℝ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {V : Matrix (Fin d_u) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) (hV : Vᵀ * V = 1) (K : Matrix (Fin r') (Fin r) ℝ)
    {G : Matrix (Fin d_y) (Fin d_u) ℝ} (hG : ‖G‖ ≤ M_G) :
    frobeniusSq (W * K * Vᵀ - reducedQRTruncOp M_G W K V) ≤ frobeniusSq (W * K * Vᵀ - G) := by
  have hLHS : frobeniusSq (W * K * Vᵀ - reducedQRTruncOp M_G W K V) =
      frobeniusSq (K - svdTrunc M_G K) := by
    rw [reducedQRTruncOp_def, ← frobeniusSq_orth_mul_orth hW hV (K - svdTrunc M_G K)]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hWGV : ‖Wᵀ * G * V‖ ≤ M_G := (l2_opNorm_orth_transpose_mul_le hW hV G).trans hG
  rw [hLHS]
  exact (frobeniusSq_sub_svdTrunc_le K (Wᵀ * G * V) hWGV).trans
    (frobeniusSq_pythagoras_orth_proj hW hV K G)

/-- Block-stacked Frobenius optimality corresponding to the truncated linearization optimization
problem: stacking any lower block `A_u` against `C0InvSqrt` preserves optimality of
`reducedQRTruncOp M_G W K V` over `{G | ‖G‖ ≤ M_G}`. -/
theorem frobeniusSq_stacked_sub_reducedQRTruncOp_le {d_y d_u r' r : ℕ} {M_G : ℝ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {V : Matrix (Fin d_u) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) (hV : Vᵀ * V = 1) (K : Matrix (Fin r') (Fin r) ℝ)
    (A_u C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ)
    {G : Matrix (Fin d_y) (Fin d_u) ℝ} (hG : ‖G‖ ≤ M_G) :
    let stack : Matrix (Fin d_y) (Fin d_u) ℝ → Matrix (Fin d_u) (Fin d_u) ℝ →
        Matrix (Fin (d_y + d_u)) (Fin d_u) ℝ :=
      fun X Y ↦ Matrix.of fun i j ↦ Fin.append (fun a ↦ X a j) (fun b ↦ Y b j) i
    frobeniusSq (stack (W * K * Vᵀ) A_u - stack (reducedQRTruncOp M_G W K V) C0InvSqrt) ≤
      frobeniusSq (stack (W * K * Vᵀ) A_u - stack G C0InvSqrt) := by
  intro stack
  have hstack_sq : ∀ X : Matrix (Fin d_y) (Fin d_u) ℝ,
      frobeniusSq (stack (W * K * Vᵀ) A_u - stack X C0InvSqrt) =
        frobeniusSq (W * K * Vᵀ - X) + frobeniusSq (A_u - C0InvSqrt) := fun X ↦ by
    simp only [frobeniusSq_def, Matrix.sub_apply, stack, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.append_right]
  rw [hstack_sq, hstack_sq]
  linarith [frobeniusSq_sub_reducedQRTruncOp_le hW hV K hG]

/-- Reduced-cost action identity for the truncated linear operator on `T = V * Q`:
`reducedQRTruncOp M_G W K V * (V * Q) = W * svdTrunc M_G K * Q`. -/
theorem reducedQRTruncOp_mul_eq {d_y d_u r' r J : ℕ} (M_G : ℝ)
    (W : Matrix (Fin d_y) (Fin r') ℝ) (K : Matrix (Fin r') (Fin r) ℝ)
    {V : Matrix (Fin d_u) (Fin r) ℝ} (hV : Vᵀ * V = 1) (Q : Matrix (Fin r) (Fin J) ℝ) :
    reducedQRTruncOp M_G W K V * (V * Q) = W * svdTrunc M_G K * Q := by
  rw [reducedQRTruncOp_def]
  calc W * svdTrunc M_G K * Vᵀ * (V * Q)
      = W * svdTrunc M_G K * (Vᵀ * V) * Q := by simp only [Matrix.mul_assoc]
    _ = W * svdTrunc M_G K * Q := by rw [hV, Matrix.mul_one]

/-- End-to-end reduced-QR singular-value truncation equivalence for `T = V * Q` and `Y = W * R`
with orthonormal columns `V, W`, invertible `Λ = Q * Qᵀ`, and `2 ≤ J`:
1. `C_n^{yu} (C_n^{uu})^\dagger = W * K * Vᵀ` with `K = R * Qᵀ * (Q * Qᵀ)⁻¹`,
2. `‖G_opt‖ ≤ M_G` for `G_opt = reducedQRTruncOp M_G W K V`,
3. `G_opt` minimizes `frobeniusSq (C_n^{yu} (C_n^{uu})^\dagger - G)` over `{G | ‖G‖ ≤ M_G}`, and
4. `G_opt * T = W * svdTrunc M_G K * Q`. -/
theorem reducedQR_truncation_equiv {d_y d_u J r r' : ℕ} (hJ : 2 ≤ J) {M_G : ℝ} (hM : 0 ≤ M_G)
    {T : Matrix (Fin d_u) (Fin J) ℝ} {Y : Matrix (Fin d_y) (Fin J) ℝ}
    {V : Matrix (Fin d_u) (Fin r) ℝ} {Q : Matrix (Fin r) (Fin J) ℝ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {R : Matrix (Fin r') (Fin J) ℝ}
    (hT : T = V * Q) (hY : Y = W * R) (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1)
    (hQ : IsUnit (Q * Qᵀ)) :
    let K : Matrix (Fin r') (Fin r) ℝ := R * Qᵀ * (Q * Qᵀ)⁻¹
    let C_yu_pinv : Matrix (Fin d_y) (Fin d_u) ℝ :=
      ((J : ℝ) - 1)⁻¹ • (Y * Tᵀ) * (((J : ℝ) - 1)⁻¹ • (T * Tᵀ)).covariancePseudoInverse
    let G_opt : Matrix (Fin d_y) (Fin d_u) ℝ := reducedQRTruncOp M_G W K V
    C_yu_pinv = W * K * Vᵀ ∧
    ‖G_opt‖ ≤ M_G ∧
    (∀ G : Matrix (Fin d_y) (Fin d_u) ℝ, ‖G‖ ≤ M_G →
      frobeniusSq (C_yu_pinv - G_opt) ≤ frobeniusSq (C_yu_pinv - G)) ∧
    G_opt * T = W * svdTrunc M_G K * Q := by
  intro K C_yu_pinv G_opt
  have hpinv : C_yu_pinv = W * K * Vᵀ := reduced_qr_pseudoinverse_eq hJ hT hY hV hQ
  refine ⟨hpinv, l2_opNorm_reducedQRTruncOp_le hM hW hV K, fun G hG ↦ ?_,
    hT ▸ reducedQRTruncOp_mul_eq M_G W K hV Q⟩
  rw [hpinv]
  exact frobeniusSq_sub_reducedQRTruncOp_le hW hV K hG

end ReducedQRTruncation

end Papers.arxiv_2308_16784
