module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.Dependence.DistanceCorrelation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2303_04323.Kinematics

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Geometry-Informed Dynamic Mode Decomposition (giDMD)

This module formalizes the data-driven operator-learning framework of geometry-informed dynamic mode
decomposition (giDMD) from Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`),
covering DMD with control (DMDc), augmented geometric snapshot trajectories for Kresling origami
chains, $\ell_0$-regularized sparse regression via sequential thresholded least squares (STLSQ),
singular-value regime diagnostics, autonomous stability vs. blow-up, and distance correlation
between logarithmic singular values and Lyapunov exponents.

## Main declarations

* **DMDc & least squares**: `Papers.arxiv_2303_04323.ControlTrajectory`,
  `Papers.arxiv_2303_04323.ControlTrajectory.dmdCPredict`,
  `Papers.arxiv_2303_04323.ControlTrajectory.dmdCLsqOp`,
  `Papers.arxiv_2303_04323.ControlTrajectory.dmdCLsqA`,
  `Papers.arxiv_2303_04323.ControlTrajectory.dmdCLsqB`,
  `Papers.arxiv_2303_04323.ControlTrajectory.dmdC_step_iff_matrix`,
  `Papers.arxiv_2303_04323.ControlTrajectory.frobenius_norm_sub_dmdCLsqOp_le`,
  `Papers.arxiv_2303_04323.ControlTrajectory.frobenius_norm_dmdCLsqOp_le`.
* **giDMD & Kresling chain**: `Papers.arxiv_2303_04323.GiDmdTrajectory`,
  `Papers.arxiv_2303_04323.GiDmdTrajectory.diffMat`,
  `Papers.arxiv_2303_04323.GiDmdTrajectory.controlMat`,
  `Papers.arxiv_2303_04323.GiDmdTrajectory.giDmd_step_iff_diffMat`,
  `Papers.arxiv_2303_04323.GiDmdTrajectory.ofKreslingChain`.
* **Relative $L^2$ error & nonlinear separation**: `Papers.arxiv_2303_04323.relativeL2Error`,
  `Papers.arxiv_2303_04323.relativeL2Error_eq_zero_iff`,
  `Papers.arxiv_2303_04323.kreslingControlTraj`,
  `Papers.arxiv_2303_04323.kreslingGiDmdTraj`,
  `Papers.arxiv_2303_04323.dmdC_pos_relativeL2Error_kresling`,
  `Papers.arxiv_2303_04323.dmdC_dmdCLsq_pos_relativeL2Error_kresling`,
  `Papers.arxiv_2303_04323.giDmd_exact_kresling`.
* **$\ell_0$ objective & STLSQ**: `Papers.arxiv_2303_04323.l0Norm`,
  `Papers.arxiv_2303_04323.giDmdObjective`,
  `Papers.arxiv_2303_04323.frobenius_norm_sub_mul_sq_eq_sum_rows`,
  `Papers.arxiv_2303_04323.giDmdLeastSquaresFit`,
  `Papers.arxiv_2303_04323.giDmdLeastSquaresFit_eq_mul_pinv`,
  `Papers.arxiv_2303_04323.frobenius_norm_sub_giDmdLeastSquaresFit_le`,
  `Papers.arxiv_2303_04323.frobenius_norm_giDmdLeastSquaresFit_le`,
  `Papers.arxiv_2303_04323.thresholdMask`,
  `Papers.arxiv_2303_04323.maskedRowMat`, `Papers.arxiv_2303_04323.maskedRefit`,
  `Papers.arxiv_2303_04323.stlsqIter`,
  `Papers.arxiv_2303_04323.stlsqMask_subset`, `Papers.arxiv_2303_04323.stlsq_terminates`,
  `Papers.arxiv_2303_04323.stlsq_exact_recovery`.
* **Singular values, stability & distance correlation**:
  `Papers.arxiv_2303_04323.giDmdSingularValue`,
  `Papers.arxiv_2303_04323.giDmdSingularValue_orthogonal_mul`,
  `Papers.arxiv_2303_04323.giDmdSingularValue_mul_orthogonal`,
  `Papers.arxiv_2303_04323.sum_sq_giDmdSingularValue_eq_frobenius_norm_sq`,
  `Papers.arxiv_2303_04323.giDmdSingularValue_eq_zero_of_rank_le`,
  `Papers.arxiv_2303_04323.rank_le_of_col_support_subset`,
  `Papers.arxiv_2303_04323.giDmdSingularValue_eq_zero_of_col_support_subset`,
  `Papers.arxiv_2303_04323.autonomous_eigenvector_blowup`,
  `Papers.arxiv_2303_04323.autonomous_contraction_tendsto_zero`,
  `Papers.arxiv_2303_04323.giDmd_autonomous_blowup`,
  `Papers.arxiv_2303_04323.giDmd_autonomous_contraction`,
  `Papers.arxiv_2303_04323.giDmdLogSingularDistCorr`,
  `Papers.arxiv_2303_04323.giDmdLogSingularDistCorr_logb_eq`,
  `Papers.arxiv_2303_04323.giDmdLogSingularDistCorr_scale_shift`,
  `Papers.arxiv_2303_04323.giDmdLogSingularDistCorr_eq_one_of_exp_law`.

## Source correspondence (`arXiv:2303.04323v1`)

* Section II (Eq. (5), DMDc): `ControlTrajectory`, `dmdCPredict`, `dmdCStateMat`,
  `dmdCNextMat`, `dmdCCtrlMat`, `dmdCStackedMat`, `dmdC_step_iff_matrix`, `dmdCLsqOp`, `dmdCLsqA`,
  `dmdCLsqB`, `isLeastSquaresSol_dmdCLsqOp_row`, `frobenius_norm_sub_dmdCLsqOp_le`,
  `frobenius_norm_dmdCLsqOp_le`.
* Section II (Eqs. (6)–(9), Fig. 1(b), giDMD): `GiDmdTrajectory`, `ofKreslingChain`, `stateMat`,
  `nextStateMat`, `diffMat`, `controlMat`, `giDmd_step_iff_diff`, `giDmd_diff_iff_matrix`,
  `giDmd_matrix_iff_diffMat`, `giDmd_step_iff_diffMat`.
* Section II (Eq. (10) & STLSQ): `l0Norm`, `giDmdObjective`,
  `frobenius_norm_sub_mul_sq_eq_sum_rows`, `giDmdLeastSquaresFit`,
  `isLeastSquaresSol_giDmdLeastSquaresFit_row`, `giDmdLeastSquaresFit_eq_mul_pinv`,
  `frobenius_norm_sub_giDmdLeastSquaresFit_le`, `frobenius_norm_giDmdLeastSquaresFit_le`,
  `thresholdMask`, `maskedRowMat`, `maskedRefit`, `isLeastSquaresSol_maskedRefit_row`,
  `stlsqStep`, `stlsqMaskStep`, `stlsqIter`, `stlsqMask_subset`, `stlsq_terminates`,
  `stlsq_exact_recovery`.
* Section II (relative $L^2$ error, minimal 4-snapshot kinematic witness; see
  `GiDMDForcedFeedback` for the forced `5 Hz` `paperTrussCell` truss simulation):
  `relativeL2Error`, `kreslingControlTraj`, `kreslingGiDmdTraj`,
  `dmdC_pos_relativeL2Error_kresling`, `dmdC_dmdCLsq_pos_relativeL2Error_kresling`,
  `giDmd_exact_kresling`.
* Section III (Fig. 3(a)–(c)) & Appendices B–C: `giDmdSingularValue`, `giDmdSingularValue_nonneg`,
  `giDmdSingularValue_antitone`, `giDmdSingularValue_orthogonal_mul`,
  `giDmdSingularValue_mul_orthogonal`, `sum_sq_giDmdSingularValue_eq_frobenius_norm_sq`,
  `giDmdSingularValue_eq_zero_of_rank_le`, `rank_le_of_col_support_subset`,
  `giDmdSingularValue_eq_zero_of_col_support_subset`, `rank_le_of_row_support_subset`,
  `giDmdSingularValue_eq_zero_of_row_support_subset`.
* Section IV (Fig. 4–5; linear autonomous specialization, with the full nonlinear
  geometric-control feedback loop in `GiDMDForcedFeedback`): `autonomous_eigenvector_blowup`,
  `autonomous_toEuclideanLin_eigenvector_blowup`, `autonomous_contraction_tendsto_zero`,
  `giDmd_autonomous_blowup`, `giDmd_autonomous_contraction`, `giDmdLogSingularDistCorr`,
  `giDmdLogSingularDistCorr_mem_Icc`, `giDmdLogSingularDistCorr_logb_eq`,
  `giDmdLogSingularDistCorr_scale_shift`, `giDmdLogSingularDistCorr_eq_one_of_exp_law`,
  `giDmdLogSingularDistCorr_separation_finThree`.

## Formalization Notes

Minor notational typos in `arXiv:2303.04323v1`: Section II (after Eq. (9)) writes "$m$ control
variables" instead of "$l$ control variables" for `Y ∈ ℝ^{l × (T - 1)}`, and Section V writes
`S = X - X'` in prose instead of `S = X' - X` from Eqs. (8)–(9); this formalization uses `l`
control variables and `S = X' - X` consistently.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_04323

/-! ### Private Frobenius, Row-Least-Squares, and Pseudoinverse Helpers -/

section PrivateHelpers

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_rows {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma toEuclideanLin_transpose_row_eq {m l T' : Type*}
    [Fintype l] [DecidableEq l] (K : Matrix m l ℝ) (Y : Matrix l T' ℝ) (i : m) :
    (Yᵀ).toEuclideanLin (WithLp.toLp 2 (K i)) = WithLp.toLp 2 ((K * Y) i) := by
  ext t
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, mul_comm (Y _ t) (K i _)]

private lemma transpose_pinv_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ((Aᵀ).pinv)ᵀ = A.pinv := by
  have h : (Aᵀ).pinv = (A.pinv)ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose A
  rw [h, Matrix.transpose_transpose]

private lemma mul_pinv_transpose_row_eq {m l T' : Type*} [Fintype l] [Fintype T'] [DecidableEq T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (i : m) :
    WithLp.toLp 2 ((S * ((Yᵀ).pinv)ᵀ) i) = (Yᵀ).pinv.toEuclideanLin (WithLp.toLp 2 (S i)) := by
  ext j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm (S i _)]
  rfl

private lemma frobenius_norm_le_of_row_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (h : ∀ i : m, ‖WithLp.toLp 2 (A i)‖ ≤ ‖WithLp.toLp 2 (B i)‖) :
    ‖A‖ ≤ ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2

private lemma row_sub_mul_norm_eq {m l T' : Type*} [Fintype l] [DecidableEq l] [Fintype T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K : Matrix m l ℝ) (i : m) :
    ‖WithLp.toLp 2 ((S - K * Y) i)‖ =
      ‖(Yᵀ).toEuclideanLin (WithLp.toLp 2 (K i)) - WithLp.toLp 2 (S i)‖ := by
  have h : WithLp.toLp 2 ((S - K * Y) i) =
      -((Yᵀ).toEuclideanLin (WithLp.toLp 2 (K i)) - WithLp.toLp 2 (S i)) := by
    rw [toEuclideanLin_transpose_row_eq]; ext t; simp [Matrix.sub_apply]
  rw [h, norm_neg]

private lemma frobenius_lsq_residual_min {m l T' : Type*}
    [Fintype m] [Fintype l] [Fintype T'] [DecidableEq T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K₀ : Matrix m l ℝ)
    (hK₀ : ∀ i : m, WithLp.toLp 2 (K₀ i) = (Yᵀ).pinv.toEuclideanLin (WithLp.toLp 2 (S i)))
    (K : Matrix m l ℝ) : ‖S - K₀ * Y‖ ≤ ‖S - K * Y‖ := by
  classical
  refine frobenius_norm_le_of_row_norm_le _ _ fun i ↦ ?_
  rw [row_sub_mul_norm_eq, row_sub_mul_norm_eq, hK₀ i]
  exact Matrix.isLeastSquaresSol_pinv (Yᵀ) _ (WithLp.toLp 2 (K i))

private lemma frobenius_lsq_norm_min {m l T' : Type*}
    [Fintype m] [Fintype l] [Fintype T'] [DecidableEq T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K₀ : Matrix m l ℝ)
    (hK₀ : ∀ i : m, WithLp.toLp 2 (K₀ i) = (Yᵀ).pinv.toEuclideanLin (WithLp.toLp 2 (S i)))
    {K : Matrix m l ℝ} (hK : ‖S - K * Y‖ ≤ ‖S - K₀ * Y‖) :
    ‖K₀‖ ≤ ‖K‖ ∧ (‖K‖ = ‖K₀‖ → K = K₀) := by
  classical
  have hls₀ : ∀ i : m,
      (Yᵀ).IsLeastSquaresSol (WithLp.toLp 2 (S i)) (WithLp.toLp 2 (K₀ i)) := fun i ↦ by
    rw [hK₀ i]; exact Matrix.isLeastSquaresSol_pinv (Yᵀ) _
  have hsq : ∑ j : m, ‖WithLp.toLp 2 ((S - K * Y) j)‖ ^ 2 ≤
      ∑ j : m, ‖WithLp.toLp 2 ((S - K₀ * Y) j)‖ ^ 2 := by
    rw [← frobenius_norm_sq_eq_sum_rows, ← frobenius_norm_sq_eq_sum_rows]
    exact pow_le_pow_left₀ (norm_nonneg _) hK 2
  have hrow_ls : ∀ i : m,
      (Yᵀ).IsLeastSquaresSol (WithLp.toLp 2 (S i)) (WithLp.toLp 2 (K i)) := fun i ↦ by
    have hle : ∀ j ∈ (Finset.univ : Finset m),
        ‖WithLp.toLp 2 ((S - K₀ * Y) j)‖ ^ 2 ≤ ‖WithLp.toLp 2 ((S - K * Y) j)‖ ^ 2 := fun j _ ↦ by
      rw [row_sub_mul_norm_eq, row_sub_mul_norm_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hls₀ j) (WithLp.toLp 2 (K j))) 2
    have hzero : ∑ j : m,
        (‖WithLp.toLp 2 ((S - K * Y) j)‖ ^ 2 - ‖WithLp.toLp 2 ((S - K₀ * Y) j)‖ ^ 2) = 0 :=
      le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
        (Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr (hle j hj))
    have heq := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj ↦ sub_nonneg.mpr (hle j hj))).mp hzero i (Finset.mem_univ i))
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
    rw [row_sub_mul_norm_eq, row_sub_mul_norm_eq] at hnorm
    rw [Matrix.isLeastSquaresSol_iff]; intro y; rw [hnorm]; exact (hls₀ i) y
  have hnorm_row : ∀ i : m, ‖WithLp.toLp 2 (K₀ i)‖ ≤ ‖WithLp.toLp 2 (K i)‖ := fun i ↦ by
    rw [hK₀ i]; exact Matrix.norm_pinv_toEuclideanLin_le (hrow_ls i)
  refine ⟨frobenius_norm_le_of_row_norm_le _ _ hnorm_row, fun heq ↦ ?_⟩
  have hsq_n : ∑ i : m, (‖WithLp.toLp 2 (K i)‖ ^ 2 - ‖WithLp.toLp 2 (K₀ i)‖ ^ 2) = 0 := by
    have hp : ‖K‖ ^ 2 = ‖K₀‖ ^ 2 := by rw [heq]
    rw [frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows] at hp
    rw [Finset.sum_sub_distrib, hp, sub_self]
  ext i j
  have hnn : ∀ r ∈ (Finset.univ : Finset m),
      0 ≤ ‖WithLp.toLp 2 (K r)‖ ^ 2 - ‖WithLp.toLp 2 (K₀ r)‖ ^ 2 :=
    fun r _ ↦ sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hnorm_row r) 2)
  have hreq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsq_n i (Finset.mem_univ i)))
  have hvec : WithLp.toLp 2 (K i) = WithLp.toLp 2 (K₀ i) := by
    rw [hK₀ i]; exact (Matrix.norm_eq_norm_pinv_iff_eq (hrow_ls i)).mp (by simpa [hK₀ i] using hreq)
  exact congrArg (fun v : EuclideanSpace ℝ l ↦ v j) hvec

private lemma pinv_row_zero_of_col_zero {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (j : n) (hj : ∀ t : m, M t j = 0) (b : m → ℝ) :
    (M.pinv *ᵥ b) j = 0 := by
  have hpinv : M.pinv = Mᵀ * (M.pinv)ᵀ * M.pinv := by
    calc M.pinv = (M.pinv * M) * M.pinv := (Matrix.pinv_mul_self_mul_pinv M).symm
      _ = (M.pinv * M)ᴴ * M.pinv := by rw [(Matrix.isHermitian_pinv_mul M).eq]
      _ = Mᴴ * (M.pinv)ᴴ * M.pinv := by rw [Matrix.conjTranspose_mul]
      _ = Mᵀ * (M.pinv)ᵀ * M.pinv := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hrow : ∀ k : m, M.pinv j k = 0 := fun k ↦ by
    conv_lhs => rw [hpinv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hj]
    simp
  exact Finset.sum_eq_zero fun k _ ↦ by
    dsimp only
    rw [hrow k, zero_mul]

end PrivateHelpers

/-! ### 1. DMDc Snapshot Formulation and Least-Squares Fit (Eq. 5) -/

section DMDc

/-- Discrete-time control trajectory with `T + 1` displacement snapshots in `ℝ^p` and `T` control
inputs in `ℝ^q`. -/
@[ext]
structure ControlTrajectory (p q T : ℕ) where
  /-- System displacement snapshots `d_0, d_1, …, d_T` in `EuclideanSpace ℝ (Fin p)`. -/
  displacements : Fin (T + 1) → EuclideanSpace ℝ (Fin p)
  /-- Control input snapshots `d^c_0, d^c_1, …, d^c_{T - 1}` in `EuclideanSpace ℝ (Fin q)`. -/
  controls : Fin T → EuclideanSpace ℝ (Fin q)

namespace ControlTrajectory

variable {p q T : ℕ}

/-- One-step DMDc prediction `A d_t + B d^c_t` from Eq. (5). -/
noncomputable def dmdCPredict (traj : ControlTrajectory p q T)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (t : Fin T) :
    EuclideanSpace ℝ (Fin p) :=
  A.toEuclideanLin (traj.displacements t.castSucc) + B.toEuclideanLin (traj.controls t)

/-- Definitional formula for `ControlTrajectory.dmdCPredict`. -/
theorem dmdCPredict_def (traj : ControlTrajectory p q T)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (t : Fin T) :
    traj.dmdCPredict A B t =
      A.toEuclideanLin (traj.displacements t.castSucc) + B.toEuclideanLin (traj.controls t) := by
  have _ := traj.displacements; rw [dmdCPredict]

/-- Current displacement snapshot matrix `D ∈ ℝ^{p × T}` whose columns are `d_0, …, d_{T - 1}`. -/
def dmdCStateMat (traj : ControlTrajectory p q T) : Matrix (Fin p) (Fin T) ℝ :=
  Matrix.of fun i t ↦ traj.displacements t.castSucc i

@[simp] theorem dmdCStateMat_apply (traj : ControlTrajectory p q T) (i : Fin p) (t : Fin T) :
    traj.dmdCStateMat i t = traj.displacements t.castSucc i := by
  have _ := traj.displacements; rw [dmdCStateMat, Matrix.of_apply]

/-- Shifted displacement snapshot matrix `D' ∈ ℝ^{p × T}` whose columns are `d_1, …, d_T`. -/
def dmdCNextMat (traj : ControlTrajectory p q T) : Matrix (Fin p) (Fin T) ℝ :=
  Matrix.of fun i t ↦ traj.displacements t.succ i

@[simp] theorem dmdCNextMat_apply (traj : ControlTrajectory p q T) (i : Fin p) (t : Fin T) :
    traj.dmdCNextMat i t = traj.displacements t.succ i := by
  have _ := traj.displacements; rw [dmdCNextMat, Matrix.of_apply]

/-- Control snapshot matrix `D^c ∈ ℝ^{q × T}` whose columns are `d^c_0, …, d^c_{T - 1}`. -/
def dmdCCtrlMat (traj : ControlTrajectory p q T) : Matrix (Fin q) (Fin T) ℝ :=
  Matrix.of fun j t ↦ traj.controls t j

@[simp] theorem dmdCCtrlMat_apply (traj : ControlTrajectory p q T) (j : Fin q) (t : Fin T) :
    traj.dmdCCtrlMat j t = traj.controls t j := by
  have _ := traj.controls; rw [dmdCCtrlMat, Matrix.of_apply]

/-- Stacked DMDc data matrix `Ω = [D; D^c] ∈ ℝ^{(p ⊕ q) × T}`. -/
def dmdCStackedMat (traj : ControlTrajectory p q T) : Matrix (Fin p ⊕ Fin q) (Fin T) ℝ :=
  Matrix.fromRows traj.dmdCStateMat traj.dmdCCtrlMat

@[simp] theorem dmdCStackedMat_apply_inl (traj : ControlTrajectory p q T) (i : Fin p) (t : Fin T) :
    traj.dmdCStackedMat (Sum.inl i) t = traj.displacements t.castSucc i := by
  have _ := traj.displacements; simp [dmdCStackedMat]

@[simp] theorem dmdCStackedMat_apply_inr (traj : ControlTrajectory p q T) (j : Fin q) (t : Fin T) :
    traj.dmdCStackedMat (Sum.inr j) t = traj.controls t j := by
  have _ := traj.controls; simp [dmdCStackedMat]

/-- Exact equivalence between the time-step DMDc relation `d_{t+1} = A d_t + B d^c_t` and the
matrix equation `D' = [A B] * Ω`. -/
theorem dmdC_step_iff_matrix (traj : ControlTrajectory p q T)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    (∀ t : Fin T, traj.displacements t.succ = traj.dmdCPredict A B t) ↔
      traj.dmdCNextMat = Matrix.fromCols A B * traj.dmdCStackedMat := by
  have _ := traj.displacements; rw [dmdCStackedMat, Matrix.fromCols_mul_fromRows]
  constructor
  · intro h; ext i t
    simpa [dmdCPredict_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) (h t)
  · intro h t; ext i
    simpa [dmdCPredict_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] using congrArg (fun M : Matrix (Fin p) (Fin T) ℝ ↦ M i t) h

/-- Minimum-norm Frobenius least-squares DMDc operator `D' * Ω⁺ : Matrix (Fin p) (Fin p ⊕ Fin q) ℝ`
computed via the Moore–Penrose pseudoinverse. -/
noncomputable def dmdCLsqOp (traj : ControlTrajectory p q T) :
    Matrix (Fin p) (Fin p ⊕ Fin q) ℝ :=
  traj.dmdCNextMat * traj.dmdCStackedMat.pinv

/-- Definitional formula for `ControlTrajectory.dmdCLsqOp`. -/
theorem dmdCLsqOp_def (traj : ControlTrajectory p q T) :
    traj.dmdCLsqOp = traj.dmdCNextMat * traj.dmdCStackedMat.pinv := by
  have _ := traj.displacements; rw [dmdCLsqOp]

/-- Extracted state-transition block `A` from the minimum-norm DMDc operator `dmdCLsqOp`. -/
noncomputable def dmdCLsqA (traj : ControlTrajectory p q T) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ traj.dmdCLsqOp i (Sum.inl j)

/-- Extracted control-input block `B` from the minimum-norm DMDc operator `dmdCLsqOp`. -/
noncomputable def dmdCLsqB (traj : ControlTrajectory p q T) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ traj.dmdCLsqOp i (Sum.inr j)

/-- Block decomposition `dmdCLsqOp = fromCols dmdCLsqA dmdCLsqB`. -/
theorem dmdCLsqOp_eq_fromCols (traj : ControlTrajectory p q T) :
    traj.dmdCLsqOp = Matrix.fromCols traj.dmdCLsqA traj.dmdCLsqB := by
  have _ := traj.displacements; ext i (j | j) <;> rfl

private lemma dmdCLsqOp_row_eq_pinv (traj : ControlTrajectory p q T) (i : Fin p) :
    WithLp.toLp 2 (traj.dmdCLsqOp i) =
      (traj.dmdCStackedMatᵀ).pinv.toEuclideanLin (WithLp.toLp 2 (traj.dmdCNextMat i)) := by
  rw [dmdCLsqOp_def, ← transpose_pinv_transpose_eq traj.dmdCStackedMat,
    mul_pinv_transpose_row_eq]

/-- Each row of `dmdCLsqOp` is a Euclidean least-squares minimizer for `Ωᵀ w ≈ row_i(D')`. -/
theorem isLeastSquaresSol_dmdCLsqOp_row (traj : ControlTrajectory p q T) (i : Fin p) :
    (traj.dmdCStackedMatᵀ).IsLeastSquaresSol (WithLp.toLp 2 (traj.dmdCNextMat i))
      (WithLp.toLp 2 (traj.dmdCLsqOp i)) := by
  rw [dmdCLsqOp_row_eq_pinv]
  exact Matrix.isLeastSquaresSol_pinv (traj.dmdCStackedMatᵀ) _

open scoped Matrix.Norms.Frobenius in
/-- `dmdCLsqOp` minimizes the Frobenius prediction residual `‖D' - G * Ω‖_F` over all
operators `G : Matrix (Fin p) (Fin p ⊕ Fin q) ℝ`. -/
theorem frobenius_norm_sub_dmdCLsqOp_le (traj : ControlTrajectory p q T)
    (G : Matrix (Fin p) (Fin p ⊕ Fin q) ℝ) :
    ‖traj.dmdCNextMat - traj.dmdCLsqOp * traj.dmdCStackedMat‖ ≤
      ‖traj.dmdCNextMat - G * traj.dmdCStackedMat‖ :=
  frobenius_lsq_residual_min traj.dmdCNextMat traj.dmdCStackedMat traj.dmdCLsqOp
    traj.dmdCLsqOp_row_eq_pinv G

open scoped Matrix.Norms.Frobenius in
/-- Among all Frobenius-residual minimizers `G`, `dmdCLsqOp` has the unique minimum Frobenius
norm, and equality `‖G‖ = ‖dmdCLsqOp‖` forces `G = dmdCLsqOp`. -/
theorem frobenius_norm_dmdCLsqOp_le (traj : ControlTrajectory p q T)
    {G : Matrix (Fin p) (Fin p ⊕ Fin q) ℝ}
    (hG : ‖traj.dmdCNextMat - G * traj.dmdCStackedMat‖ ≤
      ‖traj.dmdCNextMat - traj.dmdCLsqOp * traj.dmdCStackedMat‖) :
    ‖traj.dmdCLsqOp‖ ≤ ‖G‖ ∧ (‖G‖ = ‖traj.dmdCLsqOp‖ → G = traj.dmdCLsqOp) :=
  frobenius_lsq_norm_min traj.dmdCNextMat traj.dmdCStackedMat traj.dmdCLsqOp
    traj.dmdCLsqOp_row_eq_pinv hG
end ControlTrajectory
end DMDc

/-! ### 2. giDMD Snapshot Matrices, Kresling Chain Construction, and Eqs. (6)–(9) -/
section GiDMD

/-- Discrete-time giDMD trajectory with `T + 1` augmented state snapshots `x_t ∈ ℝ^m` and `T`
augmented control-geometry snapshots `y_t ∈ ℝ^l`. -/
@[ext]
structure GiDmdTrajectory (m l T : ℕ) where
  /-- Augmented state snapshots `x_0, x_1, …, x_T` in `EuclideanSpace ℝ (Fin m)`. -/
  states : Fin (T + 1) → EuclideanSpace ℝ (Fin m)
  /-- Augmented control-and-geometry snapshots `y_0, …, y_{T - 1}` in
  `EuclideanSpace ℝ (Fin l)`. -/
  augControls : Fin T → EuclideanSpace ℝ (Fin l)

namespace GiDmdTrajectory
variable {m l T : ℕ}

/-- Current state snapshot matrix `X ∈ ℝ^{m × T}` with columns `x_0, …, x_{T - 1}`. -/
def stateMat (traj : GiDmdTrajectory m l T) : Matrix (Fin m) (Fin T) ℝ :=
  Matrix.of fun i t ↦ traj.states t.castSucc i

@[simp] theorem stateMat_apply (traj : GiDmdTrajectory m l T) (i : Fin m) (t : Fin T) :
    traj.stateMat i t = traj.states t.castSucc i := by
  have _ := traj.states; rw [stateMat, Matrix.of_apply]

/-- Shifted state snapshot matrix `X' ∈ ℝ^{m × T}` with columns `x_1, …, x_T`. -/
def nextStateMat (traj : GiDmdTrajectory m l T) : Matrix (Fin m) (Fin T) ℝ :=
  Matrix.of fun i t ↦ traj.states t.succ i

@[simp] theorem nextStateMat_apply (traj : GiDmdTrajectory m l T) (i : Fin m) (t : Fin T) :
    traj.nextStateMat i t = traj.states t.succ i := by
  have _ := traj.states; rw [nextStateMat, Matrix.of_apply]

/-- State-difference snapshot matrix `S = X' - X ∈ ℝ^{m × T}`. -/
def diffMat (traj : GiDmdTrajectory m l T) : Matrix (Fin m) (Fin T) ℝ :=
  traj.nextStateMat - traj.stateMat

/-- Definitional formula for `GiDmdTrajectory.diffMat`. -/
theorem diffMat_def (traj : GiDmdTrajectory m l T) :
    traj.diffMat = traj.nextStateMat - traj.stateMat := by have _ := traj.states; rw [diffMat]

@[simp] theorem diffMat_apply (traj : GiDmdTrajectory m l T) (i : Fin m) (t : Fin T) :
    traj.diffMat i t = traj.states t.succ i - traj.states t.castSucc i := by
  have _ := traj.states; simp [diffMat]

/-- Augmented control-and-geometry snapshot matrix `Y ∈ ℝ^{l × T}` with columns
`y_0, …, y_{T - 1}`. -/
def controlMat (traj : GiDmdTrajectory m l T) : Matrix (Fin l) (Fin T) ℝ :=
  Matrix.of fun j t ↦ traj.augControls t j

@[simp] theorem controlMat_apply (traj : GiDmdTrajectory m l T) (j : Fin l) (t : Fin T) :
    traj.controlMat j t = traj.augControls t j := by
  have _ := traj.augControls; rw [controlMat, Matrix.of_apply]

/-- Equivalence between Eq. (6) (`x_{t+1} = x_t + K y_t`) and Eq. (7)
(`x_{t+1} - x_t = K y_t`). -/
theorem giDmd_step_iff_diff (traj : GiDmdTrajectory m l T) (K : Matrix (Fin m) (Fin l) ℝ) :
    (∀ t : Fin T, traj.states t.succ = traj.states t.castSucc +
        K.toEuclideanLin (traj.augControls t)) ↔
      (∀ t : Fin T, traj.states t.succ - traj.states t.castSucc =
        K.toEuclideanLin (traj.augControls t)) := by
  have _ := traj.states; exact forall_congr' fun _ ↦ sub_eq_iff_eq_add'.symm

/-- Equivalence between Eq. (7) (`x_{t+1} - x_t = K y_t`) and Eq. (8)
(`X' - X = K Y`). -/
theorem giDmd_diff_iff_matrix (traj : GiDmdTrajectory m l T) (K : Matrix (Fin m) (Fin l) ℝ) :
    (∀ t : Fin T, traj.states t.succ - traj.states t.castSucc =
        K.toEuclideanLin (traj.augControls t)) ↔
      traj.nextStateMat - traj.stateMat = K * traj.controlMat := by
  have _ := traj.states; constructor
  · intro h; ext i t
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (h t)
  · intro h t; ext i
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun M : Matrix (Fin m) (Fin T) ℝ ↦ M i t) h

/-- Equivalence between Eq. (8) (`X' - X = K Y`) and Eq. (9) (`S = K Y`). -/
theorem giDmd_matrix_iff_diffMat (traj : GiDmdTrajectory m l T) (K : Matrix (Fin m) (Fin l) ℝ) :
    traj.nextStateMat - traj.stateMat = K * traj.controlMat ↔
      traj.diffMat = K * traj.controlMat := by rw [diffMat_def traj]

/-- Combined equivalence between Eq. (6) (`x_{t+1} = x_t + K y_t`) and Eq. (9) (`S = K Y`). -/
theorem giDmd_step_iff_diffMat (traj : GiDmdTrajectory m l T) (K : Matrix (Fin m) (Fin l) ℝ) :
    (∀ t : Fin T, traj.states t.succ = traj.states t.castSucc +
        K.toEuclideanLin (traj.augControls t)) ↔
      traj.diffMat = K * traj.controlMat :=
  (traj.giDmd_step_iff_diff K).trans
    ((traj.giDmd_diff_iff_matrix K).trans (traj.giDmd_matrix_iff_diffMat K))

/-- Constructs a `GiDmdTrajectory (4 * n) (q + 10 * n) T` for an `n`-element Kresling origami
chain from axial and rotational displacements `(u, φ)`, velocities `(uDot, φDot)`, cell relative
deformations `(relU, relPhi)`, external input snapshots `inputCtrl`, and
`KreslingDesign.geomParamVec` from `Kinematics.lean`. -/
noncomputable def ofKreslingChain {n q T : ℕ} (designs : Fin n → KreslingDesign)
    (u φ uDot φDot : Fin (T + 1) → Fin n → ℝ)
    (relU relPhi : Fin T → Fin n → ℝ)
    (inputCtrl : Fin T → EuclideanSpace ℝ (Fin q)) :
    GiDmdTrajectory (4 * n) (q + 10 * n) T where
  states t := WithLp.toLp 2 fun k : Fin (4 * n) ↦
    let i : Fin n := ⟨(k : ℕ) / 4, Nat.div_lt_of_lt_mul (by omega)⟩
    match (k : ℕ) % 4 with
    | 0 => u t i
    | 1 => φ t i
    | 2 => uDot t i
    | _ => φDot t i
  augControls t := WithLp.toLp 2 fun k : Fin (q + 10 * n) ↦
    if hk : (k : ℕ) < q then inputCtrl t ⟨k, hk⟩
    else
      let idx := (k : ℕ) - q
      let i : Fin n := ⟨idx / 10, Nat.div_lt_of_lt_mul (by omega)⟩
      let r : Fin 10 := ⟨idx % 10, Nat.mod_lt _ (by decide)⟩
      (designs i).geomParamVec (relU t i) (relPhi t i) r

section KreslingChainAccessors

variable {n q T : ℕ} (designs : Fin n → KreslingDesign)
  (u φ uDot φDot : Fin (T + 1) → Fin n → ℝ) (relU relPhi : Fin T → Fin n → ℝ)
  (inputCtrl : Fin T → EuclideanSpace ℝ (Fin q))

@[simp]
theorem ofKreslingChain_states_axial (t : Fin (T + 1)) (i : Fin n) :
    (ofKreslingChain designs u φ uDot φDot relU relPhi inputCtrl).states t
      ⟨4 * (i : ℕ), by omega⟩ = u t i := by
  dsimp [ofKreslingChain]
  simp [show (4 * (i : ℕ)) / 4 = i from by omega, show (4 * (i : ℕ)) % 4 = 0 from by omega]

@[simp]
theorem ofKreslingChain_states_rot (t : Fin (T + 1)) (i : Fin n) :
    (ofKreslingChain designs u φ uDot φDot relU relPhi inputCtrl).states t
      ⟨4 * (i : ℕ) + 1, by omega⟩ = φ t i := by
  dsimp [ofKreslingChain]
  simp [show (4 * (i : ℕ) + 1) / 4 = i from by omega, show (4 * (i : ℕ) + 1) % 4 = 1 from by omega]

@[simp]
theorem ofKreslingChain_states_axialVel (t : Fin (T + 1)) (i : Fin n) :
    (ofKreslingChain designs u φ uDot φDot relU relPhi inputCtrl).states t
      ⟨4 * (i : ℕ) + 2, by omega⟩ = uDot t i := by
  dsimp [ofKreslingChain]
  simp [show (4 * (i : ℕ) + 2) / 4 = i from by omega, show (4 * (i : ℕ) + 2) % 4 = 2 from by omega]

@[simp]
theorem ofKreslingChain_states_rotVel (t : Fin (T + 1)) (i : Fin n) :
    (ofKreslingChain designs u φ uDot φDot relU relPhi inputCtrl).states t
      ⟨4 * (i : ℕ) + 3, by omega⟩ = φDot t i := by
  dsimp [ofKreslingChain]
  simp [show (4 * (i : ℕ) + 3) / 4 = i from by omega, show (4 * (i : ℕ) + 3) % 4 = 3 from by omega]

@[simp]
theorem ofKreslingChain_augControls_input (t : Fin T) (j : Fin q) :
    (ofKreslingChain designs u φ uDot φDot relU relPhi inputCtrl).augControls t
      ⟨(j : ℕ), by omega⟩ = inputCtrl t j := by
  dsimp [ofKreslingChain]; simp

@[simp]
theorem ofKreslingChain_augControls_geom (t : Fin T) (i : Fin n) (r : Fin 10) :
    (ofKreslingChain designs u φ uDot φDot relU relPhi inputCtrl).augControls t
      ⟨q + 10 * (i : ℕ) + (r : ℕ), by omega⟩ =
        (designs i).geomParamVec (relU t i) (relPhi t i) r := by
  dsimp [ofKreslingChain]
  simp [show ¬ (q + 10 * (i : ℕ) + (r : ℕ) < q) from by omega,
    show (q + 10 * (i : ℕ) + (r : ℕ) - q) / 10 = i from by omega,
    show (q + 10 * (i : ℕ) + (r : ℕ) - q) % 10 = r from by omega]

end KreslingChainAccessors

end GiDmdTrajectory

end GiDMD

/-! ### 3. Relative L2 Error and Nonlinear Kresling Separation (Section II, lines 168–169) -/

section RelativeErrorAndSeparation

/-- Relative Euclidean $L^2$ prediction error `‖u - uHat‖ / ‖u‖` (totalized to `0` when
`u = 0`). -/
noncomputable def relativeL2Error {m : ℕ} (u uHat : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - uHat‖ / ‖u‖

/-- Definitional formula for `relativeL2Error`. -/
theorem relativeL2Error_def {m : ℕ} (u uHat : EuclideanSpace ℝ (Fin m)) :
    relativeL2Error u uHat = ‖u - uHat‖ / ‖u‖ := by rw [relativeL2Error]

/-- The relative $L^2$ error is always nonnegative. -/
theorem relativeL2Error_nonneg {m : ℕ} (u uHat : EuclideanSpace ℝ (Fin m)) :
    0 ≤ relativeL2Error u uHat :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact prediction gives zero relative $L^2$ error. -/
@[simp]
theorem relativeL2Error_self {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    relativeL2Error u u = 0 := by
  simp [relativeL2Error_def]

/-- For a nonzero reference vector `u ≠ 0`, the relative $L^2$ error vanishes if and only if
`uHat = u`. -/
theorem relativeL2Error_eq_zero_iff {m : ℕ} {u uHat : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    relativeL2Error u uHat = 0 ↔ uHat = u := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [relativeL2Error_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim Eq.symm (fun hz ↦ absurd hz hpos.ne'), fun heq ↦ Or.inl heq.symm⟩

/-- For a nonzero reference vector `u ≠ 0`, any discrepancy `uHat ≠ u` yields strictly positive
relative $L^2$ error. -/
theorem relativeL2Error_pos_of_ne {m : ℕ} {u uHat : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0)
    (hne : uHat ≠ u) : 0 < relativeL2Error u uHat :=
  (relativeL2Error_nonneg u uHat).lt_of_ne'
    fun h ↦ hne ((relativeL2Error_eq_zero_iff hu).mp h)

/-- Three relative twist inputs `δφ_0 = 0`, `δφ_1 = π / 2`, `δφ_2 = π` for the 4-snapshot
nonlinear Kresling separation trajectory. -/
noncomputable def kreslingStepTwist : Fin 3 → ℝ
  | 0 => 0
  | 1 => Real.pi / 2
  | 2 => Real.pi

/-- Axial state snapshots `t = 0, 1, 2, 3` starting at `h₀ = chainCellDesign.initialHeight` and
advancing by the true Kresling crease length `chainCellDesign.creaseLengthA 0 (kreslingStepTwist t)`
at each transition. -/
noncomputable def kreslingAxialSeq : Fin 4 → ℝ
  | 0 => chainCellDesign.initialHeight
  | 1 => chainCellDesign.initialHeight +
      chainCellDesign.creaseLengthA 0 (kreslingStepTwist 0)
  | 2 => chainCellDesign.initialHeight +
      chainCellDesign.creaseLengthA 0 (kreslingStepTwist 0) +
      chainCellDesign.creaseLengthA 0 (kreslingStepTwist 1)
  | 3 => chainCellDesign.initialHeight +
      chainCellDesign.creaseLengthA 0 (kreslingStepTwist 0) +
      chainCellDesign.creaseLengthA 0 (kreslingStepTwist 1) +
      chainCellDesign.creaseLengthA 0 (kreslingStepTwist 2)

/-- 4-snapshot DMDc trajectory `(d_t, d^c_t)` with scalar axial displacement `kreslingAxialSeq`
and scalar twist control `kreslingStepTwist`. -/
noncomputable def kreslingControlTraj : ControlTrajectory 1 1 3 where
  displacements t := WithLp.toLp 2 ![kreslingAxialSeq t]
  controls t := WithLp.toLp 2 ![kreslingStepTwist t]

/-- Corresponding 4-snapshot giDMD trajectory built via `GiDmdTrajectory.ofKreslingChain` with
`chainCellDesign` and full 10-dimensional `geomParamVec`. -/
noncomputable def kreslingGiDmdTraj : GiDmdTrajectory 4 11 3 :=
  GiDmdTrajectory.ofKreslingChain (fun _ : Fin 1 ↦ chainCellDesign)
    (fun t _ ↦ kreslingAxialSeq t) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun t _ ↦ kreslingStepTwist t)
    (fun t ↦ WithLp.toLp 2 ![kreslingStepTwist t])

private lemma chainCellDesign_creaseLengthA_zero_lt :
    chainCellDesign.creaseLengthA 0 0 < 47 / 1000 := by
  have hpi := Real.pi_pos
  have hang : (0 : ℝ) / 2 + chainCellDesign.initialTwist / 2 -
      Real.pi / (2 * chainCellDesign.numVertices) = Real.pi / 9 := by
    rw [show chainCellDesign.initialTwist = 70 * Real.pi / 180 from rfl,
      show chainCellDesign.numVertices = 6 from rfl]; norm_num; ring
  have hsin_le : Real.sin (Real.pi / 9) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_sq : Real.sin (Real.pi / 9) ^ 2 ≤ (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_le 2
  rw [KreslingDesign.creaseLengthA_def, hang, show chainCellDesign.radius = 36 / 1000 from rfl,
    show chainCellDesign.initialHeight = 30 / 1000 from rfl, sub_zero]
  refine (Real.sqrt_lt' (by norm_num)).mpr ?_
  calc (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 * Real.sin (Real.pi / 9) ^ 2
      ≤ (30 / 1000) ^ 2 + 4 * (36 / 1000) ^ 2 * (1 / 2) ^ 2 := by gcongr
    _ < (47 / 1000) ^ 2 := by norm_num

private lemma chainCellDesign_creaseLengthA_pi_div_two_gt :
    69 / 1000 < chainCellDesign.creaseLengthA 0 (Real.pi / 2) := by
  have hpi := Real.pi_pos
  have hang : (Real.pi / 2) / 2 + chainCellDesign.initialTwist / 2 -
      Real.pi / (2 * chainCellDesign.numVertices) = 13 * Real.pi / 36 := by
    rw [show chainCellDesign.initialTwist = 70 * Real.pi / 180 from rfl,
      show chainCellDesign.numVertices = 6 from rfl]; norm_num; ring
  have hsin_ge : Real.sin (Real.pi / 3) ≤ Real.sin (13 * Real.pi / 36) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.sin_pi_div_three] at hsin_ge
  have hsin_sq : 3 / 4 ≤ Real.sin (13 * Real.pi / 36) ^ 2 := by
    have hsq : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hsin_ge 2
  rw [KreslingDesign.creaseLengthA_def, hang, show chainCellDesign.radius = 36 / 1000 from rfl,
    show chainCellDesign.initialHeight = 30 / 1000 from rfl, sub_zero]
  refine Real.lt_sqrt_of_sq_lt ?_
  calc (69 / 1000 : ℝ) ^ 2 < (30 / 1000) ^ 2 + 4 * (36 / 1000) ^ 2 * (3 / 4) := by norm_num
    _ ≤ (30 / 1000) ^ 2 + 4 * (36 / 1000) ^ 2 * Real.sin (13 * Real.pi / 36) ^ 2 := by gcongr

private lemma chainCellDesign_creaseLengthA_pi_le :
    chainCellDesign.creaseLengthA 0 Real.pi ≤ 78 / 1000 := by
  have hsin_sq := Real.sin_sq_le_one (Real.pi / 2 + chainCellDesign.initialTwist / 2 -
    Real.pi / (2 * chainCellDesign.numVertices))
  rw [KreslingDesign.creaseLengthA_def, show chainCellDesign.radius = 36 / 1000 from rfl,
    show chainCellDesign.initialHeight = 30 / 1000 from rfl, sub_zero]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  calc (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 *
        Real.sin (Real.pi / 2 + chainCellDesign.initialTwist / 2 -
          Real.pi / (2 * chainCellDesign.numVertices)) ^ 2
      ≤ (30 / 1000) ^ 2 + 4 * (36 / 1000) ^ 2 * 1 := by gcongr
    _ ≤ (78 / 1000) ^ 2 := by norm_num

private lemma kresling_step_nonlin_ineq :
    let a0 := chainCellDesign.creaseLengthA 0 (kreslingStepTwist 0)
    let a1 := chainCellDesign.creaseLengthA 0 (kreslingStepTwist 1)
    let a2 := chainCellDesign.creaseLengthA 0 (kreslingStepTwist 2)
    0 < a0 ∧ a0 < a1 ∧ a0 + a2 < 2 * a1 := by
  have ha0_pos := admissible_chainCellDesign.creaseLengthA_zero_pos 0
  have ha0_lt := chainCellDesign_creaseLengthA_zero_lt
  have ha1_gt := chainCellDesign_creaseLengthA_pi_div_two_gt
  have ha2_le := chainCellDesign_creaseLengthA_pi_le
  dsimp only
  rw [show kreslingStepTwist 0 = 0 from rfl, show kreslingStepTwist 1 = Real.pi / 2 from rfl,
    show kreslingStepTwist 2 = Real.pi from rfl]
  exact ⟨ha0_pos, ha0_lt.trans (lt_trans (by norm_num) ha1_gt), by linarith⟩

private lemma dmdCPredict_kresling_coord (A B : Matrix (Fin 1) (Fin 1) ℝ) (t : Fin 3) :
    kreslingControlTraj.dmdCPredict A B t 0 =
      A 0 0 * kreslingAxialSeq t.castSucc + B 0 0 * kreslingStepTwist t := by
  simp [ControlTrajectory.dmdCPredict_def, kreslingControlTraj, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]

/-- **Nonlinear Kresling separation (DMDc lower bound)**: for EVERY linear DMDc operator pair
`(A, B)`, Eq. (5) has strictly positive relative $L^2$ prediction error on `kreslingControlTraj`,
both over the stacked 3-step axial series and on at least one individual snapshot step. -/
theorem dmdC_pos_relativeL2Error_kresling
    (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) :
    0 < relativeL2Error
        (WithLp.toLp 2 fun t : Fin 3 ↦ kreslingControlTraj.displacements t.succ 0)
        (WithLp.toLp 2 fun t : Fin 3 ↦ kreslingControlTraj.dmdCPredict A B t 0) ∧
      ∃ t : Fin 3, 0 < relativeL2Error
        (kreslingControlTraj.displacements t.succ)
        (kreslingControlTraj.dmdCPredict A B t) := by
  let h0 : ℝ := chainCellDesign.initialHeight
  let a0 : ℝ := chainCellDesign.creaseLengthA 0 (kreslingStepTwist 0)
  let a1 : ℝ := chainCellDesign.creaseLengthA 0 (kreslingStepTwist 1)
  let a2 : ℝ := chainCellDesign.creaseLengthA 0 (kreslingStepTwist 2)
  have hh0_pos : 0 < h0 := admissible_chainCellDesign.initialHeight_pos
  obtain ⟨ha0_pos, ha01, ha021⟩ := kresling_step_nonlin_ineq
  have hno_exact :
      ¬ ∀ t : Fin 3, kreslingControlTraj.dmdCPredict A B t 0 =
        kreslingControlTraj.displacements t.succ 0 := by
    intro hexact
    have he0 := hexact 0; rw [dmdCPredict_kresling_coord] at he0
    have he1 := hexact 1; rw [dmdCPredict_kresling_coord] at he1
    have he2 := hexact 2; rw [dmdCPredict_kresling_coord] at he2
    change A 0 0 * h0 + B 0 0 * 0 = h0 + a0 at he0
    change A 0 0 * (h0 + a0) + B 0 0 * (Real.pi / 2) = h0 + a0 + a1 at he1
    change A 0 0 * (h0 + a0 + a1) + B 0 0 * Real.pi = h0 + a0 + a1 + a2 at he2
    have hA : A 0 0 * h0 = h0 + a0 := by linarith
    have hlin : A 0 0 * (h0 + a0 - a1) = h0 + a0 + a1 - a2 := by linarith
    have hdiff : h0 * (2 * a1 - a2 - a0) = a0 * (a0 - a1) := by
      have hmul : h0 * (A 0 0 * (h0 + a0 - a1)) = h0 * (h0 + a0 + a1 - a2) :=
        congrArg (h0 * ·) hlin
      have hmul' : (A 0 0 * h0) * (h0 + a0 - a1) = h0 * (h0 + a0 + a1 - a2) := by
        linarith
      rw [hA] at hmul'
      linarith
    have hpos : 0 < h0 * (2 * a1 - a2 - a0) := mul_pos hh0_pos (by linarith)
    have hneg : a0 * (a0 - a1) < 0 := mul_neg_of_pos_of_neg ha0_pos (by linarith)
    linarith
  have hu_ne : (WithLp.toLp 2 fun t : Fin 3 ↦ kreslingControlTraj.displacements t.succ 0) ≠ 0 := by
    intro hz
    have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    change h0 + a0 = 0 at hz0
    linarith
  have hne_vec :
      (WithLp.toLp 2 fun t : Fin 3 ↦ kreslingControlTraj.dmdCPredict A B t 0) ≠
        (WithLp.toLp 2 fun t : Fin 3 ↦ kreslingControlTraj.displacements t.succ 0) := by
    intro heq; apply hno_exact; intro t
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v t) heq
  refine ⟨relativeL2Error_pos_of_ne hu_ne hne_vec, ?_⟩
  by_contra hnone; push Not at hnone; apply hno_exact; intro t
  have hle : relativeL2Error (kreslingControlTraj.displacements t.succ)
      (kreslingControlTraj.dmdCPredict A B t) = 0 :=
    le_antisymm (hnone t) (relativeL2Error_nonneg _ _)
  have hpos_t : kreslingControlTraj.displacements t.succ ≠ 0 := by
    intro hzt
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzt
    have ha2_pos : 0 < a2 := admissible_chainCellDesign.creaseLengthA_zero_pos _
    fin_cases t
    · change h0 + a0 = 0 at hval; linarith
    · change h0 + a0 + a1 = 0 at hval; linarith
    · change h0 + a0 + a1 + a2 = 0 at hval; linarith
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    ((relativeL2Error_eq_zero_iff hpos_t).mp hle)

/-- The optimal Frobenius least-squares DMDc operator `(dmdCLsqA, dmdCLsqB)` still suffers
strictly positive relative $L^2$ error on `kreslingControlTraj`. -/
theorem dmdC_dmdCLsq_pos_relativeL2Error_kresling :
    0 < relativeL2Error
        (WithLp.toLp 2 fun t : Fin 3 ↦ kreslingControlTraj.displacements t.succ 0)
        (WithLp.toLp 2 fun t : Fin 3 ↦
          kreslingControlTraj.dmdCPredict kreslingControlTraj.dmdCLsqA
            kreslingControlTraj.dmdCLsqB t 0) :=
  (dmdC_pos_relativeL2Error_kresling kreslingControlTraj.dmdCLsqA
    kreslingControlTraj.dmdCLsqB).1

/-- **Nonlinear Kresling separation (giDMD exactness)**: incorporating `geomParamVec` into
`kreslingGiDmdTraj`, there exists a 1-sparse matrix `Kstar` (nonzero only at `(0, 2)`, selecting
`creaseLengthA`) achieving exact zero prediction error (`diffMat = Kstar * controlMat` and
`relativeL2Error = 0` at every step). -/
theorem giDmd_exact_kresling :
    ∃ Kstar : Matrix (Fin 4) (Fin 11) ℝ,
      kreslingGiDmdTraj.diffMat = Kstar * kreslingGiDmdTraj.controlMat ∧
      (∀ i j, Kstar i j ≠ 0 ↔ i = 0 ∧ j = 2) ∧
      (∀ t : Fin 3, relativeL2Error (kreslingGiDmdTraj.states t.succ)
        (kreslingGiDmdTraj.states t.castSucc +
          Kstar.toEuclideanLin (kreslingGiDmdTraj.augControls t)) = 0) := by
  let Kstar : Matrix (Fin 4) (Fin 11) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  have hKentry : ∀ i j, Kstar i j ≠ 0 ↔ i = 0 ∧ j = 2 := fun i j ↦ by
    dsimp [Kstar]; split_ifs with h <;> simp [h]
  have hstep : ∀ t : Fin 3, kreslingGiDmdTraj.states t.succ =
      kreslingGiDmdTraj.states t.castSucc +
        Kstar.toEuclideanLin (kreslingGiDmdTraj.augControls t) := by
    intro t
    have hctrl2 : kreslingGiDmdTraj.augControls t 2 =
        chainCellDesign.creaseLengthA 0 (kreslingStepTwist t) := by
      rw [kreslingGiDmdTraj]
      simpa [KreslingDesign.geomParamVec_one] using GiDmdTrajectory.ofKreslingChain_augControls_geom
        (fun _ : Fin 1 ↦ chainCellDesign) (fun s _ ↦ kreslingAxialSeq s) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun s _ ↦ kreslingStepTwist s)
        (fun s ↦ WithLp.toLp 2 ![kreslingStepTwist s]) t 0 1
    have hKlin : ∀ i : Fin 4, (Kstar.toEuclideanLin (kreslingGiDmdTraj.augControls t)) i =
        if i = 0 then chainCellDesign.creaseLengthA 0 (kreslingStepTwist t) else 0 := fun i ↦ by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single (2 : Fin 11) (fun j _ hj ↦ by simp [Kstar, hj]) (by simp)]
        simp [Kstar, hctrl2]
      · simp [Kstar, hi]
    ext i
    rw [PiLp.add_apply, hKlin i]
    have hzero : ∀ s : Fin 4, ∀ r : Fin 4, r ≠ 0 → kreslingGiDmdTraj.states s r = 0 := by
      intro s r hr
      rw [kreslingGiDmdTraj]
      fin_cases r
      · exact absurd rfl hr
      · exact GiDmdTrajectory.ofKreslingChain_states_rot _ _ _ _ _ _ _ _ s 0
      · exact GiDmdTrajectory.ofKreslingChain_states_axialVel _ _ _ _ _ _ _ _ s 0
      · exact GiDmdTrajectory.ofKreslingChain_states_rotVel _ _ _ _ _ _ _ _ s 0
    fin_cases i
    · have hax : ∀ s : Fin 4, kreslingGiDmdTraj.states s 0 = kreslingAxialSeq s := fun s ↦ by
        rw [kreslingGiDmdTraj]
        exact GiDmdTrajectory.ofKreslingChain_states_axial _ _ _ _ _ _ _ _ s 0
      change kreslingGiDmdTraj.states t.succ 0 = kreslingGiDmdTraj.states t.castSucc 0 +
        chainCellDesign.creaseLengthA 0 (kreslingStepTwist t)
      rw [hax t.succ, hax t.castSucc]
      fin_cases t <;> simp [kreslingAxialSeq, add_assoc]
    · simp [hzero t.succ 1 (by decide), hzero t.castSucc 1 (by decide)]
    · simp [hzero t.succ 2 (by decide), hzero t.castSucc 2 (by decide)]
    · simp [hzero t.succ 3 (by decide), hzero t.castSucc 3 (by decide)]
  refine ⟨Kstar, (kreslingGiDmdTraj.giDmd_step_iff_diffMat Kstar).mp hstep, hKentry, fun t ↦ ?_⟩
  rw [← hstep t]; exact relativeL2Error_self _

end RelativeErrorAndSeparation

/-! ### 4. Sparse l0 Objective and Sequential Thresholded Least Squares (Eq. 10 & line 156) -/

section STLSQ

variable {m l T' : Type*} [Fintype m] [Fintype l] [Fintype T']

/-- Matrix $\ell_0$ pseudo-norm counting the number of nonzero entries of `K : Matrix m l ℝ`. -/
noncomputable def l0Norm (K : Matrix m l ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun p : m × l ↦ K p.1 p.2 ≠ 0).card

/-- Definitional characterization of `l0Norm` as the cardinality of the nonzero entry finset. -/
theorem l0Norm_def (K : Matrix m l ℝ) [DecidablePred fun p : m × l ↦ K p.1 p.2 ≠ 0] :
    l0Norm K = (Finset.univ.filter fun p : m × l ↦ K p.1 p.2 ≠ 0).card := by
  classical
  rw [l0Norm]
  congr

/-- The $\ell_0$ norm of the zero matrix is `0`. -/
@[simp]
theorem l0Norm_zero : l0Norm (0 : Matrix m l ℝ) = 0 := by
  classical
  simp [l0Norm]

/-- The $\ell_0$ norm is bounded by `Fintype.card m * Fintype.card l`. -/
theorem l0Norm_le_card (K : Matrix m l ℝ) :
    l0Norm K ≤ Fintype.card m * Fintype.card l := by
  classical
  simpa [l0Norm, Fintype.card_prod] using
    (Finset.card_filter_le (Finset.univ : Finset (m × l)) fun p ↦ K p.1 p.2 ≠ 0)

/-- The $\ell_0$ norm vanishes if and only if the matrix is zero. -/
theorem l0Norm_eq_zero_iff (K : Matrix m l ℝ) : l0Norm K = 0 ↔ K = 0 := by
  classical
  rw [l0Norm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h p _ ↦ by simp [h]⟩
  by_contra hne
  exact h (Finset.mem_univ (i, j)) hne

/-- Monotonicity of `l0Norm` with respect to entrywise support inclusion. -/
theorem l0Norm_le_of_support_subset {K₁ K₂ : Matrix m l ℝ}
    (h : ∀ i j, K₁ i j ≠ 0 → K₂ i j ≠ 0) : l0Norm K₁ ≤ l0Norm K₂ := by
  classical
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact h p.1 p.2 hp

/-- Scalar multiplication never increases `l0Norm`. -/
theorem l0Norm_smul_le (c : ℝ) (K : Matrix m l ℝ) : l0Norm (c • K) ≤ l0Norm K :=
  l0Norm_le_of_support_subset fun i j h ↦ right_ne_zero_of_mul (by simpa using h)

open scoped Matrix.Norms.Frobenius in
/-- Regularized giDMD $\ell_0$ objective `(1 / 2) * ‖S - K * Y‖_F ^ 2 + η * l0Norm K` from Eq.
(10). -/
noncomputable def giDmdObjective (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ)
    (K : Matrix m l ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖S - K * Y‖ ^ 2 + η * (l0Norm K : ℝ)

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `giDmdObjective`. -/
theorem giDmdObjective_def (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ)
    (K : Matrix m l ℝ) :
    giDmdObjective S Y η K = (1 / 2 : ℝ) * ‖S - K * Y‖ ^ 2 + η * (l0Norm K : ℝ) := by
  rw [giDmdObjective]

/-- When `0 ≤ η`, the giDMD objective is nonnegative. -/
theorem giDmdObjective_nonneg (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) {η : ℝ} (hη : 0 ≤ η)
    (K : Matrix m l ℝ) : 0 ≤ giDmdObjective S Y η K := by
  open scoped Matrix.Norms.Frobenius in
  rw [giDmdObjective_def]
  positivity

open scoped Matrix.Norms.Frobenius in
/-- At zero regularization `η = 0`, `giDmdObjective` reduces to `(1 / 2) * ‖S - K * Y‖_F ^ 2`. -/
@[simp]
theorem giDmdObjective_zero_reg (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K : Matrix m l ℝ) :
    giDmdObjective S Y 0 K = (1 / 2 : ℝ) * ‖S - K * Y‖ ^ 2 := by
  simp [giDmdObjective_def]

open scoped Matrix.Norms.Frobenius in
/-- Decomposition of the squared Frobenius residual `‖S - K * Y‖_F ^ 2` as a sum over rows
`∑ i, ‖(Yᵀ).toEuclideanLin (row_i K) - row_i S‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_sq_eq_sum_rows [DecidableEq l]
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K : Matrix m l ℝ) :
    ‖S - K * Y‖ ^ 2 =
      ∑ i : m, ‖(Yᵀ).toEuclideanLin (WithLp.toLp 2 (K i)) - WithLp.toLp 2 (S i)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_rows]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [row_sub_mul_norm_eq]

/-- Minimum-norm Frobenius least-squares fit `giDmdLeastSquaresFit S Y`, defined row-wise via
`(Yᵀ).pinv`. -/
noncomputable def giDmdLeastSquaresFit (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) :
    Matrix m l ℝ :=
  Matrix.of fun i j ↦ ((Yᵀ).pinv *ᵥ S i) j

omit [Fintype m] in
/-- Definitional formula for `giDmdLeastSquaresFit`. -/
theorem giDmdLeastSquaresFit_def (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) :
    giDmdLeastSquaresFit S Y = Matrix.of fun i j ↦ ((Yᵀ).pinv *ᵥ S i) j := by
  rw [giDmdLeastSquaresFit]

omit [Fintype m] in
/-- Matrix-product identity `giDmdLeastSquaresFit S Y = S * Y.pinv`. -/
theorem giDmdLeastSquaresFit_eq_mul_pinv (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) :
    giDmdLeastSquaresFit S Y = S * Y.pinv := by
  ext i j
  rw [giDmdLeastSquaresFit_def, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    ← transpose_pinv_transpose_eq Y]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

omit [Fintype m] in
/-- Each row of `giDmdLeastSquaresFit S Y` is a Euclidean least-squares solution for
`Yᵀ w ≈ S i`. -/
theorem isLeastSquaresSol_giDmdLeastSquaresFit_row [DecidableEq l]
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (i : m) :
    (Yᵀ).IsLeastSquaresSol (WithLp.toLp 2 (S i))
      (WithLp.toLp 2 (giDmdLeastSquaresFit S Y i)) := by
  classical
  exact Matrix.isLeastSquaresSol_pinv (Yᵀ) _

open scoped Matrix.Norms.Frobenius in
/-- `giDmdLeastSquaresFit S Y` minimizes the Frobenius residual `‖S - K * Y‖_F` over all
`K : Matrix m l ℝ`. -/
theorem frobenius_norm_sub_giDmdLeastSquaresFit_le
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K : Matrix m l ℝ) :
    ‖S - giDmdLeastSquaresFit S Y * Y‖ ≤ ‖S - K * Y‖ := by
  classical
  exact frobenius_lsq_residual_min S Y (giDmdLeastSquaresFit S Y) (fun _ ↦ rfl) K

/-- At zero regularization `η = 0`, `giDmdLeastSquaresFit S Y` minimizes `giDmdObjective S Y 0`. -/
theorem giDmdObjective_zero_reg_leastSquares_le
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (K : Matrix m l ℝ) :
    giDmdObjective S Y 0 (giDmdLeastSquaresFit S Y) ≤ giDmdObjective S Y 0 K := by
  open scoped Matrix.Norms.Frobenius in
  rw [giDmdObjective_zero_reg, giDmdObjective_zero_reg]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_sub_giDmdLeastSquaresFit_le S Y K) 2)
    (by positivity)

open scoped Matrix.Norms.Frobenius in
/-- Among all Frobenius-residual minimizers `K`, `giDmdLeastSquaresFit S Y` has minimum Frobenius
norm, and equality `‖K‖ = ‖giDmdLeastSquaresFit S Y‖` forces `K = giDmdLeastSquaresFit S Y`. -/
theorem frobenius_norm_giDmdLeastSquaresFit_le
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) {K : Matrix m l ℝ}
    (hK : ‖S - K * Y‖ ≤ ‖S - giDmdLeastSquaresFit S Y * Y‖) :
    ‖giDmdLeastSquaresFit S Y‖ ≤ ‖K‖ ∧
      (‖K‖ = ‖giDmdLeastSquaresFit S Y‖ → K = giDmdLeastSquaresFit S Y) := by
  classical
  exact frobenius_lsq_norm_min S Y (giDmdLeastSquaresFit S Y) (fun _ ↦ rfl) hK

/-- Active support mask `{(i, j) | η ≤ |K i j|}` produced by thresholding `K` at level `η`. -/
noncomputable def thresholdMask (η : ℝ) (K : Matrix m l ℝ) : Finset (m × l) := by
  classical exact Finset.univ.filter fun p : m × l ↦ η ≤ |K p.1 p.2|

@[simp] theorem mem_thresholdMask_iff (η : ℝ) (K : Matrix m l ℝ) (i : m) (j : l) :
    (i, j) ∈ thresholdMask η K ↔ η ≤ |K i j| := by classical simp [thresholdMask]

/-- When `η ≤ 0`, every entry passes the threshold mask. -/
theorem thresholdMask_of_nonpos {η : ℝ} (hη : η ≤ 0) (K : Matrix m l ℝ) :
    thresholdMask η K = Finset.univ := by ext ⟨i, j⟩; simp [hη.trans (abs_nonneg _)]

end STLSQ

section MaskedRefit

variable {m l T' : Type*} [DecidableEq m] [DecidableEq l]

/-- Row-wise masked regressor matrix keeping rows `j` of `Y` with `(i, j) ∈ mask` and zeroing all
other rows. -/
def maskedRowMat (Y : Matrix l T' ℝ) (mask : Finset (m × l)) (i : m) : Matrix l T' ℝ :=
  Matrix.of fun j t ↦ if (i, j) ∈ mask then Y j t else 0

@[simp]
theorem maskedRowMat_apply (Y : Matrix l T' ℝ) (mask : Finset (m × l)) (i : m) (j : l) (t : T') :
    maskedRowMat Y mask i j t = if (i, j) ∈ mask then Y j t else 0 := by
  rw [maskedRowMat, Matrix.of_apply]

@[simp]
theorem maskedRowMat_univ [Fintype m] [Fintype l] (Y : Matrix l T' ℝ) (i : m) :
    maskedRowMat Y Finset.univ i = Y := by
  ext j t; simp

/-- Masked least-squares refit on `mask`, solving `(maskedRowMat Y mask i)ᵀ w ≈ S i` via the
Moore–Penrose pseudoinverse and explicitly zeroing off-mask entries. -/
noncomputable def maskedRefit [Fintype l] [Fintype T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (mask : Finset (m × l)) : Matrix m l ℝ :=
  Matrix.of fun i j ↦
    if (i, j) ∈ mask then ((maskedRowMat Y mask i)ᵀ.pinv *ᵥ S i) j else 0

theorem maskedRefit_apply_of_mem [Fintype l] [Fintype T'] (S : Matrix m T' ℝ)
    (Y : Matrix l T' ℝ) (mask : Finset (m × l)) {i : m} {j : l} (hij : (i, j) ∈ mask) :
    maskedRefit S Y mask i j = ((maskedRowMat Y mask i)ᵀ.pinv *ᵥ S i) j := by
  rw [maskedRefit, Matrix.of_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hij h

theorem maskedRefit_apply_of_notMem [Fintype l] [Fintype T'] (S : Matrix m T' ℝ)
    (Y : Matrix l T' ℝ) (mask : Finset (m × l)) {i : m} {j : l} (hij : (i, j) ∉ mask) :
    maskedRefit S Y mask i j = 0 := by
  rw [maskedRefit, Matrix.of_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hij

@[simp]
theorem maskedRefit_univ [Fintype m] [Fintype l] [Fintype T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) :
    maskedRefit S Y Finset.univ = giDmdLeastSquaresFit S Y := by
  ext i j
  rw [maskedRefit_apply_of_mem S Y Finset.univ (Finset.mem_univ _), maskedRowMat_univ,
    giDmdLeastSquaresFit_def, Matrix.of_apply]

/-- Each row of `maskedRefit S Y mask` coincides with the full minimum-norm pseudoinverse solution
for `(maskedRowMat Y mask i)ᵀ`, and is a Euclidean least-squares minimizer on `mask`. -/
theorem isLeastSquaresSol_maskedRefit_row [Fintype l] [Fintype T']
    (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (mask : Finset (m × l)) (i : m) :
    ((maskedRowMat Y mask i)ᵀ).IsLeastSquaresSol (WithLp.toLp 2 (S i))
      (WithLp.toLp 2 (maskedRefit S Y mask i)) := by
  classical
  have hvec : WithLp.toLp 2 (maskedRefit S Y mask i) =
      (maskedRowMat Y mask i)ᵀ.pinv.toEuclideanLin (WithLp.toLp 2 (S i)) := by
    ext j
    rw [WithLp.ofLp_toLp]
    by_cases hij : (i, j) ∈ mask
    · exact maskedRefit_apply_of_mem S Y mask hij
    · rw [maskedRefit_apply_of_notMem S Y mask hij]
      exact (pinv_row_zero_of_col_zero (maskedRowMat Y mask i)ᵀ j
        (fun t ↦ by simp [hij]) (S i)).symm
  rw [hvec]
  exact Matrix.isLeastSquaresSol_pinv (maskedRowMat Y mask i)ᵀ _

variable [Fintype m] [Fintype l] [Fintype T']

/-- One STLSQ threshold-and-refit step `K ↦ maskedRefit S Y (thresholdMask η K)`. -/
noncomputable def stlsqStep (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ)
    (K : Matrix m l ℝ) : Matrix m l ℝ :=
  maskedRefit S Y (thresholdMask η K)

/-- `k`-th STLSQ iterate starting from `giDmdLeastSquaresFit S Y`. -/
noncomputable def stlsqIter (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ) : ℕ → Matrix m l ℝ
  | 0 => giDmdLeastSquaresFit S Y
  | k + 1 => stlsqStep S Y η (stlsqIter S Y η k)

/-- Active support mask at STLSQ iteration `k`. -/
noncomputable def stlsqMaskStep (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ)
    (k : ℕ) : Finset (m × l) :=
  thresholdMask η (stlsqIter S Y η k)

/-- Monotone support contraction along STLSQ: `mask_{k + 1} ⊆ mask_k` for all `k` and `η`. -/
theorem stlsqMask_subset (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ) (k : ℕ) :
    stlsqMaskStep S Y η (k + 1) ⊆ stlsqMaskStep S Y η k := by
  intro ⟨i, j⟩ hij
  rw [stlsqMaskStep, mem_thresholdMask_iff] at hij ⊢
  change η ≤ |(stlsqStep S Y η (stlsqIter S Y η k)) i j| at hij
  by_cases hη : η ≤ 0
  · exact hη.trans (abs_nonneg _)
  · by_contra hnot
    have hnot_mask : (i, j) ∉ thresholdMask η (stlsqIter S Y η k) := by
      simpa [mem_thresholdMask_iff] using hnot
    have hzero : (stlsqStep S Y η (stlsqIter S Y η k)) i j = 0 :=
      maskedRefit_apply_of_notMem S Y _ hnot_mask
    rw [hzero, abs_zero] at hij
    linarith

private lemma stlsqMask_strict_drop_bound (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ)
    (n : ℕ) (hdrop : ∀ r < n, stlsqMaskStep S Y η (r + 1) ≠ stlsqMaskStep S Y η r) :
    (stlsqMaskStep S Y η n).card + n ≤ (stlsqMaskStep S Y η 0).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun r hr ↦ hdrop r (Nat.lt_succ_of_lt hr)
    have hsub : stlsqMaskStep S Y η (n + 1) ⊂ stlsqMaskStep S Y η n :=
      Finset.ssubset_iff_subset_ne.mpr ⟨stlsqMask_subset S Y η n, hdrop n (Nat.lt_succ_self n)⟩
    have hcard := Finset.card_lt_card hsub
    omega

/-- **Exact finite-step termination of STLSQ**: there exists `k ≤ Fintype.card m * Fintype.card l`
such that `stlsqIter S Y η (k + 1) = stlsqIter S Y η k`. -/
theorem stlsq_terminates (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ) :
    ∃ k ≤ Fintype.card m * Fintype.card l,
      stlsqIter S Y η (k + 1) = stlsqIter S Y η k := by
  by_cases hfull : stlsqMaskStep S Y η 0 = Finset.univ
  · refine ⟨0, Nat.zero_le _, ?_⟩
    change maskedRefit S Y (stlsqMaskStep S Y η 0) = giDmdLeastSquaresFit S Y
    rw [hfull, maskedRefit_univ]
  · have hlt : (stlsqMaskStep S Y η 0).card < Fintype.card m * Fintype.card l := by
      simpa [Fintype.card_prod] using
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hfull⟩)
    have hex : ∃ r < (stlsqMaskStep S Y η 0).card + 1,
        stlsqMaskStep S Y η (r + 1) = stlsqMaskStep S Y η r := by
      by_contra hno; push Not at hno
      have hbound := stlsqMask_strict_drop_bound S Y η ((stlsqMaskStep S Y η 0).card + 1) hno
      omega
    obtain ⟨r, hr_lt, hr_eq⟩ := hex
    refine ⟨r + 1, by omega, ?_⟩
    change maskedRefit S Y (stlsqMaskStep S Y η (r + 1)) =
      maskedRefit S Y (stlsqMaskStep S Y η r)
    rw [hr_eq]

/-- Once STLSQ reaches a fixed point at step `k`, all subsequent iterates remain equal to it. -/
theorem stlsqIter_eq_of_terminated (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (η : ℝ) {k : ℕ}
    (hk : stlsqIter S Y η (k + 1) = stlsqIter S Y η k) (r : ℕ) :
    stlsqIter S Y η (k + r) = stlsqIter S Y η k := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.add_succ, stlsqIter, ih]; exact hk

/-- **Exact sparse recovery of STLSQ**: if `S = Kstar * Y`, `Y * Yᵀ` is invertible (`IsUnit`), and
all nonzero entries of `Kstar` satisfy `η ≤ |Kstar i j|`, then the initial least-squares fit and
every STLSQ iterate recover `Kstar` identically. -/
theorem stlsq_exact_recovery (S : Matrix m T' ℝ) (Y : Matrix l T' ℝ) (Kstar : Matrix m l ℝ)
    (η : ℝ) (hS : S = Kstar * Y) (hY : IsUnit (Y * Yᵀ))
    (hη : ∀ i j, Kstar i j ≠ 0 → η ≤ |Kstar i j|) :
    giDmdLeastSquaresFit S Y = Kstar ∧ ∀ k : ℕ, stlsqIter S Y η k = Kstar := by
  classical
  have hinj_vec : Function.Injective Y.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Y).mp
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hY)
  have hinj_mul : Function.Injective (Yᵀ).mulVec := fun v w hvw ↦
    hinj_vec (by simpa [Matrix.mulVec_transpose] using hvw)
  have hYpinv : Y * Y.pinv = 1 := by
    have hdet : IsUnit (Y * Yᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hY
    have hformula : Y.pinv = Yᵀ * (Y * Yᵀ)⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.pinv_eq_of_vecMul_injective hinj_vec
    rw [hformula, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  have hlsq : giDmdLeastSquaresFit S Y = Kstar := by
    rw [giDmdLeastSquaresFit_eq_mul_pinv, hS, Matrix.mul_assoc, hYpinv, Matrix.mul_one]
  have hrefit : stlsqStep S Y η Kstar = Kstar := by
    rw [stlsqStep]
    ext i j
    have hsupp : ∀ j' : l, Kstar i j' ≠ 0 → (i, j') ∈ thresholdMask η Kstar := fun j' hj' ↦
      (mem_thresholdMask_iff η Kstar i j').mpr (hη i j' hj')
    let M : Matrix T' l ℝ := (maskedRowMat Y (thresholdMask η Kstar) i)ᵀ
    have hMK : M *ᵥ (Kstar i) = S i := by
      ext t; rw [Matrix.mulVec, dotProduct, hS]
      simp only [M, Matrix.transpose_apply, maskedRowMat_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hj' : Kstar i j' = 0
      · simp [hj']
      · simp [hsupp j' hj', mul_comm]
    have hMpinv : M *ᵥ (M.pinv *ᵥ S i) = S i := by
      have heq := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (Matrix.isLeastSquaresSol_pinv M (WithLp.toLp 2 (S i))))
      have heqK := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (A := M)
          (x := WithLp.toLp 2 (Kstar i)) (b := WithLp.toLp 2 (S i))
          (by ext t; exact congrFun hMK t)))
      ext t
      simpa [Matrix.toLpLin_apply, hMK] using
        congrArg (fun v : EuclideanSpace ℝ T' ↦ v t) (heq.trans heqK.symm)
    have hYsol : (Yᵀ).mulVec (M.pinv *ᵥ S i) = (Yᵀ).mulVec (Kstar i) := by
      have h1 : (Yᵀ).mulVec (M.pinv *ᵥ S i) = M *ᵥ (M.pinv *ᵥ S i) := by
        ext t; simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, maskedRowMat_apply]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        by_cases hmem : (i, j') ∈ thresholdMask η Kstar
        · simp [hmem]
        · have hpz : (M.pinv *ᵥ S i) j' = 0 :=
            pinv_row_zero_of_col_zero M j' (fun t' ↦ by simp [M, hmem]) (S i)
          simp only [Matrix.mulVec, dotProduct] at hpz
          simp only [hmem, ↓reduceIte, zero_mul]
          rw [hpz, mul_zero]
      have h2 : (Yᵀ).mulVec (Kstar i) = S i := by
        ext t; rw [Matrix.mulVec, dotProduct, hS, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j' _ ↦ by rw [Matrix.transpose_apply, mul_comm]
      exact h1.trans (hMpinv.trans h2.symm)
    have hvec : M.pinv *ᵥ S i = Kstar i := hinj_mul hYsol
    by_cases hij : (i, j) ∈ thresholdMask η Kstar
    · rw [maskedRefit_apply_of_mem S Y _ hij]; exact congrFun hvec j
    · rw [maskedRefit_apply_of_notMem S Y _ hij]
      by_contra hne; exact hij (hsupp j (Ne.symm hne))
  refine ⟨hlsq, fun k ↦ ?_⟩
  induction k with
  | zero => exact hlsq
  | succ k ih => rw [stlsqIter, ih, hrefit]

end MaskedRefit

/-! ### 5. Singular Value Diagnostics, Autonomous Stability/Blow-up, and Distance Correlation -/

section SingularValues

/-- The `i`-th singular value of a real matrix `K : Matrix m l ℝ` (zero-indexed, nonincreasing,
defined via `Matrix.toEuclideanLin`). -/
noncomputable def giDmdSingularValue {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (K : Matrix m l ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin K).singularValues i

/-- Definitional formula for `giDmdSingularValue`. -/
theorem giDmdSingularValue_def {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (K : Matrix m l ℝ) (i : ℕ) :
    giDmdSingularValue K i = (Matrix.toEuclideanLin K).singularValues i := by
  rw [giDmdSingularValue]

/-- Every singular value of `K` is nonnegative. -/
theorem giDmdSingularValue_nonneg {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (K : Matrix m l ℝ) (i : ℕ) : 0 ≤ giDmdSingularValue K i :=
  LinearMap.singularValues_nonneg _ i

/-- Singular values of `K` are ordered in nonincreasing order (`i ≤ j → σ_j ≤ σ_i`). -/
theorem giDmdSingularValue_antitone {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (K : Matrix m l ℝ) : Antitone (giDmdSingularValue K) :=
  LinearMap.singularValues_antitone _

/-- Left multiplication by an orthogonal matrix preserves every singular value of `K`. -/
theorem giDmdSingularValue_orthogonal_mul {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l] (K : Matrix m l ℝ) (U : Matrix.orthogonalGroup m ℝ) (i : ℕ) :
    giDmdSingularValue ((U : Matrix m m ℝ) * K) i = giDmdSingularValue K i := by
  rw [giDmdSingularValue_def, giDmdSingularValue_def,
    Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by an orthogonal matrix preserves every singular value of `K`. -/
theorem giDmdSingularValue_mul_orthogonal {m l : Type*} [Fintype m]
    [Fintype l] [DecidableEq l] (K : Matrix m l ℝ) (V : Matrix.orthogonalGroup l ℝ) (i : ℕ) :
    giDmdSingularValue (K * (V : Matrix l l ℝ)) i = giDmdSingularValue K i := by
  rw [giDmdSingularValue_def, giDmdSingularValue_def,
    Matrix.singularValues_toEuclideanLin_mul_unitary]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius energy identity: `‖K‖_F ^ 2 = ∑_{j < min m l} σ_j(K) ^ 2`. -/
theorem sum_sq_giDmdSingularValue_eq_frobenius_norm_sq {m l : Type*} [Fintype m] [Fintype l]
    [DecidableEq l] (K : Matrix m l ℝ) :
    ‖K‖ ^ 2 =
      ∑ j : Fin (min (Fintype.card m) (Fintype.card l)), giDmdSingularValue K j ^ 2 := by
  have hsvd := Matrix.frobenius_norm_sub_truncatedSVD_sq K 0
  rw [Matrix.truncatedSVD_zero, sub_zero] at hsvd
  rw [hsvd]
  have hfilt : (Finset.univ.filter
      fun j : Fin (min (Fintype.card l) (Fintype.card m)) ↦ 0 ≤ (j : ℕ)) = Finset.univ := by
    ext j; simp
  rw [hfilt]
  exact Fintype.sum_equiv (finCongr (Nat.min_comm _ _)) _ _ fun _ ↦ rfl

/-- Exact rank-tail vanishing: `giDmdSingularValue K i = 0 ↔ K.rank ≤ i`. -/
theorem giDmdSingularValue_eq_zero_iff_rank_le {m l : Type*} [Fintype m] [Fintype l]
    [DecidableEq l] (K : Matrix m l ℝ) (i : ℕ) :
    giDmdSingularValue K i = 0 ↔ K.rank ≤ i := by
  rw [giDmdSingularValue_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- If `K.rank ≤ i`, then `giDmdSingularValue K i = 0`. -/
theorem giDmdSingularValue_eq_zero_of_rank_le {m l : Type*} [Fintype m] [Fintype l]
    [DecidableEq l] {K : Matrix m l ℝ} {i : ℕ} (h : K.rank ≤ i) :
    giDmdSingularValue K i = 0 :=
  (giDmdSingularValue_eq_zero_iff_rank_le K i).mpr h

/-- Localized-column rank bound: if all nonzero entries of `K` lie in columns belonging to `cols`
with `cols.card ≤ k`, then `K.rank ≤ k`. -/
theorem rank_le_of_col_support_subset {m l : Type*} [Finite m] [Fintype l]
    (K : Matrix m l ℝ) (cols : Finset l) {k : ℕ} (hcard : cols.card ≤ k)
    (hsupp : ∀ i j, K i j ≠ 0 → j ∈ cols) : K.rank ≤ k := by
  cases nonempty_fintype m
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset Kᵀ cols ?_).trans hcard
  intro j hj; by_contra hj_not; apply hj; ext i
  by_contra hne; exact hj_not (hsupp i j hne)

/-- Localized-column spectral cutoff: if all nonzero entries of `K` lie in at most `k` columns,
then `giDmdSingularValue K i = 0` for all `i ≥ k`. -/
theorem giDmdSingularValue_eq_zero_of_col_support_subset {m l : Type*} [Fintype m] [Fintype l]
    [DecidableEq l] (K : Matrix m l ℝ) (cols : Finset l) {k : ℕ} (hcard : cols.card ≤ k)
    (hsupp : ∀ i j, K i j ≠ 0 → j ∈ cols) {i : ℕ} (hi : k ≤ i) :
    giDmdSingularValue K i = 0 :=
  giDmdSingularValue_eq_zero_of_rank_le
    ((rank_le_of_col_support_subset K cols hcard hsupp).trans hi)

/-- Localized-row rank bound: if all nonzero entries of `K` lie in rows belonging to `rows` with
`rows.card ≤ k`, then `K.rank ≤ k`. -/
theorem rank_le_of_row_support_subset {m l : Type*} [Fintype l]
    (K : Matrix m l ℝ) (rows : Finset m) {k : ℕ} (hcard : rows.card ≤ k)
    (hsupp : ∀ i j, K i j ≠ 0 → i ∈ rows) : K.rank ≤ k := by
  refine (Matrix.rank_le_card_of_support_subset K rows ?_).trans hcard
  intro i hi; by_contra hi_not; apply hi; ext j
  by_contra hne; exact hi_not (hsupp i j hne)

/-- Localized-row spectral cutoff: if all nonzero entries of `K` lie in at most `k` rows, then
`giDmdSingularValue K i = 0` for all `i ≥ k`. -/
theorem giDmdSingularValue_eq_zero_of_row_support_subset {m l : Type*} [Fintype m] [Fintype l]
    [DecidableEq l] (K : Matrix m l ℝ) (rows : Finset m) {k : ℕ} (hcard : rows.card ≤ k)
    (hsupp : ∀ i j, K i j ≠ 0 → i ∈ rows) {i : ℕ} (hi : k ≤ i) :
    giDmdSingularValue K i = 0 :=
  giDmdSingularValue_eq_zero_of_rank_le
    ((rank_le_of_row_support_subset K rows hcard hsupp).trans hi)

end SingularValues

section StabilityAndBlowUp

open Filter

private lemma pow_mulVec_of_eigenvector {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) {v : n → 𝕜} {μ : 𝕜} (heig : M *ᵥ v = μ • v) (t : ℕ) :
    (M ^ t) *ᵥ v = μ ^ t • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
      mul_comm, ← pow_succ']

/-- **Unstable discrete-time blow-up**: if a square matrix `M` has a nonzero eigenvector `v` with
eigenvalue `μ` satisfying `1 < ‖μ‖`, then `‖(M ^ t) *ᵥ v‖ → ∞` as `t → ∞`. -/
theorem autonomous_eigenvector_blowup {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) {v : n → 𝕜} {μ : 𝕜} (hv : v ≠ 0) (hμ : 1 < ‖μ‖)
    (heig : M *ᵥ v = μ • v) :
    Tendsto (fun t : ℕ ↦ ‖(M ^ t) *ᵥ v‖) atTop atTop := by
  have hnorm : ∀ t : ℕ, ‖(M ^ t) *ᵥ v‖ = ‖μ‖ ^ t * ‖v‖ := fun t ↦ by
    rw [pow_mulVec_of_eigenvector M heig t, norm_smul, norm_pow]
  simp_rw [hnorm]
  exact (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const (norm_pos_iff.mpr hv)

/-- Euclidean-space version of `autonomous_eigenvector_blowup`: if `M.toEuclideanLin v = μ • v`
with `v ≠ 0` and `1 < ‖μ‖`, then `‖(M ^ t).toEuclideanLin v‖ → ∞`. -/
theorem autonomous_toEuclideanLin_eigenvector_blowup {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (M : Matrix n n 𝕜) {v : EuclideanSpace 𝕜 n} {μ : 𝕜} (hv : v ≠ 0)
    (hμ : 1 < ‖μ‖) (heig : M.toEuclideanLin v = μ • v) :
    Tendsto (fun t : ℕ ↦ ‖(M ^ t).toEuclideanLin v‖) atTop atTop := by
  have hmul : M *ᵥ v.ofLp = μ • v.ofLp := congrArg WithLp.ofLp heig
  have hpow : ∀ t : ℕ, ‖(M ^ t).toEuclideanLin v‖ = ‖μ‖ ^ t * ‖v‖ := fun t ↦ by
    have hvec : (M ^ t).toEuclideanLin v = μ ^ t • v :=
      (WithLp.ofLp_injective 2) (pow_mulVec_of_eigenvector M hmul t)
    rw [hvec, norm_smul, norm_pow]
  simp_rw [hpow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const (norm_pos_iff.mpr hv)

/-- **Discrete-time contraction stability**: if `‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M‖ < 1`, then
every trajectory `x_t = (M ^ t).toEuclideanLin x₀` decays exponentially to `0`. -/
theorem autonomous_contraction_tendsto_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) (hM : ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M‖ < 1)
    (x₀ : EuclideanSpace 𝕜 n) :
    Tendsto (fun t : ℕ ↦ ‖(M ^ t).toEuclideanLin x₀‖) atTop (nhds 0) := by
  let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) M
  have hle : ∀ t : ℕ, ‖(M ^ t).toEuclideanLin x₀‖ ≤ ‖T‖ ^ t * ‖x₀‖ := fun t ↦ by
    have heq : (M ^ t).toEuclideanLin x₀ = (T ^ t) x₀ := by
      rw [← Matrix.toEuclideanCLM_apply (M ^ t) x₀, map_pow]
    rw [heq]
    rcases t with _ | t
    · simp
    · exact ((T ^ (t + 1)).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le' T (Nat.succ_pos t)) (norm_nonneg x₀))
  have hlim : Tendsto (fun t : ℕ ↦ ‖T‖ ^ t * ‖x₀‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hM).mul_const ‖x₀‖
  exact squeeze_zero (fun t ↦ norm_nonneg _) hle hlim

/-- Linearized autonomous giDMD blow-up criterion for `x_{t+1} = (1 + K) x_t` (Section IV; see
`GiDMDForcedFeedback.giDmd_nonlinear_feedback_blowup` and `dualOrigami_interwell_giDmd_blowup`
for the full closed-loop nonlinear geometric-control feedback recursion): an eigenvalue `μ` of
`1 + K` outside the closed unit disk forces divergence along `v`. -/
theorem giDmd_autonomous_blowup {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    {v : EuclideanSpace ℝ (Fin m)} {μ : ℝ} (hv : v ≠ 0) (hμ : 1 < |μ|)
    (heig : (1 + K).toEuclideanLin v = μ • v) :
    Tendsto (fun t : ℕ ↦ ‖((1 + K) ^ t).toEuclideanLin v‖) atTop atTop :=
  autonomous_toEuclideanLin_eigenvector_blowup (1 + K) hv (by simpa using hμ) heig

/-- Linearized autonomous giDMD stability criterion for `x_{t+1} = (1 + K) x_t` (Section IV; see
`GiDMDForcedFeedback.giDmd_nonlinear_feedback_bounded` for the nonlinear geometric-control
counterpart): if `‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (1 + K)‖ < 1`, all trajectories
decay to `0`. -/
theorem giDmd_autonomous_contraction {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (hK : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (1 + K)‖ < 1)
    (x₀ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℕ ↦ ‖((1 + K) ^ t).toEuclideanLin x₀‖) atTop (nhds 0) :=
  autonomous_contraction_tendsto_zero (1 + K) hK x₀

end StabilityAndBlowUp

section DistanceCorrelation

/-- Empirical distance correlation between logarithm-scaled singular values `i ↦ Real.log (σ_i)`
and Lyapunov exponents `i ↦ λ_i` across `M` excitation frequencies (Section IV, Fig. 5(d)). -/
noncomputable def giDmdLogSingularDistCorr {M : ℕ} (sigmas lambdas : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.empiricalDistCorr (fun i ↦ Real.log (sigmas i)) lambdas

/-- Definitional formula for `giDmdLogSingularDistCorr`. -/
theorem giDmdLogSingularDistCorr_def {M : ℕ} (sigmas lambdas : Fin M → ℝ) :
    giDmdLogSingularDistCorr sigmas lambdas =
      ProbabilityTheory.empiricalDistCorr (fun i ↦ Real.log (sigmas i)) lambdas := by
  rw [giDmdLogSingularDistCorr]

/-- The logarithmic singular-value distance correlation always lies in `[0, 1]`. -/
theorem giDmdLogSingularDistCorr_mem_Icc {M : ℕ} (sigmas lambdas : Fin M → ℝ) :
    giDmdLogSingularDistCorr sigmas lambdas ∈ Set.Icc 0 1 :=
  ProbabilityTheory.empiricalDistCorr_mem_Icc _ _

/-- Base invariance of `giDmdLogSingularDistCorr`: replacing the natural logarithm `Real.log` by
any base-`b` logarithm `Real.logb b` (`0 < b`, `b ≠ 1`) leaves the distance correlation
unchanged. -/
theorem giDmdLogSingularDistCorr_logb_eq {M : ℕ} (sigmas lambdas : Fin M → ℝ) {b : ℝ}
    (hb_pos : 0 < b) (hb_ne : b ≠ 1) :
    ProbabilityTheory.empiricalDistCorr (fun i ↦ Real.logb b (sigmas i)) lambdas =
      giDmdLogSingularDistCorr sigmas lambdas := by
  have hlogb_ne : (Real.log b)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hb_pos hb_ne)
  have h := ProbabilityTheory.empiricalDistCorr_smul_add hlogb_ne one_ne_zero
    (fun i ↦ Real.log (sigmas i)) lambdas 0 0
  simpa [Real.logb, div_eq_mul_inv, mul_comm, giDmdLogSingularDistCorr_def] using h

/-- Scale-and-shift invariance: for strictly positive singular values `0 < sigmas i`, positive
scaling `σ ↦ c * σ` (`0 < c`) and nonzero affine rescaling `λ ↦ a * λ + d` (`a ≠ 0`) leave
`giDmdLogSingularDistCorr` invariant. -/
theorem giDmdLogSingularDistCorr_scale_shift {M : ℕ} {sigmas : Fin M → ℝ}
    (hσ : ∀ i, 0 < sigmas i) (lambdas : Fin M → ℝ) {c a : ℝ} (hc : 0 < c) (ha : a ≠ 0)
    (d : ℝ) :
    giDmdLogSingularDistCorr (fun i ↦ c * sigmas i) (fun i ↦ a * lambdas i + d) =
      giDmdLogSingularDistCorr sigmas lambdas := by
  have hfun : (fun i ↦ Real.log (c * sigmas i)) =
      fun i ↦ (1 : ℝ) • Real.log (sigmas i) + Real.log c := by
    ext i
    rw [Real.log_mul hc.ne' (hσ i).ne', one_smul, add_comm]
  rw [giDmdLogSingularDistCorr_def, hfun, giDmdLogSingularDistCorr_def]
  exact ProbabilityTheory.empiricalDistCorr_smul_add one_ne_zero ha _ _ (Real.log c) d

/-- Exponential singular-value / Lyapunov law: if `σ_i = c * exp (-α * λ_i)` with `0 < c`,
`α ≠ 0`, and nonconstant `lambdas`, then `giDmdLogSingularDistCorr sigmas lambdas = 1`. -/
theorem giDmdLogSingularDistCorr_eq_one_of_exp_law {M : ℕ} (sigmas lambdas : Fin M → ℝ)
    {c α : ℝ} (hc : 0 < c) (hα : α ≠ 0) (hlam : ∃ i j, lambdas i ≠ lambdas j)
    (hexp : ∀ i, sigmas i = c * Real.exp (-α * lambdas i)) :
    giDmdLogSingularDistCorr sigmas lambdas = 1 := by
  have hfun : (fun i ↦ Real.log (sigmas i)) = fun i ↦ (-α) * lambdas i + Real.log c := by
    ext i
    rw [hexp i, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  rw [giDmdLogSingularDistCorr_def, hfun, ProbabilityTheory.empiricalDistCorr_comm]
  exact ProbabilityTheory.empiricalDistCorr_affine_self_real hlam (neg_ne_zero.mpr hα) (Real.log c)

/-- Concrete separation witness on `Fin 3`: exponentially decaying singular values
`i ↦ Real.exp (-![0, 1, 2] i)` achieve `giDmdLogSingularDistCorr = 1` against `![0, 1, 2]`,
whereas constant singular values `fun _ ↦ 1` yield `0`. -/
theorem giDmdLogSingularDistCorr_separation_finThree :
    let lambdas : Fin 3 → ℝ := ![0, 1, 2]
    giDmdLogSingularDistCorr (fun i ↦ Real.exp (-lambdas i)) lambdas = 1 ∧
      giDmdLogSingularDistCorr (fun _ : Fin 3 ↦ (1 : ℝ)) lambdas = 0 := by
  intro lambdas
  refine ⟨?_, ?_⟩
  · refine giDmdLogSingularDistCorr_eq_one_of_exp_law _ lambdas one_pos one_ne_zero
      ⟨0, 1, by simp [lambdas]⟩ fun i ↦ by simp
  · rw [giDmdLogSingularDistCorr_def]
    simp [Real.log_one]

end DistanceCorrelation

end Papers.arxiv_2303_04323
