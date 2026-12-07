module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Guangji Chen, Kaitao Meng,
   Shaodan Ma, Chau Yuen, Hing Cheung So, "3D Multi-Target Localization Via Intelligent
   Reflecting Surface: Protocol and Analysis", arXiv:2310.15574 (v2),
   https://arxiv.org/abs/2310.15574v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2310_15574.SignalModel
public import Papers.arxiv_2310_15574.StageOneBS
public import Papers.arxiv_2310_15574.StageTwoIRS

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Choose.Basic

/-!
# 3D Target Localization Construction, Degeneracy, and Multi-Target Matching

Formalizes Section V exact 3D localization (`reconDist_and_yz_eq`, `reconstructTarget3D_eq_self`),
Section VII.A single-target witness (`witness_singleTarget_valid`), Fig. 10 `y = 0` and collinear
IRS-pair degeneracies (`collinear_y_zero_degeneracy`, `collinear_irs_pair_det_zero`), Section VI
multi-target BS MUSIC (`multiTarget_music_identifiable`), IRS-target scanning Methods 1 & 2
(`multiCaseISignal_method1_perm_sum_max`, `multiCaseISignal_method2_joint2D`), end-to-end
matching/averaging (`multiTarget_endToEnd_localization`), non-collinear `M = 3, K = 2` witness
(`witness_multiTarget_nonCollinear_M3_K2`), and Section VII.B checks under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_15574

open Real

/-! ## Section V: Exact 3D DoA Geometry and Target Reconstruction -/

/-- Geometric spatial azimuth DoA projection `(dst 1 - src 1) / ‖dst - src‖`. -/
noncomputable def geomMu (src dst : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (dst 1 - src 1) / ‖dst - src‖

/-- Definitional equation for `geomMu`. -/
theorem geomMu_def : geomMu = fun src dst ↦ (dst 1 - src 1) / ‖dst - src‖ := by rfl

/-- Coordinate expansion of `geomMu`. -/
@[simp] theorem geomMu_apply (src dst : EuclideanSpace ℝ (Fin 3)) :
    geomMu src dst = (dst 1 - src 1) / ‖dst - src‖ := by rfl

/-- Geometric spatial elevation DoA projection `(dst 2 - src 2) / ‖dst - src‖`. -/
noncomputable def geomNu (src dst : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (dst 2 - src 2) / ‖dst - src‖

/-- Definitional equation for `geomNu`. -/
theorem geomNu_def : geomNu = fun src dst ↦ (dst 2 - src 2) / ‖dst - src‖ := by rfl

/-- Coordinate expansion of `geomNu`. -/
@[simp] theorem geomNu_apply (src dst : EuclideanSpace ℝ (Fin 3)) :
    geomNu src dst = (dst 2 - src 2) / ‖dst - src‖ := by rfl

/-- Coordinate-difference decomposition of squared Euclidean distance in 3D space. -/
theorem norm_sq_eq_coord_sq (src dst : EuclideanSpace ℝ (Fin 3)) :
    (dst 0 - src 0) ^ 2 + (dst 1 - src 1) ^ 2 + (dst 2 - src 2) ^ 2 = ‖dst - src‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Reconstructed BS-to-target distance from spatial DoAs and anchor coordinates. -/
noncomputable def reconDistBS (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (νI * (qBS 1 - qI 1) - μI * (qBS 2 - qI 2)) / (μI * νB - μB * νI)

/-- Definitional equation for `reconDistBS`. -/
theorem reconDistBS_def : reconDistBS = fun μB νB μI νI qBS qI ↦
    (νI * (qBS 1 - qI 1) - μI * (qBS 2 - qI 2)) / (μI * νB - μB * νI) := by rfl

/-- Evaluation formula for `reconDistBS`. -/
@[simp] theorem reconDistBS_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    reconDistBS μB νB μI νI qBS qI =
      (νI * (qBS 1 - qI 1) - μI * (qBS 2 - qI 2)) / (μI * νB - μB * νI) := by rfl

/-- Reconstructed IRS-to-target distance from spatial DoAs and anchor coordinates. -/
noncomputable def reconDistIRS (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (νB * (qI 1 - qBS 1) - μB * (qI 2 - qBS 2)) / (μB * νI - μI * νB)

/-- Definitional equation for `reconDistIRS`. -/
theorem reconDistIRS_def : reconDistIRS = fun μB νB μI νI qBS qI ↦
    (νB * (qI 1 - qBS 1) - μB * (qI 2 - qBS 2)) / (μB * νI - μI * νB) := by rfl

/-- Evaluation formula for `reconDistIRS`. -/
@[simp] theorem reconDistIRS_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    reconDistIRS μB νB μI νI qBS qI =
      (νB * (qI 1 - qBS 1) - μB * (qI 2 - qBS 2)) / (μB * νI - μI * νB) := by rfl

/-- Reconstructed `y`-coordinate of the target from BS anchor and BS-to-target DoA. -/
noncomputable def reconY (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qBS 1 + μB * reconDistBS μB νB μI νI qBS qI

/-- Definitional equation for `reconY`. -/
theorem reconY_def :
    reconY = fun μB νB μI νI qBS qI ↦ qBS 1 + μB * reconDistBS μB νB μI νI qBS qI := by rfl

/-- Coordinate formula for `reconY`. -/
theorem reconY_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    reconY μB νB μI νI qBS qI = qBS 1 + μB * reconDistBS μB νB μI νI qBS qI := by rfl

/-- Reconstructed `z`-coordinate of the target from BS anchor and BS-to-target DoA. -/
noncomputable def reconZ (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qBS 2 + νB * reconDistBS μB νB μI νI qBS qI

/-- Definitional equation for `reconZ`. -/
theorem reconZ_def :
    reconZ = fun μB νB μI νI qBS qI ↦ qBS 2 + νB * reconDistBS μB νB μI νI qBS qI := by rfl

/-- Coordinate formula for `reconZ`. -/
theorem reconZ_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    reconZ μB νB μI νI qBS qI = qBS 2 + νB * reconDistBS μB νB μI νI qBS qI := by rfl

/-- Exact recovery of `d_B2T`, `d_I2T`, `y_T`, and `z_T` when the target differs from both
anchors and the triangulation determinant is nonzero. -/
theorem reconDist_and_yz_eq {qBS qI qT : EuclideanSpace ℝ (Fin 3)}
    (hBS : qT ≠ qBS) (hI : qT ≠ qI)
    (hdet : geomMu qI qT * geomNu qBS qT - geomMu qBS qT * geomNu qI qT ≠ 0) :
    reconDistBS (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT) qBS qI =
      ‖qT - qBS‖ ∧
    reconDistIRS (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT) qBS qI =
      ‖qT - qI‖ ∧
    reconY (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT) qBS qI = qT 1 ∧
    reconZ (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT) qBS qI = qT 2 := by
  have hdB : ‖qT - qBS‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hBS)
  have hdI : ‖qT - qI‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hI)
  have hdet' : geomMu qBS qT * geomNu qI qT - geomMu qI qT * geomNu qBS qT ≠ 0 :=
    fun h ↦ hdet (by linarith)
  have hdB_eq : reconDistBS (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT)
      qBS qI = ‖qT - qBS‖ := by
    rw [reconDistBS_apply, div_eq_iff hdet]; simp only [geomMu_apply, geomNu_apply]
    field_simp [hdB, hdI]; ring
  have hdI_eq : reconDistIRS (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT)
      qBS qI = ‖qT - qI‖ := by
    rw [reconDistIRS_apply, div_eq_iff hdet']; simp only [geomMu_apply, geomNu_apply]
    field_simp [hdB, hdI]; ring
  have hy_eq : reconY (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT)
      qBS qI = qT 1 := by rw [reconY_apply, hdB_eq, geomMu_apply, div_mul_cancel₀ _ hdB]; ring
  have hz_eq : reconZ (geomMu qBS qT) (geomNu qBS qT) (geomMu qI qT) (geomNu qI qT)
      qBS qI = qT 2 := by rw [reconZ_apply, hdB_eq, geomNu_apply, div_mul_cancel₀ _ hdB]; ring
  exact ⟨hdB_eq, hdI_eq, hy_eq, hz_eq⟩

/-- Squared `x`-offset radicand from the BS anchor equation. -/
noncomputable def xRadicandBS (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (reconDistBS μB νB μI νI qBS qI) ^ 2 -
    (reconY μB νB μI νI qBS qI - qBS 1) ^ 2 - (reconZ μB νB μI νI qBS qI - qBS 2) ^ 2

/-- Definitional equation for `xRadicandBS`. -/
theorem xRadicandBS_def : xRadicandBS = fun μB νB μI νI qBS qI ↦ (reconDistBS μB νB μI νI
    qBS qI) ^ 2 - (reconY μB νB μI νI qBS qI - qBS 1) ^ 2 -
    (reconZ μB νB μI νI qBS qI - qBS 2) ^ 2 := by rfl

/-- Evaluation formula for `xRadicandBS`. -/
theorem xRadicandBS_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    xRadicandBS μB νB μI νI qBS qI = (reconDistBS μB νB μI νI qBS qI) ^ 2 -
      (reconY μB νB μI νI qBS qI - qBS 1) ^ 2 - (reconZ μB νB μI νI qBS qI - qBS 2) ^ 2 := by rfl

/-- Squared `x`-offset radicand from the IRS anchor equation. -/
noncomputable def xRadicandIRS (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (reconDistIRS μB νB μI νI qBS qI) ^ 2 -
    (reconY μB νB μI νI qBS qI - qI 1) ^ 2 - (reconZ μB νB μI νI qBS qI - qI 2) ^ 2

/-- Definitional equation for `xRadicandIRS`. -/
theorem xRadicandIRS_def : xRadicandIRS = fun μB νB μI νI qBS qI ↦ (reconDistIRS μB νB μI νI
    qBS qI) ^ 2 - (reconY μB νB μI νI qBS qI - qI 1) ^ 2 -
    (reconZ μB νB μI νI qBS qI - qI 2) ^ 2 := by rfl

/-- Evaluation formula for `xRadicandIRS`. -/
theorem xRadicandIRS_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    xRadicandIRS μB νB μI νI qBS qI = (reconDistIRS μB νB μI νI qBS qI) ^ 2 -
      (reconY μB νB μI νI qBS qI - qI 1) ^ 2 - (reconZ μB νB μI νI qBS qI - qI 2) ^ 2 := by rfl

/-- Positive-branch candidate for the target `x`-coordinate. -/
noncomputable def xCandPos (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qBS 0 + Real.sqrt (xRadicandBS μB νB μI νI qBS qI)

/-- Definitional equation for `xCandPos`. -/
theorem xCandPos_def : xCandPos = fun μB νB μI νI qBS qI ↦
    qBS 0 + Real.sqrt (xRadicandBS μB νB μI νI qBS qI) := by rfl

/-- Evaluation formula for `xCandPos`. -/
theorem xCandPos_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    xCandPos μB νB μI νI qBS qI = qBS 0 + Real.sqrt (xRadicandBS μB νB μI νI qBS qI) := by rfl

/-- Negative-branch candidate for the target `x`-coordinate. -/
noncomputable def xCandNeg (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  qBS 0 - Real.sqrt (xRadicandBS μB νB μI νI qBS qI)

/-- Definitional equation for `xCandNeg`. -/
theorem xCandNeg_def : xCandNeg = fun μB νB μI νI qBS qI ↦
    qBS 0 - Real.sqrt (xRadicandBS μB νB μI νI qBS qI) := by rfl

/-- Evaluation formula for `xCandNeg`. -/
theorem xCandNeg_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    xCandNeg μB νB μI νI qBS qI = qBS 0 - Real.sqrt (xRadicandBS μB νB μI νI qBS qI) := by rfl

/-- Reconstructed `x`-coordinate selecting the BS branch closest to the IRS front half-space
reference. -/
noncomputable def reconX (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let x1 := xCandPos μB νB μI νI qBS qI; let x2 := xCandNeg μB νB μI νI qBS qI
  let xI := qI 0 + Real.sqrt (xRadicandIRS μB νB μI νI qBS qI)
  if |x1 - xI| ≤ |x2 - xI| then x1 else x2

/-- Definitional equation for `reconX`. -/
theorem reconX_def : reconX = fun μB νB μI νI qBS qI ↦
    let x1 := xCandPos μB νB μI νI qBS qI; let x2 := xCandNeg μB νB μI νI qBS qI
    let xI := qI 0 + Real.sqrt (xRadicandIRS μB νB μI νI qBS qI)
    if |x1 - xI| ≤ |x2 - xI| then x1 else x2 := by rfl

/-- Evaluation formula for `reconX`. -/
theorem reconX_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    reconX μB νB μI νI qBS qI =
      let x1 := xCandPos μB νB μI νI qBS qI; let x2 := xCandNeg μB νB μI νI qBS qI
      let xI := qI 0 + Real.sqrt (xRadicandIRS μB νB μI νI qBS qI)
      if |x1 - xI| ≤ |x2 - xI| then x1 else x2 := by rfl

/-- Full closed-form 3D target location reconstruction from BS and IRS spatial DoAs. -/
noncomputable def reconstructTarget3D (μB νB μI νI : ℝ)
    (qBS qI : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  ![reconX μB νB μI νI qBS qI, reconY μB νB μI νI qBS qI, reconZ μB νB μI νI qBS qI]

/-- Definitional equation for `reconstructTarget3D`. -/
theorem reconstructTarget3D_def : reconstructTarget3D = fun μB νB μI νI qBS qI ↦ WithLp.toLp 2
    ![reconX μB νB μI νI qBS qI, reconY μB νB μI νI qBS qI, reconZ μB νB μI νI qBS qI] := by rfl

/-- Evaluation formula for `reconstructTarget3D`. -/
theorem reconstructTarget3D_apply (μB νB μI νI : ℝ) (qBS qI : EuclideanSpace ℝ (Fin 3)) :
    reconstructTarget3D μB νB μI νI qBS qI = WithLp.toLp 2
      ![reconX μB νB μI νI qBS qI, reconY μB νB μI νI qBS qI, reconZ μB νB μI νI qBS qI] := by rfl

/-- Exact 3D target recovery theorem: whenever the target differs from both BS and IRS, lies in
the IRS front half-space `qI 0 ≤ qT 0`, and has nonzero DoA triangulation determinant,
`reconstructTarget3D` recovers `qT` identically. -/
theorem reconstructTarget3D_eq_self {qBS qI qT : EuclideanSpace ℝ (Fin 3)}
    (hBS : qT ≠ qBS) (hI : qT ≠ qI) (hfront : qI 0 ≤ qT 0)
    (hdet : geomMu qI qT * geomNu qBS qT - geomMu qBS qT * geomNu qI qT ≠ 0) :
    reconstructTarget3D (geomMu qBS qT) (geomNu qBS qT)
      (geomMu qI qT) (geomNu qI qT) qBS qI = qT := by
  let μB := geomMu qBS qT; let νB := geomNu qBS qT
  let μI := geomMu qI qT; let νI := geomNu qI qT
  obtain ⟨hdB, hdI, hy, hz⟩ := reconDist_and_yz_eq hBS hI hdet
  have hsqrtBS : Real.sqrt (xRadicandBS μB νB μI νI qBS qI) = |qT 0 - qBS 0| := by
    rw [show xRadicandBS μB νB μI νI qBS qI = (qT 0 - qBS 0) ^ 2 by
      rw [xRadicandBS_apply, hdB, hy, hz, ← norm_sq_eq_coord_sq qBS qT]; ring]
    exact Real.sqrt_sq_eq_abs _
  have hsqrtIRS : Real.sqrt (xRadicandIRS μB νB μI νI qBS qI) = qT 0 - qI 0 := by
    rw [show xRadicandIRS μB νB μI νI qBS qI = (qT 0 - qI 0) ^ 2 by
      rw [xRadicandIRS_apply, hdI, hy, hz, ← norm_sq_eq_coord_sq qI qT]; ring]
    exact Real.sqrt_sq (sub_nonneg.mpr hfront)
  have hx : reconX μB νB μI νI qBS qI = qT 0 := by
    rw [reconX_apply]; dsimp only
    rw [xCandPos_apply, xCandNeg_apply, hsqrtBS, hsqrtIRS,
      show qI 0 + (qT 0 - qI 0) = qT 0 by ring]
    by_cases hle : qBS 0 ≤ qT 0
    · rw [show qBS 0 + |qT 0 - qBS 0| = qT 0 by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring,
        sub_self, abs_zero]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_nonneg _) h
    · have habs : |qT 0 - qBS 0| = qBS 0 - qT 0 := by
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
      rw [show qBS 0 + |qT 0 - qBS 0| = 2 * qBS 0 - qT 0 by rw [habs]; ring,
        show qBS 0 - |qT 0 - qBS 0| = qT 0 by rw [habs]; ring, sub_self, abs_zero]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (abs_pos.mpr (by linarith)))
  rw [reconstructTarget3D_apply]; ext i; fin_cases i <;> [exact hx; exact hy; exact hz]

/-! ## Section VII.A Witness and Collinearity Degeneracy -/

/-- Base station location `[0, 0, 5]` in the numerical single-target setup. -/
noncomputable def qBSWitness : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 5]

/-- Definitional equation for `qBSWitness`. -/
theorem qBSWitness_def : qBSWitness = WithLp.toLp 2 ![0, 0, 5] := by rfl

/-- IRS location `[-20, 0, 3]` in the numerical single-target setup. -/
noncomputable def qIWitness : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-20, 0, 3]

/-- Definitional equation for `qIWitness`. -/
theorem qIWitness_def : qIWitness = WithLp.toLp 2 ![-20, 0, 3] := by rfl

/-- Target location `[-20, 2, 0]` in the numerical single-target setup. -/
noncomputable def qTWitness : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-20, 2, 0]

/-- Definitional equation for `qTWitness`. -/
theorem qTWitness_def : qTWitness = WithLp.toLp 2 ![-20, 2, 0] := by rfl

/-- Verification that the single-target numerical coordinates satisfy all reconstruction
hypotheses and recover `qTWitness` identically. -/
theorem witness_singleTarget_valid :
    qTWitness ≠ qBSWitness ∧ qTWitness ≠ qIWitness ∧ qIWitness 0 ≤ qTWitness 0 ∧
    geomMu qIWitness qTWitness * geomNu qBSWitness qTWitness -
      geomMu qBSWitness qTWitness * geomNu qIWitness qTWitness ≠ 0 ∧
    reconstructTarget3D (geomMu qBSWitness qTWitness) (geomNu qBSWitness qTWitness)
      (geomMu qIWitness qTWitness) (geomNu qIWitness qTWitness) qBSWitness qIWitness =
      qTWitness := by
  have hBS : qTWitness ≠ qBSWitness := fun h ↦ by
    simpa [qTWitness_def, qBSWitness_def] using congr_arg (· 1) h
  have hI : qTWitness ≠ qIWitness := fun h ↦ by
    simpa [qTWitness_def, qIWitness_def] using congr_arg (· 1) h
  have hfront : qIWitness 0 ≤ qTWitness 0 := by simp [qIWitness_def, qTWitness_def]
  have hdet : geomMu qIWitness qTWitness * geomNu qBSWitness qTWitness -
      geomMu qBSWitness qTWitness * geomNu qIWitness qTWitness ≠ 0 := by
    rw [geomMu_apply, geomNu_apply, geomMu_apply, geomNu_apply,
      show qTWitness 1 - qIWitness 1 = 2 by simp [qIWitness_def, qTWitness_def],
      show qTWitness 2 - qBSWitness 2 = -5 by simp [qBSWitness_def, qTWitness_def],
      show qTWitness 1 - qBSWitness 1 = 2 by simp [qBSWitness_def, qTWitness_def],
      show qTWitness 2 - qIWitness 2 = -3 by simp [qIWitness_def, qTWitness_def],
      show 2 / ‖qTWitness - qIWitness‖ * (-5 / ‖qTWitness - qBSWitness‖) -
        2 / ‖qTWitness - qBSWitness‖ * (-3 / ‖qTWitness - qIWitness‖) =
        (-4 : ℝ) / (‖qTWitness - qIWitness‖ * ‖qTWitness - qBSWitness‖) by ring]
    exact div_ne_zero (by norm_num) (mul_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hI)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hBS)))
  exact ⟨hBS, hI, hfront, hdet, reconstructTarget3D_eq_self hBS hI hfront hdet⟩

/-- Rank deficiency when BS, IRS, and target share the same `y`-coordinate: both azimuth DoAs
and the triangulation determinant vanish. -/
theorem collinear_y_eq_degeneracy {qBS qI qT : EuclideanSpace ℝ (Fin 3)}
    (hBSy : qBS 1 = qT 1) (hIy : qI 1 = qT 1) :
    geomMu qBS qT = 0 ∧ geomMu qI qT = 0 ∧
    geomMu qI qT * geomNu qBS qT - geomMu qBS qT * geomNu qI qT = 0 :=
  ⟨by simp [hBSy], by simp [hIy], by simp [hBSy, hIy]⟩

/-- Rank deficiency on the `y = 0` line: when BS, IRS, and target all lie in the `y = 0` plane,
both azimuth DoAs and the triangulation determinant vanish identically. -/
theorem collinear_y_zero_degeneracy {qBS qI qT : EuclideanSpace ℝ (Fin 3)}
    (hBSy : qBS 1 = 0) (hIy : qI 1 = 0) (hTy : qT 1 = 0) :
    geomMu qBS qT = 0 ∧ geomMu qI qT = 0 ∧
    geomMu qI qT * geomNu qBS qT - geomMu qBS qT * geomNu qI qT = 0 :=
  collinear_y_eq_degeneracy (by rw [hBSy, hTy]) (by rw [hIy, hTy])

/-! ## Section VI: Multi-IRS Protocol Combinatorics and DoA Matching -/

/-- Total channel coherence duration across the `M + 1` adaptive sensing stages. -/
def coherenceDuration (M : ℕ) (T : Fin (M + 1) → ℕ) : ℕ := ∑ m, T m

/-- Definitional equation for `coherenceDuration`. -/
theorem coherenceDuration_def : coherenceDuration = fun M T ↦ ∑ m : Fin (M + 1), T m := by rfl

/-- Evaluation formula for `coherenceDuration`. -/
@[simp] theorem coherenceDuration_apply (M : ℕ) (T : Fin (M + 1) → ℕ) :
    coherenceDuration M T = ∑ m, T m := by rfl

/-- Decomposition of total coherence duration into stage `0` and the `M` single-IRS stages. -/
theorem coherenceDuration_eq_stage0_add (M : ℕ) (T : Fin (M + 1) → ℕ) :
    coherenceDuration M T = T 0 + ∑ m : Fin M, T m.succ := by
  rw [coherenceDuration_apply, Fin.sum_univ_succ]

/-- Activation schedule predicate: IRS `m` is turned on during `stage`. -/
def irsActiveOnStage (M : ℕ) (stage : Fin (M + 1)) (m : Fin M) : Prop := stage.val = m.val + 1

/-- Definitional equation for `irsActiveOnStage`. -/
theorem irsActiveOnStage_def : irsActiveOnStage =
    fun (M : ℕ) (stage : Fin (M + 1)) (m : Fin M) ↦ stage.val = m.val + 1 := by rfl

/-- Equivalence characterization for `irsActiveOnStage`. -/
@[simp] theorem irsActiveOnStage_iff (M : ℕ) (stage : Fin (M + 1)) (m : Fin M) :
    irsActiveOnStage M stage m ↔ stage.val = m.val + 1 := by rfl

/-- In stage `0`, all IRSs are turned off. -/
theorem irsActiveOnStage_zero (M : ℕ) (m : Fin M) : ¬ irsActiveOnStage M 0 m := by simp

/-- In stage `m + 1`, only IRS `m` is turned on. -/
theorem irsActiveOnStage_succ_iff (M : ℕ) (m j : Fin M) :
    irsActiveOnStage M m.succ j ↔ j = m := by simp [Fin.ext_iff, eq_comm]

/-- Number of unordered pairs of distinct IRSs among `M` IRSs equals `Nat.choose M 2`. -/
theorem card_irs_pairs (M : ℕ) :
    Fintype.card {s : Finset (Fin M) // s.card = 2} = Nat.choose M 2 := by
  rw [Fintype.card_congr (α := {s : Finset (Fin M) // s.card = 2})
    (β := ↥((Finset.univ : Finset (Fin M)).powersetCard 2))
    ⟨fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩,
     fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  simp

/-- Two-dimensional spatial BS-target DoA vector `(μ, ν)`. -/
noncomputable def bsDoA (qBS qT : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![geomMu qBS qT, geomNu qBS qT]

/-- Definitional equation for `bsDoA`. -/
theorem bsDoA_def : bsDoA = fun qBS qT ↦ WithLp.toLp 2 ![geomMu qBS qT, geomNu qBS qT] := by rfl

/-- Evaluation formula for `bsDoA`. -/
theorem bsDoA_apply (qBS qT : EuclideanSpace ℝ (Fin 3)) :
    bsDoA qBS qT = WithLp.toLp 2 ![geomMu qBS qT, geomNu qBS qT] := by rfl

/-- Squared Euclidean residual between a permuted candidate DoA list and estimated DoAs. -/
noncomputable def doaMatchResidual {K : ℕ}
    (cand est : Fin K → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin K)) : ℝ :=
  ∑ k, ‖cand (σ k) - est k‖ ^ 2

/-- Definitional equation for `doaMatchResidual`. -/
theorem doaMatchResidual_def {K : ℕ} : (doaMatchResidual : (Fin K → EuclideanSpace ℝ (Fin 2)) →
      (Fin K → EuclideanSpace ℝ (Fin 2)) → Equiv.Perm (Fin K) → ℝ) =
    fun cand est σ ↦ ∑ k, ‖cand (σ k) - est k‖ ^ 2 := by rfl

/-- Sum-of-squares expansion of `doaMatchResidual`. -/
@[simp] theorem doaMatchResidual_apply {K : ℕ}
    (cand est : Fin K → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin K)) :
    doaMatchResidual cand est σ = ∑ k, ‖cand (σ k) - est k‖ ^ 2 := by rfl

/-- Nonnegativity of the DoA matching residual. -/
theorem doaMatchResidual_nonneg {K : ℕ} (cand est : Fin K → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin K)) : 0 ≤ doaMatchResidual cand est σ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Generalized zero-residual characterization under an arbitrary true permutation `τ`. -/
theorem doaMatchResidual_perm_eq_zero_iff {K : ℕ}
    {cand est : Fin K → EuclideanSpace ℝ (Fin 2)} {τ σ : Equiv.Perm (Fin K)}
    (hest : Function.Injective est) (hcand : cand = est ∘ τ) :
    doaMatchResidual cand est σ = 0 ↔ σ = τ⁻¹ := by
  rw [doaMatchResidual_apply, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    hcand, Function.comp_apply, hest.eq_iff]
  exact ⟨fun h ↦ Equiv.ext fun k ↦ (Equiv.eq_symm_apply τ).mpr (h k), fun h k ↦ by subst h; simp⟩

/-- Uniqueness of least-squares DoA permutation matching: when `est` is injective and
`cand = est`, the residual vanishes if and only if `σ = 1`. -/
theorem doaMatchResidual_eq_zero_iff {K : ℕ}
    {cand est : Fin K → EuclideanSpace ℝ (Fin 2)} {σ : Equiv.Perm (Fin K)}
    (hest : Function.Injective est) (hcand : cand = est) :
    doaMatchResidual cand est σ = 0 ↔ σ = 1 := by
  simpa using doaMatchResidual_perm_eq_zero_iff (τ := 1) hest (by simpa using hcand)

/-- Strict positivity of the DoA matching residual for every non-identity permutation. -/
theorem doaMatchResidual_pos_of_ne_one {K : ℕ} {cand est : Fin K → EuclideanSpace ℝ (Fin 2)}
    {σ : Equiv.Perm (Fin K)} (hest : Function.Injective est) (hcand : cand = est)
    (hσ : σ ≠ 1) : 0 < doaMatchResidual cand est σ :=
  lt_of_le_of_ne (doaMatchResidual_nonneg cand est σ)
    (Ne.symm (mt (doaMatchResidual_eq_zero_iff hest hcand).mp hσ))

/-- Average reconstructed target location over all unordered pairs of IRSs. -/
noncomputable def avgPairwiseRecon (M : ℕ)
    (recon : Finset (Fin M) → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Nat.choose M 2 : ℝ)⁻¹ • ∑ p ∈ (Finset.univ : Finset (Fin M)).powersetCard 2, recon p

/-- Definitional equation for `avgPairwiseRecon`. -/
theorem avgPairwiseRecon_def : avgPairwiseRecon = fun M recon ↦ (Nat.choose M 2 : ℝ)⁻¹ •
    ∑ p ∈ (Finset.univ : Finset (Fin M)).powersetCard 2, recon p := by rfl

/-- Evaluation formula for `avgPairwiseRecon`. -/
@[simp] theorem avgPairwiseRecon_apply (M : ℕ)
    (recon : Finset (Fin M) → EuclideanSpace ℝ (Fin 3)) : avgPairwiseRecon M recon =
    (Nat.choose M 2 : ℝ)⁻¹ • ∑ p ∈ (Finset.univ : Finset (Fin M)).powersetCard 2, recon p := by rfl

/-- Factorial ratio representation of the pairwise averaging weight for `2 ≤ M`. -/
theorem inv_choose_two_eq_factorial_div {M : ℕ} (hM : 2 ≤ M) : (Nat.choose M 2 : ℝ)⁻¹ =
    (Nat.factorial 2 * Nat.factorial (M - 2) : ℝ) / (Nat.factorial M : ℝ) := by
  have hmul : (Nat.choose M 2 : ℝ) * (Nat.factorial 2 * Nat.factorial (M - 2) : ℝ) =
      (Nat.factorial M : ℝ) := by
    exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hM)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)),
    inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hM).ne'), hmul]

/-- Consistency of multi-IRS pairwise averaging: when every pair reconstructs `qT` and `2 ≤ M`,
the average over all unordered pairs equals `qT`. -/
theorem avg_pairwise_recon_eq {M : ℕ} (hM : 2 ≤ M)
    (recon : Finset (Fin M) → EuclideanSpace ℝ (Fin 3)) (qT : EuclideanSpace ℝ (Fin 3))
    (hrecon : ∀ p ∈ (Finset.univ : Finset (Fin M)).powersetCard 2, recon p = qT) :
    avgPairwiseRecon M recon = qT := by
  rw [avgPairwiseRecon_apply, Finset.sum_congr rfl hrecon, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hM).ne'), one_smul]

/-- Constant-sum form of pairwise averaging over unordered IRS pairs. -/
theorem avg_pairwise_const_eq {M : ℕ} (hM : 2 ≤ M) (qT : EuclideanSpace ℝ (Fin 3)) :
    (Nat.choose M 2 : ℝ)⁻¹ • ∑ _p ∈ (Finset.univ : Finset (Fin M)).powersetCard 2, qT = qT :=
  avg_pairwise_recon_eq hM (fun _ ↦ qT) qT (fun _ _ ↦ rfl)

/-! ## Section VII.B Multi-Target Numerical Setup Verification -/

/-- The three IRS positions in the multi-target numerical setup. -/
noncomputable def multiIRS (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  (match i with | 0 => ![-20, 0, 3] | 1 => ![-10, 0, 3] | 2 => ![-5, 0, 3])

/-- Definitional equation for `multiIRS`. -/
theorem multiIRS_def : multiIRS = fun i : Fin 3 ↦ WithLp.toLp 2
    (match i with | 0 => ![-20, 0, 3] | 1 => ![-10, 0, 3] | 2 => ![-5, 0, 3]) := by rfl

/-- The three target positions in the multi-target numerical setup. -/
noncomputable def multiTarget (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  (match k with | 0 => ![-10, 10, 0] | 1 => ![-20, 2, 0] | 2 => ![-5, 10, 0])

/-- Definitional equation for `multiTarget`. -/
theorem multiTarget_def : multiTarget = fun k : Fin 3 ↦ WithLp.toLp 2
    (match k with | 0 => ![-10, 10, 0] | 1 => ![-20, 2, 0] | 2 => ![-5, 10, 0]) := by rfl

private theorem norm_multiTarget2_sq : ‖multiTarget 2 - qBSWitness‖ ^ 2 = 150 := by
  rw [← norm_sq_eq_coord_sq]; simp only [multiTarget, qBSWitness]; norm_num

/-- Exact BS-target DoA for the first target (`(2/3, -1/3)`). -/
theorem multiSetup_bsDoA_target0 : geomMu qBSWitness (multiTarget 0) = 2 / 3 ∧
    geomNu qBSWitness (multiTarget 0) = -(1 / 3) := by
  have hnorm : ‖multiTarget 0 - qBSWitness‖ = 15 := by
    have hsq : ‖multiTarget 0 - qBSWitness‖ ^ 2 = 15 ^ 2 := by
      rw [← norm_sq_eq_coord_sq]; simp only [multiTarget, qBSWitness]; norm_num
    nlinarith [norm_nonneg (multiTarget 0 - qBSWitness)]
  rw [geomMu_apply, geomNu_apply, hnorm]; simp only [multiTarget, qBSWitness]; norm_num

private theorem bsDoA_eq_coord {qBS a b : EuclideanSpace ℝ (Fin 3)}
    (h : bsDoA qBS a = bsDoA qBS b) :
    geomMu qBS a = geomMu qBS b ∧ geomNu qBS a = geomNu qBS b :=
  ⟨congr_arg (· 0) h, congr_arg (· 1) h⟩

/-- The three BS-target DoA vectors in the multi-target setup are pairwise distinct. -/
theorem multiSetup_bsDoA_injective :
    Function.Injective (fun k ↦ bsDoA qBSWitness (multiTarget k)) := by
  have hlin1 : 5 * geomMu qBSWitness (multiTarget 1) +
      2 * geomNu qBSWitness (multiTarget 1) = 0 := by
    rw [geomMu_apply, geomNu_apply,
      show multiTarget 1 1 - qBSWitness 1 = 2 by simp [multiTarget, qBSWitness],
      show multiTarget 1 2 - qBSWitness 2 = -5 by simp [multiTarget, qBSWitness]]; ring
  have h01 : bsDoA qBSWitness (multiTarget 0) ≠ bsDoA qBSWitness (multiTarget 1) := fun h ↦ by
    obtain ⟨hμ, hν⟩ := bsDoA_eq_coord h
    linarith [multiSetup_bsDoA_target0.1, multiSetup_bsDoA_target0.2, hμ, hν, hlin1]
  have h02 : bsDoA qBSWitness (multiTarget 0) ≠ bsDoA qBSWitness (multiTarget 2) := fun h ↦ by
    obtain ⟨hμ, _⟩ := bsDoA_eq_coord h
    have h2 : geomMu qBSWitness (multiTarget 2) ^ 2 = 100 / 150 := by
      rw [geomMu_apply, div_pow, norm_multiTarget2_sq]
      simp only [multiTarget, qBSWitness]; norm_num
    nlinarith [multiSetup_bsDoA_target0.1, hμ, h2]
  have h12 : bsDoA qBSWitness (multiTarget 1) ≠ bsDoA qBSWitness (multiTarget 2) := fun h ↦ by
    obtain ⟨hμ, hν⟩ := bsDoA_eq_coord h
    have hy2 : multiTarget 2 1 - qBSWitness 1 = 10 := by simp [multiTarget, qBSWitness]
    have hd2 : 0 < ‖multiTarget 2 - qBSWitness‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hsq := norm_multiTarget2_sq; rw [h0] at hsq; norm_num at hsq
    have hμ2 : 0 < geomMu qBSWitness (multiTarget 2) := by
      rw [geomMu_apply, hy2]; exact div_pos (by norm_num) hd2
    linarith [show geomMu qBSWitness (multiTarget 2) + 2 * geomNu qBSWitness (multiTarget 2) = 0
      by rw [geomMu_apply, geomNu_apply, hy2,
        show multiTarget 2 2 - qBSWitness 2 = -5 by simp [multiTarget, qBSWitness]]; ring]
  intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
  all_goals first
    | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij.symm h01
    | exact absurd hij h12 | exact absurd hij.symm h02 | exact absurd hij.symm h12

/-- Unique permutation identification for the multi-target BS-target DoAs. -/
theorem multiSetup_doaMatchResidual_unique (σ : Equiv.Perm (Fin 3)) :
    doaMatchResidual (fun k ↦ bsDoA qBSWitness (multiTarget k))
      (fun k ↦ bsDoA qBSWitness (multiTarget k)) σ = 0 ↔ σ = 1 :=
  doaMatchResidual_eq_zero_iff multiSetup_bsDoA_injective rfl

/-- All 9 pairs `(multiIRS i, multiTarget k)` in the multi-target setup are distinct from the
anchors and have a nonsingular triangulation determinant. -/
theorem multiSetup_pairs_nonsingular (i k : Fin 3) :
    multiTarget k ≠ qBSWitness ∧ multiTarget k ≠ multiIRS i ∧
    geomMu (multiIRS i) (multiTarget k) * geomNu qBSWitness (multiTarget k) -
      geomMu qBSWitness (multiTarget k) * geomNu (multiIRS i) (multiTarget k) ≠ 0 := by
  have hBS : multiTarget k ≠ qBSWitness := fun h ↦ by
    have := congr_arg (· 2) h; fin_cases k <;> simp [multiTarget, qBSWitness] at this
  have hI : multiTarget k ≠ multiIRS i := fun h ↦ by
    have := congr_arg (· 2) h
    fin_cases i <;> fin_cases k <;> simp [multiTarget, multiIRS] at this
  have hnum : (multiTarget k 1 - multiIRS i 1) * (multiTarget k 2 - qBSWitness 2) -
      (multiTarget k 1 - qBSWitness 1) * (multiTarget k 2 - multiIRS i 2) ≠ 0 := by
    fin_cases i <;> fin_cases k <;> simp [multiTarget, multiIRS, qBSWitness] <;> norm_num
  have hdet : geomMu (multiIRS i) (multiTarget k) * geomNu qBSWitness (multiTarget k) -
      geomMu qBSWitness (multiTarget k) * geomNu (multiIRS i) (multiTarget k) ≠ 0 := by
    simp only [geomMu_apply, geomNu_apply]
    let dI := ‖multiTarget k - multiIRS i‖; let dB := ‖multiTarget k - qBSWitness‖
    rw [show (multiTarget k 1 - multiIRS i 1) / dI * ((multiTarget k 2 - qBSWitness 2) / dB) -
        (multiTarget k 1 - qBSWitness 1) / dB * ((multiTarget k 2 - multiIRS i 2) / dI) =
        ((multiTarget k 1 - multiIRS i 1) * (multiTarget k 2 - qBSWitness 2) -
          (multiTarget k 1 - qBSWitness 1) * (multiTarget k 2 - multiIRS i 2)) / (dI * dB) by
      ring]
    exact div_ne_zero hnum (mul_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hI)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hBS)))
  exact ⟨hBS, hI, hdet⟩

/-- Every front half-space `(multiIRS i, multiTarget k)` pair reconstructs `multiTarget k`
identically. -/
theorem multiSetup_front_halfspace_recon (i k : Fin 3)
    (hfront : multiIRS i 0 ≤ multiTarget k 0) :
    reconstructTarget3D (geomMu qBSWitness (multiTarget k)) (geomNu qBSWitness (multiTarget k))
      (geomMu (multiIRS i) (multiTarget k)) (geomNu (multiIRS i) (multiTarget k))
      qBSWitness (multiIRS i) = multiTarget k :=
  let ⟨hBS, hI, hdet⟩ := multiSetup_pairs_nonsingular i k
  reconstructTarget3D_eq_self hBS hI hfront hdet

/-- The first IRS (`multiIRS 0`) lies behind or level with all three targets in the
`x`-coordinate, so it reconstructs all three targets cleanly. -/
theorem multiSetup_irs0_recon_all (k : Fin 3) :
    reconstructTarget3D (geomMu qBSWitness (multiTarget k)) (geomNu qBSWitness (multiTarget k))
      (geomMu (multiIRS 0) (multiTarget k)) (geomNu (multiIRS 0) (multiTarget k))
      qBSWitness (multiIRS 0) = multiTarget k :=
  multiSetup_front_halfspace_recon 0 k <| by
    fin_cases k <;> simp [multiIRS, multiTarget] <;> norm_num

/-! ## Section VI.1: Multi-Target BS-Target MUSIC Identifiability (`TeX L679–680`) -/

section MultiTargetSensing
open scoped ComplexOrder Matrix

/-- Multi-target Stage-I BS received echo matrix `(∑ k, β k • A(μ_k, ν_k)) * W + N`. -/
noncomputable def multiStageISignalMatrix {K : ℕ} (β : Fin K → ℂ) (μ ν : Fin K → ℝ)
    (NBSy NBSz T₁ : ℕ) (W N : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) :
    Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ :=
  (∑ k : Fin K, β k • upaGramMatrix (μ k) (ν k) NBSy NBSz) * W + N

theorem multiStageISignalMatrix_def {K : ℕ} (β : Fin K → ℂ) (μ ν : Fin K → ℝ) (NBSy NBSz T₁ : ℕ)
    (W N : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) :
    multiStageISignalMatrix β μ ν NBSy NBSz T₁ W N =
      (∑ k : Fin K, β k • upaGramMatrix (μ k) (ν k) NBSy NBSz) * W + N := by rfl

/-- Sample coherence transforms by conjugation under left matrix multiplication. -/
theorem sampleCoherence_mul_left {n m : Type*} [Fintype n] {T : ℕ}
    (H : Matrix m n ℂ) (W : Matrix n (Fin T) ℂ) :
    sampleCoherence (H * W) = H * sampleCoherence W * Hᴴ := by
  simp only [sampleCoherence_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Spatially white sample coherence `(PBS / N_BS) • 1` is positive definite for positive power
and array size. -/
theorem whiteCoherence_posDef {PBS : ℝ} (hP : 0 < PBS) {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) :
    (whiteCoherence PBS Ny Nz).PosDef := by
  have hN : 0 < Ny * Nz := Nat.mul_pos hNy hNz
  rw [whiteCoherence_def]
  exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))

private lemma conjTranspose_sum_upaGramMatrix_mulVec {K : ℕ} (β : Fin K → ℂ) (μ ν : Fin K → ℝ)
    (NBSy NBSz : ℕ) (v : Fin NBSy × Fin NBSz → ℂ) :
    (∑ k : Fin K, β k • upaGramMatrix (μ k) (ν k) NBSy NBSz)ᴴ *ᵥ v = ∑ k : Fin K,
      (star (β k) * (star (upaResponse (μ k) (ν k) NBSy NBSz) ⬝ᵥ v)) •
        star (upaResponse (μ k) (ν k) NBSy NBSz) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, upaGramMatrix_apply, Pi.star_apply, Finset.sum_apply,
    Pi.smul_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Multi-target noiseless Stage-I MUSIC identifiability (`TeX L679–680`): when
`(sampleCoherence W).PosDef`, every `β k ≠ 0`, and the `K` UPA steering vectors are linearly
independent over `ℂ`, any noise subspace `Un` orthogonal to the signal coherence matrix annihilates
all `K` target steering vectors and attains the global minimum `0` of `musicDenominator`. -/
theorem multiStageI_orth_nullspace {K NBSy NBSz T₁ : ℕ} {κ : Type*} [Fintype κ]
    {β : Fin K → ℂ} {μ ν : Fin K → ℝ} {W : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ}
    {Un : Matrix (Fin NBSy × Fin NBSz) κ ℂ} (hW : (sampleCoherence W).PosDef)
    (hβ : ∀ k, β k ≠ 0)
    (hli : LinearIndependent ℂ (fun k ↦ upaResponse (μ k) (ν k) NBSy NBSz))
    (horth : Unᴴ * sampleCoherence (multiStageISignalMatrix β μ ν NBSy NBSz T₁ W 0) * Un = 0) :
    ∀ k : Fin K, Unᴴ *ᵥ upaResponse (μ k) (ν k) NBSy NBSz = 0 ∧
      musicDenominator Un (upaResponse (μ k) (ν k) NBSy NBSz) = 0 ∧
      ∀ μ' ν' : ℝ, musicDenominator Un (upaResponse (μ k) (ν k) NBSy NBSz) ≤
        musicDenominator Un (upaResponse μ' ν' NBSy NBSz) := by
  let H := ∑ k : Fin K, β k • upaGramMatrix (μ k) (ν k) NBSy NBSz
  rw [multiStageISignalMatrix_def, add_zero, sampleCoherence_mul_left] at horth
  have hquad : (Hᴴ * Un)ᴴ * sampleCoherence W * (Hᴴ * Un) = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using horth
  have hnull_col (c : κ) : Hᴴ *ᵥ Un.col c = 0 := by
    by_contra hne
    have hpos := (hW.dotProduct_mulVec_pos hne).ne'
    let M : Matrix (Fin NBSy × Fin NBSz) κ ℂ := Hᴴ * Un
    have hdiag : (Mᴴ * sampleCoherence W * M) c c = 0 := congrFun (congrFun hquad c) c
    have hcol : M.col c = Hᴴ *ᵥ Un.col c := by ext p; rfl
    have heq : (Mᴴ * sampleCoherence W * M) c c =
        star (M.col c) ⬝ᵥ (sampleCoherence W *ᵥ M.col c) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Matrix.col_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hcol] at heq
    exact hpos (heq.symm.trans hdiag)
  have hcol_zero (c : κ) (k : Fin K) :
      star (upaResponse (μ k) (ν k) NBSy NBSz) ⬝ᵥ Un.col c = 0 := by
    have hsum_star : ∑ k : Fin K, (star (β k) * (star (upaResponse (μ k) (ν k) NBSy NBSz) ⬝ᵥ
        Un.col c)) • star (upaResponse (μ k) (ν k) NBSy NBSz) = 0 := by
      simpa only [H, conjTranspose_sum_upaGramMatrix_mulVec] using hnull_col c
    have hsum : ∑ k : Fin K, (β k * star (star (upaResponse (μ k) (ν k) NBSy NBSz) ⬝ᵥ
        Un.col c)) • upaResponse (μ k) (ν k) NBSy NBSz = 0 := by
      ext p
      have hp := congrArg star (congrFun hsum_star p)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Pi.zero_apply,
        star_sum, star_mul, star_star, star_zero, mul_comm] using hp
    have hc := (Fintype.linearIndependent_iff.mp hli) _ hsum k
    exact star_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (hβ k))
  intro k
  have hUn : Unᴴ *ᵥ upaResponse (μ k) (ν k) NBSy NBSz = 0 := by
    ext c
    have hc := congrArg star (hcol_zero c k)
    simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply,
      Pi.star_apply, Pi.zero_apply, star_sum, star_mul, star_star, star_zero, mul_comm] using hc
  obtain ⟨h0, hmin⟩ := musicDenominator_min_of_nullspace Un hUn
  exact ⟨hUn, h0, hmin⟩

/-- Multi-target MUSIC identifiability under the orthogonal DFT codebook `dftWaveform`. -/
theorem multiTarget_music_identifiable {K NBSy NBSz T₁ : ℕ} {κ : Type*} [Fintype κ]
    {PBS : ℝ} (hP : 0 < PBS) (hNy : 0 < NBSy) (hNz : 0 < NBSz) (hT : NBSy * NBSz ≤ T₁)
    {β : Fin K → ℂ} {μ ν : Fin K → ℝ} {Un : Matrix (Fin NBSy × Fin NBSz) κ ℂ}
    (hβ : ∀ k, β k ≠ 0) (hli : LinearIndependent ℂ (fun k ↦ upaResponse (μ k) (ν k) NBSy NBSz))
    (horth : Unᴴ * sampleCoherence
      (multiStageISignalMatrix β μ ν NBSy NBSz T₁ (dftWaveform PBS NBSy NBSz T₁) 0) * Un = 0) :
    ∀ k : Fin K, Unᴴ *ᵥ upaResponse (μ k) (ν k) NBSy NBSz = 0 ∧
      musicDenominator Un (upaResponse (μ k) (ν k) NBSy NBSz) = 0 ∧
      ∀ μ' ν' : ℝ, musicDenominator Un (upaResponse (μ k) (ν k) NBSy NBSz) ≤
        musicDenominator Un (upaResponse μ' ν' NBSy NBSz) := by
  have hpos : (sampleCoherence (dftWaveform PBS NBSy NBSz T₁)).PosDef := by
    rw [sampleCoherence_dftWaveform hP.le hNy hNz hT]; exact whiteCoherence_posDef hP hNy hNz
  exact multiStageI_orth_nullspace hpos hβ hli horth

/-! ## Section VI.2: Multi-Target IRS-Target DoA Scanning (`TeX L681–683`) -/

/-- Multi-target noiseless Stage-II IRS scan signal `ỹ_{BS}^{II}` (`TeX L683`). -/
noncomputable def multiCaseISignal {K : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (Nry Nrz : ℕ)
    (wIRS : Fin Nry × Fin Nrz → ℂ) : ℂ :=
  ∑ k : Fin K, α k * (upaResponse (μ k) (ν k) Nry Nrz ⬝ᵥ wIRS) ^ 2

theorem multiCaseISignal_def {K : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (Nry Nrz : ℕ)
    (wIRS : Fin Nry × Fin Nrz → ℂ) :
    multiCaseISignal α μ ν Nry Nrz wIRS =
      ∑ k : Fin K, α k * (upaResponse (μ k) (ν k) Nry Nrz ⬝ᵥ wIRS) ^ 2 := by rfl

@[simp] theorem multiCaseISignal_apply {K : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (Nry Nrz : ℕ)
    (wIRS : Fin Nry × Fin Nrz → ℂ) :
    multiCaseISignal α μ ν Nry Nrz wIRS =
      ∑ k : Fin K, α k * (upaResponse (μ k) (ν k) Nry Nrz ⬝ᵥ wIRS) ^ 2 := by rfl

/-- Kronecker-separable expansion of `multiCaseISignal`. -/
theorem multiCaseISignal_sep {K : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (Nry Nrz : ℕ)
    (wy : Fin Nry → ℂ) (wz : Fin Nrz → ℂ) :
    multiCaseISignal α μ ν Nry Nrz (fun p ↦ wy p.1 * wz p.2) =
      ∑ k : Fin K, α k * (steeringVector (μ k) Nry ⬝ᵥ wy) ^ 2 *
        (steeringVector (ν k) Nrz ⬝ᵥ wz) ^ 2 := by
  rw [multiCaseISignal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsep : upaResponse (μ k) (ν k) Nry Nrz ⬝ᵥ (fun p ↦ wy p.1 * wz p.2) =
      (steeringVector (μ k) Nry ⬝ᵥ wy) * (steeringVector (ν k) Nrz ⬝ᵥ wz) := by
    simp only [dotProduct, Fintype.sum_prod_type, upaResponse_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsep]; ring

/-- DFT orthogonality of ULA steering vectors separated by `2 * m / N` (`0 < |m| < N`). -/
theorem steeringVector_dotProduct_star_eq_zero_of_diff {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm0 : m ≠ 0) (hmN : |m| < (N : ℤ)) {μ₁ μ₂ : ℝ} (hdiff : μ₁ - μ₂ = 2 * (m : ℝ) / (N : ℝ)) :
    steeringVector μ₁ N ⬝ᵥ star (steeringVector μ₂ N) = 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let c : ℂ := Complex.exp (Complex.I * (((1 - (N : ℝ)) * Real.pi * (m : ℝ) /
    (N : ℝ) : ℝ) : ℂ))
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hterm (k : Fin N) : steeringVector μ₁ N k * star (steeringVector μ₂ N) k =
      c * ζ ^ (k : ℕ) := by
    have hstar := congrFun (star_steeringVector μ₂ N) k
    rw [hstar, steeringVector_apply, steeringVector_apply, ← Complex.exp_add]
    dsimp only [c, ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    have hsub : (μ₁ - μ₂ : ℂ) = 2 * (m : ℂ) / (N : ℂ) := by exact_mod_cast hdiff
    calc Complex.I * ↑((2 * ↑↑k - ↑N + 1) * Real.pi * μ₁ / 2) +
          Complex.I * ↑((2 * ↑↑k - ↑N + 1) * Real.pi * -μ₂ / 2)
        = Complex.I * (((2 * (k : ℂ) - (N : ℂ) + 1) * Real.pi * (μ₁ - μ₂ : ℂ)) / 2) := by
          push_cast; ring
      _ = Complex.I * ↑((1 - ↑N) * Real.pi * ↑m / ↑N) +
            ↑↑k * (Complex.I * ↑(2 * Real.pi * ↑m / ↑N)) := by
          rw [hsub]; push_cast; field_simp [hN_ne]; ring
  have hsum : steeringVector μ₁ N ⬝ᵥ star (steeringVector μ₂ N) =
      c * ∑ k ∈ Finset.range N, ζ ^ k := by
    rw [dotProduct, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range]
  have hζ_ne : ζ ≠ 1 := by
    intro h1; dsimp only [ζ] at h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
    have hqC : (m : ℂ) / (N : ℂ) = (q : ℂ) := mul_right_cancel₀
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi : ℂ) * Complex.I ≠ 0) (by
        rw [show (m : ℂ) / (N : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) by push_cast; ring, hq])
    have hqZ : m = q * (N : ℤ) := by
      have hqR : (m : ℝ) / (N : ℝ) = (q : ℝ) := by exact_mod_cast hqC
      exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp hqR
    have hq0 : q = 0 := by nlinarith [abs_lt.mp hmN]
    subst hq0; rw [zero_mul] at hqZ; exact hm0 hqZ
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) /
      (N : ℝ) : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN_ne],
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hsum, geom_sum_eq hζ_ne N, hζN, sub_self, zero_div, mul_zero]

/-- Method 1 permutation-pairing objective summing `‖ỹ_{BS}^{II}‖^2` over the `K` beams
pairing `μ j` with `ν (σ j)` (`TeX L683`). -/
noncomputable def method1PermScore {K : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (Nry Nrz : ℕ)
    (σ : Equiv.Perm (Fin K)) : ℝ :=
  ∑ j : Fin K, ‖multiCaseISignal α μ ν Nry Nrz
    (fun p ↦ star (steeringVector (μ j) Nry p.1) * star (steeringVector (ν (σ j)) Nrz p.2))‖ ^ 2

theorem method1PermScore_def {K : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (Nry Nrz : ℕ)
    (σ : Equiv.Perm (Fin K)) :
    method1PermScore α μ ν Nry Nrz σ = ∑ j : Fin K, ‖multiCaseISignal α μ ν Nry Nrz
      (fun p ↦ star (steeringVector (μ j) Nry p.1) *
        star (steeringVector (ν (σ j)) Nrz p.2))‖ ^ 2 := by rfl

/-- **Method 1 unique global maximization (`TeX L683`)**: when candidate azimuth/elevation DoAs
are orthogonal off the diagonal, `method1PermScore` equals
`(Nry * Nrz)^4 * ∑_{σ j = j} ‖α j‖^2` and is uniquely maximized at `σ = 1` when `α k ≠ 0`. -/
theorem multiCaseISignal_method1_perm_sum_max {K Nry Nrz : ℕ} (α : Fin K → ℂ) (μ ν : Fin K → ℝ)
    (hμ : ∀ j k : Fin K, j ≠ k →
      steeringVector (μ k) Nry ⬝ᵥ star (steeringVector (μ j) Nry) = 0)
    (hν : ∀ j k : Fin K, j ≠ k →
      steeringVector (ν k) Nrz ⬝ᵥ star (steeringVector (ν j) Nrz) = 0)
    (σ : Equiv.Perm (Fin K)) :
    method1PermScore α μ ν Nry Nrz σ =
      ((Nry * Nrz : ℕ) : ℝ) ^ 4 *
        ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j ↦ σ j = j), ‖α j‖ ^ 2 ∧
    method1PermScore α μ ν Nry Nrz σ ≤ method1PermScore α μ ν Nry Nrz 1 ∧
    ((∀ k, α k ≠ 0) → 0 < Nry → 0 < Nrz →
      (method1PermScore α μ ν Nry Nrz σ = method1PermScore α μ ν Nry Nrz 1 ↔ σ = 1)) := by
  have hformula_gen (σ' : Equiv.Perm (Fin K)) : method1PermScore α μ ν Nry Nrz σ' =
      ((Nry * Nrz : ℕ) : ℝ) ^ 4 *
        ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j ↦ σ' j = j), ‖α j‖ ^ 2 := by
    have hterm (j : Fin K) :
        ‖multiCaseISignal α μ ν Nry Nrz (fun p ↦ star (steeringVector (μ j) Nry p.1) *
            star (steeringVector (ν (σ' j)) Nrz p.2))‖ ^ 2 =
          if σ' j = j then ((Nry * Nrz : ℕ) : ℝ) ^ 4 * ‖α j‖ ^ 2 else 0 := by
      have hsep : multiCaseISignal α μ ν Nry Nrz (fun p ↦ star (steeringVector (μ j) Nry p.1) *
            star (steeringVector (ν (σ' j)) Nrz p.2)) =
          ∑ k : Fin K, α k * (steeringVector (μ k) Nry ⬝ᵥ star (steeringVector (μ j) Nry)) ^ 2 *
            (steeringVector (ν k) Nrz ⬝ᵥ star (steeringVector (ν (σ' j)) Nrz)) ^ 2 :=
        multiCaseISignal_sep α μ ν Nry Nrz
          (star (steeringVector (μ j) Nry)) (star (steeringVector (ν (σ' j)) Nrz))
      rw [hsep, Finset.sum_eq_single j
        (fun k _ hkj ↦ by rw [hμ j k hkj.symm]; ring) (by simp)]
      rw [dotProduct_comm, star_steeringVector_dotProduct_self]
      by_cases hσj : σ' j = j
      · simp only [hσj, ↓reduceIte]
        rw [dotProduct_comm, star_steeringVector_dotProduct_self]
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
        push_cast; ring
      · simp only [hσj, ↓reduceIte, hν (σ' j) j hσj]; simp
    rw [method1PermScore_def, Finset.sum_congr rfl fun j _ ↦ hterm j,
      ← Finset.sum_filter, ← Finset.mul_sum]
  have hformula := hformula_gen σ
  have hid : method1PermScore α μ ν Nry Nrz 1 =
      ((Nry * Nrz : ℕ) : ℝ) ^ 4 * ∑ j : Fin K, ‖α j‖ ^ 2 := by
    simp [hformula_gen 1]
  have hle : method1PermScore α μ ν Nry Nrz σ ≤ method1PermScore α μ ν Nry Nrz 1 := by
    rw [hformula, hid]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
      (by positivity)
  refine ⟨hformula, hle, fun hα hNy hNz ↦ ⟨fun heq ↦ ?_, fun h1 ↦ by subst h1; rfl⟩⟩
  rw [hformula, hid] at heq
  have hposN : ((Nry * Nrz : ℕ) : ℝ) ^ 4 ≠ 0 := by
    have : 0 < Nry * Nrz := Nat.mul_pos hNy hNz; positivity
  have hsum_eq : ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j ↦ σ j = j), ‖α j‖ ^ 2 =
      ∑ j : Fin K, ‖α j‖ ^ 2 := mul_left_cancel₀ hposN heq
  by_contra hσne
  have hex : ∃ j : Fin K, σ j ≠ j := by
    by_contra hall; push Not at hall; exact hσne (Equiv.ext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hsub_le : ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j ↦ σ j = j), ‖α j‖ ^ 2 ≤
      ∑ j ∈ Finset.univ.erase j₀, ‖α j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_erase.mpr ⟨fun he ↦ hj₀ (he ▸ (Finset.mem_filter.mp hj).2),
        Finset.mem_univ _⟩)
      (fun _ _ _ ↦ sq_nonneg _)
  have hlt : ∑ j ∈ Finset.univ.erase j₀, ‖α j‖ ^ 2 < ∑ j : Fin K, ‖α j‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (hα j₀))]
  linarith

/-- Non-vacuity witness for Method 1 (`K = 2`, `2 × 2` IRS): the identity permutation strictly
beats the transposition (`1280 > 0`). -/
theorem witness_method1_perm_K2 :
    let α : Fin 2 → ℂ := ![1, 2]
    let μ : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
    method1PermScore α μ μ 2 2 1 = 1280 ∧
    method1PermScore α μ μ 2 2 (Equiv.swap 0 1) = 0 ∧
    (∀ σ : Equiv.Perm (Fin 2),
      method1PermScore α μ μ 2 2 σ = method1PermScore α μ μ 2 2 1 ↔ σ = 1) := by
  intro α μ
  have horth : ∀ j k : Fin 2, j ≠ k →
      steeringVector (μ k) 2 ⬝ᵥ star (steeringVector (μ j) 2) = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact steeringVector_dotProduct_star_eq_zero_of_diff (by decide) (m := 1) (by decide)
        (by decide) (by norm_num [μ])
    · exact steeringVector_dotProduct_star_eq_zero_of_diff (by decide) (m := -1) (by decide)
        (by decide) (by norm_num [μ])
    · exact absurd rfl hjk
  have hα : ∀ k : Fin 2, α k ≠ 0 := fun k ↦ by fin_cases k <;> simp [α]
  refine ⟨?_, ?_, fun σ ↦ (multiCaseISignal_method1_perm_sum_max α μ μ horth horth σ).2.2 hα
    (by decide) (by decide)⟩
  · have h := (multiCaseISignal_method1_perm_sum_max α μ μ horth horth 1).1
    rw [h]; simp [α, Fin.sum_univ_two]; norm_num
  · have h := (multiCaseISignal_method1_perm_sum_max α μ μ horth horth (Equiv.swap 0 1)).1
    rw [h]; have hflt : (Finset.univ : Finset (Fin 2)).filter
        (fun j ↦ (Equiv.swap (0 : Fin 2) 1) j = j) = ∅ := by decide
    rw [hflt, Finset.sum_empty, mul_zero]

/-- **Method 2 joint 2D grid scanning (`TeX L683`)**: when target angles lie on grid pairs
`(k₀ k, l₀ k)` that are pairwise distinct in `Fin T₂y × Fin T₂z` and off-target grid steering
vectors are orthogonal, `‖multiCaseISignal‖^2` equals `(Nry * Nrz)^4 * ‖α k‖^2` at `(k₀ k, l₀ k)`
and vanishes at every non-target grid point. -/
theorem multiCaseISignal_method2_joint2D {K Nry Nrz T₂y T₂z : ℕ}
    (α : Fin K → ℂ) (μ ν : Fin K → ℝ) (k₀ : Fin K → Fin T₂y) (l₀ : Fin K → Fin T₂z)
    (hμon : ∀ k, μ k = irsGridAngle T₂y (k₀ k))
    (hνon : ∀ k, ν k = irsGridAngle T₂z (l₀ k))
    (hμorth : ∀ k i, i ≠ k₀ k →
      steeringVector (μ k) Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y i) Nry) = 0)
    (hνorth : ∀ k j, j ≠ l₀ k →
      steeringVector (ν k) Nrz ⬝ᵥ star (steeringVector (irsGridAngle T₂z j) Nrz) = 0)
    (hinj : Function.Injective (fun k ↦ (k₀ k, l₀ k))) (i : Fin T₂y) (j : Fin T₂z) :
    (∀ k : Fin K, i = k₀ k → j = l₀ k →
      ‖multiCaseISignal α μ ν Nry Nrz (irsScanBeam Nry Nrz T₂y T₂z i j)‖ ^ 2 =
        ((Nry * Nrz : ℕ) : ℝ) ^ 4 * ‖α k‖ ^ 2) ∧
    ((∀ k : Fin K, (i, j) ≠ (k₀ k, l₀ k)) →
      ‖multiCaseISignal α μ ν Nry Nrz (irsScanBeam Nry Nrz T₂y T₂z i j)‖ ^ 2 = 0) := by
  have hbeam : irsScanBeam Nry Nrz T₂y T₂z i j = fun p ↦
      star (steeringVector (irsGridAngle T₂y i) Nry) p.1 *
        star (steeringVector (irsGridAngle T₂z j) Nrz) p.2 := by ext p; simp [irsScanBeam_apply]
  have hterm0 (k : Fin K) (hneq : (i, j) ≠ (k₀ k, l₀ k)) :
      α k * (steeringVector (μ k) Nry ⬝ᵥ star (steeringVector (irsGridAngle T₂y i) Nry)) ^ 2 *
        (steeringVector (ν k) Nrz ⬝ᵥ star (steeringVector (irsGridAngle T₂z j) Nrz)) ^ 2 = 0 := by
    by_cases hi : i = k₀ k
    · have hj : j ≠ l₀ k := fun hj ↦ hneq (Prod.ext hi hj)
      rw [hνorth k j hj]; ring
    · rw [hμorth k i hi]; ring
  refine ⟨fun k hi hj ↦ ?_, fun hnone ↦ ?_⟩
  · rw [hbeam, multiCaseISignal_sep, Finset.sum_eq_single k
      (fun k' _ hkk' ↦ hterm0 k' fun hpair ↦ hkk' (hinj (hpair.symm.trans (Prod.ext hi hj))))
      (by simp)]
    rw [hi, hj, ← hμon k, ← hνon k, dotProduct_comm, star_steeringVector_dotProduct_self,
      dotProduct_comm, star_steeringVector_dotProduct_self, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    push_cast; ring
  · rw [hbeam, multiCaseISignal_sep, Finset.sum_eq_zero fun k _ ↦ hterm0 k (hnone k), norm_zero,
      zero_pow (by decide)]

/-- Non-vacuity witness for Method 2 (`K = 2`, `3 × 3` IRS, `4 × 4` grid): distinct peaks of
`6561` and `26244` appear at `(1, 1)` and `(2, 2)` and `0` on all remaining `14` grid beams. -/
theorem witness_method2_joint2D_K2 :
    let α : Fin 2 → ℂ := ![1, 2]
    let k₀ : Fin 2 → Fin 4 := ![1, 2]
    let μ : Fin 2 → ℝ := fun k ↦ irsGridAngle 4 (k₀ k)
    Fintype.card (Fin 4 × Fin 4) = 16 ∧
    ‖multiCaseISignal α μ μ 3 3 (irsScanBeam 3 3 4 4 1 1)‖ ^ 2 = 6561 ∧
    ‖multiCaseISignal α μ μ 3 3 (irsScanBeam 3 3 4 4 2 2)‖ ^ 2 = 26244 ∧
    ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      ‖multiCaseISignal α μ μ 3 3 (irsScanBeam 3 3 4 4 i j)‖ ^ 2 = 0 := by
  intro α k₀ μ
  have hgrid (a b : Fin 4) (hdiff : (a : ℤ) - (b : ℤ) ≠ 0) (hab : |(a : ℤ) - (b : ℤ)| < 3) :
      steeringVector (irsGridAngle 4 a) 3 ⬝ᵥ star (steeringVector (irsGridAngle 4 b) 3) = 0 :=
    steeringVector_dotProduct_star_eq_zero_of_diff (by decide) hdiff hab (by
      simp only [irsGridAngle_apply]; push_cast; ring)
  have horth : ∀ (k : Fin 2) (i : Fin 4), i ≠ k₀ k →
      steeringVector (μ k) 3 ⬝ᵥ star (steeringVector (irsGridAngle 4 i) 3) = 0 := by
    intro k i hik
    fin_cases k <;> fin_cases i <;>
      first
      | exact absurd rfl hik
      | exact hgrid _ _ (by decide) (by decide)
  have hinj : Function.Injective (fun k ↦ (k₀ k, k₀ k)) := fun a b h ↦ by
    have := congrArg Prod.fst h; fin_cases a <;> fin_cases b <;> simp_all [k₀]
  refine ⟨by simp, ?_, ?_, fun i j h1 h2 ↦ ?_⟩
  · have h := (multiCaseISignal_method2_joint2D α μ μ k₀ k₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
      horth horth hinj 1 1).1 0 rfl rfl
    rw [h]; simp [α]; norm_num
  · have h := (multiCaseISignal_method2_joint2D α μ μ k₀ k₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
      horth horth hinj 2 2).1 1 rfl rfl
    rw [h]; simp [α]; norm_num
  · refine (multiCaseISignal_method2_joint2D α μ μ k₀ k₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
      horth horth hinj i j).2 fun k ↦ ?_
    fin_cases k <;> simp [k₀, h1, h2]

/-! ## Section VI.3: End-to-End Multi-Target Matching, Averaging & Collinear-IRS Note -/

/-- Candidate 3D target locations reconstructed from unordered IRS pair `p = {m₁, m₂}` under
IRS pairing permutation `ρ : Equiv.Perm (Fin K)`. -/
noncomputable def pairCandLocs {M K : ℕ} (qI : Fin M → EuclideanSpace ℝ (Fin 3))
    (ωI : Fin M → Fin K → EuclideanSpace ℝ (Fin 2)) (p : Finset (Fin M)) (hp : p.card = 2)
    (ρ : Equiv.Perm (Fin K)) (j : Fin K) : EuclideanSpace ℝ (Fin 3) :=
  let hne : p.Nonempty := Finset.card_pos.mp (by omega)
  let m₁ := p.min' hne
  let m₂ := p.max' hne
  reconstructTarget3D (ωI m₁ j 0) (ωI m₁ j 1) (ωI m₂ (ρ j) 0) (ωI m₂ (ρ j) 1) (qI m₁) (qI m₂)

theorem pairCandLocs_def {M K : ℕ} (qI : Fin M → EuclideanSpace ℝ (Fin 3))
    (ωI : Fin M → Fin K → EuclideanSpace ℝ (Fin 2)) (p : Finset (Fin M)) (hp : p.card = 2)
    (ρ : Equiv.Perm (Fin K)) (j : Fin K) :
    let hne : p.Nonempty := Finset.card_pos.mp (by omega)
    pairCandLocs qI ωI p hp ρ j = reconstructTarget3D (ωI (p.min' hne) j 0)
      (ωI (p.min' hne) j 1) (ωI (p.max' hne) (ρ j) 0) (ωI (p.max' hne) (ρ j) 1)
      (qI (p.min' hne)) (qI (p.max' hne)) := by rfl

/-- **End-to-end Section VI.3 localization theorem (`TeX L685–695`)**: under non-ghost DoA
distinctness, BS-target DoA injectivity, front half-space illumination, and nonsingular pairwise
IRS triangulation, least-squares DoA matching uniquely recovers `(ρOpt, σOpt)` on every unordered
IRS pair and `avgPairwiseRecon` recovers every true target location `qT (τBS k)` identically. -/
theorem multiTarget_endToEnd_localization {M K : ℕ} (hM : 2 ≤ M)
    (qBS : EuclideanSpace ℝ (Fin 3)) (qI : Fin M → EuclideanSpace ℝ (Fin 3))
    (qT : Fin K → EuclideanSpace ℝ (Fin 3)) (τBS : Equiv.Perm (Fin K))
    (τI : Fin M → Equiv.Perm (Fin K))
    (hBS_inj : Function.Injective (fun k ↦ bsDoA qBS (qT k)))
    (hne : ∀ m k, qT k ≠ qI m) (hfront : ∀ m k, qI m 0 ≤ qT k 0)
    (hdet : ∀ m₁ m₂ k, m₁ ≠ m₂ →
      geomMu (qI m₂) (qT k) * geomNu (qI m₁) (qT k) -
        geomMu (qI m₁) (qT k) * geomNu (qI m₂) (qT k) ≠ 0)
    (ωI : Fin M → Fin K → EuclideanSpace ℝ (Fin 2))
    (hωI : ∀ m k, ωI m k = bsDoA (qI m) (qT (τI m k)))
    (ωBS : Fin K → EuclideanSpace ℝ (Fin 2))
    (hωBS : ∀ k, ωBS k = bsDoA qBS (qT (τBS k)))
    (hnoGhost : ∀ (p : Finset (Fin M)) (hp : p.card = 2) (ρ : Equiv.Perm (Fin K)),
      (∀ j, ∃ k, bsDoA qBS (pairCandLocs qI ωI p hp ρ j) = bsDoA qBS (qT k)) →
        let hneP : p.Nonempty := Finset.card_pos.mp (by omega)
        ρ = (τI (p.max' hneP))⁻¹ * τI (p.min' hneP)) :
    let ρOpt (p : Finset (Fin M)) (hp : p.card = 2) : Equiv.Perm (Fin K) :=
      let hneP : p.Nonempty := Finset.card_pos.mp (by omega)
      (τI (p.max' hneP))⁻¹ * τI (p.min' hneP)
    let σOpt (p : Finset (Fin M)) (hp : p.card = 2) : Equiv.Perm (Fin K) :=
      let hneP : p.Nonempty := Finset.card_pos.mp (by omega)
      (τI (p.min' hneP))⁻¹ * τBS
    (∀ (p : Finset (Fin M)) (hp : p.card = 2) (ρ σ : Equiv.Perm (Fin K)),
      doaMatchResidual (fun j ↦ bsDoA qBS (pairCandLocs qI ωI p hp ρ j)) ωBS σ = 0 ↔
        ρ = ρOpt p hp ∧ σ = σOpt p hp) ∧
    (∀ k : Fin K,
      avgPairwiseRecon M (fun p ↦ if hp : p.card = 2 then
        pairCandLocs qI ωI p hp (ρOpt p hp) (σOpt p hp k) else 0) = qT (τBS k)) := by
  intro ρOpt σOpt
  have hpair_recon (p : Finset (Fin M)) (hp : p.card = 2) (j : Fin K) :
      let hneP : p.Nonempty := Finset.card_pos.mp (by omega)
      pairCandLocs qI ωI p hp (ρOpt p hp) j = qT (τI (p.min' hneP) j) := by
    intro hneP; let m₁ := p.min' hneP; let m₂ := p.max' hneP
    have hmne : m₁ ≠ m₂ := fun heq ↦ by
      have hsub : p ⊆ {m₁} := fun x hx ↦ Finset.mem_singleton.mpr
        (le_antisymm (heq ▸ Finset.le_max' p x hx) (Finset.min'_le p x hx))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle; omega
    have hρj : τI m₂ (ρOpt p hp j) = τI m₁ j := by
      dsimp only [ρOpt, m₁, m₂]; simp only [Equiv.Perm.coe_mul, Function.comp_apply]; simp
    rw [pairCandLocs_def, hωI m₁ j, hωI m₂ (ρOpt p hp j), hρj]
    simp only [bsDoA_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact reconstructTarget3D_eq_self (hne m₁ _) (hne m₂ _) (hfront m₂ _)
      (hdet m₁ m₂ _ hmne)
  have hmatch (p : Finset (Fin M)) (hp : p.card = 2) (ρ σ : Equiv.Perm (Fin K)) :
      doaMatchResidual (fun j ↦ bsDoA qBS (pairCandLocs qI ωI p hp ρ j)) ωBS σ = 0 ↔
        ρ = ρOpt p hp ∧ σ = σOpt p hp := by
    let hneP : p.Nonempty := Finset.card_pos.mp (by omega)
    let m₁ := p.min' hneP
    have hωBS_eq : ωBS = (fun k ↦ bsDoA qBS (qT k)) ∘ τBS := funext hωBS
    have hest : Function.Injective ωBS := hωBS_eq ▸ hBS_inj.comp τBS.injective
    constructor
    · intro hres
      rw [doaMatchResidual_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hres
      have hρ : ρ = ρOpt p hp := hnoGhost p hp ρ fun j ↦ ⟨τBS (σ⁻¹ j), by
        have h := hres (σ⁻¹ j) (Finset.mem_univ _)
        rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
        simpa [hωBS] using h⟩
      subst hρ
      have hcand : (fun j ↦ bsDoA qBS (pairCandLocs qI ωI p hp (ρOpt p hp) j)) =
          ωBS ∘ (τBS⁻¹ * τI m₁) := by
        ext j; rw [hpair_recon p hp j, Function.comp_apply, hωBS]; simp [m₁]
      have h0 : doaMatchResidual (fun j ↦ bsDoA qBS (pairCandLocs qI ωI p hp (ρOpt p hp) j))
          ωBS σ = 0 := by
        rw [doaMatchResidual_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        exact fun k hk ↦ hres k hk
      have hσ : σ = (τBS⁻¹ * τI m₁)⁻¹ := (doaMatchResidual_perm_eq_zero_iff hest hcand).mp h0
      refine ⟨rfl, ?_⟩; rw [hσ]; simp [σOpt, m₁]
    · rintro ⟨rfl, rfl⟩
      have hcand : (fun j ↦ bsDoA qBS (pairCandLocs qI ωI p hp (ρOpt p hp) j)) =
          ωBS ∘ (τBS⁻¹ * τI m₁) := by
        ext j; rw [hpair_recon p hp j, Function.comp_apply, hωBS]; simp [m₁]
      refine (doaMatchResidual_perm_eq_zero_iff hest hcand).mpr ?_
      simp [σOpt, m₁]
  refine ⟨hmatch, fun k ↦ avg_pairwise_recon_eq hM _ _ fun p hp ↦ ?_⟩
  have hcard : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  simp only [hcard, ↓reduceDIte]
  rw [hpair_recon p hcard]; simp [σOpt]

/-- Rank deficiency when two IRSs share the same `(y, z)` coordinates (such as `multiIRS` in
Section VII.B `TeX L809`): their triangulation determinant vanishes identically for every target
`qT`. Compare `witness_multiTarget_nonCollinear_M3_K2` for a non-collinear `M = 3` layout. -/
theorem collinear_irs_pair_det_zero {q₁ q₂ qT : EuclideanSpace ℝ (Fin 3)}
    (hy : q₁ 1 = q₂ 1) (hz : q₁ 2 = q₂ 2) :
    geomMu q₂ qT * geomNu q₁ qT - geomMu q₁ qT * geomNu q₂ qT = 0 := by
  simp only [geomMu_apply, geomNu_apply, hy, hz]; ring

private lemma reconY_geom_eq {q₁ q₂ a b : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ q₁) (hb : b ≠ q₂)
    (hden : (b 1 - q₂ 1) * (a 2 - q₁ 2) - (a 1 - q₁ 1) * (b 2 - q₂ 2) ≠ 0) :
    reconY (geomMu q₁ a) (geomNu q₁ a) (geomMu q₂ b) (geomNu q₂ b) q₁ q₂ =
      q₁ 1 + (a 1 - q₁ 1) * ((b 2 - q₂ 2) * (q₁ 1 - q₂ 1) - (b 1 - q₂ 1) * (q₁ 2 - q₂ 2)) /
        ((b 1 - q₂ 1) * (a 2 - q₁ 2) - (a 1 - q₁ 1) * (b 2 - q₂ 2)) := by
  have hd₁ : ‖a - q₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha)
  have hd₂ : ‖b - q₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb)
  have hdet : geomMu q₂ b * geomNu q₁ a - geomMu q₁ a * geomNu q₂ b ≠ 0 := by
    rw [geomMu_apply, geomNu_apply, geomMu_apply, geomNu_apply,
      show (b 1 - q₂ 1) / ‖b - q₂‖ * ((a 2 - q₁ 2) / ‖a - q₁‖) -
          (a 1 - q₁ 1) / ‖a - q₁‖ * ((b 2 - q₂ 2) / ‖b - q₂‖) =
        ((b 1 - q₂ 1) * (a 2 - q₁ 2) - (a 1 - q₁ 1) * (b 2 - q₂ 2)) /
          (‖b - q₂‖ * ‖a - q₁‖) by ring]
    exact div_ne_zero hden (mul_ne_zero hd₂ hd₁)
  rw [reconY_apply, reconDistBS_apply]
  simp only [geomMu_apply, geomNu_apply]
  field_simp [hd₁, hd₂, hdet, hden]

private lemma reconZ_geom_eq {q₁ q₂ a b : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ q₁) (hb : b ≠ q₂)
    (hden : (b 1 - q₂ 1) * (a 2 - q₁ 2) - (a 1 - q₁ 1) * (b 2 - q₂ 2) ≠ 0) :
    reconZ (geomMu q₁ a) (geomNu q₁ a) (geomMu q₂ b) (geomNu q₂ b) q₁ q₂ =
      q₁ 2 + (a 2 - q₁ 2) * ((b 2 - q₂ 2) * (q₁ 1 - q₂ 1) - (b 1 - q₂ 1) * (q₁ 2 - q₂ 2)) /
        ((b 1 - q₂ 1) * (a 2 - q₁ 2) - (a 1 - q₁ 1) * (b 2 - q₂ 2)) := by
  have hd₁ : ‖a - q₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha)
  have hd₂ : ‖b - q₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb)
  have hdet : geomMu q₂ b * geomNu q₁ a - geomMu q₁ a * geomNu q₂ b ≠ 0 := by
    rw [geomMu_apply, geomNu_apply, geomMu_apply, geomNu_apply,
      show (b 1 - q₂ 1) / ‖b - q₂‖ * ((a 2 - q₁ 2) / ‖a - q₁‖) -
          (a 1 - q₁ 1) / ‖a - q₁‖ * ((b 2 - q₂ 2) / ‖b - q₂‖) =
        ((b 1 - q₂ 1) * (a 2 - q₁ 2) - (a 1 - q₁ 1) * (b 2 - q₂ 2)) /
          (‖b - q₂‖ * ‖a - q₁‖) by ring]
    exact div_ne_zero hden (mul_ne_zero hd₂ hd₁)
  rw [reconZ_apply, reconDistBS_apply]
  simp only [geomMu_apply, geomNu_apply]
  field_simp [hd₁, hd₂, hdet, hden]

/-- Non-collinear `M = 3, K = 2` end-to-end witness verifying all standing hypotheses of
`multiTarget_endToEnd_localization` (including `hnoGhost`) and recovering both targets. -/
theorem witness_multiTarget_nonCollinear_M3_K2 :
    let qBS : EuclideanSpace ℝ (Fin 3) := qBSWitness
    let qI : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![
      WithLp.toLp 2 ![-20, 0, 3], WithLp.toLp 2 ![-15, 0, 6], WithLp.toLp 2 ![-10, 4, 3]]
    let qT : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![
      WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![5, 10, 0]]
    let ωI : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun m k ↦ bsDoA (qI m) (qT k)
    let ωBS : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ bsDoA qBS (qT k)
    (∀ (p : Finset (Fin 3)) (hp : p.card = 2) (ρ σ : Equiv.Perm (Fin 2)),
      doaMatchResidual (fun j ↦ bsDoA qBS (pairCandLocs qI ωI p hp ρ j)) ωBS σ = 0 ↔
        ρ = 1 ∧ σ = 1) ∧
    (∀ k : Fin 2, avgPairwiseRecon 3 (fun p ↦ if hp : p.card = 2 then
      pairCandLocs qI ωI p hp 1 k else 0) = qT k) := by
  intro qBS qI qT ωI ωBS
  have hne_BS : ∀ k : Fin 2, qT k ≠ qBS := fun k h ↦ by
    have := congr_arg (· 2) h; fin_cases k <;> simp [qT, qBS, qBSWitness] at this
  have hne_I : ∀ m : Fin 3, ∀ k : Fin 2, qT k ≠ qI m := fun m k h ↦ by
    have := congr_arg (· 2) h; fin_cases m <;> fin_cases k <;> simp [qI, qT] at this
  have hfront : ∀ m : Fin 3, ∀ k : Fin 2, qI m 0 ≤ qT k 0 := fun m k ↦ by
    fin_cases m <;> fin_cases k <;> simp [qI, qT] <;> norm_num
  have hdet : ∀ m₁ m₂ : Fin 3, ∀ k : Fin 2, m₁ ≠ m₂ →
      geomMu (qI m₂) (qT k) * geomNu (qI m₁) (qT k) -
        geomMu (qI m₁) (qT k) * geomNu (qI m₂) (qT k) ≠ 0 := by
    intro m₁ m₂ k hm
    have hnum : (qT k 1 - qI m₂ 1) * (qT k 2 - qI m₁ 2) -
        (qT k 1 - qI m₁ 1) * (qT k 2 - qI m₂ 2) ≠ 0 := by
      fin_cases m₁ <;> fin_cases m₂ <;> fin_cases k <;>
        first | exact absurd rfl hm | (simp [qI, qT]; norm_num)
    simp only [geomMu_apply, geomNu_apply]
    let d₂ := ‖qT k - qI m₂‖; let d₁ := ‖qT k - qI m₁‖
    rw [show (qT k 1 - qI m₂ 1) / d₂ * ((qT k 2 - qI m₁ 2) / d₁) -
        (qT k 1 - qI m₁ 1) / d₁ * ((qT k 2 - qI m₂ 2) / d₂) =
        ((qT k 1 - qI m₂ 1) * (qT k 2 - qI m₁ 2) -
          (qT k 1 - qI m₁ 1) * (qT k 2 - qI m₂ 2)) / (d₂ * d₁) by ring]
    exact div_ne_zero hnum (mul_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_I m₂ k)))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_I m₁ k))))
  have hdoa_eq (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 2)
      (h : bsDoA qBS x = bsDoA qBS (qT k)) :
      0 < x 1 ∧ x 1 * (-5) = (x 2 - 5) * qT k 1 := by
    have hμ : geomMu qBS x = geomMu qBS (qT k) := congr_arg (· 0) h
    have hν : geomNu qBS x = geomNu qBS (qT k) := congr_arg (· 1) h
    have hdk : 0 < ‖qT k - qBS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne_BS k))
    have hνk_neg : geomNu qBS (qT k) < 0 := by
      rw [geomNu_apply, show qT k 2 - qBS 2 = -5 by fin_cases k <;> simp [qT, qBS, qBSWitness]]
      exact div_neg_of_neg_of_pos (by norm_num) hdk
    have hμk_pos : 0 < geomMu qBS (qT k) := by
      rw [geomMu_apply]; refine div_pos ?_ hdk
      fin_cases k <;> simp [qT, qBS, qBSWitness]
    have hdx : 0 < ‖x - qBS‖ := by
      by_contra h0
      have hx0 : ‖x - qBS‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [← hν, geomNu_apply, hx0, div_zero] at hνk_neg; exact lt_irrefl 0 hνk_neg
    have hx1 : 0 < x 1 := by
      have hpos : 0 < (x 1 - qBS 1) / ‖x - qBS‖ := by
        rw [← geomMu_apply, hμ]; exact hμk_pos
      have hx_sub := (div_pos_iff_of_pos_right hdx).mp hpos
      simpa [qBS, qBSWitness] using hx_sub
    have hcross : (x 1 - qBS 1) * (qT k 2 - qBS 2) = (x 2 - qBS 2) * (qT k 1 - qBS 1) := by
      have h1 : (x 1 - qBS 1) * ‖qT k - qBS‖ = (qT k 1 - qBS 1) * ‖x - qBS‖ := by
        rw [← div_eq_div_iff hdx.ne' hdk.ne']; exact hμ
      have h2 : (x 2 - qBS 2) * ‖qT k - qBS‖ = (qT k 2 - qBS 2) * ‖x - qBS‖ := by
        rw [← div_eq_div_iff hdx.ne' hdk.ne']; exact hν
      have hmul : (x 1 - qBS 1) * (qT k 2 - qBS 2) * ‖qT k - qBS‖ * ‖x - qBS‖ =
          (x 2 - qBS 2) * (qT k 1 - qBS 1) * ‖qT k - qBS‖ * ‖x - qBS‖ := by
        calc (x 1 - qBS 1) * (qT k 2 - qBS 2) * ‖qT k - qBS‖ * ‖x - qBS‖
            = ((x 1 - qBS 1) * ‖qT k - qBS‖) * ((qT k 2 - qBS 2) * ‖x - qBS‖) := by ring
          _ = ((qT k 1 - qBS 1) * ‖x - qBS‖) * ((x 2 - qBS 2) * ‖qT k - qBS‖) := by rw [h1, h2]
          _ = (x 2 - qBS 2) * (qT k 1 - qBS 1) * ‖qT k - qBS‖ * ‖x - qBS‖ := by ring
      exact mul_right_cancel₀ hdk.ne' (mul_right_cancel₀ hdx.ne' hmul)
    refine ⟨hx1, ?_⟩
    simpa [qBS, qBSWitness, show qT k 2 - 5 = -5 by fin_cases k <;> simp [qT]] using hcross
  have hBS_inj : Function.Injective (fun k ↦ bsDoA qBS (qT k)) := fun a b hab ↦ by
    obtain ⟨_, hc⟩ := hdoa_eq (qT a) b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [qT] at hc; norm_num at hc)
  have hnoGhost : ∀ (p : Finset (Fin 3)) (hp : p.card = 2) (ρ : Equiv.Perm (Fin 2)),
      (∀ j, ∃ k, bsDoA qBS (pairCandLocs qI ωI p hp ρ j) = bsDoA qBS (qT k)) → ρ = 1 := by
    intro p hp ρ hall
    let hneP : p.Nonempty := Finset.card_pos.mp (by omega)
    by_contra hρ
    have h01 : ρ 0 = 1 ∧ ρ 1 = 0 := by
      have h2 (x : Fin 2) : x = 0 ∨ x = 1 := match x with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr rfl
      rcases h2 (ρ 0) with h0 | h0 <;> rcases h2 (ρ 1) with h1 | h1
      · exact absurd (ρ.injective (h0.trans h1.symm)) (by decide)
      · exact absurd (Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1]) hρ
      · exact ⟨h0, h1⟩
      · exact absurd (ρ.injective (h0.trans h1.symm)) (by decide)
    let m₁ := p.min' hneP; let m₂ := p.max' hneP
    have hmlt : m₁ < m₂ := by
      have hmne : m₁ ≠ m₂ := fun heq ↦ by
        have hsub : p ⊆ {m₁} := fun x hx ↦ Finset.mem_singleton.mpr
          (le_antisymm (heq ▸ Finset.le_max' p x hx) (Finset.min'_le p x hx))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle; omega
      exact lt_of_le_of_ne (Finset.min'_le p m₂ (Finset.max'_mem p hneP)) hmne
    have h3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := match x with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => Or.inr (Or.inr rfl)
    rcases h3 m₁ with hm₁ | hm₁ | hm₁ <;> rcases h3 m₂ with hm₂ | hm₂ | hm₂ <;>
      try (rw [hm₁, hm₂] at hmlt; exact absurd hmlt (by decide))
    · obtain ⟨k, hk⟩ := hall 0
      obtain ⟨hx1, _⟩ := hdoa_eq _ k hk
      have hy_val : (pairCandLocs qI ωI p hp ρ 0) 1 = -(10 / 3) := by
        rw [pairCandLocs_def]; change reconY (ωI m₁ 0 0) (ωI m₁ 0 1) (ωI m₂ (ρ 0) 0)
          (ωI m₂ (ρ 0) 1) (qI m₁) (qI m₂) = -(10 / 3)
        rw [hm₁, hm₂, h01.1]
        simpa [ωI, bsDoA_apply] using
          (reconY_geom_eq (hne_I 0 0) (hne_I 1 1) (by simp [qI, qT]; norm_num)).trans
            (by simp [qI, qT]; norm_num)
      linarith
    · obtain ⟨k, hk⟩ := hall 0
      obtain ⟨hx1, _⟩ := hdoa_eq _ k hk
      have hy_val : (pairCandLocs qI ωI p hp ρ 0) 1 = -2 := by
        rw [pairCandLocs_def]; change reconY (ωI m₁ 0 0) (ωI m₁ 0 1) (ωI m₂ (ρ 0) 0)
          (ωI m₂ (ρ 0) 1) (qI m₁) (qI m₂) = -2
        rw [hm₁, hm₂, h01.1]
        simpa [ωI, bsDoA_apply] using
          (reconY_geom_eq (hne_I 0 0) (hne_I 2 1) (by simp [qI, qT]; norm_num)).trans
            (by simp [qI, qT]; norm_num)
      linarith
    · obtain ⟨k, hk⟩ := hall 1
      obtain ⟨_, hc⟩ := hdoa_eq _ k hk
      have hy_val : (pairCandLocs qI ωI p hp ρ 1) 1 = 30 / 7 := by
        rw [pairCandLocs_def]; change reconY (ωI m₁ 1 0) (ωI m₁ 1 1) (ωI m₂ (ρ 1) 0)
          (ωI m₂ (ρ 1) 1) (qI m₁) (qI m₂) = 30 / 7
        rw [hm₁, hm₂, h01.2]
        simpa [ωI, bsDoA_apply] using
          (reconY_geom_eq (hne_I 1 1) (hne_I 2 0) (by simp [qI, qT]; norm_num)).trans
            (by simp [qI, qT]; norm_num)
      have hz_val : (pairCandLocs qI ωI p hp ρ 1) 2 = 24 / 7 := by
        rw [pairCandLocs_def]; change reconZ (ωI m₁ 1 0) (ωI m₁ 1 1) (ωI m₂ (ρ 1) 0)
          (ωI m₂ (ρ 1) 1) (qI m₁) (qI m₂) = 24 / 7
        rw [hm₁, hm₂, h01.2]
        simpa [ωI, bsDoA_apply] using
          (reconZ_geom_eq (hne_I 1 1) (hne_I 2 0) (by simp [qI, qT]; norm_num)).trans
            (by simp [qI, qT]; norm_num)
      rw [hy_val, hz_val] at hc
      fin_cases k <;> simp [qT] at hc <;> norm_num at hc
  simpa using multiTarget_endToEnd_localization (M := 3) (K := 2) (by decide) qBS qI qT 1
    (fun _ ↦ 1) hBS_inj hne_I hfront hdet ωI (fun _ _ ↦ rfl) ωBS (fun _ ↦ rfl)
    (fun p hp ρ hall ↦ by simpa using hnoGhost p hp ρ hall)

end MultiTargetSensing

end Papers.arxiv_2310_15574
