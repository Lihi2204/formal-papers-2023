module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and
   Jong-Han Kim, "Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex
   Constraints", arXiv:2310.00398 (2023-09-30), https://arxiv.org/abs/2310.00398.
   Original paper copyright (c) 2023 Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and Jong-Han Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Discrete-Time Optimal Impact Angle Guidance Problem Formulation

Formalization of Section 2.1 (`\label{sec:optimal_guidance}`, `\eqref{eq1}`, `\eqref{eq2}`,
`\eqref{eq3}`) and the operator splittings `(7a)`–`(7c)` of Gyubin Park, Jiwoo Choi, Da Hoon Jeong,
and Jong-Han Kim, *"Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex
Constraints"* (`large-divert.tex`).

## Main declarations

- **Stacked control and complex heading carriers**:
  - `OptimalGuidance.stackControlEquiv` (isometry on `PiLp 2` trajectories into
    `EuclideanSpace ℝ (Fin N × Fin 2)`), `OptimalGuidance.stackControlLinearEquiv`,
    `OptimalGuidance.norm_sq_stackControlEquiv`,
    `OptimalGuidance.sum_norm_sq_eq_norm_sq_stackControlLinearEquiv`: exact isometric and linear
    stackings of discrete maneuver trajectories.
  - `OptimalGuidance.controlEnergy`, `OptimalGuidance.toComplexEquiv`,
    `OptimalGuidance.hasHeadingAngle`, `OptimalGuidance.hasHeadingAngle_iff_arg_of_mem_Ioc`,
    `OptimalGuidance.hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo`,
    `OptimalGuidance.hasHeadingAngle_iff_tan_pos_of_mem_Ioo`: quadratic control energy and planar
    heading-angle characterizations.
- **Discrete-time guidance dynamics via `Dynamics.stateRollout`**:
  - `OptimalGuidance.extendControl`, `OptimalGuidance.guidanceStep`, `OptimalGuidance.stateTraj`,
    `OptimalGuidance.posTraj`, `OptimalGuidance.velTraj`, `OptimalGuidance.losVec`,
    `OptimalGuidance.isStateTrajectoryUpTo_guidance_iff`: discrete-time kinematics `(1a)`–`(1c)`.
  - `OptimalGuidance.velTraj_eq_add_sum`, `OptimalGuidance.posTraj_eq_add_sum`,
    `OptimalGuidance.losVec_eq_add_sum`: closed-form affine rollout identities.
- **Explicit linear operators and constant vectors for `(2a)` and `(7a)`–`(7c)`**:
  - `OptimalGuidance.terminalLinOp`, `OptimalGuidance.terminalConst`,
    `OptimalGuidance.terminalLinOp_sub_terminalConst_eq_zero_iff`,
    `OptimalGuidance.terminalLinOp_sub_terminalConst_eq_zero_iff_tan`.
  - `OptimalGuidance.terminalVelYLinOp`, `OptimalGuidance.terminalVelYConst`,
    `OptimalGuidance.terminalVelYLinOp_sub_terminalVelYConst`.
  - `OptimalGuidance.losStackLinOp`, `OptimalGuidance.losStackConst`,
    `OptimalGuidance.losStackLinOp_sub_losStackConst`.
- **Feasibility equivalence, edge-case analysis, and non-vacuity witnesses**:
  - `OptimalGuidance.IsFeasibleEq1`, `OptimalGuidance.IsFeasibleEq2`,
    `OptimalGuidance.IsFeasibleEq2Weak`, `OptimalGuidance.isFeasibleEq1_iff_isFeasibleEq2`,
    `OptimalGuidance.isFeasibleEq1_iff_eq3_of_mem_Ioo`,
    `OptimalGuidance.isFeasibleEq2Weak_iff_isFeasibleEq1_or_vel_zero`.
  - `OptimalGuidance.exists_isFeasibleEq2Weak_not_isFeasibleEq1`,
    `OptimalGuidance.witness_largeDivert_headOn_feasible`.

## Source correspondence

In `large-divert.tex` (Section 2.1):
- `\eqref{eq1}`, `\label{eq1a}`–`\label{eq1g}`: `OptimalGuidance.guidanceStep`,
  `OptimalGuidance.stateTraj`, `OptimalGuidance.posTraj`, `OptimalGuidance.velTraj`,
  `OptimalGuidance.losVec`, `OptimalGuidance.controlEnergy`, `OptimalGuidance.hasHeadingAngle`,
  `OptimalGuidance.IsFeasibleEq1`, `OptimalGuidance.isStateTrajectoryUpTo_guidance_iff`,
  `OptimalGuidance.isFeasibleEq1_iff_exists_traj`.
- `\eqref{eq2}`, `\label{eq2a}`–`\label{eq2d}`: `OptimalGuidance.terminalLinOp`,
  `OptimalGuidance.terminalConst`, `OptimalGuidance.IsFeasibleEq2`,
  `OptimalGuidance.IsFeasibleEq2Weak`, `OptimalGuidance.isFeasibleEq1_iff_isFeasibleEq2`.
- `\eqref{eq3}`, `\label{eq3a}`–`\label{eq3b}`:
  `OptimalGuidance.hasHeadingAngle_iff_tan_pos_of_mem_Ioo`,
  `OptimalGuidance.hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo`,
  `OptimalGuidance.isFeasibleEq1_iff_eq3_of_mem_Ioo`.
- `\eqref{eq7}`, `\label{eq7c}`:
  `OptimalGuidance.terminalVelYLinOp`, `OptimalGuidance.terminalVelYConst`,
  `OptimalGuidance.terminalVelYLinOp_sub_terminalVelYConst`,
  `OptimalGuidance.losStackLinOp`, `OptimalGuidance.losStackConst`,
  `OptimalGuidance.losStackLinOp_sub_losStackConst`.

## Formalization Notes

Two statement discrepancies / formalization notes in Section 2.1 of `large-divert.tex`:
1. **Vertical-impact singularity in `\eqref{eq2a}` and `\eqref{eq3a}`**: `\eqref{eq2a}` and
   `\eqref{eq3a}` encode the terminal impact angle as `v_{y,N} / v_{x,N} = \tan \theta_f`, which
   is undefined at `\theta_f = \pi / 2` (the angle used in Section 4.2 of the paper) and when
   `v_{x,N} = 0`. Using the cleared-denominator linear equation
   `\sin \theta_f \cdot v_{x,N} - \cos \theta_f \cdot v_{y,N} = 0` in `terminalLinOp` removes
   the singularity for all `\theta_f \in (0, \pi)` while remaining equivalent to
   `v_{y,N} / v_{x,N} = \tan \theta_f` whenever `\cos \theta_f \neq 0` and `v_{x,N} \neq 0`.
2. **Boundary point `v_N = 0` under nonstrict `\eqref{eq2c}` / `\eqref{eq3b}`**: writing
   `0 \le v_{y,N}` instead of `0 < v_{y,N}` admits `v_N = 0` as a feasible solution to
   `A u - b = 0` and `0 \le v_{y,N}` whenever `v_N = 0` is reachable
   (`OptimalGuidance.exists_isFeasibleEq2Weak_not_isFeasibleEq1`), whereas `\angle v_N = \theta_f`
   in `\eqref{eq1e}` requires `v_N \neq 0`. Replacing `0 \le v_{y,N}` with `0 < v_{y,N}`
   (`OptimalGuidance.IsFeasibleEq2`) restores exact equivalence with `\eqref{eq1}` for all
   `\theta_f \in (0, \pi)` (`OptimalGuidance.isFeasibleEq1_iff_isFeasibleEq2`).
-/

@[expose] public section

namespace Papers.arxiv_2310_00398

namespace OptimalGuidance

open PaperLib
open scoped RealInnerProductSpace

/-! ### Stacked control space and energy -/

section ControlStack

/-- Isometric linear equivalence stacking an $\ell^2$-normed control sequence on `Fin N` into
`EuclideanSpace ℝ (Fin N × Fin 2)`. Note that `Fin N → EuclideanSpace ℝ (Fin 2)` carries the
product $\ell^\infty$ norm in Mathlib, so `PiLp 2` is the canonical isometric domain. -/
noncomputable def stackControlEquiv {N : ℕ} :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N × Fin 2) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin 2) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin N) (Fin 2)))

/-- Forward coordinate evaluation of `OptimalGuidance.stackControlEquiv`. -/
@[simp] lemma stackControlEquiv_apply {N : ℕ}
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))) (t : Fin N) (i : Fin 2) :
    stackControlEquiv u (t, i) = u t i := rfl

/-- Inverse coordinate evaluation of `OptimalGuidance.stackControlEquiv`. -/
@[simp] lemma stackControlEquiv_symm_apply {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N × Fin 2)) (t : Fin N) (i : Fin 2) :
    stackControlEquiv.symm x t i = x (t, i) := rfl

/-- Linear equivalence stacking a raw function-space control trajectory
`u : Fin N → EuclideanSpace ℝ (Fin 2)` into `EuclideanSpace ℝ (Fin N × Fin 2)`. -/
noncomputable def stackControlLinearEquiv {N : ℕ} :
    (Fin N → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin 2))).symm.trans
    stackControlEquiv.toLinearEquiv

@[simp] lemma stackControlLinearEquiv_apply {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : Fin N) (i : Fin 2) :
    stackControlLinearEquiv u (t, i) = u t i := rfl

@[simp] lemma stackControlLinearEquiv_symm_apply {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N × Fin 2)) (t : Fin N) (i : Fin 2) :
    stackControlLinearEquiv.symm x t i = x (t, i) := rfl

@[simp] lemma stackControlEquiv_toLp {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    stackControlEquiv (WithLp.toLp 2 u) = stackControlLinearEquiv u := rfl

/-- Squared Euclidean norm of `OptimalGuidance.stackControlEquiv u` equals `∑ t, ‖u t‖ ^ 2`. -/
theorem norm_sq_stackControlEquiv {N : ℕ}
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))) :
    ‖stackControlEquiv u‖ ^ 2 = ∑ t : Fin N, ‖u t‖ ^ 2 := by
  rw [stackControlEquiv.norm_map, PiLp.norm_sq_eq_of_L2]

/-- Sum of squared stage norms equals `‖OptimalGuidance.stackControlEquiv u‖ ^ 2`. -/
theorem sum_norm_sq_eq_norm_sq_stackControlEquiv {N : ℕ}
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))) :
    ∑ t : Fin N, ‖u t‖ ^ 2 = ‖stackControlEquiv u‖ ^ 2 :=
  (norm_sq_stackControlEquiv u).symm

/-- Sum of squared stage norms for `u : Fin N → EuclideanSpace ℝ (Fin 2)` equals
`‖OptimalGuidance.stackControlLinearEquiv u‖ ^ 2`. -/
theorem sum_norm_sq_eq_norm_sq_stackControlLinearEquiv {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∑ t : Fin N, ‖u t‖ ^ 2 = ‖stackControlLinearEquiv u‖ ^ 2 := by
  simpa [stackControlEquiv_toLp] using
    sum_norm_sq_eq_norm_sq_stackControlEquiv (WithLp.toLp 2 u)

/-- Total quadratic control energy `∑ t, ‖u t‖ ^ 2` of `u : Fin N → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def controlEnergy {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ t : Fin N, ‖u t‖ ^ 2

/-- Definitional characterization of `OptimalGuidance.controlEnergy`. -/
theorem controlEnergy_def {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    controlEnergy u = ∑ t : Fin N, ‖u t‖ ^ 2 := rfl

/-- Nonnegativity of `OptimalGuidance.controlEnergy`. -/
theorem controlEnergy_nonneg {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ controlEnergy u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact equality `controlEnergy u = ‖stackControlLinearEquiv u‖ ^ 2`. -/
theorem controlEnergy_eq_norm_sq_stackControlLinearEquiv {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    controlEnergy u = ‖stackControlLinearEquiv u‖ ^ 2 :=
  sum_norm_sq_eq_norm_sq_stackControlLinearEquiv u

/-- Exact equality `controlEnergy u.ofLp = ‖stackControlEquiv u‖ ^ 2` on `PiLp 2`. -/
theorem controlEnergy_ofLp_eq_norm_sq_stackControlEquiv {N : ℕ}
    (u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2))) :
    controlEnergy u.ofLp = ‖stackControlEquiv u‖ ^ 2 :=
  sum_norm_sq_eq_norm_sq_stackControlEquiv u

/-- `controlEnergy u = 0` holds if and only if `u = 0`. -/
theorem controlEnergy_eq_zero_iff {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    controlEnergy u = 0 ↔ u = 0 := by
  rw [controlEnergy_eq_norm_sq_stackControlLinearEquiv, sq_eq_zero_iff, norm_eq_zero,
    stackControlLinearEquiv.map_eq_zero_iff]

end ControlStack

/-! ### Planar heading angle and trigonometric / tangent characterizations -/

section HeadingAngle

/-- Isometric linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
noncomputable def toComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv z := by cases z; rfl
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' c v := by apply Complex.ext <;> simp
  norm_map' v := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, sq]

@[simp] lemma toComplexEquiv_re (v : EuclideanSpace ℝ (Fin 2)) : (toComplexEquiv v).re = v 0 := rfl
@[simp] lemma toComplexEquiv_im (v : EuclideanSpace ℝ (Fin 2)) : (toComplexEquiv v).im = v 1 := rfl
@[simp] lemma toComplexEquiv_symm_apply_zero (z : ℂ) : toComplexEquiv.symm z 0 = z.re := rfl
@[simp] lemma toComplexEquiv_symm_apply_one (z : ℂ) : toComplexEquiv.symm z 1 = z.im := rfl

/-- Heading-angle predicate `∠v = θf` for a nonzero planar velocity vector `v`. -/
def hasHeadingAngle (v : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) : Prop :=
  v ≠ 0 ∧ v 0 = ‖v‖ * Real.cos θf ∧ v 1 = ‖v‖ * Real.sin θf

/-- Definitional characterization of `OptimalGuidance.hasHeadingAngle`. -/
theorem hasHeadingAngle_def (v : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) :
    hasHeadingAngle v θf = (v ≠ 0 ∧ v 0 = ‖v‖ * Real.cos θf ∧ v 1 = ‖v‖ * Real.sin θf) := rfl

@[simp, grind =] lemma hasHeadingAngle_iff {v : EuclideanSpace ℝ (Fin 2)} {θf : ℝ} :
    hasHeadingAngle v θf ↔ v ≠ 0 ∧ v 0 = ‖v‖ * Real.cos θf ∧ v 1 = ‖v‖ * Real.sin θf :=
  Iff.rfl

/-- For `θf ∈ (-π, π]`, `hasHeadingAngle v θf` holds iff `v ≠ 0` and
`Complex.arg (toComplexEquiv v) = θf`. -/
theorem hasHeadingAngle_iff_arg_of_mem_Ioc {v : EuclideanSpace ℝ (Fin 2)} {θf : ℝ}
    (hθ : θf ∈ Set.Ioc (-Real.pi) Real.pi) :
    hasHeadingAngle v θf ↔ v ≠ 0 ∧ Complex.arg (toComplexEquiv v) = θf := by
  refine ⟨fun ⟨hv, hv0, hv1⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, harg⟩ ↦ ⟨hv, ?_, ?_⟩⟩
  · have hz : toComplexEquiv v =
        (‖v‖ : ℂ) * (Complex.cos (θf : ℂ) + Complex.sin (θf : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [hv0, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      · simp [hv1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hz]
    exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hv) hθ
  · have hre := Complex.norm_mul_cos_arg (toComplexEquiv v)
    simpa [toComplexEquiv.norm_map, harg] using hre.symm
  · have him := Complex.norm_mul_sin_arg (toComplexEquiv v)
    simpa [toComplexEquiv.norm_map, harg] using him.symm

/-- For every `θf ∈ (0, π)` (including `θf = π / 2`), `hasHeadingAngle v θf` holds iff
`0 < v 1` and the cleared-denominator linear equation
`Real.sin θf * v 0 - Real.cos θf * v 1 = 0` holds. -/
theorem hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo {v : EuclideanSpace ℝ (Fin 2)} {θf : ℝ}
    (hθ : θf ∈ Set.Ioo 0 Real.pi) :
    hasHeadingAngle v θf ↔ 0 < v 1 ∧ Real.sin θf * v 0 - Real.cos θf * v 1 = 0 := by
  have hsin : 0 < Real.sin θf := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine ⟨fun ⟨hv, hv0, hv1⟩ ↦ ?_, fun ⟨hv1pos, hlin⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hv1]
      exact mul_pos (norm_pos_iff.mpr hv) hsin
    · rw [hv0, hv1]
      ring
  · have hv : v ≠ 0 := by
      intro h0
      simp [h0] at hv1pos
    have hsin_sq_norm : (Real.sin θf * ‖v‖) ^ 2 = (v 1) ^ 2 := by
      have hv_norm_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hlin' : Real.sin θf * v 0 = Real.cos θf * v 1 := sub_eq_zero.mp hlin
      calc
        (Real.sin θf * ‖v‖) ^ 2 = Real.sin θf ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by
          rw [mul_pow, hv_norm_sq]
        _ = (Real.sin θf * v 0) ^ 2 + (Real.sin θf * v 1) ^ 2 := by ring
        _ = (Real.cos θf * v 1) ^ 2 + (Real.sin θf * v 1) ^ 2 := by rw [hlin']
        _ = (Real.cos θf ^ 2 + Real.sin θf ^ 2) * (v 1) ^ 2 := by ring
        _ = (v 1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    have hsin_norm : Real.sin θf * ‖v‖ = v 1 :=
      (sq_eq_sq₀ (mul_nonneg hsin.le (norm_nonneg v)) hv1pos.le).mp hsin_sq_norm
    have hv1 : v 1 = ‖v‖ * Real.sin θf := by linarith
    have hv0 : v 0 = ‖v‖ * Real.cos θf := by
      apply mul_left_cancel₀ hsin.ne'
      calc
        Real.sin θf * v 0 = Real.cos θf * v 1 := sub_eq_zero.mp hlin
        _ = Real.cos θf * (‖v‖ * Real.sin θf) := by rw [hv1]
        _ = Real.sin θf * (‖v‖ * Real.cos θf) := by ring
    exact ⟨hv, hv0, hv1⟩

/-- For `θf ∈ (0, π)` with `θf ≠ π / 2`, `hasHeadingAngle v θf` holds iff `0 < v 1` and
`v 1 / v 0 = Real.tan θf` (since `Real.tan θf ≠ 0`, `v 0 = 0` is ruled out automatically). -/
theorem hasHeadingAngle_iff_tan_pos_of_mem_Ioo {v : EuclideanSpace ℝ (Fin 2)} {θf : ℝ}
    (hθ : θf ∈ Set.Ioo 0 Real.pi) (hne : θf ≠ Real.pi / 2) :
    hasHeadingAngle v θf ↔ 0 < v 1 ∧ v 1 / v 0 = Real.tan θf := by
  have hsin : 0 < Real.sin θf := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hcos : Real.cos θf ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos, hθ.2])).ne
  have htan : Real.tan θf ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsin.ne' hcos
  rw [hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo hθ]
  refine ⟨fun ⟨hv1pos, hlin⟩ ↦ ⟨hv1pos, ?_⟩, fun ⟨hv1pos, hratio⟩ ↦ ⟨hv1pos, ?_⟩⟩
  · have hv0 : v 0 ≠ 0 := by
      intro hv0z
      rw [hv0z, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hlin
      rcases hlin with hc | hv1z
      · exact hcos hc
      · exact hv1pos.ne' hv1z
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hv0 hcos]
    linarith
  · have hv0 : v 0 ≠ 0 := by
      intro hv0z
      rw [hv0z, div_zero] at hratio
      exact htan hratio.symm
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hv0 hcos] at hratio
    linarith

/-- Specialization of `OptimalGuidance.hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo` to the
vertical head-on impact angle `θf = π / 2`. -/
theorem hasHeadingAngle_pi_div_two_iff {v : EuclideanSpace ℝ (Fin 2)} :
    hasHeadingAngle v (Real.pi / 2) ↔ v 0 = 0 ∧ 0 < v 1 := by
  have hmem : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  rw [hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo hmem]
  simp [and_comm]

end HeadingAngle

/-! ### Discrete-time guidance dynamics via `Dynamics.stateRollout` -/

section Dynamics

/-- Zero-extension of `u : Fin N → EuclideanSpace ℝ (Fin 2)` to `ℕ → EuclideanSpace ℝ (Fin 2)`. -/
def extendControl {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if h : t < N then u ⟨t, h⟩ else 0

/-- Definitional characterization of `OptimalGuidance.extendControl`. -/
theorem extendControl_def {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    extendControl u = fun t ↦ if h : t < N then u ⟨t, h⟩ else 0 := rfl

@[simp, grind =]
lemma extendControl_of_lt {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : t < N) :
    extendControl u t = u ⟨t, ht⟩ := by
  dsimp only [extendControl]; split_ifs; rfl

@[grind =]
lemma extendControl_fin {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : Fin N) :
    extendControl u t = u t := extendControl_of_lt u t.isLt

@[simp, grind =]
lemma extendControl_of_le {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : N ≤ t) :
    extendControl u t = 0 := by
  dsimp only [extendControl]
  split_ifs with h
  · exact absurd h (not_lt.mpr ht)
  · rfl

/-- One-step Euler kinematic transition `(p, v) ↦ (p + Δt • v, v + Δt • u)` for `(1a)`–`(1b)`. -/
def guidanceStep (Δt : ℝ) (pv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (pv.1 + Δt • pv.2, pv.2 + Δt • u)

/-- Curried definitional characterization of `OptimalGuidance.guidanceStep`. -/
theorem guidanceStep_def (Δt : ℝ) :
    guidanceStep Δt = fun pv u ↦ (pv.1 + Δt • pv.2, pv.2 + Δt • u) := rfl

@[simp, grind =] lemma guidanceStep_fst (Δt : ℝ)
    (pv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    (guidanceStep Δt pv u).1 = pv.1 + Δt • pv.2 := rfl

@[simp, grind =] lemma guidanceStep_snd (Δt : ℝ)
    (pv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    (guidanceStep Δt pv u).2 = pv.2 + Δt • u := rfl

/-- Rolled-out `(p_t, v_t)` state trajectory generated by `Dynamics.stateRollout`. -/
def stateTraj {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  Dynamics.stateRollout (fun _ ↦ guidanceStep Δt) (p₀, v₀) (extendControl u)

/-- Definitional characterization of `OptimalGuidance.stateTraj`. -/
theorem stateTraj_def {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    stateTraj Δt p₀ v₀ u =
      Dynamics.stateRollout (fun _ ↦ guidanceStep Δt) (p₀, v₀) (extendControl u) := rfl

@[simp, grind =] lemma stateTraj_zero {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    stateTraj Δt p₀ v₀ u 0 = (p₀, v₀) := Dynamics.stateRollout_zero _ _ _

@[simp, grind =] lemma stateTraj_succ {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    stateTraj Δt p₀ v₀ u (t + 1) =
      guidanceStep Δt (stateTraj Δt p₀ v₀ u t) (extendControl u t) :=
  Dynamics.stateRollout_succ _ _ _ _

/-- Interceptor position trajectory `p_t` extracted from `OptimalGuidance.stateTraj`. -/
def posTraj {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (stateTraj Δt p₀ v₀ u t).1

/-- Definitional characterization of `OptimalGuidance.posTraj`. -/
theorem posTraj_def {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    posTraj Δt p₀ v₀ u = fun t ↦ (stateTraj Δt p₀ v₀ u t).1 := rfl

@[simp, grind =] lemma posTraj_zero {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    posTraj Δt p₀ v₀ u 0 = p₀ := by simp [posTraj_def]

/-- Interceptor velocity trajectory `v_t` extracted from `OptimalGuidance.stateTraj`. -/
def velTraj {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (stateTraj Δt p₀ v₀ u t).2

/-- Definitional characterization of `OptimalGuidance.velTraj`. -/
theorem velTraj_def {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    velTraj Δt p₀ v₀ u = fun t ↦ (stateTraj Δt p₀ v₀ u t).2 := rfl

@[simp, grind =] lemma velTraj_zero {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    velTraj Δt p₀ v₀ u 0 = v₀ := by simp [velTraj_def]

/-- Discrete-time position recurrence `(1a)`: `p_{t+1} = p_t + Δt • v_t`. -/
@[simp, grind =] lemma posTraj_succ {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    posTraj Δt p₀ v₀ u (t + 1) = posTraj Δt p₀ v₀ u t + Δt • velTraj Δt p₀ v₀ u t := by
  simp [posTraj_def, velTraj_def]

/-- Discrete-time velocity recurrence `(1b)` for general `t : ℕ`. -/
lemma velTraj_succ {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    velTraj Δt p₀ v₀ u (t + 1) = velTraj Δt p₀ v₀ u t + Δt • extendControl u t := by
  simp [velTraj_def]

/-- Discrete-time velocity recurrence `(1b)` for `t : Fin N`: `v_{t+1} = v_t + Δt • u_t`. -/
@[simp, grind =] lemma velTraj_succ_fin {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : Fin N) :
    velTraj Δt p₀ v₀ u (t + 1) = velTraj Δt p₀ v₀ u t + Δt • u t := by simp [velTraj_succ]

/-- Line-of-sight vector `(1c)`: `l_t = χ₀ + (t * Δt) • ν₀ - p_t`. -/
def losVec {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  χ₀ + ((t : ℝ) * Δt) • ν₀ - posTraj Δt p₀ v₀ u t

/-- Definitional characterization of `OptimalGuidance.losVec`. -/
theorem losVec_def {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    losVec Δt p₀ v₀ χ₀ ν₀ u =
      fun t : ℕ ↦ χ₀ + ((t : ℝ) * Δt) • ν₀ - posTraj Δt p₀ v₀ u t := rfl

lemma losVec_apply {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    losVec Δt p₀ v₀ χ₀ ν₀ u t = χ₀ + ((t : ℝ) * Δt) • ν₀ - posTraj Δt p₀ v₀ u t := rfl

@[simp, grind =] lemma losVec_zero {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    losVec Δt p₀ v₀ χ₀ ν₀ u 0 = χ₀ - p₀ := by simp [losVec_apply]

/-- Uniqueness bridge from `Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout`: any pair of
sequences `(p, v)` satisfying `(1a)` and `(1b)` for `t < N` with `p 0 = p₀`, `v 0 = v₀` agrees
with `(posTraj, velTraj)` for all `t ≤ N`. -/
theorem isStateTrajectoryUpTo_guidance_iff {N : ℕ} (Δt : ℝ)
    (p₀ v₀ : EuclideanSpace ℝ (Fin 2)) (u : Fin N → EuclideanSpace ℝ (Fin 2))
    (p v : ℕ → EuclideanSpace ℝ (Fin 2)) :
    (p 0 = p₀ ∧ v 0 = v₀ ∧
      (∀ t : Fin N, p (t + 1) = p t + Δt • v t) ∧
      (∀ t : Fin N, v (t + 1) = v t + Δt • u t)) ↔
      ∀ t ≤ N, p t = posTraj Δt p₀ v₀ u t ∧ v t = velTraj Δt p₀ v₀ u t := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun t ↦ (p t, v t)
  have hroll :=
    Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout
      (fun _ ↦ guidanceStep Δt) (p₀, v₀) (extendControl u) x N
  have hleft :
      (p 0 = p₀ ∧ v 0 = v₀ ∧
        (∀ t : Fin N, p (t + 1) = p t + Δt • v t) ∧
        (∀ t : Fin N, v (t + 1) = v t + Δt • u t)) ↔
      (x 0 = (p₀, v₀) ∧ ∀ k < N, x (k + 1) = guidanceStep Δt (x k) (extendControl u k)) := by
    refine ⟨fun ⟨hp0, hv0, hp, hv⟩ ↦ ⟨Prod.ext hp0 hv0, fun k hk ↦ ?_⟩,
      fun ⟨hx0, hstep⟩ ↦ ⟨congrArg Prod.fst hx0, congrArg Prod.snd hx0,
        fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · refine Prod.ext ?_ ?_
      · simpa [x] using hp ⟨k, hk⟩
      · simpa [x, extendControl_of_lt u hk] using hv ⟨k, hk⟩
    · simpa [x] using congrArg Prod.fst (hstep t t.isLt)
    · simpa [x, extendControl_fin] using congrArg Prod.snd (hstep t t.isLt)
  have hright :
      (∀ k ≤ N, x k = Dynamics.stateRollout (fun _ ↦ guidanceStep Δt) (p₀, v₀)
          (extendControl u) k) ↔
      ∀ t ≤ N, p t = posTraj Δt p₀ v₀ u t ∧ v t = velTraj Δt p₀ v₀ u t := by
    refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ Prod.ext (h t ht).1 (h t ht).2⟩
    have hxt := h t ht
    exact ⟨congrArg Prod.fst hxt, congrArg Prod.snd hxt⟩
  exact hleft.trans (hroll.trans hright)

end Dynamics

/-! ### Closed-form affine rollout identities -/

section ClosedFormRollout

/-- Helper rewriting `∑ k ∈ Finset.range t, extendControl u k` as a `Fin N` sum when `t ≤ N`. -/
private lemma sum_range_extendControl_eq_sum_fin {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (f : ℕ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : t ≤ N) :
    ∑ k ∈ Finset.range t, f k (extendControl u k) =
      ∑ k : Fin N, if (k : ℕ) < t then f k (u k) else 0 := by
  have hfilter :
      (∑ k : Fin N, if (k : ℕ) < t then f k (u k) else 0) =
        ∑ k : Fin N, if (k : ℕ) < t then f k (extendControl u k) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hfilter, Fin.sum_univ_eq_sum_range (fun k ↦ if k < t then f k (extendControl u k) else 0),
    ← Finset.sum_sdiff (Finset.range_mono ht)]
  have hsdiff :
      ∑ k ∈ Finset.range N \ Finset.range t,
        (if k < t then f k (extendControl u k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
    simp [not_lt.mpr hk.2]
  have hrange :
      ∑ k ∈ Finset.range t, (if k < t then f k (extendControl u k) else 0) =
        ∑ k ∈ Finset.range t, f k (extendControl u k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [hk]
  rw [hsdiff, hrange, zero_add]

/-- Closed-form velocity trajectory for arbitrary `t : ℕ` via `Finset.range t`. -/
theorem velTraj_eq_add_range_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    velTraj Δt p₀ v₀ u t = v₀ + Δt • ∑ k ∈ Finset.range t, extendControl u k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [velTraj_succ, ih, Finset.sum_range_succ, smul_add, add_assoc]

/-- Closed-form velocity trajectory for `t ≤ N`: `v_t = v₀ + Δt • ∑ k < t, u_k`. -/
theorem velTraj_eq_add_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : t ≤ N) :
    velTraj Δt p₀ v₀ u t =
      v₀ + Δt • ∑ k : Fin N, if (k : ℕ) < t then u k else 0 := by
  rw [velTraj_eq_add_range_sum,
    sum_range_extendControl_eq_sum_fin u (fun _ x ↦ x) ht]

/-- Closed-form terminal velocity at step `N`: `v_N = v₀ + Δt • ∑ k : Fin N, u_k`. -/
theorem velTraj_N_eq_add_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    velTraj Δt p₀ v₀ u N = v₀ + Δt • ∑ k : Fin N, u k := by
  rw [velTraj_eq_add_sum Δt p₀ v₀ u le_rfl]
  simp

/-- Closed-form position trajectory for arbitrary `t : ℕ` via `Finset.range t`. -/
theorem posTraj_eq_add_range_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    posTraj Δt p₀ v₀ u t =
      p₀ + ((t : ℝ) * Δt) • v₀ +
        Δt ^ 2 • ∑ k ∈ Finset.range t, ((t : ℝ) - 1 - (k : ℝ)) • extendControl u k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [posTraj_succ, ih, velTraj_eq_add_range_sum, Finset.sum_range_succ]
    have hlast : (((t + 1 : ℕ) : ℝ) - 1 - (t : ℝ)) • extendControl u t = 0 := by
      simp
    have hsum_step :
        ∑ k ∈ Finset.range t, (((t + 1 : ℕ) : ℝ) - 1 - (k : ℝ)) • extendControl u k =
          (∑ k ∈ Finset.range t, ((t : ℝ) - 1 - (k : ℝ)) • extendControl u k) +
            ∑ k ∈ Finset.range t, extendControl u k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoeff : (((t + 1 : ℕ) : ℝ) - 1 - (k : ℝ)) = ((t : ℝ) - 1 - (k : ℝ)) + 1 := by
        push_cast
        ring
      rw [hcoeff, add_smul, one_smul]
    rw [hlast, add_zero, hsum_step, smul_add, smul_add, smul_smul, ← sq]
    have hv0 : (((t + 1 : ℕ) : ℝ) * Δt) • v₀ = ((t : ℝ) * Δt) • v₀ + Δt • v₀ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
    rw [hv0]
    abel

/-- Closed-form position trajectory for `t ≤ N`:
`p_t = p₀ + (t * Δt) • v₀ + Δt ^ 2 • ∑ k < t, (t - 1 - k) • u_k`. -/
theorem posTraj_eq_add_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : t ≤ N) :
    posTraj Δt p₀ v₀ u t =
      p₀ + ((t : ℝ) * Δt) • v₀ +
        Δt ^ 2 • ∑ k : Fin N,
          if (k : ℕ) < t then ((t : ℝ) - 1 - (k : ℝ)) • u k else 0 := by
  rw [posTraj_eq_add_range_sum,
    sum_range_extendControl_eq_sum_fin u (fun k x ↦ ((t : ℝ) - 1 - (k : ℝ)) • x) ht]

/-- Closed-form terminal position at step `N`:
`p_N = p₀ + (N * Δt) • v₀ + Δt ^ 2 • ∑ k : Fin N, (N - 1 - k) • u_k`. -/
theorem posTraj_N_eq_add_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    posTraj Δt p₀ v₀ u N =
      p₀ + ((N : ℝ) * Δt) • v₀ +
        Δt ^ 2 • ∑ k : Fin N, ((N : ℝ) - 1 - (k : ℝ)) • u k := by
  rw [posTraj_eq_add_sum Δt p₀ v₀ u le_rfl]
  simp

/-- Closed-form line-of-sight vector for arbitrary `t : ℕ` via `Finset.range t`. -/
theorem losVec_eq_add_range_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    losVec Δt p₀ v₀ χ₀ ν₀ u t =
      (χ₀ - p₀ + ((t : ℝ) * Δt) • (ν₀ - v₀)) -
        Δt ^ 2 • ∑ k ∈ Finset.range t, ((t : ℝ) - 1 - (k : ℝ)) • extendControl u k := by
  rw [losVec_apply, posTraj_eq_add_range_sum, smul_sub]
  abel

/-- Closed-form line-of-sight vector for `t ≤ N`. -/
theorem losVec_eq_add_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : t ≤ N) :
    losVec Δt p₀ v₀ χ₀ ν₀ u t =
      (χ₀ - p₀ + ((t : ℝ) * Δt) • (ν₀ - v₀)) -
        Δt ^ 2 • ∑ k : Fin N,
          if (k : ℕ) < t then ((t : ℝ) - 1 - (k : ℝ)) • u k else 0 := by
  rw [losVec_apply, posTraj_eq_add_sum Δt p₀ v₀ u ht, smul_sub]
  abel

/-- Closed-form terminal line-of-sight vector at step `N`. -/
theorem losVec_N_eq_add_sum {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    losVec Δt p₀ v₀ χ₀ ν₀ u N =
      (χ₀ - p₀ + ((N : ℝ) * Δt) • (ν₀ - v₀)) -
        Δt ^ 2 • ∑ k : Fin N, ((N : ℝ) - 1 - (k : ℝ)) • u k := by
  rw [losVec_eq_add_sum Δt p₀ v₀ χ₀ ν₀ u le_rfl]
  simp

end ClosedFormRollout

/-! ### Explicit linear operators and constant vectors for `(2a)` and `(7)` -/

section LinearOperators

/-- Linear operator `A : (Fin N → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)`
encoding the terminal miss-distance constraint `l_N = 0` in rows `0, 1` and the cleared-denominator
terminal impact-angle constraint `sin θf * v_{x,N} - cos θf * v_{y,N} = 0` in row `2`. -/
noncomputable def terminalLinOp (N : ℕ) (Δt θf : ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 ![
    -(Δt ^ 2 * ∑ k : Fin N, ((N : ℝ) - 1 - (k : ℝ)) * u k 0),
    -(Δt ^ 2 * ∑ k : Fin N, ((N : ℝ) - 1 - (k : ℝ)) * u k 1),
    Δt * ∑ k : Fin N, (Real.sin θf * u k 0 - Real.cos θf * u k 1)]
  map_add' u v := by
    ext i
    fin_cases i <;>
    · simp [Finset.sum_add_distrib, mul_add]
      ring
  map_smul' c u := by
    ext i
    fin_cases i
    · dsimp
      rw [mul_neg, mul_left_comm]
      refine congrArg Neg.neg (congrArg (Δt ^ 2 * ·) ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · dsimp
      rw [mul_neg, mul_left_comm]
      refine congrArg Neg.neg (congrArg (Δt ^ 2 * ·) ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · dsimp
      rw [mul_left_comm]
      refine congrArg (Δt * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] lemma terminalLinOp_apply_zero (N : ℕ) (Δt θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    terminalLinOp N Δt θf u 0 =
      -(Δt ^ 2 * ∑ k : Fin N, ((N : ℝ) - 1 - (k : ℝ)) * u k 0) := rfl

@[simp] lemma terminalLinOp_apply_one (N : ℕ) (Δt θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    terminalLinOp N Δt θf u 1 =
      -(Δt ^ 2 * ∑ k : Fin N, ((N : ℝ) - 1 - (k : ℝ)) * u k 1) := rfl

@[simp] lemma terminalLinOp_apply_two (N : ℕ) (Δt θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    terminalLinOp N Δt θf u 2 =
      Δt * ∑ k : Fin N, (Real.sin θf * u k 0 - Real.cos θf * u k 1) := rfl

/-- Constant vector `b : EuclideanSpace ℝ (Fin 3)` paired with `OptimalGuidance.terminalLinOp`
so that `A u - b = (l_{N,0}, l_{N,1}, sin θf * v_{x,N} - cos θf * v_{y,N})`. -/
noncomputable def terminalConst (N : ℕ) (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -(χ₀ - p₀ + ((N : ℝ) * Δt) • (ν₀ - v₀)) 0,
    -(χ₀ - p₀ + ((N : ℝ) * Δt) • (ν₀ - v₀)) 1,
    -(Real.sin θf * v₀ 0 - Real.cos θf * v₀ 1)]

@[simp] lemma terminalConst_apply_zero (N : ℕ) (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) :
    terminalConst N Δt p₀ v₀ χ₀ ν₀ θf 0 =
      -(χ₀ - p₀ + ((N : ℝ) * Δt) • (ν₀ - v₀)) 0 := rfl

@[simp] lemma terminalConst_apply_one (N : ℕ) (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) :
    terminalConst N Δt p₀ v₀ χ₀ ν₀ θf 1 =
      -(χ₀ - p₀ + ((N : ℝ) * Δt) • (ν₀ - v₀)) 1 := rfl

@[simp] lemma terminalConst_apply_two (N : ℕ) (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) :
    terminalConst N Δt p₀ v₀ χ₀ ν₀ θf 2 =
      -(Real.sin θf * v₀ 0 - Real.cos θf * v₀ 1) := rfl

/-- Row `0` of `A u - b` equals the `x`-component of `l_N`. -/
theorem terminalLinOp_sub_terminalConst_zero {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf) 0 =
      losVec Δt p₀ v₀ χ₀ ν₀ u N 0 := by
  rw [PiLp.sub_apply, terminalLinOp_apply_zero, terminalConst_apply_zero, losVec_N_eq_add_sum]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [sub_neg_eq_add, add_comm, sub_eq_add_neg]
  refine congrArg (_ + ·) (congrArg Neg.neg (congrArg (Δt ^ 2 * ·) ?_))
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Row `1` of `A u - b` equals the `y`-component of `l_N`. -/
theorem terminalLinOp_sub_terminalConst_one {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf) 1 =
      losVec Δt p₀ v₀ χ₀ ν₀ u N 1 := by
  rw [PiLp.sub_apply, terminalLinOp_apply_one, terminalConst_apply_one, losVec_N_eq_add_sum]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [sub_neg_eq_add, add_comm, sub_eq_add_neg]
  refine congrArg (_ + ·) (congrArg Neg.neg (congrArg (Δt ^ 2 * ·) ?_))
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Row `2` of `A u - b` equals `Real.sin θf * v_{x,N} - Real.cos θf * v_{y,N}`. -/
theorem terminalLinOp_sub_terminalConst_two {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf) 2 =
      Real.sin θf * velTraj Δt p₀ v₀ u N 0 - Real.cos θf * velTraj Δt p₀ v₀ u N 1 := by
  rw [PiLp.sub_apply, terminalLinOp_apply_two, terminalConst_apply_two, velTraj_N_eq_add_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- `A u - b = 0` holds iff `l_N = 0` and the cleared-denominator linear impact-angle equation
`Real.sin θf * v_{x,N} - Real.cos θf * v_{y,N} = 0` holds. -/
theorem terminalLinOp_sub_terminalConst_eq_zero_iff {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ↔
      losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
        Real.sin θf * velTraj Δt p₀ v₀ u N 0 -
          Real.cos θf * velTraj Δt p₀ v₀ u N 1 = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hl, hang⟩ ↦ ?_⟩
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
      rwa [terminalLinOp_sub_terminalConst_zero] at h0
    · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      rwa [terminalLinOp_sub_terminalConst_one] at h1
  · have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    rwa [terminalLinOp_sub_terminalConst_two] at h2
  · refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf) 0 = 0
      rw [terminalLinOp_sub_terminalConst_zero]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hl
    · change (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf) 1 = 0
      rw [terminalLinOp_sub_terminalConst_one]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hl
    · change (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf) 2 = 0
      rw [terminalLinOp_sub_terminalConst_two]
      exact hang

/-- Away from `Real.cos θf = 0` and `v_{x,N} = 0`, `A u - b = 0` holds iff `l_N = 0` and
`v_{y,N} / v_{x,N} = Real.tan θf` (`\eqref{eq2a}` / `\eqref{eq3a}`). -/
theorem terminalLinOp_sub_terminalConst_eq_zero_iff_tan {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2))
    (hcos : Real.cos θf ≠ 0) (hvx : velTraj Δt p₀ v₀ u N 0 ≠ 0) :
    terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ↔
      losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
        velTraj Δt p₀ v₀ u N 1 / velTraj Δt p₀ v₀ u N 0 = Real.tan θf := by
  rw [terminalLinOp_sub_terminalConst_eq_zero_iff, Real.tan_eq_sin_div_cos,
    div_eq_div_iff hvx hcos]
  constructor <;> rintro ⟨hl, h⟩ <;> refine ⟨hl, ?_⟩ <;> linarith

/-- Linear operator `P` in `(7b)` mapping `u` to the control-dependent part of `v_{y,N}`. -/
def terminalVelYLinOp (N : ℕ) (Δt : ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ where
  toFun u := Δt * ∑ k : Fin N, u k 1
  map_add' u v := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    simp only [RingHom.id_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

@[simp] lemma terminalVelYLinOp_apply (N : ℕ) (Δt : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    terminalVelYLinOp N Δt u = Δt * ∑ k : Fin N, u k 1 := rfl

/-- Constant offset `q` in `(7b)` paired with `OptimalGuidance.terminalVelYLinOp`. -/
def terminalVelYConst (v₀ : EuclideanSpace ℝ (Fin 2)) : ℝ := -(v₀ 1)

/-- Definitional characterization of `OptimalGuidance.terminalVelYConst`. -/
theorem terminalVelYConst_def (v₀ : EuclideanSpace ℝ (Fin 2)) :
    terminalVelYConst v₀ = -(v₀ 1) := rfl

/-- Exact affine identity `(7b)`: `P u - q = v_{y,N}`. -/
theorem terminalVelYLinOp_sub_terminalVelYConst {N : ℕ} (Δt : ℝ)
    (p₀ v₀ : EuclideanSpace ℝ (Fin 2)) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    terminalVelYLinOp N Δt u - terminalVelYConst v₀ = velTraj Δt p₀ v₀ u N 1 := by
  rw [terminalVelYLinOp_apply, terminalVelYConst_def, velTraj_N_eq_add_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  ring

/-- Linear operator `G` in `(7c)` mapping `u` to `(u, -(Δt^2 • ∑_{k < t} (t - 1 - k) • u_k))`. -/
noncomputable def losStackLinOp (N : ℕ) (Δt : ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) where
  toFun u :=
    (u, fun t : Fin N ↦
      -(Δt ^ 2 • ∑ k : Fin N, if (k : ℕ) < (t : ℕ) then
        (((t : ℕ) : ℝ) - 1 - (k : ℝ)) • u k else 0))
  map_add' u v := by
    ext t i
    · simp
    · simp only [Prod.snd_add, Pi.add_apply, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      rw [← neg_add, ← mul_add]
      refine congrArg Neg.neg (congrArg (Δt ^ 2 * ·) ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
  map_smul' c u := by
    ext t i
    · simp
    · simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      rw [mul_neg, mul_left_comm]
      refine congrArg Neg.neg (congrArg (Δt ^ 2 * ·) ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [mul_left_comm]

@[simp] lemma losStackLinOp_apply_fst (N : ℕ) (Δt : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) : (losStackLinOp N Δt u).1 = u := rfl

@[simp] lemma losStackLinOp_apply_snd (N : ℕ) (Δt : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (t : Fin N) :
    (losStackLinOp N Δt u).2 t =
      -(Δt ^ 2 • ∑ k : Fin N, if (k : ℕ) < (t : ℕ) then
        (((t : ℕ) : ℝ) - 1 - (k : ℝ)) • u k else 0) := rfl

/-- Constant vector `h` in `(7c)` paired with `OptimalGuidance.losStackLinOp`. -/
noncomputable def losStackConst (N : ℕ) (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  (0, fun t : Fin N ↦ -(χ₀ - p₀ + (((t : ℕ) : ℝ) * Δt) • (ν₀ - v₀)))

@[simp] lemma losStackConst_fst (N : ℕ) (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) :
    (losStackConst N Δt p₀ v₀ χ₀ ν₀).1 = 0 := rfl

@[simp] lemma losStackConst_snd (N : ℕ) (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (t : Fin N) :
    (losStackConst N Δt p₀ v₀ χ₀ ν₀).2 t =
      -(χ₀ - p₀ + (((t : ℕ) : ℝ) * Δt) • (ν₀ - v₀)) := rfl

/-- Exact affine identity `(7c)`: `G u - h = (u, fun t : Fin N ↦ losVec t)`. -/
theorem losStackLinOp_sub_losStackConst {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ =
      (u, fun t : Fin N ↦ losVec Δt p₀ v₀ χ₀ ν₀ u t) := by
  ext t i
  · simp
  · dsimp only [Prod.snd_sub, Pi.sub_apply]
    rw [losStackLinOp_apply_snd, losStackConst_snd,
      losVec_eq_add_sum Δt p₀ v₀ χ₀ ν₀ u t.isLt.le]
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
    ring

end LinearOperators

/-! ### Feasibility formulations `(1)`, `(2)`, `(3)` and exact equivalence -/

section Feasibility

/-- Feasibility predicate for problem `(1)` (`\eqref{eq1a}`–`\eqref{eq1g}`) on rolled-out
kinematic trajectories `posTraj`, `velTraj`, and `losVec`. -/
def IsFeasibleEq1 {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
  hasHeadingAngle (velTraj Δt p₀ v₀ u N) θf ∧
  (∀ t : Fin N,
    InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
  (∀ t : Fin N, ‖u t‖ ≤ uUb)

/-- Definitional characterization of `OptimalGuidance.IsFeasibleEq1`. -/
theorem isFeasibleEq1_def {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u =
      (losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
        hasHeadingAngle (velTraj Δt p₀ v₀ u N) θf ∧
        (∀ t : Fin N,
          InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
        (∀ t : Fin N, ‖u t‖ ≤ uUb)) := rfl

@[simp, grind =] lemma isFeasibleEq1_iff {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
      hasHeadingAngle (velTraj Δt p₀ v₀ u N) θf ∧
      (∀ t : Fin N,
        InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
      (∀ t : Fin N, ‖u t‖ ≤ uUb) := Iff.rfl

/-- Characterization of `OptimalGuidance.IsFeasibleEq1` replacing `\eqref{eq1f}` with
`⟪u_t, l_t⟫ = 0`. -/
theorem isFeasibleEq1_iff_inner {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
      hasHeadingAngle (velTraj Δt p₀ v₀ u N) θf ∧
      (∀ t : Fin N, ⟪u t, losVec Δt p₀ v₀ χ₀ ν₀ u t⟫ = 0) ∧
      (∀ t : Fin N, ‖u t‖ ≤ uUb) := by
  simp only [isFeasibleEq1_iff, InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]

/-- Full trajectory-existence form of `(1a)`–`(1g)`. -/
theorem isFeasibleEq1_iff_exists_traj {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      ∃ p v l : ℕ → EuclideanSpace ℝ (Fin 2),
        p 0 = p₀ ∧ v 0 = v₀ ∧
        (∀ t : Fin N, p (t + 1) = p t + Δt • v t) ∧
        (∀ t : Fin N, v (t + 1) = v t + Δt • u t) ∧
        (∀ t ≤ N, l t = χ₀ + ((t : ℝ) * Δt) • ν₀ - p t) ∧
        l N = 0 ∧ hasHeadingAngle (v N) θf ∧
        (∀ t : Fin N, InnerProductGeometry.angle (u t) (l t) = Real.pi / 2) ∧
        (∀ t : Fin N, ‖u t‖ ≤ uUb) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine ⟨posTraj Δt p₀ v₀ u, velTraj Δt p₀ v₀ u, losVec Δt p₀ v₀ χ₀ ν₀ u,
      posTraj_zero _ _ _ _, velTraj_zero _ _ _ _,
      fun t ↦ posTraj_succ _ _ _ _ _, fun t ↦ velTraj_succ_fin _ _ _ _ _,
      fun _ _ ↦ rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · rintro ⟨p, v, l, hp0, hv0, hp, hv, hl, hlN, hvN, hang, hub⟩
    have htraj : ∀ t ≤ N, p t = posTraj Δt p₀ v₀ u t ∧ v t = velTraj Δt p₀ v₀ u t :=
      (isStateTrajectoryUpTo_guidance_iff Δt p₀ v₀ u p v).mp ⟨hp0, hv0, hp, hv⟩
    have hleq : ∀ t ≤ N, l t = losVec Δt p₀ v₀ χ₀ ν₀ u t := fun t ht ↦ by
      rw [hl t ht, (htraj t ht).1, losVec_def]
    refine ⟨?_, ?_, ?_, hub⟩
    · simpa [hleq N le_rfl] using hlN
    · simpa [(htraj N le_rfl).2] using hvN
    · intro t
      simpa [hleq t t.isLt.le] using hang t

/-- Strict halfspace feasibility predicate for problem `(2)` (`\eqref{eq2a}`–`\eqref{eq2d}`
with `0 < v_{y,N}` and cleared-denominator linear terminal operator `A u - b = 0`). -/
def IsFeasibleEq2 {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧
  (∀ t : Fin N,
    InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
  0 < velTraj Δt p₀ v₀ u N 1 ∧ (∀ t : Fin N, ‖u t‖ ≤ uUb)

/-- Definitional characterization of `OptimalGuidance.IsFeasibleEq2`. -/
theorem isFeasibleEq2_def {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq2 Δt p₀ v₀ χ₀ ν₀ θf uUb u =
      (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧
        (∀ t : Fin N,
          InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
        0 < velTraj Δt p₀ v₀ u N 1 ∧ (∀ t : Fin N, ‖u t‖ ≤ uUb)) := rfl

@[simp, grind =] lemma isFeasibleEq2_iff {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq2 Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧
      (∀ t : Fin N,
        InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
      0 < velTraj Δt p₀ v₀ u N 1 ∧ (∀ t : Fin N, ‖u t‖ ≤ uUb) := Iff.rfl

/-- Weak halfspace feasibility predicate for `(2)` with nonstrict `0 ≤ v_{y,N}` (`\eqref{eq2c}`
/ `\eqref{eq3b}`). -/
def IsFeasibleEq2Weak {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧
  (∀ t : Fin N,
    InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
  0 ≤ velTraj Δt p₀ v₀ u N 1 ∧ (∀ t : Fin N, ‖u t‖ ≤ uUb)

/-- Definitional characterization of `OptimalGuidance.IsFeasibleEq2Weak`. -/
theorem isFeasibleEq2Weak_def {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq2Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u =
      (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧
        (∀ t : Fin N,
          InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
        0 ≤ velTraj Δt p₀ v₀ u N 1 ∧ (∀ t : Fin N, ‖u t‖ ≤ uUb)) := rfl

@[simp, grind =] lemma isFeasibleEq2Weak_iff {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq2Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧
      (∀ t : Fin N,
        InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
      0 ≤ velTraj Δt p₀ v₀ u N 1 ∧ (∀ t : Fin N, ‖u t‖ ≤ uUb) := Iff.rfl

/-- **Exact equivalence between `(1)` and `(2)`**: for every `θf ∈ (0, π)` (including
`θf = π / 2`), `IsFeasibleEq1` holds iff `IsFeasibleEq2` holds. -/
theorem isFeasibleEq1_iff_isFeasibleEq2 {N : ℕ} {Δt : ℝ}
    {p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)} {θf uUb : ℝ}
    (hθ : θf ∈ Set.Ioo 0 Real.pi) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔ IsFeasibleEq2 Δt p₀ v₀ χ₀ ν₀ θf uUb u := by
  rw [isFeasibleEq1_iff, isFeasibleEq2_iff, terminalLinOp_sub_terminalConst_eq_zero_iff,
    hasHeadingAngle_iff_sin_cos_pos_of_mem_Ioo hθ]
  tauto

/-- **Equivalence with tangent formulation `(3a)`–`(3b)`**: for `θf ∈ (0, π)` with
`θf ≠ π / 2`, `IsFeasibleEq1` holds iff `l_N = 0`, `v_{y,N} / v_{x,N} = tan θf`, `0 < v_{y,N}`,
and the stagewise orthogonality and norm constraints hold. -/
theorem isFeasibleEq1_iff_eq3_of_mem_Ioo {N : ℕ} {Δt : ℝ}
    {p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)} {θf uUb : ℝ}
    (hθ : θf ∈ Set.Ioo 0 Real.pi) (hne : θf ≠ Real.pi / 2)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧
      velTraj Δt p₀ v₀ u N 1 / velTraj Δt p₀ v₀ u N 0 = Real.tan θf ∧
      0 < velTraj Δt p₀ v₀ u N 1 ∧
      (∀ t : Fin N,
        InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
      (∀ t : Fin N, ‖u t‖ ≤ uUb) := by
  rw [isFeasibleEq1_iff, hasHeadingAngle_iff_tan_pos_of_mem_Ioo hθ hne]
  tauto

/-- **Boundary characterization of nonstrict `(2c)` (`0 ≤ v_{y,N}`)**: for `θf ∈ (0, π)`,
`IsFeasibleEq2Weak` holds iff either `IsFeasibleEq1` holds or `v_N = 0` alongside `l_N = 0`
and the stagewise constraints. -/
theorem isFeasibleEq2Weak_iff_isFeasibleEq1_or_vel_zero {N : ℕ} {Δt : ℝ}
    {p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)} {θf uUb : ℝ}
    (hθ : θf ∈ Set.Ioo 0 Real.pi) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleEq2Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u ↔
      IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u ∨
        (losVec Δt p₀ v₀ χ₀ ν₀ u N = 0 ∧ velTraj Δt p₀ v₀ u N = 0 ∧
          (∀ t : Fin N,
            InnerProductGeometry.angle (u t) (losVec Δt p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2) ∧
          (∀ t : Fin N, ‖u t‖ ≤ uUb)) := by
  have hsin : 0 < Real.sin θf := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [isFeasibleEq2Weak_iff, isFeasibleEq1_iff_isFeasibleEq2 hθ, isFeasibleEq2_iff,
    terminalLinOp_sub_terminalConst_eq_zero_iff]
  refine ⟨fun ⟨⟨hlN, hlin⟩, hang, hvy, hub⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le hvy with hvy_pos | hvy_zero
    · exact Or.inl ⟨⟨hlN, hlin⟩, hang, hvy_pos, hub⟩
    · have hvy0 : velTraj Δt p₀ v₀ u N 1 = 0 := hvy_zero.symm
      rw [hvy0, mul_zero, sub_zero, mul_eq_zero] at hlin
      have hvx0 : velTraj Δt p₀ v₀ u N 0 = 0 := hlin.resolve_left hsin.ne'
      refine Or.inr ⟨hlN, ?_, hang, hub⟩
      ext i; fin_cases i <;> simp [hvx0, hvy0]
  · rcases h with ⟨hlin, hang, hvy_pos, hub⟩ | ⟨hlN, hvN0, hang, hub⟩
    · exact ⟨hlin, hang, hvy_pos.le, hub⟩
    · refine ⟨⟨hlN, ?_⟩, hang, ?_, hub⟩ <;> simp [hvN0]

private lemma ne_zero_of_coord {v : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (hi : v i ≠ 0) :
    v ≠ 0 :=
  fun h ↦ hi (by simp [h])

/-- **Boundary edge-case witness for `0 ≤ v_{y,N}`**: when `v_N = 0` is reachable,
`IsFeasibleEq2Weak` admits a nonzero engagement with `v_N = 0` for every `θf ∈ (0, π)`,
whereas `IsFeasibleEq1` fails. -/
theorem exists_isFeasibleEq2Weak_not_isFeasibleEq1 {θf : ℝ} (hθ : θf ∈ Set.Ioo 0 Real.pi) :
    ∃ (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      p₀ ≠ 0 ∧ v₀ ≠ 0 ∧ χ₀ ≠ 0 ∧ ν₀ ≠ 0 ∧ u 0 ≠ 0 ∧
      velTraj (1 : ℝ) p₀ v₀ u 2 = 0 ∧
      IsFeasibleEq2Weak (1 : ℝ) p₀ v₀ χ₀ ν₀ θf 1 u ∧
      ¬ IsFeasibleEq1 (1 : ℝ) p₀ v₀ χ₀ ν₀ θf 1 u := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let χ₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  let ν₀ : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 2), 1 / 2]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, -1], 0]
  have hv2 : velTraj (1 : ℝ) p₀ v₀ u 2 = 0 := by
    rw [velTraj_N_eq_add_sum]; ext i; fin_cases i <;> simp [Fin.sum_univ_two, v₀, u]
  have hl2 : losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u 2 = 0 := by
    rw [losVec_N_eq_add_sum]; ext i
    fin_cases i <;> simp [Fin.sum_univ_two, p₀, v₀, χ₀, ν₀, u] <;> norm_num
  have hang : ∀ t : Fin 2,
      InnerProductGeometry.angle (u t) (losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2 := by
    intro t
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    fin_cases t
    · rw [losVec_zero, PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, χ₀, u]
    · simp [u]
  have hub : ∀ t : Fin 2, ‖u t‖ ≤ (1 : ℝ) := by
    intro t
    fin_cases t
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      norm_num [u]
    · simp [u]
  refine ⟨p₀, v₀, χ₀, ν₀, u,
    ne_zero_of_coord 0 (by norm_num [p₀]), ne_zero_of_coord 1 (by norm_num [v₀]),
    ne_zero_of_coord 0 (by norm_num [χ₀]), ne_zero_of_coord 1 (by norm_num [ν₀]),
    ne_zero_of_coord 1 (by norm_num [u]), hv2,
    (isFeasibleEq2Weak_iff_isFeasibleEq1_or_vel_zero hθ u).mpr (Or.inr ⟨hl2, hv2, hang, hub⟩),
    fun h1 ↦ h1.2.1.1 hv2⟩

/-- **Concrete non-vacuity witness for `\eqref{eq1}` and `\eqref{eq2}`**: an explicit `N = 2`,
`Δt = 1`, `θf = π / 2` large-divert head-on intercept engagement with nonzero initial states,
nonzero target velocity, nonzero controls and intermediate line-of-sight vectors, satisfying
every constraint `(1a)`–`(1g)` and `(2a)`–`(2d)` simultaneously. -/
theorem witness_largeDivert_headOn_feasible :
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
    let χ₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    let ν₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 2], !₂[-1, 1]]
    p₀ ≠ 0 ∧ v₀ ≠ 0 ∧ χ₀ ≠ 0 ∧ ν₀ ≠ 0 ∧
      (∀ t : Fin 2, u t ≠ 0 ∧ losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u t ≠ 0) ∧
      velTraj (1 : ℝ) p₀ v₀ u 2 = !₂[0, 1] ∧
      controlEnergy u = 6 ∧
      IsFeasibleEq1 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u ∧
      IsFeasibleEq2 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u := by
  intro p₀ v₀ χ₀ ν₀ u
  have hl0 : losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u 0 = !₂[2, 0] := by
    rw [losVec_zero]; ext i; fin_cases i <;> norm_num [p₀, χ₀]
  have hl1 : losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u 1 = !₂[1, 1] := by
    rw [losVec_eq_add_sum (1 : ℝ) p₀ v₀ χ₀ ν₀ u (by omega)]
    ext i; fin_cases i <;> (simp [p₀, v₀, χ₀, ν₀]; norm_num)
  have hl2 : losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u 2 = 0 := by
    rw [losVec_N_eq_add_sum]; ext i
    fin_cases i <;> simp [Fin.sum_univ_two, p₀, v₀, χ₀, ν₀, u] <;> norm_num
  have hv2 : velTraj (1 : ℝ) p₀ v₀ u 2 = !₂[0, 1] := by
    rw [velTraj_N_eq_add_sum]; ext i; fin_cases i <;> simp [Fin.sum_univ_two, v₀, u]
  have hnz : ∀ t : Fin 2, u t ≠ 0 ∧ losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u t ≠ 0 := by
    intro t
    fin_cases t
    · exact ⟨ne_zero_of_coord 1 (by norm_num [u]),
        ne_zero_of_coord 0 (by rw [hl0]; norm_num)⟩
    · exact ⟨ne_zero_of_coord 0 (by norm_num [u]),
        ne_zero_of_coord 0 (by rw [hl1]; norm_num)⟩
  have hang : ∀ t : Fin 2,
      InnerProductGeometry.angle (u t) (losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u t) = Real.pi / 2 := by
    intro t
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    fin_cases t
    · rw [hl0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [u]
    · rw [hl1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [u]
  have hub : ∀ t : Fin 2, ‖u t‖ ≤ (2 : ℝ) := by
    intro t
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases t <;> norm_num [u]
  have henergy : controlEnergy u = 6 := by
    rw [controlEnergy_def, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [u]
  have hheading : hasHeadingAngle (velTraj (1 : ℝ) p₀ v₀ u 2) (Real.pi / 2) := by
    rw [hasHeadingAngle_pi_div_two_iff, hv2]; norm_num
  have hfeas1 : IsFeasibleEq1 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u :=
    ⟨hl2, hheading, hang, hub⟩
  have hmem : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  exact ⟨ne_zero_of_coord 0 (by norm_num [p₀]), ne_zero_of_coord 0 (by norm_num [v₀]),
    ne_zero_of_coord 0 (by norm_num [χ₀]), ne_zero_of_coord 1 (by norm_num [ν₀]),
    hnz, hv2, henergy, hfeas1, (isFeasibleEq1_iff_isFeasibleEq2 hmem u).mp hfeas1⟩

end Feasibility

end OptimalGuidance

end Papers.arxiv_2310_00398
