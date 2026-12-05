module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Wen Chen, Zesong
   Fei, Hing Cheung So, Chau Yuen, "Intelligent Reflecting Surface Assisted Localization:
   Performance Analysis and Algorithm Design", arXiv:2307.09232 (v1),
   https://arxiv.org/abs/2307.09232. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2307_09232.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Channel-to-Position Jacobian and Position Cramér–Rao Bound

This module formalizes the parameter-space transformation from target coordinates
`u_position = [x_u, y_u, Re(β), Im(β)]^T` to channel parameters
`u_channel = [τ_tot, μ_I2U, Re(β), Im(β)]^T`, the exact Jacobian matrix `∂u_channel / ∂u_position`,
the Fisher information congruence `F_position = J * F_channel * Jᵀ` (Eq. (7)), and the target
location Cramér–Rao bound `CRB[(x_u, y_u)^T]` (Eq. (20)) of Meng Hua et al. (`arXiv:2307.09232v1`).

## Main declarations

- `Papers.arxiv_2307_09232.positionParams`, `Papers.arxiv_2307_09232.channelParams`,
  `Papers.arxiv_2307_09232.positionToChannel`: position and channel parameterizations.
- `Papers.arxiv_2307_09232.channelPosJacobian`, `Papers.arxiv_2307_09232.channelPosJacobianCLM`,
  `Papers.arxiv_2307_09232.hasFDerivAt_positionToChannel`,
  `Papers.arxiv_2307_09232.fderiv_positionToChannel_single`: exact Fréchet derivative and
  Jacobian.
- `Papers.arxiv_2307_09232.positionFisherMatrix`,
  `Papers.arxiv_2307_09232.det_channelPosJacobian`,
  `Papers.arxiv_2307_09232.positionFisherMatrix_posDef_channelPosJacobian`,
  `Papers.arxiv_2307_09232.crbPosition`: position Fisher matrix congruence and localization CRB.

## Source correspondence

- `OneIRSforlocalization.tex` (`arXiv:2307.09232v1`),
  Section II.C (`\label{fishermatrix_position}`, lines 194–203; `\label{CRB_location}`,
  lines 242–245).

## Formalization notes

No source discrepancies in this module; see `## Formalization Notes` in
`Papers/arxiv_2307_09232/README.md` for discrepancies in later equations.
-/

@[expose] public section

namespace Papers.arxiv_2307_09232

open scoped Matrix

/-- Target-position parameter vector `[x_u, y_u, Re(β), Im(β)]` (Section II.C, line 197). -/
def positionParams (x y : ℝ) (β : ℂ) : Fin 4 → ℝ := ![x, y, β.re, β.im]
theorem positionParams_def (x y : ℝ) (β : ℂ) : positionParams x y β = ![x, y, β.re, β.im] := rfl
@[simp] theorem positionParams_apply_zero (x y : ℝ) (β : ℂ) : positionParams x y β 0 = x := rfl
@[simp] theorem positionParams_apply_one (x y : ℝ) (β : ℂ) : positionParams x y β 1 = y := rfl
@[simp] theorem positionParams_apply_two (x y : ℝ) (β : ℂ) : positionParams x y β 2 = β.re := rfl
@[simp] theorem positionParams_apply_three (x y : ℝ) (β : ℂ) :
    positionParams x y β 3 = β.im := rfl

/-- Channel parameter vector `[τ_tot, μ_I2U, Re(β), Im(β)]` (Section II.C, line 198). -/
def channelParams (τ μ : ℝ) (β : ℂ) : Fin 4 → ℝ := ![τ, μ, β.re, β.im]
theorem channelParams_def (τ μ : ℝ) (β : ℂ) : channelParams τ μ β = ![τ, μ, β.re, β.im] := rfl
@[simp] theorem channelParams_apply_zero (τ μ : ℝ) (β : ℂ) : channelParams τ μ β 0 = τ := rfl
@[simp] theorem channelParams_apply_one (τ μ : ℝ) (β : ℂ) : channelParams τ μ β 1 = μ := rfl
@[simp] theorem channelParams_apply_two (τ μ : ℝ) (β : ℂ) : channelParams τ μ β 2 = β.re := rfl
@[simp] theorem channelParams_apply_three (τ μ : ℝ) (β : ℂ) : channelParams τ μ β 3 = β.im := rfl

/-- Coordinate map `u_position ↦ u_channel` from `[x_u, y_u, β_Re, β_Im]` to
`[τ_tot, μ_I2U, β_Re, β_Im]` (Section II.C). -/
noncomputable def positionToChannel (qBS qI : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (θ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint (θ 0) (θ 1))),
    irsDirection qI (groundPoint (θ 0) (θ 1)), θ 2, θ 3]

theorem positionToChannel_def (qBS qI : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (θ : Fin 4 → ℝ) :
    positionToChannel qBS qI c θ =
      ![totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint (θ 0) (θ 1))),
        irsDirection qI (groundPoint (θ 0) (θ 1)), θ 2, θ 3] := rfl

@[simp] theorem positionToChannel_apply_zero (qBS qI : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (θ : Fin 4 → ℝ) : positionToChannel qBS qI c θ 0 =
      totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint (θ 0) (θ 1))) := rfl
@[simp] theorem positionToChannel_apply_one (qBS qI : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (θ : Fin 4 → ℝ) :
    positionToChannel qBS qI c θ 1 = irsDirection qI (groundPoint (θ 0) (θ 1)) := rfl
@[simp] theorem positionToChannel_apply_two (qBS qI : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (θ : Fin 4 → ℝ) : positionToChannel qBS qI c θ 2 = θ 2 := rfl
@[simp] theorem positionToChannel_apply_three (qBS qI : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (θ : Fin 4 → ℝ) : positionToChannel qBS qI c θ 3 = θ 3 := rfl

/-- Channel-to-position Jacobian matrix `∂u_channel / ∂u_position` (Eq. (7), line 202), whose
`(i, j)` entry is `∂(u_channel)_j / ∂(u_position)_i`. -/
noncomputable def channelPosJacobian (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let d := linkDistance qI (groundPoint x y)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * (x - qI 0) / (c * d)
    | 1, 0 => 2 * (y - qI 1) / (c * d)
    | 0, 1 => (y - qI 1) * (x - qI 0) / d ^ 3
    | 1, 1 => -((x - qI 0) ^ 2 + (qI 2) ^ 2) / d ^ 3
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

theorem channelPosJacobian_def (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y =
      let d := linkDistance qI (groundPoint x y)
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 2 * (x - qI 0) / (c * d)
        | 1, 0 => 2 * (y - qI 1) / (c * d)
        | 0, 1 => (y - qI 1) * (x - qI 0) / d ^ 3
        | 1, 1 => -((x - qI 0) ^ 2 + (qI 2) ^ 2) / d ^ 3
        | 2, 2 => 1
        | 3, 3 => 1
        | _, _ => 0 := rfl

@[simp] theorem channelPosJacobian_apply_zero_zero (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y 0 0 =
      2 * (x - qI 0) / (c * linkDistance qI (groundPoint x y)) := rfl
@[simp] theorem channelPosJacobian_apply_one_zero (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y 1 0 =
      2 * (y - qI 1) / (c * linkDistance qI (groundPoint x y)) := rfl
@[simp] theorem channelPosJacobian_apply_zero_one (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y 0 1 =
      (y - qI 1) * (x - qI 0) / (linkDistance qI (groundPoint x y)) ^ 3 := rfl
@[simp] theorem channelPosJacobian_apply_one_one (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y 1 1 =
      -((x - qI 0) ^ 2 + (qI 2) ^ 2) / (linkDistance qI (groundPoint x y)) ^ 3 := rfl
@[simp] theorem channelPosJacobian_apply_two_two (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y 2 2 = 1 := rfl
@[simp] theorem channelPosJacobian_apply_three_three (qI : EuclideanSpace ℝ (Fin 3)) (c x y : ℝ) :
    channelPosJacobian qI c x y 3 3 = 1 := rfl

private lemma linkDistance_groundPoint_eq_sqrt (qI : EuclideanSpace ℝ (Fin 3)) (x y : ℝ) :
    linkDistance qI (groundPoint x y) =
      Real.sqrt ((x - qI 0) ^ 2 + (y - qI 1) ^ 2 + (qI 2) ^ 2) := by
  rw [linkDistance_def, ← Real.sqrt_sq (norm_nonneg _), normSq_sub_groundPoint]

private lemma linkDistance_groundPoint_pos {qI : EuclideanSpace ℝ (Fin 3)} {x y : ℝ}
    (hne : groundPoint x y ≠ qI) : 0 < linkDistance qI (groundPoint x y) := by
  rw [linkDistance_def]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)

private lemma normSq_groundPoint_ne_zero {qI : EuclideanSpace ℝ (Fin 3)} {x y : ℝ}
    (hne : groundPoint x y ≠ qI) : (x - qI 0) ^ 2 + (y - qI 1) ^ 2 + (qI 2) ^ 2 ≠ 0 := by
  rw [← normSq_sub_groundPoint]; exact pow_ne_zero 2 (linkDistance_groundPoint_pos hne).ne'

/-- Partial derivative of `x ↦ linkDistance qI (groundPoint x y)` when `groundPoint x y ≠ qI`. -/
theorem hasDerivAt_linkDistance_groundPoint_fst {qI : EuclideanSpace ℝ (Fin 3)} {x y : ℝ}
    (hne : groundPoint x y ≠ qI) :
    HasDerivAt (fun t : ℝ ↦ linkDistance qI (groundPoint t y))
      ((x - qI 0) / linkDistance qI (groundPoint x y)) x := by
  rw [show (fun t : ℝ ↦ linkDistance qI (groundPoint t y)) = fun t ↦
      Real.sqrt ((t - qI 0) ^ 2 + (y - qI 1) ^ 2 + (qI 2) ^ 2) from
    funext fun t ↦ linkDistance_groundPoint_eq_sqrt qI t y]
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - qI 0) ^ 2) (2 * (x - qI 0)) x :=
    (((hasDerivAt_id' x).sub_const (qI 0)).pow 2).congr_deriv (by norm_num)
  refine (((hsq.add_const _).add_const _).sqrt (normSq_groundPoint_ne_zero hne)).congr_deriv ?_
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  rw [← linkDistance_groundPoint_eq_sqrt]; field_simp [hd_ne]

/-- Partial derivative of `y ↦ linkDistance qI (groundPoint x y)` when `groundPoint x y ≠ qI`. -/
theorem hasDerivAt_linkDistance_groundPoint_snd {qI : EuclideanSpace ℝ (Fin 3)} {x y : ℝ}
    (hne : groundPoint x y ≠ qI) :
    HasDerivAt (fun t : ℝ ↦ linkDistance qI (groundPoint x t))
      ((y - qI 1) / linkDistance qI (groundPoint x y)) y := by
  rw [show (fun t : ℝ ↦ linkDistance qI (groundPoint x t)) = fun t ↦
      Real.sqrt ((x - qI 0) ^ 2 + (t - qI 1) ^ 2 + (qI 2) ^ 2) from
    funext fun t ↦ linkDistance_groundPoint_eq_sqrt qI x t]
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - qI 1) ^ 2) (2 * (y - qI 1)) y :=
    (((hasDerivAt_id' y).sub_const (qI 1)).pow 2).congr_deriv (by norm_num)
  refine (((hsq.const_add _).add_const _).sqrt (normSq_groundPoint_ne_zero hne)).congr_deriv ?_
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  rw [← linkDistance_groundPoint_eq_sqrt]; field_simp [hd_ne]

/-- Partial derivative `∂τ_tot / ∂x_u` at `groundPoint x y` (`groundPoint x y ≠ qI`, `c ≠ 0`). -/
theorem hasDerivAt_totalToA_groundPoint_fst {qBS qI : EuclideanSpace ℝ (Fin 3)} {c x y : ℝ}
    (hne : groundPoint x y ≠ qI) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint t y)))
      (2 * (x - qI 0) / (c * linkDistance qI (groundPoint x y))) x := by
  rw [show (fun t : ℝ ↦ totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint t y))) =
      fun t ↦ linkDistance qBS qI / c + linkDistance qI (groundPoint t y) / (c / 2) from
    funext fun t ↦ by rw [totalToA_def, timeOfArrival_def, timeOfArrival_def]; ring]
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  refine (((hasDerivAt_linkDistance_groundPoint_fst hne).fun_div (hasDerivAt_const x (c / 2))
    (by simp [hc])).const_add (linkDistance qBS qI / c)).congr_deriv
    (by field_simp [hc, hd_ne]; ring)

/-- Partial derivative `∂τ_tot / ∂y_u` at `groundPoint x y` (`groundPoint x y ≠ qI`, `c ≠ 0`). -/
theorem hasDerivAt_totalToA_groundPoint_snd {qBS qI : EuclideanSpace ℝ (Fin 3)} {c x y : ℝ}
    (hne : groundPoint x y ≠ qI) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint x t)))
      (2 * (y - qI 1) / (c * linkDistance qI (groundPoint x y))) y := by
  rw [show (fun t : ℝ ↦ totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint x t))) =
      fun t ↦ linkDistance qBS qI / c + linkDistance qI (groundPoint x t) / (c / 2) from
    funext fun t ↦ by rw [totalToA_def, timeOfArrival_def, timeOfArrival_def]; ring]
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  refine (((hasDerivAt_linkDistance_groundPoint_snd hne).fun_div (hasDerivAt_const y (c / 2))
    (by simp [hc])).const_add (linkDistance qBS qI / c)).congr_deriv
    (by field_simp [hc, hd_ne]; ring)

/-- Partial derivative `∂μ_I2U / ∂x_u` at `groundPoint x y` (`groundPoint x y ≠ qI`). -/
theorem hasDerivAt_irsDirection_groundPoint_fst {qI : EuclideanSpace ℝ (Fin 3)} {x y : ℝ}
    (hne : groundPoint x y ≠ qI) :
    HasDerivAt (fun t : ℝ ↦ irsDirection qI (groundPoint t y))
      ((y - qI 1) * (x - qI 0) / (linkDistance qI (groundPoint x y)) ^ 3) x := by
  rw [show (fun t : ℝ ↦ irsDirection qI (groundPoint t y)) =
      fun t ↦ (qI 1 - y) / linkDistance qI (groundPoint t y) from
    funext fun t ↦ by rw [irsDirection_def, groundPoint_apply_one]]
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  refine ((hasDerivAt_const x (qI 1 - y)).fun_div
    (hasDerivAt_linkDistance_groundPoint_fst hne) hd_ne).congr_deriv ?_
  field_simp [hd_ne]; ring

/-- Partial derivative `∂μ_I2U / ∂y_u` at `groundPoint x y` (`groundPoint x y ≠ qI`). -/
theorem hasDerivAt_irsDirection_groundPoint_snd {qI : EuclideanSpace ℝ (Fin 3)} {x y : ℝ}
    (hne : groundPoint x y ≠ qI) :
    HasDerivAt (fun t : ℝ ↦ irsDirection qI (groundPoint x t))
      (-((x - qI 0) ^ 2 + (qI 2) ^ 2) / (linkDistance qI (groundPoint x y)) ^ 3) y := by
  rw [show (fun t : ℝ ↦ irsDirection qI (groundPoint x t)) =
      fun t ↦ (qI 1 - t) / linkDistance qI (groundPoint x t) from
    funext fun t ↦ by rw [irsDirection_def, groundPoint_apply_one]]
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ qI 1 - t) (-1) y := (hasDerivAt_id' y).const_sub (qI 1)
  refine (hnum.fun_div (hasDerivAt_linkDistance_groundPoint_snd hne) hd_ne).congr_deriv ?_
  have hd2 : (linkDistance qI (groundPoint x y)) ^ 2 =
      (x - qI 0) ^ 2 + (y - qI 1) ^ 2 + (qI 2) ^ 2 := by
    rw [linkDistance_def, normSq_sub_groundPoint]
  field_simp [hd_ne]; rw [hd2]; ring

private lemma hasFDerivAt_linkDistance_groundPoint {qI : EuclideanSpace ℝ (Fin 3)}
    {θ : Fin 4 → ℝ} (hne : groundPoint (θ 0) (θ 1) ≠ qI) :
    HasFDerivAt (fun η : Fin 4 → ℝ ↦ linkDistance qI (groundPoint (η 0) (η 1)))
      (((θ 0 - qI 0) / linkDistance qI (groundPoint (θ 0) (θ 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        ((θ 1 - qI 1) / linkDistance qI (groundPoint (θ 0) (θ 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) θ := by
  rw [show (fun η : Fin 4 → ℝ ↦ linkDistance qI (groundPoint (η 0) (η 1))) = fun η ↦
      Real.sqrt ((η 0 - qI 0) ^ 2 + (η 1 - qI 1) ^ 2 + (qI 2) ^ 2) from
    funext fun η ↦ linkDistance_groundPoint_eq_sqrt qI (η 0) (η 1)]
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) θ).sub_const (qI 0)
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) θ).sub_const (qI 1)
  refine ((((h0.pow 2).fun_add (h1.pow 2)).add_const ((qI 2) ^ 2)).sqrt
    (normSq_groundPoint_ne_zero hne)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← linkDistance_groundPoint_eq_sqrt]
  have hd_ne : linkDistance qI (groundPoint (θ 0) (θ 1)) ≠ 0 :=
    (linkDistance_groundPoint_pos hne).ne'
  field_simp [hd_ne]; ring

/-- Joint Fréchet derivative of
`θ ↦ totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint (θ 0) (θ 1)))`. -/
theorem hasFDerivAt_totalToA_groundPoint {qBS qI : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {θ : Fin 4 → ℝ} (hne : groundPoint (θ 0) (θ 1) ≠ qI) (hc : c ≠ 0) :
    HasFDerivAt
      (fun η : Fin 4 → ℝ ↦
        totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint (η 0) (η 1))))
      ((2 * (θ 0 - qI 0) / (c * linkDistance qI (groundPoint (θ 0) (θ 1)))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        (2 * (θ 1 - qI 1) / (c * linkDistance qI (groundPoint (θ 0) (θ 1)))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) θ := by
  rw [show (fun η : Fin 4 → ℝ ↦
        totalToA c (linkDistance qBS qI) (linkDistance qI (groundPoint (η 0) (η 1)))) =
      fun η ↦ linkDistance qBS qI / c + (2 / c) * linkDistance qI (groundPoint (η 0) (η 1)) from
    funext fun η ↦ by rw [totalToA_def, timeOfArrival_def, timeOfArrival_def]; ring]
  refine (((hasFDerivAt_linkDistance_groundPoint hne).const_mul (2 / c)).const_add _).congr_fderiv
    ?_
  ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hd_ne : linkDistance qI (groundPoint (θ 0) (θ 1)) ≠ 0 :=
    (linkDistance_groundPoint_pos hne).ne'
  field_simp [hc, hd_ne]

/-- Joint Fréchet derivative of `θ ↦ irsDirection qI (groundPoint (θ 0) (θ 1))`. -/
theorem hasFDerivAt_irsDirection_groundPoint {qI : EuclideanSpace ℝ (Fin 3)} {θ : Fin 4 → ℝ}
    (hne : groundPoint (θ 0) (θ 1) ≠ qI) :
    HasFDerivAt (fun η : Fin 4 → ℝ ↦ irsDirection qI (groundPoint (η 0) (η 1)))
      (((θ 1 - qI 1) * (θ 0 - qI 0) / (linkDistance qI (groundPoint (θ 0) (θ 1))) ^ 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        (-((θ 0 - qI 0) ^ 2 + (qI 2) ^ 2) / (linkDistance qI (groundPoint (θ 0) (θ 1))) ^ 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) θ := by
  rw [show (fun η : Fin 4 → ℝ ↦ irsDirection qI (groundPoint (η 0) (η 1))) =
      fun η ↦ (qI 1 - η 1) * (linkDistance qI (groundPoint (η 0) (η 1)))⁻¹ from
    funext fun η ↦ by rw [irsDirection_def, groundPoint_apply_one, div_eq_mul_inv]]
  have hd_ne : linkDistance qI (groundPoint (θ 0) (θ 1)) ≠ 0 :=
    (linkDistance_groundPoint_pos hne).ne'
  have hnum : HasFDerivAt (fun η : Fin 4 → ℝ ↦ qI 1 - η 1)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) θ := by
    simpa using (hasFDerivAt_const (qI 1) θ).fun_sub (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) θ)
  have hinv := (hasFDerivAt_inv hd_ne).comp θ (hasFDerivAt_linkDistance_groundPoint hne)
  refine (hnum.fun_mul hinv).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_apply, smul_eq_mul]
  have hd2 : (linkDistance qI (groundPoint (θ 0) (θ 1))) ^ 2 =
      (θ 0 - qI 0) ^ 2 + (θ 1 - qI 1) ^ 2 + (qI 2) ^ 2 := by
    rw [linkDistance_def, normSq_sub_groundPoint]
  field_simp [hd_ne]; rw [hd2]; ring

/-- Continuous linear map `v ↦ Jᵀ *ᵥ v` associated to the channel-to-position Jacobian `J`. -/
noncomputable def channelPosJacobianCLM (J : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ∑ i : Fin 4, J i j • ContinuousLinearMap.proj i

theorem channelPosJacobianCLM_def (J : Matrix (Fin 4) (Fin 4) ℝ) :
    channelPosJacobianCLM J =
      ContinuousLinearMap.pi fun j ↦ ∑ i : Fin 4, J i j • ContinuousLinearMap.proj i := rfl

@[simp] theorem channelPosJacobianCLM_apply (J : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (j : Fin 4) :
    channelPosJacobianCLM J v j = ∑ i : Fin 4, J i j * v i := by
  simp [channelPosJacobianCLM_def, smul_eq_mul]

theorem channelPosJacobianCLM_apply_single (J : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    channelPosJacobianCLM J (Pi.single i 1) j = J i j := by
  simp [Pi.single_apply]

/-- Joint Fréchet derivative of `positionToChannel` at `θ` when `groundPoint (θ 0) (θ 1) ≠ qI`
and `c ≠ 0`. -/
theorem hasFDerivAt_positionToChannel {qBS qI : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {θ : Fin 4 → ℝ} (hne : groundPoint (θ 0) (θ 1) ≠ qI) (hc : c ≠ 0) :
    HasFDerivAt (positionToChannel qBS qI c)
      (channelPosJacobianCLM (channelPosJacobian qI c (θ 0) (θ 1))) θ := by
  rw [channelPosJacobianCLM_def, hasFDerivAt_pi]
  intro j; fin_cases j
  · refine (hasFDerivAt_totalToA_groundPoint (qBS := qBS) hne hc).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_four, channelPosJacobian_def]
  · refine (hasFDerivAt_irsDirection_groundPoint hne).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_four, channelPosJacobian_def]
  · refine (by simpa using hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) θ : HasFDerivAt
      (fun η : Fin 4 → ℝ ↦ positionToChannel qBS qI c η 2) _ θ).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_four, channelPosJacobian_def]
  · refine (by simpa using hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) θ : HasFDerivAt
      (fun η : Fin 4 → ℝ ↦ positionToChannel qBS qI c η 3) _ θ).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_four, channelPosJacobian_def]

/-- Partial derivative along basis vector `Pi.single i 1` recovers `(channelPosJacobian) i j`. -/
theorem fderiv_positionToChannel_single {qBS qI : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {θ : Fin 4 → ℝ} (hne : groundPoint (θ 0) (θ 1) ≠ qI) (hc : c ≠ 0) (i j : Fin 4) :
    fderiv ℝ (positionToChannel qBS qI c) θ (Pi.single i 1) j =
      channelPosJacobian qI c (θ 0) (θ 1) i j := by
  rw [(hasFDerivAt_positionToChannel (qBS := qBS) hne hc).fderiv,
    channelPosJacobianCLM_apply_single]

/-- Position Fisher information matrix `F_position = J * F_channel * Jᵀ` (Eq. (7)). -/
def positionFisherMatrix (J F_ch : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := J * F_ch * Jᵀ
theorem positionFisherMatrix_def (J F_ch : Matrix (Fin 4) (Fin 4) ℝ) :
    positionFisherMatrix J F_ch = J * F_ch * Jᵀ := rfl

theorem positionFisherMatrix_isSymm {J F_ch : Matrix (Fin 4) (Fin 4) ℝ} (hF : F_ch.IsSymm) :
    (positionFisherMatrix J F_ch).IsSymm := by
  rw [positionFisherMatrix_def, ← Matrix.isHermitian_iff_isSymm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_mul_conjTranspose J (Matrix.isHermitian_iff_isSymm.mpr hF)

/-- Congruence `J * F_ch * Jᵀ` preserves positive semidefiniteness. -/
theorem positionFisherMatrix_posSemidef {J F_ch : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : F_ch.PosSemidef) : (positionFisherMatrix J F_ch).PosSemidef := by
  rw [positionFisherMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.mul_mul_conjTranspose_same J

/-- Determinant of the channel-to-position Jacobian: `det J = -2 * (x - qI 0) / (c * d^2)`. -/
theorem det_channelPosJacobian {qI : EuclideanSpace ℝ (Fin 3)} {c x y : ℝ}
    (hne : groundPoint x y ≠ qI) (hc : c ≠ 0) :
    (channelPosJacobian qI c x y).det =
      -2 * (x - qI 0) / (c * (linkDistance qI (groundPoint x y)) ^ 2) := by
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  have hd2 : (linkDistance qI (groundPoint x y)) ^ 2 =
      (x - qI 0) ^ 2 + (y - qI 1) ^ 2 + (qI 2) ^ 2 := by
    rw [linkDistance_def, normSq_sub_groundPoint]
  rw [Matrix.det_fin_four]; simp only [channelPosJacobian_def, Matrix.of_apply]
  field_simp [hc, hd_ne]; rw [hd2]; ring

/-- Congruence `J * F_ch * Jᵀ` preserves strict positive definiteness when `c ≠ 0`,
`groundPoint x y ≠ qI`, and `x ≠ qI 0`. -/
theorem positionFisherMatrix_posDef_channelPosJacobian {qI : EuclideanSpace ℝ (Fin 3)}
    {c x y : ℝ} {F_ch : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : F_ch.PosDef) (hne : groundPoint x y ≠ qI) (hc : c ≠ 0) (hx : x ≠ qI 0) :
    (positionFisherMatrix (channelPosJacobian qI c x y) F_ch).PosDef := by
  rw [positionFisherMatrix_def]
  have hd_ne : linkDistance qI (groundPoint x y) ≠ 0 := (linkDistance_groundPoint_pos hne).ne'
  have hdet : (channelPosJacobian qI c x y).det ≠ 0 := by
    rw [det_channelPosJacobian hne hc]
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx))
      (mul_ne_zero hc (pow_ne_zero 2 hd_ne))
  have hunit : IsUnit (channelPosJacobian qI c x y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hF.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hunit)

/-- Localization Cramér–Rao bound `CRB[(x_u, y_u)^T] = [F_position⁻¹]_{0,0} + [F_position⁻¹]_{1,1}`
(Eq. (20)). -/
noncomputable def crbPosition (F_pos : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  F_pos⁻¹ 0 0 + F_pos⁻¹ 1 1
theorem crbPosition_def (F_pos : Matrix (Fin 4) (Fin 4) ℝ) :
    crbPosition F_pos = F_pos⁻¹ 0 0 + F_pos⁻¹ 1 1 := rfl
theorem crbPosition_nonneg {F_pos : Matrix (Fin 4) (Fin 4) ℝ} (hF : F_pos.PosSemidef) :
    0 ≤ crbPosition F_pos := add_nonneg hF.inv.diag_nonneg hF.inv.diag_nonneg

end Papers.arxiv_2307_09232
