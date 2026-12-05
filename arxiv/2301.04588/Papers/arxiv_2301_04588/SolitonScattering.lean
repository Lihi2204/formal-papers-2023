module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.SolitonExample
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Example 1: Direct Scattering, Jost Solutions, and Potential Class

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4,
  Example 1 (`\label{exm1}`, `main.tex`, lines 574–590).
- Potential decay, smoothness, and asymptotic limits (`main.tex`, lines 576–581, Eqs.
  `\label{eq15}`–`\label{eq16}`):
  `solitonU0_satisfiesInitialDecay`, `solitonU_inPotentialClass`, `solitonU_reg`,
  `solitonU_tendsto_asymp`.
- Exact one-soliton Jost solutions and direct scattering verification (`main.tex`, lines 582–590,
  Definition 1 `\label{def1}`):
  `solitonPhiVec`, `solitonPsiVec`, `solitonFMinus`, `solitonFPlus`,
  `solitonSpectralZ_cont`, `solitonSpectralZ_Ioo`, `solitonA_cont_props`,
  `solitonPhiVec_satisfiesSpectralVecAt_cont`, `solitonPsiVec_satisfiesSpectralVecAt_cont`,
  `solitonPhiVec_satisfiesSpectralVecAt_Ioo`, `solitonPsiVec_satisfiesSpectralVecAt_Ioo`,
  `solitonFMinus_satisfiesSpectralMatAt`, `solitonFPlus_satisfiesSpectralMatAt`,
  `solitonFMinus_eq_solitonFPlus_mul_scatteringMatrix`, `solitonPsiVec_zeta_eq`,
  `solitonPhiVec_zeta_eq_c_smul_solitonPsiVec`, `solitonU_isScatteringDataFor`.

## Mathematical summary
This module constructs the exact closed-form one-soliton Jost solutions `solitonFMinus` and
`solitonFPlus` for the potential `solitonU S g` of Example 1, verifies initial-data decay,
membership in the time-dependent potential class, and direct scattering (`IsScatteringDataFor`).
All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

/-! ### Auxiliary soliton profile `solitonQ`, decay, smoothness, and potential class -/

private def solitonQ (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t

private theorem solitonDenom_ofReal_eq (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (solitonDenom S g x t : ℂ) = (Real.exp (S.ν * x) : ℂ) +
      (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) := by
  rw [solitonDenom_def, Complex.ofReal_add, Complex.ofReal_mul]

private theorem exp_pos_mul_exp_neg_eq (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    Real.exp (S.ν * x) * (S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) =
      S.c * Real.exp (4 * S.zeta * S.ν * t - g t) := by
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private theorem solitonQ_pos (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    0 < solitonQ S g x t := by
  dsimp only [solitonQ]; exact div_pos (mul_pos S.hc (Real.exp_pos _)) (solitonDenom_pos S g x t)

private theorem one_sub_solitonQ_eq (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    1 - solitonQ S g x t = Real.exp (S.ν * x) / solitonDenom S g x t := by
  have hD := ne_of_gt (solitonDenom_pos S g x t)
  dsimp only [solitonQ]; rw [one_sub_div hD, solitonDenom_def]; ring

private theorem solitonQ_lt_one (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonQ S g x t < 1 := by
  have h : 0 < 1 - solitonQ S g x t := by
    rw [one_sub_solitonQ_eq]; exact div_pos (Real.exp_pos _) (solitonDenom_pos S g x t)
  linarith

private theorem solitonQ_le_exp (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonQ S g x t ≤
      (S.c * Real.exp (4 * S.zeta * S.ν * t - g t)) * Real.exp (-(2 * S.ν) * x) := by
  have hnum : 0 ≤ S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) := by positivity [S.hc]
  have hle : Real.exp (S.ν * x) ≤ solitonDenom S g x t := by
    rw [solitonDenom_def]; exact le_add_of_nonneg_right hnum
  calc solitonQ S g x t
      ≤ S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) / Real.exp (S.ν * x) :=
        div_le_div_of_nonneg_left hnum (Real.exp_pos _) hle
    _ = (S.c * Real.exp (4 * S.zeta * S.ν * t - g t)) * Real.exp (-(2 * S.ν) * x) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc S.c, mul_assoc S.c, ← Real.exp_add,
          ← Real.exp_add]
        congr 2; ring

private theorem one_sub_solitonQ_le_exp (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    1 - solitonQ S g x t ≤
      (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ * Real.exp ((2 * S.ν) * x) := by
  have ha : 0 < S.c * Real.exp (4 * S.zeta * S.ν * t - g t) := mul_pos S.hc (Real.exp_pos _)
  have hle : S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) ≤ solitonDenom S g x t := by
    rw [solitonDenom_def]; exact le_add_of_nonneg_left (le_of_lt (Real.exp_pos _))
  rw [one_sub_solitonQ_eq]
  calc Real.exp (S.ν * x) / solitonDenom S g x t
      ≤ Real.exp (S.ν * x) / (S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) :=
        div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (mul_pos S.hc (Real.exp_pos _)) hle
    _ = (S.c * Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹ * Real.exp ((2 * S.ν) * x) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_inv, ← Real.exp_neg,
          mul_left_comm, ← Real.exp_add, mul_assoc S.c⁻¹, ← Real.exp_add]
        congr 2; ring

private theorem solitonQ_mul_one_sub_eq (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (1 - solitonQ S g x t) * solitonQ S g x t =
      S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 := by
  rw [one_sub_solitonQ_eq]; dsimp only [solitonQ]
  rw [div_mul_div_comm, exp_pos_mul_exp_neg_eq, sq]

private theorem continuous_solitonDenom_x (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Continuous (fun x : ℝ ↦ solitonDenom S g x t) := by
  have h : (fun x : ℝ ↦ solitonDenom S g x t) = fun x ↦
      Real.exp (S.ν * x) + S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) :=
    funext fun x ↦ solitonDenom_def S g x t
  rw [h]; fun_prop

private theorem continuous_solitonQ_x (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Continuous (fun x : ℝ ↦ solitonQ S g x t) :=
  (continuous_const.mul (Real.continuous_exp.comp
    (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const))).div
    (continuous_solitonDenom_x S g t) (fun x ↦ ne_of_gt (solitonDenom_pos S g x t))

private theorem hasDerivAt_solitonDenom_x' (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ solitonDenom S g y t)
      (S.ν * (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t))) x := by
  have h : (fun y ↦ solitonDenom S g y t) = fun y ↦
      Real.exp (S.ν * y) + S.c * Real.exp (-S.ν * y + 4 * S.zeta * S.ν * t - g t) :=
    funext fun y ↦ solitonDenom_def S g y t
  rw [h]
  exact (((hasDerivAt_id x).const_mul S.ν).exp.fun_add (((((hasDerivAt_id x).const_mul
    (-S.ν)).add_const (4 * S.zeta * S.ν * t)).sub_const (g t)).exp.const_mul S.c)).congr_deriv
    (by dsimp only [id_eq]; ring)

private theorem hasDerivAt_solitonQ_x' (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ solitonQ S g y t)
      (-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) x := by
  have hnum := ((((hasDerivAt_id x).const_mul (-S.ν)).add_const
    (4 * S.zeta * S.ν * t)).sub_const (g t)).exp.const_mul S.c
  have hDpos := ne_of_gt (solitonDenom_pos S g x t)
  refine (hnum.div (hasDerivAt_solitonDenom_x' S g x t) hDpos).congr_deriv ?_
  have hab := exp_pos_mul_exp_neg_eq S g x t
  dsimp only [id_eq]; congr 1; rw [solitonDenom_def]; linear_combination -2 * S.ν * hab

private theorem hasDerivAt_solitonQ_t' (S : SolitonParams) {g : ℝ → ℝ} {g' : ℝ} (x t : ℝ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ solitonQ S g x s)
      ((4 * S.zeta * S.ν - g') * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g x t ^ 2) t := by
  have hnum := ((((hasDerivAt_id t).const_mul (4 * S.zeta * S.ν)).const_add
    (-S.ν * x)).fun_sub hg).exp.const_mul S.c
  have hDpos := ne_of_gt (solitonDenom_pos S g x t)
  have hden : HasDerivAt (fun s ↦ solitonDenom S g x s)
      (S.c * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * id t - g t) *
        (4 * S.zeta * S.ν * 1 - g'))) t := by
    have heq : (fun s ↦ solitonDenom S g x s) = fun s ↦
        Real.exp (S.ν * x) + S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * s - g s) :=
      funext fun s ↦ solitonDenom_def S g x s
    rw [heq]; exact hnum.const_add (Real.exp (S.ν * x))
  refine (hnum.div hden hDpos).congr_deriv ?_
  have hab := exp_pos_mul_exp_neg_eq S g x t
  dsimp only [id_eq]; congr 1; rw [solitonDenom_def]
  linear_combination (4 * S.zeta * S.ν - g') * hab

private theorem tendsto_solitonQ_atTop (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ solitonQ S g x t) atTop (𝓝 0) := by
  refine squeeze_zero (fun x ↦ le_of_lt (solitonQ_pos S g x t))
    (fun x ↦ solitonQ_le_exp S g x t) ?_
  simpa only [mul_zero, Function.comp_apply, id_eq] using (tendsto_const_nhds (x := S.c *
    Real.exp (4 * S.zeta * S.ν * t - g t))).mul (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith [S.hν] : -(2 * S.ν) < 0) tendsto_id))

private theorem tendsto_one_sub_solitonQ_atBot (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ 1 - solitonQ S g x t) atBot (𝓝 0) := by
  refine squeeze_zero (fun x ↦ sub_nonneg.mpr (le_of_lt (solitonQ_lt_one S g x t)))
    (fun x ↦ one_sub_solitonQ_le_exp S g x t) ?_
  simpa only [mul_zero, Function.comp_apply, id_eq] using (tendsto_const_nhds (x := (S.c *
    Real.exp (4 * S.zeta * S.ν * t - g t))⁻¹)).mul (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot (by linarith [S.hν] : 0 < 2 * S.ν) tendsto_id))

private theorem tendsto_solitonKernel_atTop (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2)
      atTop (𝓝 0) := by
  have heq : (fun x : ℝ ↦ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) =
      fun x ↦ (1 - solitonQ S g x t) * solitonQ S g x t :=
    funext fun x ↦ (solitonQ_mul_one_sub_eq S g x t).symm
  rw [heq]
  simpa only [sub_zero, one_mul, mul_zero] using
    (tendsto_const_nhds.sub (tendsto_solitonQ_atTop S g t)).mul (tendsto_solitonQ_atTop S g t)

private theorem tendsto_solitonKernel_atBot (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2)
      atBot (𝓝 0) := by
  have heq : (fun x : ℝ ↦ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) =
      fun x ↦ (1 - solitonQ S g x t) * (1 - (1 - solitonQ S g x t)) :=
    funext fun x ↦ by rw [← solitonQ_mul_one_sub_eq]; ring
  rw [heq]
  simpa only [sub_zero, zero_mul] using
    (tendsto_one_sub_solitonQ_atBot S g t).mul
      (tendsto_const_nhds.sub (tendsto_one_sub_solitonQ_atBot S g t))

private theorem exp_phase_mul_neg_phase (α ρ t : ℝ) :
    Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add, show (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) +
    (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 0 by ring, Complex.exp_zero]

private theorem star_exp_phase' (α ρ t : ℝ) :
    star (Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]; ring

private theorem solitonU_sub_bgPlus (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t - S.P.bgPlus t =
      (S.P.bgMinus t - S.P.bgPlus t) * (solitonQ S g x t : ℂ) := by
  have hD := solitonDenom_ne_zero S g x t
  have hD_eq := solitonDenom_ofReal_eq S g x t
  rw [solitonU_def, BoundaryParams.bgPlus_def, BoundaryParams.bgMinus_def]
  dsimp only [solitonQ]; rw [Complex.ofReal_div, Complex.ofReal_mul]
  have hwp : Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) =
      Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * Complex.exp (I * (S.P.αPlus : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hwm : Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) =
      Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * Complex.exp (I * (S.P.αMinus : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  refine mul_right_cancel₀ hD ?_
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hD, mul_assoc (_ - _), div_mul_cancel₀ _ hD,
    hwp, hwm, hD_eq]
  ring

private theorem solitonU_sub_bgMinus (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t - S.P.bgMinus t =
      (S.P.bgPlus t - S.P.bgMinus t) * ((1 - solitonQ S g x t : ℝ) : ℂ) := by
  have h := solitonU_sub_bgPlus S g x t
  push_cast; linear_combination h

private theorem solitonU_eq_bgPlus_add (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t =
      S.P.bgPlus t + (S.P.bgMinus t - S.P.bgPlus t) * (solitonQ S g x t : ℂ) := by
  linear_combination solitonU_sub_bgPlus S g x t

private theorem hasDerivAt_solitonU_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ solitonU S g y t)
      ((S.P.bgMinus t - S.P.bgPlus t) *
        ((-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
          solitonDenom S g x t ^ 2 : ℝ) : ℂ)) x := by
  have hfun : (fun y ↦ solitonU S g y t) =
      fun y ↦ S.P.bgPlus t + (S.P.bgMinus t - S.P.bgPlus t) * (solitonQ S g y t : ℂ) :=
    funext fun y ↦ solitonU_eq_bgPlus_add S g y t
  rw [hfun]
  exact ((hasDerivAt_solitonQ_x' S g x t).ofReal_comp.const_mul
    (S.P.bgMinus t - S.P.bgPlus t)).const_add (S.P.bgPlus t)

private theorem deriv_solitonU_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ solitonU S g y t) x =
      (S.P.bgMinus t - S.P.bgPlus t) *
        ((-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
          solitonDenom S g x t ^ 2 : ℝ) : ℂ) :=
  (hasDerivAt_solitonU_x S g x t).deriv

private theorem hasDerivAt_deriv_solitonU_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (deriv (fun y ↦ solitonU S g y t))
      ((S.P.bgMinus t - S.P.bgPlus t) *
        ((4 * S.ν ^ 2 * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) *
          (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) /
          solitonDenom S g x t ^ 3 : ℝ) : ℂ)) x := by
  have hfun : deriv (fun y ↦ solitonU S g y t) = fun y ↦ (S.P.bgMinus t - S.P.bgPlus t) *
      ((-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g y t ^ 2 : ℝ) : ℂ) :=
    funext fun y ↦ deriv_solitonU_x S g y t
  rw [hfun]
  have hDpos := ne_of_gt (solitonDenom_pos S g x t)
  have hreal : HasDerivAt (fun y : ℝ ↦ -2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
      solitonDenom S g y t ^ 2)
      (4 * S.ν ^ 2 * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) *
        (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) /
        solitonDenom S g x t ^ 3) x :=
    ((hasDerivAt_const x (-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t))).div
      ((hasDerivAt_solitonDenom_x' S g x t).pow 2) (pow_ne_zero 2 hDpos)).congr_deriv
      (by simp only [Pi.pow_apply]; field_simp [hDpos]; ring)
  exact hreal.ofReal_comp.const_mul (S.P.bgMinus t - S.P.bgPlus t)

private theorem hasDerivAt_bgPhase (α ρ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)))
      (-2 * I * (ρ : ℂ) ^ 2 *
        Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) t := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    (2 * I * (ρ : ℂ) ^ 2)).const_sub (I * (α : ℂ))).cexp
  exact h.congr_deriv (by simp; ring)

private theorem hasDerivAt_negBgPhase (α ρ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)))
      (2 * I * (ρ : ℂ) ^ 2 *
        Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) t := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    (2 * I * (ρ : ℂ) ^ 2)).const_add (-I * (α : ℂ))).cexp
  exact h.congr_deriv (by simp; ring)

private theorem hasDerivAt_solitonU_t (S : SolitonParams) {g : ℝ → ℝ} {g' : ℝ} (x t : ℝ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ solitonU S g x s)
      (-2 * I * (S.P.ρ : ℂ) ^ 2 * solitonU S g x t +
        (S.P.bgMinus t - S.P.bgPlus t) *
          (((4 * S.zeta * S.ν - g') * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
            solitonDenom S g x t ^ 2 : ℝ) : ℂ)) t := by
  have hfun : (fun s ↦ solitonU S g x s) = fun s ↦ S.P.bgPlus s +
      (S.P.bgMinus s - S.P.bgPlus s) * (solitonQ S g x s : ℂ) :=
    funext fun s ↦ solitonU_eq_bgPlus_add S g x s
  rw [hfun]
  have hbp : HasDerivAt S.P.bgPlus (-2 * I * (S.P.ρ : ℂ) ^ 2 * S.P.bgPlus t) t := by
    have heq : S.P.bgPlus = fun s : ℝ ↦ (S.P.ρ : ℂ) *
        Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)) :=
      funext fun s ↦ BoundaryParams.bgPlus_def S.P s
    rw [heq]; exact ((hasDerivAt_bgPhase S.P.αPlus S.P.ρ t).const_mul (S.P.ρ : ℂ)).congr_deriv
      (by dsimp only; ring)
  have hbm : HasDerivAt S.P.bgMinus (-2 * I * (S.P.ρ : ℂ) ^ 2 * S.P.bgMinus t) t := by
    have heq : S.P.bgMinus = fun s : ℝ ↦ (S.P.ρ : ℂ) *
        Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)) :=
      funext fun s ↦ BoundaryParams.bgMinus_def S.P s
    rw [heq]; exact ((hasDerivAt_bgPhase S.P.αMinus S.P.ρ t).const_mul (S.P.ρ : ℂ)).congr_deriv
      (by dsimp only; ring)
  refine (hbp.fun_add ((hbm.fun_sub hbp).fun_mul
    (hasDerivAt_solitonQ_t' S x t hg).ofReal_comp)).congr_deriv ?_
  rw [solitonU_eq_bgPlus_add]; ring

/-- Spatial and temporal regularity of `solitonU S g` at $(x, t)$ whenever $g$ is differentiable
at $t$. -/
theorem solitonU_reg (S : SolitonParams) {g : ℝ → ℝ} (x t : ℝ) (hg : DifferentiableAt ℝ g t) :
    DifferentiableAt ℝ (fun s ↦ solitonU S g x s) t ∧
      DifferentiableAt ℝ (fun y ↦ solitonU S g y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ solitonU S g y t)) x :=
  ⟨(hasDerivAt_solitonU_t S x t hg.hasDerivAt).differentiableAt,
    (hasDerivAt_solitonU_x S g x t).differentiableAt,
    (hasDerivAt_deriv_solitonU_x S g x t).differentiableAt⟩

/-- Asymptotic limits $u(x, t) \to u_\pm(t)$ and $u_x(x, t) \to 0$ as $x \to \pm\infty$ for
`solitonU S g` (`main.tex`, Eq. (7)). -/
theorem solitonU_tendsto_asymp (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x ↦ solitonU S g x t) atBot (𝓝 (S.P.bgMinus t)) ∧
      Tendsto (fun x ↦ solitonU S g x t) atTop (𝓝 (S.P.bgPlus t)) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ solitonU S g y t) x) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ solitonU S g y t) x) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : (fun x ↦ solitonU S g x t) = fun x ↦ S.P.bgMinus t +
        (S.P.bgPlus t - S.P.bgMinus t) * ((1 - solitonQ S g x t : ℝ) : ℂ) :=
      funext fun x ↦ by linear_combination solitonU_sub_bgMinus S g x t
    rw [hfun]
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, Function.comp_apply] using
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto).comp
          (tendsto_one_sub_solitonQ_atBot S g t)))
  · have hfun : (fun x ↦ solitonU S g x t) = fun x ↦ S.P.bgPlus t +
        (S.P.bgMinus t - S.P.bgPlus t) * (solitonQ S g x t : ℂ) :=
      funext fun x ↦ solitonU_eq_bgPlus_add S g x t
    rw [hfun]
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, Function.comp_apply] using
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto).comp
          (tendsto_solitonQ_atTop S g t)))
  · have hfun : (fun x ↦ deriv (fun y ↦ solitonU S g y t) x) = fun x ↦
        (S.P.bgMinus t - S.P.bgPlus t) * (-2 * (S.ν : ℂ)) *
          ((S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 : ℝ) : ℂ) :=
      funext fun x ↦ by
        rw [deriv_solitonU_x]; simp only [Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow]; ring
    rw [hfun]
    simpa only [Complex.ofReal_zero, mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.continuousAt.tendsto).comp (tendsto_solitonKernel_atBot S g t))
  · have hfun : (fun x ↦ deriv (fun y ↦ solitonU S g y t) x) = fun x ↦
        (S.P.bgMinus t - S.P.bgPlus t) * (-2 * (S.ν : ℂ)) *
          ((S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 : ℝ) : ℂ) :=
      funext fun x ↦ by
        rw [deriv_solitonU_x]; simp only [Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow]; ring
    rw [hfun]
    simpa only [Complex.ofReal_zero, mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.continuousAt.tendsto).comp (tendsto_solitonKernel_atTop S g t))

private theorem integrableOn_one_add_mul_exp_Ici {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun x : ℝ ↦ (1 + x) * Real.exp (-(2 * ν) * x)) (Set.Ici 0) volume := by
  have hint : IntegrableOn (fun x : ℝ ↦ max 1 ν⁻¹ * Real.exp (-ν * x)) (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul _
  refine hint.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hx0 : 0 ≤ x := hx
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))]
  have h1 : 1 + x ≤ max 1 ν⁻¹ * (1 + ν * x) := by
    have hle1 : (1 : ℝ) ≤ max 1 ν⁻¹ := le_max_left _ _
    have hle2 : x ≤ max 1 ν⁻¹ * (ν * x) := by
      calc x = ν⁻¹ * (ν * x) := by field_simp [ne_of_gt hν]
        _ ≤ max 1 ν⁻¹ * (ν * x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (le_of_lt hν) hx0)
    linarith
  have h2 : 1 + ν * x ≤ Real.exp (ν * x) := by linarith [Real.add_one_le_exp (ν * x)]
  calc (1 + x) * Real.exp (-(2 * ν) * x)
      ≤ max 1 ν⁻¹ * (1 + ν * x) * Real.exp (-(2 * ν) * x) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    _ ≤ max 1 ν⁻¹ * Real.exp (ν * x) * Real.exp (-(2 * ν) * x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _)))
          (le_of_lt (Real.exp_pos _))
    _ = max 1 ν⁻¹ * Real.exp (-ν * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem integrableOn_one_sub_mul_exp_Iic {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) * Real.exp ((2 * ν) * x)) (Set.Iic 0) volume := by
  have hint : IntegrableOn (fun x : ℝ ↦ max 1 ν⁻¹ * Real.exp (ν * x)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic hν 0).const_mul _
  refine hint.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx0 : x ≤ 0 := hx
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))]
  have h1 : 1 - x ≤ max 1 ν⁻¹ * (1 + ν * (-x)) := by
    have hle1 : (1 : ℝ) ≤ max 1 ν⁻¹ := le_max_left _ _
    have hle2 : -x ≤ max 1 ν⁻¹ * (ν * (-x)) := by
      calc -x = ν⁻¹ * (ν * (-x)) := by field_simp [ne_of_gt hν]
        _ ≤ max 1 ν⁻¹ * (ν * (-x)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (le_of_lt hν) (by linarith))
    linarith
  have h2 : 1 + ν * (-x) ≤ Real.exp (ν * (-x)) := by linarith [Real.add_one_le_exp (ν * (-x))]
  calc (1 - x) * Real.exp ((2 * ν) * x)
      ≤ max 1 ν⁻¹ * (1 + ν * (-x)) * Real.exp ((2 * ν) * x) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    _ ≤ max 1 ν⁻¹ * Real.exp (ν * (-x)) * Real.exp ((2 * ν) * x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _)))
          (le_of_lt (Real.exp_pos _))
    _ = max 1 ν⁻¹ * Real.exp (ν * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem solitonU_moment_integrable (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) * ‖solitonU S g x t - S.P.bgMinus t‖) (Set.Iic 0) volume ∧
      IntegrableOn (fun x : ℝ ↦ (1 + x) * ‖solitonU S g x t - S.P.bgPlus t‖)
        (Set.Ici 0) volume := by
  set a : ℝ := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  set C : ℝ := ‖S.P.bgPlus t - S.P.bgMinus t‖
  constructor
  · have hcont : Continuous (fun x : ℝ ↦ (1 - x) * ‖solitonU S g x t - S.P.bgMinus t‖) := by
      have h : (fun x : ℝ ↦ (1 - x) * ‖solitonU S g x t - S.P.bgMinus t‖) = fun x ↦
          (1 - x) * (C * (1 - solitonQ S g x t)) := funext fun x ↦ by
        rw [solitonU_sub_bgMinus, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt (solitonQ_lt_one S g x t)))]
      rw [h]; exact (continuous_const.sub continuous_id).mul
        (continuous_const.mul (continuous_const.sub (continuous_solitonQ_x S g t)))
    refine ((integrableOn_one_sub_mul_exp_Iic S.hν).const_mul (C * a⁻¹)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx1 : 0 ≤ 1 - x := by have : x ≤ 0 := hx; linarith
    rw [Real.norm_of_nonneg (mul_nonneg hx1 (norm_nonneg _)), solitonU_sub_bgMinus, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt (solitonQ_lt_one S g x t)))]
    have hle := one_sub_solitonQ_le_exp S g x t
    calc (1 - x) * (C * (1 - solitonQ S g x t))
        ≤ (1 - x) * (C * (a⁻¹ * Real.exp ((2 * S.ν) * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) hx1
      _ = C * a⁻¹ * ((1 - x) * Real.exp ((2 * S.ν) * x)) := by ring
  · have hcont : Continuous (fun x : ℝ ↦ (1 + x) * ‖solitonU S g x t - S.P.bgPlus t‖) := by
      have h : (fun x : ℝ ↦ (1 + x) * ‖solitonU S g x t - S.P.bgPlus t‖) = fun x ↦
          (1 + x) * (‖S.P.bgMinus t - S.P.bgPlus t‖ * solitonQ S g x t) := funext fun x ↦ by
        rw [solitonU_sub_bgPlus, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (solitonQ_pos S g x t))]
      rw [h]; exact (continuous_const.add continuous_id).mul
        (continuous_const.mul (continuous_solitonQ_x S g t))
    refine ((integrableOn_one_add_mul_exp_Ici S.hν).const_mul
      (‖S.P.bgMinus t - S.P.bgPlus t‖ * a)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : 0 ≤ 1 + x := by have : 0 ≤ x := hx; linarith
    rw [Real.norm_of_nonneg (mul_nonneg hx1 (norm_nonneg _)), solitonU_sub_bgPlus, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt (solitonQ_pos S g x t))]
    have hle := solitonQ_le_exp S g x t
    calc (1 + x) * (‖S.P.bgMinus t - S.P.bgPlus t‖ * solitonQ S g x t)
        ≤ (1 + x) * (‖S.P.bgMinus t - S.P.bgPlus t‖ * (a * Real.exp (-(2 * S.ν) * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) hx1
      _ = ‖S.P.bgMinus t - S.P.bgPlus t‖ * a * ((1 + x) * Real.exp (-(2 * S.ν) * x)) := by ring

private theorem integrable_solitonKernel (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Integrable
      (fun x : ℝ ↦ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2)
      volume := by
  set a : ℝ := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  have ha : 0 < a := mul_pos S.hc (Real.exp_pos _)
  have hcont : Continuous (fun x : ℝ ↦ a / solitonDenom S g x t ^ 2) :=
    continuous_const.div ((continuous_solitonDenom_x S g t).pow 2)
      (fun x ↦ pow_ne_zero 2 (ne_of_gt (solitonDenom_pos S g x t)))
  have hIic : IntegrableOn (fun x : ℝ ↦ a / solitonDenom S g x t ^ 2) (Set.Iic 0) volume := by
    refine ((integrableOn_exp_mul_Iic (by linarith [S.hν] : 0 < 2 * S.ν) 0).const_mul a⁻¹).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt ha) (sq_nonneg _)), ← solitonQ_mul_one_sub_eq]
    calc (1 - solitonQ S g x t) * solitonQ S g x t
        ≤ (1 - solitonQ S g x t) * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt (solitonQ_lt_one S g x t))
            (sub_nonneg.mpr (le_of_lt (solitonQ_lt_one S g x t)))
      _ = 1 - solitonQ S g x t := mul_one _
      _ ≤ a⁻¹ * Real.exp ((2 * S.ν) * x) := one_sub_solitonQ_le_exp S g x t
  have hIoi : IntegrableOn (fun x : ℝ ↦ a / solitonDenom S g x t ^ 2) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by linarith [S.hν] : -(2 * S.ν) < 0) 0).const_mul a).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt ha) (sq_nonneg _)), ← solitonQ_mul_one_sub_eq]
    calc (1 - solitonQ S g x t) * solitonQ S g x t
        ≤ 1 * solitonQ S g x t :=
          mul_le_mul_of_nonneg_right (by linarith [solitonQ_pos S g x t])
            (le_of_lt (solitonQ_pos S g x t))
      _ = solitonQ S g x t := one_mul _
      _ ≤ a * Real.exp (-(2 * S.ν) * x) := solitonQ_le_exp S g x t
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi

/-- For any phase function $g : \mathbb{R} \to \mathbb{R}$, the time-$0$ profile
$x \mapsto u(x, 0)$ of `solitonU S g` satisfies the first-moment decay condition Eq. (6)
(`\label{eq15}`, `main.tex`, lines 576–581); in particular, when $g(0) = 0$ this is the repaired
initial profile $u_0(x)$ of Example 1. -/
theorem solitonU0_satisfiesInitialDecay (S : SolitonParams) (g : ℝ → ℝ) :
    SatisfiesInitialDecay S.P (fun x ↦ solitonU S g x 0) :=
  (satisfiesInitialDecay_iff _ _).mpr (solitonU_moment_integrable S g 0)

/-- The exact one-soliton potential `solitonU S g` belongs to the time-dependent potential class
Eq. (7) for every phase function $g : \mathbb{R} \to \mathbb{R}$
(`main.tex`, lines 576–592). -/
theorem solitonU_inPotentialClass (S : SolitonParams) (g : ℝ → ℝ) :
    InPotentialClass S.P (solitonU S g) := by
  rw [inPotentialClass_iff]
  intro t _
  obtain ⟨hIic, hIci⟩ := solitonU_moment_integrable S g t
  refine ⟨fun x ↦ (hasDerivAt_solitonU_x S g x t).differentiableAt,
    fun x ↦ (hasDerivAt_deriv_solitonU_x S g x t).differentiableAt, hIic, hIci, ?_, ?_⟩
  · have heq : (fun x : ℝ ↦ ‖deriv (fun y ↦ solitonU S g y t) x‖) = fun x ↦
        (‖S.P.bgMinus t - S.P.bgPlus t‖ * (2 * S.ν)) *
          (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) := by
      funext x; rw [deriv_solitonU_x, norm_mul, Complex.norm_real]
      have hpos : 0 ≤ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 :=
        div_nonneg (by positivity [S.hc]) (sq_nonneg _)
      rw [show -2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 =
        -(2 * S.ν) * (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) by
        ring, norm_mul, norm_neg, Real.norm_of_nonneg (by linarith [S.hν]),
        Real.norm_of_nonneg hpos]; ring
    rw [heq]; exact (integrable_solitonKernel S g t).const_mul _
  · have hcont : Continuous (fun x : ℝ ↦ ‖deriv (deriv (fun y ↦ solitonU S g y t)) x‖) := by
      have heq : deriv (deriv (fun y ↦ solitonU S g y t)) = fun x ↦
          (S.P.bgMinus t - S.P.bgPlus t) *
            ((4 * S.ν ^ 2 * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) *
              (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) /
              solitonDenom S g x t ^ 3 : ℝ) : ℂ) :=
        funext fun x ↦ (hasDerivAt_deriv_solitonU_x S g x t).deriv
      rw [heq]
      refine Continuous.norm (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).sub (continuous_const.mul
        (Real.continuous_exp.comp (((continuous_const.mul continuous_id).add continuous_const).sub
          continuous_const))))).div ((continuous_solitonDenom_x S g t).pow 3)
        (fun x ↦ pow_ne_zero 3 (ne_of_gt (solitonDenom_pos S g x t)))
    refine ((integrable_solitonKernel S g t).const_mul
      (‖S.P.bgMinus t - S.P.bgPlus t‖ * (4 * S.ν ^ 2))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), (hasDerivAt_deriv_solitonU_x S g x t).deriv,
      norm_mul, Complex.norm_real]
    have hsplit : 4 * S.ν ^ 2 * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) *
        (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) /
        solitonDenom S g x t ^ 3 =
        (4 * S.ν ^ 2) * (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) *
          (1 - 2 * solitonQ S g x t) := by
      have hD := ne_of_gt (solitonDenom_pos S g x t)
      have hdiff : Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) =
          solitonDenom S g x t * (1 - 2 * solitonQ S g x t) := by
        dsimp only [solitonQ]
        rw [mul_sub, mul_one, ← mul_div_assoc, mul_left_comm, mul_div_cancel₀ _ hD,
          solitonDenom_def]
        ring
      rw [hdiff]; field_simp [hD]
    rw [hsplit, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity [S.hν]),
      Real.norm_of_nonneg (div_nonneg (by positivity [S.hc]) (sq_nonneg _))]
    have hq_bd : ‖1 - 2 * solitonQ S g x t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [solitonQ_lt_one S g x t], by linarith [solitonQ_pos S g x t]⟩
    calc ‖S.P.bgMinus t - S.P.bgPlus t‖ *
          (4 * S.ν ^ 2 * (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) *
            ‖1 - 2 * solitonQ S g x t‖)
        ≤ ‖S.P.bgMinus t - S.P.bgPlus t‖ *
          (4 * S.ν ^ 2 * (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) *
            1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_bd
            (mul_nonneg (by positivity [S.hν]) (div_nonneg (by positivity [S.hc]) (sq_nonneg _))))
            (norm_nonneg _)
      _ = ‖S.P.bgMinus t - S.P.bgPlus t‖ * (4 * S.ν ^ 2) *
          (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) := by ring

/-! ### Closed-form one-soliton Jost columns and matrices -/

/-- Exact first Jost column $\varphi(x, \xi, t) = \mathrm{col}_0(f^-(x, \xi, t))$ for the
one-soliton potential `solitonU S g` (`main.tex`, lines 582–590). -/
def solitonPhiVec (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  let z := solitonSpectralZ S.P.ρ ξ
  let p := z - ξ
  let a := solitonA S ξ
  let Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
  let Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  let D : ℂ := (solitonDenom S g x t : ℂ)
  let wp := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  let wm := Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  vecTwo ((a * Ep + Em) / D * Complex.exp (-I * p * (x : ℂ)))
    ((I * (S.P.ρ : ℂ) / z) * (a * wp * Ep + wm * Em) / D * Complex.exp (-I * p * (x : ℂ)))

theorem solitonPhiVec_def (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonPhiVec S g ξ x t =
      let z := solitonSpectralZ S.P.ρ ξ
      let p := z - ξ
      let a := solitonA S ξ
      let Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
      let Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
      let D : ℂ := (solitonDenom S g x t : ℂ)
      let wp := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
      let wm := Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
      vecTwo ((a * Ep + Em) / D * Complex.exp (-I * p * (x : ℂ)))
        ((I * (S.P.ρ : ℂ) / z) * (a * wp * Ep + wm * Em) / D *
          Complex.exp (-I * p * (x : ℂ))) := by rfl

/-- Exact second Jost column $\psi(x, \xi, t) = \mathrm{col}_1(f^+(x, \xi, t))$ for the
one-soliton potential `solitonU S g` (`main.tex`, lines 582–590). -/
def solitonPsiVec (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  let z := solitonSpectralZ S.P.ρ ξ
  let p := z - ξ
  let a := solitonA S ξ
  let Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
  let Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  let D : ℂ := (solitonDenom S g x t : ℂ)
  let wps := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  let wms := Complex.exp (-I * (S.P.αMinus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  vecTwo ((-I * (S.P.ρ : ℂ) / z) * (wps * Ep + a * wms * Em) / D * Complex.exp (I * p * (x : ℂ)))
    ((Ep + a * Em) / D * Complex.exp (I * p * (x : ℂ)))

theorem solitonPsiVec_def (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonPsiVec S g ξ x t =
      let z := solitonSpectralZ S.P.ρ ξ
      let p := z - ξ
      let a := solitonA S ξ
      let Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
      let Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
      let D : ℂ := (solitonDenom S g x t : ℂ)
      let wps := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
      let wms := Complex.exp (-I * (S.P.αMinus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
      vecTwo
        ((-I * (S.P.ρ : ℂ) / z) * (wps * Ep + a * wms * Em) / D * Complex.exp (I * p * (x : ℂ)))
        ((Ep + a * Em) / D * Complex.exp (I * p * (x : ℂ))) := by rfl

/-- Exact left Jost matrix $f^-(x, \xi, t) = (\varphi \;\; a^{-1}\psi)$ for the one-soliton
potential `solitonU S g`. -/
def solitonFMinus (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fromCols (solitonPhiVec S g ξ x t) ((solitonA S ξ)⁻¹ • solitonPsiVec S g ξ x t)

theorem solitonFMinus_def (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonFMinus S g ξ x t =
      fromCols (solitonPhiVec S g ξ x t) ((solitonA S ξ)⁻¹ • solitonPsiVec S g ξ x t) := by rfl

@[simp]
theorem col0_solitonFMinus (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    col0 (solitonFMinus S g ξ x t) = solitonPhiVec S g ξ x t := by
  rw [solitonFMinus_def, col0_fromCols]

@[simp]
theorem col1_solitonFMinus (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    col1 (solitonFMinus S g ξ x t) = (solitonA S ξ)⁻¹ • solitonPsiVec S g ξ x t := by
  rw [solitonFMinus_def, col1_fromCols]

/-- Exact right Jost matrix $f^+(x, \xi, t) = (a^{-1}\varphi \;\; \psi)$ for the one-soliton
potential `solitonU S g`. -/
def solitonFPlus (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fromCols ((solitonA S ξ)⁻¹ • solitonPhiVec S g ξ x t) (solitonPsiVec S g ξ x t)

theorem solitonFPlus_def (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonFPlus S g ξ x t =
      fromCols ((solitonA S ξ)⁻¹ • solitonPhiVec S g ξ x t) (solitonPsiVec S g ξ x t) := by rfl

@[simp]
theorem col0_solitonFPlus (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    col0 (solitonFPlus S g ξ x t) = (solitonA S ξ)⁻¹ • solitonPhiVec S g ξ x t := by
  rw [solitonFPlus_def, col0_fromCols]

@[simp]
theorem col1_solitonFPlus (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    col1 (solitonFPlus S g ξ x t) = solitonPsiVec S g ξ x t := by
  rw [solitonFPlus_def, col1_fromCols]

/-! ### Spectral ODE and direct scattering verification (`IsScatteringDataFor`) -/

private theorem solitonPhiVec_eq_q (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonPhiVec S g ξ x t =
      let z := solitonSpectralZ S.P.ρ ξ
      let p := z - ξ
      let a := solitonA S ξ
      let wp := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
      let zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ)
      let zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
      vecTwo ((a + (1 - a) * (solitonQ S g x t : ℂ)) * Complex.exp (-I * p * (x : ℂ)))
        ((I * (S.P.ρ : ℂ) / z) * wp * (a + (zp / zm - a) * (solitonQ S g x t : ℂ)) *
          Complex.exp (-I * p * (x : ℂ))) := by
  have hD := solitonDenom_ne_zero S g x t
  have hD_eq := solitonDenom_ofReal_eq S g x t
  have hlin (u v : ℂ) :
      (u * (Real.exp (S.ν * x) : ℂ) +
        v * ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ))) /
        (solitonDenom S g x t : ℂ) =
      u + (v - u) * ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) /
        (solitonDenom S g x t : ℂ)) := by
    rw [div_eq_iff hD, add_mul, mul_div_assoc', div_mul_cancel₀ _ hD, hD_eq]; ring
  rw [solitonPhiVec_def, vecTwo_inj]
  dsimp only [solitonQ]; rw [Complex.ofReal_div, Complex.ofReal_mul, S.exp_alphaMinus_eq t]
  constructor
  · congr 1; simpa only [one_mul] using hlin (solitonA S ξ) 1
  · congr 1
    have h1 := hlin (solitonA S ξ)
      (((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ)))
    rw [mul_div_assoc]; linear_combination
      (I * (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ ξ) *
        Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * h1

private theorem solitonPsiVec_eq_q (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonPsiVec S g ξ x t =
      let z := solitonSpectralZ S.P.ρ ξ
      let p := z - ξ
      let a := solitonA S ξ
      let wps := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
      let zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ)
      let zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
      vecTwo
        ((-I * (S.P.ρ : ℂ) / z) * wps * (1 + (a * (zm / zp) - 1) * (solitonQ S g x t : ℂ)) *
          Complex.exp (I * p * (x : ℂ)))
        ((1 + (a - 1) * (solitonQ S g x t : ℂ)) * Complex.exp (I * p * (x : ℂ))) := by
  have hD := solitonDenom_ne_zero S g x t
  have hD_eq := solitonDenom_ofReal_eq S g x t
  have hlin (u v : ℂ) :
      (u * (Real.exp (S.ν * x) : ℂ) +
        v * ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ))) /
        (solitonDenom S g x t : ℂ) =
      u + (v - u) * ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) /
        (solitonDenom S g x t : ℂ)) := by
    rw [div_eq_iff hD, add_mul, mul_div_assoc', div_mul_cancel₀ _ hD, hD_eq]; ring
  rw [solitonPsiVec_def, vecTwo_inj]
  dsimp only [solitonQ]; rw [Complex.ofReal_div, Complex.ofReal_mul, S.exp_neg_alphaMinus_eq t]
  constructor
  · congr 1
    have h1 := hlin 1 (solitonA S ξ * (((S.zeta : ℂ) - I * (S.ν : ℂ)) /
      ((S.zeta : ℂ) + I * (S.ν : ℂ))))
    rw [mul_div_assoc]; linear_combination
      (-I * (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ ξ) *
        Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * h1
  · congr 1; simpa only [one_mul] using hlin 1 (solitonA S ξ)

private theorem solitonU_eq_q_zm (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t =
      (S.P.ρ : ℂ) * Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (1 + (2 * I * (S.ν : ℂ) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) * (solitonQ S g x t : ℂ)) := by
  rw [solitonU_eq_bgPlus_add, BoundaryParams.bgPlus_def, BoundaryParams.bgMinus_def,
    S.exp_alphaMinus_eq t]
  have hzm := S.zeta_sub_I_nu_ne_zero; field_simp [hzm]; ring

private theorem star_solitonU_eq_q_zp (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    star (solitonU S g x t) =
      (S.P.ρ : ℂ) * Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (1 - (2 * I * (S.ν : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ))) * (solitonQ S g x t : ℂ)) := by
  rw [solitonU_eq_q_zm]
  have h1 : star (2 * I * (S.ν : ℂ) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) =
      -(2 * I * (S.ν : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ))) := by
    simp only [Complex.star_def, map_div₀, map_sub, map_mul, map_ofNat, conj_I, conj_ofReal]; ring
  simp only [star_mul, star_add, star_one, h1, star_exp_phase', Complex.star_def, conj_ofReal]
  ring

private theorem rho_sq_eq' (S : SolitonParams) :
    (S.P.ρ : ℂ) ^ 2 = (S.zeta : ℂ) ^ 2 + (S.ν : ℂ) ^ 2 := by
  exact_mod_cast S.zeta_sq_add_nu_sq.symm

private theorem hasDerivAt_cexp_linear (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp
  exact h.congr_deriv (by simp; ring)

private theorem solitonPhiVec_satisfiesSpectralVecAt_of_z (S : SolitonParams) (g : ℝ → ℝ)
    (ξ : ℂ) (x t : ℝ)
    (hz : solitonSpectralZ S.P.ρ ξ ≠ 0)
    (hzm_z : solitonSpectralZ S.P.ρ ξ - ((S.zeta : ℂ) - I * (S.ν : ℂ)) ≠ 0)
    (hsub : ξ - (solitonSpectralZ S.P.ρ ξ - ξ) = (S.P.ρ : ℂ) ^ 2 / solitonSpectralZ S.P.ρ ξ) :
    SatisfiesSpectralVecAt (solitonU S g) ξ (fun y ↦ solitonPhiVec S g ξ y t) x t := by
  set z := solitonSpectralZ S.P.ρ ξ
  set p := z - ξ
  set a := solitonA S ξ
  set wp := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set wps := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  set q : ℂ := (solitonQ S g x t : ℂ)
  set ex : ℂ := Complex.exp (-I * p * (x : ℂ))
  have hq' : HasDerivAt (fun y ↦ (solitonQ S g y t : ℂ)) (-2 * (S.ν : ℂ) * (1 - q) * q) x := by
    refine (hasDerivAt_solitonQ_x' S g x t).ofReal_comp.congr_deriv ?_
    have hmulC : (1 - q) * q =
        ((S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 : ℝ) : ℂ) := by
      simp only [q]; exact_mod_cast solitonQ_mul_one_sub_eq S g x t
    have hreal : -2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g x t ^ 2 =
        (-2 * S.ν) * (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
          solitonDenom S g x t ^ 2) := by ring
    rw [hreal, Complex.ofReal_mul, ← hmulC]; push_cast; ring
  have hd0 : HasDerivAt (fun y ↦ solitonPhiVec S g ξ y t 0)
      (((1 - a) * (-2 * (S.ν : ℂ) * (1 - q) * q) +
        (a + (1 - a) * q) * (-I * p)) * ex) x := by
    have hfun : (fun y ↦ solitonPhiVec S g ξ y t 0) =
        fun y ↦ (a + (1 - a) * (solitonQ S g y t : ℂ)) * Complex.exp (-I * p * (y : ℂ)) :=
      funext fun y ↦ by rw [solitonPhiVec_eq_q, vecTwo_zero]
    rw [hfun]
    exact (((hq'.const_mul (1 - a)).const_add a).fun_mul
      (hasDerivAt_cexp_linear (-I * p) x)).congr_deriv (by simp only [ex, q]; ring)
  have hd1 : HasDerivAt (fun y ↦ solitonPhiVec S g ξ y t 1)
      ((I * (S.P.ρ : ℂ) / z) * wp *
        ((zp / zm - a) * (-2 * (S.ν : ℂ) * (1 - q) * q) +
          (a + (zp / zm - a) * q) * (-I * p)) * ex) x := by
    have hfun : (fun y ↦ solitonPhiVec S g ξ y t 1) = fun y ↦
        (I * (S.P.ρ : ℂ) / z) * wp * (a + (zp / zm - a) * (solitonQ S g y t : ℂ)) *
          Complex.exp (-I * p * (y : ℂ)) :=
      funext fun y ↦ by rw [solitonPhiVec_eq_q, vecTwo_one]
    rw [hfun]
    exact ((((hq'.const_mul (zp / zm - a)).const_add a).const_mul
      ((I * (S.P.ρ : ℂ) / z) * wp)).fun_mul
      (hasDerivAt_cexp_linear (-I * p) x)).congr_deriv (by simp only [ex, q]; ring)
  have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  have ha_eq : a = (z - zp) / (z - zm) := solitonA_def S ξ
  have hξ_eq : ξ = (z + (S.P.ρ : ℂ) ^ 2 / z) / 2 := by
    have h1 : ξ + p = z := by simp only [p]; ring
    linear_combination (h1 + hsub) / 2
  have hp_eq : p = (z - (S.P.ρ : ℂ) ^ 2 / z) / 2 := by
    have h1 : ξ + p = z := by simp only [p]; ring
    linear_combination (h1 - hsub) / 2
  rw [satisfiesSpectralVecAt_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [exact hd0.differentiableAt; exact hd1.differentiableAt],
    ?_, ?_⟩
  · rw [hd0.deriv, solitonPhiVec_eq_q, vecTwo_zero, vecTwo_one, star_solitonU_eq_q_zp]
    have hfact : ((S.P.ρ : ℂ) * wps * (1 - 2 * I * (S.ν : ℂ) / zp * q)) *
        ((I * (S.P.ρ : ℂ) / z) * wp * (a + (zp / zm - a) * q) * ex) =
        (wp * wps) * ((S.P.ρ : ℂ) * (1 - 2 * I * (S.ν : ℂ) / zp * q) *
          ((I * (S.P.ρ : ℂ) / z) * (a + (zp / zm - a) * q) * ex)) := by ring
    change ((1 - a) * (-2 * (S.ν : ℂ) * (1 - q) * q) + (a + (1 - a) * q) * (-I * p)) * ex -
        ((S.P.ρ : ℂ) * wps * (1 - 2 * I * (S.ν : ℂ) / zp * q)) *
          ((I * (S.P.ρ : ℂ) / z) * wp * (a + (zp / zm - a) * q) * ex) +
        I * ξ * ((a + (1 - a) * q) * ex) = 0
    rw [hfact, exp_phase_mul_neg_phase, one_mul, ha_eq, hξ_eq, hp_eq]
    field_simp [hz, hzm_z, hzp, hzm]; simp only [zp, zm]; rw [rho_sq_eq']
    ring_nf; simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring
  · rw [hd1.deriv, solitonPhiVec_eq_q, vecTwo_zero, vecTwo_one, solitonU_eq_q_zm]
    change (I * (S.P.ρ : ℂ) / z) * wp *
        ((zp / zm - a) * (-2 * (S.ν : ℂ) * (1 - q) * q) +
          (a + (zp / zm - a) * q) * (-I * p)) * ex -
        ((S.P.ρ : ℂ) * wp * (1 + 2 * I * (S.ν : ℂ) / zm * q)) * ((a + (1 - a) * q) * ex) -
        I * ξ * ((I * (S.P.ρ : ℂ) / z) * wp * (a + (zp / zm - a) * q) * ex) = 0
    rw [ha_eq, hξ_eq, hp_eq]
    field_simp [hz, hzm_z, hzm]; simp only [zp, zm]
    ring_nf; simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring,
      show (I : ℂ) ^ 4 = 1 by rw [pow_succ, pow_succ, I_sq]; ring_nf; simp [I_sq]]; ring

private theorem solitonPsiVec_satisfiesSpectralVecAt_of_z (S : SolitonParams) (g : ℝ → ℝ)
    (ξ : ℂ) (x t : ℝ)
    (hz : solitonSpectralZ S.P.ρ ξ ≠ 0)
    (hzm_z : solitonSpectralZ S.P.ρ ξ - ((S.zeta : ℂ) - I * (S.ν : ℂ)) ≠ 0)
    (hsub : ξ - (solitonSpectralZ S.P.ρ ξ - ξ) = (S.P.ρ : ℂ) ^ 2 / solitonSpectralZ S.P.ρ ξ) :
    SatisfiesSpectralVecAt (solitonU S g) ξ (fun y ↦ solitonPsiVec S g ξ y t) x t := by
  set z := solitonSpectralZ S.P.ρ ξ
  set p := z - ξ
  set a := solitonA S ξ
  set wp := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set wps := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  set q : ℂ := (solitonQ S g x t : ℂ)
  set ex : ℂ := Complex.exp (I * p * (x : ℂ))
  have hq' : HasDerivAt (fun y ↦ (solitonQ S g y t : ℂ)) (-2 * (S.ν : ℂ) * (1 - q) * q) x := by
    refine (hasDerivAt_solitonQ_x' S g x t).ofReal_comp.congr_deriv ?_
    have hmulC : (1 - q) * q =
        ((S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 : ℝ) : ℂ) := by
      simp only [q]; exact_mod_cast solitonQ_mul_one_sub_eq S g x t
    have hreal : -2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g x t ^ 2 =
        (-2 * S.ν) * (S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
          solitonDenom S g x t ^ 2) := by ring
    rw [hreal, Complex.ofReal_mul, ← hmulC]; push_cast; ring
  have hd0 : HasDerivAt (fun y ↦ solitonPsiVec S g ξ y t 0)
      ((-I * (S.P.ρ : ℂ) / z) * wps *
        ((a * (zm / zp) - 1) * (-2 * (S.ν : ℂ) * (1 - q) * q) +
          (1 + (a * (zm / zp) - 1) * q) * (I * p)) * ex) x := by
    have hfun : (fun y ↦ solitonPsiVec S g ξ y t 0) = fun y ↦
        (-I * (S.P.ρ : ℂ) / z) * wps * (1 + (a * (zm / zp) - 1) * (solitonQ S g y t : ℂ)) *
          Complex.exp (I * p * (y : ℂ)) :=
      funext fun y ↦ by rw [solitonPsiVec_eq_q, vecTwo_zero]
    rw [hfun]
    exact ((((hq'.const_mul (a * (zm / zp) - 1)).const_add 1).const_mul
      ((-I * (S.P.ρ : ℂ) / z) * wps)).fun_mul (hasDerivAt_cexp_linear (I * p) x)).congr_deriv
      (by simp only [ex, q]; ring)
  have hd1 : HasDerivAt (fun y ↦ solitonPsiVec S g ξ y t 1)
      (((a - 1) * (-2 * (S.ν : ℂ) * (1 - q) * q) + (1 + (a - 1) * q) * (I * p)) * ex) x := by
    have hfun : (fun y ↦ solitonPsiVec S g ξ y t 1) =
        fun y ↦ (1 + (a - 1) * (solitonQ S g y t : ℂ)) * Complex.exp (I * p * (y : ℂ)) :=
      funext fun y ↦ by rw [solitonPsiVec_eq_q, vecTwo_one]
    rw [hfun]
    exact (((hq'.const_mul (a - 1)).const_add 1).fun_mul
      (hasDerivAt_cexp_linear (I * p) x)).congr_deriv (by simp only [ex, q]; ring)
  have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  have ha_eq : a = (z - zp) / (z - zm) := solitonA_def S ξ
  have hξ_eq : ξ = (z + (S.P.ρ : ℂ) ^ 2 / z) / 2 := by
    have h1 : ξ + p = z := by simp only [p]; ring
    linear_combination (h1 + hsub) / 2
  have hp_eq : p = (z - (S.P.ρ : ℂ) ^ 2 / z) / 2 := by
    have h1 : ξ + p = z := by simp only [p]; ring
    linear_combination (h1 - hsub) / 2
  rw [satisfiesSpectralVecAt_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [exact hd0.differentiableAt; exact hd1.differentiableAt],
    ?_, ?_⟩
  · rw [hd0.deriv, solitonPsiVec_eq_q, vecTwo_zero, vecTwo_one, star_solitonU_eq_q_zp]
    change (-I * (S.P.ρ : ℂ) / z) * wps *
        ((a * (zm / zp) - 1) * (-2 * (S.ν : ℂ) * (1 - q) * q) +
          (1 + (a * (zm / zp) - 1) * q) * (I * p)) * ex -
        ((S.P.ρ : ℂ) * wps * (1 - 2 * I * (S.ν : ℂ) / zp * q)) * ((1 + (a - 1) * q) * ex) +
        I * ξ * ((-I * (S.P.ρ : ℂ) / z) * wps * (1 + (a * (zm / zp) - 1) * q) * ex) = 0
    rw [ha_eq, hξ_eq, hp_eq]
    field_simp [hz, hzm_z, hzp]; simp only [zp, zm]
    ring_nf; simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring,
      show (I : ℂ) ^ 4 = 1 by rw [pow_succ, pow_succ, I_sq]; ring_nf; simp [I_sq]]; ring
  · rw [hd1.deriv, solitonPsiVec_eq_q, vecTwo_zero, vecTwo_one, solitonU_eq_q_zm]
    have hfact : ((S.P.ρ : ℂ) * wp * (1 + 2 * I * (S.ν : ℂ) / zm * q)) *
        ((-I * (S.P.ρ : ℂ) / z) * wps * (1 + (a * (zm / zp) - 1) * q) * ex) =
        (wp * wps) * ((S.P.ρ : ℂ) * (1 + 2 * I * (S.ν : ℂ) / zm * q) *
          ((-I * (S.P.ρ : ℂ) / z) * (1 + (a * (zm / zp) - 1) * q) * ex)) := by ring
    change ((a - 1) * (-2 * (S.ν : ℂ) * (1 - q) * q) + (1 + (a - 1) * q) * (I * p)) * ex -
        ((S.P.ρ : ℂ) * wp * (1 + 2 * I * (S.ν : ℂ) / zm * q)) *
          ((-I * (S.P.ρ : ℂ) / z) * wps * (1 + (a * (zm / zp) - 1) * q) * ex) -
        I * ξ * ((1 + (a - 1) * q) * ex) = 0
    rw [hfact, exp_phase_mul_neg_phase, one_mul, ha_eq, hξ_eq, hp_eq]
    field_simp [hz, hzm_z, hzp, hzm]; simp only [zp, zm]; rw [rho_sq_eq']
    ring_nf; simp only [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring

private theorem spectralP_sq_of_mem_cont {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : ξ ∈ continuousSpectrum ρ) :
    (spectralP ρ ξ) ^ 2 = ξ ^ 2 - ρ ^ 2 := by
  have hnonneg : 0 ≤ ξ ^ 2 - ρ ^ 2 := by
    rcases mem_continuousSpectrum_iff.mp hξ with hL | hR <;> nlinarith
  rw [spectralP_def]; split_ifs
  · exact Real.sq_sqrt hnonneg
  · rw [neg_sq, Real.sq_sqrt hnonneg]

/-- On the continuous spectrum $\Sigma$, `solitonSpectralZ` equals $\xi + p(\xi) \in \mathbb{R}$. -/
theorem solitonSpectralZ_cont {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : ξ ∈ continuousSpectrum ρ) :
    solitonSpectralZ ρ (ξ : ℂ) = ((ξ + spectralP ρ ξ : ℝ) : ℂ) := by
  have habs : ρ ≤ |ξ| := by
    rcases mem_continuousSpectrum_iff.mp hξ with hL | hR
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; exact hR
  rw [solitonSpectralZ_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr (by simpa using habs))]
  simp

private theorem solitonSpectralZ_props_cont (S : SolitonParams) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) :
    solitonSpectralZ S.P.ρ (ξ : ℂ) ≠ 0 ∧
      solitonSpectralZ S.P.ρ (ξ : ℂ) - ((S.zeta : ℂ) - I * (S.ν : ℂ)) ≠ 0 ∧
      (ξ : ℂ) - (solitonSpectralZ S.P.ρ (ξ : ℂ) - (ξ : ℂ)) =
        (S.P.ρ : ℂ) ^ 2 / solitonSpectralZ S.P.ρ (ξ : ℂ) := by
  rw [solitonSpectralZ_cont S.P.hρ hξ]
  have hzR : ξ + spectralP S.P.ρ ξ ≠ 0 := by
    rw [spectralP_def]
    rcases mem_continuousSpectrum_iff.mp hξ with hL | hR
    · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [S.P.hρ]]
      have hsq : 0 ≤ Real.sqrt (ξ ^ 2 - S.P.ρ ^ 2) := Real.sqrt_nonneg _
      linarith [S.P.hρ]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [S.P.hρ]) h]
      have hsq : 0 ≤ Real.sqrt (ξ ^ 2 - S.P.ρ ^ 2) := Real.sqrt_nonneg _
      linarith [S.P.hρ]
  have hzC : ((ξ + spectralP S.P.ρ ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzR
  refine ⟨hzC, fun h ↦ ?_, ?_⟩
  · have him := congrArg Complex.im h; simp at him; linarith [S.hν]
  · rw [eq_div_iff hzC]
    have hp2 : (spectralP S.P.ρ ξ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2 := by
      exact_mod_cast spectralP_sq_of_mem_cont S.P.hρ hξ
    push_cast; linear_combination -hp2

/-- On the spectral gap $(-\rho, \rho)$, `solitonSpectralZ` equals
$\xi + p_{\mathrm{disc}}(\xi)$. -/
theorem solitonSpectralZ_Ioo {ρ ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-ρ) ρ) :
    solitonSpectralZ ρ (ξ : ℂ) = (ξ : ℂ) + discreteP ρ ξ := by
  rw [solitonSpectralZ_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Complex.ofReal_im _, by
    simpa [abs_lt] using hξ⟩ h]
  simp

private theorem solitonSpectralZ_props_Ioo (S : SolitonParams) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-S.P.ρ) S.P.ρ) :
    solitonSpectralZ S.P.ρ (ξ : ℂ) ≠ 0 ∧
      solitonSpectralZ S.P.ρ (ξ : ℂ) - ((S.zeta : ℂ) - I * (S.ν : ℂ)) ≠ 0 ∧
      (ξ : ℂ) - (solitonSpectralZ S.P.ρ (ξ : ℂ) - (ξ : ℂ)) =
        (S.P.ρ : ℂ) ^ 2 / solitonSpectralZ S.P.ρ (ξ : ℂ) := by
  rw [solitonSpectralZ_Ioo hξ]
  have hpos : 0 < S.P.ρ ^ 2 - ξ ^ 2 := by
    have : 0 < (S.P.ρ - ξ) * (S.P.ρ + ξ) := mul_pos (sub_pos.mpr hξ.2) (by linarith [hξ.1])
    linarith
  have hsq_pos : 0 < Real.sqrt (S.P.ρ ^ 2 - ξ ^ 2) := Real.sqrt_pos.mpr hpos
  have hz : (ξ : ℂ) + discreteP S.P.ρ ξ ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [discreteP_def] at him; linarith
  refine ⟨hz, fun h ↦ ?_, ?_⟩
  · have him := congrArg Complex.im h; simp [discreteP_def] at him; linarith [S.hν]
  · rw [eq_div_iff hz]
    have hp2 : discreteP S.P.ρ ξ ^ 2 = (ξ : ℂ) ^ 2 - (S.P.ρ : ℂ) ^ 2 := by
      rw [discreteP_def, mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hpos)]
      push_cast; ring
    linear_combination -hp2

/-- On the continuous spectrum $\Sigma$, `solitonA S (ξ : ℂ)` is nonzero and satisfies
$a(\xi)^* = a(\xi)^{-1}$. -/
theorem solitonA_cont_props (S : SolitonParams) {ξ : ℝ} (hξ : ξ ∈ continuousSpectrum S.P.ρ) :
    solitonA S (ξ : ℂ) ≠ 0 ∧ star (solitonA S (ξ : ℂ)) = (solitonA S (ξ : ℂ))⁻¹ := by
  rw [solitonA_def, solitonSpectralZ_cont S.P.hρ hξ]
  set r : ℝ := ξ + spectralP S.P.ρ ξ
  have hnum : (r : ℂ) - ((S.zeta : ℂ) + I * (S.ν : ℂ)) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith [S.hν]
  have hden : (r : ℂ) - ((S.zeta : ℂ) - I * (S.ν : ℂ)) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith [S.hν]
  refine ⟨div_ne_zero hnum hden, ?_⟩
  simp only [star_div₀, star_sub, star_add, star_mul, Complex.star_def, conj_ofReal, conj_I,
    inv_div]
  ring

/-- `solitonPhiVec` solves Eq. (3) on the continuous spectrum $\Sigma$. -/
theorem solitonPhiVec_satisfiesSpectralVecAt_cont (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S g) (ξ : ℂ) (fun y ↦ solitonPhiVec S g (ξ : ℂ) y t) x t := by
  obtain ⟨hz, hzm, hsub⟩ := solitonSpectralZ_props_cont S hξ
  exact solitonPhiVec_satisfiesSpectralVecAt_of_z S g (ξ : ℂ) x t hz hzm hsub

/-- `solitonPsiVec` solves Eq. (3) on the continuous spectrum $\Sigma$. -/
theorem solitonPsiVec_satisfiesSpectralVecAt_cont (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S g) (ξ : ℂ) (fun y ↦ solitonPsiVec S g (ξ : ℂ) y t) x t := by
  obtain ⟨hz, hzm, hsub⟩ := solitonSpectralZ_props_cont S hξ
  exact solitonPsiVec_satisfiesSpectralVecAt_of_z S g (ξ : ℂ) x t hz hzm hsub

/-- `solitonPhiVec` solves Eq. (3) on the spectral gap $(-\rho, \rho)$. -/
theorem solitonPhiVec_satisfiesSpectralVecAt_Ioo (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-S.P.ρ) S.P.ρ) (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S g) (ξ : ℂ) (fun y ↦ solitonPhiVec S g (ξ : ℂ) y t) x t := by
  obtain ⟨hz, hzm, hsub⟩ := solitonSpectralZ_props_Ioo S hξ
  exact solitonPhiVec_satisfiesSpectralVecAt_of_z S g (ξ : ℂ) x t hz hzm hsub

/-- `solitonPsiVec` solves Eq. (3) on the spectral gap $(-\rho, \rho)$. -/
theorem solitonPsiVec_satisfiesSpectralVecAt_Ioo (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (-S.P.ρ) S.P.ρ) (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S g) (ξ : ℂ) (fun y ↦ solitonPsiVec S g (ξ : ℂ) y t) x t := by
  obtain ⟨hz, hzm, hsub⟩ := solitonSpectralZ_props_Ioo S hξ
  exact solitonPsiVec_satisfiesSpectralVecAt_of_z S g (ξ : ℂ) x t hz hzm hsub

private theorem satisfiesSpectralVecAt_const_smul (u : ℝ → ℝ → ℂ) (ξ c : ℂ)
    (f : ℝ → Fin 2 → ℂ) (x t : ℝ) (hf : SatisfiesSpectralVecAt u ξ f x t) :
    SatisfiesSpectralVecAt u ξ (fun y ↦ c • f y) x t := by
  rw [satisfiesSpectralVecAt_iff] at hf ⊢
  obtain ⟨hdiff, h0, h1⟩ := hf
  have hd : ∀ i : Fin 2, HasDerivAt (fun y ↦ (c • f y) i) (c * deriv (fun y ↦ f y i) x) x :=
    fun i ↦ (hdiff i).hasDerivAt.const_mul c
  refine ⟨fun i ↦ (hd i).differentiableAt, ?_, ?_⟩
  · rw [(hd 0).deriv]; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h0
  · rw [(hd 1).deriv]; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h1

/-- `solitonFMinus` solves the $2 \times 2$ matrix Zakharov–Shabat equation Eq. (10) on $\Sigma$. -/
theorem solitonFMinus_satisfiesSpectralMatAt (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) (x t : ℝ) :
    SatisfiesSpectralMatAt (solitonU S g) (ξ : ℂ) (fun y ↦ solitonFMinus S g (ξ : ℂ) y t) x t := by
  rw [satisfiesSpectralMatAt_iff_cols]
  refine ⟨?_, ?_⟩
  · simpa only [col0_solitonFMinus] using
      solitonPhiVec_satisfiesSpectralVecAt_cont S g hξ x t
  · simpa only [col1_solitonFMinus] using satisfiesSpectralVecAt_const_smul _ _ _ _ _ _
      (solitonPsiVec_satisfiesSpectralVecAt_cont S g hξ x t)

/-- `solitonFPlus` solves the $2 \times 2$ matrix Zakharov–Shabat equation Eq. (10) on $\Sigma$. -/
theorem solitonFPlus_satisfiesSpectralMatAt (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) (x t : ℝ) :
    SatisfiesSpectralMatAt (solitonU S g) (ξ : ℂ) (fun y ↦ solitonFPlus S g (ξ : ℂ) y t) x t := by
  rw [satisfiesSpectralMatAt_iff_cols]
  refine ⟨?_, ?_⟩
  · simpa only [col0_solitonFPlus] using satisfiesSpectralVecAt_const_smul _ _ _ _ _ _
      (solitonPhiVec_satisfiesSpectralVecAt_cont S g hξ x t)
  · simpa only [col1_solitonFPlus] using
      solitonPsiVec_satisfiesSpectralVecAt_cont S g hξ x t

/-- Scattering transition relation $f^-(x, \xi, t) = f^+(x, \xi, t) S(\xi, t)$ on $\Sigma$ for the
reflectionless one-soliton solution (`b = 0`). -/
theorem solitonFMinus_eq_solitonFPlus_mul_scatteringMatrix (S : SolitonParams) (g : ℝ → ℝ)
    {ξ : ℝ} (hξ : ξ ∈ continuousSpectrum S.P.ρ) (x t : ℝ) :
    solitonFMinus S g (ξ : ℂ) x t =
      solitonFPlus S g (ξ : ℂ) x t *
        scatteringMatrix ((solitonScatteringData S g).a (ξ : ℂ) t)
          ((solitonScatteringData S g).b (ξ : ℂ) t) := by
  obtain ⟨ha_ne, hstar_a⟩ := solitonA_cont_props S hξ
  rw [solitonScatteringData_a, solitonScatteringData_b, solitonFMinus_def, solitonFPlus_def,
    fromCols_def, fromCols_def, scatteringMatrix_def, matrixTwo_mul, hstar_a]
  simp only [Pi.smul_apply, smul_eq_mul, star_zero, mul_zero, add_zero, zero_add, matrixTwo_inj]
  refine ⟨?_, by ring, ?_, by ring⟩ <;> field_simp [ha_ne]

/-- Closed-form bound-state expression for `solitonPsiVec` at the discrete eigenvalue $\zeta$. -/
theorem solitonPsiVec_zeta_eq (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonPsiVec S g (S.zeta : ℂ) x t =
      (solitonDenom S g x t : ℂ)⁻¹ •
        vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
          Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1 := by
  have hz : solitonSpectralZ S.P.ρ (S.zeta : ℂ) = (S.zeta : ℂ) + I * (S.ν : ℂ) := by
    rw [solitonSpectralZ_Ioo ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩, S.discreteP_zeta]
  have ha : solitonA S (S.zeta : ℂ) = 0 := by rw [solitonA_def, hz, sub_self, zero_div]
  have hexp : (Real.exp (S.ν * x) : ℂ) * Complex.exp (I * (I * (S.ν : ℂ)) * (x : ℂ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    have h0 : ((S.ν * x : ℝ) : ℂ) + I * (I * (S.ν : ℂ)) * (x : ℂ) = 0 := by
      push_cast; linear_combination (S.ν : ℂ) * (x : ℂ) * I_mul_I
    rw [h0, Complex.exp_zero]
  rw [solitonPsiVec_def, hz, ha, vecTwo_smul, vecTwo_inj]
  have hp : (S.zeta : ℂ) + I * (S.ν : ℂ) - (S.zeta : ℂ) = I * (S.ν : ℂ) := by ring
  rw [hp]; simp only [zero_mul, add_zero, mul_one]
  have hD := solitonDenom_ne_zero S g x t
  have hρ := S.rho_ne_zero; have hzp := S.zeta_add_I_nu_ne_zero
  constructor
  · have h1 : -I * (S.P.ρ : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) *
        (Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
          (Real.exp (S.ν * x) : ℂ)) / (solitonDenom S g x t : ℂ) *
          Complex.exp (I * (I * (S.ν : ℂ)) * (x : ℂ)) =
        -I * (S.P.ρ : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) *
          Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) /
          (solitonDenom S g x t : ℂ) *
          ((Real.exp (S.ν * x) : ℂ) * Complex.exp (I * (I * (S.ν : ℂ)) * (x : ℂ))) := by ring
    rw [h1, hexp, mul_one]
    have hsq := S.complex_sq_identity
    field_simp [hD, hρ, hzp]; linear_combination hsq
  · rw [div_eq_mul_inv, mul_right_comm, hexp, one_mul]

/-- Bound-state proportionality $\varphi(x, \zeta, t) = c_1(t)\psi(x, \zeta, t)$ for the
one-soliton Jost solutions (`main.tex`, lines 583–590). -/
theorem solitonPhiVec_zeta_eq_c_smul_solitonPsiVec (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonPhiVec S g (S.zeta : ℂ) x t =
      (solitonScatteringData S g).c 0 t • solitonPsiVec S g (S.zeta : ℂ) x t := by
  have hz : solitonSpectralZ S.P.ρ (S.zeta : ℂ) = (S.zeta : ℂ) + I * (S.ν : ℂ) := by
    rw [solitonSpectralZ_Ioo ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩, S.discreteP_zeta]
  have ha : solitonA S (S.zeta : ℂ) = 0 := by rw [solitonA_def, hz, sub_self, zero_div]
  have hexp_x : (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) *
      Complex.exp (-I * (I * (S.ν : ℂ)) * (x : ℂ)) =
      (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    push_cast; linear_combination -(S.ν : ℂ) * (x : ℂ) * I_mul_I
  have hexp_t : Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) +
      4 * (S.zeta : ℂ) * (S.ν : ℂ) * (t : ℂ) - (g t : ℂ)) =
      Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [solitonPhiVec_def, solitonPsiVec_zeta_eq, hz, ha, smul_smul, vecTwo_smul, vecTwo_inj]
  have hp : (S.zeta : ℂ) + I * (S.ν : ℂ) - (S.zeta : ℂ) = I * (S.ν : ℂ) := by ring
  rw [hp, solitonScatteringData_c, hexp_t]
  simp only [zero_mul, zero_add, mul_one]
  have hD := solitonDenom_ne_zero S g x t
  have hρ := S.rho_ne_zero; have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  constructor
  · have hlhs : (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) /
        (solitonDenom S g x t : ℂ) * Complex.exp (-I * (I * (S.ν : ℂ)) * (x : ℂ)) =
        (S.c : ℂ) * ((Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) *
          Complex.exp (-I * (I * (S.ν : ℂ)) * (x : ℂ))) * (solitonDenom S g x t : ℂ)⁻¹ := by
      rw [div_eq_mul_inv]; ring
    rw [hlhs, hexp_x, S.exp_alphaMinus_eq t]
    have hfact : I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * (S.c : ℂ) *
        (Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
          (((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) *
          (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)) *
        (solitonDenom S g x t : ℂ)⁻¹ *
        (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
          Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) =
        (Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
          Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) *
        (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * (S.c : ℂ) *
          ((((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) *
            (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)) *
          (solitonDenom S g x t : ℂ)⁻¹ *
          (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ))) := by ring
    rw [hfact, exp_phase_mul_neg_phase, one_mul]
    field_simp [hD, hρ, hzm]; rw [rho_sq_eq']; ring_nf
    simp only [I_sq, show (I : ℂ) ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, I_sq]; norm_num]
    ring
  · have h1 : I * (S.P.ρ : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) *
        (Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
          ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ))) /
          (solitonDenom S g x t : ℂ) * Complex.exp (-I * (I * (S.ν : ℂ)) * (x : ℂ)) =
        I * (S.P.ρ : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) *
          Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * (S.c : ℂ) *
          ((Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) *
            Complex.exp (-I * (I * (S.ν : ℂ)) * (x : ℂ))) / (solitonDenom S g x t : ℂ) := by ring
    rw [h1, hexp_x]
    field_simp [hD, hρ, hzp]; rw [rho_sq_eq']; ring_nf; simp only [I_sq]; ring

/-- Complete direct-scattering verification (`IsScatteringDataFor`, Definition 1 `\label{def1}`)
linking `solitonU S g`, `solitonFMinus S g`, `solitonFPlus S g`, and `solitonScatteringData S g`
(`main.tex`, lines 582–590). -/
theorem solitonU_isScatteringDataFor (S : SolitonParams) (g : ℝ → ℝ) :
    IsScatteringDataFor S.P 1 (solitonU S g) (solitonFMinus S g) (solitonFPlus S g)
      (solitonScatteringData S g) := by
  rw [isScatteringDataFor_iff]
  refine ⟨fun ξ hξ x t ↦ ⟨solitonFMinus_satisfiesSpectralMatAt S g hξ x t,
    solitonFPlus_satisfiesSpectralMatAt S g hξ x t,
    solitonFMinus_eq_solitonFPlus_mul_scatteringMatrix S g hξ x t⟩, fun n t ↦ ?_⟩
  fin_cases n
  refine ⟨solitonScatteringData_xi_mem S g t, solitonScatteringData_a_zero S g t, fun x ↦ ?_⟩
  simp only [solitonScatteringData_ξ, col0_solitonFMinus, col1_solitonFPlus]
  exact solitonPhiVec_zeta_eq_c_smul_solitonPsiVec S g x t

end
end

end Papers.arxiv_2301_04588
