module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.CoordinatedManoeuvre
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pre-Filter, GNSS Polynomial Reconstructor, and Continuous Course Angle

Lean 4 formalization of the inverse aerodynamic velocity kinematics $f_{\xi_e}$, the Jacobian
$J_{\xi_e}$ and speed-bound estimates on $f_{\dot{\xi}}$ and $J_{\xi_e}$, the GNSS quadratic
polynomial least-squares reconstructor, and the lap-counter continuous course estimator and Lemma 2
from Nicola Mimmo and Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation*
(`arXiv:2302.06265`).

## Main declarations

- **Inverse aerodynamic velocity kinematics, Jacobian, & speed bounds**:
  `Papers.«arxiv-2302.06265».continuousCourse`, `Papers.«arxiv-2302.06265».fXi`,
  `Papers.«arxiv-2302.06265».velFromAeroJac`,
  `Papers.«arxiv-2302.06265».velFromAeroJac_mulVec`,
  `Papers.«arxiv-2302.06265».fXiDot`, `Papers.«arxiv-2302.06265».fXie`,
  `Papers.«arxiv-2302.06265».velFromAeroJac_mulVec_fXiDot`,
  `Papers.«arxiv-2302.06265».fXi_velFromAero`,
  `Papers.«arxiv-2302.06265».fXiDot_velFromAero_velDotFromAero`,
  `Papers.«arxiv-2302.06265».SpeedBoundsCond`,
  `Papers.«arxiv-2302.06265».speed_pos_of_speedBoundsCond`,
  `Papers.«arxiv-2302.06265».speed_mul_cos_grade_gt_of_speedBoundsCond`,
  `Papers.«arxiv-2302.06265».abs_fXiDot_le_of_speedBoundsCond`,
  `Papers.«arxiv-2302.06265».norm_fXiDot_le_of_speedBoundsCond`,
  `Papers.«arxiv-2302.06265».fXieJac`, `Papers.«arxiv-2302.06265».hasFDerivAt_fXie`,
  `Papers.«arxiv-2302.06265».abs_fXieJac_le_of_speedBoundsCond`.
- **GNSS quadratic polynomial least-squares reconstructor**:
  `Papers.«arxiv-2302.06265».gnssPoly`, `Papers.«arxiv-2302.06265».gnssVandermonde`,
  `Papers.«arxiv-2302.06265».gnssDesignMatrix`, `Papers.«arxiv-2302.06265».gnssNormalMatrix`,
  `Papers.«arxiv-2302.06265».gnssGainMatrix`, `Papers.«arxiv-2302.06265».gnssBasisMat`,
  `Papers.«arxiv-2302.06265».gnssVandermonde_mulVec_eq_zero_imp`,
  `Papers.«arxiv-2302.06265».gnssDesignMatrix_normal_quadForm_pos`,
  `Papers.«arxiv-2302.06265».gnssGainMatrix_mul_designMatrix`,
  `Papers.«arxiv-2302.06265».gnssGainMatrix_isUniqueMinimizer`,
  `Papers.«arxiv-2302.06265».velEstErr_eq`, `Papers.«arxiv-2302.06265».velEstCov`,
  `Papers.«arxiv-2302.06265».abs_gnssBasisMat_le`.
- **Continuous-course estimator & Lemma 2**:
  `Papers.«arxiv-2302.06265».lemma_continuityHatChi_slit`,
  `Papers.«arxiv-2302.06265».lemma_continuityHatChi`,
  `Papers.«arxiv-2302.06265».lemma_continuityHatChi_neg`.

## Source correspondence

- Section 3.2.1 (`\eqref{eq:xie}`–`\eqref{eq:Least Squares}`, lines 479–551) & Appendix A.3
  (`\label{sec:fxie}`, lines 1296–1332): `continuousCourse`, `fXi`, `velFromAeroJac`, `fXiDot`,
  `fXie`, `gnssPoly`, `gnssVandermonde`, `gnssDesignMatrix`, `gnssGainMatrix`.
- Section 3.2.2 (`\label{sec:hatchi}`, `\eqref{eq:fchi_new2}`, `Lemma \ref{lemma:ContinuityHatChi}`,
  lines 556–595) & Appendix A.4 (`\label{sec:ProofContinuityHatChi}`, lines 1334–1345):
  `lemma_continuityHatChi_slit`, `lemma_continuityHatChi`, `lemma_continuityHatChi_neg`.
- Section 4.1 (`\label{sec:PreFilterPerformance}`, `\eqref{eq:tilde_ve}`, `\eqref{eq:Rv}`,
  `\eqref{eq:bar_R_vk}`, `Assumption \ref{hyp:Speed}`, lines 706–815):
  `gnssBasisMat`, `velEstErr_eq`, `velEstCov`, `abs_gnssBasisMat_le`, `SpeedBoundsCond`,
  `abs_fXiDot_le_of_speedBoundsCond`, `norm_fXiDot_le_of_speedBoundsCond`,
  `fXieJac`, `hasFDerivAt_fXie`, `abs_fXieJac_le_of_speedBoundsCond`.

## Formalization Notes

- Section 3.2.2 Lemma 2 (`\label{lemma:ContinuityHatChi}`, lines 561–595): the literal global $C^1$
  claim fails at GNSS sample boundaries and tangential crossings (`CourseContinuity.lean`:
  `not_lemma2_sampleJump`, `not_lemma2_tangentialCrossing`), which also wires the repaired
  lemma to the actual $\mathcal{T}^\pm$ lap counters (`contDiffOn_continuousCourse_lapCount`).
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix Topology

/-! ### Inverse aerodynamic velocity kinematics and speed bounds -/

/-- Lap-counter compensated course angle
$f_\chi(v, N_+, N_-) = \mathrm{atan2}(v_y, v_x) + 2\pi(N_+ - N_-)$. -/
def continuousCourse (v : Fin 3 → ℝ) (nPlus nMinus : ℤ) : ℝ :=
  Complex.arg ⟨v 0, v 1⟩ + 2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ))

theorem continuousCourse_def (v : Fin 3 → ℝ) (nPlus nMinus : ℤ) :
    continuousCourse v nPlus nMinus =
      Complex.arg ⟨v 0, v 1⟩ + 2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ)) := by
  unfold continuousCourse; rfl

@[simp]
theorem continuousCourse_apply (v : Fin 3 → ℝ) (nPlus nMinus : ℤ) :
    continuousCourse v nPlus nMinus =
      Complex.arg ⟨v 0, v 1⟩ + 2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ)) := by
  unfold continuousCourse; rfl

/-- Inverse aerodynamic velocity map
$f_\xi(v) = \mathtt{col}(\sqrt{v^\top v}, -\sin^{-1}(v_z / \sqrt{v^\top v}),
f_\chi(v, N_+, N_-))$. -/
def fXi (v : Fin 3 → ℝ) (nPlus nMinus : ℤ) : Fin 3 → ℝ :=
  ![Real.sqrt (v ⬝ᵥ v), -Real.arcsin (v 2 / Real.sqrt (v ⬝ᵥ v)),
    continuousCourse v nPlus nMinus]

theorem fXi_def (v : Fin 3 → ℝ) (nPlus nMinus : ℤ) : fXi v nPlus nMinus =
    ![Real.sqrt (v ⬝ᵥ v), -Real.arcsin (v 2 / Real.sqrt (v ⬝ᵥ v)),
      continuousCourse v nPlus nMinus] := by
  unfold fXi; rfl

@[simp]
theorem fXi_apply (v : Fin 3 → ℝ) (nPlus nMinus : ℤ) (i : Fin 3) : fXi v nPlus nMinus i =
    ![Real.sqrt (v ⬝ᵥ v), -Real.arcsin (v 2 / Real.sqrt (v ⬝ᵥ v)),
      continuousCourse v nPlus nMinus] i := by
  unfold fXi; rfl

/-- Jacobian matrix $J_{h_v}(\xi) = \partial h_v(\xi) / \partial \xi \in \mathbb{R}^{3 \times 3}$
of the aerodynamic velocity parameterization. -/
def velFromAeroJac (ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos (ξ 2) * Real.cos (ξ 1), -(ξ 0 * Real.cos (ξ 2) * Real.sin (ξ 1)),
        -(ξ 0 * Real.sin (ξ 2) * Real.cos (ξ 1))],
      ![Real.sin (ξ 2) * Real.cos (ξ 1), -(ξ 0 * Real.sin (ξ 2) * Real.sin (ξ 1)),
        ξ 0 * Real.cos (ξ 2) * Real.cos (ξ 1)],
      ![-Real.sin (ξ 1), -(ξ 0 * Real.cos (ξ 1)), 0]]

theorem velFromAeroJac_def (ξ : Fin 3 → ℝ) : velFromAeroJac ξ =
    Matrix.of
      ![![Real.cos (ξ 2) * Real.cos (ξ 1), -(ξ 0 * Real.cos (ξ 2) * Real.sin (ξ 1)),
          -(ξ 0 * Real.sin (ξ 2) * Real.cos (ξ 1))],
        ![Real.sin (ξ 2) * Real.cos (ξ 1), -(ξ 0 * Real.sin (ξ 2) * Real.sin (ξ 1)),
          ξ 0 * Real.cos (ξ 2) * Real.cos (ξ 1)],
        ![-Real.sin (ξ 1), -(ξ 0 * Real.cos (ξ 1)), 0]] := by
  unfold velFromAeroJac; rfl

@[simp]
theorem velFromAeroJac_apply (ξ : Fin 3 → ℝ) (i j : Fin 3) : velFromAeroJac ξ i j =
    ![![Real.cos (ξ 2) * Real.cos (ξ 1), -(ξ 0 * Real.cos (ξ 2) * Real.sin (ξ 1)),
        -(ξ 0 * Real.sin (ξ 2) * Real.cos (ξ 1))],
      ![Real.sin (ξ 2) * Real.cos (ξ 1), -(ξ 0 * Real.sin (ξ 2) * Real.sin (ξ 1)),
        ξ 0 * Real.cos (ξ 2) * Real.cos (ξ 1)],
      ![-Real.sin (ξ 1), -(ξ 0 * Real.cos (ξ 1)), 0]] i j := by
  unfold velFromAeroJac; rfl

/-- Multiplying `velFromAeroJac ξ` by $\dot{\xi}$ reproduces `velDotFromAero`. -/
theorem velFromAeroJac_mulVec (ξ ξDot : Fin 3 → ℝ) :
    velFromAeroJac ξ *ᵥ ξDot = velDotFromAero ![ξ 0, ξ 1, ξ 2, ξDot 0, ξDot 1, ξDot 2] := by
  ext i
  fin_cases i <;>
    simp [velFromAeroJac_apply, velDotFromAero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

/-- Closed-form inverse velocity-rate map $f_{\dot{\xi}}(v_e) = J_{h_v}(f_\xi(v))^{-1}\dot{v}$
computed via the navigation-frame rotation $R_{NI}(\gamma, \chi)$. -/
def fXiDot (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ) : Fin 3 → ℝ :=
  let ξ := fXi ![ve 0, ve 1, ve 2] nPlus nMinus
  let w := navToInertialRot (ξ 1) (ξ 2) *ᵥ ![ve 3, ve 4, ve 5]
  ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))]

theorem fXiDot_def (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ) : fXiDot ve nPlus nMinus =
    let ξ := fXi ![ve 0, ve 1, ve 2] nPlus nMinus
    let w := navToInertialRot (ξ 1) (ξ 2) *ᵥ ![ve 3, ve 4, ve 5]
    ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))] := by
  unfold fXiDot; rfl

@[simp]
theorem fXiDot_apply (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ) (i : Fin 3) :
    fXiDot ve nPlus nMinus i =
      (let ξ := fXi ![ve 0, ve 1, ve 2] nPlus nMinus
      let w := navToInertialRot (ξ 1) (ξ 2) *ᵥ ![ve 3, ve 4, ve 5]
      ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))]) i := by
  unfold fXiDot; rfl

/-- Extended aerodynamic state reconstruction $f_{\xi_e}(v_e) = \mathtt{col}(f_\xi(v),
f_{\dot{\xi}}(v_e))$. -/
def fXie (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ) : Fin 6 → ℝ :=
  let ξ := fXi ![ve 0, ve 1, ve 2] nPlus nMinus
  let ξDot := fXiDot ve nPlus nMinus
  ![ξ 0, ξ 1, ξ 2, ξDot 0, ξDot 1, ξDot 2]

theorem fXie_def (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ) : fXie ve nPlus nMinus =
    let ξ := fXi ![ve 0, ve 1, ve 2] nPlus nMinus
    let ξDot := fXiDot ve nPlus nMinus
    ![ξ 0, ξ 1, ξ 2, ξDot 0, ξDot 1, ξDot 2] := by
  unfold fXie; rfl

@[simp]
theorem fXie_apply (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ) (i : Fin 6) : fXie ve nPlus nMinus i =
    (let ξ := fXi ![ve 0, ve 1, ve 2] nPlus nMinus
    let ξDot := fXiDot ve nPlus nMinus
    ![ξ 0, ξ 1, ξ 2, ξDot 0, ξDot 1, ξDot 2]) i := by
  unfold fXie; rfl

private lemma velFromAeroJac_mulVec_invFormula {ξ vDot : Fin 3 → ℝ} (hv : ξ 0 ≠ 0)
    (hcos : Real.cos (ξ 1) ≠ 0) :
    let w := navToInertialRot (ξ 1) (ξ 2) *ᵥ vDot
    velFromAeroJac ξ *ᵥ ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))] = vDot := by
  intro w
  have hnav : navToInertialRot (ξ 1) (ξ 2) *ᵥ
      (velFromAeroJac ξ *ᵥ ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))]) =
      navToInertialRot (ξ 1) (ξ 2) *ᵥ vDot := by
    rw [velFromAeroJac_mulVec, navToInertialRot_mulVec_velDotFromAero]
    ext i
    fin_cases i
    · rfl
    · dsimp [w]; field_simp [hv, hcos]
    · dsimp [w]; field_simp [hv]
  calc
    velFromAeroJac ξ *ᵥ ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))]
      = ((navToInertialRot (ξ 1) (ξ 2))ᵀ * navToInertialRot (ξ 1) (ξ 2)) *ᵥ
          (velFromAeroJac ξ *ᵥ ![w 0, -(w 2 / ξ 0), w 1 / (ξ 0 * Real.cos (ξ 1))]) := by
        rw [navToInertialRot_transpose_mul, Matrix.one_mulVec]
    _ = (navToInertialRot (ξ 1) (ξ 2))ᵀ *ᵥ (navToInertialRot (ξ 1) (ξ 2) *ᵥ vDot) := by
        rw [← Matrix.mulVec_mulVec, hnav]
    _ = vDot := by
        rw [Matrix.mulVec_mulVec, navToInertialRot_transpose_mul, Matrix.one_mulVec]

/-- Right-inverse property of `fXiDot`: whenever $\mathtt{v} \ne 0$ and $\cos\gamma \ne 0$,
$J_{h_v}(f_\xi(v)) f_{\dot{\xi}}(v_e) = \dot{v}$. -/
theorem velFromAeroJac_mulVec_fXiDot (ve : Fin 6 → ℝ) (nPlus nMinus : ℤ)
    (hv : (fXi ![ve 0, ve 1, ve 2] nPlus nMinus) 0 ≠ 0)
    (hcos : Real.cos ((fXi ![ve 0, ve 1, ve 2] nPlus nMinus) 1) ≠ 0) :
    velFromAeroJac (fXi ![ve 0, ve 1, ve 2] nPlus nMinus) *ᵥ fXiDot ve nPlus nMinus =
      ![ve 3, ve 4, ve 5] := by
  rw [fXiDot_def]
  exact velFromAeroJac_mulVec_invFormula hv hcos

/-- Left-inverse property of `fXi` on principal branches ($\mathtt{v} > 0$,
$\gamma \in (-\pi/2, \pi/2)$, $\chi \in (-\pi, \pi]$) with zero lap counters. -/
theorem fXi_velFromAero {vMag γ χ : ℝ} (hv : 0 < vMag)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hχ : χ ∈ Set.Ioc (-Real.pi) Real.pi) :
    fXi (velFromAero ![vMag, γ, χ]) 0 0 = ![vMag, γ, χ] := by
  have hdot : velFromAero ![vMag, γ, χ] ⬝ᵥ velFromAero ![vMag, γ, χ] = vMag ^ 2 := by
    simpa using velFromAero_dot_self ![vMag, γ, χ]
  have hsqrt : Real.sqrt (velFromAero ![vMag, γ, χ] ⬝ᵥ velFromAero ![vMag, γ, χ]) = vMag := by
    rw [hdot, Real.sqrt_sq hv.le]
  have hcosγ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo hγ
  ext i
  fin_cases i
  · simp only [fXi_apply, hsqrt]; rfl
  · simp only [fXi_apply, hsqrt, velFromAero_apply]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_div_cancel_left₀ _ hv.ne', Real.arcsin_neg, neg_neg,
      Real.arcsin_sin hγ.1.le hγ.2.le]
    rfl
  · simp only [fXi_apply, continuousCourse_apply, velFromAero_apply, Int.cast_zero, sub_self,
      mul_zero, add_zero]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hz : (⟨vMag * (Real.cos χ * Real.cos γ), vMag * (Real.sin χ * Real.cos γ)⟩ : ℂ) =
        ((vMag * Real.cos γ : ℝ) : ℂ) * ((Real.cos χ : ℂ) + (Real.sin χ : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
    rw [hz]
    simpa using Complex.arg_mul_cos_add_sin_mul_I (mul_pos hv hcosγ) hχ

/-- Left-inverse property of `fXiDot` on principal branches. -/
theorem fXiDot_velFromAero_velDotFromAero {vMag γ χ vDotMag γDot χDot : ℝ} (hv : 0 < vMag)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hχ : χ ∈ Set.Ioc (-Real.pi) Real.pi) :
    let v := velFromAero ![vMag, γ, χ]
    let vDot := velDotFromAero ![vMag, γ, χ, vDotMag, γDot, χDot]
    fXiDot ![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 0 0 = ![vDotMag, γDot, χDot] := by
  intro v vDot
  have hv_vec : ![![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 0,
      ![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 1,
      ![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 2] = v := by ext i; fin_cases i <;> rfl
  have hvDot_vec : ![![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 3,
      ![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 4,
      ![v 0, v 1, v 2, vDot 0, vDot 1, vDot 2] 5] = vDot := by ext i; fin_cases i <;> rfl
  have hw : navToInertialRot γ χ *ᵥ vDot =
      ![vDotMag, vMag * χDot * Real.cos γ, -(vMag * γDot)] :=
    navToInertialRot_mulVec_velDotFromAero vMag γ χ vDotMag γDot χDot
  have hcosγ : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  rw [fXiDot_def, hv_vec, hvDot_vec, fXi_velFromAero hv hγ hχ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw]
  ext i
  fin_cases i
  · rfl
  · simp; field_simp [hv.ne']
  · simp; field_simp [hv.ne', hcosγ]

/-- Motorbike speed bounds condition (Assumption 6): horizontal ground speed exceeds $\underline{v}$
and total speed is strictly below $\overline{v}$. -/
def SpeedBoundsCond (v : Fin 3 → ℝ) (vMin vMax : ℝ) : Prop :=
  vMin < Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ∧ Real.sqrt (v ⬝ᵥ v) < vMax

theorem speedBoundsCond_iff (v : Fin 3 → ℝ) (vMin vMax : ℝ) :
    SpeedBoundsCond v vMin vMax ↔
      vMin < Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ∧ Real.sqrt (v ⬝ᵥ v) < vMax := by
  unfold SpeedBoundsCond; exact Iff.rfl

private lemma speed_mul_cos_grade_eq (v : Fin 3 → ℝ) :
    Real.sqrt (v ⬝ᵥ v) * Real.cos (-Real.arcsin (v 2 / Real.sqrt (v ⬝ᵥ v))) =
      Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  have hdot : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hdot_nonneg : 0 ≤ v ⬝ᵥ v := by rw [hdot]; positivity
  rw [Real.cos_neg, Real.cos_arcsin]
  rcases eq_or_lt_of_le hdot_nonneg with h0 | hpos
  · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    simp [← h0, hv0, hv1]
  · rw [← Real.sqrt_mul hdot_nonneg]; congr 1
    rw [div_pow, Real.sq_sqrt hdot_nonneg]
    field_simp [hpos.ne']; linarith [hdot]

/-- Assumption 6 with $\underline{v} \ge 0$ guarantees strictly positive inertial speed magnitude
$\mathtt{v} = \sqrt{v^\top v} > 0$. -/
theorem speed_pos_of_speedBoundsCond {v : Fin 3 → ℝ} {vMin vMax : ℝ} (hvMin : 0 ≤ vMin)
    (hSpeed : SpeedBoundsCond v vMin vMax) :
    0 < Real.sqrt (v ⬝ᵥ v) := by
  have hhoriz : 0 < Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := lt_of_le_of_lt hvMin hSpeed.1
  have hle : v 0 ^ 2 + v 1 ^ 2 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three, sq]; nlinarith [sq_nonneg (v 2)]
  exact lt_of_lt_of_le hhoriz (Real.sqrt_le_sqrt hle)

/-- Assumption 6 implies $\mathtt{v}\cos\gamma = \sqrt{v_x^2 + v_y^2} > \underline{v}$, so the
Jacobian $J_{h_v}(\xi)$ is nonsingular whenever $\underline{v} \ge 0$. -/
theorem speed_mul_cos_grade_gt_of_speedBoundsCond {v : Fin 3 → ℝ} {vMin vMax : ℝ}
    (hSpeed : SpeedBoundsCond v vMin vMax) :
    vMin < Real.sqrt (v ⬝ᵥ v) * Real.cos (-Real.arcsin (v 2 / Real.sqrt (v ⬝ᵥ v))) := by
  rw [speed_mul_cos_grade_eq]; exact hSpeed.1

/-- Boundedness of the inverse velocity-rate map $f_{\dot{\xi}}(v_e)$ under `SpeedBoundsCond`
(Assumption 6): when horizontal speed exceeds $\underline{v} > 0$, each component of
$f_{\dot{\xi}}(v_e)$ is bounded by $\max(1, 1/\underline{v})\sqrt{3}\|\dot{v}\|_\infty$. -/
theorem abs_fXiDot_le_of_speedBoundsCond {ve : Fin 6 → ℝ} {vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hSpeed : SpeedBoundsCond ![ve 0, ve 1, ve 2] vMin vMax)
    (nPlus nMinus : ℤ) (i : Fin 3) :
    |fXiDot ve nPlus nMinus i| ≤ max 1 (1 / vMin) * Real.sqrt 3 * ‖![ve 3, ve 4, ve 5]‖ := by
  let v : Fin 3 → ℝ := ![ve 0, ve 1, ve 2]
  let vDot : Fin 3 → ℝ := ![ve 3, ve 4, ve 5]
  let ξ : Fin 3 → ℝ := fXi v nPlus nMinus
  let w : Fin 3 → ℝ := navToInertialRot (ξ 1) (ξ 2) *ᵥ vDot
  have hv_le : v 0 ^ 2 + v 1 ^ 2 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three, sq]; nlinarith [sq_nonneg (v 2)]
  have hξ0_gt : vMin < ξ 0 := lt_of_lt_of_le hSpeed.1 (Real.sqrt_le_sqrt hv_le)
  have hξ0_cos_gt : vMin < ξ 0 * Real.cos (ξ 1) :=
    speed_mul_cos_grade_gt_of_speedBoundsCond hSpeed
  have hw_dot : w ⬝ᵥ w = vDot ⬝ᵥ vDot := by
    dsimp [w]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      navToInertialRot_transpose_mul, Matrix.one_mulVec]
  have hvDot_le : vDot ⬝ᵥ vDot ≤ 3 * ‖vDot‖ ^ 2 := by
    have hj : ∀ j : Fin 3, vDot j ^ 2 ≤ ‖vDot‖ ^ 2 := fun j => by
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm vDot j) 2
    simp only [dotProduct, Fin.sum_univ_three, ← sq]; linarith [hj 0, hj 1, hj 2]
  have hw_bound : ∀ j : Fin 3, |w j| ≤ Real.sqrt 3 * ‖vDot‖ := fun j => by
    have hsq : w j ^ 2 ≤ w ⬝ᵥ w := by
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    calc |w j| = Real.sqrt (w j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (3 * ‖vDot‖ ^ 2) := Real.sqrt_le_sqrt (hsq.trans (hw_dot.symm ▸ hvDot_le))
      _ = Real.sqrt 3 * ‖vDot‖ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  have hdiv : ∀ {a d : ℝ}, |a| ≤ Real.sqrt 3 * ‖vDot‖ → vMin < d →
      |a / d| ≤ max 1 (1 / vMin) * Real.sqrt 3 * ‖vDot‖ := fun {a d} ha hd => by
    rw [abs_div, abs_of_pos (hvMin.trans hd)]
    calc |a| / d ≤ (Real.sqrt 3 * ‖vDot‖) / vMin :=
          div_le_div₀ (by positivity) ha hvMin hd.le
      _ = (1 / vMin) * (Real.sqrt 3 * ‖vDot‖) := by ring
      _ ≤ max 1 (1 / vMin) * (Real.sqrt 3 * ‖vDot‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max 1 (1 / vMin) * Real.sqrt 3 * ‖vDot‖ := by ring
  fin_cases i
  · rw [fXiDot_apply]; dsimp [ξ, w, v, vDot]
    calc |w 0| ≤ 1 * (Real.sqrt 3 * ‖vDot‖) := by simpa using hw_bound 0
      _ ≤ max 1 (1 / vMin) * (Real.sqrt 3 * ‖vDot‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max 1 (1 / vMin) * Real.sqrt 3 * ‖vDot‖ := by ring
  · rw [fXiDot_apply]; dsimp [ξ, w, v, vDot]; rw [abs_neg]
    exact hdiv (hw_bound 2) hξ0_gt
  · rw [fXiDot_apply]; dsimp [ξ, w, v, vDot]
    exact hdiv (hw_bound 1) hξ0_cos_gt

/-- Sup-norm bound on `fXiDot` under `SpeedBoundsCond` (Assumption 6). -/
theorem norm_fXiDot_le_of_speedBoundsCond {ve : Fin 6 → ℝ} {vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hSpeed : SpeedBoundsCond ![ve 0, ve 1, ve 2] vMin vMax)
    (nPlus nMinus : ℤ) :
    ‖fXiDot ve nPlus nMinus‖ ≤ max 1 (1 / vMin) * Real.sqrt 3 * ‖![ve 3, ve 4, ve 5]‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    simpa [Real.norm_eq_abs] using abs_fXiDot_le_of_speedBoundsCond hvMin hSpeed nPlus nMinus i

/-- Jacobian matrix $J_{\xi_e}(v_e) = \partial f_{\xi_e}(v_e) / \partial v_e \in
\mathbb{R}^{6 \times 6}$ of Section 4.1.3 on $\{v_e \mid v_x^2 + v_y^2 > 0\}$. -/
def fXieJac (ve : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let vx := ve 0; let vy := ve 1; let vz := ve 2
  let vDotX := ve 3; let vDotY := ve 4; let vDotZ := ve 5
  let rSq := vx ^ 2 + vy ^ 2
  let r := Real.sqrt rSq
  let vSq := vx ^ 2 + vy ^ 2 + vz ^ 2
  let vMag := Real.sqrt vSq
  let p := vx * vDotX + vy * vDotY
  let s := p + vz * vDotZ
  let n1 := vz * p - rSq * vDotZ
  let n2 := vx * vDotY - vy * vDotX
  Matrix.of
    ![![vx / vMag, vy / vMag, vz / vMag, 0, 0, 0],
      ![vx * vz / (r * vSq), vy * vz / (r * vSq), -r / vSq, 0, 0, 0],
      ![-vy / rSq, vx / rSq, 0, 0, 0, 0],
      ![(vDotX * vSq - vx * s) / (vMag * vSq), (vDotY * vSq - vy * s) / (vMag * vSq),
        (vDotZ * vSq - vz * s) / (vMag * vSq), vx / vMag, vy / vMag, vz / vMag],
      ![((vz * vDotX - 2 * vx * vDotZ) * (rSq * vSq) - n1 * vx * (vSq + 2 * rSq)) /
          (r * rSq * vSq ^ 2),
        ((vz * vDotY - 2 * vy * vDotZ) * (rSq * vSq) - n1 * vy * (vSq + 2 * rSq)) /
          (r * rSq * vSq ^ 2),
        (p * vSq - 2 * vz * n1) / (r * vSq ^ 2),
        vx * vz / (r * vSq), vy * vz / (r * vSq), -r / vSq],
      ![(vDotY * rSq - 2 * vx * n2) / rSq ^ 2,
        (-vDotX * rSq - 2 * vy * n2) / rSq ^ 2, 0,
        -vy / rSq, vx / rSq, 0]]

theorem fXieJac_def (ve : Fin 6 → ℝ) : fXieJac ve =
    let vx := ve 0; let vy := ve 1; let vz := ve 2
    let vDotX := ve 3; let vDotY := ve 4; let vDotZ := ve 5
    let rSq := vx ^ 2 + vy ^ 2
    let r := Real.sqrt rSq
    let vSq := vx ^ 2 + vy ^ 2 + vz ^ 2
    let vMag := Real.sqrt vSq
    let p := vx * vDotX + vy * vDotY
    let s := p + vz * vDotZ
    let n1 := vz * p - rSq * vDotZ
    let n2 := vx * vDotY - vy * vDotX
    Matrix.of
      ![![vx / vMag, vy / vMag, vz / vMag, 0, 0, 0],
        ![vx * vz / (r * vSq), vy * vz / (r * vSq), -r / vSq, 0, 0, 0],
        ![-vy / rSq, vx / rSq, 0, 0, 0, 0],
        ![(vDotX * vSq - vx * s) / (vMag * vSq), (vDotY * vSq - vy * s) / (vMag * vSq),
          (vDotZ * vSq - vz * s) / (vMag * vSq), vx / vMag, vy / vMag, vz / vMag],
        ![((vz * vDotX - 2 * vx * vDotZ) * (rSq * vSq) - n1 * vx * (vSq + 2 * rSq)) /
            (r * rSq * vSq ^ 2),
          ((vz * vDotY - 2 * vy * vDotZ) * (rSq * vSq) - n1 * vy * (vSq + 2 * rSq)) /
            (r * rSq * vSq ^ 2),
          (p * vSq - 2 * vz * n1) / (r * vSq ^ 2),
          vx * vz / (r * vSq), vy * vz / (r * vSq), -r / vSq],
        ![(vDotY * rSq - 2 * vx * n2) / rSq ^ 2,
          (-vDotX * rSq - 2 * vy * n2) / rSq ^ 2, 0,
          -vy / rSq, vx / rSq, 0]] := by
  unfold fXieJac; rfl

@[simp]
theorem fXieJac_apply (ve : Fin 6 → ℝ) (i j : Fin 6) : fXieJac ve i j =
    (let vx := ve 0; let vy := ve 1; let vz := ve 2
    let vDotX := ve 3; let vDotY := ve 4; let vDotZ := ve 5
    let rSq := vx ^ 2 + vy ^ 2
    let r := Real.sqrt rSq
    let vSq := vx ^ 2 + vy ^ 2 + vz ^ 2
    let vMag := Real.sqrt vSq
    let p := vx * vDotX + vy * vDotY
    let s := p + vz * vDotZ
    let n1 := vz * p - rSq * vDotZ
    let n2 := vx * vDotY - vy * vDotX
    ![![vx / vMag, vy / vMag, vz / vMag, 0, 0, 0],
      ![vx * vz / (r * vSq), vy * vz / (r * vSq), -r / vSq, 0, 0, 0],
      ![-vy / rSq, vx / rSq, 0, 0, 0, 0],
      ![(vDotX * vSq - vx * s) / (vMag * vSq), (vDotY * vSq - vy * s) / (vMag * vSq),
        (vDotZ * vSq - vz * s) / (vMag * vSq), vx / vMag, vy / vMag, vz / vMag],
      ![((vz * vDotX - 2 * vx * vDotZ) * (rSq * vSq) - n1 * vx * (vSq + 2 * rSq)) /
          (r * rSq * vSq ^ 2),
        ((vz * vDotY - 2 * vy * vDotZ) * (rSq * vSq) - n1 * vy * (vSq + 2 * rSq)) /
          (r * rSq * vSq ^ 2),
        (p * vSq - 2 * vz * n1) / (r * vSq ^ 2),
        vx * vz / (r * vSq), vy * vz / (r * vSq), -r / vSq],
      ![(vDotY * rSq - 2 * vx * n2) / rSq ^ 2,
        (-vDotX * rSq - 2 * vy * n2) / rSq ^ 2, 0,
        -vy / rSq, vx / rSq, 0]]) i j := by
  unfold fXieJac; rfl

private lemma fXie_eq_cartesian {z : Fin 6 → ℝ} (hr : 0 < z 0 ^ 2 + z 1 ^ 2)
    (nPlus nMinus : ℤ) :
    let r := Real.sqrt (z 0 ^ 2 + z 1 ^ 2)
    let vSq := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
    let vMag := Real.sqrt vSq
    let p := z 0 * z 3 + z 1 * z 4
    fXie z nPlus nMinus =
      ![vMag, -Real.arcsin (z 2 / vMag),
        (Complex.log ⟨z 0, z 1⟩).im + 2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ)),
        (p + z 2 * z 5) / vMag,
        (z 2 * p - (z 0 ^ 2 + z 1 ^ 2) * z 5) / (r * vSq),
        (z 0 * z 4 - z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2)] := by
  intro r vSq vMag p
  let v : Fin 3 → ℝ := ![z 0, z 1, z 2]
  have hv_dot : v ⬝ᵥ v = vSq := by
    simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [vSq]; ring
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr
  have hvSq_pos : 0 < vSq := by dsimp [vSq]; linarith [sq_nonneg (z 2)]
  have hvMag_pos : 0 < vMag := Real.sqrt_pos.mpr hvSq_pos
  let ξ := fXi v nPlus nMinus
  have hξ0 : ξ 0 = vMag := by simp [ξ, fXi_apply, hv_dot, vMag]
  have hξ1_sin : Real.sin (ξ 1) = -(z 2 / vMag) := by
    have hle : |z 2 / vMag| ≤ 1 := by
      rw [abs_div, abs_of_pos hvMag_pos, div_le_one hvMag_pos]
      calc |z 2| = Real.sqrt (z 2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt vSq := Real.sqrt_le_sqrt (by dsimp [vSq]; linarith)
    simp only [ξ, fXi_apply, hv_dot, Matrix.cons_val_one, Matrix.cons_val_zero]
    change Real.sin (-Real.arcsin (z 2 / vMag)) = -(z 2 / vMag)
    rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp hle).1 (abs_le.mp hle).2]
  have hξ1_cos : Real.cos (ξ 1) = r / vMag := by
    have hspec : Real.sqrt (v ⬝ᵥ v) *
        Real.cos (-Real.arcsin (v 2 / Real.sqrt (v ⬝ᵥ v))) =
        Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := speed_mul_cos_grade_eq v
    have hcos_eq : vMag * Real.cos (ξ 1) = r := by
      simpa [ξ, v, r, vMag, hv_dot] using hspec
    exact eq_div_of_mul_eq hvMag_pos.ne' (by linarith [hcos_eq])
  let w0 : ℂ := ⟨z 0, z 1⟩
  have hw0_ne : w0 ≠ 0 := fun h0 => by
    have hz0 : z 0 = 0 := congrArg Complex.re h0
    have hz1 : z 1 = 0 := congrArg Complex.im h0
    nlinarith [hz0, hz1, hr]
  have hw0_norm : ‖w0‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [w0, r, sq]
  have harg_cs := Complex.norm_mul_cos_add_sin_mul_I w0
  have hw0_re : z 0 = r * Real.cos (Complex.arg w0) := by
    have hr_c := congrArg Complex.re harg_cs
    simp only [w0, hw0_norm, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im] at hr_c
    nlinarith
  have hw0_im : z 1 = r * Real.sin (Complex.arg w0) := by
    have hi_c := congrArg Complex.im harg_cs
    simp only [w0, hw0_norm, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.add_re, Complex.I_re,
      Complex.I_im] at hi_c
    nlinarith
  have hξ2_eq : ξ 2 = Complex.arg w0 + ((nPlus - nMinus : ℤ) : ℝ) * (2 * Real.pi) := by
    simp [ξ, fXi_apply, continuousCourse_apply, v, w0]; ring
  have hξ2_cos : Real.cos (ξ 2) = z 0 / r := by
    rw [hξ2_eq, Real.cos_add_int_mul_two_pi, hw0_re]
    field_simp [hr_pos.ne']
  have hξ2_sin : Real.sin (ξ 2) = z 1 / r := by
    rw [hξ2_eq, Real.sin_add_int_mul_two_pi, hw0_im]
    field_simp [hr_pos.ne']
  have hr2 : r ^ 2 = z 0 ^ 2 + z 1 ^ 2 := Real.sq_sqrt hr.le
  have hv2 : vMag ^ 2 = vSq := Real.sq_sqrt hvSq_pos.le
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, fXie_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      fXi_apply, Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons,
      Matrix.dotProduct_of_isEmpty, add_zero, Matrix.cons_val, continuousCourse_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, fXiDot_apply, Real.cos_neg]
    rw [show z 0 * z 0 + (z 1 * z 1 + z 2 * z 2) = vSq by dsimp [vSq]; ring]
  · simp only [Fin.mk_one, Fin.isValue, fXie_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      fXi_apply, Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons,
      Matrix.dotProduct_of_isEmpty, add_zero, Matrix.cons_val, continuousCourse_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, fXiDot_apply, Real.cos_neg, neg_inj]
    rw [show z 0 * z 0 + (z 1 * z 1 + z 2 * z 2) = vSq by dsimp [vSq]; ring]
  · simp [fXie_apply, fXi_apply, continuousCourse_apply, Complex.log_im]
  · simp only [fXie_apply, fXiDot_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change (navToInertialRot (ξ 1) (ξ 2) *ᵥ ![z 3, z 4, z 5]) 0 = (p + z 2 * z 5) / vMag
    simp only [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_three, rotY_apply, rotZ_apply, hξ1_cos, hξ1_sin, hξ2_cos, hξ2_sin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [p]
    field_simp [hr_pos.ne', hvMag_pos.ne']
    ring
  · simp only [fXie_apply, fXiDot_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change -((navToInertialRot (ξ 1) (ξ 2) *ᵥ ![z 3, z 4, z 5]) 2 / ξ 0) =
      (z 2 * p - (z 0 ^ 2 + z 1 ^ 2) * z 5) / (r * vSq)
    simp only [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_three, rotY_apply, rotZ_apply, hξ0, hξ1_cos, hξ1_sin, hξ2_cos, hξ2_sin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [p]
    rw [← hr2, ← hv2]
    field_simp [hr_pos.ne', hvMag_pos.ne']
    ring
  · simp only [fXie_apply, fXiDot_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change (navToInertialRot (ξ 1) (ξ 2) *ᵥ ![z 3, z 4, z 5]) 1 / (ξ 0 * Real.cos (ξ 1)) =
      (z 0 * z 4 - z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2)
    simp only [navToInertialRot_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_three, rotY_apply, rotZ_apply, hξ0, hξ1_cos, hξ2_cos, hξ2_sin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hr2]
    field_simp [hr_pos.ne', hvMag_pos.ne']
    ring

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  refine ((hf.mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
  ext dx
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  field_simp [hg0]; ring

/-- Exact Fréchet differentiability of the inverse velocity-kinematics map $f_{\xi_e}(v_e)$ on
the slit domain $\{\langle v_x, v_y \rangle \in \mathbb{C} \setminus (-\infty, 0]\}$, with
derivative equal to `fXieJac ve`. -/
theorem hasFDerivAt_fXie {ve : Fin 6 → ℝ} (hslit : (⟨ve 0, ve 1⟩ : ℂ) ∈ Complex.slitPlane)
    (nPlus nMinus : ℤ) :
    HasFDerivAt (fun z => fXie z nPlus nMinus)
      (Matrix.toLin' (fXieJac ve)).toContinuousLinearMap ve := by
  let pr : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := fun k => ContinuousLinearMap.proj k
  have hp : ∀ k : Fin 6, HasFDerivAt (fun z : Fin 6 → ℝ => z k) (pr k) ve :=
    fun k => (pr k).hasFDerivAt
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  have hp3 := hp 3; have hp4 := hp 4; have hp5 := hp 5
  have hrSq_pos : 0 < ve 0 ^ 2 + ve 1 ^ 2 := by
    have hns := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hslit)
    simpa [Complex.normSq_apply, sq] using hns
  have hvSq_pos : 0 < ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2 := by
    linarith [sq_nonneg (ve 2)]
  have hr_pos : 0 < Real.sqrt (ve 0 ^ 2 + ve 1 ^ 2) := Real.sqrt_pos.mpr hrSq_pos
  have hvMag_pos : 0 < Real.sqrt (ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2) := Real.sqrt_pos.mpr hvSq_pos
  let rSq := ve 0 ^ 2 + ve 1 ^ 2
  let r := Real.sqrt rSq
  let vSq := ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2
  let vMag := Real.sqrt vSq
  have hrSq_d : HasFDerivAt (fun z : Fin 6 → ℝ => z 0 ^ 2 + z 1 ^ 2)
      ((2 * ve 0) • pr 0 + (2 * ve 1) • pr 1) ve := by
    refine ((hp0.mul hp0).add (hp1.mul hp1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [sq]) |>.congr_fderiv ?_
    ext dx; simp [pr]; ring
  have hr_d : HasFDerivAt (fun z : Fin 6 → ℝ => Real.sqrt (z 0 ^ 2 + z 1 ^ 2))
      ((1 / (2 * r)) • ((2 * ve 0) • pr 0 + (2 * ve 1) • pr 1)) ve :=
    (Real.hasDerivAt_sqrt hrSq_pos.ne').comp_hasFDerivAt ve hrSq_d
  have hvSq_d : HasFDerivAt (fun z : Fin 6 → ℝ => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)
      ((2 * ve 0) • pr 0 + (2 * ve 1) • pr 1 + (2 * ve 2) • pr 2) ve := by
    refine (((hp0.mul hp0).add (hp1.mul hp1)).add (hp2.mul hp2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [sq]) |>.congr_fderiv ?_
    ext dx; simp [pr]; ring
  have hvMag_d : HasFDerivAt (fun z : Fin 6 → ℝ => Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2))
      ((1 / (2 * vMag)) • ((2 * ve 0) • pr 0 + (2 * ve 1) • pr 1 + (2 * ve 2) • pr 2)) ve :=
    (Real.hasDerivAt_sqrt hvSq_pos.ne').comp_hasFDerivAt ve hvSq_d
  have hq_lt1 : (ve 2 / vMag) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hvSq_pos.le, div_lt_one hvSq_pos]
    linarith [hrSq_pos]
  have hq_ne1 : ve 2 / vMag ≠ 1 := fun h => by rw [h] at hq_lt1; norm_num at hq_lt1
  have hq_neg1 : ve 2 / vMag ≠ -1 := fun h => by rw [h] at hq_lt1; norm_num at hq_lt1
  have h1_sub_sq : Real.sqrt (1 - (ve 2 / vMag) ^ 2) = r / vMag := by
    have hpos_frac : 0 ≤ r / vMag := (div_pos hr_pos hvMag_pos).le
    rw [← Real.sqrt_sq hpos_frac]
    congr 1
    rw [div_pow, div_pow, Real.sq_sqrt hrSq_pos.le, Real.sq_sqrt hvSq_pos.le]
    field_simp [hvSq_pos.ne']; ring
  have hrow1 : HasFDerivAt
      (fun z : Fin 6 → ℝ => -Real.arcsin (z 2 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)))
      (-(1 / (r / vMag)) •
        ((vMag ^ 2)⁻¹ • (vMag • pr 2 - ve 2 •
          ((1 / (2 * vMag)) •
            ((2 * ve 0) • pr 0 + (2 * ve 1) • pr 1 + (2 * ve 2) • pr 2))))) ve := by
    have hdiv := hasFDerivAt_div_real hp2 hvMag_d hvMag_pos.ne'
    have harcsin := ((Real.hasStrictDerivAt_arcsin hq_neg1 hq_ne1).hasDerivAt.comp_hasFDerivAt
      ve hdiv).neg
    rw [h1_sub_sq] at harcsin
    refine harcsin.congr_fderiv ?_
    ext dx
    simp only [neg_apply, smul_apply, sub_apply, add_apply, smul_eq_mul, pr,
      ContinuousLinearMap.proj_apply]
    dsimp [r, rSq, vMag, vSq]
    ring
  have hz_cplx : HasFDerivAt (fun z : Fin 6 → ℝ => (⟨z 0, z 1⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (pr 0 |>.prod (pr 1))) ve := by
    refine (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp ve
      (hp0.prodMk hp1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    apply Complex.ext <;> simp
  have hrow2 :=
    (Complex.imCLM.hasFDerivAt.comp ve
      ((Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp ve hz_cplx)).add_const
      (2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ)))
  have hp_d : HasFDerivAt (fun z : Fin 6 → ℝ => z 0 * z 3 + z 1 * z 4)
      ((ve 0 • pr 3 + ve 3 • pr 0) + (ve 1 • pr 4 + ve 4 • pr 1)) ve :=
    (hp0.mul hp3).add (hp1.mul hp4)
  have hs_d : HasFDerivAt (fun z : Fin 6 → ℝ => z 0 * z 3 + z 1 * z 4 + z 2 * z 5)
      (((ve 0 • pr 3 + ve 3 • pr 0) + (ve 1 • pr 4 + ve 4 • pr 1)) +
        (ve 2 • pr 5 + ve 5 • pr 2)) ve :=
    hp_d.add (hp2.mul hp5)
  have hrow3 := hasFDerivAt_div_real hs_d hvMag_d hvMag_pos.ne'
  have hden4_ne : r * vSq ≠ 0 := (mul_pos hr_pos hvSq_pos).ne'
  have hrow4 :=
    hasFDerivAt_div_real ((hp2.mul hp_d).sub (hrSq_d.mul hp5)) (hr_d.mul hvSq_d) hden4_ne
  have hrow5 := hasFDerivAt_div_real ((hp0.mul hp4).sub (hp1.mul hp3)) hrSq_d hrSq_pos.ne'
  let rows : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := fun i =>
    ∑ j : Fin 6, fXieJac ve i j • pr j
  have hcart_pi : HasFDerivAt
      (fun z : Fin 6 → ℝ =>
        ![Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2),
          -Real.arcsin (z 2 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)),
          (Complex.log ⟨z 0, z 1⟩).im + 2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ)),
          (z 0 * z 3 + z 1 * z 4 + z 2 * z 5) / Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2),
          (z 2 * (z 0 * z 3 + z 1 * z 4) - (z 0 ^ 2 + z 1 ^ 2) * z 5) /
            (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)),
          (z 0 * z 4 - z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2)])
      (ContinuousLinearMap.pi rows) ve := by
    have hr2_raw : Real.sqrt (ve 0 ^ 2 + ve 1 ^ 2) ^ 2 = ve 0 ^ 2 + ve 1 ^ 2 :=
      Real.sq_sqrt hrSq_pos.le
    have hv2_raw : Real.sqrt (ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2) ^ 2 =
        ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2 := Real.sq_sqrt hvSq_pos.le
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine hvMag_d.congr_fderiv ?_
      ext dx
      simp [rows, pr, fXieJac_apply, Fin.sum_univ_six]; dsimp [vMag, vSq]
      field_simp [hvMag_pos.ne']
    · refine hrow1.congr_fderiv ?_
      ext dx
      simp [rows, pr, fXieJac_apply, Fin.sum_univ_six]; dsimp [r, rSq, vMag, vSq]
      field_simp [hr_pos.ne', hvMag_pos.ne', hvSq_pos.ne']
      rw [hr2_raw, hv2_raw]; ring
    · refine hrow2.congr_fderiv ?_
      ext dx
      dsimp only
      have hrhs2 : rows 2 dx = (-ve 1 / rSq) * dx 0 + (ve 0 / rSq) * dx 1 := by
        simp [rows, pr, fXieJac_apply, Fin.sum_univ_six, rSq]
      change _ = rows 2 dx
      rw [hrhs2]
      simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_apply,
        one_apply_eq_self, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
        Complex.equivRealProdCLM_symm_apply, ContinuousLinearMap.prod_apply, pr,
        ContinuousLinearMap.proj_apply, Complex.inv_def, Complex.normSq_apply,
        Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add]
      dsimp [rSq]
      field_simp [hrSq_pos.ne']; ring
    · refine hrow3.congr_fderiv ?_
      ext dx
      simp [rows, pr, fXieJac_apply, Fin.sum_univ_six]; dsimp [vMag, vSq]
      field_simp [hvMag_pos.ne', hvSq_pos.ne']
      rw [hv2_raw]; ring
    · refine hrow4.congr_fderiv ?_
      ext dx
      simp [rows, pr, fXieJac_apply, Fin.sum_univ_six]; dsimp [r, rSq, vSq]
      field_simp [hr_pos.ne', hrSq_pos.ne', hvSq_pos.ne']
      rw [hr2_raw]; ring
    · refine hrow5.congr_fderiv ?_
      ext dx
      simp [rows, pr, fXieJac_apply, Fin.sum_univ_six]
      field_simp [hrSq_pos.ne']; ring
  have hopen : IsOpen {z : Fin 6 → ℝ | (⟨z 0, z 1⟩ : ℂ) ∈ Complex.slitPlane} := by
    have hz_eq : (fun z : Fin 6 → ℝ => (⟨z 0, z 1⟩ : ℂ)) =
        fun z => Complex.equivRealProdCLM.symm (z 0, z 1) :=
      funext fun z => Complex.ext (by simp) (by simp)
    rw [show {z : Fin 6 → ℝ | (⟨z 0, z 1⟩ : ℂ) ∈ Complex.slitPlane} =
        (fun z => (⟨z 0, z 1⟩ : ℂ)) ⁻¹' Complex.slitPlane from rfl, hz_eq]
    exact Complex.isOpen_slitPlane.preimage
      (Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_apply 0).prodMk (continuous_apply 1)))
  have hev : ∀ᶠ z in 𝓝 ve,
      fXie z nPlus nMinus =
        ![Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2),
          -Real.arcsin (z 2 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)),
          (Complex.log ⟨z 0, z 1⟩).im + 2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ)),
          (z 0 * z 3 + z 1 * z 4 + z 2 * z 5) / Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2),
          (z 2 * (z 0 * z 3 + z 1 * z 4) - (z 0 ^ 2 + z 1 ^ 2) * z 5) /
            (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)),
          (z 0 * z 4 - z 1 * z 3) / (z 0 ^ 2 + z 1 ^ 2)] := by
    filter_upwards [hopen.mem_nhds hslit] with z hz
    have hz_pos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
      have hns := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hz)
      simpa [Complex.normSq_apply, sq] using hns
    exact fXie_eq_cartesian hz_pos nPlus nMinus
  refine (hcart_pi.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext dx i
  simp [rows, pr, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, mul_comm]

private lemma abs_fXieJac_row1_xy {a b r vSq vMag M : ℝ} (hr : 0 < r) (hv : 0 < vMag)
    (hv2 : vMag ^ 2 = vSq) (ha : |a| ≤ r) (hb : |b| ≤ vMag) (hinv : 1 / vMag ≤ M) :
    |a * b / (r * vSq)| ≤ M := by
  have hvSq : 0 < vSq := hv2 ▸ sq_pos_of_pos hv
  have hle : |a * b / (r * vSq)| ≤ 1 / vMag := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hr hvSq), ← hv2]
    calc |a| * |b| / (r * vMag ^ 2) ≤ r * vMag / (r * vMag ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) hr.le) (by positivity)
      _ = 1 / vMag := by field_simp [hr.ne', hv.ne']
  exact hle.trans hinv

private lemma abs_fXieJac_row3_entry {va vd s vMag vSq nd M : ℝ}
    (hv : 0 < vMag) (hv2 : vMag ^ 2 = vSq) (hva : |va| ≤ vMag) (hvd : |vd| ≤ nd)
    (hs : |s| ≤ 3 * vMag * nd) (hinv : 1 / vMag ≤ M) :
    |(vd * vSq - va * s) / (vMag * vSq)| ≤ 4 * M * nd := by
  have hvSq : 0 < vSq := hv2 ▸ sq_pos_of_pos hv
  have hnd : 0 ≤ nd := (abs_nonneg vd).trans hvd
  rw [abs_div, abs_of_pos (mul_pos hv hvSq)]
  have hnum : |vd * vSq - va * s| ≤ 4 * vSq * nd := by
    calc |vd * vSq - va * s|
        ≤ |vd * vSq| + |va * s| := abs_sub _ _
      _ = |vd| * vSq + |va| * |s| := by simp only [abs_mul, abs_of_pos hvSq]
      _ ≤ nd * vSq + vMag * (3 * vMag * nd) :=
          add_le_add (mul_le_mul_of_nonneg_right hvd hvSq.le)
            (mul_le_mul hva hs (abs_nonneg _) hv.le)
      _ = 4 * vSq * nd := by rw [← hv2]; ring
  calc |vd * vSq - va * s| / (vMag * vSq)
      ≤ 4 * vSq * nd / (vMag * vSq) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 4 * (1 / vMag) * nd := by field_simp [hv.ne', hvSq.ne']
    _ ≤ 4 * M * nd :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) hnd

private lemma abs_fXieJac_row4_xy {va vd vz vDotZ n1 r rSq vMag vSq nd M : ℝ}
    (hr : 0 < r) (hv : 0 < vMag) (hr2 : r ^ 2 = rSq) (hv2 : vMag ^ 2 = vSq)
    (hrv : r ≤ vMag) (hva_r : |va| ≤ r) (_hva_v : |va| ≤ vMag) (hvz : |vz| ≤ vMag)
    (hvd : |vd| ≤ nd) (hvdz : |vDotZ| ≤ nd) (hn1 : |n1| ≤ 3 * r * vMag * nd)
    (hinv_rv : 1 / (r * vMag) ≤ M ^ 2) :
    |((vz * vd - 2 * va * vDotZ) * (rSq * vSq) - n1 * va * (vSq + 2 * rSq)) /
      (r * rSq * vSq ^ 2)| ≤ 12 * M ^ 2 * nd := by
  have hrSq : 0 < rSq := hr2 ▸ sq_pos_of_pos hr
  have hvSq : 0 < vSq := hv2 ▸ sq_pos_of_pos hv
  have hvSq_ge : rSq ≤ vSq := by rw [← hr2, ← hv2]; exact sq_le_sq' (by linarith [hr.le]) hrv
  have hnd : 0 ≤ nd := (abs_nonneg vd).trans hvd
  have hden : 0 < r * rSq * vSq ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden]
  have ha1 : |vz * vd - 2 * va * vDotZ| ≤ 3 * vMag * nd := by
    calc |vz * vd - 2 * va * vDotZ|
        ≤ |vz * vd| + |2 * va * vDotZ| := abs_sub _ _
      _ = |vz| * |vd| + 2 * |va| * |vDotZ| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ vMag * nd + 2 * vMag * nd :=
          add_le_add (mul_le_mul hvz hvd (abs_nonneg _) hv.le)
            (mul_le_mul (by linarith) hvdz (abs_nonneg _) (by positivity))
      _ = 3 * vMag * nd := by ring
  have hvs : |vSq + 2 * rSq| ≤ 3 * vSq := by rw [abs_of_pos (by positivity)]; linarith [hvSq_ge]
  have ht2 : |n1| * |va| * |vSq + 2 * rSq| ≤ 9 * rSq * vMag * vSq * nd := by
    calc |n1| * |va| * |vSq + 2 * rSq|
        ≤ (3 * r * vMag * nd) * r * (3 * vSq) :=
          mul_le_mul (mul_le_mul hn1 hva_r (abs_nonneg _) (by positivity)) hvs
            (abs_nonneg _) (by positivity)
      _ = 9 * rSq * vMag * vSq * nd := by rw [← hr2]; ring
  have hnum : |((vz * vd - 2 * va * vDotZ) * (rSq * vSq) - n1 * va * (vSq + 2 * rSq))| ≤
      12 * rSq * vMag * vSq * nd := by
    calc _ ≤ |(vz * vd - 2 * va * vDotZ) * (rSq * vSq)| + |n1 * va * (vSq + 2 * rSq)| :=
          abs_sub _ _
      _ = |vz * vd - 2 * va * vDotZ| * (rSq * vSq) + |n1| * |va| * |vSq + 2 * rSq| := by
          simp only [abs_mul, abs_of_pos (mul_pos hrSq hvSq)]
      _ ≤ 3 * vMag * nd * (rSq * vSq) + 9 * rSq * vMag * vSq * nd :=
          add_le_add (mul_le_mul_of_nonneg_right ha1 (by positivity)) ht2
      _ = 12 * rSq * vMag * vSq * nd := by ring
  calc _ ≤ 12 * rSq * vMag * vSq * nd / (r * rSq * vSq ^ 2) :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = 12 * (1 / (r * vMag)) * nd := by rw [← hv2]; field_simp [hr.ne', hrSq.ne', hv.ne', hvSq.ne']
    _ ≤ 12 * M ^ 2 * nd :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_rv (by norm_num)) hnd

private lemma abs_fXieJac_row5_xy {va vd n2 r rSq nd M : ℝ}
    (hr : 0 < r) (hr2 : r ^ 2 = rSq) (hva : |va| ≤ r) (hvd : |vd| ≤ nd)
    (hn2 : |n2| ≤ 2 * r * nd) (hinv_r_sq : 1 / rSq ≤ M ^ 2) :
    |(vd * rSq - 2 * va * n2) / rSq ^ 2| ≤ 5 * M ^ 2 * nd := by
  have hrSq : 0 < rSq := hr2 ▸ sq_pos_of_pos hr
  have hnd : 0 ≤ nd := (abs_nonneg vd).trans hvd
  rw [abs_div, abs_of_pos (sq_pos_of_pos hrSq)]
  have hnum : |vd * rSq - 2 * va * n2| ≤ 5 * rSq * nd := by
    calc |vd * rSq - 2 * va * n2|
        ≤ |vd * rSq| + |2 * va * n2| := abs_sub _ _
      _ = |vd| * rSq + 2 * |va| * |n2| := by
          simp only [abs_mul, abs_of_pos hrSq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ nd * rSq + 2 * r * (2 * r * nd) :=
          add_le_add (mul_le_mul_of_nonneg_right hvd hrSq.le)
            (mul_le_mul (by linarith) hn2 (abs_nonneg _) (by positivity))
      _ = 5 * rSq * nd := by rw [← hr2]; ring
  calc |vd * rSq - 2 * va * n2| / rSq ^ 2
      ≤ 5 * rSq * nd / rSq ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 5 * (1 / rSq) * nd := by field_simp [hrSq.ne']
    _ ≤ 5 * M ^ 2 * nd :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_r_sq (by norm_num)) hnd

private lemma abs_fXieJac_row4_z {p n1 vz r rSq vMag vSq nd M : ℝ}
    (hr : 0 < r) (hv : 0 < vMag) (hr2 : r ^ 2 = rSq) (hv2 : vMag ^ 2 = vSq)
    (hvz : |vz| ≤ vMag) (hp : |p| ≤ 2 * r * nd) (hn1 : |n1| ≤ 3 * r * vMag * nd)
    (hinv_vSq : 1 / vSq ≤ M ^ 2) (hM2 : 1 ≤ M ^ 2) :
    |(p * vSq - 2 * vz * n1) / (r * vSq ^ 2)| ≤ M ^ 2 * (1 + 12 * nd) := by
  have hrSq : 0 < rSq := hr2 ▸ sq_pos_of_pos hr
  have hvSq : 0 < vSq := hv2 ▸ sq_pos_of_pos hv
  have hnd : 0 ≤ nd := nonneg_of_mul_nonneg_right ((abs_nonneg p).trans hp) (by positivity)
  have hden : 0 < r * vSq ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden]
  have hnum : |p * vSq - 2 * vz * n1| ≤ 8 * r * vSq * nd := by
    calc |p * vSq - 2 * vz * n1|
        ≤ |p * vSq| + |2 * vz * n1| := abs_sub _ _
      _ = |p| * vSq + 2 * |vz| * |n1| := by
          simp only [abs_mul, abs_of_pos hvSq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 * r * nd) * vSq + 2 * vMag * (3 * r * vMag * nd) := add_le_add
          (mul_le_mul_of_nonneg_right hp hvSq.le)
          (mul_le_mul (by linarith) hn1 (abs_nonneg _) (by positivity))
      _ = 8 * r * vSq * nd := by rw [← hv2]; ring
  calc |p * vSq - 2 * vz * n1| / (r * vSq ^ 2)
      ≤ 8 * r * vSq * nd / (r * vSq ^ 2) := div_le_div_of_nonneg_right hnum hden.le
    _ = 8 * (1 / vSq) * nd := by field_simp [hr.ne', hvSq.ne']
    _ ≤ 8 * M ^ 2 * nd :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_vSq (by norm_num)) hnd
    _ ≤ M ^ 2 * (1 + 12 * nd) := by nlinarith [hM2]

private lemma fin6_cases {P : Fin 6 → Prop} (h0 : P 0) (h1 : P (Fin.succ 0))
    (h2 : P (Fin.succ (Fin.succ 0))) (h3 : P (Fin.succ (Fin.succ (Fin.succ 0))))
    (h4 : P (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))
    (h5 : P (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) (i : Fin 6) : P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4
    (Fin.cases h5 (fun k => Fin.elim0 k)))))) i

private lemma fXieJac_entry_cases (ve : Fin 6 → ℝ) (i j : Fin 6)
    {rSq r vSq vMag : ℝ} (hrSq : rSq = ve 0 ^ 2 + ve 1 ^ 2) (hr : r = Real.sqrt rSq)
    (hvSq : vSq = ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2) (hvMag : vMag = Real.sqrt vSq) :
    let p := ve 0 * ve 3 + ve 1 * ve 4
    let s := p + ve 2 * ve 5
    let n1 := ve 2 * p - rSq * ve 5
    let n2 := ve 0 * ve 4 - ve 1 * ve 3
    fXieJac ve i j =
      ![![ve 0 / vMag, ve 1 / vMag, ve 2 / vMag, 0, 0, 0],
        ![ve 0 * ve 2 / (r * vSq), ve 1 * ve 2 / (r * vSq), -r / vSq, 0, 0, 0],
        ![-ve 1 / rSq, ve 0 / rSq, 0, 0, 0, 0],
        ![(ve 3 * vSq - ve 0 * s) / (vMag * vSq), (ve 4 * vSq - ve 1 * s) / (vMag * vSq),
          (ve 5 * vSq - ve 2 * s) / (vMag * vSq), ve 0 / vMag, ve 1 / vMag, ve 2 / vMag],
        ![((ve 2 * ve 3 - 2 * ve 0 * ve 5) * (rSq * vSq) - n1 * ve 0 * (vSq + 2 * rSq)) /
            (r * rSq * vSq ^ 2),
          ((ve 2 * ve 4 - 2 * ve 1 * ve 5) * (rSq * vSq) - n1 * ve 1 * (vSq + 2 * rSq)) /
            (r * rSq * vSq ^ 2),
          (p * vSq - 2 * ve 2 * n1) / (r * vSq ^ 2),
          ve 0 * ve 2 / (r * vSq), ve 1 * ve 2 / (r * vSq), -r / vSq],
        ![(ve 4 * rSq - 2 * ve 0 * n2) / rSq ^ 2,
          (-ve 3 * rSq - 2 * ve 1 * n2) / rSq ^ 2, 0,
          -ve 1 / rSq, ve 0 / rSq, 0]] i j := by
  subst hr; subst hvMag; subst hrSq; subst hvSq; rfl

/-- Uniform entrywise bound on the Jacobian $J_{\xi_e}(v_e)$ under `SpeedBoundsCond`
(Assumption 6, Section 4.1.3 line 808): when horizontal speed exceeds $\underline{v} > 0$,
every entry satisfies
$|J_{\xi_e}(v_e)_{ij}| \le \max(1, 1/\underline{v})^2 (1 + 12\|\dot{v}\|_\infty)$. -/
theorem abs_fXieJac_le_of_speedBoundsCond {ve : Fin 6 → ℝ} {vMin vMax : ℝ}
    (hvMin : 0 < vMin) (hSpeed : SpeedBoundsCond ![ve 0, ve 1, ve 2] vMin vMax)
    (i j : Fin 6) :
    |fXieJac ve i j| ≤ max 1 (1 / vMin) ^ 2 * (1 + 12 * ‖![ve 3, ve 4, ve 5]‖) := by
  set rSq := ve 0 ^ 2 + ve 1 ^ 2
  set r := Real.sqrt rSq
  set vSq := ve 0 ^ 2 + ve 1 ^ 2 + ve 2 ^ 2
  set vMag := Real.sqrt vSq
  set vDot : Fin 3 → ℝ := ![ve 3, ve 4, ve 5]
  set M : ℝ := max 1 (1 / vMin)
  have hr_gt : vMin < r := by simpa [r, rSq] using hSpeed.1
  have hr_pos : 0 < r := hvMin.trans hr_gt
  have hrSq_pos : 0 < rSq := by
    dsimp [rSq]; nlinarith [sq_pos_of_pos hr_pos, Real.sq_sqrt (by positivity : 0 ≤ rSq)]
  have hvSq_ge : rSq ≤ vSq := by dsimp [rSq, vSq]; linarith [sq_nonneg (ve 2)]
  have hvSq_pos : 0 < vSq := hrSq_pos.trans_le hvSq_ge
  have hvMag_ge_r : r ≤ vMag := Real.sqrt_le_sqrt hvSq_ge
  have hvMag_pos : 0 < vMag := hr_pos.trans_le hvMag_ge_r
  have hr2 : r ^ 2 = rSq := Real.sq_sqrt hrSq_pos.le
  have hv2 : vMag ^ 2 = vSq := Real.sq_sqrt hvSq_pos.le
  have hvx_le_r : |ve 0| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [rSq]; nlinarith)
  have hvy_le_r : |ve 1| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [rSq]; nlinarith)
  have hvz_le_v : |ve 2| ≤ vMag := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [vSq]; nlinarith)
  have hvx_le_v : |ve 0| ≤ vMag := hvx_le_r.trans hvMag_ge_r
  have hvy_le_v : |ve 1| ≤ vMag := hvy_le_r.trans hvMag_ge_r
  have hvd0 : |ve 3| ≤ ‖vDot‖ := by simpa [vDot, Real.norm_eq_abs] using norm_le_pi_norm vDot 0
  have hvd1 : |ve 4| ≤ ‖vDot‖ := by simpa [vDot, Real.norm_eq_abs] using norm_le_pi_norm vDot 1
  have hvd2 : |ve 5| ≤ ‖vDot‖ := by simpa [vDot, Real.norm_eq_abs] using norm_le_pi_norm vDot 2
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hinv_r : 1 / r ≤ M := (one_div_le_one_div_of_le hvMin hr_gt.le).trans (le_max_right _ _)
  have hinv_v : 1 / vMag ≤ M := (one_div_le_one_div_of_le hr_pos hvMag_ge_r).trans hinv_r
  have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith
  have hM2_ge_M : M ≤ M ^ 2 := by nlinarith
  have hinv_r_sq : 1 / rSq ≤ M ^ 2 := by
    rw [← hr2, ← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv_r 2
  have hinv_rv : 1 / (r * vMag) ≤ M ^ 2 := by
    calc 1 / (r * vMag) = (1 / r) * (1 / vMag) := by ring
      _ ≤ M * M := mul_le_mul hinv_r hinv_v (by positivity) (by positivity)
      _ = M ^ 2 := by ring
  have hinv_vSq : 1 / vSq ≤ M ^ 2 := (one_div_le_one_div_of_le hrSq_pos hvSq_ge).trans hinv_r_sq
  have hB_ge1 : 1 ≤ M ^ 2 * (1 + 12 * ‖vDot‖) := by nlinarith [norm_nonneg vDot]
  have hB_ge_M : M ≤ M ^ 2 * (1 + 12 * ‖vDot‖) := by nlinarith [norm_nonneg vDot]
  have hB_ge_12 : 12 * M ^ 2 * ‖vDot‖ ≤ M ^ 2 * (1 + 12 * ‖vDot‖) := by nlinarith [hM2_ge1]
  have hB_ge_5 : 5 * M ^ 2 * ‖vDot‖ ≤ M ^ 2 * (1 + 12 * ‖vDot‖) := by nlinarith [norm_nonneg vDot]
  have hB_ge_4M : 4 * M * ‖vDot‖ ≤ M ^ 2 * (1 + 12 * ‖vDot‖) := by nlinarith [norm_nonneg vDot]
  have hdiv_one : ∀ {x y : ℝ}, 0 < y → |x| ≤ y → |x / y| ≤ 1 := fun hy hxy => by
    rw [abs_div, abs_of_pos hy]; exact (div_le_one hy).2 hxy
  have hp_le : |ve 0 * ve 3 + ve 1 * ve 4| ≤ 2 * r * ‖vDot‖ := by
    calc |ve 0 * ve 3 + ve 1 * ve 4|
        ≤ |ve 0| * |ve 3| + |ve 1| * |ve 4| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ r * ‖vDot‖ + r * ‖vDot‖ := add_le_add (mul_le_mul hvx_le_r hvd0 (abs_nonneg _)
          hr_pos.le) (mul_le_mul hvy_le_r hvd1 (abs_nonneg _) hr_pos.le)
      _ = 2 * r * ‖vDot‖ := by ring
  have hs_le : |ve 0 * ve 3 + ve 1 * ve 4 + ve 2 * ve 5| ≤ 3 * vMag * ‖vDot‖ := by
    calc |ve 0 * ve 3 + ve 1 * ve 4 + ve 2 * ve 5|
        ≤ |ve 0 * ve 3 + ve 1 * ve 4| + |ve 2| * |ve 5| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ 2 * vMag * ‖vDot‖ + vMag * ‖vDot‖ :=
          add_le_add (hp_le.trans (by nlinarith [norm_nonneg vDot]))
            (mul_le_mul hvz_le_v hvd2 (abs_nonneg _) hvMag_pos.le)
      _ = 3 * vMag * ‖vDot‖ := by ring
  have hn1_le : |ve 2 * (ve 0 * ve 3 + ve 1 * ve 4) - rSq * ve 5| ≤ 3 * r * vMag * ‖vDot‖ := by
    calc |ve 2 * (ve 0 * ve 3 + ve 1 * ve 4) - rSq * ve 5|
        ≤ |ve 2| * |ve 0 * ve 3 + ve 1 * ve 4| + rSq * |ve 5| :=
          (abs_sub _ _).trans (by simp only [abs_mul, abs_of_pos hrSq_pos]; rfl)
      _ ≤ vMag * (2 * r * ‖vDot‖) + (r * vMag) * ‖vDot‖ := add_le_add
          (mul_le_mul hvz_le_v hp_le (abs_nonneg _) hvMag_pos.le) (mul_le_mul (by
            rw [← hr2, sq]; exact mul_le_mul_of_nonneg_left hvMag_ge_r hr_pos.le)
            hvd2 (abs_nonneg _) (by positivity))
      _ = 3 * r * vMag * ‖vDot‖ := by ring
  have hn2_le : |ve 0 * ve 4 - ve 1 * ve 3| ≤ 2 * r * ‖vDot‖ := by
    calc |ve 0 * ve 4 - ve 1 * ve 3|
        ≤ |ve 0| * |ve 4| + |ve 1| * |ve 3| := (abs_sub _ _).trans (by simp only [abs_mul]; rfl)
      _ ≤ r * ‖vDot‖ + r * ‖vDot‖ := add_le_add (mul_le_mul hvx_le_r hvd1 (abs_nonneg _)
          hr_pos.le) (mul_le_mul hvy_le_r hvd0 (abs_nonneg _) hr_pos.le)
      _ = 2 * r * ‖vDot‖ := by ring
  have hneg_r_vSq : |-r / vSq| ≤ M := by
    refine le_trans ?_ hinv_v
    rw [abs_div, abs_neg, abs_of_pos hr_pos, abs_of_pos hvSq_pos, ← hv2]
    calc r / vMag ^ 2 ≤ vMag / vMag ^ 2 := div_le_div_of_nonneg_right hvMag_ge_r (by positivity)
      _ = 1 / vMag := by field_simp [hvMag_pos.ne']
  have hneg_vy_rSq : |-ve 1 / rSq| ≤ M := by
    refine le_trans ?_ hinv_r
    rw [abs_div, abs_neg, abs_of_pos hrSq_pos, ← hr2]
    calc |ve 1| / r ^ 2 ≤ r / r ^ 2 := div_le_div_of_nonneg_right hvy_le_r (by positivity)
      _ = 1 / r := by field_simp [hr_pos.ne']
  have hvx_rSq : |ve 0 / rSq| ≤ M := by
    refine le_trans ?_ hinv_r
    rw [abs_div, abs_of_pos hrSq_pos, ← hr2]
    calc |ve 0| / r ^ 2 ≤ r / r ^ 2 := div_le_div_of_nonneg_right hvx_le_r (by positivity)
      _ = 1 / r := by field_simp [hr_pos.ne']
  rw [fXieJac_entry_cases ve i j rfl rfl rfl rfl]; revert i j
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
  · refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> try (rw [abs_zero]; positivity)
    · exact (hdiv_one hvMag_pos hvx_le_v).trans hB_ge1
    · exact (hdiv_one hvMag_pos hvy_le_v).trans hB_ge1
    · exact (hdiv_one hvMag_pos hvz_le_v).trans hB_ge1
  · refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> try (rw [abs_zero]; positivity)
    · exact (abs_fXieJac_row1_xy hr_pos hvMag_pos hv2 hvx_le_r hvz_le_v hinv_v).trans hB_ge_M
    · exact (abs_fXieJac_row1_xy hr_pos hvMag_pos hv2 hvy_le_r hvz_le_v hinv_v).trans hB_ge_M
    · exact hneg_r_vSq.trans hB_ge_M
  · refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> try (rw [abs_zero]; positivity)
    · exact hneg_vy_rSq.trans hB_ge_M
    · exact hvx_rSq.trans hB_ge_M
  · refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    · exact (abs_fXieJac_row3_entry hvMag_pos hv2 hvx_le_v hvd0 hs_le hinv_v).trans hB_ge_4M
    · exact (abs_fXieJac_row3_entry hvMag_pos hv2 hvy_le_v hvd1 hs_le hinv_v).trans hB_ge_4M
    · exact (abs_fXieJac_row3_entry hvMag_pos hv2 hvz_le_v hvd2 hs_le hinv_v).trans hB_ge_4M
    · exact (hdiv_one hvMag_pos hvx_le_v).trans hB_ge1
    · exact (hdiv_one hvMag_pos hvy_le_v).trans hB_ge1
    · exact (hdiv_one hvMag_pos hvz_le_v).trans hB_ge1
  · refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    · exact (abs_fXieJac_row4_xy hr_pos hvMag_pos hr2 hv2 hvMag_ge_r hvx_le_r hvx_le_v
        hvz_le_v hvd0 hvd2 hn1_le hinv_rv).trans hB_ge_12
    · exact (abs_fXieJac_row4_xy hr_pos hvMag_pos hr2 hv2 hvMag_ge_r hvy_le_r hvy_le_v
        hvz_le_v hvd1 hvd2 hn1_le hinv_rv).trans hB_ge_12
    · exact abs_fXieJac_row4_z hr_pos hvMag_pos hr2 hv2 hvz_le_v hp_le hn1_le hinv_vSq hM2_ge1
    · exact (abs_fXieJac_row1_xy hr_pos hvMag_pos hv2 hvx_le_r hvz_le_v hinv_v).trans hB_ge_M
    · exact (abs_fXieJac_row1_xy hr_pos hvMag_pos hv2 hvy_le_r hvz_le_v hinv_v).trans hB_ge_M
    · exact hneg_r_vSq.trans hB_ge_M
  · refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> try (rw [abs_zero]; positivity)
    · exact (abs_fXieJac_row5_xy hr_pos hr2 hvx_le_r hvd1 hn2_le hinv_r_sq).trans hB_ge_5
    · exact (abs_fXieJac_row5_xy hr_pos hr2 hvy_le_r (by simpa [abs_neg] using hvd0)
        hn2_le hinv_r_sq).trans hB_ge_5
    · exact hneg_vy_rSq.trans hB_ge_M
    · exact hvx_rSq.trans hB_ge_M

/-! ### GNSS quadratic polynomial least-squares reconstructor -/

/-- Second-degree vector polynomial $u(k, \tilde{t}) = c_2 \tilde{t}^2 + c_1 \tilde{t} + c_0$. -/
def gnssPoly (c2 c1 c0 : Fin 3 → ℝ) (tTilde : ℝ) : Fin 3 → ℝ :=
  (tTilde ^ 2) • c2 + tTilde • c1 + c0

theorem gnssPoly_def (c2 c1 c0 : Fin 3 → ℝ) (tTilde : ℝ) :
    gnssPoly c2 c1 c0 tTilde = (tTilde ^ 2) • c2 + tTilde • c1 + c0 := by unfold gnssPoly; rfl

@[simp] theorem gnssPoly_apply (c2 c1 c0 : Fin 3 → ℝ) (tTilde : ℝ) (i : Fin 3) :
    gnssPoly c2 c1 c0 tTilde i = ((tTilde ^ 2) • c2 + tTilde • c1 + c0) i := by
  unfold gnssPoly; rfl

/-- Scalar Vandermonde regressor matrix for $n$ backward GNSS samples spaced by $\tau$, with row
$i$ equal to $[((i\tau)^2), -(i\tau), 1]$. -/
def gnssVandermonde (n : ℕ) (τ : ℝ) : Matrix (Fin n) (Fin 3) ℝ :=
  Matrix.of fun i : Fin n => ![((i : ℝ) * τ) ^ 2, -((i : ℝ) * τ), 1]

theorem gnssVandermonde_def (n : ℕ) (τ : ℝ) :
    gnssVandermonde n τ = Matrix.of fun i : Fin n => ![((i : ℝ) * τ) ^ 2, -((i : ℝ) * τ), 1] := by
  unfold gnssVandermonde; rfl

@[simp] theorem gnssVandermonde_apply (n : ℕ) (τ : ℝ) (i : Fin n) (j : Fin 3) :
    gnssVandermonde n τ i j = ![((i : ℝ) * τ) ^ 2, -((i : ℝ) * τ), 1] j := by
  unfold gnssVandermonde; rfl

/-- Kronecker design matrix $C = V_{n,\tau} \otimes I_3 \in \mathbb{R}^{3n \times 9}$. -/
def gnssDesignMatrix (n : ℕ) (τ : ℝ) : Matrix (Fin n × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.kroneckerMap (· * ·) (gnssVandermonde n τ) 1

theorem gnssDesignMatrix_def (n : ℕ) (τ : ℝ) :
    gnssDesignMatrix n τ = Matrix.kroneckerMap (· * ·) (gnssVandermonde n τ) 1 := by
  unfold gnssDesignMatrix; rfl

@[simp] theorem gnssDesignMatrix_apply (n : ℕ) (τ : ℝ) (p : Fin n × Fin 3) (q : Fin 3 × Fin 3) :
    gnssDesignMatrix n τ p q =
      gnssVandermonde n τ p.1 q.1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) p.2 q.2 := by
  unfold gnssDesignMatrix; rfl

/-- Normal matrix $N = C^\top (I_n \otimes R^{-1}) C \in \mathbb{R}^{9 \times 9}$ of the weighted
GNSS polynomial least-squares problem. -/
def gnssNormalMatrix (n : ℕ) (τ : ℝ) (Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  (gnssDesignMatrix n τ)ᵀ *
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv * gnssDesignMatrix n τ

theorem gnssNormalMatrix_def (n : ℕ) (τ : ℝ) (Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    gnssNormalMatrix n τ Rinv = (gnssDesignMatrix n τ)ᵀ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv * gnssDesignMatrix n τ := by
  unfold gnssNormalMatrix; rfl

/-- Least-squares gain matrix $K_s = (C^\top (I_n \otimes R^{-1}) C)^{-1} C^\top
(I_n \otimes R^{-1})$. -/
def gnssGainMatrix (n : ℕ) (τ : ℝ) (Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin n × Fin 3) ℝ :=
  (gnssNormalMatrix n τ Rinv)⁻¹ * (gnssDesignMatrix n τ)ᵀ *
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv

theorem gnssGainMatrix_def (n : ℕ) (τ : ℝ) (Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    gnssGainMatrix n τ Rinv = (gnssNormalMatrix n τ Rinv)⁻¹ * (gnssDesignMatrix n τ)ᵀ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv := by
  unfold gnssGainMatrix; rfl

/-- Full column rank of `gnssVandermonde n τ` for $n \ge 3$ and $\tau \ne 0$. -/
theorem gnssVandermonde_mulVec_eq_zero_imp {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {α : Fin 3 → ℝ} (h : gnssVandermonde n τ *ᵥ α = 0) : α = 0 := by
  have h0 := congrFun h ⟨0, by omega⟩
  have h1 := congrFun h ⟨1, by omega⟩
  have h2 := congrFun h ⟨2, by omega⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gnssVandermonde_apply,
    Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Nat.cast_one,
    one_mul, Nat.cast_ofNat] at h0 h1 h2
  have hα2 : α 2 = 0 := by linarith
  have hα0 : α 0 = 0 := by
    have hsq : τ ^ 2 * α 0 = 0 := by linarith
    exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hτ)
  have hα1 : α 1 = 0 := by
    have hlin : τ * α 1 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left hτ
  ext j
  fin_cases j <;> simp [hα0, hα1, hα2]

private lemma gnssDesignMatrix_mulVec_eq_zero_imp {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {x : Fin 3 × Fin 3 → ℝ} (hx : gnssDesignMatrix n τ *ᵥ x = 0) : x = 0 := by
  ext ⟨k, j⟩
  have hcol : gnssVandermonde n τ *ᵥ (fun k' => x (k', j)) = 0 := by
    ext i
    have hij := congrFun hx (i, j)
    suffices hsum : ∑ k' : Fin 3, gnssVandermonde n τ i k' * x (k', j) = 0 by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsum
    fin_cases j <;>
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] using hij
  exact congrFun (gnssVandermonde_mulVec_eq_zero_imp hn hτ hcol) k

private lemma kronecker_one_quadForm_pos {n : ℕ} {Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    {z : Fin n × Fin 3 → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv *ᵥ z) := by
  have hterm : ∀ i : Fin n, 0 ≤ (fun j => z (i, j)) ⬝ᵥ (Rinv *ᵥ fun j => z (i, j)) := by
    intro i
    by_cases hi : (fun j => z (i, j)) = 0
    · simp [hi]
    · exact (hR _ hi).le
  have hex : ∃ i₀ : Fin n, (fun j => z (i₀, j)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    ext ⟨i, j⟩
    exact congrFun (hall i) j
  obtain ⟨i₀, hi₀⟩ := hex
  have heq : z ⬝ᵥ (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv *ᵥ z) =
      ∑ i : Fin n, (fun j => z (i, j)) ⬝ᵥ (Rinv *ᵥ fun j => z (i, j)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [Finset.sum_comm]; simp
  rw [heq]
  exact Finset.sum_pos' (fun i _ => hterm i) ⟨i₀, Finset.mem_univ i₀, hR _ hi₀⟩

/-- Positive definiteness (and nonsingularity) of the normal matrix
$N = C^\top (I_n \otimes R^{-1}) C$ when $n \ge 3$, $\tau \ne 0$, and $R^{-1} \succ 0$. -/
theorem gnssDesignMatrix_normal_quadForm_pos {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    {x : Fin 3 × Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (gnssNormalMatrix n τ Rinv *ᵥ x) := by
  let C := gnssDesignMatrix n τ
  let W := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv
  have hquad : x ⬝ᵥ (gnssNormalMatrix n τ Rinv *ᵥ x) = (C *ᵥ x) ⬝ᵥ (W *ᵥ (C *ᵥ x)) := by
    rw [gnssNormalMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hquad]
  have hCx : C *ᵥ x ≠ 0 := fun h0 => hx (gnssDesignMatrix_mulVec_eq_zero_imp hn hτ h0)
  exact kronecker_one_quadForm_pos hR hCx

/-- Nonsingularity (`IsUnit N.det`) of the GNSS least-squares normal matrix. -/
theorem gnssNormalMatrix_isUnit_det {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u)) :
    IsUnit (gnssNormalMatrix n τ Rinv).det := by
  refine Ne.isUnit fun hdet => ?_
  obtain ⟨x, hx, hNx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := gnssDesignMatrix_normal_quadForm_pos hn hτ hR hx
  rw [hNx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Left-inverse identity $K_s C = I_9$ for the GNSS least-squares gain matrix. -/
theorem gnssGainMatrix_mul_designMatrix {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u)) :
    gnssGainMatrix n τ Rinv * gnssDesignMatrix n τ = 1 := by
  rw [gnssGainMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (gnssDesignMatrix n τ)ᵀ _ _, ← gnssNormalMatrix_def]
  exact Matrix.nonsing_inv_mul _ (gnssNormalMatrix_isUnit_det hn hτ hR)

/-- Unique global optimality of $\hat{\zeta}_k = K_s y_k$ for the weighted least-squares objective
$(y_k - C x)^\top (I_n \otimes R^{-1}) (y_k - C x)$. -/
theorem gnssGainMatrix_isUniqueMinimizer {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rinv : Matrix (Fin 3) (Fin 3) ℝ} (hRsymm : Rinvᵀ = Rinv)
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    (yk : Fin n × Fin 3 → ℝ) :
    let C := gnssDesignMatrix n τ
    let W := Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rinv
    let ζHat := gnssGainMatrix n τ Rinv *ᵥ yk
    (∀ x : Fin 3 × Fin 3 → ℝ,
      (yk - C *ᵥ ζHat) ⬝ᵥ (W *ᵥ (yk - C *ᵥ ζHat)) ≤ (yk - C *ᵥ x) ⬝ᵥ (W *ᵥ (yk - C *ᵥ x))) ∧
    (∀ x : Fin 3 × Fin 3 → ℝ,
      (yk - C *ᵥ ζHat) ⬝ᵥ (W *ᵥ (yk - C *ᵥ ζHat)) = (yk - C *ᵥ x) ⬝ᵥ (W *ᵥ (yk - C *ᵥ x)) →
        x = ζHat) := by
  intro C W ζHat
  have hN_det := gnssNormalMatrix_isUnit_det hn hτ hR
  have hW_symm : Wᵀ = W := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [W, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i = i'
    · subst hi; simp only [↓reduceIte, one_mul]; exact (congrFun (congrFun hRsymm j') j).symm
    · simp [hi, Ne.symm hi]
  have hnorm_eq : Cᵀ *ᵥ (W *ᵥ (yk - C *ᵥ ζHat)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec (C *ᵥ ζHat) Cᵀ W,
      Matrix.mulVec_mulVec ζHat (Cᵀ * W) C]
    change Cᵀ *ᵥ (W *ᵥ yk) - gnssNormalMatrix n τ Rinv *ᵥ ζHat = 0
    have hζ : gnssNormalMatrix n τ Rinv *ᵥ ζHat = Cᵀ *ᵥ (W *ᵥ yk) := by
      dsimp [ζHat, C, W]
      rw [gnssGainMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hN_det, Matrix.one_mul, Matrix.mulVec_mulVec]
    rw [hζ, sub_self]
  have hpyth : ∀ x : Fin 3 × Fin 3 → ℝ,
      (yk - C *ᵥ x) ⬝ᵥ (W *ᵥ (yk - C *ᵥ x)) =
        (yk - C *ᵥ ζHat) ⬝ᵥ (W *ᵥ (yk - C *ᵥ ζHat)) +
          (ζHat - x) ⬝ᵥ (gnssNormalMatrix n τ Rinv *ᵥ (ζHat - x)) := by
    intro x
    set r := yk - C *ᵥ ζHat
    set d := ζHat - x
    have hsplit : yk - C *ᵥ x = r + C *ᵥ d := by dsimp [r, d]; rw [Matrix.mulVec_sub]; abel
    have hcross2 : (C *ᵥ d) ⬝ᵥ (W *ᵥ r) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnorm_eq,
        zero_dotProduct]
    have hcross1 : r ⬝ᵥ (W *ᵥ (C *ᵥ d)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm, dotProduct_comm, hcross2]
    have hquad_d : (C *ᵥ d) ⬝ᵥ (W *ᵥ (C *ᵥ d)) =
        d ⬝ᵥ (gnssNormalMatrix n τ Rinv *ᵥ d) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec d W C, Matrix.mulVec_mulVec d Cᵀ (W * C), ← Matrix.mul_assoc,
        ← gnssNormalMatrix_def]
      exact dotProduct_comm _ _
    rw [hsplit, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hcross1, hcross2, hquad_d]
    ring
  refine ⟨fun x => ?_, fun x heq => ?_⟩
  · rw [hpyth x]
    by_cases hdx : ζHat - x = 0
    · simp [hdx]
    · linarith [gnssDesignMatrix_normal_quadForm_pos hn hτ hR hdx]
  · rw [hpyth x] at heq
    by_contra hne
    have hdx : ζHat - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    linarith [gnssDesignMatrix_normal_quadForm_pos hn hτ hR hdx]

/-- Polynomial evaluation and time-derivative basis matrix
$\Phi(\tilde{t}) = \begin{bmatrix} \tilde{t}^2 & \tilde{t} & 1 \\ 2\tilde{t} & 1 & 0
\end{bmatrix} \otimes I_3 \in \mathbb{R}^{6 \times 9}$. -/
def gnssBasisMat (tTilde : ℝ) : Matrix (Fin 2 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.kroneckerMap (· * ·)
    (Matrix.of ![![tTilde ^ 2, tTilde, 1], ![2 * tTilde, 1, 0]]) 1

theorem gnssBasisMat_def (tTilde : ℝ) : gnssBasisMat tTilde =
    Matrix.kroneckerMap (· * ·)
      (Matrix.of ![![tTilde ^ 2, tTilde, 1], ![2 * tTilde, 1, 0]]) 1 := by
  unfold gnssBasisMat; rfl

@[simp]
theorem gnssBasisMat_apply (tTilde : ℝ) (p : Fin 2 × Fin 3) (q : Fin 3 × Fin 3) :
    gnssBasisMat tTilde p q =
      ![![tTilde ^ 2, tTilde, 1], ![2 * tTilde, 1, 0]] p.1 q.1 *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) p.2 q.2 := by
  unfold gnssBasisMat; rfl

/-- Velocity and acceleration estimation error identity
$\tilde{v}_e(t) = \Phi(t - k\tau) K_s (\nu_k - \tilde{u}_k) + \tilde{u}_e(t)$. -/
theorem velEstErr_eq {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    (tTilde : ℝ) (ζk : Fin 3 × Fin 3 → ℝ) (uTildeK nuK : Fin n × Fin 3 → ℝ)
    (uTildeE : Fin 2 × Fin 3 → ℝ) :
    let Ks := gnssGainMatrix n τ Rinv
    let yk := gnssDesignMatrix n τ *ᵥ ζk - uTildeK + nuK
    let veHat := gnssBasisMat tTilde *ᵥ (Ks *ᵥ yk)
    let ve := gnssBasisMat tTilde *ᵥ ζk - uTildeE
    veHat - ve = gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK - uTildeK)) + uTildeE := by
  intro Ks yk veHat ve
  have hyk : yk = gnssDesignMatrix n τ *ᵥ ζk + (nuK - uTildeK) := by dsimp [yk]; abel
  have hKs_yk : Ks *ᵥ yk = ζk + Ks *ᵥ (nuK - uTildeK) := by
    rw [hyk, Matrix.mulVec_add, Matrix.mulVec_mulVec, gnssGainMatrix_mul_designMatrix hn hτ hR,
      Matrix.one_mulVec]
  dsimp [veHat, ve]; rw [hKs_yk, Matrix.mulVec_add]; abel

/-- Covariance matrix $R_v(t) = \Phi(\tilde{t}) K_s (I_n \otimes R_{\nu_s}) K_s^\top
\Phi^\top(\tilde{t})$ of the reconstructed velocity and acceleration error. -/
def velEstCov (n : ℕ) (τ tTilde : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  let Φ := gnssBasisMat tTilde
  let Ks := gnssGainMatrix n τ Rinv
  Φ * Ks * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) R * Ksᵀ * Φᵀ

theorem velEstCov_def (n : ℕ) (τ tTilde : ℝ) (R Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    velEstCov n τ tTilde R Rinv =
      gnssBasisMat tTilde * gnssGainMatrix n τ Rinv *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) R *
        (gnssGainMatrix n τ Rinv)ᵀ * (gnssBasisMat tTilde)ᵀ := by unfold velEstCov; rfl

/-- Uniform entrywise bound for $\Phi(\tilde{t})$ across the extrapolation interval
$\tilde{t} \in [0, \tau]$. -/
theorem abs_gnssBasisMat_le {τ tTilde : ℝ} (ht : tTilde ∈ Set.Icc 0 τ)
    (p : Fin 2 × Fin 3) (q : Fin 3 × Fin 3) :
    |gnssBasisMat tTilde p q| ≤ max 1 (max (2 * τ) (τ ^ 2)) := by
  rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
  have h1 : (1 : ℝ) ≤ max 1 (max (2 * τ) (τ ^ 2)) := le_max_left _ _
  have h2τ : 2 * τ ≤ max 1 (max (2 * τ) (τ ^ 2)) := (le_max_left _ _).trans (le_max_right _ _)
  have hτ2 : τ ^ 2 ≤ max 1 (max (2 * τ) (τ ^ 2)) := (le_max_right _ _).trans (le_max_right _ _)
  have ht2 : tTilde ^ 2 ≤ τ ^ 2 := by nlinarith [ht.1, ht.2]
  simp only [gnssBasisMat_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  split_ifs
  · fin_cases i <;> fin_cases k <;> dsimp
    · rw [abs_of_nonneg (sq_nonneg tTilde)]; linarith
    · rw [abs_of_nonneg ht.1]; linarith [ht.2]
    · rw [abs_one]; exact h1
    · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    · rw [abs_one]; exact h1
    · rw [abs_zero]; exact zero_le_one.trans h1
  · rw [abs_zero]; exact zero_le_one.trans h1

/-! ### Continuous-course estimator and Lemma 2 -/

private lemma arctan_div_neg_eq_arcsin_div_norm {x y : ℝ} (hx : x < 0) :
    Real.arctan (y / (-x)) = Real.arcsin (y / ‖(⟨x, y⟩ : ℂ)‖) := by
  have hu : 0 < -x := neg_pos.mpr hx
  have hnorm_sq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = (-x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only; ring
  have hnorm_pos : 0 < ‖(⟨x, y⟩ : ℂ)‖ :=
    norm_pos_iff.mpr fun h0 => hx.ne (congrArg Complex.re h0)
  have hsqrt : (-x) * Real.sqrt (1 + (y / (-x)) ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by
    calc (-x) * Real.sqrt (1 + (y / (-x)) ^ 2)
        = Real.sqrt ((-x) ^ 2) * Real.sqrt (1 + (y / (-x)) ^ 2) := by rw [Real.sqrt_sq hu.le]
      _ = Real.sqrt ((-x) ^ 2 * (1 + (y / (-x)) ^ 2)) := by rw [← Real.sqrt_mul (sq_nonneg (-x))]
      _ = Real.sqrt (‖(⟨x, y⟩ : ℂ)‖ ^ 2) := by
          congr 1; rw [hnorm_sq, div_pow]; field_simp [hx.ne]
      _ = ‖(⟨x, y⟩ : ℂ)‖ := Real.sqrt_sq hnorm_pos.le
  rw [Real.arctan_eq_arcsin, div_div, hsqrt]

private lemma arg_of_re_neg_eq_arcsin_add_or_sub {x y : ℝ} (hx : x < 0) :
    (0 ≤ y → Complex.arg ⟨x, y⟩ = Real.pi - Real.arctan (y / (-x))) ∧
      (y < 0 → Complex.arg ⟨x, y⟩ = -Real.pi - Real.arctan (y / (-x))) := by
  have him : (-(⟨x, y⟩ : ℂ)).im = -y := rfl
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rw [Complex.arg_of_re_neg_of_im_nonneg hx hy, arctan_div_neg_eq_arcsin_div_norm hx,
      him, neg_div, Real.arcsin_neg]; ring
  · rw [Complex.arg_of_re_neg_of_im_neg hx hy, arctan_div_neg_eq_arcsin_div_norm hx,
      him, neg_div, Real.arcsin_neg]; ring

/-- Away from the negative-real-axis branch cut ($\langle \hat{v}_x(t), \hat{v}_y(t) \rangle \in
\mathbb{C} \setminus (-\infty, 0]$) with constant lap counters $N_+, N_-$, the continuous course
`continuousCourse ![vx t, vy t, 0] nPlus nMinus` is $C^1$. -/
theorem lemma_continuityHatChi_slit {vx vy : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hvx : ContDiffOn ℝ 1 vx U) (hvy : ContDiffOn ℝ 1 vy U) (nPlus nMinus : ℤ) :
    ContDiffOn ℝ 1 (fun t => continuousCourse ![vx t, vy t, 0] nPlus nMinus)
      {t ∈ U | (⟨vx t, vy t⟩ : ℂ) ∈ Complex.slitPlane} := by
  let S : Set ℝ := {t ∈ U | (⟨vx t, vy t⟩ : ℂ) ∈ Complex.slitPlane}
  have hS_sub : S ⊆ U := fun _ ht => ht.1
  have hz_cont : ContinuousOn (fun t => (⟨vx t, vy t⟩ : ℂ)) U :=
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (hvx.continuousOn.prodMk hvy.continuousOn)).congr fun t _ => Complex.ext (by simp) (by simp)
  have hS_open : IsOpen S := hz_cont.isOpen_inter_preimage hU Complex.isOpen_slitPlane
  have hz_cd : ContDiffOn ℝ 1 (fun t => (⟨vx t, vy t⟩ : ℂ)) S :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hvx.mono hS_sub).prodMk (hvy.mono hS_sub))).congr fun t _ => Complex.ext (by simp) (by simp)
  intro t ht
  have hlog : ContDiffAt ℝ 1 Complex.log ⟨vx t, vy t⟩ :=
    (Complex.contDiffAt_log ht.2).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 1 (fun s => (Complex.log ⟨vx s, vy s⟩).im +
      2 * Real.pi * ((nPlus : ℝ) - (nMinus : ℝ))) t :=
    (Complex.imCLM.contDiff.contDiffAt.comp t
      (hlog.comp t (hz_cd.contDiffAt (hS_open.mem_nhds ht)))).add contDiffAt_const
  exact hcomp.contDiffWithinAt.congr (fun s _ => by simp [continuousCourse_apply, Complex.log_im])
    (by simp [continuousCourse_apply, Complex.log_im])

/-- Lemma 2 ($\mathcal{T}^+$ negative-real-axis crossing): when $\hat{v}_x, \hat{v}_y \in C^1(U)$
cross the negative real axis downward at $t_\star \in U$ ($\hat{v}_x(t_\star) < 0$,
$\hat{v}_y(t_\star) = 0$, $\hat{v}_y(t) > 0$ for $t < t_\star$, $\hat{v}_y(t) < 0$ for
$t > t_\star$), the lap-counter compensated course angle
$\hat{\chi}(t) = \mathrm{atan2}(\hat{v}_y(t), \hat{v}_x(t)) + 2\pi N_+(t)$ is $C^1$ on
$\{t \in U \mid \hat{v}_x(t) < 0\}$. -/
theorem lemma_continuityHatChi {vx vy : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hvx : ContDiffOn ℝ 1 vx U) (hvy : ContDiffOn ℝ 1 vy U)
    {tStar : ℝ} (htStar : tStar ∈ U) (hvxStar : vx tStar < 0) (hvyStar : vy tStar = 0)
    (hpos : ∀ t ∈ U, t < tStar → 0 < vy t) (hneg : ∀ t ∈ U, tStar < t → vy t < 0) :
    let χHat : ℝ → ℝ := fun t =>
      Complex.arg ⟨vx t, vy t⟩ + if t ≤ tStar then 0 else 2 * Real.pi
    ContDiffOn ℝ 1 χHat {t ∈ U | vx t < 0} ∧ ContDiffAt ℝ 1 χHat tStar := by
  intro χHat
  let S : Set ℝ := {t ∈ U | vx t < 0}
  have hS_sub : S ⊆ U := fun _ ht => ht.1
  have hS_open : IsOpen S := hvx.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hsmooth : ContDiffOn ℝ 1 (fun t => Real.pi - Real.arctan (vy t / (-vx t))) S := fun t ht =>
    ((contDiffOn_const.sub (((hvy.mono hS_sub).div (hvx.mono hS_sub).neg fun s hs =>
      neg_ne_zero.mpr hs.2.ne).arctan)).contDiffAt (hS_open.mem_nhds ht)).contDiffWithinAt
  have hres : ContDiffOn ℝ 1 χHat S := hsmooth.congr fun t ht => by
    dsimp only [χHat]
    split_ifs with hle
    · rw [add_zero]; rcases lt_or_eq_of_le hle with hlt | rfl
      · exact (arg_of_re_neg_eq_arcsin_add_or_sub ht.2).1 (hpos t ht.1 hlt).le
      · exact (arg_of_re_neg_eq_arcsin_add_or_sub ht.2).1 hvyStar.ge
    · linarith [(arg_of_re_neg_eq_arcsin_add_or_sub ht.2).2 (hneg t ht.1 (not_le.mp hle))]
  exact ⟨hres, hres.contDiffAt (hS_open.mem_nhds ⟨htStar, hvxStar⟩)⟩

/-- Symmetric counterpart of Lemma 2 for a $\mathcal{T}^-$ upward crossing of the negative real
axis ($\hat{v}_y(t) < 0$ for $t < t_\star$, $\hat{v}_y(t_\star) = 0$, $\hat{v}_y(t) > 0$ for
$t > t_\star$). -/
theorem lemma_continuityHatChi_neg {vx vy : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hvx : ContDiffOn ℝ 1 vx U) (hvy : ContDiffOn ℝ 1 vy U)
    {tStar : ℝ} (htStar : tStar ∈ U) (hvxStar : vx tStar < 0) (hvyStar : vy tStar = 0)
    (hneg : ∀ t ∈ U, t < tStar → vy t < 0) (hpos : ∀ t ∈ U, tStar < t → 0 < vy t) :
    let χHat : ℝ → ℝ := fun t =>
      Complex.arg ⟨vx t, vy t⟩ + if t < tStar then 0 else -(2 * Real.pi)
    ContDiffOn ℝ 1 χHat {t ∈ U | vx t < 0} ∧ ContDiffAt ℝ 1 χHat tStar := by
  intro χHat
  let S : Set ℝ := {t ∈ U | vx t < 0}
  have hS_sub : S ⊆ U := fun _ ht => ht.1
  have hS_open : IsOpen S := hvx.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hsmooth : ContDiffOn ℝ 1 (fun t => -Real.pi - Real.arctan (vy t / (-vx t))) S := fun t ht =>
    ((contDiffOn_const.sub (((hvy.mono hS_sub).div (hvx.mono hS_sub).neg fun s hs =>
      neg_ne_zero.mpr hs.2.ne).arctan)).contDiffAt (hS_open.mem_nhds ht)).contDiffWithinAt
  have hres : ContDiffOn ℝ 1 χHat S := hsmooth.congr fun t ht => by
    dsimp only [χHat]
    split_ifs with hlt
    · rw [add_zero]; exact (arg_of_re_neg_eq_arcsin_add_or_sub ht.2).2 (hneg t ht.1 hlt)
    · rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | rfl
      · linarith [(arg_of_re_neg_eq_arcsin_add_or_sub ht.2).1 (hpos t ht.1 hgt).le]
      · linarith [(arg_of_re_neg_eq_arcsin_add_or_sub ht.2).1 hvyStar.ge]
  exact ⟨hres, hres.contDiffAt (hS_open.mem_nhds ⟨htStar, hvxStar⟩)⟩

end
end Papers.arxiv_2302_06265
end
