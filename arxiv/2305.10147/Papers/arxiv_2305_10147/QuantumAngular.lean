module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quantum Angular Operators, Factorizations, and Spherical Harmonics

Formalization of the spherical-coordinate angular differential operators, shift and ladder
factorizations, intertwining and commutation relations, extremal states, and the generating
construction of spherical harmonics for quantum central potentials.

## Main declarations

* Azimuthal operators and eigenfunctions: `Papers.arxiv_2305_10147.lzOp`,
  `Papers.arxiv_2305_10147.lzSqOp`,
  `Papers.arxiv_2305_10147.phiLadderOp`, `Papers.arxiv_2305_10147.phiRaiseOp`,
  `Papers.arxiv_2305_10147.phiLowerOp`,
  `Papers.arxiv_2305_10147.phiEigen`, `Papers.arxiv_2305_10147.lzOp_phiEigen`,
  `Papers.arxiv_2305_10147.lzSqOp_phiEigen`, `Papers.arxiv_2305_10147.phiRaiseOp_phiEigen`,
  `Papers.arxiv_2305_10147.phiLowerOp_phiEigen`, `Papers.arxiv_2305_10147.comm_lzOp_phiRaiseOp`,
  `Papers.arxiv_2305_10147.comm_lzOp_phiLowerOp`.
* Reduced polar operators and shift factorizations: `Papers.arxiv_2305_10147.lSqReducedOp`,
  `Papers.arxiv_2305_10147.thetaShiftMinusOp`, `Papers.arxiv_2305_10147.thetaShiftPlusOp`,
  `Papers.arxiv_2305_10147.cot_eq_inv_tan`,
  `Papers.arxiv_2305_10147.thetaShiftMinusOp_comp_thetaShiftPlusOp`,
  `Papers.arxiv_2305_10147.thetaShiftPlusOp_comp_thetaShiftMinusOp`,
  `Papers.arxiv_2305_10147.intertwine_lSqReducedOp_thetaShiftPlusOp`,
  `Papers.arxiv_2305_10147.intertwine_thetaShiftMinusOp_lSqReducedOp`,
  `Papers.arxiv_2305_10147.comm_lSqReducedOp_thetaShiftPlusOp`,
  `Papers.arxiv_2305_10147.comm_thetaShiftMinusOp_lSqReducedOp`.
* Full two-variable angular operators, separation, and commutation:
  `Papers.arxiv_2305_10147.lSqAngularOp`, `Papers.arxiv_2305_10147.lzAngularOp`,
  `Papers.arxiv_2305_10147.angSymPlusOp`, `Papers.arxiv_2305_10147.angSymMinusOp`,
  `Papers.arxiv_2305_10147.lSqAngularOp_sep`, `Papers.arxiv_2305_10147.lzAngularOp_sep`,
  `Papers.arxiv_2305_10147.angSymMinusOp_sep`, `Papers.arxiv_2305_10147.angSymPlusOp_sep`,
  `Papers.arxiv_2305_10147.comm_lSqAngularOp_angSymPlusOp_sep`,
  `Papers.arxiv_2305_10147.comm_lSqAngularOp_angSymMinusOp_sep`,
  `Papers.arxiv_2305_10147.comm_lzAngularOp_angSymPlusOp_sep`,
  `Papers.arxiv_2305_10147.comm_lzAngularOp_angSymMinusOp_sep`,
  `Papers.arxiv_2305_10147.thetaShift_line334_sign_discrepancy`.
* Ladder operators of total angular momentum: `Papers.arxiv_2305_10147.thetaAuxOp`,
  `Papers.arxiv_2305_10147.thetaLadderPlusOp`, `Papers.arxiv_2305_10147.thetaLadderMinusOp`,
  `Papers.arxiv_2305_10147.thetaAuxOp_eq_iff_lSqReducedOp`,
  `Papers.arxiv_2305_10147.thetaLadderPlusOp_comp_thetaLadderMinusOp`,
  `Papers.arxiv_2305_10147.thetaLadderMinusOp_comp_thetaLadderPlusOp`,
  `Papers.arxiv_2305_10147.intertwine_thetaLadderMinusOp_thetaAuxOp`,
  `Papers.arxiv_2305_10147.intertwine_thetaLadderPlusOp_thetaAuxOp`,
  `Papers.arxiv_2305_10147.lSqReducedOp_thetaLadderMinusOp_of_eigen`,
  `Papers.arxiv_2305_10147.lSqReducedOp_thetaLadderPlusOp_of_eigen`.
* Extremal states and generated spherical harmonics:
  `Papers.arxiv_2305_10147.lSqReducedOp_sin_pow`,
  `Papers.arxiv_2305_10147.thetaShiftPlusOp_sin_pow`,
  `Papers.arxiv_2305_10147.thetaShiftMinusOp_sin_pow`,
  `Papers.arxiv_2305_10147.thetaLadderMinusOp_sin_pow`, `Papers.arxiv_2305_10147.phiGround`,
  `Papers.arxiv_2305_10147.thetaLadderMinusOp_one`,
  `Papers.arxiv_2305_10147.angSymMinusOp_phiGround`,
  `Papers.arxiv_2305_10147.genLegendre`, `Papers.arxiv_2305_10147.genAssocLegendre`,
  `Papers.arxiv_2305_10147.genSphericalHarmonic`,
  `Papers.arxiv_2305_10147.contDiff_genLegendre`,
  `Papers.arxiv_2305_10147.thetaAuxOp_genLegendre`,
  `Papers.arxiv_2305_10147.lSqReducedOp_genLegendre`,
  `Papers.arxiv_2305_10147.genSphericalHarmonic_eq_sep`,
  `Papers.arxiv_2305_10147.lSqAngularOp_genSphericalHarmonic`,
  `Papers.arxiv_2305_10147.lzAngularOp_genSphericalHarmonic`,
  `Papers.arxiv_2305_10147.genSphericalHarmonic_two_two`,
  `Papers.arxiv_2305_10147.genSphericalHarmonic_two_two_ne_zero`.

## Source correspondence

Corresponds to Section 2 of arXiv:2305.10147v1 (`KC_HO_17may23.tex`, equations
`\label{central}`, and `\label{generating}`).

## Formalization Notes

In the unnumbered display immediately after `\label{slad}` (`KC_HO_17may23.tex`, line 334 of
arXiv:2305.10147v1), the simplified shift operator is written as
`\pm \partial_\theta + m / \tan\theta`, with a `+` sign before `m / \tan\theta` instead of `-`
(compare `\label{redthetas}`, where the sign before `m / \tan\theta` is `-`). This sign discrepancy
is recorded in `Papers.arxiv_2305_10147.thetaShift_line334_sign_discrepancy`.
-/

namespace Papers.arxiv_2305_10147

/-! ### Helper derivatives for real-to-complex trigonometric functions -/

private lemma hasDerivAt_ofReal_sin (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
  (Real.hasDerivAt_sin θ).ofReal_comp

private lemma hasDerivAt_ofReal_cos (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
  simpa using (Real.hasDerivAt_cos θ).ofReal_comp

private lemma hasDerivAt_ofReal_cot {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) / (Real.sin t : ℂ))
      (-(1 / (Real.sin θ : ℂ) ^ 2)) θ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hdiv := (hasDerivAt_ofReal_cos θ).div (hasDerivAt_ofReal_sin θ) hsinC
  convert hdiv using 1
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  field_simp [hsinC]
  linear_combination hpyth

private lemma contDiff_ofReal_sin (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ (Real.sin t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp Real.contDiff_sin

private lemma contDiff_ofReal_cos (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ (Real.cos t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp Real.contDiff_cos

private lemma contDiffAt_ofReal_sin (θ : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t : ℝ ↦ (Real.sin t : ℂ)) θ :=
  (contDiff_ofReal_sin n).contDiffAt

private lemma contDiffAt_ofReal_cos (θ : ℝ) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t : ℝ ↦ (Real.cos t : ℂ)) θ :=
  (contDiff_ofReal_cos n).contDiffAt

private lemma contDiffAt_ofReal_cot {θ : ℝ} (hsin : Real.sin θ ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t : ℝ ↦ (Real.cos t : ℂ) / (Real.sin t : ℂ)) θ := by
  have hreal : ContDiffAt ℝ n (fun t : ℝ ↦ Real.cos t / Real.sin t) θ :=
    Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hsin
  have hcomp : ContDiffAt ℝ n (fun t : ℝ ↦ ((Real.cos t / Real.sin t : ℝ) : ℂ)) θ :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt θ hreal
  simpa [Complex.ofReal_div] using hcomp

private lemma deriv_of_contDiffAt_two {P : ℝ → ℂ} {θ : ℝ} (hP : ContDiffAt ℝ 2 P θ) :
    DifferentiableAt ℝ P θ ∧ DifferentiableAt ℝ (deriv P) θ := by
  have h1 : DifferentiableAt ℝ P θ := hP.differentiableAt (by norm_num)
  have h2 : ContDiffAt ℝ 1 (deriv P) θ := hP.derivWithin (by norm_num)
  exact ⟨h1, h2.differentiableAt (by norm_num)⟩

private lemma deriv_of_contDiffAt_three {P : ℝ → ℂ} {θ : ℝ} (hP : ContDiffAt ℝ 3 P θ) :
    DifferentiableAt ℝ P θ ∧ DifferentiableAt ℝ (deriv P) θ ∧
      DifferentiableAt ℝ (deriv (deriv P)) θ := by
  have ⟨h1, h2⟩ := deriv_of_contDiffAt_two (hP.of_le (by norm_num))
  have hd1 : ContDiffAt ℝ 2 (deriv P) θ := hP.derivWithin (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv P)) θ := hd1.derivWithin (by norm_num)
  exact ⟨h1, h2, hd2.differentiableAt (by norm_num)⟩

private lemma eventually_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ∀ᶠ t in nhds θ, Real.sin t ≠ 0 :=
  Real.continuous_sin.continuousAt.eventually_ne hsin

@[expose] public section

/-! ### 1. Azimuthal operators and eigenfunctions -/

/-- The quantum azimuthal angular momentum operator `L_z = -i ∂_φ` on `f : ℝ → ℂ`. -/
noncomputable def lzOp (f : ℝ → ℂ) (φ : ℝ) : ℂ := -Complex.I * deriv f φ

lemma lzOp_def (f : ℝ → ℂ) (φ : ℝ) : lzOp f φ = -Complex.I * deriv f φ := rfl

/-- The squared azimuthal angular momentum operator `L_z^2 = -∂_{φφ}` on `f : ℝ → ℂ`. -/
noncomputable def lzSqOp (f : ℝ → ℂ) (φ : ℝ) : ℂ := -deriv (deriv f) φ

lemma lzSqOp_def (f : ℝ → ℂ) (φ : ℝ) : lzSqOp f φ = -deriv (deriv f) φ := rfl

/-- The azimuthal ladder multiplication operator `f ↦ e^{i s φ} f(φ)` for `s : ℤ`. -/
noncomputable def phiLadderOp (s : ℤ) (f : ℝ → ℂ) (φ : ℝ) : ℂ :=
  Complex.exp ((s : ℂ) * Complex.I * φ) * f φ

lemma phiLadderOp_def (s : ℤ) (f : ℝ → ℂ) (φ : ℝ) :
    phiLadderOp s f φ = Complex.exp ((s : ℂ) * Complex.I * φ) * f φ := rfl

/-- The azimuthal raising ladder operator `Λ^+_φ = e^{i φ}` acting by multiplication. -/
noncomputable def phiRaiseOp (f : ℝ → ℂ) (φ : ℝ) : ℂ := phiLadderOp 1 f φ

lemma phiRaiseOp_def (f : ℝ → ℂ) (φ : ℝ) : phiRaiseOp f φ = phiLadderOp 1 f φ := rfl

@[simp] lemma phiRaiseOp_apply (f : ℝ → ℂ) (φ : ℝ) :
    phiRaiseOp f φ = Complex.exp (Complex.I * φ) * f φ := by
  simp [phiRaiseOp_def, phiLadderOp_def]

/-- The azimuthal lowering ladder operator `Λ^-_φ = e^{-i φ}` acting by multiplication. -/
noncomputable def phiLowerOp (f : ℝ → ℂ) (φ : ℝ) : ℂ := phiLadderOp (-1) f φ

lemma phiLowerOp_def (f : ℝ → ℂ) (φ : ℝ) : phiLowerOp f φ = phiLadderOp (-1) f φ := rfl

@[simp] lemma phiLowerOp_apply (f : ℝ → ℂ) (φ : ℝ) :
    phiLowerOp f φ = Complex.exp (-(Complex.I * φ)) * f φ := by
  simp [phiLowerOp_def, phiLadderOp_def]

/-- The azimuthal eigenfunction `φ_m(φ) = e^{i m φ}` for `m : ℤ`. -/
noncomputable def phiEigen (m : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * Complex.I * φ)

lemma phiEigen_def (m : ℤ) (φ : ℝ) :
    phiEigen m φ = Complex.exp ((m : ℂ) * Complex.I * φ) := rfl

@[simp] lemma phiEigen_zero (φ : ℝ) : phiEigen 0 φ = 1 := by simp [phiEigen_def]

@[simp] lemma phiEigen_apply_zero (m : ℤ) : phiEigen m 0 = 1 := by simp [phiEigen_def]

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (φ : ℂ))) φ := by
  have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) φ :=
    (hasDerivAt_id φ).ofReal_comp
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c φ := by
    simpa using hof.const_mul c
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_phiEigen (m : ℤ) (φ : ℝ) :
    HasDerivAt (phiEigen m) ((m : ℂ) * Complex.I * phiEigen m φ) φ := by
  have hfun : phiEigen m = fun t : ℝ ↦ Complex.exp (((m : ℂ) * Complex.I) * (t : ℂ)) := by
    funext t
    exact phiEigen_def m t
  rw [hfun]
  exact hasDerivAt_cexp_const_mul ((m : ℂ) * Complex.I) φ

/-- The derivative of `phiEigen m` is `i m φ_m`. -/
@[simp] lemma deriv_phiEigen (m : ℤ) (φ : ℝ) :
    deriv (phiEigen m) φ = (m : ℂ) * Complex.I * phiEigen m φ :=
  (hasDerivAt_phiEigen m φ).deriv

/-- `phiEigen m` is an eigenfunction of `lzOp` with eigenvalue `m`. -/
theorem lzOp_phiEigen (m : ℤ) (φ : ℝ) :
    lzOp (phiEigen m) φ = (m : ℂ) * phiEigen m φ := by
  rw [lzOp_def, deriv_phiEigen]
  calc
    -Complex.I * ((m : ℂ) * Complex.I * phiEigen m φ)
        = (-(Complex.I * Complex.I)) * (m : ℂ) * phiEigen m φ := by ring
    _ = (m : ℂ) * phiEigen m φ := by simp

/-- `phiEigen m` is an eigenfunction of `lzSqOp` with eigenvalue `m^2`. -/
theorem lzSqOp_phiEigen (m : ℤ) (φ : ℝ) :
    lzSqOp (phiEigen m) φ = (m : ℂ) ^ 2 * phiEigen m φ := by
  have hderiv : deriv (phiEigen m) = fun t ↦ (m : ℂ) * Complex.I * phiEigen m t := by
    funext t
    exact deriv_phiEigen m t
  rw [lzSqOp_def, hderiv]
  have h2 : deriv (fun t ↦ (m : ℂ) * Complex.I * phiEigen m t) φ =
      (m : ℂ) * Complex.I * ((m : ℂ) * Complex.I * phiEigen m φ) :=
    ((hasDerivAt_phiEigen m φ).const_mul ((m : ℂ) * Complex.I)).deriv
  rw [h2]
  calc
    -((m : ℂ) * Complex.I * ((m : ℂ) * Complex.I * phiEigen m φ))
        = (-(Complex.I * Complex.I)) * (m : ℂ) ^ 2 * phiEigen m φ := by ring
    _ = (m : ℂ) ^ 2 * phiEigen m φ := by simp

/-- `phiRaiseOp` raises `phiEigen m` to `phiEigen (m + 1)`. -/
theorem phiRaiseOp_phiEigen (m : ℤ) (φ : ℝ) :
    phiRaiseOp (phiEigen m) φ = phiEigen (m + 1) φ := by
  rw [phiRaiseOp_apply, phiEigen_def, phiEigen_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `phiLowerOp` lowers `phiEigen m` to `phiEigen (m - 1)`. -/
theorem phiLowerOp_phiEigen (m : ℤ) (φ : ℝ) :
    phiLowerOp (phiEigen m) φ = phiEigen (m - 1) φ := by
  rw [phiLowerOp_apply, phiEigen_def, phiEigen_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Commutation relation `[L_z, Λ^+_φ] = Λ^+_φ` on any function differentiable at `φ`. -/
theorem comm_lzOp_phiRaiseOp {f : ℝ → ℂ} {φ : ℝ} (hf : DifferentiableAt ℝ f φ) :
    lzOp (phiRaiseOp f) φ - phiRaiseOp (lzOp f) φ = phiRaiseOp f φ := by
  have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (φ : ℂ))) φ :=
    hasDerivAt_cexp_const_mul Complex.I φ
  have hmul : HasDerivAt (phiRaiseOp f)
      (Complex.I * Complex.exp (Complex.I * (φ : ℂ)) * f φ +
        Complex.exp (Complex.I * (φ : ℂ)) * deriv f φ) φ := by
    have hfun : phiRaiseOp f = fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) * f t := by
      funext t
      exact phiRaiseOp_apply f t
    rw [hfun]
    exact he.mul hf.hasDerivAt
  rw [lzOp_def, hmul.deriv, phiRaiseOp_apply, lzOp_def, phiRaiseOp_apply]
  calc
    -Complex.I * (Complex.I * Complex.exp (Complex.I * ↑φ) * f φ +
        Complex.exp (Complex.I * ↑φ) * deriv f φ) -
      Complex.exp (Complex.I * ↑φ) * (-Complex.I * deriv f φ)
        = (-(Complex.I * Complex.I)) * (Complex.exp (Complex.I * ↑φ) * f φ) := by ring
    _ = Complex.exp (Complex.I * ↑φ) * f φ := by simp

/-- Commutation relation `[L_z, Λ^-_φ] = -Λ^-_φ` on any function differentiable at `φ`. -/
theorem comm_lzOp_phiLowerOp {f : ℝ → ℂ} {φ : ℝ} (hf : DifferentiableAt ℝ f φ) :
    lzOp (phiLowerOp f) φ - phiLowerOp (lzOp f) φ = -phiLowerOp f φ := by
  have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ))))
      (-Complex.I * Complex.exp (-(Complex.I * (φ : ℂ)))) φ := by
    simpa [neg_mul] using hasDerivAt_cexp_const_mul (-Complex.I) φ
  have hmul : HasDerivAt (phiLowerOp f)
      (-Complex.I * Complex.exp (-(Complex.I * (φ : ℂ))) * f φ +
        Complex.exp (-(Complex.I * (φ : ℂ))) * deriv f φ) φ := by
    have hfun : phiLowerOp f = fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ))) * f t := by
      funext t
      exact phiLowerOp_apply f t
    rw [hfun]
    exact he.mul hf.hasDerivAt
  rw [lzOp_def, hmul.deriv, phiLowerOp_apply, lzOp_def, phiLowerOp_apply]
  calc
    -Complex.I * (-Complex.I * Complex.exp (-(Complex.I * ↑φ)) * f φ +
        Complex.exp (-(Complex.I * ↑φ)) * deriv f φ) -
      Complex.exp (-(Complex.I * ↑φ)) * (-Complex.I * deriv f φ)
        = (Complex.I * Complex.I) * (Complex.exp (-(Complex.I * ↑φ)) * f φ) := by ring
    _ = -(Complex.exp (-(Complex.I * ↑φ)) * f φ) := by simp

/-! ### 2. Reduced polar operators and shift factorizations -/

/-- The reduced polar total angular momentum operator
`L_m^2(θ) = -∂_{θθ} - cot(θ) ∂_θ + m^2 / sin^2(θ)`. -/
noncomputable def lSqReducedOp (m : ℂ) (P : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -deriv (deriv P) θ - (Real.cos θ / Real.sin θ : ℂ) * deriv P θ +
    m ^ 2 / (Real.sin θ : ℂ) ^ 2 * P θ

/-- Definitional expansion of `lSqReducedOp`. -/
lemma lSqReducedOp_def (m : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    lSqReducedOp m P θ = -deriv (deriv P) θ - (Real.cos θ / Real.sin θ : ℂ) * deriv P θ +
      m ^ 2 / (Real.sin θ : ℂ) ^ 2 * P θ := rfl

/-- The reduced polar lowering shift operator `Σ^-_{θ,m} = -∂_θ - m cot(θ)`. -/
noncomputable def thetaShiftMinusOp (m : ℂ) (P : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -deriv P θ - m * (Real.cos θ / Real.sin θ : ℂ) * P θ

/-- Definitional expansion of `thetaShiftMinusOp`. -/
lemma thetaShiftMinusOp_def (m : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaShiftMinusOp m P θ = -deriv P θ - m * (Real.cos θ / Real.sin θ : ℂ) * P θ := rfl

/-- The reduced polar raising shift operator `Σ^+_{θ,m} = ∂_θ - (m - 1) cot(θ)`. -/
noncomputable def thetaShiftPlusOp (m : ℂ) (P : ℝ → ℂ) (θ : ℝ) : ℂ :=
  deriv P θ - (m - 1) * (Real.cos θ / Real.sin θ : ℂ) * P θ

/-- Definitional expansion of `thetaShiftPlusOp`. -/
lemma thetaShiftPlusOp_def (m : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaShiftPlusOp m P θ = deriv P θ - (m - 1) * (Real.cos θ / Real.sin θ : ℂ) * P θ := rfl

/-- Whenever `cos θ ≠ 0`, `cos θ / sin θ = 1 / tan θ` in `ℂ`. -/
theorem cot_eq_inv_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (Real.cos θ : ℂ) / (Real.sin θ : ℂ) = 1 / (Real.tan θ : ℂ) := by
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  by_cases hsin : Real.sin θ = 0
  · simp [hsin]
  · have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    field_simp [hcosC, hsinC]

private lemma deriv_thetaShiftPlusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 2 P θ) :
    HasDerivAt (thetaShiftPlusOp m P)
      (deriv (deriv P) θ + (m - 1) / (Real.sin θ : ℂ) ^ 2 * P θ -
        (m - 1) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * deriv P θ) θ := by
  obtain ⟨hP1, hP2⟩ := deriv_of_contDiffAt_two hP
  have hcot := hasDerivAt_ofReal_cot hsin
  have hterm : HasDerivAt
      (fun t ↦ (m - 1) * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * P t)
      (((m - 1) * (-(1 / (Real.sin θ : ℂ) ^ 2))) * P θ +
        (m - 1) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * deriv P θ) θ :=
    (hcot.const_mul (m - 1)).mul hP1.hasDerivAt
  have hsub := hP2.hasDerivAt.sub hterm
  have hfun : thetaShiftPlusOp m P =
      fun t ↦ deriv P t - (m - 1) * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * P t := by
    funext t
    exact thetaShiftPlusOp_def m P t
  rw [hfun]
  convert hsub using 1
  ring

private lemma deriv_thetaShiftMinusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 2 P θ) :
    HasDerivAt (thetaShiftMinusOp m P)
      (-deriv (deriv P) θ + m / (Real.sin θ : ℂ) ^ 2 * P θ -
        m * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * deriv P θ) θ := by
  obtain ⟨hP1, hP2⟩ := deriv_of_contDiffAt_two hP
  have hcot := hasDerivAt_ofReal_cot hsin
  have hterm : HasDerivAt
      (fun t ↦ m * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * P t)
      ((m * (-(1 / (Real.sin θ : ℂ) ^ 2))) * P θ +
        m * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * deriv P θ) θ :=
    (hcot.const_mul m).mul hP1.hasDerivAt
  have hsub := hP2.hasDerivAt.neg.sub hterm
  have hfun : thetaShiftMinusOp m P =
      fun t ↦ -deriv P t - m * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * P t := by
    funext t
    exact thetaShiftMinusOp_def m P t
  rw [hfun]
  convert hsub using 1
  ring

/-- Factorization identity `Σ^-_{θ,m} Σ^+_{θ,m} = L^2_{m-1}(θ) - m (m - 1)`. -/
theorem thetaShiftMinusOp_comp_thetaShiftPlusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 2 P θ) :
    thetaShiftMinusOp m (thetaShiftPlusOp m P) θ =
      lSqReducedOp (m - 1) P θ - m * (m - 1) * P θ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [thetaShiftMinusOp_def, (deriv_thetaShiftPlusOp m hsin hP).deriv, thetaShiftPlusOp_def,
    lSqReducedOp_def]
  field_simp [hsinC]
  linear_combination m * (m - 1) * P θ * hpyth

/-- Factorization identity `Σ^+_{θ,m} Σ^-_{θ,m} = L^2_m(θ) - m (m - 1)`. -/
theorem thetaShiftPlusOp_comp_thetaShiftMinusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 2 P θ) :
    thetaShiftPlusOp m (thetaShiftMinusOp m P) θ =
      lSqReducedOp m P θ - m * (m - 1) * P θ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [thetaShiftPlusOp_def, (deriv_thetaShiftMinusOp m hsin hP).deriv, thetaShiftMinusOp_def,
    lSqReducedOp_def]
  field_simp [hsinC]
  linear_combination m * (m - 1) * P θ * hpyth

private lemma contDiffAt_thetaShiftPlusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    ContDiffAt ℝ 2 (thetaShiftPlusOp m P) θ := by
  have hfun : thetaShiftPlusOp m P =
      fun t ↦ deriv P t - (m - 1) * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * P t := by
    funext t
    exact thetaShiftPlusOp_def m P t
  rw [hfun]
  have hd : ContDiffAt ℝ 2 (deriv P) θ := hP.derivWithin (by norm_num)
  have hP2 : ContDiffAt ℝ 2 P θ := hP.of_le (by norm_num)
  exact hd.sub ((contDiffAt_const.mul (contDiffAt_ofReal_cot hsin 2)).mul hP2)

private lemma contDiffAt_thetaShiftMinusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    ContDiffAt ℝ 2 (thetaShiftMinusOp m P) θ := by
  have hfun : thetaShiftMinusOp m P =
      fun t ↦ -deriv P t - m * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * P t := by
    funext t
    exact thetaShiftMinusOp_def m P t
  rw [hfun]
  have hd : ContDiffAt ℝ 2 (deriv P) θ := hP.derivWithin (by norm_num)
  have hP2 : ContDiffAt ℝ 2 P θ := hP.of_le (by norm_num)
  exact hd.neg.sub ((contDiffAt_const.mul (contDiffAt_ofReal_cot hsin 2)).mul hP2)

private lemma thetaShiftPlusOp_congr {m : ℂ} {f g : ℝ → ℂ} {θ : ℝ}
    (hfg : f =ᶠ[nhds θ] g) :
    thetaShiftPlusOp m f θ = thetaShiftPlusOp m g θ := by
  rw [thetaShiftPlusOp_def, thetaShiftPlusOp_def, hfg.deriv_eq, hfg.eq_of_nhds]

private lemma thetaShiftMinusOp_congr {m : ℂ} {f g : ℝ → ℂ} {θ : ℝ}
    (hfg : f =ᶠ[nhds θ] g) :
    thetaShiftMinusOp m f θ = thetaShiftMinusOp m g θ := by
  rw [thetaShiftMinusOp_def, thetaShiftMinusOp_def, hfg.deriv_eq, hfg.eq_of_nhds]

private lemma thetaShiftPlusOp_add_const_mul (m c : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaShiftPlusOp m (fun t ↦ f t + c * g t) θ =
      thetaShiftPlusOp m f θ + c * thetaShiftPlusOp m g θ := by
  have hsum : HasDerivAt (fun t ↦ f t + c * g t) (deriv f θ + c * deriv g θ) θ :=
    hf.hasDerivAt.add (hg.hasDerivAt.const_mul c)
  rw [thetaShiftPlusOp_def, hsum.deriv, thetaShiftPlusOp_def, thetaShiftPlusOp_def]
  ring

private lemma thetaShiftMinusOp_add_const_mul (m c : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaShiftMinusOp m (fun t ↦ f t + c * g t) θ =
      thetaShiftMinusOp m f θ + c * thetaShiftMinusOp m g θ := by
  have hsum : HasDerivAt (fun t ↦ f t + c * g t) (deriv f θ + c * deriv g θ) θ :=
    hf.hasDerivAt.add (hg.hasDerivAt.const_mul c)
  rw [thetaShiftMinusOp_def, hsum.deriv, thetaShiftMinusOp_def, thetaShiftMinusOp_def]
  ring

/-- Intertwining identity `L^2_m(θ) Σ^+_{θ,m} = Σ^+_{θ,m} L^2_{m-1}(θ)`. -/
theorem intertwine_lSqReducedOp_thetaShiftPlusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    lSqReducedOp m (thetaShiftPlusOp m P) θ =
      thetaShiftPlusOp m (lSqReducedOp (m - 1) P) θ := by
  have hP2_ev : ∀ᶠ t in nhds θ, ContDiffAt ℝ 2 P t :=
    (hP.of_le (by norm_num)).eventually (by norm_num)
  have hev : lSqReducedOp (m - 1) P =ᶠ[nhds θ]
      fun t ↦ thetaShiftMinusOp m (thetaShiftPlusOp m P) t + m * (m - 1) * P t := by
    filter_upwards [eventually_sin_ne_zero hsin, hP2_ev] with t ht hPt
    linear_combination -(thetaShiftMinusOp_comp_thetaShiftPlusOp m ht hPt)
  have hSP2 := contDiffAt_thetaShiftPlusOp m hsin hP
  have hSMSP := (deriv_thetaShiftMinusOp m hsin hSP2).differentiableAt
  have hP1 := hP.differentiableAt (by norm_num)
  calc
    lSqReducedOp m (thetaShiftPlusOp m P) θ
        = thetaShiftPlusOp m (thetaShiftMinusOp m (thetaShiftPlusOp m P)) θ +
            m * (m - 1) * thetaShiftPlusOp m P θ := by
          linear_combination -(thetaShiftPlusOp_comp_thetaShiftMinusOp m hsin hSP2)
    _ = thetaShiftPlusOp m
          (fun t ↦ thetaShiftMinusOp m (thetaShiftPlusOp m P) t + m * (m - 1) * P t) θ := by
          rw [thetaShiftPlusOp_add_const_mul m (m * (m - 1)) hSMSP hP1]
    _ = thetaShiftPlusOp m (lSqReducedOp (m - 1) P) θ :=
          thetaShiftPlusOp_congr hev.symm

/-- Intertwining identity `Σ^-_{θ,m} L^2_m(θ) = L^2_{m-1}(θ) Σ^-_{θ,m}`. -/
theorem intertwine_thetaShiftMinusOp_lSqReducedOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    thetaShiftMinusOp m (lSqReducedOp m P) θ =
      lSqReducedOp (m - 1) (thetaShiftMinusOp m P) θ := by
  have hP2_ev : ∀ᶠ t in nhds θ, ContDiffAt ℝ 2 P t :=
    (hP.of_le (by norm_num)).eventually (by norm_num)
  have hev : lSqReducedOp m P =ᶠ[nhds θ]
      fun t ↦ thetaShiftPlusOp m (thetaShiftMinusOp m P) t + m * (m - 1) * P t := by
    filter_upwards [eventually_sin_ne_zero hsin, hP2_ev] with t ht hPt
    linear_combination -(thetaShiftPlusOp_comp_thetaShiftMinusOp m ht hPt)
  have hSM2 := contDiffAt_thetaShiftMinusOp m hsin hP
  have hSPSM := (deriv_thetaShiftPlusOp m hsin hSM2).differentiableAt
  have hP1 := hP.differentiableAt (by norm_num)
  calc
    thetaShiftMinusOp m (lSqReducedOp m P) θ
        = thetaShiftMinusOp m
            (fun t ↦ thetaShiftPlusOp m (thetaShiftMinusOp m P) t + m * (m - 1) * P t) θ :=
          thetaShiftMinusOp_congr hev
    _ = thetaShiftMinusOp m (thetaShiftPlusOp m (thetaShiftMinusOp m P)) θ +
          m * (m - 1) * thetaShiftMinusOp m P θ := by
          rw [thetaShiftMinusOp_add_const_mul m (m * (m - 1)) hSPSM hP1]
    _ = lSqReducedOp (m - 1) (thetaShiftMinusOp m P) θ := by
          linear_combination thetaShiftMinusOp_comp_thetaShiftPlusOp m hsin hSM2

private lemma thetaShiftPlusOp_sub (m : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaShiftPlusOp m (fun t ↦ f t - g t) θ =
      thetaShiftPlusOp m f θ - thetaShiftPlusOp m g θ := by
  have hsub : HasDerivAt (fun t ↦ f t - g t) (deriv f θ - deriv g θ) θ :=
    hf.hasDerivAt.sub hg.hasDerivAt
  rw [thetaShiftPlusOp_def, hsub.deriv, thetaShiftPlusOp_def, thetaShiftPlusOp_def]
  ring

private lemma diffAt_lSqReducedOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    DifferentiableAt ℝ (lSqReducedOp m P) θ := by
  have hfun : lSqReducedOp m P =
      fun t ↦ -deriv (deriv P) t - ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * deriv P t +
        m ^ 2 / (Real.sin t : ℂ) ^ 2 * P t := by
    funext t
    exact lSqReducedOp_def m P t
  rw [hfun]
  obtain ⟨hP1, hP2, hP3⟩ := deriv_of_contDiffAt_three hP
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hcot := (hasDerivAt_ofReal_cot hsin).differentiableAt
  have hinv := (differentiableAt_const (m ^ 2)).div
    ((hasDerivAt_ofReal_sin θ).differentiableAt.pow 2) (pow_ne_zero 2 hsinC)
  exact (hP3.neg.sub (hcot.mul hP2)).add (hinv.mul hP1)

/-- Commutator form of the raising shift intertwining identity:
`[L^2_m(θ), Σ^+_{θ,m}] = Σ^+_{θ,m} (L^2_{m-1}(θ) - L^2_m(θ))`. -/
theorem comm_lSqReducedOp_thetaShiftPlusOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    lSqReducedOp m (thetaShiftPlusOp m P) θ - thetaShiftPlusOp m (lSqReducedOp m P) θ =
      thetaShiftPlusOp m (fun t ↦ lSqReducedOp (m - 1) P t - lSqReducedOp m P t) θ := by
  rw [intertwine_lSqReducedOp_thetaShiftPlusOp m hsin hP,
    thetaShiftPlusOp_sub m (diffAt_lSqReducedOp (m - 1) hsin hP)
      (diffAt_lSqReducedOp m hsin hP)]

/-- Commutator form of the lowering shift intertwining identity:
`[Σ^-_{θ,m}, L^2_m(θ)] = (L^2_{m-1}(θ) - L^2_m(θ)) Σ^-_{θ,m}`. -/
theorem comm_thetaShiftMinusOp_lSqReducedOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    thetaShiftMinusOp m (lSqReducedOp m P) θ - lSqReducedOp m (thetaShiftMinusOp m P) θ =
      lSqReducedOp (m - 1) (thetaShiftMinusOp m P) θ -
        lSqReducedOp m (thetaShiftMinusOp m P) θ := by
  rw [intertwine_thetaShiftMinusOp_lSqReducedOp m hsin hP]

/-! ### 3. Full two-variable angular operators, separation, and commutation -/

/-- The full two-variable total angular momentum operator
`L^2(θ, φ) = -∂_{θθ} - cot(θ) ∂_θ - (1 / sin^2 θ) ∂_{φφ}`. -/
noncomputable def lSqAngularOp (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -deriv (fun t ↦ deriv (fun u ↦ Φ u φ) t) θ -
    (Real.cos θ / Real.sin θ : ℂ) * deriv (fun t ↦ Φ t φ) θ -
    (1 / (Real.sin θ : ℂ) ^ 2) * deriv (fun p ↦ deriv (fun q ↦ Φ θ q) p) φ

/-- Definitional expansion of `lSqAngularOp`. -/
lemma lSqAngularOp_def (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    lSqAngularOp Φ θ φ =
      -deriv (fun t ↦ deriv (fun u ↦ Φ u φ) t) θ -
        (Real.cos θ / Real.sin θ : ℂ) * deriv (fun t ↦ Φ t φ) θ -
        (1 / (Real.sin θ : ℂ) ^ 2) * deriv (fun p ↦ deriv (fun q ↦ Φ θ q) p) φ := rfl

/-- The full two-variable azimuthal angular momentum operator `L_z(θ, φ) = -i ∂_φ`. -/
noncomputable def lzAngularOp (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -Complex.I * deriv (fun p ↦ Φ θ p) φ

/-- Definitional expansion of `lzAngularOp`. -/
lemma lzAngularOp_def (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    lzAngularOp Φ θ φ = -Complex.I * deriv (fun p ↦ Φ θ p) φ := rfl

/-- The raising angular symmetry operator
`L^+_{θ,φ} = e^{i φ} (∂_θ + i cot(θ) ∂_φ)`. -/
noncomputable def angSymPlusOp (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * φ) *
    (deriv (fun t ↦ Φ t φ) θ +
      Complex.I * (Real.cos θ / Real.sin θ : ℂ) * deriv (fun p ↦ Φ θ p) φ)

/-- Definitional expansion of `angSymPlusOp`. -/
lemma angSymPlusOp_def (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angSymPlusOp Φ θ φ = Complex.exp (Complex.I * φ) *
      (deriv (fun t ↦ Φ t φ) θ +
        Complex.I * (Real.cos θ / Real.sin θ : ℂ) * deriv (fun p ↦ Φ θ p) φ) := rfl

/-- The lowering angular symmetry operator
`L^-_{θ,φ} = e^{-i φ} (-∂_θ + i cot(θ) ∂_φ)`. -/
noncomputable def angSymMinusOp (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * φ) *
    (-deriv (fun t ↦ Φ t φ) θ +
      Complex.I * (Real.cos θ / Real.sin θ : ℂ) * deriv (fun p ↦ Φ θ p) φ)

/-- Definitional expansion of `angSymMinusOp`. -/
lemma angSymMinusOp_def (Φ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angSymMinusOp Φ θ φ = Complex.exp (-Complex.I * φ) *
      (-deriv (fun t ↦ Φ t φ) θ +
        Complex.I * (Real.cos θ / Real.sin θ : ℂ) * deriv (fun p ↦ Φ θ p) φ) := rfl

private lemma deriv_mul_const_right (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (fun t ↦ f t * c) x = deriv f x * c := by
  have hfun : (fun t ↦ f t * c) = fun t ↦ c * f t := by
    funext t
    ring
  rw [hfun, deriv_const_mul_field, mul_comm]

/-- Separation of `lSqAngularOp` on a product `P(θ) φ_m(φ)`. -/
theorem lSqAngularOp_sep (m : ℤ) (P : ℝ → ℂ) (θ φ : ℝ) :
    lSqAngularOp (fun t p ↦ P t * phiEigen m p) θ φ =
      lSqReducedOp m P θ * phiEigen m φ := by
  rw [lSqAngularOp_def, lSqReducedOp_def]
  have hd1 : (fun t ↦ deriv (fun u ↦ P u * phiEigen m φ) t) =
      fun t ↦ deriv P t * phiEigen m φ := by
    funext t
    exact deriv_mul_const_right P (phiEigen m φ) t
  have hd2 : deriv (fun t ↦ deriv (fun u ↦ P u * phiEigen m φ) t) θ =
      deriv (deriv P) θ * phiEigen m φ := by
    rw [hd1, deriv_mul_const_right]
  have hp1 : (fun p ↦ deriv (fun q ↦ P θ * phiEigen m q) p) =
      fun p ↦ P θ * ((m : ℂ) * Complex.I * phiEigen m p) := by
    funext p
    rw [deriv_const_mul_field, deriv_phiEigen]
  have hp2 : deriv (fun p ↦ deriv (fun q ↦ P θ * phiEigen m q) p) φ =
      P θ * ((m : ℂ) * Complex.I * ((m : ℂ) * Complex.I * phiEigen m φ)) := by
    rw [hp1]
    have hfun : (fun p ↦ P θ * ((m : ℂ) * Complex.I * phiEigen m p)) =
        fun p ↦ (P θ * ((m : ℂ) * Complex.I)) * phiEigen m p := by
      funext p
      ring
    rw [hfun, deriv_const_mul_field, deriv_phiEigen]
    ring
  rw [hd2, deriv_mul_const_right, hp2]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination -(1 / (Real.sin θ : ℂ) ^ 2) * P θ * (m : ℂ) ^ 2 * phiEigen m φ * hI2

/-- Separation of `lzAngularOp` on a product `P(θ) φ_m(φ)`. -/
theorem lzAngularOp_sep (m : ℤ) (P : ℝ → ℂ) (θ φ : ℝ) :
    lzAngularOp (fun t p ↦ P t * phiEigen m p) θ φ =
      (m : ℂ) * (P θ * phiEigen m φ) := by
  rw [lzAngularOp_def, deriv_const_mul_field, deriv_phiEigen]
  calc
    -Complex.I * (P θ * ((m : ℂ) * Complex.I * phiEigen m φ))
        = (-(Complex.I * Complex.I)) * ((m : ℂ) * (P θ * phiEigen m φ)) := by ring
    _ = (m : ℂ) * (P θ * phiEigen m φ) := by simp

/-- Separation of `angSymMinusOp` on a product `P(θ) φ_m(φ)`. -/
theorem angSymMinusOp_sep (m : ℤ) (P : ℝ → ℂ) (θ φ : ℝ) :
    angSymMinusOp (fun t p ↦ P t * phiEigen m p) θ φ =
      thetaShiftMinusOp m P θ * phiEigen (m - 1) φ := by
  rw [angSymMinusOp_def, thetaShiftMinusOp_def, deriv_mul_const_right, deriv_const_mul_field,
    deriv_phiEigen]
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * phiEigen m φ = phiEigen (m - 1) φ := by
    simpa [phiLowerOp_apply, neg_mul] using phiLowerOp_phiEigen m φ
  calc
    Complex.exp (-Complex.I * (φ : ℂ)) *
        (-(deriv P θ * phiEigen m φ) +
          Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
            (P θ * ((m : ℂ) * Complex.I * phiEigen m φ)))
        = (-deriv P θ + (Complex.I * Complex.I) * (m : ℂ) *
            ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * P θ) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * phiEigen m φ) := by ring
    _ = (-deriv P θ - (m : ℂ) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * P θ) *
          phiEigen (m - 1) φ := by
          rw [Complex.I_mul_I, hexp]
          ring

/-- Separation of `angSymPlusOp` on a product `P(θ) φ_{m-1}(φ)`. -/
theorem angSymPlusOp_sep (m : ℤ) (P : ℝ → ℂ) (θ φ : ℝ) :
    angSymPlusOp (fun t p ↦ P t * phiEigen (m - 1) p) θ φ =
      thetaShiftPlusOp m P θ * phiEigen m φ := by
  rw [angSymPlusOp_def, thetaShiftPlusOp_def, deriv_mul_const_right, deriv_const_mul_field,
    deriv_phiEigen]
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) * phiEigen (m - 1) φ = phiEigen m φ := by
    simpa [phiRaiseOp_apply] using phiRaiseOp_phiEigen (m - 1) φ
  calc
    Complex.exp (Complex.I * (φ : ℂ)) *
        (deriv P θ * phiEigen (m - 1) φ +
          Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
            (P θ * ((((m - 1 : ℤ) : ℂ)) * Complex.I * phiEigen (m - 1) φ)))
        = (deriv P θ + (Complex.I * Complex.I) * (((m - 1 : ℤ) : ℂ)) *
            ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * P θ) *
            (Complex.exp (Complex.I * (φ : ℂ)) * phiEigen (m - 1) φ) := by ring
    _ = (deriv P θ - ((m : ℂ) - 1) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * P θ) *
          phiEigen m φ := by
          rw [Complex.I_mul_I, hexp]
          push_cast
          ring

/-- Commutation `[L^2, L^+_{θ,φ}] = 0` on separated `C^3` products `P(θ) φ_m(φ)`. -/
theorem comm_lSqAngularOp_angSymPlusOp_sep (m : ℤ) {P : ℝ → ℂ} {θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    lSqAngularOp (angSymPlusOp (fun t p ↦ P t * phiEigen m p)) θ φ -
      angSymPlusOp (lSqAngularOp (fun t p ↦ P t * phiEigen m p)) θ φ = 0 := by
  have h1 : angSymPlusOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ thetaShiftPlusOp (m + 1 : ℤ) P t * phiEigen (m + 1) p := by
    funext t p
    simpa [add_sub_cancel_right] using angSymPlusOp_sep (m + 1) P t p
  have h2 : lSqAngularOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ lSqReducedOp m P t * phiEigen m p := by
    funext t p
    exact lSqAngularOp_sep m P t p
  rw [h1, h2, lSqAngularOp_sep]
  have h3 : angSymPlusOp (fun t p ↦ lSqReducedOp m P t * phiEigen m p) θ φ =
      thetaShiftPlusOp (m + 1 : ℤ) (lSqReducedOp m P) θ * phiEigen (m + 1) φ := by
    simpa [add_sub_cancel_right] using angSymPlusOp_sep (m + 1) (lSqReducedOp m P) θ φ
  rw [h3]
  have hint := intertwine_lSqReducedOp_thetaShiftPlusOp ((m + 1 : ℤ) : ℂ) hsin hP
  have hcast : (((m + 1 : ℤ) : ℂ) - 1) = (m : ℂ) := by push_cast; ring
  rw [hcast] at hint
  rw [hint, sub_self]

/-- Commutation `[L^2, L^-_{θ,φ}] = 0` on separated `C^3` products `P(θ) φ_m(φ)`. -/
theorem comm_lSqAngularOp_angSymMinusOp_sep (m : ℤ) {P : ℝ → ℂ} {θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    lSqAngularOp (angSymMinusOp (fun t p ↦ P t * phiEigen m p)) θ φ -
      angSymMinusOp (lSqAngularOp (fun t p ↦ P t * phiEigen m p)) θ φ = 0 := by
  have h1 : angSymMinusOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ thetaShiftMinusOp m P t * phiEigen (m - 1) p := by
    funext t p
    exact angSymMinusOp_sep m P t p
  have h2 : lSqAngularOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ lSqReducedOp m P t * phiEigen m p := by
    funext t p
    exact lSqAngularOp_sep m P t p
  rw [h1, h2, lSqAngularOp_sep, angSymMinusOp_sep]
  have hint := intertwine_thetaShiftMinusOp_lSqReducedOp (m : ℂ) hsin hP
  have hcast : ((m - 1 : ℤ) : ℂ) = (m : ℂ) - 1 := by push_cast; ring
  rw [hcast, ← hint, sub_self]

/-- Commutation `[L_z, L^+_{θ,φ}] = L^+_{θ,φ}` on separated products `P(θ) φ_m(φ)`. -/
theorem comm_lzAngularOp_angSymPlusOp_sep (m : ℤ) (P : ℝ → ℂ) (θ φ : ℝ) :
    lzAngularOp (angSymPlusOp (fun t p ↦ P t * phiEigen m p)) θ φ -
      angSymPlusOp (lzAngularOp (fun t p ↦ P t * phiEigen m p)) θ φ =
      angSymPlusOp (fun t p ↦ P t * phiEigen m p) θ φ := by
  have h1 : angSymPlusOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ thetaShiftPlusOp (m + 1 : ℤ) P t * phiEigen (m + 1) p := by
    funext t p
    simpa [add_sub_cancel_right] using angSymPlusOp_sep (m + 1) P t p
  have h2 : lzAngularOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ ((m : ℂ) * P t) * phiEigen m p := by
    funext t p
    rw [lzAngularOp_sep, mul_assoc]
  rw [h1, h2, lzAngularOp_sep]
  have h3 : angSymPlusOp (fun t p ↦ ((m : ℂ) * P t) * phiEigen m p) θ φ =
      thetaShiftPlusOp (m + 1 : ℤ) (fun t ↦ (m : ℂ) * P t) θ * phiEigen (m + 1) φ := by
    simpa [add_sub_cancel_right] using angSymPlusOp_sep (m + 1) (fun t ↦ (m : ℂ) * P t) θ φ
  rw [h3]
  have hlin : thetaShiftPlusOp (m + 1 : ℤ) (fun t ↦ (m : ℂ) * P t) θ =
      (m : ℂ) * thetaShiftPlusOp (m + 1 : ℤ) P θ := by
    rw [thetaShiftPlusOp_def, thetaShiftPlusOp_def, deriv_const_mul_field]
    ring
  rw [hlin]
  push_cast
  ring

/-- Commutation `[L_z, L^-_{θ,φ}] = -L^-_{θ,φ}` on separated products `P(θ) φ_m(φ)`. -/
theorem comm_lzAngularOp_angSymMinusOp_sep (m : ℤ) (P : ℝ → ℂ) (θ φ : ℝ) :
    lzAngularOp (angSymMinusOp (fun t p ↦ P t * phiEigen m p)) θ φ -
      angSymMinusOp (lzAngularOp (fun t p ↦ P t * phiEigen m p)) θ φ =
      -angSymMinusOp (fun t p ↦ P t * phiEigen m p) θ φ := by
  have h1 : angSymMinusOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ thetaShiftMinusOp m P t * phiEigen (m - 1) p := by
    funext t p
    exact angSymMinusOp_sep m P t p
  have h2 : lzAngularOp (fun t p ↦ P t * phiEigen m p) =
      fun t p ↦ ((m : ℂ) * P t) * phiEigen m p := by
    funext t p
    rw [lzAngularOp_sep, mul_assoc]
  rw [h1, h2, lzAngularOp_sep, angSymMinusOp_sep]
  have hlin : thetaShiftMinusOp m (fun t ↦ (m : ℂ) * P t) θ =
      (m : ℂ) * thetaShiftMinusOp m P θ := by
    rw [thetaShiftMinusOp_def, thetaShiftMinusOp_def, deriv_const_mul_field]
    ring
  rw [hlin]
  push_cast
  ring

/-- Sign discrepancy in the unnumbered simplified shift display immediately after `\label{slad}`
(line 334 of `KC_HO_17may23.tex`, arXiv:2305.10147v1): for `m = 1`, `P ≡ 1`, `θ = π / 4`, `φ = 0`,
the true reduced operator `angSymPlusOp (fun θ φ ↦ P θ * phiEigen 1 φ) (π / 4) 0` evaluates to `-1`,
whereas `(∂_θ + m cot θ) P (π / 4) · φ_2(0)` evaluates to `1 ≠ -1`. -/
theorem thetaShift_line334_sign_discrepancy :
    let P : ℝ → ℂ := fun _ ↦ 1
    angSymPlusOp (fun θ φ ↦ P θ * phiEigen 1 φ) (Real.pi / 4) 0 = -1 ∧
      (deriv P (Real.pi / 4) +
        (1 : ℂ) * ((Real.cos (Real.pi / 4) : ℂ) / (Real.sin (Real.pi / 4) : ℂ)) *
          P (Real.pi / 4)) * phiEigen 2 0 = 1 ∧
      angSymPlusOp (fun θ φ ↦ P θ * phiEigen 1 φ) (Real.pi / 4) 0 ≠
        (deriv P (Real.pi / 4) +
          (1 : ℂ) * ((Real.cos (Real.pi / 4) : ℂ) / (Real.sin (Real.pi / 4) : ℂ)) *
            P (Real.pi / 4)) * phiEigen 2 0 := by
  dsimp only
  have hcot : (Real.cos (Real.pi / 4) : ℂ) / (Real.sin (Real.pi / 4) : ℂ) = 1 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  have hphi2 : phiEigen 2 0 = 1 := by simp [phiEigen_def]
  have h1 : angSymPlusOp (fun _ φ ↦ (1 : ℂ) * phiEigen 1 φ) (Real.pi / 4) 0 = -1 := by
    have hsep := angSymPlusOp_sep 2 (fun _ : ℝ ↦ (1 : ℂ)) (Real.pi / 4) 0
    have h21 : (2 - 1 : ℤ) = 1 := by norm_num
    rw [h21] at hsep
    rw [hsep, thetaShiftPlusOp_def, deriv_const, hcot, hphi2]
    norm_num
  have h2 : (deriv (fun _ : ℝ ↦ (1 : ℂ)) (Real.pi / 4) +
      (1 : ℂ) * ((Real.cos (Real.pi / 4) : ℂ) / (Real.sin (Real.pi / 4) : ℂ)) * 1) *
      phiEigen 2 0 = 1 := by
    rw [deriv_const, hcot, hphi2]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### 4. Ladder operators of total angular momentum `L^2` -/

/-- The auxiliary polar operator
`C_ℓ(θ) = -sin^2(θ) ∂_{θθ} - sin(θ) cos(θ) ∂_θ - ℓ (ℓ + 1) sin^2(θ)`. -/
noncomputable def thetaAuxOp (l : ℂ) (P : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -(Real.sin θ : ℂ) ^ 2 * deriv (deriv P) θ -
    (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * deriv P θ -
    l * (l + 1) * (Real.sin θ : ℂ) ^ 2 * P θ

/-- Definitional expansion of `thetaAuxOp`. -/
lemma thetaAuxOp_def (l : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaAuxOp l P θ =
      -(Real.sin θ : ℂ) ^ 2 * deriv (deriv P) θ -
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * deriv P θ -
        l * (l + 1) * (Real.sin θ : ℂ) ^ 2 * P θ := rfl

/-- The raising ladder operator `Λ^+_{ℓ,θ} = sin(θ) ∂_θ + ℓ cos(θ)` for `L^2`. -/
noncomputable def thetaLadderPlusOp (l : ℂ) (P : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) * deriv P θ + l * (Real.cos θ : ℂ) * P θ

/-- Definitional expansion of `thetaLadderPlusOp`. -/
lemma thetaLadderPlusOp_def (l : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaLadderPlusOp l P θ =
      (Real.sin θ : ℂ) * deriv P θ + l * (Real.cos θ : ℂ) * P θ := rfl

/-- The lowering ladder operator `Λ^-_{ℓ,θ} = -sin(θ) ∂_θ + ℓ cos(θ)` for `L^2`. -/
noncomputable def thetaLadderMinusOp (l : ℂ) (P : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -(Real.sin θ : ℂ) * deriv P θ + l * (Real.cos θ : ℂ) * P θ

/-- Definitional expansion of `thetaLadderMinusOp`. -/
lemma thetaLadderMinusOp_def (l : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaLadderMinusOp l P θ =
      -(Real.sin θ : ℂ) * deriv P θ + l * (Real.cos θ : ℂ) * P θ := rfl

/-- Equivalence between the eigenvalue equation `C_ℓ(θ) P = -m^2 P` and
`L_m^2(θ) P = ℓ (ℓ + 1) P` away from `sin θ = 0`. -/
theorem thetaAuxOp_eq_iff_lSqReducedOp (l m : ℂ) (P : ℝ → ℂ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    thetaAuxOp l P θ = -(m ^ 2) * P θ ↔ lSqReducedOp m P θ = l * (l + 1) * P θ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hsin2 : (Real.sin θ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hsinC
  rw [thetaAuxOp_def, lSqReducedOp_def]
  have hrel :
      (Real.sin θ : ℂ) ^ 2 *
        (-deriv (deriv P) θ - ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * deriv P θ +
          m ^ 2 / (Real.sin θ : ℂ) ^ 2 * P θ - l * (l + 1) * P θ) =
      (-(Real.sin θ : ℂ) ^ 2 * deriv (deriv P) θ -
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * deriv P θ -
        l * (l + 1) * (Real.sin θ : ℂ) ^ 2 * P θ) - (-(m ^ 2) * P θ) := by
    field_simp [hsinC]
    ring
  constructor
  · intro h
    have h0 : (Real.sin θ : ℂ) ^ 2 *
        (-deriv (deriv P) θ - ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) * deriv P θ +
          m ^ 2 / (Real.sin θ : ℂ) ^ 2 * P θ - l * (l + 1) * P θ) = 0 := by
      rw [hrel, h, sub_self]
    rcases mul_eq_zero.mp h0 with hbad | hok
    · exact absurd hbad hsin2
    · exact sub_eq_zero.mp hok
  · intro h
    have h0 := sub_eq_zero.mpr h
    have h1 : (-(Real.sin θ : ℂ) ^ 2 * deriv (deriv P) θ -
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * deriv P θ -
        l * (l + 1) * (Real.sin θ : ℂ) ^ 2 * P θ) - (-(m ^ 2) * P θ) = 0 := by
      rw [← hrel, h0, mul_zero]
    exact sub_eq_zero.mp h1

private lemma deriv_thetaLadderMinusOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 2 P θ) :
    HasDerivAt (thetaLadderMinusOp l P)
      (-(Real.cos θ : ℂ) * deriv P θ - (Real.sin θ : ℂ) * deriv (deriv P) θ -
        l * (Real.sin θ : ℂ) * P θ + l * (Real.cos θ : ℂ) * deriv P θ) θ := by
  obtain ⟨hP1, hP2⟩ := deriv_of_contDiffAt_two hP
  have h1 : HasDerivAt (fun t : ℝ ↦ -(Real.sin t : ℂ) * deriv P t)
      (-(Real.cos θ : ℂ) * deriv P θ + -(Real.sin θ : ℂ) * deriv (deriv P) θ) θ :=
    (hasDerivAt_ofReal_sin θ).neg.mul hP2.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ l * (Real.cos t : ℂ) * P t)
      ((l * -(Real.sin θ : ℂ)) * P θ + l * (Real.cos θ : ℂ) * deriv P θ) θ :=
    ((hasDerivAt_ofReal_cos θ).const_mul l).mul hP1.hasDerivAt
  have hfun : thetaLadderMinusOp l P =
      fun t ↦ -(Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t := by
    funext t
    exact thetaLadderMinusOp_def l P t
  rw [hfun]
  convert h1.add h2 using 1
  ring

private lemma deriv_thetaLadderPlusOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 2 P θ) :
    HasDerivAt (thetaLadderPlusOp l P)
      ((Real.cos θ : ℂ) * deriv P θ + (Real.sin θ : ℂ) * deriv (deriv P) θ -
        l * (Real.sin θ : ℂ) * P θ + l * (Real.cos θ : ℂ) * deriv P θ) θ := by
  obtain ⟨hP1, hP2⟩ := deriv_of_contDiffAt_two hP
  have h1 := (hasDerivAt_ofReal_sin θ).mul hP2.hasDerivAt
  have h2 := ((hasDerivAt_ofReal_cos θ).const_mul l).mul hP1.hasDerivAt
  have hfun : thetaLadderPlusOp l P =
      fun t ↦ (Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t := by
    funext t
    exact thetaLadderPlusOp_def l P t
  rw [hfun]
  convert h1.add h2 using 1
  ring

/-- Factorization identity `Λ^+_{ℓ,θ} Λ^-_{ℓ,θ} - ℓ^2 = C_ℓ(θ)`. -/
theorem thetaLadderPlusOp_comp_thetaLadderMinusOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 2 P θ) :
    thetaLadderPlusOp l (thetaLadderMinusOp l P) θ - l ^ 2 * P θ = thetaAuxOp l P θ := by
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [thetaLadderPlusOp_def, (deriv_thetaLadderMinusOp l hP).deriv, thetaLadderMinusOp_def,
    thetaAuxOp_def]
  linear_combination l ^ 2 * P θ * hpyth

/-- Factorization identity `Λ^-_{ℓ,θ} Λ^+_{ℓ,θ} - ℓ^2 = C_{ℓ-1}(θ)`. -/
theorem thetaLadderMinusOp_comp_thetaLadderPlusOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 2 P θ) :
    thetaLadderMinusOp l (thetaLadderPlusOp l P) θ - l ^ 2 * P θ = thetaAuxOp (l - 1) P θ := by
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [thetaLadderMinusOp_def, (deriv_thetaLadderPlusOp l hP).deriv, thetaLadderPlusOp_def,
    thetaAuxOp_def]
  linear_combination l ^ 2 * P θ * hpyth

private lemma contDiffAt_thetaLadderMinusOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 3 P θ) :
    ContDiffAt ℝ 2 (thetaLadderMinusOp l P) θ := by
  have hfun : thetaLadderMinusOp l P =
      fun t ↦ -(Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t := by
    funext t
    exact thetaLadderMinusOp_def l P t
  rw [hfun]
  have hd : ContDiffAt ℝ 2 (deriv P) θ := hP.derivWithin (by norm_num)
  have hP2 : ContDiffAt ℝ 2 P θ := hP.of_le (by norm_num)
  exact ((contDiffAt_ofReal_sin θ 2).neg.mul hd).add
    ((contDiffAt_const.mul (contDiffAt_ofReal_cos θ 2)).mul hP2)

private lemma contDiffAt_thetaLadderPlusOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 3 P θ) :
    ContDiffAt ℝ 2 (thetaLadderPlusOp l P) θ := by
  have hfun : thetaLadderPlusOp l P =
      fun t ↦ (Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t := by
    funext t
    exact thetaLadderPlusOp_def l P t
  rw [hfun]
  have hd : ContDiffAt ℝ 2 (deriv P) θ := hP.derivWithin (by norm_num)
  have hP2 : ContDiffAt ℝ 2 P θ := hP.of_le (by norm_num)
  exact ((contDiffAt_ofReal_sin θ 2).mul hd).add
    ((contDiffAt_const.mul (contDiffAt_ofReal_cos θ 2)).mul hP2)

private lemma thetaLadderMinusOp_congr {l : ℂ} {f g : ℝ → ℂ} {θ : ℝ}
    (hfg : f =ᶠ[nhds θ] g) :
    thetaLadderMinusOp l f θ = thetaLadderMinusOp l g θ := by
  rw [thetaLadderMinusOp_def, thetaLadderMinusOp_def, hfg.deriv_eq, hfg.eq_of_nhds]

private lemma thetaLadderPlusOp_congr {l : ℂ} {f g : ℝ → ℂ} {θ : ℝ}
    (hfg : f =ᶠ[nhds θ] g) :
    thetaLadderPlusOp l f θ = thetaLadderPlusOp l g θ := by
  rw [thetaLadderPlusOp_def, thetaLadderPlusOp_def, hfg.deriv_eq, hfg.eq_of_nhds]

private lemma thetaLadderMinusOp_sub_const_mul (l c : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaLadderMinusOp l (fun t ↦ f t - c * g t) θ =
      thetaLadderMinusOp l f θ - c * thetaLadderMinusOp l g θ := by
  have hsub : HasDerivAt (fun t ↦ f t - c * g t) (deriv f θ - c * deriv g θ) θ :=
    hf.hasDerivAt.sub (hg.hasDerivAt.const_mul c)
  rw [thetaLadderMinusOp_def, hsub.deriv, thetaLadderMinusOp_def, thetaLadderMinusOp_def]
  ring

private lemma thetaLadderPlusOp_sub_const_mul (l c : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaLadderPlusOp l (fun t ↦ f t - c * g t) θ =
      thetaLadderPlusOp l f θ - c * thetaLadderPlusOp l g θ := by
  have hsub : HasDerivAt (fun t ↦ f t - c * g t) (deriv f θ - c * deriv g θ) θ :=
    hf.hasDerivAt.sub (hg.hasDerivAt.const_mul c)
  rw [thetaLadderPlusOp_def, hsub.deriv, thetaLadderPlusOp_def, thetaLadderPlusOp_def]
  ring

private lemma thetaLadderMinusOp_const_mul (l c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaLadderMinusOp l (fun t ↦ c * P t) θ = c * thetaLadderMinusOp l P θ := by
  rw [thetaLadderMinusOp_def, thetaLadderMinusOp_def, deriv_const_mul_field]
  ring

private lemma thetaLadderPlusOp_const_mul (l c : ℂ) (P : ℝ → ℂ) (θ : ℝ) :
    thetaLadderPlusOp l (fun t ↦ c * P t) θ = c * thetaLadderPlusOp l P θ := by
  rw [thetaLadderPlusOp_def, thetaLadderPlusOp_def, deriv_const_mul_field]
  ring

/-- Intertwining identity `Λ^-_{ℓ,θ} C_ℓ(θ) = C_{ℓ-1}(θ) Λ^-_{ℓ,θ}`. -/
theorem intertwine_thetaLadderMinusOp_thetaAuxOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 3 P θ) :
    thetaLadderMinusOp l (thetaAuxOp l P) θ =
      thetaAuxOp (l - 1) (thetaLadderMinusOp l P) θ := by
  have hP2_ev : ∀ᶠ t in nhds θ, ContDiffAt ℝ 2 P t :=
    (hP.of_le (by norm_num)).eventually (by norm_num)
  have hev : thetaAuxOp l P =ᶠ[nhds θ]
      fun t ↦ thetaLadderPlusOp l (thetaLadderMinusOp l P) t - l ^ 2 * P t := by
    filter_upwards [hP2_ev] with t hPt
    exact (thetaLadderPlusOp_comp_thetaLadderMinusOp l hPt).symm
  have hLM2 := contDiffAt_thetaLadderMinusOp l hP
  have hLPLM := (deriv_thetaLadderPlusOp l hLM2).differentiableAt
  have hP1 := hP.differentiableAt (by norm_num)
  calc
    thetaLadderMinusOp l (thetaAuxOp l P) θ
        = thetaLadderMinusOp l
            (fun t ↦ thetaLadderPlusOp l (thetaLadderMinusOp l P) t - l ^ 2 * P t) θ :=
          thetaLadderMinusOp_congr hev
    _ = thetaLadderMinusOp l (thetaLadderPlusOp l (thetaLadderMinusOp l P)) θ -
          l ^ 2 * thetaLadderMinusOp l P θ :=
          thetaLadderMinusOp_sub_const_mul l (l ^ 2) hLPLM hP1
    _ = thetaAuxOp (l - 1) (thetaLadderMinusOp l P) θ :=
          thetaLadderMinusOp_comp_thetaLadderPlusOp l hLM2

/-- Intertwining identity `Λ^+_{ℓ,θ} C_{ℓ-1}(θ) = C_ℓ(θ) Λ^+_{ℓ,θ}`. -/
theorem intertwine_thetaLadderPlusOp_thetaAuxOp (l : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hP : ContDiffAt ℝ 3 P θ) :
    thetaLadderPlusOp l (thetaAuxOp (l - 1) P) θ =
      thetaAuxOp l (thetaLadderPlusOp l P) θ := by
  have hP2_ev : ∀ᶠ t in nhds θ, ContDiffAt ℝ 2 P t :=
    (hP.of_le (by norm_num)).eventually (by norm_num)
  have hev : thetaAuxOp (l - 1) P =ᶠ[nhds θ]
      fun t ↦ thetaLadderMinusOp l (thetaLadderPlusOp l P) t - l ^ 2 * P t := by
    filter_upwards [hP2_ev] with t hPt
    exact (thetaLadderMinusOp_comp_thetaLadderPlusOp l hPt).symm
  have hLP2 := contDiffAt_thetaLadderPlusOp l hP
  have hLMLP := (deriv_thetaLadderMinusOp l hLP2).differentiableAt
  have hP1 := hP.differentiableAt (by norm_num)
  calc
    thetaLadderPlusOp l (thetaAuxOp (l - 1) P) θ
        = thetaLadderPlusOp l
            (fun t ↦ thetaLadderMinusOp l (thetaLadderPlusOp l P) t - l ^ 2 * P t) θ :=
          thetaLadderPlusOp_congr hev
    _ = thetaLadderPlusOp l (thetaLadderMinusOp l (thetaLadderPlusOp l P)) θ -
          l ^ 2 * thetaLadderPlusOp l P θ :=
          thetaLadderPlusOp_sub_const_mul l (l ^ 2) hLMLP hP1
    _ = thetaAuxOp l (thetaLadderPlusOp l P) θ :=
          thetaLadderPlusOp_comp_thetaLadderMinusOp l hLP2

/-- On a local eigenfunction of `L_m^2` with eigenvalue `ℓ (ℓ + 1)`, the lowering operator
`Λ^-_{ℓ,θ}` produces an eigenfunction with eigenvalue `(ℓ - 1) ℓ`, satisfying the on-shell
commutator `[L_m^2, Λ^-_{ℓ,θ}] = -2 ℓ Λ^-_{ℓ,θ}`. -/
theorem lSqReducedOp_thetaLadderMinusOp_of_eigen (l m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (heig : ∀ᶠ t in nhds θ, lSqReducedOp m P t = l * (l + 1) * P t) :
    lSqReducedOp m (thetaLadderMinusOp l P) θ = (l - 1) * l * thetaLadderMinusOp l P θ ∧
      lSqReducedOp m (thetaLadderMinusOp l P) θ -
        thetaLadderMinusOp l (lSqReducedOp m P) θ = -2 * l * thetaLadderMinusOp l P θ := by
  have haux_ev : thetaAuxOp l P =ᶠ[nhds θ] fun t ↦ -(m ^ 2) * P t := by
    filter_upwards [eventually_sin_ne_zero hsin, heig] with t ht hte
    exact (thetaAuxOp_eq_iff_lSqReducedOp l m P ht).mpr hte
  have haux : thetaAuxOp (l - 1) (thetaLadderMinusOp l P) θ =
      -(m ^ 2) * thetaLadderMinusOp l P θ := by
    calc
      thetaAuxOp (l - 1) (thetaLadderMinusOp l P) θ
          = thetaLadderMinusOp l (thetaAuxOp l P) θ :=
            (intertwine_thetaLadderMinusOp_thetaAuxOp l hP).symm
      _ = thetaLadderMinusOp l (fun t ↦ -(m ^ 2) * P t) θ :=
            thetaLadderMinusOp_congr haux_ev
      _ = -(m ^ 2) * thetaLadderMinusOp l P θ :=
            thetaLadderMinusOp_const_mul l (-(m ^ 2)) P θ
  have h1 : lSqReducedOp m (thetaLadderMinusOp l P) θ =
      (l - 1) * l * thetaLadderMinusOp l P θ := by
    have htmp := (thetaAuxOp_eq_iff_lSqReducedOp (l - 1) m (thetaLadderMinusOp l P) hsin).mp haux
    simpa [sub_add_cancel] using htmp
  have h2 : thetaLadderMinusOp l (lSqReducedOp m P) θ =
      l * (l + 1) * thetaLadderMinusOp l P θ := by
    rw [thetaLadderMinusOp_congr heig, thetaLadderMinusOp_const_mul]
  exact ⟨h1, by rw [h1, h2]; ring⟩

/-- On a local eigenfunction of `L_m^2` with eigenvalue `(ℓ - 1) ℓ`, the raising operator
`Λ^+_{ℓ,θ}` produces an eigenfunction with eigenvalue `ℓ (ℓ + 1)`, satisfying the on-shell
commutator `[L_m^2, Λ^+_{ℓ,θ}] = 2 ℓ Λ^+_{ℓ,θ}`. -/
theorem lSqReducedOp_thetaLadderPlusOp_of_eigen (l m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (heig : ∀ᶠ t in nhds θ, lSqReducedOp m P t = (l - 1) * l * P t) :
    lSqReducedOp m (thetaLadderPlusOp l P) θ = l * (l + 1) * thetaLadderPlusOp l P θ ∧
      lSqReducedOp m (thetaLadderPlusOp l P) θ -
        thetaLadderPlusOp l (lSqReducedOp m P) θ = 2 * l * thetaLadderPlusOp l P θ := by
  have haux_ev : thetaAuxOp (l - 1) P =ᶠ[nhds θ] fun t ↦ -(m ^ 2) * P t := by
    filter_upwards [eventually_sin_ne_zero hsin, heig] with t ht hte
    apply (thetaAuxOp_eq_iff_lSqReducedOp (l - 1) m P ht).mpr
    simpa [sub_add_cancel] using hte
  have haux : thetaAuxOp l (thetaLadderPlusOp l P) θ =
      -(m ^ 2) * thetaLadderPlusOp l P θ := by
    calc
      thetaAuxOp l (thetaLadderPlusOp l P) θ
          = thetaLadderPlusOp l (thetaAuxOp (l - 1) P) θ :=
            (intertwine_thetaLadderPlusOp_thetaAuxOp l hP).symm
      _ = thetaLadderPlusOp l (fun t ↦ -(m ^ 2) * P t) θ :=
            thetaLadderPlusOp_congr haux_ev
      _ = -(m ^ 2) * thetaLadderPlusOp l P θ :=
            thetaLadderPlusOp_const_mul l (-(m ^ 2)) P θ
  have h1 : lSqReducedOp m (thetaLadderPlusOp l P) θ =
      l * (l + 1) * thetaLadderPlusOp l P θ :=
    (thetaAuxOp_eq_iff_lSqReducedOp l m (thetaLadderPlusOp l P) hsin).mp haux
  have h2 : thetaLadderPlusOp l (lSqReducedOp m P) θ =
      (l - 1) * l * thetaLadderPlusOp l P θ := by
    rw [thetaLadderPlusOp_congr heig, thetaLadderPlusOp_const_mul]
  exact ⟨h1, by rw [h1, h2]; ring⟩

/-! ### 5. Explicit extremal states and generated spherical harmonics -/

private lemma hasDerivAt_sin_pow (l : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ) ^ l)
      ((l : ℂ) * (Real.sin θ : ℂ) ^ (l - 1) * (Real.cos θ : ℂ)) θ := by
  have hreal : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ l)
      ((l : ℝ) * Real.sin θ ^ (l - 1) * Real.cos θ) θ := by
    have hpow := (Real.hasDerivAt_sin θ).pow l
    have hfun : (Real.sin ^ l : ℝ → ℝ) = fun t ↦ Real.sin t ^ l := rfl
    rw [hfun] at hpow
    convert hpow using 1
  have hcomp := hreal.ofReal_comp
  simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using hcomp

private lemma deriv_sin_pow (l : ℕ) (θ : ℝ) :
    deriv (fun t : ℝ ↦ (Real.sin t : ℂ) ^ l) θ =
      (l : ℂ) * (Real.sin θ : ℂ) ^ (l - 1) * (Real.cos θ : ℂ) :=
  (hasDerivAt_sin_pow l θ).deriv

/-- The raising shift operator `Σ^+_{θ,ℓ+1}` annihilates `sin(θ)^ℓ`. -/
theorem thetaShiftPlusOp_sin_pow (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    thetaShiftPlusOp ((l : ℂ) + 1) (fun t ↦ (Real.sin t : ℂ) ^ l) θ = 0 := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [thetaShiftPlusOp_def, deriv_sin_pow]
  cases l with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, add_sub_cancel_right]
    field_simp [hsinC]
    ring

/-- The extremal function `sin(θ)^ℓ` is an eigenfunction of `L_ℓ^2(θ)` with eigenvalue
`ℓ (ℓ + 1)`. -/
theorem lSqReducedOp_sin_pow (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    lSqReducedOp (l : ℂ) (fun t ↦ (Real.sin t : ℂ) ^ l) θ =
      (l : ℂ) * ((l : ℂ) + 1) * (Real.sin θ : ℂ) ^ l := by
  have hP : ContDiffAt ℝ 2 (fun t : ℝ ↦ (Real.sin t : ℂ) ^ l) θ :=
    (contDiffAt_ofReal_sin θ 2).pow l
  have hfac := thetaShiftMinusOp_comp_thetaShiftPlusOp ((l : ℂ) + 1) hsin hP
  have hev : thetaShiftPlusOp ((l : ℂ) + 1) (fun t : ℝ ↦ (Real.sin t : ℂ) ^ l) =ᶠ[nhds θ]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [eventually_sin_ne_zero hsin] with t ht
    exact thetaShiftPlusOp_sin_pow l ht
  have hzero : thetaShiftMinusOp ((l : ℂ) + 1)
      (thetaShiftPlusOp ((l : ℂ) + 1) (fun t : ℝ ↦ (Real.sin t : ℂ) ^ l)) θ = 0 := by
    rw [thetaShiftMinusOp_congr hev, thetaShiftMinusOp_def, deriv_const]
    ring
  rw [hzero, add_sub_cancel_right] at hfac
  linear_combination -hfac

/-- The lowering shift operator `Σ^-_{θ,-ℓ}` annihilates `sin(θ)^ℓ`. -/
theorem thetaShiftMinusOp_sin_pow (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    thetaShiftMinusOp (-(l : ℂ)) (fun t ↦ (Real.sin t : ℂ) ^ l) θ = 0 := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [thetaShiftMinusOp_def, deriv_sin_pow]
  cases l with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp [hsinC]
    ring

/-- The lowering ladder operator `Λ^-_{ℓ,θ}` annihilates `sin(θ)^ℓ`. -/
theorem thetaLadderMinusOp_sin_pow (l : ℕ) (θ : ℝ) :
    thetaLadderMinusOp (l : ℂ) (fun t ↦ (Real.sin t : ℂ) ^ l) θ = 0 := by
  rw [thetaLadderMinusOp_def, deriv_sin_pow]
  cases l with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

/-- The fundamental angular ground state `Φ_{0,0}(θ, φ) = 1`. -/
def phiGround (_θ _φ : ℝ) : ℂ := 1

/-- Definitional expansion of `phiGround`. -/
lemma phiGround_def (θ φ : ℝ) : phiGround θ φ = 1 := rfl

/-- Evaluation formula for `phiGround`. -/
@[simp] lemma phiGround_apply (θ φ : ℝ) : phiGround θ φ = 1 := rfl

/-- The lowering ladder operator `Λ^-_{0,θ}` annihilates the constant function `1`. -/
theorem thetaLadderMinusOp_one (θ : ℝ) :
    thetaLadderMinusOp 0 (fun _ ↦ 1) θ = 0 := by
  rw [thetaLadderMinusOp_def, deriv_const]
  ring

/-- The lowering angular symmetry operator `L^-_{θ,φ}` annihilates `phiGround`. -/
theorem angSymMinusOp_phiGround (θ φ : ℝ) :
    angSymMinusOp phiGround θ φ = 0 := by
  rw [angSymMinusOp_def]
  simp

/-- Legendre-type polar functions generated from `1` by iterated `Λ^+_{i,θ}` (`i = 1, ..., ℓ`). -/
noncomputable def genLegendre : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ 1
  | l + 1 => thetaLadderPlusOp ((l : ℂ) + 1) (genLegendre l)

/-- Definitional base case `genLegendre 0`. -/
@[simp] lemma genLegendre_zero (θ : ℝ) : genLegendre 0 θ = 1 := rfl

/-- Definitional recursion step for `genLegendre (l + 1)`. -/
lemma genLegendre_succ (l : ℕ) (θ : ℝ) :
    genLegendre (l + 1) θ = thetaLadderPlusOp ((l : ℂ) + 1) (genLegendre l) θ := rfl

/-- Associated Legendre-type polar functions generated from `genLegendre l` by iterated
`Σ^+_{θ,k}` (`k = 1, ..., m`). -/
noncomputable def genAssocLegendre (l : ℕ) : ℕ → ℝ → ℂ
  | 0 => genLegendre l
  | m + 1 => thetaShiftPlusOp ((m : ℂ) + 1) (genAssocLegendre l m)

/-- Definitional base case `genAssocLegendre l 0`. -/
@[simp] lemma genAssocLegendre_zero (l : ℕ) (θ : ℝ) :
    genAssocLegendre l 0 θ = genLegendre l θ := rfl

/-- Definitional recursion step for `genAssocLegendre l (m + 1)`. -/
lemma genAssocLegendre_succ (l m : ℕ) (θ : ℝ) :
    genAssocLegendre l (m + 1) θ =
      thetaShiftPlusOp ((m : ℂ) + 1) (genAssocLegendre l m) θ := rfl

/-- Unnormalized spherical harmonics `Y_ℓ^m(θ, φ)` generated from `Φ_{0,0} = 1` by
`(L^+_{θ,φ})^m (∏_{i=1}^ℓ Λ^+_{i,θ}) Φ_{0,0}`. -/
noncomputable def genSphericalHarmonic (l : ℕ) : ℕ → ℝ → ℝ → ℂ
  | 0 => fun θ φ ↦ genLegendre l θ * phiEigen 0 φ
  | m + 1 => angSymPlusOp (genSphericalHarmonic l m)

/-- Definitional base case `genSphericalHarmonic l 0`. -/
@[simp] lemma genSphericalHarmonic_zero (l : ℕ) (θ φ : ℝ) :
    genSphericalHarmonic l 0 θ φ = genLegendre l θ := by
  simp [genSphericalHarmonic]

/-- Definitional recursion step for `genSphericalHarmonic l (m + 1)`. -/
lemma genSphericalHarmonic_succ (l m : ℕ) (θ φ : ℝ) :
    genSphericalHarmonic l (m + 1) θ φ = angSymPlusOp (genSphericalHarmonic l m) θ φ := rfl

/-- Every generated Legendre function `genLegendre l` is smooth (`C^∞`). -/
theorem contDiff_genLegendre (l : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (genLegendre l) := by
  induction l with
  | zero => exact contDiff_const
  | succ k ih =>
    have hfun : genLegendre (k + 1) =
        fun t ↦ (Real.sin t : ℂ) * deriv (genLegendre k) t +
          ((k : ℂ) + 1) * (Real.cos t : ℂ) * genLegendre k t := by
      funext t
      exact thetaLadderPlusOp_def ((k : ℂ) + 1) (genLegendre k) t
    rw [hfun]
    have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv (genLegendre k)) :=
      (contDiff_infty_iff_deriv.mp ih).2
    exact ((contDiff_ofReal_sin _).mul hd).add
      ((contDiff_const.mul (contDiff_ofReal_cos _)).mul ih)

/-- Every generated Legendre function satisfies `C_ℓ(θ) (genLegendre ℓ) = 0`. -/
theorem thetaAuxOp_genLegendre (l : ℕ) (θ : ℝ) :
    thetaAuxOp (l : ℂ) (genLegendre l) θ = 0 := by
  induction l generalizing θ with
  | zero =>
    rw [thetaAuxOp_def]
    have h1 : deriv (genLegendre 0) = fun _ ↦ 0 := by
      funext t
      exact deriv_const t (1 : ℂ)
    rw [h1, deriv_const]
    simp
  | succ k ih =>
    have hsmooth : ContDiffAt ℝ 3 (genLegendre k) θ :=
      ((contDiff_genLegendre k).of_le (by simp)).contDiffAt
    have hint := intertwine_thetaLadderPlusOp_thetaAuxOp ((k : ℂ) + 1) hsmooth
    have hsub : ((k : ℂ) + 1) - 1 = (k : ℂ) := by ring
    rw [hsub] at hint
    have hzero : thetaAuxOp (k : ℂ) (genLegendre k) = fun _ ↦ 0 := by
      funext t
      exact ih t
    have hstep : genLegendre (k + 1) = thetaLadderPlusOp ((k : ℂ) + 1) (genLegendre k) := rfl
    rw [Nat.cast_add, Nat.cast_one, hstep, ← hint, hzero, thetaLadderPlusOp_def, deriv_const]
    ring

/-- Every generated Legendre function satisfies `L_0^2(θ) (genLegendre ℓ) = ℓ (ℓ + 1) genLegendre ℓ`
away from `sin θ = 0`. -/
theorem lSqReducedOp_genLegendre (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    lSqReducedOp 0 (genLegendre l) θ =
      (l : ℂ) * ((l : ℂ) + 1) * genLegendre l θ := by
  apply (thetaAuxOp_eq_iff_lSqReducedOp (l : ℂ) 0 (genLegendre l) hsin).mp
  simpa using thetaAuxOp_genLegendre l θ

private lemma contDiffAt_genAssocLegendre (l m : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (genAssocLegendre l m) θ := by
  induction m with
  | zero => exact (contDiff_genLegendre l).contDiffAt
  | succ k ih =>
    have hfun : genAssocLegendre l (k + 1) =
        fun t ↦ deriv (genAssocLegendre l k) t -
          (((k : ℂ) + 1) - 1) * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) *
            genAssocLegendre l k t := by
      funext t
      exact thetaShiftPlusOp_def ((k : ℂ) + 1) (genAssocLegendre l k) t
    rw [hfun]
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (genAssocLegendre l k)) θ :=
      ih.derivWithin (by simp)
    exact hd.sub ((contDiffAt_const.mul (contDiffAt_ofReal_cot hsin _)).mul ih)

/-- Every generated associated Legendre function satisfies `L_m^2(θ) P_ℓ^m = ℓ(ℓ + 1) P_ℓ^m`. -/
theorem lSqReducedOp_genAssocLegendre (l m : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    lSqReducedOp (m : ℂ) (genAssocLegendre l m) θ =
      (l : ℂ) * ((l : ℂ) + 1) * genAssocLegendre l m θ := by
  induction m generalizing θ with
  | zero =>
    have h0 : genAssocLegendre l 0 = genLegendre l := rfl
    rw [h0]
    simpa using lSqReducedOp_genLegendre l hsin
  | succ k ih =>
    have hsmooth : ContDiffAt ℝ 3 (genAssocLegendre l k) θ :=
      (contDiffAt_genAssocLegendre l k hsin).of_le (by simp)
    have hint := intertwine_lSqReducedOp_thetaShiftPlusOp ((k : ℂ) + 1) hsin hsmooth
    have hsub : ((k : ℂ) + 1) - 1 = (k : ℂ) := by ring
    rw [hsub] at hint
    have hev : lSqReducedOp (k : ℂ) (genAssocLegendre l k) =ᶠ[nhds θ]
        fun t ↦ (l : ℂ) * ((l : ℂ) + 1) * genAssocLegendre l k t := by
      filter_upwards [eventually_sin_ne_zero hsin] with t ht
      exact ih ht
    have hstep : genAssocLegendre l (k + 1) =
        thetaShiftPlusOp ((k : ℂ) + 1) (genAssocLegendre l k) := rfl
    rw [Nat.cast_add, Nat.cast_one, hstep, hint, thetaShiftPlusOp_congr hev,
      thetaShiftPlusOp_def, thetaShiftPlusOp_def, deriv_const_mul_field]
    ring

/-- Separation of the generated spherical harmonic `genSphericalHarmonic l m` into
`genAssocLegendre l m θ * phiEigen m φ`. -/
theorem genSphericalHarmonic_eq_sep (l m : ℕ) (θ φ : ℝ) :
    genSphericalHarmonic l m θ φ = genAssocLegendre l m θ * phiEigen m φ := by
  induction m generalizing θ φ with
  | zero => rfl
  | succ k ih =>
    have hfun : genSphericalHarmonic l k =
        fun t p ↦ genAssocLegendre l k t * phiEigen k p := by
      funext t p
      exact ih t p
    rw [genSphericalHarmonic_succ, hfun]
    have hsep := angSymPlusOp_sep ((k : ℤ) + 1) (genAssocLegendre l k) θ φ
    have hcast : ((k : ℤ) + 1 - 1) = (k : ℤ) := by ring
    rw [hcast] at hsep
    rw [hsep, genAssocLegendre_succ]
    push_cast
    rfl

/-- Every generated spherical harmonic `Y_ℓ^m` is an eigenfunction of `L^2` with eigenvalue
`ℓ (ℓ + 1)` away from `sin θ = 0`. -/
theorem lSqAngularOp_genSphericalHarmonic (l m : ℕ) {θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) :
    lSqAngularOp (genSphericalHarmonic l m) θ φ =
      (l : ℂ) * ((l : ℂ) + 1) * genSphericalHarmonic l m θ φ := by
  have hfun : genSphericalHarmonic l m =
      fun t p ↦ genAssocLegendre l m t * phiEigen m p := by
    funext t p
    exact genSphericalHarmonic_eq_sep l m t p
  rw [hfun, lSqAngularOp_sep]
  have hred := lSqReducedOp_genAssocLegendre l m hsin
  push_cast at hred ⊢
  rw [hred, mul_assoc]

/-- Every generated spherical harmonic `Y_ℓ^m` is an eigenfunction of `L_z` with eigenvalue `m`. -/
theorem lzAngularOp_genSphericalHarmonic (l m : ℕ) (θ φ : ℝ) :
    lzAngularOp (genSphericalHarmonic l m) θ φ =
      (m : ℂ) * genSphericalHarmonic l m θ φ := by
  have hfun : genSphericalHarmonic l m =
      fun t p ↦ genAssocLegendre l m t * phiEigen m p := by
    funext t p
    exact genSphericalHarmonic_eq_sep l m t p
  rw [hfun, lzAngularOp_sep]
  push_cast
  rfl

/-- Closed form of the degree-1 generated Legendre function: `genLegendre 1 θ = cos θ`. -/
theorem genLegendre_one (θ : ℝ) : genLegendre 1 θ = (Real.cos θ : ℂ) := by
  rw [genLegendre_succ, thetaLadderPlusOp_def]
  have h0 : genLegendre 0 = fun _ ↦ (1 : ℂ) := rfl
  rw [h0, deriv_const]
  simp

private lemma genLegendre_two (θ : ℝ) :
    genLegendre 2 θ = 3 * (Real.cos θ : ℂ) ^ 2 - 1 := by
  rw [genLegendre_succ, thetaLadderPlusOp_def]
  have h1 : genLegendre 1 = fun t ↦ (Real.cos t : ℂ) := by
    funext t
    exact genLegendre_one t
  rw [h1, (hasDerivAt_ofReal_cos θ).deriv]
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have h11 : (((1 : ℕ) : ℂ) + 1) = 2 := by norm_num
  rw [h11]
  linear_combination -hpyth

private lemma genAssocLegendre_two_one (θ : ℝ) :
    genAssocLegendre 2 1 θ = -6 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
  rw [genAssocLegendre_succ, thetaShiftPlusOp_def]
  have h2 : genAssocLegendre 2 0 = fun t ↦ 3 * (Real.cos t : ℂ) ^ 2 - 1 := by
    funext t
    exact genLegendre_two t
  have hd : HasDerivAt (fun t : ℝ ↦ 3 * (Real.cos t : ℂ) ^ 2 - 1)
      (-6 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) θ := by
    have hcos2 : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) * (Real.cos t : ℂ))
        (-(Real.sin θ : ℂ) * (Real.cos θ : ℂ) + (Real.cos θ : ℂ) * -(Real.sin θ : ℂ)) θ :=
      (hasDerivAt_ofReal_cos θ).mul (hasDerivAt_ofReal_cos θ)
    have hsq : (fun t : ℝ ↦ 3 * (Real.cos t : ℂ) ^ 2 - 1) =
        fun t ↦ 3 * ((Real.cos t : ℂ) * (Real.cos t : ℂ)) - 1 := by
      funext t
      ring
    rw [hsq]
    convert (hcos2.const_mul 3).sub (hasDerivAt_const θ (1 : ℂ)) using 1
    ring
  rw [h2, hd.deriv]
  norm_num

/-- Explicit example of the generating formula: away from `sin θ = 0`,
`Y_2^2(θ, φ) = 6 sin^2(θ) e^{2 i φ}`. -/
theorem genSphericalHarmonic_two_two {θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    genSphericalHarmonic 2 2 θ φ = 6 * (Real.sin θ : ℂ) ^ 2 * phiEigen 2 φ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [genSphericalHarmonic_eq_sep, genAssocLegendre_succ, thetaShiftPlusOp_def]
  have h21 : genAssocLegendre 2 1 =
      fun t ↦ -6 * (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
    funext t
    exact genAssocLegendre_two_one t
  have hd : HasDerivAt (fun t : ℝ ↦ -6 * (Real.sin t : ℂ) * (Real.cos t : ℂ))
      (-6 * (Real.cos θ : ℂ) ^ 2 + 6 * (Real.sin θ : ℂ) ^ 2) θ := by
    have hmul := ((hasDerivAt_ofReal_sin θ).const_mul (-6 : ℂ)).mul (hasDerivAt_ofReal_cos θ)
    convert hmul using 1
    ring
  rw [h21, hd.deriv]
  have hcoeff :
      (-6 * (Real.cos θ : ℂ) ^ 2 + 6 * (Real.sin θ : ℂ) ^ 2 -
        ((1 : ℂ) + 1 - 1) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
          (-6 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ))) =
        6 * (Real.sin θ : ℂ) ^ 2 := by
    field_simp [hsinC]
    ring
  have hcast : (((1 : ℕ) : ℂ) + 1 - 1) = ((1 : ℂ) + 1 - 1) := by norm_num
  rw [hcast, hcoeff]
  push_cast
  rfl

/-- Non-vanishing witness for `genSphericalHarmonic 2 2`: at `θ = π / 2, φ = 0`,
it evaluates to `6 ≠ 0`. -/
theorem genSphericalHarmonic_two_two_ne_zero :
    genSphericalHarmonic 2 2 (Real.pi / 2) 0 = 6 ∧
      genSphericalHarmonic 2 2 (Real.pi / 2) 0 ≠ 0 := by
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    norm_num
  have hval : genSphericalHarmonic 2 2 (Real.pi / 2) 0 = 6 := by
    rw [genSphericalHarmonic_two_two 0 hsin, Real.sin_pi_div_two, phiEigen_def]
    simp
  exact ⟨hval, by rw [hval]; norm_num⟩

end

end Papers.arxiv_2305_10147
