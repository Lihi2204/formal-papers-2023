module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11388.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Krein's Resolvent Formula and Free Schrödinger Solutions

This module formalizes Section 2 of `arXiv:2301.11388v2`
(`main.tex`), constructing the free (`V = 0`) Jost and regular
solutions, the half-line Dirichlet Green's kernel, Krein's rank-two resolvent kernel perturbation
formula for generalized point interactions, and the uniqueness and boundary-matching
characterization of the Krein coefficient matrix.

## Main declarations

* `Papers.arxiv_2301_11388.freeJost`, `Papers.arxiv_2301_11388.freeJostDeriv`,
  `Papers.arxiv_2301_11388.freeRegular`, `Papers.arxiv_2301_11388.freeRegularDeriv`:
  free (`V = 0`) half-line Jost and regular solutions, Wronskian identity
  `wronskian_freeJost_freeRegular`, and characteristic function specialization `freeCharFuncL_eq`.
* `Papers.arxiv_2301_11388.dirichletKernel`, `Papers.arxiv_2301_11388.decoupledDirichletKernel`,
  `Papers.arxiv_2301_11388.dirichletIntegral`, `Papers.arxiv_2301_11388.dirichletIntegralDeriv`,
  `Papers.arxiv_2301_11388.isSchrodingerInhomSolOn_dirichletIntegral`: symmetric half-line
  Dirichlet Green's kernel (`\eqref{RD}`), decoupled diagonal kernel (`\eqref{Rinf}`), and
  inhomogeneous Schrödinger ODE satisfaction `-u'' + (V - \zeta^2)u = f` on `(0, \infty)`.
* `Papers.arxiv_2301_11388.kreinCoeffMatrix`, `Papers.arxiv_2301_11388.kreinKernel`,
  `Papers.arxiv_2301_11388.kreinIntegral_satisfies_pointInteractionBC`,
  `Papers.arxiv_2301_11388.kreinCoeffMatrix_unique_of_bc`:
  Krein resolvent formula (`\eqref{krein}`) and Lemma 2.1.
* `Papers.arxiv_2301_11388.kreinKernel_zero_zero`, `Papers.arxiv_2301_11388.freeKreinKernel`:
  explicit perturbed (`\eqref{thmeq1}`) and unperturbed (`\eqref{thmeq2}`) resolvent kernels.

## Source correspondence

* Source preprint: `arXiv:2301.11388v2` (`main.tex`, Section 2).
* `\eqref{RD}`, `\eqref{Rinf}`: `dirichletKernel`, `decoupledDirichletKernel`,
  `integral_dirichletKernel_eq_dirichletIntegral`, `isSchrodingerInhomSolOn_dirichletIntegral`.
* `\eqref{krein}`, Lemma 2.1: `kreinCoeffMatrix`, `kreinKernel`,
  `kreinIntegral_satisfies_pointInteractionBC`, `kreinCoeffMatrix_unique_of_coeff_eqs`,
  `kreinCoeffMatrix_unique_of_bc`.
* `\eqref{thmeq1}`, `\eqref{thmeq2}`: `kreinKernel_zero_zero`–`kreinKernel_one_one`,
  `freeKreinKernel`, `freeKreinKernel_zero_zero`–`freeKreinKernel_one_one`.

## Formalization notes

* In Lemma 2.1 (`\label{lambdavalues}`, line 288 of `main.tex`), as well as `\eqref{thmeq1}`
  (line 375) and `\eqref{thmeq2}` (line 393), the `(2, 1)` entry `\lambda_{2,1}` is printed with
  a `+` sign (`+e^{-i\phi}/(L(\zeta)\theta_1(0,\zeta)\theta_2(0,\zeta))`). Matching the point
  interaction boundary conditions `\eqref{gencond}` requires `-e^{-i\phi}/(L(\zeta)w_1 w_2)`,
  which is used in `kreinCoeffMatrix`; see `Papers/arxiv_2301_11388/README.md`
  (`## Formalization Notes`).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2301_11388

/-! ### Free (`V = 0`) Jost and Regular Solutions -/

/-- The unperturbed (`V = 0`) Jost solution `\theta_0(x, \zeta) = e^{i \zeta x}`. -/
noncomputable def freeJost (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (I * ζ * (x : ℂ))

/-- Definitional unfolding of `freeJost`. -/
theorem freeJost_def (ζ : ℂ) (x : ℝ) :
    freeJost ζ x = exp (I * ζ * (x : ℂ)) := by
  rw [freeJost]

/-- Spatial derivative `\theta_0'(x, \zeta) = i \zeta e^{i \zeta x}` of the free Jost solution. -/
noncomputable def freeJostDeriv (ζ : ℂ) (x : ℝ) : ℂ :=
  I * ζ * exp (I * ζ * (x : ℂ))

/-- Definitional unfolding of `freeJostDeriv`. -/
theorem freeJostDeriv_def (ζ : ℂ) (x : ℝ) :
    freeJostDeriv ζ x = I * ζ * exp (I * ζ * (x : ℂ)) := by
  rw [freeJostDeriv]

/-- The unperturbed (`V = 0`) regular solution `\phi_0(x, \zeta) = \sin(\zeta x) / \zeta`. -/
noncomputable def freeRegular (ζ : ℂ) (x : ℝ) : ℂ :=
  sin (ζ * (x : ℂ)) / ζ

/-- Definitional unfolding of `freeRegular`. -/
theorem freeRegular_def (ζ : ℂ) (x : ℝ) :
    freeRegular ζ x = sin (ζ * (x : ℂ)) / ζ := by
  rw [freeRegular]

/-- Spatial derivative `\phi_0'(x, \zeta) = \cos(\zeta x)` of the free regular solution. -/
noncomputable def freeRegularDeriv (ζ : ℂ) (x : ℝ) : ℂ :=
  cos (ζ * (x : ℂ))

/-- Definitional unfolding of `freeRegularDeriv`. -/
theorem freeRegularDeriv_def (ζ : ℂ) (x : ℝ) :
    freeRegularDeriv ζ x = cos (ζ * (x : ℂ)) := by
  rw [freeRegularDeriv]

/-- Boundary value `\theta_0(0, \zeta) = 1` of the free Jost solution at `x = 0`. -/
@[simp]
theorem freeJost_zero (ζ : ℂ) : freeJost ζ 0 = 1 := by
  simp [freeJost_def]

/-- Derivative boundary value `\theta_0'(0, \zeta) = i \zeta` of the free Jost solution at `0`. -/
@[simp]
theorem freeJostDeriv_zero (ζ : ℂ) : freeJostDeriv ζ 0 = I * ζ := by
  simp [freeJostDeriv_def]

/-- Dirichlet boundary value `\phi_0(0, \zeta) = 0` of the free regular solution at `x = 0`. -/
@[simp]
theorem freeRegular_zero (ζ : ℂ) : freeRegular ζ 0 = 0 := by
  simp [freeRegular_def]

/-- Normalization `\phi_0'(0, \zeta) = 1` of the free regular solution at `x = 0`. -/
@[simp]
theorem freeRegularDeriv_zero (ζ : ℂ) : freeRegularDeriv ζ 0 = 1 := by
  simp [freeRegularDeriv_def]

/-- First derivative of `freeJost ζ` on `\mathbb{R}`. -/
theorem hasDerivAt_freeJost (ζ : ℂ) (x : ℝ) :
    HasDerivAt (freeJost ζ) (freeJostDeriv ζ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ I * ζ * (t : ℂ)) (I * ζ * 1) x :=
    (Complex.ofRealCLM.hasDerivAt).const_mul (I * ζ)
  have h2 : HasDerivAt (fun t : ℝ ↦ exp (I * ζ * (t : ℂ)))
      (exp (I * ζ * (x : ℂ)) * (I * ζ * 1)) x :=
    (Complex.hasDerivAt_exp (I * ζ * (x : ℂ))).comp x h1
  refine h2.congr_deriv ?_
  rw [freeJostDeriv_def]
  ring

/-- Second derivative of `freeJost ζ` on `\mathbb{R}`. -/
theorem hasDerivAt_freeJostDeriv (ζ : ℂ) (x : ℝ) :
    HasDerivAt (freeJostDeriv ζ) (((0 : ℝ) - ζ ^ 2) * freeJost ζ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ I * ζ * freeJost ζ t) (I * ζ * freeJostDeriv ζ x) x :=
    (hasDerivAt_freeJost ζ x).const_mul (I * ζ)
  refine h1.congr_deriv ?_
  rw [freeJost_def, freeJostDeriv_def]
  simp only [Complex.ofReal_zero]
  calc
    I * ζ * (I * ζ * exp (I * ζ * (x : ℂ))) = (I ^ 2 * ζ ^ 2) * exp (I * ζ * (x : ℂ)) := by ring
    _ = ((0 : ℂ) - ζ ^ 2) * exp (I * ζ * (x : ℂ)) := by
      rw [I_sq]
      ring

/-- The free Jost solution satisfies `-u'' = \zeta^2 u` everywhere on `\mathbb{R}`. -/
theorem isSchrodingerSolOn_freeJost (ζ : ℂ) :
    IsSchrodingerSolOn (fun _ ↦ 0) ζ (freeJost ζ) (freeJostDeriv ζ) univ :=
  isSchrodingerSolOn_iff.mpr fun x _ ↦ ⟨(hasDerivAt_freeJost ζ x).hasDerivWithinAt,
    (hasDerivAt_freeJostDeriv ζ x).hasDerivWithinAt⟩

/-- First derivative of `freeRegular ζ` on `\mathbb{R}` for `\zeta \neq 0`. -/
theorem hasDerivAt_freeRegular {ζ : ℂ} (hζ : ζ ≠ 0) (x : ℝ) :
    HasDerivAt (freeRegular ζ) (freeRegularDeriv ζ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ζ * (t : ℂ)) (ζ * 1) x :=
    (Complex.ofRealCLM.hasDerivAt).const_mul ζ
  have h2 : HasDerivAt (fun t : ℝ ↦ sin (ζ * (t : ℂ)) / ζ)
      ((cos (ζ * (x : ℂ)) * (ζ * 1)) / ζ) x := by
    simpa only [Function.comp_def] using
      ((Complex.hasDerivAt_sin (ζ * (x : ℂ))).comp x h1).div_const ζ
  refine h2.congr_deriv ?_
  rw [freeRegularDeriv_def]
  field_simp [hζ]

/-- Second derivative of `freeRegular ζ` on `\mathbb{R}`. -/
theorem hasDerivAt_freeRegularDeriv (ζ : ℂ) (x : ℝ) :
    HasDerivAt (freeRegularDeriv ζ) (((0 : ℝ) - ζ ^ 2) * freeRegular ζ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ζ * (t : ℂ)) (ζ * 1) x :=
    (Complex.ofRealCLM.hasDerivAt).const_mul ζ
  have h2 : HasDerivAt (fun t : ℝ ↦ cos (ζ * (t : ℂ)))
      (-sin (ζ * (x : ℂ)) * (ζ * 1)) x := by
    simpa only [Function.comp_def] using (Complex.hasDerivAt_cos (ζ * (x : ℂ))).comp x h1
  refine h2.congr_deriv ?_
  rw [freeRegular_def]
  by_cases hζ : ζ = 0
  · subst hζ
    simp
  · field_simp [hζ]
    norm_num
    ring

/-- For `\zeta \neq 0`, the free regular solution satisfies `-u'' = \zeta^2 u` on `\mathbb{R}`. -/
theorem isSchrodingerSolOn_freeRegular {ζ : ℂ} (hζ : ζ ≠ 0) :
    IsSchrodingerSolOn (fun _ ↦ 0) ζ (freeRegular ζ) (freeRegularDeriv ζ) univ :=
  isSchrodingerSolOn_iff.mpr fun x _ ↦ ⟨(hasDerivAt_freeRegular hζ x).hasDerivWithinAt,
    (hasDerivAt_freeRegularDeriv ζ x).hasDerivWithinAt⟩

/-- Constant Wronskian `W(\theta_0, \phi_0)(x) = 1` of the free Jost and regular solutions. -/
theorem wronskian_freeJost_freeRegular (ζ : ℂ) (x : ℝ) :
    wronskian (freeJost ζ) (freeJostDeriv ζ) (freeRegular ζ) (freeRegularDeriv ζ) x = 1 := by
  rw [wronskian_apply, freeJost_def, freeJostDeriv_def, freeRegular_def, freeRegularDeriv_def]
  by_cases hζ : ζ = 0
  · subst hζ
    simp
  · have hmul : I * ζ * exp (I * ζ * (x : ℂ)) * (sin (ζ * (x : ℂ)) / ζ) =
        exp (I * ζ * (x : ℂ)) * (I * sin (ζ * (x : ℂ))) := by
      field_simp [hζ]
    have hexp_neg : cos (ζ * (x : ℂ)) - I * sin (ζ * (x : ℂ)) = exp (-(I * ζ * (x : ℂ))) := by
      have harg : -(I * ζ * (x : ℂ)) = -(ζ * (x : ℂ)) * I := by ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hmul, ← mul_sub, hexp_neg, ← Complex.exp_add]
    simp

/-- Evaluating `charFuncL` on the free (`V = 0`) Jost boundary values yields `freeDenom`. -/
theorem freeCharFuncL_eq (a b c d : ℝ) (ζ : ℂ) :
    charFuncL a b c d (freeJost ζ 0) (freeJostDeriv ζ 0) (freeJost ζ 0) (freeJostDeriv ζ 0) =
      freeDenom a b c d ζ := by
  rw [charFuncL_def, freeDenom_def, freeJost_zero, freeJostDeriv_zero]
  have h1 : (I * ζ) / (1 : ℂ) = I * ζ := div_one _
  have h2 : ((I * ζ) * (I * ζ)) / ((1 : ℂ) * 1) = -ζ ^ 2 := by
    rw [mul_one, div_one]
    calc
      (I * ζ) * (I * ζ) = I ^ 2 * ζ ^ 2 := by ring
      _ = -ζ ^ 2 := by rw [I_sq]; ring
  rw [h1, h2]
  ring

/-! ### Half-Line Dirichlet Green's Kernel and Integral Transform (`\eqref{RD}`, `\eqref{Rinf}`) -/

/-- Symmetric half-line Dirichlet Green's kernel (`\eqref{RD}`):
`R_{e_j}^D(x, y; z) = \phi(x)\theta(y)/w` for `x \le y` and `\theta(x)\phi(y)/w` for `y < x`. -/
noncomputable def dirichletKernel (θ φ : ℝ → ℂ) (w : ℂ) (x y : ℝ) : ℂ :=
  if x ≤ y then φ x * θ y / w else θ x * φ y / w

/-- Definitional unfolding of `dirichletKernel`. -/
theorem dirichletKernel_def (θ φ : ℝ → ℂ) (w : ℂ) (x y : ℝ) :
    dirichletKernel θ φ w x y = if x ≤ y then φ x * θ y / w else θ x * φ y / w := by
  rw [dirichletKernel]

/-- Evaluation of `dirichletKernel` when `x \le y`. -/
theorem dirichletKernel_of_le (θ φ : ℝ → ℂ) (w : ℂ) {x y : ℝ} (hxy : x ≤ y) :
    dirichletKernel θ φ w x y = φ x * θ y / w := by
  simp [dirichletKernel_def, hxy]

/-- Evaluation of `dirichletKernel` when `y < x`. -/
theorem dirichletKernel_of_gt (θ φ : ℝ → ℂ) (w : ℂ) {x y : ℝ} (hyx : y < x) :
    dirichletKernel θ φ w x y = θ x * φ y / w := by
  simp [dirichletKernel_def, not_le.mpr hyx]

/-- Symmetry `R_{e_j}^D(x, y; z) = R_{e_j}^D(y, x; z)` of the half-line Dirichlet Green's kernel. -/
theorem dirichletKernel_symm (θ φ : ℝ → ℂ) (w : ℂ) (x y : ℝ) :
    dirichletKernel θ φ w x y = dirichletKernel θ φ w y x := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [dirichletKernel_of_le θ φ w hlt.le, dirichletKernel_of_gt θ φ w hlt]
    ring
  · rfl
  · rw [dirichletKernel_of_gt θ φ w hgt, dirichletKernel_of_le θ φ w hgt.le]
    ring

/-- Decoupled `2 \times 2` diagonal Dirichlet resolvent kernel (`\eqref{Rinf}`):
`R_{j,l}^D(x, y; z) = \delta_{j,l} R_{e_j}^D(x, y; z)`. -/
noncomputable def decoupledDirichletKernel (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ)
    (j l : Fin 2) (x y : ℝ) : ℂ :=
  if j = l then
    if j = 0 then dirichletKernel θ₁ φ₁ w₁ x y else dirichletKernel θ₂ φ₂ w₂ x y
  else 0

/-- Definitional unfolding of `decoupledDirichletKernel`. -/
theorem decoupledDirichletKernel_def (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ)
    (j l : Fin 2) (x y : ℝ) :
    decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ j l x y =
      if j = l then
        if j = 0 then dirichletKernel θ₁ φ₁ w₁ x y else dirichletKernel θ₂ φ₂ w₂ x y
      else 0 := by
  rw [decoupledDirichletKernel]

/-- `(0, 0)` entry of `decoupledDirichletKernel`. -/
@[simp]
theorem decoupledDirichletKernel_zero_zero (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ) (x y : ℝ) :
    decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ 0 0 x y = dirichletKernel θ₁ φ₁ w₁ x y := by
  simp [decoupledDirichletKernel_def]

/-- `(0, 1)` entry of `decoupledDirichletKernel`. -/
@[simp]
theorem decoupledDirichletKernel_zero_one (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ) (x y : ℝ) :
    decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ 0 1 x y = 0 := by
  simp [decoupledDirichletKernel_def]

/-- `(1, 0)` entry of `decoupledDirichletKernel`. -/
@[simp]
theorem decoupledDirichletKernel_one_zero (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ) (x y : ℝ) :
    decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ 1 0 x y = 0 := by
  simp [decoupledDirichletKernel_def]

/-- `(1, 1)` entry of `decoupledDirichletKernel`. -/
@[simp]
theorem decoupledDirichletKernel_one_one (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ) (x y : ℝ) :
    decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ 1 1 x y = dirichletKernel θ₂ φ₂ w₂ x y := by
  simp [decoupledDirichletKernel_def]

/-- Half-line Dirichlet resolvent integral `(R_{e_j}^D f)(x)` split at `y = x`:
`(\theta(x)/w)\int_0^x \phi(y)f(y)\,dy + (\phi(x)/w)\int_x^\infty \theta(y)f(y)\,dy`. -/
noncomputable def dirichletIntegral (θ φ : ℝ → ℂ) (w : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (θ x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) + (φ x / w) * (∫ y in Ioi x, θ y * f y)

/-- Definitional unfolding of `dirichletIntegral`. -/
theorem dirichletIntegral_def (θ φ : ℝ → ℂ) (w : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    dirichletIntegral θ φ w f x =
      (θ x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) +
        (φ x / w) * (∫ y in Ioi x, θ y * f y) := by
  rw [dirichletIntegral]

/-- First spatial derivative of `dirichletIntegral` on `(0, \infty)`. -/
noncomputable def dirichletIntegralDeriv (θ θ' φ φ' : ℝ → ℂ) (w : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (θ' x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) + (φ' x / w) * (∫ y in Ioi x, θ y * f y)

/-- Definitional unfolding of `dirichletIntegralDeriv`. -/
theorem dirichletIntegralDeriv_def (θ θ' φ φ' : ℝ → ℂ) (w : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    dirichletIntegralDeriv θ θ' φ φ' w f x =
      (θ' x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) +
        (φ' x / w) * (∫ y in Ioi x, θ y * f y) := by
  rw [dirichletIntegralDeriv]

/-- For `x \ge 0`, integrating `dirichletKernel θ φ w x y * f y` over `(0, \infty)` coincides
with `dirichletIntegral θ φ w f x`. -/
theorem integral_dirichletKernel_eq_dirichletIntegral {θ φ : ℝ → ℂ} {w : ℂ} {f : ℝ → ℂ}
    {x : ℝ} (hx : 0 ≤ x)
    (hφ_int : IntegrableOn (fun y ↦ φ y * f y) (Ioc 0 x) volume)
    (hθ_int : IntegrableOn (fun y ↦ θ y * f y) (Ioi x) volume) :
    (∫ y in Ioi (0 : ℝ), dirichletKernel θ φ w x y * f y) =
      dirichletIntegral θ φ w f x := by
  have hunion : Ioc 0 x ∪ Ioi x = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hx
  have hdisj : Disjoint (Ioc 0 x) (Ioi x) := Ioc_disjoint_Ioi_same
  have h1 : IntegrableOn (fun y ↦ dirichletKernel θ φ w x y * f y) (Ioc 0 x) volume := by
    refine IntegrableOn.congr_fun (hφ_int.const_mul (θ x / w)) ?_ measurableSet_Ioc
    intro y hy
    dsimp only
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · rw [dirichletKernel_of_gt θ φ w hlt]
      ring
    · rw [dirichletKernel_of_le θ φ w le_rfl]
      ring
  have h2 : IntegrableOn (fun y ↦ dirichletKernel θ φ w x y * f y) (Ioi x) volume := by
    refine IntegrableOn.congr_fun (hθ_int.const_mul (φ x / w)) ?_ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [dirichletKernel_of_le θ φ w (le_of_lt hy)]
    ring
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2, dirichletIntegral_def]
  have hi1 : (∫ y in Ioc 0 x, dirichletKernel θ φ w x y * f y) =
      (θ x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) := by
    rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · rw [dirichletKernel_of_gt θ φ w hlt]
      ring
    · rw [dirichletKernel_of_le θ φ w le_rfl]
      ring
  have hi2 : (∫ y in Ioi x, dirichletKernel θ φ w x y * f y) =
      (φ x / w) * (∫ y in Ioi x, θ y * f y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [dirichletKernel_of_le θ φ w (le_of_lt hy)]
    ring
  rw [hi1, hi2]

/-- Dirichlet boundary condition `(R_{e_j}^D f)(0) = 0` when `\phi(0) = 0`. -/
@[simp]
theorem dirichletIntegral_zero {θ φ : ℝ → ℂ} (hφ0 : φ 0 = 0) (w : ℂ) (f : ℝ → ℂ) :
    dirichletIntegral θ φ w f 0 = 0 := by
  simp [dirichletIntegral_def, hφ0]

/-- Boundary derivative `(R_{e_j}^D f)'(0) = (\int_0^\infty \theta(y) f(y)\,dy) / w` when
`\phi'(0) = 1`. -/
theorem dirichletIntegralDeriv_zero {θ θ' φ φ' : ℝ → ℂ} (hφ'0 : φ' 0 = 1)
    (w : ℂ) (f : ℝ → ℂ) :
    dirichletIntegralDeriv θ θ' φ φ' w f 0 = (∫ y in Ioi (0 : ℝ), θ y * f y) / w := by
  simp [dirichletIntegralDeriv_def, hφ'0, div_eq_mul_inv, mul_comm]

/-- Inhomogeneous one-dimensional Schrödinger differential equation `-u''(x) + V(x)u(x) =
\zeta^2 u(x) + f(x)` on `S \subseteq \mathbb{R}`. -/
def IsSchrodingerInhomSolOn (V : ℝ → ℝ) (ζ : ℂ) (f u u' : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, HasDerivWithinAt u (u' x) S x ∧
    HasDerivWithinAt u' (((V x : ℂ) - ζ ^ 2) * u x - f x) S x

/-- Definitional unfolding of `IsSchrodingerInhomSolOn`. -/
theorem isSchrodingerInhomSolOn_def (V : ℝ → ℝ) (ζ : ℂ) (f u u' : ℝ → ℂ) (S : Set ℝ) :
    IsSchrodingerInhomSolOn V ζ f u u' S =
      (∀ x ∈ S, HasDerivWithinAt u (u' x) S x ∧
        HasDerivWithinAt u' (((V x : ℂ) - ζ ^ 2) * u x - f x) S x) := by
  rw [IsSchrodingerInhomSolOn]

/-- Characterization of `IsSchrodingerInhomSolOn`. -/
@[grind =]
theorem isSchrodingerInhomSolOn_iff {V : ℝ → ℝ} {ζ : ℂ} {f u u' : ℝ → ℂ} {S : Set ℝ} :
    IsSchrodingerInhomSolOn V ζ f u u' S ↔
      ∀ x ∈ S, HasDerivWithinAt u (u' x) S x ∧
        HasDerivWithinAt u' (((V x : ℂ) - ζ ^ 2) * u x - f x) S x := by
  rw [IsSchrodingerInhomSolOn]

private lemma hasDerivAt_integral_Ioi_of_integrableOn {g : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hg_cont : ContinuousOn g (Ici (0 : ℝ)))
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume) :
    HasDerivAt (fun t ↦ ∫ y in Ioi t, g y) (-g x) x := by
  have heq : (fun t ↦ ∫ y in Ioi t, g y) =ᶠ[𝓝 x]
      fun t ↦ (∫ y in Ioi (0 : ℝ), g y) - (∫ y in (0 : ℝ)..t, g y) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hunion : Ioc 0 t ∪ Ioi t = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi ht0
    have hdisj : Disjoint (Ioc 0 t) (Ioi t) := Ioc_disjoint_Ioi_same
    have h1 : IntegrableOn g (Ioc 0 t) volume := hg_int.mono_set Ioc_subset_Ioi_self
    have h2 : IntegrableOn g (Ioi t) volume := hg_int.mono_set (Ioi_subset_Ioi ht0)
    have hsum : (∫ y in Ioi (0 : ℝ), g y) = (∫ y in (0 : ℝ)..t, g y) + (∫ y in Ioi t, g y) := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2,
        intervalIntegral.integral_of_le ht0]
    linear_combination -hsum
  have hint : IntervalIntegrable g volume 0 x :=
    (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hx)
  have hcontAt : ContinuousAt g x := hg_cont.continuousAt (Ici_mem_nhds hx)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 x) volume :=
    ⟨Ici (0 : ℝ), Ici_mem_nhds hx, hg_cont.aestronglyMeasurable measurableSet_Ici⟩
  have hftc : HasDerivAt (fun t ↦ (∫ y in Ioi (0 : ℝ), g y) - (∫ y in (0 : ℝ)..t, g y))
      (0 - g x) x :=
    (hasDerivAt_const x _).sub (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt)
  rw [zero_sub] at hftc
  exact hftc.congr_of_eventuallyEq heq

/-- First derivative of `dirichletIntegral` at `x > 0`. -/
theorem hasDerivAt_dirichletIntegral {V : ℝ → ℝ} {ζ : ℂ} {θ θ' φ φ' : ℝ → ℂ} {w : ℂ}
    {f : ℝ → ℂ} (hθ : IsSchrodingerSolOn V ζ θ θ' (Ici (0 : ℝ)))
    (hφ : IsSchrodingerSolOn V ζ φ φ' (Ici (0 : ℝ)))
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_int : IntegrableOn (fun y ↦ θ y * f y) (Ioi (0 : ℝ)) volume)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (dirichletIntegral θ φ w f) (dirichletIntegralDeriv θ θ' φ φ' w f x) x := by
  have hx_ici : x ∈ Ici (0 : ℝ) := le_of_lt hx
  have hθ_sol := isSchrodingerSolOn_iff.mp hθ
  have hφ_sol := isSchrodingerSolOn_iff.mp hφ
  have hθ_deriv : HasDerivAt θ (θ' x) x := (hθ_sol x hx_ici).1.hasDerivAt (Ici_mem_nhds hx)
  have hφ_deriv : HasDerivAt φ (φ' x) x := (hφ_sol x hx_ici).1.hasDerivAt (Ici_mem_nhds hx)
  have hθ_cont : ContinuousOn θ (Ici (0 : ℝ)) :=
    fun y hy ↦ (hθ_sol y hy).1.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Ici (0 : ℝ)) :=
    fun y hy ↦ (hφ_sol y hy).1.continuousWithinAt
  have hφf_cont : ContinuousOn (fun y ↦ φ y * f y) (Ici (0 : ℝ)) := hφ_cont.mul hf_cont
  have hθf_cont : ContinuousOn (fun y ↦ θ y * f y) (Ici (0 : ℝ)) := hθ_cont.mul hf_cont
  have hφf_contAt : ContinuousAt (fun y ↦ φ y * f y) x :=
    hφf_cont.continuousAt (Ici_mem_nhds hx)
  have hφf_meas : StronglyMeasurableAtFilter (fun y ↦ φ y * f y) (𝓝 x) volume :=
    ⟨Ici (0 : ℝ), Ici_mem_nhds hx, hφf_cont.aestronglyMeasurable measurableSet_Ici⟩
  have hftc1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, φ y * f y) (φ x * f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hφf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hx))
      hφf_meas hφf_contAt
  have hftc2 : HasDerivAt (fun t ↦ ∫ y in Ioi t, θ y * f y) (-(θ x * f x)) x :=
    hasDerivAt_integral_Ioi_of_integrableOn hx hθf_cont hf_int
  have hterm1 := (hθ_deriv.div_const w).mul hftc1
  have hterm2 := (hφ_deriv.div_const w).mul hftc2
  have hsum : HasDerivAt (dirichletIntegral θ φ w f)
      ((θ' x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) + (θ x / w) * (φ x * f x) +
        ((φ' x / w) * (∫ y in Ioi x, θ y * f y) + (φ x / w) * -(θ x * f x))) x :=
    hterm1.add hterm2
  refine hsum.congr_deriv ?_
  simp only [dirichletIntegralDeriv_def]
  ring

/-- Second derivative of `dirichletIntegral` at `x > 0`. -/
theorem hasDerivAt_dirichletIntegralDeriv {V : ℝ → ℝ} {ζ : ℂ} {θ θ' φ φ' : ℝ → ℂ} {w : ℂ}
    {f : ℝ → ℂ} (hθ : IsSchrodingerSolOn V ζ θ θ' (Ici (0 : ℝ)))
    (hφ : IsSchrodingerSolOn V ζ φ φ' (Ici (0 : ℝ)))
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 1) (hw : θ 0 = w) (hw_ne : w ≠ 0)
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_int : IntegrableOn (fun y ↦ θ y * f y) (Ioi (0 : ℝ)) volume)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (dirichletIntegralDeriv θ θ' φ φ' w f)
      (((V x : ℂ) - ζ ^ 2) * dirichletIntegral θ φ w f x - f x) x := by
  have hx_ici : x ∈ Ici (0 : ℝ) := le_of_lt hx
  have hθ_sol := isSchrodingerSolOn_iff.mp hθ
  have hφ_sol := isSchrodingerSolOn_iff.mp hφ
  have hθ'_deriv : HasDerivAt θ' (((V x : ℂ) - ζ ^ 2) * θ x) x :=
    (hθ_sol x hx_ici).2.hasDerivAt (Ici_mem_nhds hx)
  have hφ'_deriv : HasDerivAt φ' (((V x : ℂ) - ζ ^ 2) * φ x) x :=
    (hφ_sol x hx_ici).2.hasDerivAt (Ici_mem_nhds hx)
  have hθ_cont : ContinuousOn θ (Ici (0 : ℝ)) :=
    fun y hy ↦ (hθ_sol y hy).1.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Ici (0 : ℝ)) :=
    fun y hy ↦ (hφ_sol y hy).1.continuousWithinAt
  have hφf_cont : ContinuousOn (fun y ↦ φ y * f y) (Ici (0 : ℝ)) := hφ_cont.mul hf_cont
  have hθf_cont : ContinuousOn (fun y ↦ θ y * f y) (Ici (0 : ℝ)) := hθ_cont.mul hf_cont
  have hφf_contAt : ContinuousAt (fun y ↦ φ y * f y) x :=
    hφf_cont.continuousAt (Ici_mem_nhds hx)
  have hφf_meas : StronglyMeasurableAtFilter (fun y ↦ φ y * f y) (𝓝 x) volume :=
    ⟨Ici (0 : ℝ), Ici_mem_nhds hx, hφf_cont.aestronglyMeasurable measurableSet_Ici⟩
  have hftc1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, φ y * f y) (φ x * f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hφf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hx))
      hφf_meas hφf_contAt
  have hftc2 : HasDerivAt (fun t ↦ ∫ y in Ioi t, θ y * f y) (-(θ x * f x)) x :=
    hasDerivAt_integral_Ioi_of_integrableOn hx hθf_cont hf_int
  have hsum := ((hθ'_deriv.div_const w).mul hftc1).add ((hφ'_deriv.div_const w).mul hftc2)
  have h0_ici : (0 : ℝ) ∈ Ici (0 : ℝ) := by simp
  have hwr : wronskian θ θ' φ φ' x = w := by
    rw [wronskian_jost_regular_eq_w (convex_Ici (0 : ℝ)) h0_ici hθ hφ hφ0 hφ'0 hx_ici, hw]
  refine hsum.congr_deriv ?_
  simp only [dirichletIntegral_def]
  have hwr_eq : (θ' x * φ x - φ' x * θ x) / w = -1 := by
    have : θ' x * φ x - φ' x * θ x = -w := by
      rw [← hwr, wronskian_apply]
      ring
    rw [this, neg_div, div_self hw_ne]
  calc
    (((V x : ℂ) - ζ ^ 2) * θ x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) +
        (θ' x / w) * (φ x * f x) +
      ((((V x : ℂ) - ζ ^ 2) * φ x / w) * (∫ y in Ioi x, θ y * f y) +
        (φ' x / w) * -(θ x * f x))
      = ((V x : ℂ) - ζ ^ 2) *
          ((θ x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) +
            (φ x / w) * (∫ y in Ioi x, θ y * f y)) +
          ((θ' x * φ x - φ' x * θ x) / w) * f x := by ring
    _ = ((V x : ℂ) - ζ ^ 2) *
          ((θ x / w) * (∫ y in (0 : ℝ)..x, φ y * f y) +
            (φ x / w) * (∫ y in Ioi x, θ y * f y)) - f x := by
      rw [hwr_eq, neg_one_mul, ← sub_eq_add_neg]

/-- The half-line Dirichlet integral transform `dirichletIntegral θ φ w f` solves the
inhomogeneous Schrödinger equation `-u'' + (V - \zeta^2)u = f` on `(0, \infty)`. -/
theorem isSchrodingerInhomSolOn_dirichletIntegral {V : ℝ → ℝ} {ζ : ℂ} {θ θ' φ φ' : ℝ → ℂ}
    {w : ℂ} {f : ℝ → ℂ} (hθ : IsSchrodingerSolOn V ζ θ θ' (Ici (0 : ℝ)))
    (hφ : IsSchrodingerSolOn V ζ φ φ' (Ici (0 : ℝ)))
    (hφ0 : φ 0 = 0) (hφ'0 : φ' 0 = 1) (hw : θ 0 = w) (hw_ne : w ≠ 0)
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_int : IntegrableOn (fun y ↦ θ y * f y) (Ioi (0 : ℝ)) volume) :
    IsSchrodingerInhomSolOn V ζ f (dirichletIntegral θ φ w f)
      (dirichletIntegralDeriv θ θ' φ φ' w f) (Ioi (0 : ℝ)) :=
  fun _ hx ↦
    ⟨(hasDerivAt_dirichletIntegral hθ hφ hf_cont hf_int hx).hasDerivWithinAt,
      (hasDerivAt_dirichletIntegralDeriv hθ hφ hφ0 hφ'0 hw hw_ne hf_cont hf_int
        hx).hasDerivWithinAt⟩

/-! ### Krein Coefficient Matrix, Krein Kernel, and Lemma 2.1 -/

/-- The `2 \times 2` Krein resolvent coefficient matrix `\Lambda(\zeta) = (\lambda_{j,l})_{j,l=1}^2`
from Lemma 2.1, with the corrected `-` sign on `\lambda_{2,1}`. -/
noncomputable def kreinCoeffMatrix (ϕ a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦
    match j, l with
    | 0, 0 => -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2))
    | 0, 1 =>
      (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)
    | 1, 0 => -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂))
    | 1, 1 => -(((b : ℂ) * (w₁' / w₁) - d) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2))

/-- Definitional unfolding of `kreinCoeffMatrix`. -/
theorem kreinCoeffMatrix_def (ϕ a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' =
      Matrix.of fun j l ↦
        match j, l with
        | 0, 0 =>
          -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2))
        | 0, 1 =>
          (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) /
            (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)
        | 1, 0 => -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂))
        | 1, 1 =>
          -(((b : ℂ) * (w₁' / w₁) - d) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2)) := by
  rw [kreinCoeffMatrix]
  ext j l
  fin_cases j <;> fin_cases l <;> rfl

/-- `(0, 0)` entry `\lambda_{1,1}` of `kreinCoeffMatrix`. -/
@[simp]
theorem kreinCoeffMatrix_zero_zero (ϕ a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' 0 0 =
      -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2)) := by
  simp [kreinCoeffMatrix_def]

/-- `(0, 1)` entry `\lambda_{1,2}` of `kreinCoeffMatrix`. -/
@[simp]
theorem kreinCoeffMatrix_zero_one (ϕ a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' 0 1 =
      (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) /
        (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) := by
  simp [kreinCoeffMatrix_def]

/-- `(1, 0)` entry `\lambda_{2,1}` of `kreinCoeffMatrix`. -/
@[simp]
theorem kreinCoeffMatrix_one_zero (ϕ a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' 1 0 =
      -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) := by
  simp [kreinCoeffMatrix_def]

/-- `(1, 1)` entry `\lambda_{2,2}` of `kreinCoeffMatrix`. -/
@[simp]
theorem kreinCoeffMatrix_one_one (ϕ a b c d : ℝ) (w₁ w₁' w₂ w₂' : ℂ) :
    kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' 1 1 =
      -(((b : ℂ) * (w₁' / w₁) - d) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2)) := by
  simp [kreinCoeffMatrix_def]

/-- Krein's resolvent kernel (`\eqref{krein}`):
`R_{j,l}^{\mathcal{A}}(x, y; z) = R_{j,l}^D(x, y; z) + \lambda_{j,l} \theta_j(x)\theta_l(y)`. -/
noncomputable def kreinKernel (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (j l : Fin 2) (x y : ℝ) : ℂ :=
  decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ j l x y +
    kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' j l *
      (if j = 0 then θ₁ x else θ₂ x) * (if l = 0 then θ₁ y else θ₂ y)

/-- Definitional unfolding of `kreinKernel`. -/
theorem kreinKernel_def (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (j l : Fin 2) (x y : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' j l x y =
      decoupledDirichletKernel θ₁ φ₁ θ₂ φ₂ w₁ w₂ j l x y +
        kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' j l *
          (if j = 0 then θ₁ x else θ₂ x) * (if l = 0 then θ₁ y else θ₂ y) := by
  rw [kreinKernel]

/-- Action of the Krein integral kernel with coefficient matrix `\Lambda` on `(f_1, f_2)`,
given by `\psi_j(x) = (R_{e_j}^D f_j)(x) + \theta_j(x)\sum_{l=1}^2 \Lambda_{j,l}\int_0^\infty
\theta_l f_l`. -/
noncomputable def kreinIntegral (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) (j : Fin 2) (x : ℝ) : ℂ :=
  let I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
  let I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
  if j = 0 then
    dirichletIntegral θ₁ φ₁ w₁ f₁ x + θ₁ x * (Λ 0 0 * I₁ + Λ 0 1 * I₂)
  else
    dirichletIntegral θ₂ φ₂ w₂ f₂ x + θ₂ x * (Λ 1 0 * I₁ + Λ 1 1 * I₂)

/-- Definitional unfolding of `kreinIntegral`. -/
theorem kreinIntegral_def (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₂ : ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) (j : Fin 2) (x : ℝ) :
    kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ j x =
      let I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
      let I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
      if j = 0 then
        dirichletIntegral θ₁ φ₁ w₁ f₁ x + θ₁ x * (Λ 0 0 * I₁ + Λ 0 1 * I₂)
      else
        dirichletIntegral θ₂ φ₂ w₂ f₂ x + θ₂ x * (Λ 1 0 * I₁ + Λ 1 1 * I₂) := by
  rw [kreinIntegral]

/-- Spatial derivative `\psi_j'(x)` of `kreinIntegral`. -/
noncomputable def kreinIntegralDeriv (θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ) (w₁ w₂ : ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) (j : Fin 2) (x : ℝ) : ℂ :=
  let I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
  let I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
  if j = 0 then
    dirichletIntegralDeriv θ₁ θ₁' φ₁ φ₁' w₁ f₁ x + θ₁' x * (Λ 0 0 * I₁ + Λ 0 1 * I₂)
  else
    dirichletIntegralDeriv θ₂ θ₂' φ₂ φ₂' w₂ f₂ x + θ₂' x * (Λ 1 0 * I₁ + Λ 1 1 * I₂)

/-- Definitional unfolding of `kreinIntegralDeriv`. -/
theorem kreinIntegralDeriv_def (θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ) (w₁ w₂ : ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) (j : Fin 2) (x : ℝ) :
    kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ j x =
      let I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
      let I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
      if j = 0 then
        dirichletIntegralDeriv θ₁ θ₁' φ₁ φ₁' w₁ f₁ x + θ₁' x * (Λ 0 0 * I₁ + Λ 0 1 * I₂)
      else
        dirichletIntegralDeriv θ₂ θ₂' φ₂ φ₂' w₂ f₂ x + θ₂' x * (Λ 1 0 * I₁ + Λ 1 1 * I₂) := by
  rw [kreinIntegralDeriv]

/-- Boundary value `\psi_1(0)` of `kreinIntegral` at `x = 0`. -/
theorem kreinIntegral_zero_apply_zero {θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ} (hφ₁0 : φ₁ 0 = 0)
    (w₁ w₂ : ℂ) (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) :
    kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ 0 0 =
      θ₁ 0 * (Λ 0 0 * (∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y) +
        Λ 0 1 * (∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y)) := by
  simp [kreinIntegral_def, hφ₁0]

/-- Boundary value `\psi_2(0)` of `kreinIntegral` at `x = 0`. -/
theorem kreinIntegral_one_apply_zero {θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ} (hφ₂0 : φ₂ 0 = 0)
    (w₁ w₂ : ℂ) (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) :
    kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ 1 0 =
      θ₂ 0 * (Λ 1 0 * (∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y) +
        Λ 1 1 * (∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y)) := by
  simp [kreinIntegral_def, hφ₂0]

/-- Boundary derivative `\psi_1'(0)` of `kreinIntegral` at `x = 0`. -/
theorem kreinIntegralDeriv_zero_apply_zero {θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ}
    (hφ₁'0 : φ₁' 0 = 1) (w₁ w₂ : ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) :
    kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ 0 0 =
      (∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y) / w₁ +
        θ₁' 0 * (Λ 0 0 * (∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y) +
          Λ 0 1 * (∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y)) := by
  simp [kreinIntegralDeriv_def, dirichletIntegralDeriv_zero hφ₁'0]

/-- Boundary derivative `\psi_2'(0)` of `kreinIntegral` at `x = 0`. -/
theorem kreinIntegralDeriv_one_apply_zero {θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ}
    (hφ₂'0 : φ₂' 0 = 1) (w₁ w₂ : ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (f₁ f₂ : ℝ → ℂ) :
    kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ 1 0 =
      (∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y) / w₂ +
        θ₂' 0 * (Λ 1 0 * (∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y) +
          Λ 1 1 * (∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y)) := by
  simp [kreinIntegralDeriv_def, dirichletIntegralDeriv_zero hφ₂'0]

/-- Each component `\psi_j` of `kreinIntegral` solves the inhomogeneous Schrödinger equation
`-\psi_j'' + (V_j - \zeta^2)\psi_j = f_j` on `(0, \infty)`. -/
theorem isSchrodingerInhomSolOn_kreinIntegral {V₁ V₂ : ℝ → ℝ} {ζ : ℂ}
    {θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ} {w₁ w₂ : ℂ}
    (hθ₁ : IsSchrodingerSolOn V₁ ζ θ₁ θ₁' (Ici (0 : ℝ)))
    (hφ₁ : IsSchrodingerSolOn V₁ ζ φ₁ φ₁' (Ici (0 : ℝ)))
    (hθ₂ : IsSchrodingerSolOn V₂ ζ θ₂ θ₂' (Ici (0 : ℝ)))
    (hφ₂ : IsSchrodingerSolOn V₂ ζ φ₂ φ₂' (Ici (0 : ℝ)))
    (hφ₁0 : φ₁ 0 = 0) (hφ₁'0 : φ₁' 0 = 1) (hw₁ : θ₁ 0 = w₁) (hw₁_ne : w₁ ≠ 0)
    (hφ₂0 : φ₂ 0 = 0) (hφ₂'0 : φ₂' 0 = 1) (hw₂ : θ₂ 0 = w₂) (hw₂_ne : w₂ ≠ 0)
    {f₁ f₂ : ℝ → ℂ} (hf₁_cont : ContinuousOn f₁ (Ici (0 : ℝ)))
    (hf₁_int : IntegrableOn (fun y ↦ θ₁ y * f₁ y) (Ioi (0 : ℝ)) volume)
    (hf₂_cont : ContinuousOn f₂ (Ici (0 : ℝ)))
    (hf₂_int : IntegrableOn (fun y ↦ θ₂ y * f₂ y) (Ioi (0 : ℝ)) volume)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    IsSchrodingerInhomSolOn (if j = 0 then V₁ else V₂) ζ (if j = 0 then f₁ else f₂)
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ j)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ j)
      (Ioi (0 : ℝ)) := by
  intro x hx
  have hx_ici : x ∈ Ici (0 : ℝ) := le_of_lt hx
  have hθ₁_sol := isSchrodingerSolOn_iff.mp hθ₁
  have hθ₂_sol := isSchrodingerSolOn_iff.mp hθ₂
  set I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
  set I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
  fin_cases j
  · have hD := isSchrodingerInhomSolOn_dirichletIntegral hθ₁ hφ₁ hφ₁0 hφ₁'0 hw₁ hw₁_ne
      hf₁_cont hf₁_int x hx
    simp only [Fin.zero_eta, ↓reduceIte, kreinIntegral_def, kreinIntegralDeriv_def]
    set c₁ : ℂ := Λ 0 0 * I₁ + Λ 0 1 * I₂
    refine ⟨hD.1.add ((hθ₁_sol x hx_ici).1.mono Ioi_subset_Ici_self |>.mul_const c₁), ?_⟩
    have h2 := hD.2.add ((hθ₁_sol x hx_ici).2.mono Ioi_subset_Ici_self |>.mul_const c₁)
    refine h2.congr_deriv ?_
    ring
  · have hD := isSchrodingerInhomSolOn_dirichletIntegral hθ₂ hφ₂ hφ₂0 hφ₂'0 hw₂ hw₂_ne
      hf₂_cont hf₂_int x hx
    simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, kreinIntegral_def, kreinIntegralDeriv_def]
    set c₂ : ℂ := Λ 1 0 * I₁ + Λ 1 1 * I₂
    refine ⟨hD.1.add ((hθ₂_sol x hx_ici).1.mono Ioi_subset_Ici_self |>.mul_const c₂), ?_⟩
    have h2 := hD.2.add ((hθ₂_sol x hx_ici).2.mono Ioi_subset_Ici_self |>.mul_const c₂)
    refine h2.congr_deriv ?_
    ring

private lemma kreinCoeffMatrix_coeff_eq₁ {ϕ a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0) :
    let Λ := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
    w₁ * Λ 0 0 = exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 0) := by
  dsimp only
  rw [kreinCoeffMatrix_zero_zero, kreinCoeffMatrix_one_zero]
  have hexp : exp (I * (ϕ : ℂ)) * exp (-I * (ϕ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    w₁ * -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2))
        = -(((a : ℂ) * w₂ + (b : ℂ) * w₂') / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) := by
      field_simp [hw₁, hw₂, hL]
    _ = (exp (I * (ϕ : ℂ)) * exp (-I * (ϕ : ℂ))) *
          -(((a : ℂ) * w₂ + (b : ℂ) * w₂') / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) := by
      rw [hexp, one_mul]
    _ = exp (I * (ϕ : ℂ)) *
          (((a : ℂ) * w₂ + (b : ℂ) * w₂') *
            -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂))) := by
      ring

private lemma kreinCoeffMatrix_coeff_eq₂ {ϕ a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0) :
    let Λ := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
    w₁ * Λ 0 1 = exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 1 + (b : ℂ) / w₂) := by
  dsimp only
  rw [kreinCoeffMatrix_zero_one, kreinCoeffMatrix_one_one]
  set L := charFuncL a b c d w₁ w₁' w₂ w₂'
  have hL_def : L * w₁ * w₂ =
      (a : ℂ) * w₁' * w₂ - (d : ℂ) * w₁ * w₂' + (b : ℂ) * w₁' * w₂' - (c : ℂ) * w₁ * w₂ := by
    have hmul : charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ = charNumN a b c d w₁ w₁' w₂ w₂' :=
      charFuncL_mul_eq_charNumN hw₁ hw₂
    rwa [charNumN_def] at hmul
  apply eq_of_sub_eq_zero
  field_simp [hw₁, hw₂, hL]
  linear_combination -((b : ℂ) * exp (I * (ϕ : ℂ)) * hL_def)

private lemma kreinCoeffMatrix_coeff_eq₃ {ϕ a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0) :
    let Λ := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
    1 / w₁ + w₁' * Λ 0 0 = exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 0) := by
  dsimp only
  rw [kreinCoeffMatrix_zero_zero, kreinCoeffMatrix_one_zero]
  have hexp : exp (I * (ϕ : ℂ)) * exp (-I * (ϕ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hL_id : charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ -
      w₁' * ((a : ℂ) * w₂ + (b : ℂ) * w₂') = -((c : ℂ) * w₂ + (d : ℂ) * w₂') * w₁ := by
    rw [charFuncL_def]
    field_simp [hw₁, hw₂]
    ring
  calc
    1 / w₁ +
        w₁' * -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2))
        = (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ - w₁' * ((a : ℂ) * w₂ + (b : ℂ) * w₂')) /
            (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2 * w₂) := by
      field_simp [hw₁, hw₂, hL]
      ring
    _ = (-((c : ℂ) * w₂ + (d : ℂ) * w₂') * w₁) /
          (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2 * w₂) := by
      rw [hL_id]
    _ = -(((c : ℂ) * w₂ + (d : ℂ) * w₂') / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) := by
      field_simp [hw₁, hw₂, hL]
    _ = (exp (I * (ϕ : ℂ)) * exp (-I * (ϕ : ℂ))) *
          -(((c : ℂ) * w₂ + (d : ℂ) * w₂') / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) := by
      rw [hexp, one_mul]
    _ = exp (I * (ϕ : ℂ)) *
          (((c : ℂ) * w₂ + (d : ℂ) * w₂') *
            -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂))) := by
      ring

private lemma kreinCoeffMatrix_coeff_eq₄ {ϕ a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0) :
    let Λ := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
    w₁' * Λ 0 1 = exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 1 + (d : ℂ) / w₂) := by
  dsimp only
  rw [kreinCoeffMatrix_zero_one, kreinCoeffMatrix_one_one]
  set L := charFuncL a b c d w₁ w₁' w₂ w₂'
  have hL_def : L * w₁ * w₂ =
      (a : ℂ) * w₁' * w₂ - (d : ℂ) * w₁ * w₂' + (b : ℂ) * w₁' * w₂' - (c : ℂ) * w₁ * w₂ := by
    have hmul : charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ = charNumN a b c d w₁ w₁' w₂ w₂' :=
      charFuncL_mul_eq_charNumN hw₁ hw₂
    rwa [charNumN_def] at hmul
  apply eq_of_sub_eq_zero
  field_simp [hw₁, hw₂, hL]
  linear_combination -((d : ℂ) * exp (I * (ϕ : ℂ)) * hL_def)

/-- **Lemma 2.1 (Existence / Boundary Satisfaction)**: With
`\Lambda = \mathrm{kreinCoeffMatrix}`, the Krein resolvent integral `\psi = R_V^{\mathcal{A}} f`
satisfies the generalized point interaction matching condition `PointInteractionBC ϕ a b c d` at
`x = 0` for every pair `(f_1, f_2)`. -/
theorem kreinIntegral_satisfies_pointInteractionBC {ϕ a b c d : ℝ}
    {θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ} {w₁ w₁' w₂ w₂' : ℂ}
    (hφ₁0 : φ₁ 0 = 0) (hφ₁'0 : φ₁' 0 = 1) (hθ₁0 : θ₁ 0 = w₁) (hθ₁'0 : θ₁' 0 = w₁')
    (hφ₂0 : φ₂ 0 = 0) (hφ₂'0 : φ₂' 0 = 1) (hθ₂0 : θ₂ 0 = w₂) (hθ₂'0 : θ₂' 0 = w₂')
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0)
    (f₁ f₂ : ℝ → ℂ) :
    let Λ := kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂'
    PointInteractionBC ϕ a b c d
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ 0 0)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ 0 0)
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ 1 0)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ 1 0) := by
  dsimp only
  rw [pointInteractionBC_iff,
    kreinIntegral_zero_apply_zero hφ₁0, kreinIntegral_one_apply_zero hφ₂0,
    kreinIntegralDeriv_zero_apply_zero hφ₁'0, kreinIntegralDeriv_one_apply_zero hφ₂'0,
    hθ₁0, hθ₁'0, hθ₂0, hθ₂'0]
  have h1 := kreinCoeffMatrix_coeff_eq₁ (ϕ := ϕ) hw₁ hw₂ hL
  have h2 := kreinCoeffMatrix_coeff_eq₂ (ϕ := ϕ) hw₁ hw₂ hL
  have h3 := kreinCoeffMatrix_coeff_eq₃ (ϕ := ϕ) hw₁ hw₂ hL
  have h4 := kreinCoeffMatrix_coeff_eq₄ (ϕ := ϕ) hw₁ hw₂ hL
  dsimp only at h1 h2 h3 h4
  set I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
  set I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
  constructor
  · linear_combination I₁ * h1 + I₂ * h2
  · linear_combination I₁ * h3 + I₂ * h4

/-- **Lemma 2.1 (Uniqueness from Coefficient Equations)**: Any
`2 \times 2` matrix `\Lambda` whose entries satisfy the four linear coefficient equations
obtained from `\eqref{wi}` and `\eqref{wdi}` must equal `kreinCoeffMatrix`. -/
theorem kreinCoeffMatrix_unique_of_coeff_eqs {ϕ a b c d : ℝ} {w₁ w₁' w₂ w₂' : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0)
    {Λ : Matrix (Fin 2) (Fin 2) ℂ}
    (heq₁ : w₁ * Λ 0 0 = exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 0))
    (heq₂ : w₁ * Λ 0 1 =
      exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 1 + (b : ℂ) / w₂))
    (heq₃ : 1 / w₁ + w₁' * Λ 0 0 =
      exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 0))
    (heq₄ : w₁' * Λ 0 1 =
      exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 1 + (d : ℂ) / w₂)) :
    Λ = kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' := by
  have hexp_pos : exp (I * (ϕ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_mul : exp (-I * (ϕ : ℂ)) * exp (I * (ϕ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hdet_sys : exp (I * (ϕ : ℂ)) *
      (w₁' * ((a : ℂ) * w₂ + (b : ℂ) * w₂') - w₁ * ((c : ℂ) * w₂ + (d : ℂ) * w₂')) =
      exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) := by
    rw [charFuncL_def]
    congr 1
    field_simp [hw₁, hw₂]
    ring
  have h_col1 : exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0 = -1 := by
    calc
      exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0
          = exp (I * (ϕ : ℂ)) *
              (w₁' * ((a : ℂ) * w₂ + (b : ℂ) * w₂') - w₁ * ((c : ℂ) * w₂ + (d : ℂ) * w₂')) *
              Λ 1 0 := by rw [hdet_sys]
      _ = w₁' * (exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 0)) -
            w₁ * (exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 0)) := by ring
      _ = w₁' * (w₁ * Λ 0 0) - w₁ * (1 / w₁ + w₁' * Λ 0 0) := by rw [← heq₁, ← heq₃]
      _ = -1 := by
        field_simp [hw₁]
        ring
  have hΛ10 : Λ 1 0 = -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) := by
    have hmul : exp (-I * (ϕ : ℂ)) *
        (exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0) =
        exp (-I * (ϕ : ℂ)) * (-1) :=
      congrArg (fun z ↦ exp (-I * (ϕ : ℂ)) * z) h_col1
    have h1 : exp (-I * (ϕ : ℂ)) *
        (exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0) =
        (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0 := by
      calc
        exp (-I * (ϕ : ℂ)) *
            (exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0)
            = (exp (-I * (ϕ : ℂ)) * exp (I * (ϕ : ℂ))) *
                (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0 := by ring
        _ = (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 0 := by rw [hexp_mul, one_mul]
    rw [h1, mul_neg, mul_one] at hmul
    have hprod_ne : charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hL hw₁) hw₂
    exact eq_of_sub_eq_zero (by
      rw [sub_neg_eq_add, neg_mul]
      field_simp [hprod_ne]
      rw [← neg_mul]
      linear_combination hmul)
  have hΛ00 : Λ 0 0 =
      -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2)) := by
    rw [hΛ10] at heq₁
    have h1 := kreinCoeffMatrix_coeff_eq₁ (ϕ := ϕ) hw₁ hw₂ hL
    dsimp only at h1
    rw [kreinCoeffMatrix_zero_zero, kreinCoeffMatrix_one_zero] at h1
    have hdiff : w₁ * (Λ 0 0 -
        -(((a : ℂ) + (b : ℂ) * (w₂' / w₂)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2))) = 0 := by
      linear_combination heq₁ - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hw₁)
  have h_col2 : exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 1 =
      exp (I * (ϕ : ℂ)) * (-(((b : ℂ) * (w₁' / w₁) - d) * (w₁ / w₂))) := by
    calc
      exp (I * (ϕ : ℂ)) * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 1
          = exp (I * (ϕ : ℂ)) *
              (w₁' * ((a : ℂ) * w₂ + (b : ℂ) * w₂') - w₁ * ((c : ℂ) * w₂ + (d : ℂ) * w₂')) *
              Λ 1 1 := by rw [hdet_sys]
      _ = w₁' * (exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 1 + (b : ℂ) / w₂)) -
            w₁ * (exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 1 + (d : ℂ) / w₂)) -
            exp (I * (ϕ : ℂ)) * (w₁' * ((b : ℂ) / w₂) - w₁ * ((d : ℂ) / w₂)) := by ring
      _ = w₁' * (w₁ * Λ 0 1) - w₁ * (w₁' * Λ 0 1) -
            exp (I * (ϕ : ℂ)) * (w₁' * ((b : ℂ) / w₂) - w₁ * ((d : ℂ) / w₂)) := by
        rw [← heq₂, ← heq₄]
      _ = exp (I * (ϕ : ℂ)) * (-(((b : ℂ) * (w₁' / w₁) - d) * (w₁ / w₂))) := by
        field_simp [hw₁, hw₂]
        ring
  have h_col2' : (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 1 =
      -(((b : ℂ) * (w₁' / w₁) - d) * (w₁ / w₂)) := by
    have hmul : exp (I * (ϕ : ℂ)) *
        ((charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 1) =
        exp (I * (ϕ : ℂ)) * (-(((b : ℂ) * (w₁' / w₁) - d) * (w₁ / w₂))) := by
      simpa only [mul_assoc] using h_col2
    exact mul_left_cancel₀ hexp_pos hmul
  have h_col2'' : w₁ * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2 * Λ 1 1) =
      w₁ * (-((b : ℂ) * (w₁' / w₁) - d)) := by
    calc
      w₁ * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2 * Λ 1 1)
          = w₂ * ((charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) * Λ 1 1) := by ring
      _ = w₂ * (-(((b : ℂ) * (w₁' / w₁) - d) * (w₁ / w₂))) := by rw [h_col2']
      _ = w₁ * (-((b : ℂ) * (w₁' / w₁) - d)) := by
        field_simp [hw₂]
  have hΛ11 : Λ 1 1 =
      -(((b : ℂ) * (w₁' / w₁) - d) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2)) := by
    have hcancel' : w₁ * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2 * Λ 1 1) =
        -((b : ℂ) * w₁' - (d : ℂ) * w₁) := by
      calc
        w₁ * (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2 * Λ 1 1)
            = w₁ * (-((b : ℂ) * (w₁' / w₁) - d)) := h_col2''
        _ = -((b : ℂ) * w₁' - (d : ℂ) * w₁) := by
          field_simp [hw₁]
    apply eq_of_sub_eq_zero
    rw [sub_neg_eq_add]
    field_simp [hw₁, hw₂, hL]
    linear_combination hcancel'
  have hΛ01 : Λ 0 1 =
      (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) /
        (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂) := by
    rw [hΛ11] at heq₂
    have h2 := kreinCoeffMatrix_coeff_eq₂ (ϕ := ϕ) hw₁ hw₂ hL
    dsimp only at h2
    rw [kreinCoeffMatrix_zero_one, kreinCoeffMatrix_one_one] at h2
    have hdiff : w₁ * (Λ 0 1 -
        (((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) /
          (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) = 0 := by
      linear_combination heq₂ - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hw₁)
  ext j l
  fin_cases j <;> fin_cases l
  · simpa using hΛ00
  · simpa using hΛ01
  · simpa using hΛ10
  · simpa using hΛ11

/-- **Lemma 2.1 (Uniqueness from Boundary Conditions on Test Data)**:
If a `2 \times 2` matrix `\Lambda` produces Krein resolvent integrals satisfying
`PointInteractionBC ϕ a b c d` at `x = 0` for two pairs of source functions `(f_1, f_2)` and
`(g_1, g_2)` whose moment matrix `(\int_0^\infty \theta_l h_l)` is invertible, then
`\Lambda = \mathrm{kreinCoeffMatrix}`. -/
theorem kreinCoeffMatrix_unique_of_bc {ϕ a b c d : ℝ}
    {θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ → ℂ} {w₁ w₁' w₂ w₂' : ℂ}
    (hφ₁0 : φ₁ 0 = 0) (hφ₁'0 : φ₁' 0 = 1) (hθ₁0 : θ₁ 0 = w₁) (hθ₁'0 : θ₁' 0 = w₁')
    (hφ₂0 : φ₂ 0 = 0) (hφ₂'0 : φ₂' 0 = 1) (hθ₂0 : θ₂ 0 = w₂) (hθ₂'0 : θ₂' 0 = w₂')
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hL : charFuncL a b c d w₁ w₁' w₂ w₂' ≠ 0)
    {Λ : Matrix (Fin 2) (Fin 2) ℂ} {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hdet :
      (∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y) * (∫ y in Ioi (0 : ℝ), θ₂ y * g₂ y) -
        (∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y) * (∫ y in Ioi (0 : ℝ), θ₁ y * g₁ y) ≠ 0)
    (hbc_f : PointInteractionBC ϕ a b c d
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ 0 0)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ 0 0)
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ f₁ f₂ 1 0)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ f₁ f₂ 1 0))
    (hbc_g : PointInteractionBC ϕ a b c d
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ g₁ g₂ 0 0)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ g₁ g₂ 0 0)
      (kreinIntegral θ₁ φ₁ θ₂ φ₂ w₁ w₂ Λ g₁ g₂ 1 0)
      (kreinIntegralDeriv θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' w₁ w₂ Λ g₁ g₂ 1 0)) :
    Λ = kreinCoeffMatrix ϕ a b c d w₁ w₁' w₂ w₂' := by
  rw [pointInteractionBC_iff,
    kreinIntegral_zero_apply_zero hφ₁0, kreinIntegral_one_apply_zero hφ₂0,
    kreinIntegralDeriv_zero_apply_zero hφ₁'0, kreinIntegralDeriv_one_apply_zero hφ₂'0,
    hθ₁0, hθ₁'0, hθ₂0, hθ₂'0] at hbc_f hbc_g
  set I₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * f₁ y
  set I₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * f₂ y
  set J₁ := ∫ y in Ioi (0 : ℝ), θ₁ y * g₁ y
  set J₂ := ∫ y in Ioi (0 : ℝ), θ₂ y * g₂ y
  set E₁ := w₁ * Λ 0 0 - exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 0)
  set E₂ := w₁ * Λ 0 1 -
    exp (I * (ϕ : ℂ)) * (((a : ℂ) * w₂ + (b : ℂ) * w₂') * Λ 1 1 + (b : ℂ) / w₂)
  set E₃ := 1 / w₁ + w₁' * Λ 0 0 -
    exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 0)
  set E₄ := w₁' * Λ 0 1 -
    exp (I * (ϕ : ℂ)) * (((c : ℂ) * w₂ + (d : ℂ) * w₂') * Λ 1 1 + (d : ℂ) / w₂)
  have hf1 : I₁ * E₁ + I₂ * E₂ = 0 := by
    dsimp only [E₁, E₂]
    linear_combination hbc_f.1
  have hg1 : J₁ * E₁ + J₂ * E₂ = 0 := by
    dsimp only [E₁, E₂]
    linear_combination hbc_g.1
  have hf2 : I₁ * E₃ + I₂ * E₄ = 0 := by
    dsimp only [E₃, E₄]
    linear_combination hbc_f.2
  have hg2 : J₁ * E₃ + J₂ * E₄ = 0 := by
    dsimp only [E₃, E₄]
    linear_combination hbc_g.2
  have hE1 : E₁ = 0 := by
    have hmul : (I₁ * J₂ - I₂ * J₁) * E₁ = 0 := by linear_combination J₂ * hf1 - I₂ * hg1
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hE2 : E₂ = 0 := by
    have hmul : (I₁ * J₂ - I₂ * J₁) * E₂ = 0 := by linear_combination I₁ * hg1 - J₁ * hf1
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hE3 : E₃ = 0 := by
    have hmul : (I₁ * J₂ - I₂ * J₁) * E₃ = 0 := by linear_combination J₂ * hf2 - I₂ * hg2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hE4 : E₄ = 0 := by
    have hmul : (I₁ * J₂ - I₂ * J₁) * E₄ = 0 := by linear_combination I₁ * hg2 - J₁ * hf2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  exact kreinCoeffMatrix_unique_of_coeff_eqs hw₁ hw₂ hL
    (sub_eq_zero.mp hE1) (sub_eq_zero.mp hE2) (sub_eq_zero.mp hE3) (sub_eq_zero.mp hE4)

/-! ### Perturbed and Unperturbed Resolvent Kernel Formulas (`\eqref{thmeq1}`, `\eqref{thmeq2}`) -/

/-- `(0, 0)` entry of the perturbed Krein resolvent kernel (`\eqref{thmeq1}`). -/
theorem kreinKernel_zero_zero (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (x y : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' 0 0 x y =
      dirichletKernel θ₁ φ₁ w₁ x y -
        (((a : ℂ) + (b : ℂ) * (w₂' / w₂)) /
          (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2)) * (θ₁ x * θ₁ y) := by
  simp only [kreinKernel_def, decoupledDirichletKernel_zero_zero, kreinCoeffMatrix_zero_zero,
    ↓reduceIte]
  ring

/-- `(0, 1)` entry of the perturbed Krein resolvent kernel (`\eqref{thmeq1}`). -/
theorem kreinKernel_zero_one (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (x y : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' 0 1 x y =
      ((((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) /
        (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) * (θ₁ x * θ₂ y) := by
  simp only [kreinKernel_def, decoupledDirichletKernel_zero_one, kreinCoeffMatrix_zero_one,
    ↓reduceIte, one_ne_zero]
  ring

/-- `(1, 0)` entry of the perturbed Krein resolvent kernel (`\eqref{thmeq1}`). -/
theorem kreinKernel_one_zero (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (x y : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' 1 0 x y =
      -(exp (-I * (ϕ : ℂ)) / (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ * w₂)) *
        (θ₂ x * θ₁ y) := by
  simp only [kreinKernel_def, decoupledDirichletKernel_one_zero, kreinCoeffMatrix_one_zero,
    one_ne_zero, ↓reduceIte]
  ring

/-- `(1, 1)` entry of the perturbed Krein resolvent kernel (`\eqref{thmeq1}`). -/
theorem kreinKernel_one_one (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (x y : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' 1 1 x y =
      dirichletKernel θ₂ φ₂ w₂ x y -
        (((b : ℂ) * (w₁' / w₁) - d) /
          (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2)) * (θ₂ x * θ₂ y) := by
  simp only [kreinKernel_def, decoupledDirichletKernel_one_one, kreinCoeffMatrix_one_one,
    one_ne_zero, ↓reduceIte]
  ring

/-- Diagonal `(0, 0)` entry `R_{1,1}^{\mathcal{A}}(x, x; z)` of the perturbed resolvent kernel. -/
theorem kreinKernel_diag_zero_zero (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (x : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' 0 0 x x =
      dirichletKernel θ₁ φ₁ w₁ x x -
        (((a : ℂ) + (b : ℂ) * (w₂' / w₂)) /
          (charFuncL a b c d w₁ w₁' w₂ w₂' * w₁ ^ 2)) * θ₁ x ^ 2 := by
  rw [kreinKernel_zero_zero, ← sq (θ₁ x)]

/-- Diagonal `(1, 1)` entry `R_{2,2}^{\mathcal{A}}(x, x; z)` of the perturbed resolvent kernel. -/
theorem kreinKernel_diag_one_one (ϕ a b c d : ℝ) (θ₁ φ₁ θ₂ φ₂ : ℝ → ℂ) (w₁ w₁' w₂ w₂' : ℂ)
    (x : ℝ) :
    kreinKernel ϕ a b c d θ₁ φ₁ θ₂ φ₂ w₁ w₁' w₂ w₂' 1 1 x x =
      dirichletKernel θ₂ φ₂ w₂ x x -
        (((b : ℂ) * (w₁' / w₁) - d) /
          (charFuncL a b c d w₁ w₁' w₂ w₂' * w₂ ^ 2)) * θ₂ x ^ 2 := by
  rw [kreinKernel_one_one, ← sq (θ₂ x)]

/-- Unperturbed (`V = 0`) Krein resolvent kernel `R_{0,(j,l)}^{\mathcal{A}}(x, y; z)`. -/
noncomputable def freeKreinKernel (ϕ a b c d : ℝ) (ζ : ℂ) (j l : Fin 2) (x y : ℝ) : ℂ :=
  kreinKernel ϕ a b c d (freeJost ζ) (freeRegular ζ) (freeJost ζ) (freeRegular ζ)
    (freeJost ζ 0) (freeJostDeriv ζ 0) (freeJost ζ 0) (freeJostDeriv ζ 0) j l x y

/-- Definitional unfolding of `freeKreinKernel`. -/
theorem freeKreinKernel_def (ϕ a b c d : ℝ) (ζ : ℂ) (j l : Fin 2) (x y : ℝ) :
    freeKreinKernel ϕ a b c d ζ j l x y =
      kreinKernel ϕ a b c d (freeJost ζ) (freeRegular ζ) (freeJost ζ) (freeRegular ζ)
        (freeJost ζ 0) (freeJostDeriv ζ 0) (freeJost ζ 0) (freeJostDeriv ζ 0) j l x y := by
  rw [freeKreinKernel]

/-- `(0, 0)` entry of the unperturbed (`V = 0`) resolvent kernel (`\eqref{thmeq2}`). -/
theorem freeKreinKernel_zero_zero (ϕ a b c d : ℝ) (ζ : ℂ) (x y : ℝ) :
    freeKreinKernel ϕ a b c d ζ 0 0 x y =
      dirichletKernel (freeJost ζ) (freeRegular ζ) 1 x y -
        (((a : ℂ) + I * ζ * (b : ℂ)) / freeDenom a b c d ζ) *
          exp (I * ζ * ((x : ℂ) + (y : ℂ))) := by
  rw [freeKreinKernel_def, kreinKernel_zero_zero, freeCharFuncL_eq, freeJost_zero,
    freeJostDeriv_zero, freeJost_def, freeJost_def]
  simp only [div_one, one_pow, mul_one]
  rw [← Complex.exp_add]
  congr 3 <;> ring

/-- `(0, 1)` entry of the unperturbed (`V = 0`) resolvent kernel (`\eqref{thmeq2}`). -/
theorem freeKreinKernel_zero_one (ϕ a b c d : ℝ) (ζ : ℂ) (x y : ℝ) :
    freeKreinKernel ϕ a b c d ζ 0 1 x y =
      (((a : ℂ) * d - b * c) / freeDenom a b c d ζ) *
        exp (I * (ζ * ((x : ℂ) + (y : ℂ)) + (ϕ : ℂ))) := by
  rw [freeKreinKernel_def, kreinKernel_zero_one, freeCharFuncL_eq, freeJost_zero,
    freeJost_def, freeJost_def]
  simp only [mul_one]
  calc
    ((((a : ℂ) * d - b * c) * exp (I * (ϕ : ℂ))) / freeDenom a b c d ζ) *
        (exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ)))
        = (((a : ℂ) * d - b * c) / freeDenom a b c d ζ) *
            (exp (I * (ϕ : ℂ)) * (exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ)))) := by ring
    _ = (((a : ℂ) * d - b * c) / freeDenom a b c d ζ) *
          exp (I * (ζ * ((x : ℂ) + (y : ℂ)) + (ϕ : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring

/-- `(1, 0)` entry of the unperturbed (`V = 0`) resolvent kernel (`\eqref{thmeq2}`). -/
theorem freeKreinKernel_one_zero (ϕ a b c d : ℝ) (ζ : ℂ) (x y : ℝ) :
    freeKreinKernel ϕ a b c d ζ 1 0 x y =
      -((1 : ℂ) / freeDenom a b c d ζ) *
        exp (I * (ζ * ((x : ℂ) + (y : ℂ)) - (ϕ : ℂ))) := by
  rw [freeKreinKernel_def, kreinKernel_one_zero, freeCharFuncL_eq, freeJost_zero,
    freeJost_def, freeJost_def]
  simp only [mul_one]
  calc
    -(exp (-I * (ϕ : ℂ)) / freeDenom a b c d ζ) *
        (exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ)))
        = -((1 : ℂ) / freeDenom a b c d ζ) *
            (exp (-I * (ϕ : ℂ)) * (exp (I * ζ * (x : ℂ)) * exp (I * ζ * (y : ℂ)))) := by ring
    _ = -((1 : ℂ) / freeDenom a b c d ζ) *
          exp (I * (ζ * ((x : ℂ) + (y : ℂ)) - (ϕ : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring

/-- `(1, 1)` entry of the unperturbed (`V = 0`) resolvent kernel (`\eqref{thmeq2}`). -/
theorem freeKreinKernel_one_one (ϕ a b c d : ℝ) (ζ : ℂ) (x y : ℝ) :
    freeKreinKernel ϕ a b c d ζ 1 1 x y =
      dirichletKernel (freeJost ζ) (freeRegular ζ) 1 x y -
        ((I * ζ * (b : ℂ) - d) / freeDenom a b c d ζ) *
          exp (I * ζ * ((x : ℂ) + (y : ℂ))) := by
  rw [freeKreinKernel_def, kreinKernel_one_one, freeCharFuncL_eq, freeJost_zero,
    freeJostDeriv_zero, freeJost_def, freeJost_def]
  simp only [div_one, one_pow, mul_one]
  rw [← Complex.exp_add]
  congr 3 <;> ring

/-- Diagonal `(0, 0)` entry `R_{0,(1,1)}^{\mathcal{A}}(x, x; z)` of the unperturbed kernel. -/
theorem freeKreinKernel_diag_zero_zero (ϕ a b c d : ℝ) (ζ : ℂ) (x : ℝ) :
    freeKreinKernel ϕ a b c d ζ 0 0 x x =
      dirichletKernel (freeJost ζ) (freeRegular ζ) 1 x x -
        (((a : ℂ) + I * ζ * (b : ℂ)) / freeDenom a b c d ζ) *
          exp (2 * I * ζ * (x : ℂ)) := by
  rw [freeKreinKernel_zero_zero]
  congr 3
  ring

/-- Diagonal `(1, 1)` entry `R_{0,(2,2)}^{\mathcal{A}}(x, x; z)` of the unperturbed kernel. -/
theorem freeKreinKernel_diag_one_one (ϕ a b c d : ℝ) (ζ : ℂ) (x : ℝ) :
    freeKreinKernel ϕ a b c d ζ 1 1 x x =
      dirichletKernel (freeJost ζ) (freeRegular ζ) 1 x x -
        ((I * ζ * (b : ℂ) - d) / freeDenom a b c d ζ) *
          exp (2 * I * ζ * (x : ℂ)) := by
  rw [freeKreinKernel_one_one]
  congr 3
  ring

end Papers.arxiv_2301_11388
