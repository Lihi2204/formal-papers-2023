module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Alipour, "The dual reciprocity
   boundary elements method for one-dimensional nonlinear parabolic partial differential
   equations", arXiv:2305.12210, https://arxiv.org/abs/2305.12210v1, DOI:
   https://doi.org/10.22541/au.168434996.63834082/v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2305_12210.BoundaryIntegral
public import Papers.arxiv_2305_12210.ModelEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact Travelling-Wave Solutions and Benchmark Counterexamples

This module formalizes under standard Lean axioms the analytical benchmark solutions of Section 3
(Examples 1, 2, and 3) from Peyman Alipour, *"The dual reciprocity boundary elements method for
one-dimensional nonlinear parabolic partial differential equations"* (`arXiv:2305.12210v1`), and
connects each exact classical solution to the boundary integral formulation of Section 2.

We prove global smoothness, range bounds, explicit partial derivative identities, global vanishing
of `parabolicResidual`, classical initial-boundary value problem satisfaction via
`IsClassicalParabolicSolutionOn`, and collocation-node Green's boundary integral equations via
`boundaryIntegralLHS` for all three reaction-diffusion families:
1. the classic FitzHugh–Nagumo travelling front and its $\rho = -1$ real Newell–Whitehead
   specialization;
2. the generalized FitzHugh–Nagumo wave with time-dependent trigonometric advection, diffusion, and
   reaction coefficients; and
3. the generalized Fisher solitary wave for arbitrary positive exponent $\alpha > 0$, including its
   classic Fisher ($\alpha = 1$) and bistable Allen–Cahn ($\alpha = 2$) specializations on
   $[-2, 2] \times [0, 1]$.

## Main declarations

* `Papers.arxiv_2305_12210.fitzhughNagumoExact`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_fitzhughNagumoExact`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_newellWhiteheadExact`,
  `Papers.arxiv_2305_12210.boundaryIntegralLHS_fitzhughNagumoExact`: exact travelling-wave
  solution of the FitzHugh–Nagumo and real Newell–Whitehead equations and its boundary integral
  identity on interior-boundary collocation grids.
* `Papers.arxiv_2305_12210.genFitzhughNagumoExact`,
  `Papers.arxiv_2305_12210.parabolicResidual_genFitzhughNagumoExact_eq_zero`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_genFitzhughNagumoExact`,
  `Papers.arxiv_2305_12210.boundaryIntegralLHS_genFitzhughNagumoExact`: exact solution of the
  time-dependent generalized FitzHugh–Nagumo equation and its boundary integral equation when
  $\cos t \neq 0$ (in particular throughout $[0, 1]$).
* `Papers.arxiv_2305_12210.printedExampleTwoResidual_eq_neg_half`,
  `Papers.arxiv_2305_12210.not_isClassicalParabolicSolutionOn_printedExampleTwo`: evaluation and
  refutation for the literal reaction sign printed in Section 3.2.
* `Papers.arxiv_2305_12210.printedGeneralizedFisherCandidate`,
  `Papers.arxiv_2305_12210.printedGeneralizedFisherCandidate_residual_ne_zero`,
  `Papers.arxiv_2305_12210.not_isClassicalParabolicSolutionOn_printedGeneralizedFisherCandidate`:
  literal radical profile from Section 3.3 and its non-vanishing residual on $[-2, 2] \times [0, 1]$
  at $\alpha = 2$.
* `Papers.arxiv_2305_12210.generalizedFisherExact`,
  `Papers.arxiv_2305_12210.parabolicResidual_generalizedFisherExact_eq_zero`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_generalizedFisherExact`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_classicFisherExact`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_allenCahnExact`,
  `Papers.arxiv_2305_12210.boundaryIntegralLHS_generalizedFisherExact`: repaired exact generalized
  Fisher solitary wave for all $\alpha > 0$, its Fisher and Allen–Cahn specializations, and its
  uniform-grid boundary integral identity.

## Source correspondence

* Section 3.1, Example 1 (lines 424–486): `fitzhughNagumoExact`,
  `fitzhughNagumoExact_zero_time`, `timeDeriv_fitzhughNagumoExact`,
  `spaceDeriv_fitzhughNagumoExact`, `spaceLaplacian_fitzhughNagumoExact`,
  `isClassicalParabolicSolutionOn_fitzhughNagumoExact`,
  `isClassicalParabolicSolutionOn_newellWhiteheadExact`,
  `boundaryIntegralLHS_fitzhughNagumoExact`.
* Section 3.2, Example 2 (Eqs. (35)–(36), lines 487–543):
  `genFitzhughNagumoExact`, `spaceDeriv_genFitzhughNagumoExact`,
  `spaceLaplacian_genFitzhughNagumoExact`, `timeDeriv_genFitzhughNagumoExact`,
  `printedExampleTwoResidual_eq_neg_half`,
  `not_isClassicalParabolicSolutionOn_printedExampleTwo`,
  `parabolicResidual_genFitzhughNagumoExact_eq_zero`,
  `isClassicalParabolicSolutionOn_genFitzhughNagumoExact`,
  `boundaryIntegralLHS_genFitzhughNagumoExact`.
* Section 3.3, Example 3 (Eqs. (37)–(38), lines 544–558):
  `printedGeneralizedFisherCandidate`, `printedGeneralizedFisherCandidate_residual_ne_zero`,
  `not_isClassicalParabolicSolutionOn_printedGeneralizedFisherCandidate`,
  `generalizedFisherExact`, `parabolicResidual_generalizedFisherExact_eq_zero`,
  `isClassicalParabolicSolutionOn_generalizedFisherExact`,
  `isClassicalParabolicSolutionOn_classicFisherExact`,
  `isClassicalParabolicSolutionOn_allenCahnExact`,
  `boundaryIntegralLHS_generalizedFisherExact`.

## Formalization Notes

* In `arXiv:2305.12210v1`, Section 3.2 (Example 2, line 491), the time-dependent
  generalized FitzHugh–Nagumo equation is printed as
  $u_t + \cos(t) u_x - \cos(t) u_{xx} - 2\cos(t)(u(1 - u)(\rho - u)) = 0$ ($\eta(t) = 2\cos(t)$).
  Substituting the profile `genFitzhughNagumoExact` (Eq. (36), line 495) yields residual
  $-4\cos(t) u(1 - u)(\rho - u)$, which evaluates to $-1 / 2 \neq 0$ at $(x, t) = (0, 0) \in
  [-1, 1] \times [0, 1]$ for Table 2's parameter $\rho = 1$. With the opposite reaction sign
  $+2\cos(t) u(1 - u)(\rho - u)$ ($\eta(t) = -2\cos(t)$, matching the cited Triki–Wazwaz 2013 and
  Bhrawy 2013 equation), `genFitzhughNagumoExact` solves the PDE identically for all
  $\rho, x, t \in \mathbb{R}$.
* In `arXiv:2305.12210v1`, Section 3.3 (Example 3, lines 552–553), the wave
  number and wave speed denominator is printed with $\sqrt{\alpha + 4}$ rather than
  $\sqrt{2\alpha + 4}$. At the benchmark exponent $\alpha = 2$ (line 556) and point
  $(x, t) = (\sqrt{6} / 2, 0) \in [-2, 2] \times [0, 1]$, the literal expression
  `printedGeneralizedFisherCandidate` has residual $1 / 8 \neq 0$ for
  $u_t = u_{xx} + u(1 - u^\alpha)$. Replacing $\sqrt{\alpha + 4}$ by $\sqrt{2\alpha + 4}$ (matching
  Wang 1988 and Wazwaz–Gorguis 2004) yields `generalizedFisherExact`, which solves the generalized
  Fisher equation identically on $\mathbb{R} \times \mathbb{R}$ for every $\alpha > 0$.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2305_12210

/-! ## Internal Logistic-Hyperbolic Tangent Calculus Helpers -/

/-- Logistic-rescaled hyperbolic tangent profile
$L(\varphi) = \frac{1}{2} + \frac{1}{2}\tanh\varphi$ mapping $\mathbb{R}$ strictly into $(0, 1)$. -/
private noncomputable def logisticTanh (φ : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * Real.tanh φ

private theorem logisticTanh_zero : logisticTanh 0 = 1 / 2 := by
  simp [logisticTanh]

private theorem logisticTanh_pos (φ : ℝ) : 0 < logisticTanh φ := by
  unfold logisticTanh
  linarith [Real.neg_one_lt_tanh φ]

private theorem logisticTanh_lt_one (φ : ℝ) : logisticTanh φ < 1 := by
  unfold logisticTanh
  linarith [Real.tanh_lt_one φ]

private theorem logisticTanh_ne_zero (φ : ℝ) : logisticTanh φ ≠ 0 :=
  (logisticTanh_pos φ).ne'

private theorem one_sub_tanh_sq_eq_logisticTanh (φ : ℝ) :
    1 - Real.tanh φ ^ 2 = 4 * logisticTanh φ * (1 - logisticTanh φ) := by
  unfold logisticTanh
  ring

private theorem hasDerivAt_logisticTanh (φ : ℝ) :
    HasDerivAt logisticTanh (2 * logisticTanh φ * (1 - logisticTanh φ)) φ := by
  have ht : HasDerivAt Real.tanh (1 - Real.tanh φ ^ 2) φ := by
    rw [Real.one_sub_tanh_sq]
    exact Real.hasDerivAt_tanh φ
  have h : HasDerivAt logisticTanh ((1 / 2 : ℝ) * (1 - Real.tanh φ ^ 2)) φ :=
    (ht.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  convert h using 1
  rw [one_sub_tanh_sq_eq_logisticTanh]
  ring

private theorem hasDerivAt_comp_logisticTanh {g : ℝ → ℝ} {x g' : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ logisticTanh (g y))
      (2 * g' * logisticTanh (g x) * (1 - logisticTanh (g x))) x := by
  have h : HasDerivAt (fun y ↦ logisticTanh (g y))
      ((2 * logisticTanh (g x) * (1 - logisticTanh (g x))) * g') x :=
    (hasDerivAt_logisticTanh (g x)).comp x hg
  exact h.congr_deriv (by ring)

private theorem contDiff_logisticTanh {n : ℕ∞ω} : ContDiff ℝ n logisticTanh := by
  unfold logisticTanh
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_tanh)

private theorem hasDerivAt_affine_logisticTanh (k c x : ℝ) :
    HasDerivAt (fun y ↦ logisticTanh (k * y + c))
      (2 * k * logisticTanh (k * x + c) * (1 - logisticTanh (k * x + c))) x := by
  have hg : HasDerivAt (fun y ↦ k * y + c) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const c
  exact hasDerivAt_comp_logisticTanh hg

private theorem hasDerivAt_deriv_affine_logisticTanh (k c x : ℝ) :
    HasDerivAt
      (fun y ↦ 2 * k * logisticTanh (k * y + c) * (1 - logisticTanh (k * y + c)))
      (4 * k ^ 2 * logisticTanh (k * x + c) * (1 - logisticTanh (k * x + c)) *
        (1 - 2 * logisticTanh (k * x + c))) x := by
  have hS := hasDerivAt_affine_logisticTanh k c x
  have h1 := hS.const_mul (2 * k)
  have h2 := hS.const_sub 1
  convert h1.fun_mul h2 using 1
  ring

private theorem contDiff_two_affine_logisticTanh (k c : ℝ) :
    ContDiff ℝ 2 (fun y ↦ logisticTanh (k * y + c)) := by
  have hg : ContDiff ℝ 2 (fun y : ℝ ↦ k * y + c) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contDiff_logisticTanh.comp hg

private theorem hasDerivAt_rpow_affine_logisticTanh (m b p z : ℝ) :
    HasDerivAt (fun y ↦ logisticTanh (m * y + b) ^ p)
      (2 * m * p * logisticTanh (m * z + b) ^ p * (1 - logisticTanh (m * z + b))) z := by
  have hS := hasDerivAt_affine_logisticTanh m b z
  have hpos : 0 < logisticTanh (m * z + b) := logisticTanh_pos _
  have hrpow := hS.rpow_const (p := p) (Or.inl hpos.ne')
  have hexp : logisticTanh (m * z + b) ^ (p - 1) * logisticTanh (m * z + b) =
      logisticTanh (m * z + b) ^ p := by
    have h1 : logisticTanh (m * z + b) ^ (p - 1) * logisticTanh (m * z + b) ^ (1 : ℝ) =
        logisticTanh (m * z + b) ^ p := by
      rw [← Real.rpow_add hpos, sub_add_cancel]
    rwa [Real.rpow_one] at h1
  convert hrpow using 1
  rw [← hexp]
  ring

private theorem hasDerivAt_deriv_rpow_affine_logisticTanh (m b p z : ℝ) :
    HasDerivAt
      (fun y ↦ 2 * m * p * logisticTanh (m * y + b) ^ p * (1 - logisticTanh (m * y + b)))
      (4 * m ^ 2 * p * logisticTanh (m * z + b) ^ p * (1 - logisticTanh (m * z + b)) *
        (p * (1 - logisticTanh (m * z + b)) - logisticTanh (m * z + b))) z := by
  have hU := hasDerivAt_rpow_affine_logisticTanh m b p z
  have hS := hasDerivAt_affine_logisticTanh m b z
  have h1 := hU.const_mul (2 * m * p)
  have h2 := hS.const_sub 1
  convert h1.fun_mul h2 using 1
  ring

/-! ## FitzHugh–Nagumo and Real Newell–Whitehead Travelling Waves -/

/-- Exact travelling-wave profile
$$u(x, t) = \frac{1}{2} + \frac{1}{2} \tanh\left(\frac{1}{2\sqrt{2}}
  \left(x - \frac{2\rho - 1}{\sqrt{2}}\,t\right)\right)$$
for the classic one-dimensional FitzHugh–Nagumo equation
$u_t = u_{xx} - u(1 - u)(\rho - u)$. -/
noncomputable def fitzhughNagumoExact (ρ x t : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * Real.tanh ((1 / (2 * Real.sqrt 2)) * (x - ((2 * ρ - 1) / Real.sqrt 2) * t))

/-- Curried unfolding equation for `fitzhughNagumoExact`. -/
theorem fitzhughNagumoExact_def (ρ : ℝ) :
    fitzhughNagumoExact ρ = fun x t ↦
      1 / 2 + (1 / 2) *
        Real.tanh ((1 / (2 * Real.sqrt 2)) * (x - ((2 * ρ - 1) / Real.sqrt 2) * t)) := by rfl

/-- Pointwise evaluation of `fitzhughNagumoExact`. -/
@[simp, grind =]
theorem fitzhughNagumoExact_apply (ρ x t : ℝ) :
    fitzhughNagumoExact ρ x t =
      1 / 2 + (1 / 2) *
        Real.tanh ((1 / (2 * Real.sqrt 2)) * (x - ((2 * ρ - 1) / Real.sqrt 2) * t)) := by rfl

private theorem fitzhughNagumoExact_eq_logisticTanh (ρ x t : ℝ) :
    fitzhughNagumoExact ρ x t =
      logisticTanh ((1 / (2 * Real.sqrt 2)) * x + (-((2 * ρ - 1) / 4) * t)) := by
  rw [fitzhughNagumoExact_apply]
  unfold logisticTanh
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have harg : (1 / (2 * Real.sqrt 2)) * (x - ((2 * ρ - 1) / Real.sqrt 2) * t) =
      (1 / (2 * Real.sqrt 2)) * x + (-((2 * ρ - 1) / 4) * t) := by
    field_simp [hne]
    linear_combination 2 * (2 * ρ - 1) * t * h2
  rw [harg]

/-- Strict positivity $0 < u(x, t)$ of `fitzhughNagumoExact`. -/
theorem fitzhughNagumoExact_pos (ρ x t : ℝ) : 0 < fitzhughNagumoExact ρ x t := by
  rw [fitzhughNagumoExact_eq_logisticTanh]
  exact logisticTanh_pos _

/-- Upper bound $u(x, t) < 1$ of `fitzhughNagumoExact`. -/
theorem fitzhughNagumoExact_lt_one (ρ x t : ℝ) : fitzhughNagumoExact ρ x t < 1 := by
  rw [fitzhughNagumoExact_eq_logisticTanh]
  exact logisticTanh_lt_one _

/-- The FitzHugh–Nagumo travelling wave takes values strictly inside $(0, 1)$ everywhere on
$\mathbb{R} \times \mathbb{R}$. -/
theorem fitzhughNagumoExact_mem_Ioo (ρ x t : ℝ) :
    fitzhughNagumoExact ρ x t ∈ Set.Ioo 0 1 :=
  ⟨fitzhughNagumoExact_pos ρ x t, fitzhughNagumoExact_lt_one ρ x t⟩

/-- Initial profile $u(x, 0) = \frac{1}{2} + \frac{1}{2}\tanh\left(\frac{x}{2\sqrt{2}}\right)$ of
`fitzhughNagumoExact`. -/
theorem fitzhughNagumoExact_zero_time (ρ x : ℝ) :
    fitzhughNagumoExact ρ x 0 = 1 / 2 + (1 / 2) * Real.tanh (x / (2 * Real.sqrt 2)) := by
  rw [fitzhughNagumoExact_apply]
  have harg : (1 / (2 * Real.sqrt 2)) * (x - ((2 * ρ - 1) / Real.sqrt 2) * 0) =
      x / (2 * Real.sqrt 2) := by ring
  rw [harg]

private theorem hasDerivAt_time_fitzhughNagumoExact (ρ x t : ℝ) :
    HasDerivAt (fun s ↦ fitzhughNagumoExact ρ x s)
      (-((2 * ρ - 1) / 2) * fitzhughNagumoExact ρ x t * (1 - fitzhughNagumoExact ρ x t)) t := by
  have harg : ∀ s : ℝ,
      (1 / (2 * Real.sqrt 2)) * x + (-((2 * ρ - 1) / 4) * s) =
        (-((2 * ρ - 1) / 4)) * s + (1 / (2 * Real.sqrt 2)) * x := fun s ↦ by ring
  have hfun : (fun s ↦ fitzhughNagumoExact ρ x s) =
      fun s ↦ logisticTanh ((-((2 * ρ - 1) / 4)) * s + (1 / (2 * Real.sqrt 2)) * x) := by
    ext s
    rw [fitzhughNagumoExact_eq_logisticTanh, harg]
  rw [hfun]
  convert hasDerivAt_affine_logisticTanh (-((2 * ρ - 1) / 4)) ((1 / (2 * Real.sqrt 2)) * x) t
    using 1
  rw [fitzhughNagumoExact_eq_logisticTanh, harg]
  ring

private theorem hasDerivAt_space_fitzhughNagumoExact (ρ x t : ℝ) :
    HasDerivAt (fun y ↦ fitzhughNagumoExact ρ y t)
      ((1 / Real.sqrt 2) * fitzhughNagumoExact ρ x t * (1 - fitzhughNagumoExact ρ x t)) x := by
  have hfun : (fun y ↦ fitzhughNagumoExact ρ y t) =
      fun y ↦ logisticTanh ((1 / (2 * Real.sqrt 2)) * y + (-((2 * ρ - 1) / 4) * t)) :=
    funext fun y ↦ fitzhughNagumoExact_eq_logisticTanh ρ y t
  rw [hfun]
  convert hasDerivAt_affine_logisticTanh (1 / (2 * Real.sqrt 2)) (-((2 * ρ - 1) / 4) * t) x
    using 1
  rw [fitzhughNagumoExact_eq_logisticTanh]
  ring

/-- Global temporal differentiability of `fitzhughNagumoExact`. -/
theorem differentiableAt_time_fitzhughNagumoExact (ρ x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ fitzhughNagumoExact ρ x s) t :=
  (hasDerivAt_time_fitzhughNagumoExact ρ x t).differentiableAt

/-- Global spatial $C^2$ regularity of `fitzhughNagumoExact` at every time $t \in \mathbb{R}$. -/
theorem contDiff_space_fitzhughNagumoExact (ρ t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ fitzhughNagumoExact ρ y t) := by
  have hfun : (fun y ↦ fitzhughNagumoExact ρ y t) =
      fun y ↦ logisticTanh ((1 / (2 * Real.sqrt 2)) * y + (-((2 * ρ - 1) / 4) * t)) :=
    funext fun y ↦ fitzhughNagumoExact_eq_logisticTanh ρ y t
  rw [hfun]
  exact contDiff_two_affine_logisticTanh _ _

/-- Explicit temporal partial derivative of `fitzhughNagumoExact`. -/
theorem timeDeriv_fitzhughNagumoExact (ρ x t : ℝ) :
    timeDeriv (fitzhughNagumoExact ρ) x t =
      -((2 * ρ - 1) / 2) * fitzhughNagumoExact ρ x t * (1 - fitzhughNagumoExact ρ x t) :=
  HasDerivAt.timeDeriv_eq (hasDerivAt_time_fitzhughNagumoExact ρ x t)

/-- Explicit first spatial partial derivative of `fitzhughNagumoExact`. -/
theorem spaceDeriv_fitzhughNagumoExact (ρ x t : ℝ) :
    spaceDeriv (fitzhughNagumoExact ρ) x t =
      (1 / Real.sqrt 2) * fitzhughNagumoExact ρ x t * (1 - fitzhughNagumoExact ρ x t) :=
  HasDerivAt.spaceDeriv_eq (hasDerivAt_space_fitzhughNagumoExact ρ x t)

/-- Explicit one-dimensional spatial Laplacian of `fitzhughNagumoExact`. -/
theorem spaceLaplacian_fitzhughNagumoExact (ρ x t : ℝ) :
    spaceLaplacian (fitzhughNagumoExact ρ) x t =
      (1 / 2) * fitzhughNagumoExact ρ x t * (1 - fitzhughNagumoExact ρ x t) *
        (1 - 2 * fitzhughNagumoExact ρ x t) := by
  refine spaceLaplacian_eq_of_hasDerivAt
    (u' := fun y ↦ (1 / Real.sqrt 2) * fitzhughNagumoExact ρ y t *
      (1 - fitzhughNagumoExact ρ y t))
    (fun y ↦ hasDerivAt_space_fitzhughNagumoExact ρ y t) ?_
  have hfun :
      (fun y ↦ (1 / Real.sqrt 2) * fitzhughNagumoExact ρ y t *
          (1 - fitzhughNagumoExact ρ y t)) =
      (fun y ↦ 2 * (1 / (2 * Real.sqrt 2)) *
          logisticTanh ((1 / (2 * Real.sqrt 2)) * y + (-((2 * ρ - 1) / 4) * t)) *
          (1 - logisticTanh ((1 / (2 * Real.sqrt 2)) * y + (-((2 * ρ - 1) / 4) * t)))) := by
    ext y
    rw [fitzhughNagumoExact_eq_logisticTanh]
    ring
  rw [hfun]
  have hderiv := hasDerivAt_deriv_affine_logisticTanh
    (1 / (2 * Real.sqrt 2)) (-((2 * ρ - 1) / 4) * t) x
  convert hderiv using 1
  rw [fitzhughNagumoExact_eq_logisticTanh]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  rw [hsq]
  ring

/-- Global PDE identity $u_t = u_{xx} - u(1 - u)(\rho - u)$ for `fitzhughNagumoExact`. -/
theorem timeDeriv_fitzhughNagumoExact_eq (ρ x t : ℝ) :
    timeDeriv (fitzhughNagumoExact ρ) x t =
      spaceLaplacian (fitzhughNagumoExact ρ) x t -
        fitzhughNagumoReaction ρ (fitzhughNagumoExact ρ x t) := by
  rw [timeDeriv_fitzhughNagumoExact, spaceLaplacian_fitzhughNagumoExact,
    fitzhughNagumoReaction_apply]
  ring

/-- Global vanishing of the classic FitzHugh–Nagumo `parabolicResidual` on `fitzhughNagumoExact`. -/
theorem parabolicResidual_fitzhughNagumoExact_eq_zero (ρ x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1)
      (fitzhughNagumoReaction ρ) (fitzhughNagumoExact ρ) x t = 0 :=
  (parabolicResidual_classicFitzhughNagumo_eq_zero_iff ρ (fitzhughNagumoExact ρ) x t).mpr
    (timeDeriv_fitzhughNagumoExact_eq ρ x t)

/-- `fitzhughNagumoExact ρ` is a classical solution of the FitzHugh–Nagumo initial-boundary value
problem on $[a, b] \times [0, T]$ for all $a, b, T, \rho \in \mathbb{R}$. -/
theorem isClassicalParabolicSolutionOn_fitzhughNagumoExact (a b T ρ : ℝ) :
    IsClassicalParabolicSolutionOn a b T
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) (fitzhughNagumoReaction ρ)
      (fun x ↦ 1 / 2 + (1 / 2) * Real.tanh (x / (2 * Real.sqrt 2)))
      (fun t ↦ fitzhughNagumoExact ρ a t)
      (fun t ↦ fitzhughNagumoExact ρ b t)
      (fitzhughNagumoExact ρ) :=
  IsClassicalParabolicSolutionOn.of_global
    (differentiableAt_time_fitzhughNagumoExact ρ)
    (contDiff_space_fitzhughNagumoExact ρ)
    (fun x _ t _ ↦ parabolicResidual_fitzhughNagumoExact_eq_zero ρ x t)
    (fun x _ ↦ fitzhughNagumoExact_zero_time ρ x)
    (fun _ _ ↦ ⟨rfl, rfl⟩)

/-- Setting $\rho = -1$ in `fitzhughNagumoExact` satisfies the real Newell–Whitehead amplitude
equation $u_t = u_{xx} + u(1 - u^2)$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem parabolicResidual_newellWhiteheadExact_eq_zero (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      newellWhiteheadReaction (fitzhughNagumoExact (-1)) x t = 0 := by
  rw [parabolicResidual_newellWhitehead, ← parabolicResidual_realNewellWhitehead]
  exact parabolicResidual_fitzhughNagumoExact_eq_zero (-1) x t

/-- Setting $\rho = -1$ in `fitzhughNagumoExact` yields a classical solution of the real
Newell–Whitehead initial-boundary value problem on $[a, b] \times [0, T]$. -/
theorem isClassicalParabolicSolutionOn_newellWhiteheadExact (a b T : ℝ) :
    IsClassicalParabolicSolutionOn a b T
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) newellWhiteheadReaction
      (fun x ↦ 1 / 2 + (1 / 2) * Real.tanh (x / (2 * Real.sqrt 2)))
      (fun t ↦ fitzhughNagumoExact (-1) a t)
      (fun t ↦ fitzhughNagumoExact (-1) b t)
      (fitzhughNagumoExact (-1)) :=
  IsClassicalParabolicSolutionOn.of_global
    (differentiableAt_time_fitzhughNagumoExact (-1))
    (contDiff_space_fitzhughNagumoExact (-1))
    (fun x _ t _ ↦ parabolicResidual_newellWhiteheadExact_eq_zero x t)
    (fun x _ ↦ fitzhughNagumoExact_zero_time (-1) x)
    (fun _ _ ↦ ⟨rfl, rfl⟩)

/-- At every collocation node $x_i$ of an interior-boundary grid on $[a, b]$ and every time $t$,
the Green's boundary integral functional of `fitzhughNagumoExact ρ` equals the Laplace domain
integral against $u_t + u(1 - u)(\rho - u)$. -/
theorem boundaryIntegralLHS_fitzhughNagumoExact {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (i : Fin (m + 2)) (ρ t : ℝ) :
    boundaryIntegralLHS a b (x i) (fun y ↦ fitzhughNagumoExact ρ y t) =
      ∫ y in a..b,
        (timeDeriv (fitzhughNagumoExact ρ) y t +
          fitzhughNagumoReaction ρ (fitzhughNagumoExact ρ y t)) *
          laplaceFundamental (x i) y := by
  rw [boundaryIntegralLHS_eq_integral_of_contDiff hx.lt (hx.mem_Icc i)
    (contDiff_space_fitzhughNagumoExact ρ t)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hlap : deriv (deriv (fun z ↦ fitzhughNagumoExact ρ z t)) y =
      timeDeriv (fitzhughNagumoExact ρ) y t +
        fitzhughNagumoReaction ρ (fitzhughNagumoExact ρ y t) := by
    rw [← spaceLaplacian_apply, timeDeriv_fitzhughNagumoExact_eq]
    ring
  rw [hlap]

/-! ## Time-Dependent Generalized FitzHugh–Nagumo Wave and Sign Counterexample -/

/-- Exact oscillatory travelling-wave profile
$$u(x, t) = \frac{\rho}{2} + \frac{\rho}{2}\tanh\left(\frac{\rho}{2}\bigl(x - (3 - \rho)\sin t
  \bigr)\right)$$
for the generalized FitzHugh–Nagumo equation with trigonometric coefficients. -/
noncomputable def genFitzhughNagumoExact (ρ x t : ℝ) : ℝ :=
  ρ / 2 + (ρ / 2) * Real.tanh ((ρ / 2) * (x - (3 - ρ) * Real.sin t))

/-- Curried unfolding equation for `genFitzhughNagumoExact`. -/
theorem genFitzhughNagumoExact_def (ρ : ℝ) :
    genFitzhughNagumoExact ρ = fun x t ↦
      ρ / 2 + (ρ / 2) * Real.tanh ((ρ / 2) * (x - (3 - ρ) * Real.sin t)) := by rfl

/-- Pointwise evaluation of `genFitzhughNagumoExact`. -/
@[simp, grind =]
theorem genFitzhughNagumoExact_apply (ρ x t : ℝ) :
    genFitzhughNagumoExact ρ x t =
      ρ / 2 + (ρ / 2) * Real.tanh ((ρ / 2) * (x - (3 - ρ) * Real.sin t)) := by rfl

/-- Initial condition $u(x, 0) = \frac{\rho}{2} + \frac{\rho}{2}\tanh\left(\frac{\rho}{2} x\right)$
of `genFitzhughNagumoExact`. -/
theorem genFitzhughNagumoExact_zero_time (ρ x : ℝ) :
    genFitzhughNagumoExact ρ x 0 = ρ / 2 + (ρ / 2) * Real.tanh ((ρ / 2) * x) := by
  simp [genFitzhughNagumoExact_apply]

private theorem genFitzhughNagumoExact_eq_mul_logisticTanh (ρ x t : ℝ) :
    genFitzhughNagumoExact ρ x t =
      ρ * logisticTanh ((ρ / 2) * x + (-(ρ / 2) * (3 - ρ) * Real.sin t)) := by
  rw [genFitzhughNagumoExact_apply]
  unfold logisticTanh
  have harg : (ρ / 2) * (x - (3 - ρ) * Real.sin t) =
      (ρ / 2) * x + (-(ρ / 2) * (3 - ρ) * Real.sin t) := by ring
  rw [harg]
  ring

private theorem hasDerivAt_space_genFitzhughNagumoExact (ρ x t : ℝ) :
    HasDerivAt (fun y ↦ genFitzhughNagumoExact ρ y t)
      (genFitzhughNagumoExact ρ x t * (ρ - genFitzhughNagumoExact ρ x t)) x := by
  have hfun : (fun y ↦ genFitzhughNagumoExact ρ y t) =
      fun y ↦ ρ * logisticTanh ((ρ / 2) * y + (-(ρ / 2) * (3 - ρ) * Real.sin t)) :=
    funext fun y ↦ genFitzhughNagumoExact_eq_mul_logisticTanh ρ y t
  rw [hfun]
  have hS := hasDerivAt_affine_logisticTanh (ρ / 2) (-(ρ / 2) * (3 - ρ) * Real.sin t) x
  convert hS.const_mul ρ using 1
  rw [genFitzhughNagumoExact_eq_mul_logisticTanh]
  ring

private theorem hasDerivAt_time_genFitzhughNagumoExact (ρ x t : ℝ) :
    HasDerivAt (fun s ↦ genFitzhughNagumoExact ρ x s)
      (-(3 - ρ) * Real.cos t * genFitzhughNagumoExact ρ x t *
        (ρ - genFitzhughNagumoExact ρ x t)) t := by
  have hfun : (fun s ↦ genFitzhughNagumoExact ρ x s) =
      fun s ↦ ρ * logisticTanh ((ρ / 2) * x + (-(ρ / 2) * (3 - ρ) * Real.sin s)) :=
    funext fun s ↦ genFitzhughNagumoExact_eq_mul_logisticTanh ρ x s
  rw [hfun]
  have hg : HasDerivAt (fun s ↦ (ρ / 2) * x + (-(ρ / 2) * (3 - ρ) * Real.sin s))
      (-(ρ / 2) * (3 - ρ) * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).const_mul (-(ρ / 2) * (3 - ρ))).const_add ((ρ / 2) * x)
  have hS := (hasDerivAt_comp_logisticTanh hg).const_mul ρ
  convert hS using 1
  rw [genFitzhughNagumoExact_eq_mul_logisticTanh]
  ring

/-- Global temporal differentiability of `genFitzhughNagumoExact`. -/
theorem differentiableAt_time_genFitzhughNagumoExact (ρ x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ genFitzhughNagumoExact ρ x s) t :=
  (hasDerivAt_time_genFitzhughNagumoExact ρ x t).differentiableAt

/-- Global spatial $C^2$ regularity of `genFitzhughNagumoExact` at every time $t \in \mathbb{R}$. -/
theorem contDiff_space_genFitzhughNagumoExact (ρ t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ genFitzhughNagumoExact ρ y t) := by
  have hfun : (fun y ↦ genFitzhughNagumoExact ρ y t) =
      fun y ↦ ρ * logisticTanh ((ρ / 2) * y + (-(ρ / 2) * (3 - ρ) * Real.sin t)) :=
    funext fun y ↦ genFitzhughNagumoExact_eq_mul_logisticTanh ρ y t
  rw [hfun]
  exact contDiff_const.mul (contDiff_two_affine_logisticTanh _ _)

/-- First spatial partial derivative identity $u_x = u(\rho - u)$ for `genFitzhughNagumoExact`. -/
theorem spaceDeriv_genFitzhughNagumoExact (ρ x t : ℝ) :
    spaceDeriv (genFitzhughNagumoExact ρ) x t =
      genFitzhughNagumoExact ρ x t * (ρ - genFitzhughNagumoExact ρ x t) :=
  HasDerivAt.spaceDeriv_eq (hasDerivAt_space_genFitzhughNagumoExact ρ x t)

/-- Spatial Laplacian identity $u_{xx} = u(\rho - u)(\rho - 2u)$ for `genFitzhughNagumoExact`. -/
theorem spaceLaplacian_genFitzhughNagumoExact (ρ x t : ℝ) :
    spaceLaplacian (genFitzhughNagumoExact ρ) x t =
      genFitzhughNagumoExact ρ x t * (ρ - genFitzhughNagumoExact ρ x t) *
        (ρ - 2 * genFitzhughNagumoExact ρ x t) := by
  refine spaceLaplacian_eq_of_hasDerivAt
    (u' := fun y ↦ genFitzhughNagumoExact ρ y t * (ρ - genFitzhughNagumoExact ρ y t))
    (fun y ↦ hasDerivAt_space_genFitzhughNagumoExact ρ y t) ?_
  have hu := hasDerivAt_space_genFitzhughNagumoExact ρ x t
  have hsub := hu.const_sub ρ
  convert hu.fun_mul hsub using 1
  ring

/-- Temporal partial derivative identity $u_t = -(3 - \rho)\cos(t)\,u(\rho - u)$ for
`genFitzhughNagumoExact`. -/
theorem timeDeriv_genFitzhughNagumoExact (ρ x t : ℝ) :
    timeDeriv (genFitzhughNagumoExact ρ) x t =
      -(3 - ρ) * Real.cos t * genFitzhughNagumoExact ρ x t *
        (ρ - genFitzhughNagumoExact ρ x t) :=
  HasDerivAt.timeDeriv_eq (hasDerivAt_time_genFitzhughNagumoExact ρ x t)

/-- Evaluating `parabolicResidual` with the literal reaction coefficient $\eta(t) = 2\cos t$ on
`genFitzhughNagumoExact` leaves a nonzero remainder $-4\cos(t)\,u(1 - u)(\rho - u)$. -/
theorem parabolicResidual_printedExampleTwo (ρ x t : ℝ) :
    parabolicResidual Real.cos Real.cos (fun s ↦ 2 * Real.cos s)
      (fitzhughNagumoReaction ρ) (genFitzhughNagumoExact ρ) x t =
      -4 * Real.cos t * fitzhughNagumoReaction ρ (genFitzhughNagumoExact ρ x t) := by
  rw [parabolicResidual_apply, timeDeriv_genFitzhughNagumoExact,
    spaceDeriv_genFitzhughNagumoExact, spaceLaplacian_genFitzhughNagumoExact,
    fitzhughNagumoReaction_apply]
  ring

/-- At the benchmark parameter $\rho = 1$ and interior-initial point $(x, t) = (0, 0) \in
[-1, 1] \times [0, 1]$, the literal $\eta(t) = 2\cos t$ residual of `genFitzhughNagumoExact 1`
equals $-1 / 2$. -/
theorem printedExampleTwoResidual_eq_neg_half :
    parabolicResidual Real.cos Real.cos (fun s ↦ 2 * Real.cos s)
      (fitzhughNagumoReaction 1) (genFitzhughNagumoExact 1) 0 0 = -1 / 2 := by
  rw [parabolicResidual_printedExampleTwo]
  simp [genFitzhughNagumoExact_apply, fitzhughNagumoReaction_apply]
  norm_num

/-- `genFitzhughNagumoExact 1` is not a classical solution on $[-1, 1] \times [0, 1]$ under the
literal reaction coefficient $\eta(t) = 2\cos t$. -/
theorem not_isClassicalParabolicSolutionOn_printedExampleTwo :
    ¬ IsClassicalParabolicSolutionOn (-1) 1 1
        Real.cos Real.cos (fun s ↦ 2 * Real.cos s) (fitzhughNagumoReaction 1)
        (fun y ↦ genFitzhughNagumoExact 1 y 0)
        (fun s ↦ genFitzhughNagumoExact 1 (-1) s)
        (fun s ↦ genFitzhughNagumoExact 1 1 s)
        (genFitzhughNagumoExact 1) := by
  intro hsol
  have hx : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzero := hsol.residual_eq_zero hx ht
  rw [parabolicResidual_printedExampleTwo] at hzero
  have hcos : Real.cos (1 / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩).ne'
  have hu : genFitzhughNagumoExact 1 0 (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [genFitzhughNagumoExact_eq_mul_logisticTanh, one_mul]
    exact ⟨logisticTanh_pos _, logisticTanh_lt_one _⟩
  have hreact : fitzhughNagumoReaction 1 (genFitzhughNagumoExact 1 0 (1 / 2)) ≠ 0 := by
    rw [ne_eq, fitzhughNagumoReaction_eq_zero_iff]
    have hu0 := hu.1.ne'
    have hu1 := hu.2.ne
    tauto
  have hne : -4 * Real.cos (1 / 2) *
      fitzhughNagumoReaction 1 (genFitzhughNagumoExact 1 0 (1 / 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hcos) hreact
  exact hne hzero

/-- With the repaired reaction coefficient $\eta(t) = -2\cos t$ (corresponding to
$u_t + \cos(t) u_x - \cos(t) u_{xx} + 2\cos(t)\,u(1 - u)(\rho - u) = 0$), `genFitzhughNagumoExact`
has identically zero parabolic residual for all $\rho, x, t \in \mathbb{R}$. -/
theorem parabolicResidual_genFitzhughNagumoExact_eq_zero (ρ x t : ℝ) :
    parabolicResidual Real.cos Real.cos (fun s ↦ -2 * Real.cos s)
      (fitzhughNagumoReaction ρ) (genFitzhughNagumoExact ρ) x t = 0 := by
  rw [parabolicResidual_apply, timeDeriv_genFitzhughNagumoExact,
    spaceDeriv_genFitzhughNagumoExact, spaceLaplacian_genFitzhughNagumoExact,
    fitzhughNagumoReaction_apply]
  ring

/-- `genFitzhughNagumoExact ρ` is a classical solution of the repaired time-dependent generalized
FitzHugh–Nagumo initial-boundary value problem on $[a, b] \times [0, T]$ for all
$a, b, T, \rho \in \mathbb{R}$. -/
theorem isClassicalParabolicSolutionOn_genFitzhughNagumoExact (a b T ρ : ℝ) :
    IsClassicalParabolicSolutionOn a b T
      Real.cos Real.cos (fun s ↦ -2 * Real.cos s) (fitzhughNagumoReaction ρ)
      (fun y ↦ genFitzhughNagumoExact ρ y 0)
      (fun s ↦ genFitzhughNagumoExact ρ a s)
      (fun s ↦ genFitzhughNagumoExact ρ b s)
      (genFitzhughNagumoExact ρ) :=
  IsClassicalParabolicSolutionOn.of_global
    (differentiableAt_time_genFitzhughNagumoExact ρ)
    (contDiff_space_genFitzhughNagumoExact ρ)
    (fun x _ t _ ↦ parabolicResidual_genFitzhughNagumoExact_eq_zero ρ x t)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ ⟨rfl, rfl⟩)

/-- Whenever $\cos t \neq 0$, the Green's boundary integral functional of `genFitzhughNagumoExact`
at any collocation node $x_i$ equals the Laplace domain integral of
$u_t / \cos t + u_x + 2 u(1 - u)(\rho - u)$. -/
theorem boundaryIntegralLHS_genFitzhughNagumoExact {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (i : Fin (m + 2)) (ρ : ℝ) {t : ℝ}
    (ht : Real.cos t ≠ 0) :
    boundaryIntegralLHS a b (x i) (fun y ↦ genFitzhughNagumoExact ρ y t) =
      ∫ y in a..b,
        (timeDeriv (genFitzhughNagumoExact ρ) y t / Real.cos t +
          spaceDeriv (genFitzhughNagumoExact ρ) y t +
          2 * fitzhughNagumoReaction ρ (genFitzhughNagumoExact ρ y t)) *
          laplaceFundamental (x i) y := by
  rw [boundaryIntegralLHS_eq_integral_of_contDiff hx.lt (hx.mem_Icc i)
    (contDiff_space_genFitzhughNagumoExact ρ t)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hsrc := (spaceLaplacian_eq_inhomogeneousSource_iff (ν := Real.cos) (μ := Real.cos)
    (η := fun s ↦ -2 * Real.cos s) (F := fitzhughNagumoReaction ρ)
    (u := genFitzhughNagumoExact ρ) (x := y) (t := t) ht).mpr
      (parabolicResidual_genFitzhughNagumoExact_eq_zero ρ y t)
  rw [← spaceLaplacian_apply, hsrc, inhomogeneousSource_apply]
  congr 1
  field_simp [ht]
  ring

/-- Strict positivity $\cos t > 0$ throughout the benchmark time interval $[0, 1]$ (since
$1 < 3 / 2 < \pi / 2$). -/
theorem cos_pos_of_mem_Icc_zero_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < Real.cos t := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [Real.pi_gt_three, ht.1]
  · linarith [Real.pi_gt_three, ht.2]

/-- Specialization of `boundaryIntegralLHS_genFitzhughNagumoExact` to times $t \in [0, 1]$, where
$\cos t > 0$ holds unconditionally. -/
theorem boundaryIntegralLHS_genFitzhughNagumoExact_of_mem_Icc_zero_one
    {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) (i : Fin (m + 2)) (ρ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boundaryIntegralLHS a b (x i) (fun y ↦ genFitzhughNagumoExact ρ y t) =
      ∫ y in a..b,
        (timeDeriv (genFitzhughNagumoExact ρ) y t / Real.cos t +
          spaceDeriv (genFitzhughNagumoExact ρ) y t +
          2 * fitzhughNagumoReaction ρ (genFitzhughNagumoExact ρ y t)) *
          laplaceFundamental (x i) y :=
  boundaryIntegralLHS_genFitzhughNagumoExact hx i ρ (cos_pos_of_mem_Icc_zero_one ht).ne'

/-! ## Generalized Fisher Solitary Wave, Radical Counterexample, and Specializations -/

/-- Literal candidate wave expression with radical $\sqrt{\alpha + 4}$:
$$u_{\mathrm{printed}}(x, t) = \left\{\frac{1}{2}\tanh\left[-\frac{\alpha}{2\sqrt{\alpha + 4}}
  \left(x - \frac{\alpha + 4}{\sqrt{\alpha + 4}}\,t\right) + \frac{1}{2}\right]
  + \frac{1}{2}\right\}^{2 / \alpha}.$$ -/
noncomputable def printedGeneralizedFisherCandidate (α x t : ℝ) : ℝ :=
  ((1 / 2) * Real.tanh (-(α / (2 * Real.sqrt (α + 4))) *
    (x - ((α + 4) / Real.sqrt (α + 4)) * t) + 1 / 2) + 1 / 2) ^ (2 / α)

/-- Curried unfolding equation for `printedGeneralizedFisherCandidate`. -/
theorem printedGeneralizedFisherCandidate_def (α : ℝ) :
    printedGeneralizedFisherCandidate α = fun x t ↦
      ((1 / 2) * Real.tanh (-(α / (2 * Real.sqrt (α + 4))) *
        (x - ((α + 4) / Real.sqrt (α + 4)) * t) + 1 / 2) + 1 / 2) ^ (2 / α) := by rfl

/-- Pointwise evaluation of `printedGeneralizedFisherCandidate`. -/
@[simp, grind =]
theorem printedGeneralizedFisherCandidate_apply (α x t : ℝ) :
    printedGeneralizedFisherCandidate α x t =
      ((1 / 2) * Real.tanh (-(α / (2 * Real.sqrt (α + 4))) *
        (x - ((α + 4) / Real.sqrt (α + 4)) * t) + 1 / 2) + 1 / 2) ^ (2 / α) := by rfl

/-- The evaluation point $x = \sqrt{6} / 2$ lies inside the spatial interval $[-2, 2]$. -/
theorem sqrt_six_div_two_mem_Icc : Real.sqrt 6 / 2 ∈ Set.Icc (-2 : ℝ) 2 := by
  constructor
  · have hpos : (0 : ℝ) ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    linarith
  · have hle : Real.sqrt 6 ≤ 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

private theorem printedGeneralizedFisherCandidate_two_eq_logisticTanh (y s : ℝ) :
    printedGeneralizedFisherCandidate 2 y s =
      logisticTanh (-(1 / Real.sqrt 6) * y + (s + 1 / 2)) := by
  rw [printedGeneralizedFisherCandidate_apply]
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have h24 : (2 : ℝ) + 4 = 6 := by norm_num
  rw [h2, Real.rpow_one, h24]
  unfold logisticTanh
  have hne : Real.sqrt 6 ≠ 0 := by positivity
  have hdiv : (6 : ℝ) / Real.sqrt 6 = Real.sqrt 6 := by
    rw [div_eq_iff hne]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  have harg : -((2 : ℝ) / (2 * Real.sqrt 6)) * (y - (6 : ℝ) / Real.sqrt 6 * s) + 1 / 2 =
      -(1 / Real.sqrt 6) * y + (s + 1 / 2) := by
    rw [hdiv]
    field_simp [hne]
    ring
  rw [harg]
  ring

private theorem printedGeneralizedFisherCandidate_two_eval :
    printedGeneralizedFisherCandidate 2 (Real.sqrt 6 / 2) 0 = 1 / 2 := by
  rw [printedGeneralizedFisherCandidate_two_eq_logisticTanh]
  have hne : Real.sqrt 6 ≠ 0 := by positivity
  have harg : -(1 / Real.sqrt 6) * (Real.sqrt 6 / 2) + ((0 : ℝ) + 1 / 2) = 0 := by
    field_simp [hne]
    ring
  rw [harg, logisticTanh_zero]

/-- At $\alpha = 2$, $x = \sqrt{6} / 2$, and $t = 0$, the temporal derivative of
`printedGeneralizedFisherCandidate 2` equals $1 / 2$. -/
theorem timeDeriv_printedGeneralizedFisherCandidate_two :
    timeDeriv (printedGeneralizedFisherCandidate 2) (Real.sqrt 6 / 2) 0 = 1 / 2 := by
  have hderiv : HasDerivAt (fun s ↦ printedGeneralizedFisherCandidate 2 (Real.sqrt 6 / 2) s)
      (1 / 2) 0 := by
    have hfun : (fun s ↦ printedGeneralizedFisherCandidate 2 (Real.sqrt 6 / 2) s) =
        fun s ↦ logisticTanh (1 * s + (-(1 / Real.sqrt 6) * (Real.sqrt 6 / 2) + 1 / 2)) := by
      ext s
      rw [printedGeneralizedFisherCandidate_two_eq_logisticTanh]
      congr 1
      ring
    rw [hfun]
    have hne : Real.sqrt 6 ≠ 0 := by positivity
    have hc : -(1 / Real.sqrt 6) * (Real.sqrt 6 / 2) + 1 / 2 = 0 := by
      field_simp [hne]; ring
    rw [hc]
    convert hasDerivAt_affine_logisticTanh 1 0 0 using 1
    simp [logisticTanh_zero]
    norm_num
  exact HasDerivAt.timeDeriv_eq hderiv

/-- At $\alpha = 2$, $x = \sqrt{6} / 2$, and $t = 0$, the spatial Laplacian of
`printedGeneralizedFisherCandidate 2` vanishes. -/
theorem spaceLaplacian_printedGeneralizedFisherCandidate_two :
    spaceLaplacian (printedGeneralizedFisherCandidate 2) (Real.sqrt 6 / 2) 0 = 0 := by
  have h1 : ∀ y, HasDerivAt (fun z ↦ printedGeneralizedFisherCandidate 2 z 0)
      (2 * (-(1 / Real.sqrt 6)) *
        logisticTanh (-(1 / Real.sqrt 6) * y + ((0 : ℝ) + 1 / 2)) *
        (1 - logisticTanh (-(1 / Real.sqrt 6) * y + ((0 : ℝ) + 1 / 2)))) y := by
    intro y
    have hfun : (fun z ↦ printedGeneralizedFisherCandidate 2 z 0) =
        fun z ↦ logisticTanh (-(1 / Real.sqrt 6) * z + ((0 : ℝ) + 1 / 2)) :=
      funext fun z ↦ printedGeneralizedFisherCandidate_two_eq_logisticTanh z 0
    rw [hfun]
    exact hasDerivAt_affine_logisticTanh (-(1 / Real.sqrt 6)) ((0 : ℝ) + 1 / 2) y
  refine spaceLaplacian_eq_of_hasDerivAt h1 ?_
  have h2 := hasDerivAt_deriv_affine_logisticTanh (-(1 / Real.sqrt 6)) ((0 : ℝ) + 1 / 2)
    (Real.sqrt 6 / 2)
  convert h2 using 1
  have hne : Real.sqrt 6 ≠ 0 := by positivity
  have harg : -(1 / Real.sqrt 6) * (Real.sqrt 6 / 2) + ((0 : ℝ) + 1 / 2) = 0 := by
    field_simp [hne]; ring
  rw [harg, logisticTanh_zero]
  norm_num

/-- At $\alpha = 2$, $x = \sqrt{6} / 2$, and $t = 0$, the generalized Fisher reaction of
`printedGeneralizedFisherCandidate 2` evaluates to $3 / 8$. -/
theorem generalizedFisherReaction_printedGeneralizedFisherCandidate_two :
    generalizedFisherReaction 2 (printedGeneralizedFisherCandidate 2 (Real.sqrt 6 / 2) 0) =
      3 / 8 := by
  rw [printedGeneralizedFisherCandidate_two_eval, generalizedFisherReaction_two,
    allenCahnReaction_apply]
  norm_num

/-- At $\alpha = 2$ and $(x, t) = (\sqrt{6} / 2, 0) \in [-2, 2] \times [0, 1]$, the generalized
Fisher residual of `printedGeneralizedFisherCandidate 2` equals $1 / 8$. -/
theorem printedGeneralizedFisherCandidate_residual_eq_one_eighth :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (generalizedFisherReaction 2) (printedGeneralizedFisherCandidate 2)
      (Real.sqrt 6 / 2) 0 = 1 / 8 := by
  rw [parabolicResidual_generalizedFisher, timeDeriv_printedGeneralizedFisherCandidate_two,
    spaceLaplacian_printedGeneralizedFisherCandidate_two,
    generalizedFisherReaction_printedGeneralizedFisherCandidate_two]
  norm_num

/-- At $\alpha = 2$ and $(x, t) = (\sqrt{6} / 2, 0) \in [-2, 2] \times [0, 1]$, the generalized
Fisher residual of `printedGeneralizedFisherCandidate 2` is nonzero. -/
theorem printedGeneralizedFisherCandidate_residual_ne_zero :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (generalizedFisherReaction 2) (printedGeneralizedFisherCandidate 2)
      (Real.sqrt 6 / 2) 0 ≠ 0 := by
  rw [printedGeneralizedFisherCandidate_residual_eq_one_eighth]
  norm_num

/-- `printedGeneralizedFisherCandidate 2` is not a classical solution of the generalized Fisher
initial-boundary value problem on $[-2, 2] \times [0, 1]$. -/
theorem not_isClassicalParabolicSolutionOn_printedGeneralizedFisherCandidate :
    ¬ IsClassicalParabolicSolutionOn (-2) 2 1
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (generalizedFisherReaction 2)
        (fun y ↦ printedGeneralizedFisherCandidate 2 y 0)
        (fun s ↦ printedGeneralizedFisherCandidate 2 (-2) s)
        (fun s ↦ printedGeneralizedFisherCandidate 2 2 s)
        (printedGeneralizedFisherCandidate 2) := by
  intro hsol
  let x0 : ℝ := (3 / 4 : ℝ) * Real.sqrt 6
  let t0 : ℝ := (1 / 4 : ℝ)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hx_pos : 0 < x0 := by positivity
  have hx_sq : x0 ^ 2 < 2 ^ 2 := by dsimp [x0]; rw [mul_pow, hsq6]; norm_num
  have hx_lt : x0 < 2 := by nlinarith
  have hx : x0 ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith, hx_lt⟩
  have ht : t0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne6 : Real.sqrt 6 ≠ 0 := by positivity
  have harg0 : -(1 / Real.sqrt 6) * x0 + (t0 + 1 / 2) = 0 := by
    dsimp [x0, t0]; field_simp [hne6]; ring
  have heval : printedGeneralizedFisherCandidate 2 x0 t0 = 1 / 2 := by
    rw [printedGeneralizedFisherCandidate_two_eq_logisticTanh, harg0, logisticTanh_zero]
  have hdt : timeDeriv (printedGeneralizedFisherCandidate 2) x0 t0 = 1 / 2 := by
    have hd : HasDerivAt (fun s ↦ printedGeneralizedFisherCandidate 2 x0 s) (1 / 2) t0 := by
      have hfun : (fun s ↦ printedGeneralizedFisherCandidate 2 x0 s) =
          fun s ↦ logisticTanh (1 * s + (-(1 / Real.sqrt 6) * x0 + 1 / 2)) := by
        ext s; rw [printedGeneralizedFisherCandidate_two_eq_logisticTanh]; congr 1; ring
      rw [hfun]
      convert hasDerivAt_affine_logisticTanh 1 (-(1 / Real.sqrt 6) * x0 + 1 / 2) t0 using 1
      have harg' : 1 * t0 + (-(1 / Real.sqrt 6) * x0 + 1 / 2) = 0 := by linarith [harg0]
      rw [harg', logisticTanh_zero]; norm_num
    exact HasDerivAt.timeDeriv_eq hd
  have hlap : spaceLaplacian (printedGeneralizedFisherCandidate 2) x0 t0 = 0 := by
    have h1 : ∀ y, HasDerivAt (fun z ↦ printedGeneralizedFisherCandidate 2 z t0)
        (2 * (-(1 / Real.sqrt 6)) *
          logisticTanh (-(1 / Real.sqrt 6) * y + (t0 + 1 / 2)) *
          (1 - logisticTanh (-(1 / Real.sqrt 6) * y + (t0 + 1 / 2)))) y := fun y ↦ by
      have hfun : (fun z ↦ printedGeneralizedFisherCandidate 2 z t0) =
          fun z ↦ logisticTanh (-(1 / Real.sqrt 6) * z + (t0 + 1 / 2)) :=
        funext fun z ↦ printedGeneralizedFisherCandidate_two_eq_logisticTanh z t0
      rw [hfun]
      exact hasDerivAt_affine_logisticTanh (-(1 / Real.sqrt 6)) (t0 + 1 / 2) y
    refine spaceLaplacian_eq_of_hasDerivAt h1 ?_
    have h2 := hasDerivAt_deriv_affine_logisticTanh (-(1 / Real.sqrt 6)) (t0 + 1 / 2) x0
    convert h2 using 1
    rw [harg0, logisticTanh_zero]; norm_num
  have hzero := hsol.residual_eq_zero hx ht
  rw [parabolicResidual_generalizedFisher, hdt, hlap, heval, generalizedFisherReaction_two,
    allenCahnReaction_apply] at hzero
  norm_num at hzero

/-- Exact solitary-wave profile
$$u(x, t) = \left\{\frac{1}{2}\tanh\left[-\frac{\alpha}{2\sqrt{2\alpha + 4}}
  \left(x - \frac{\alpha + 4}{\sqrt{2\alpha + 4}}\,t\right) + \frac{1}{2}\right]
  + \frac{1}{2}\right\}^{2 / \alpha}$$
for the generalized Fisher equation $u_t = u_{xx} + u(1 - u^\alpha)$ with $\alpha > 0$. -/
noncomputable def generalizedFisherExact (α x t : ℝ) : ℝ :=
  ((1 / 2) * Real.tanh (-(α / (2 * Real.sqrt (2 * α + 4))) *
    (x - ((α + 4) / Real.sqrt (2 * α + 4)) * t) + 1 / 2) + 1 / 2) ^ (2 / α)

/-- Curried unfolding equation for `generalizedFisherExact`. -/
theorem generalizedFisherExact_def (α : ℝ) :
    generalizedFisherExact α = fun x t ↦
      ((1 / 2) * Real.tanh (-(α / (2 * Real.sqrt (2 * α + 4))) *
        (x - ((α + 4) / Real.sqrt (2 * α + 4)) * t) + 1 / 2) + 1 / 2) ^ (2 / α) := by rfl

/-- Pointwise evaluation of `generalizedFisherExact`. -/
@[simp, grind =]
theorem generalizedFisherExact_apply (α x t : ℝ) :
    generalizedFisherExact α x t =
      ((1 / 2) * Real.tanh (-(α / (2 * Real.sqrt (2 * α + 4))) *
        (x - ((α + 4) / Real.sqrt (2 * α + 4)) * t) + 1 / 2) + 1 / 2) ^ (2 / α) := by rfl

private noncomputable def generalizedFisherWaveNum (α : ℝ) : ℝ :=
  -(α / (2 * Real.sqrt (2 * α + 4)))

private noncomputable def generalizedFisherFreq (α : ℝ) : ℝ :=
  (α / (2 * Real.sqrt (2 * α + 4))) * ((α + 4) / Real.sqrt (2 * α + 4))

private theorem generalizedFisherExact_eq_rpow_logisticTanh (α x t : ℝ) :
    generalizedFisherExact α x t =
      logisticTanh (generalizedFisherWaveNum α * x +
        (generalizedFisherFreq α * t + 1 / 2)) ^ (2 / α) := by
  rw [generalizedFisherExact_apply]
  unfold logisticTanh generalizedFisherWaveNum generalizedFisherFreq
  congr 1
  have harg : -(α / (2 * Real.sqrt (2 * α + 4))) *
      (x - ((α + 4) / Real.sqrt (2 * α + 4)) * t) + 1 / 2 =
      -(α / (2 * Real.sqrt (2 * α + 4))) * x +
        (α / (2 * Real.sqrt (2 * α + 4)) * ((α + 4) / Real.sqrt (2 * α + 4)) * t + 1 / 2) := by
    ring
  rw [harg]
  ring

/-- Strict positivity $0 < u(x, t)$ of `generalizedFisherExact`. -/
theorem generalizedFisherExact_pos (α x t : ℝ) : 0 < generalizedFisherExact α x t := by
  rw [generalizedFisherExact_eq_rpow_logisticTanh]
  exact Real.rpow_pos_of_pos (logisticTanh_pos _) (2 / α)

/-- For $\alpha > 0$, `generalizedFisherExact α` takes values strictly inside $(0, 1)$ everywhere
on $\mathbb{R} \times \mathbb{R}$. -/
theorem generalizedFisherExact_mem_Ioo {α : ℝ} (hα : 0 < α) (x t : ℝ) :
    generalizedFisherExact α x t ∈ Set.Ioo 0 1 := by
  refine ⟨generalizedFisherExact_pos α x t, ?_⟩
  rw [generalizedFisherExact_eq_rpow_logisticTanh]
  exact Real.rpow_lt_one (logisticTanh_pos _).le (logisticTanh_lt_one _) (by positivity)

private theorem hasDerivAt_time_generalizedFisherExact_raw (α x t : ℝ) :
    HasDerivAt (fun s ↦ generalizedFisherExact α x s)
      (2 * generalizedFisherFreq α * (2 / α) * generalizedFisherExact α x t *
        (1 - logisticTanh (generalizedFisherWaveNum α * x +
          (generalizedFisherFreq α * t + 1 / 2)))) t := by
  have hfun : (fun s ↦ generalizedFisherExact α x s) =
      fun s ↦ logisticTanh (generalizedFisherFreq α * s +
        (generalizedFisherWaveNum α * x + 1 / 2)) ^ (2 / α) := by
    ext s
    rw [generalizedFisherExact_eq_rpow_logisticTanh]
    congr 2
    ring
  rw [hfun]
  convert hasDerivAt_rpow_affine_logisticTanh
    (generalizedFisherFreq α) (generalizedFisherWaveNum α * x + 1 / 2) (2 / α) t using 1
  rw [generalizedFisherExact_eq_rpow_logisticTanh]
  have harg : generalizedFisherWaveNum α * x + (generalizedFisherFreq α * t + 1 / 2) =
      generalizedFisherFreq α * t + (generalizedFisherWaveNum α * x + 1 / 2) := by ring
  rw [harg]

/-- Global temporal differentiability of `generalizedFisherExact`. -/
theorem differentiableAt_time_generalizedFisherExact (α x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ generalizedFisherExact α x s) t :=
  (hasDerivAt_time_generalizedFisherExact_raw α x t).differentiableAt

/-- Global spatial $C^2$ regularity of `generalizedFisherExact` at every time $t \in \mathbb{R}$. -/
theorem contDiff_space_generalizedFisherExact (α t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ generalizedFisherExact α y t) := by
  have hfun : (fun y ↦ generalizedFisherExact α y t) =
      fun y ↦ logisticTanh (generalizedFisherWaveNum α * y +
        (generalizedFisherFreq α * t + 1 / 2)) ^ (2 / α) :=
    funext fun y ↦ generalizedFisherExact_eq_rpow_logisticTanh α y t
  rw [hfun]
  exact (contDiff_two_affine_logisticTanh _ _).rpow_const_of_ne
    fun y ↦ logisticTanh_ne_zero _

/-- For every $\alpha > 0$, `generalizedFisherExact α` satisfies the generalized Fisher equation
$u_t = u_{xx} + u(1 - u^\alpha)$ at every $(x, t) \in \mathbb{R} \times \mathbb{R}$. -/
theorem timeDeriv_generalizedFisherExact_eq {α : ℝ} (hα : 0 < α) (x t : ℝ) :
    timeDeriv (generalizedFisherExact α) x t =
      spaceLaplacian (generalizedFisherExact α) x t +
        generalizedFisherReaction α (generalizedFisherExact α x t) := by
  set k := generalizedFisherWaveNum α
  set w := generalizedFisherFreq α
  set c := w * t + 1 / 2
  set S := logisticTanh (k * x + c)
  have ht_eq : timeDeriv (generalizedFisherExact α) x t =
      2 * w * (2 / α) * S ^ (2 / α) * (1 - S) := by
    rw [HasDerivAt.timeDeriv_eq (hasDerivAt_time_generalizedFisherExact_raw α x t),
      generalizedFisherExact_eq_rpow_logisticTanh]
  have hxx_eq : spaceLaplacian (generalizedFisherExact α) x t =
      4 * k ^ 2 * (2 / α) * S ^ (2 / α) * (1 - S) * ((2 / α) * (1 - S) - S) := by
    have h1 : ∀ y, HasDerivAt (fun z ↦ generalizedFisherExact α z t)
        (2 * k * (2 / α) * logisticTanh (k * y + c) ^ (2 / α) *
          (1 - logisticTanh (k * y + c))) y := by
      intro y
      have hfun : (fun z ↦ generalizedFisherExact α z t) =
          fun z ↦ logisticTanh (k * z + c) ^ (2 / α) :=
        funext fun z ↦ generalizedFisherExact_eq_rpow_logisticTanh α z t
      rw [hfun]
      exact hasDerivAt_rpow_affine_logisticTanh k c (2 / α) y
    exact spaceLaplacian_eq_of_hasDerivAt h1
      (hasDerivAt_deriv_rpow_affine_logisticTanh k c (2 / α) x)
  have hreact_eq : generalizedFisherReaction α (generalizedFisherExact α x t) =
      S ^ (2 / α) * (1 - S ^ 2) := by
    rw [generalizedFisherReaction_apply, generalizedFisherExact_eq_rpow_logisticTanh]
    have hS_nonneg : 0 ≤ S := (logisticTanh_pos _).le
    rw [← Real.rpow_mul hS_nonneg, div_mul_cancel₀ 2 hα.ne', Real.rpow_two]
  rw [ht_eq, hxx_eq, hreact_eq]
  have hα_ne : α ≠ 0 := hα.ne'
  have hrad_pos : 0 < 2 * α + 4 := by linarith
  have hsqrt_ne : Real.sqrt (2 * α + 4) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hw : w = α * (α + 4) / (2 * (2 * α + 4)) := by
    dsimp [w, generalizedFisherFreq]
    field_simp [hsqrt_ne]
    exact (Real.sq_sqrt (by linarith)).symm
  have hk2 : k ^ 2 = α ^ 2 / (4 * (2 * α + 4)) := by
    dsimp [k, generalizedFisherWaveNum]
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (by linarith)]
    ring
  rw [hw, hk2]
  have hrad_ne : 2 * α + 4 ≠ 0 := hrad_pos.ne'
  field_simp [hα_ne, hrad_ne]
  ring

/-- Global vanishing of the generalized Fisher `parabolicResidual` on `generalizedFisherExact α`
for every $\alpha > 0$. -/
theorem parabolicResidual_generalizedFisherExact_eq_zero {α : ℝ} (hα : 0 < α) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (generalizedFisherReaction α) (generalizedFisherExact α) x t = 0 :=
  (parabolicResidual_generalizedFisher_eq_zero_iff α (generalizedFisherExact α) x t).mpr
    (timeDeriv_generalizedFisherExact_eq hα x t)

/-- For every $\alpha > 0$ and every rectangle $[a, b] \times [0, T]$, `generalizedFisherExact α`
is a classical solution of the generalized Fisher initial-boundary value problem. -/
theorem isClassicalParabolicSolutionOn_generalizedFisherExact
    {α : ℝ} (hα : 0 < α) (a b T : ℝ) :
    IsClassicalParabolicSolutionOn a b T
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (generalizedFisherReaction α)
      (fun y ↦ generalizedFisherExact α y 0)
      (fun s ↦ generalizedFisherExact α a s)
      (fun s ↦ generalizedFisherExact α b s)
      (generalizedFisherExact α) :=
  IsClassicalParabolicSolutionOn.of_global
    (differentiableAt_time_generalizedFisherExact α)
    (contDiff_space_generalizedFisherExact α)
    (fun x _ t _ ↦ parabolicResidual_generalizedFisherExact_eq_zero hα x t)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ ⟨rfl, rfl⟩)

/-- Specialization of `generalizedFisherExact` at $\alpha = 1$ to a classical solution of the
logistic Fisher equation $u_t = u_{xx} + u(1 - u)$ on $[-2, 2] \times [0, 1]$. -/
theorem isClassicalParabolicSolutionOn_classicFisherExact :
    IsClassicalParabolicSolutionOn (-2) 2 1
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction
      (fun y ↦ generalizedFisherExact 1 y 0)
      (fun s ↦ generalizedFisherExact 1 (-2) s)
      (fun s ↦ generalizedFisherExact 1 2 s)
      (generalizedFisherExact 1) := by
  have hF : generalizedFisherReaction 1 = fisherReaction :=
    funext generalizedFisherReaction_one
  rw [← hF]
  exact isClassicalParabolicSolutionOn_generalizedFisherExact (by norm_num) (-2) 2 1

/-- Specialization of `generalizedFisherExact` at $\alpha = 2$ to a classical solution of the
bistable Allen–Cahn equation $u_t = u_{xx} + u(1 - u^2)$ on $[-2, 2] \times [0, 1]$. -/
theorem isClassicalParabolicSolutionOn_allenCahnExact :
    IsClassicalParabolicSolutionOn (-2) 2 1
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) allenCahnReaction
      (fun y ↦ generalizedFisherExact 2 y 0)
      (fun s ↦ generalizedFisherExact 2 (-2) s)
      (fun s ↦ generalizedFisherExact 2 2 s)
      (generalizedFisherExact 2) := by
  have hF : generalizedFisherReaction 2 = allenCahnReaction :=
    funext generalizedFisherReaction_two
  rw [← hF]
  exact isClassicalParabolicSolutionOn_generalizedFisherExact (by norm_num) (-2) 2 1

/-- At every collocation node $x_i$ of an interior-boundary grid on $[a, b]$ and every time $t$,
the Green's boundary integral functional of `generalizedFisherExact α` ($\alpha > 0$) equals the
Laplace domain integral against $u_t - u(1 - u^\alpha)$. -/
theorem boundaryIntegralLHS_generalizedFisherExact {m : ℕ} {a b : ℝ} {x : Fin (m + 2) → ℝ}
    (hx : IsInteriorBoundaryGrid a b x) {α : ℝ} (hα : 0 < α) (i : Fin (m + 2)) (t : ℝ) :
    boundaryIntegralLHS a b (x i) (fun y ↦ generalizedFisherExact α y t) =
      ∫ y in a..b,
        (timeDeriv (generalizedFisherExact α) y t -
          generalizedFisherReaction α (generalizedFisherExact α y t)) *
          laplaceFundamental (x i) y := by
  rw [boundaryIntegralLHS_eq_integral_of_contDiff hx.lt (hx.mem_Icc i)
    (contDiff_space_generalizedFisherExact α t)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hlap : deriv (deriv (fun z ↦ generalizedFisherExact α z t)) y =
      timeDeriv (generalizedFisherExact α) y t -
        generalizedFisherReaction α (generalizedFisherExact α y t) := by
    rw [← spaceLaplacian_apply, timeDeriv_generalizedFisherExact_eq hα]
    ring
  rw [hlap]

/-- Uniform-grid specialization of `boundaryIntegralLHS_generalizedFisherExact` on the spatial
domain $[-2, 2]$ with $m$ interior collocation nodes. -/
theorem boundaryIntegralLHS_generalizedFisherExact_uniformGrid
    {α : ℝ} (hα : 0 < α) (m : ℕ) (i : Fin (m + 2)) (t : ℝ) :
    boundaryIntegralLHS (-2) 2 (uniformGrid (-2) 2 m i)
        (fun y ↦ generalizedFisherExact α y t) =
      ∫ y in (-2 : ℝ)..2,
        (timeDeriv (generalizedFisherExact α) y t -
          generalizedFisherReaction α (generalizedFisherExact α y t)) *
          laplaceFundamental (uniformGrid (-2) 2 m i) y :=
  boundaryIntegralLHS_generalizedFisherExact
    (isInteriorBoundaryGrid_uniformGrid m (by norm_num)) hα i t

end Papers.arxiv_2305_12210
