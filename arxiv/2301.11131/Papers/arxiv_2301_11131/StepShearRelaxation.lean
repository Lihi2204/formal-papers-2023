module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivangi Mittal, Yogesh M. Joshi, Sachin
   Shanbhag, "The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear",
   arXiv:2301.11131, https://arxiv.org/abs/2301.11131v1, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2301_11131.GiesekusModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Step-Shear Stress Relaxation for the Giesekus Model

Exact analytical solution of the single-mode Giesekus constitutive equation subjected to a step
shear strain of magnitude $\gamma$, following Holz, Fischer, and Rehage (1999) as reviewed in
Section 1.2 of the Giesekus LAOS harmonic-balance paper (`arXiv:2301.11131v1`).

## Main declarations

- **Step-shear relaxation modulus & damping function**:
  `Papers.arxiv_2301_11131.stepShearDenom`, `Papers.arxiv_2301_11131.linearRelaxModulus`,
  `Papers.arxiv_2301_11131.stepShearRelaxModulus`, `Papers.arxiv_2301_11131.stepShearDamping`,
  `Papers.arxiv_2301_11131.stepShearDenom_eq_factor`,
  `Papers.arxiv_2301_11131.one_le_stepShearDenom`, `Papers.arxiv_2301_11131.stepShearDenom_pos`,
  `Papers.arxiv_2301_11131.stepShearDamping_pos`,
  `Papers.arxiv_2301_11131.stepShearDamping_le_one`.
- **Exact stress-tensor components, ODE verification & Lodge–Meissner relation**:
  `Papers.arxiv_2301_11131.stepShearSigma11`, `Papers.arxiv_2301_11131.stepShearSigma22`,
  `Papers.arxiv_2301_11131.stepShearSigma12`, `Papers.arxiv_2301_11131.stepShearSigma11_zero`,
  `Papers.arxiv_2301_11131.stepShearSigma22_zero`,
  `Papers.arxiv_2301_11131.stepShearSigma12_zero`,
  `Papers.arxiv_2301_11131.stepShearRelaxModulus_zero`,
  `Papers.arxiv_2301_11131.hasDerivAt_stepShearDenom`,
  `Papers.arxiv_2301_11131.hasDerivAt_stepShearSigma11`,
  `Papers.arxiv_2301_11131.hasDerivAt_stepShearSigma22`,
  `Papers.arxiv_2301_11131.hasDerivAt_stepShearSigma12`,
  `Papers.arxiv_2301_11131.stepShear_satisfies_giesekus_ode`,
  `Papers.arxiv_2301_11131.stepShear_giesekusResiduals_eq_zero`,
  `Papers.arxiv_2301_11131.stepShear_lodge_meissner`.
- **$3 \times 3$ tensor residual & matrix Riccati factorization**:
  `Papers.arxiv_2301_11131.stepShearMatrix`,
  `Papers.arxiv_2301_11131.stepShearFactorMatrix`,
  `Papers.arxiv_2301_11131.stepShearMatrix_transpose`,
  `Papers.arxiv_2301_11131.stepShearMatrix_eq_shearStressMatrix`,
  `Papers.arxiv_2301_11131.giesekusTensorResidual_stepShearMatrix_eq_zero`,
  `Papers.arxiv_2301_11131.stepShearFactorMatrix_zero`,
  `Papers.arxiv_2301_11131.stepShearFactorMatrix_det`,
  `Papers.arxiv_2301_11131.stepShearMatrix_mul_factor`.
- **Time-strain separability & boundary limits**:
  `Papers.arxiv_2301_11131.stepShearRelaxModulus_asymptotic_separable`,
  `Papers.arxiv_2301_11131.stepShearRelaxModulus_not_separable`,
  `Papers.arxiv_2301_11131.stepShearRelaxModulus_not_separable_benchmark`,
  `Papers.arxiv_2301_11131.stepShearRelaxModulus_alpha_zero`,
  `Papers.arxiv_2301_11131.stepShearDamping_alpha_one`.

## Source correspondence

- `giesekus.latex` (`arXiv:2301.11131v1`), Section 1.2
  (lines 273–281) and Section 3.1 (`GiesekusParams.benchmark`): exact Holz et al. step-shear
  stress relaxation modulus (`stepShearRelaxModulus`), long-time asymptotic separability with
  damping function $h(\gamma) = (1 + \alpha(1 - \alpha)\gamma^2)^{-1}$
  (`stepShearRelaxModulus_asymptotic_separable`), and general and benchmark failure of
  time-strain separability (`stepShearRelaxModulus_not_separable`,
  `stepShearRelaxModulus_not_separable_benchmark`).
- `giesekus.latex` (`arXiv:2301.11131v1`), Section 1.2
  (`eq:tensor_form`, line 264) and Section 2.2 (`eq:giesekus_eqn`, lines 453–461):
  zero-shear-rate ($\dot{\gamma} = 0$) relaxation ODEs verified in both explicit form
  (`stepShear_satisfies_giesekus_ode`) and canonical `GiesekusModel` componentwise and
  $3 \times 3$ tensor residual forms (`stepShear_giesekusResiduals_eq_zero`,
  `stepShearMatrix_eq_shearStressMatrix`, `giesekusTensorResidual_stepShearMatrix_eq_zero`),
  together with its $3 \times 3$ matrix Riccati factorization (`stepShearMatrix_mul_factor`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_11131

/-! ### Step-shear relaxation modulus and denominator factorization -/

/-- The denominator appearing in the Holz et al. exact step-shear stress relaxation modulus for
the single-mode Giesekus model with anisotropy parameter `α`, relaxation time `lam`, step strain
`γ`, and elapsed time `t`. -/
noncomputable def stepShearDenom (α lam γ t : ℝ) : ℝ :=
  1 + 2 * α ^ 2 * γ ^ 2 * (1 - Real.cosh (t / lam)) * Real.exp (-t / lam) +
    α * γ ^ 2 * (1 - Real.exp (-t / lam))

/-- The linear Maxwell stress relaxation modulus $G(t) = G e^{-t/\lambda}$. -/
noncomputable def linearRelaxModulus (G lam t : ℝ) : ℝ :=
  G * Real.exp (-t / lam)

/-- The exact nonlinear step-shear stress relaxation modulus
$G(t, \gamma) = \sigma_{12}(t) / \gamma$ for the single-mode Giesekus model. -/
noncomputable def stepShearRelaxModulus (G α lam γ t : ℝ) : ℝ :=
  G * Real.exp (-t / lam) / stepShearDenom α lam γ t

/-- The long-time Giesekus damping function $h(\gamma) = (1 + \alpha(1 - \alpha)\gamma^2)^{-1}$. -/
noncomputable def stepShearDamping (α γ : ℝ) : ℝ :=
  (1 + α * (1 - α) * γ ^ 2)⁻¹

theorem stepShearDenom_def (α lam γ t : ℝ) :
    stepShearDenom α lam γ t =
      1 + 2 * α ^ 2 * γ ^ 2 * (1 - Real.cosh (t / lam)) * Real.exp (-t / lam) +
        α * γ ^ 2 * (1 - Real.exp (-t / lam)) := by
  rfl

theorem linearRelaxModulus_def (G lam t : ℝ) :
    linearRelaxModulus G lam t = G * Real.exp (-t / lam) := by
  rfl

theorem stepShearRelaxModulus_def (G α lam γ t : ℝ) :
    stepShearRelaxModulus G α lam γ t = G * Real.exp (-t / lam) / stepShearDenom α lam γ t := by
  rfl

theorem stepShearDamping_def (α γ : ℝ) :
    stepShearDamping α γ = (1 + α * (1 - α) * γ ^ 2)⁻¹ := by
  rfl

/-- Exact algebraic factorization of `stepShearDenom` in terms of $1 - e^{-t/\lambda}$. -/
theorem stepShearDenom_eq_factor (α lam γ t : ℝ) :
    stepShearDenom α lam γ t =
      1 + α * (1 - Real.exp (-t / lam)) * (1 - α * (1 - Real.exp (-t / lam))) * γ ^ 2 := by
  rw [stepShearDenom_def, Real.cosh_eq]
  have hexp : Real.exp (t / lam) * Real.exp (-t / lam) = 1 := by
    rw [← Real.exp_add]
    have hsum : t / lam + -t / lam = 0 := by ring
    rw [hsum, Real.exp_zero]
  have hneg : Real.exp (-(t / lam)) = Real.exp (-t / lam) := by
    rw [neg_div]
  rw [hneg]
  calc
    1 + 2 * α ^ 2 * γ ^ 2 * (1 - (Real.exp (t / lam) + Real.exp (-t / lam)) / 2) *
        Real.exp (-t / lam) + α * γ ^ 2 * (1 - Real.exp (-t / lam))
      = 1 + α ^ 2 * γ ^ 2 * (2 * Real.exp (-t / lam) -
          Real.exp (t / lam) * Real.exp (-t / lam) - Real.exp (-t / lam) ^ 2) +
          α * γ ^ 2 * (1 - Real.exp (-t / lam)) := by ring
    _ = 1 + α ^ 2 * γ ^ 2 * (2 * Real.exp (-t / lam) - 1 - Real.exp (-t / lam) ^ 2) +
          α * γ ^ 2 * (1 - Real.exp (-t / lam)) := by rw [hexp]
    _ = 1 + α * (1 - Real.exp (-t / lam)) * (1 - α * (1 - Real.exp (-t / lam))) * γ ^ 2 := by
      ring

@[simp]
theorem stepShearDenom_zero (α lam γ : ℝ) : stepShearDenom α lam γ 0 = 1 := by
  rw [stepShearDenom_eq_factor]; simp

@[simp]
theorem stepShearDenom_alpha_zero (lam γ t : ℝ) : stepShearDenom 0 lam γ t = 1 := by
  rw [stepShearDenom_eq_factor]; simp

@[simp]
theorem stepShearDenom_gamma_zero (α lam t : ℝ) : stepShearDenom α lam 0 t = 1 := by
  rw [stepShearDenom_eq_factor]; simp

@[simp]
theorem stepShearDenom_alpha_one (lam γ t : ℝ) :
    stepShearDenom 1 lam γ t = 1 + Real.exp (-t / lam) * (1 - Real.exp (-t / lam)) * γ ^ 2 := by
  rw [stepShearDenom_eq_factor]; ring

/-- Even symmetry of `stepShearDenom` with respect to the step strain $\gamma$. -/
theorem stepShearDenom_neg_gamma (α lam γ t : ℝ) :
    stepShearDenom α lam (-γ) t = stepShearDenom α lam γ t := by
  rw [stepShearDenom_eq_factor, stepShearDenom_eq_factor, neg_sq]

@[simp]
theorem linearRelaxModulus_zero (G lam : ℝ) : linearRelaxModulus G lam 0 = G := by
  rw [linearRelaxModulus_def]; simp

/-- When $G \ne 0$, the linear Maxwell relaxation modulus $G e^{-t/\lambda}$ is nonzero at every
time $t$. -/
theorem linearRelaxModulus_ne_zero {G lam t : ℝ} (hG : G ≠ 0) :
    linearRelaxModulus G lam t ≠ 0 := by
  rw [linearRelaxModulus_def]
  exact mul_ne_zero hG (Real.exp_ne_zero _)

/-- At initial time $t = 0$, the step-shear relaxation modulus equals the elastic modulus $G$. -/
@[simp]
theorem stepShearRelaxModulus_zero (G α lam γ : ℝ) :
    stepShearRelaxModulus G α lam γ 0 = G := by
  rw [stepShearRelaxModulus_def, stepShearDenom_zero]; simp

/-- At $\alpha = 0$ (the upper-convected Maxwell limit), the step-shear relaxation modulus reduces
to the linear Maxwell relaxation modulus. -/
@[simp]
theorem stepShearRelaxModulus_alpha_zero (G lam γ t : ℝ) :
    stepShearRelaxModulus G 0 lam γ t = linearRelaxModulus G lam t := by
  rw [stepShearRelaxModulus_def, stepShearDenom_alpha_zero, div_one, linearRelaxModulus_def]

@[simp]
theorem stepShearRelaxModulus_gamma_zero (G α lam t : ℝ) :
    stepShearRelaxModulus G α lam 0 t = linearRelaxModulus G lam t := by
  rw [stepShearRelaxModulus_def, stepShearDenom_gamma_zero, div_one, linearRelaxModulus_def]

/-- Even symmetry of the step-shear relaxation modulus with respect to the step strain $\gamma$. -/
theorem stepShearRelaxModulus_neg_gamma (G α lam γ t : ℝ) :
    stepShearRelaxModulus G α lam (-γ) t = stepShearRelaxModulus G α lam γ t := by
  rw [stepShearRelaxModulus_def, stepShearRelaxModulus_def, stepShearDenom_neg_gamma]

/-- For $G \ne 0$, the ratio of the nonlinear step-shear relaxation modulus to the linear Maxwell
relaxation modulus equals the reciprocal of `stepShearDenom`. -/
theorem stepShearRelaxModulus_div_linearRelaxModulus {G α lam γ t : ℝ} (hG : G ≠ 0) :
    stepShearRelaxModulus G α lam γ t / linearRelaxModulus G lam t =
      (stepShearDenom α lam γ t)⁻¹ := by
  rw [stepShearRelaxModulus_def, linearRelaxModulus_def]
  have hne : G * Real.exp (-t / lam) ≠ 0 := mul_ne_zero hG (Real.exp_ne_zero _)
  rw [div_div, mul_comm (stepShearDenom α lam γ t), ← div_div, div_self hne, one_div]

@[simp]
theorem stepShearDamping_alpha_zero (γ : ℝ) : stepShearDamping 0 γ = 1 := by
  rw [stepShearDamping_def]; simp

/-- At $\alpha = 1$, the long-time Giesekus damping function equals $1$ for every strain
$\gamma$. -/
@[simp]
theorem stepShearDamping_alpha_one (γ : ℝ) : stepShearDamping 1 γ = 1 := by
  rw [stepShearDamping_def]; simp

@[simp]
theorem stepShearDamping_gamma_zero (α : ℝ) : stepShearDamping α 0 = 1 := by
  rw [stepShearDamping_def]; simp

/-- Even symmetry of the long-time Giesekus damping function with respect to the strain
$\gamma$. -/
theorem stepShearDamping_neg_gamma (α γ : ℝ) :
    stepShearDamping α (-γ) = stepShearDamping α γ := by
  rw [stepShearDamping_def, stepShearDamping_def, neg_sq]

/-- For physical Giesekus parameters $0 \le \alpha \le 1$, $\lambda > 0$, and $t \ge 0$, the
step-shear relaxation denominator is at least $1$. -/
theorem one_le_stepShearDenom {α lam γ t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    1 ≤ stepShearDenom α lam γ t := by
  rw [stepShearDenom_eq_factor]
  have hexp_le : Real.exp (-t / lam) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hlam.le
  have hp0 : 0 ≤ 1 - Real.exp (-t / lam) := sub_nonneg.mpr hexp_le
  have hp1 : 1 - Real.exp (-t / lam) ≤ 1 := by
    have : 0 < Real.exp (-t / lam) := Real.exp_pos _
    linarith
  have hαp1 : 0 ≤ 1 - α * (1 - Real.exp (-t / lam)) := by
    have : α * (1 - Real.exp (-t / lam)) ≤ 1 * 1 := mul_le_mul hα1 hp1 hp0 zero_le_one
    linarith
  have hterm : 0 ≤ α * (1 - Real.exp (-t / lam)) * (1 - α * (1 - Real.exp (-t / lam))) * γ ^ 2 := by
    positivity
  linarith

/-- For $0 \le \alpha \le 1$, $\lambda > 0$, and $t \ge 0$, the step-shear relaxation denominator
is strictly positive. -/
theorem stepShearDenom_pos {α lam γ t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    0 < stepShearDenom α lam γ t :=
  lt_of_lt_of_le zero_lt_one (one_le_stepShearDenom hα0 hα1 hlam ht)

/-- For $0 \le \alpha \le 1$, the long-time damping function is strictly positive. -/
theorem stepShearDamping_pos {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < stepShearDamping α γ := by
  rw [stepShearDamping_def]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hden : 0 < 1 + α * (1 - α) * γ ^ 2 := by positivity
  exact inv_pos.mpr hden

/-- For $0 \le \alpha \le 1$, the long-time damping function is bounded above by $1$. -/
theorem stepShearDamping_le_one {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    stepShearDamping α γ ≤ 1 := by
  rw [stepShearDamping_def]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hge : 1 ≤ 1 + α * (1 - α) * γ ^ 2 := by
    have : 0 ≤ α * (1 - α) * γ ^ 2 := by positivity
    linarith
  exact inv_le_one_of_one_le₀ hge

/-! ### Full exact stress-tensor solution of the zero-shear-rate Giesekus ODE -/

/-- Exact first normal stress component $\sigma_{11}(t)$ during step-shear relaxation in the
single-mode Giesekus model. -/
noncomputable def stepShearSigma11 (G α lam γ t : ℝ) : ℝ :=
  G * γ ^ 2 * (1 - α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) /
    stepShearDenom α lam γ t

/-- Exact second normal stress component $\sigma_{22}(t)$ during step-shear relaxation in the
single-mode Giesekus model. -/
noncomputable def stepShearSigma22 (G α lam γ t : ℝ) : ℝ :=
  -G * γ ^ 2 * (α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) /
    stepShearDenom α lam γ t

/-- Exact shear stress component $\sigma_{12}(t) = \gamma G(t, \gamma)$ during step-shear
relaxation in the single-mode Giesekus model. -/
noncomputable def stepShearSigma12 (G α lam γ t : ℝ) : ℝ :=
  γ * stepShearRelaxModulus G α lam γ t

theorem stepShearSigma11_def (G α lam γ t : ℝ) :
    stepShearSigma11 G α lam γ t =
      G * γ ^ 2 * (1 - α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) /
        stepShearDenom α lam γ t := by
  rfl

theorem stepShearSigma22_def (G α lam γ t : ℝ) :
    stepShearSigma22 G α lam γ t =
      -G * γ ^ 2 * (α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) /
        stepShearDenom α lam γ t := by
  rfl

theorem stepShearSigma12_def (G α lam γ t : ℝ) :
    stepShearSigma12 G α lam γ t = γ * stepShearRelaxModulus G α lam γ t := by
  rfl

@[simp]
theorem stepShearSigma11_zero (G α lam γ : ℝ) :
    stepShearSigma11 G α lam γ 0 = G * γ ^ 2 := by
  rw [stepShearSigma11_def, stepShearDenom_zero]; simp

@[simp]
theorem stepShearSigma22_zero (G α lam γ : ℝ) :
    stepShearSigma22 G α lam γ 0 = 0 := by
  rw [stepShearSigma22_def, stepShearDenom_zero]; simp

@[simp]
theorem stepShearSigma12_zero (G α lam γ : ℝ) :
    stepShearSigma12 G α lam γ 0 = G * γ := by
  rw [stepShearSigma12_def, stepShearRelaxModulus_zero, mul_comm]

@[simp]
theorem stepShearSigma11_gamma_zero (G α lam t : ℝ) : stepShearSigma11 G α lam 0 t = 0 := by
  rw [stepShearSigma11_def]; simp

@[simp]
theorem stepShearSigma22_gamma_zero (G α lam t : ℝ) : stepShearSigma22 G α lam 0 t = 0 := by
  rw [stepShearSigma22_def]; simp

@[simp]
theorem stepShearSigma12_gamma_zero (G α lam t : ℝ) : stepShearSigma12 G α lam 0 t = 0 := by
  rw [stepShearSigma12_def, zero_mul]

/-- The Lodge–Meissner relation $N_1(t) = \sigma_{11}(t) - \sigma_{22}(t) = \gamma \sigma_{12}(t)$
holds identically during step-shear relaxation in the single-mode Giesekus model. -/
theorem stepShear_lodge_meissner (G α lam γ t : ℝ) :
    stepShearSigma11 G α lam γ t - stepShearSigma22 G α lam γ t =
      γ * stepShearSigma12 G α lam γ t := by
  rw [stepShearSigma11_def, stepShearSigma22_def, stepShearSigma12_def, stepShearRelaxModulus_def]
  ring

private lemma hasDerivAt_exp_neg_div (lam t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s / lam)) (Real.exp (-t / lam) * (-1 / lam)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / lam) (-1 / lam) t :=
    (hasDerivAt_id t).neg.div_const lam
  simpa using h1.exp

private lemma hasDerivAt_one_sub_exp_neg_div (lam t : ℝ) :
    HasDerivAt (fun s ↦ 1 - Real.exp (-s / lam)) (Real.exp (-t / lam) / lam) t := by
  have h := (hasDerivAt_exp_neg_div lam t).const_sub 1
  convert h using 1
  ring

/-- Exact time derivative of the step-shear relaxation denominator `stepShearDenom`. -/
theorem hasDerivAt_stepShearDenom (α lam γ t : ℝ) :
    HasDerivAt (stepShearDenom α lam γ)
      (α * γ ^ 2 * (1 - 2 * α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) / lam) t := by
  have hfun : stepShearDenom α lam γ = fun s ↦
      1 + α * (1 - Real.exp (-s / lam)) * (1 - α * (1 - Real.exp (-s / lam))) * γ ^ 2 := by
    funext s
    exact stepShearDenom_eq_factor α lam γ s
  rw [hfun]
  have hp := hasDerivAt_one_sub_exp_neg_div lam t
  have h1 : HasDerivAt (fun s ↦ α * (1 - Real.exp (-s / lam)))
      (α * (Real.exp (-t / lam) / lam)) t := hp.const_mul α
  have h2 : HasDerivAt (fun s ↦ 1 - α * (1 - Real.exp (-s / lam)))
      (-(α * (Real.exp (-t / lam) / lam))) t := h1.const_sub 1
  have h3 := (h1.mul h2).mul_const (γ ^ 2) |>.const_add 1
  convert h3 using 1
  ring

private lemma ode_alg_pack (G α lam γ e d : ℝ) (hG : G ≠ 0) (hlam : lam ≠ 0) (hd : d ≠ 0)
    (hdeq : d = 1 + α * (1 - e) * (1 - α * (1 - e)) * γ ^ 2) :
    ((G * γ ^ 2 * -(α * (e / lam)) * e +
        G * γ ^ 2 * (1 - α * (1 - e)) * (e * (-1 / lam))) * d -
        G * γ ^ 2 * (1 - α * (1 - e)) * e * (α * γ ^ 2 * (1 - 2 * α * (1 - e)) * e / lam)) /
      d ^ 2 =
      -(G * γ ^ 2 * (1 - α * (1 - e)) * e / d / lam) -
        α / (lam * G) * ((G * γ ^ 2 * (1 - α * (1 - e)) * e / d) ^ 2 + (γ * (G * e / d)) ^ 2) ∧
    ((-G * γ ^ 2 * (α * (e / lam)) * e +
        -G * γ ^ 2 * (α * (1 - e)) * (e * (-1 / lam))) * d -
        -G * γ ^ 2 * (α * (1 - e)) * e * (α * γ ^ 2 * (1 - 2 * α * (1 - e)) * e / lam)) /
      d ^ 2 =
      -(-G * γ ^ 2 * (α * (1 - e)) * e / d / lam) -
        α / (lam * G) * ((-G * γ ^ 2 * (α * (1 - e)) * e / d) ^ 2 + (γ * (G * e / d)) ^ 2) ∧
    γ * ((G * (e * (-1 / lam)) * d - G * e * (α * γ ^ 2 * (1 - 2 * α * (1 - e)) * e / lam)) /
      d ^ 2) =
      -(γ * (G * e / d) / lam) -
        α / (lam * G) *
          (G * γ ^ 2 * (1 - α * (1 - e)) * e / d + -G * γ ^ 2 * (α * (1 - e)) * e / d) *
          (γ * (G * e / d)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; rw [hdeq]; ring)

/-- For $G \ne 0$, $\lambda > 0$, $0 \le \alpha \le 1$, and $t \ge 0$, exact time derivative of
$\sigma_{11}(t)$, matching the first zero-shear-rate Giesekus ODE. -/
theorem hasDerivAt_stepShearSigma11 {G α lam γ t : ℝ} (hG : G ≠ 0) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stepShearSigma11 G α lam γ)
      (-(stepShearSigma11 G α lam γ t / lam) -
        α / (lam * G) * (stepShearSigma11 G α lam γ t ^ 2 +
          stepShearSigma12 G α lam γ t ^ 2)) t := by
  have hD : stepShearDenom α lam γ t ≠ 0 := (stepShearDenom_pos hα0 hα1 hlam ht).ne'
  have hu := hasDerivAt_exp_neg_div lam t
  have hp := hasDerivAt_one_sub_exp_neg_div lam t
  have h1 : HasDerivAt (fun s ↦ G * γ ^ 2 * (1 - α * (1 - Real.exp (-s / lam))))
      (G * γ ^ 2 * -(α * (Real.exp (-t / lam) / lam))) t :=
    ((hp.const_mul α).const_sub 1).const_mul (G * γ ^ 2)
  have hnum := h1.mul hu
  have hquot : HasDerivAt (stepShearSigma11 G α lam γ)
      (((G * γ ^ 2 * -(α * (Real.exp (-t / lam) / lam)) * Real.exp (-t / lam) +
          G * γ ^ 2 * (1 - α * (1 - Real.exp (-t / lam))) * (Real.exp (-t / lam) * (-1 / lam))) *
            stepShearDenom α lam γ t -
          G * γ ^ 2 * (1 - α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) *
            (α * γ ^ 2 * (1 - 2 * α * (1 - Real.exp (-t / lam))) *
              Real.exp (-t / lam) / lam)) /
        stepShearDenom α lam γ t ^ 2) t :=
    hnum.div (hasDerivAt_stepShearDenom α lam γ t) hD
  refine hquot.congr_deriv ?_
  rw [stepShearSigma11_def, stepShearSigma12_def, stepShearRelaxModulus_def]
  exact (ode_alg_pack G α lam γ (Real.exp (-t / lam)) (stepShearDenom α lam γ t) hG hlam.ne' hD
    (stepShearDenom_eq_factor α lam γ t)).1

/-- For $G \ne 0$, $\lambda > 0$, $0 \le \alpha \le 1$, and $t \ge 0$, exact time derivative of
$\sigma_{22}(t)$, matching the second zero-shear-rate Giesekus ODE. -/
theorem hasDerivAt_stepShearSigma22 {G α lam γ t : ℝ} (hG : G ≠ 0) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stepShearSigma22 G α lam γ)
      (-(stepShearSigma22 G α lam γ t / lam) -
        α / (lam * G) * (stepShearSigma22 G α lam γ t ^ 2 +
          stepShearSigma12 G α lam γ t ^ 2)) t := by
  have hD : stepShearDenom α lam γ t ≠ 0 := (stepShearDenom_pos hα0 hα1 hlam ht).ne'
  have hu := hasDerivAt_exp_neg_div lam t
  have hp := hasDerivAt_one_sub_exp_neg_div lam t
  have h1 : HasDerivAt (fun s ↦ -G * γ ^ 2 * (α * (1 - Real.exp (-s / lam))))
      (-G * γ ^ 2 * (α * (Real.exp (-t / lam) / lam))) t :=
    (hp.const_mul α).const_mul (-G * γ ^ 2)
  have hnum := h1.mul hu
  have hquot : HasDerivAt (stepShearSigma22 G α lam γ)
      (((-G * γ ^ 2 * (α * (Real.exp (-t / lam) / lam)) * Real.exp (-t / lam) +
          -G * γ ^ 2 * (α * (1 - Real.exp (-t / lam))) * (Real.exp (-t / lam) * (-1 / lam))) *
            stepShearDenom α lam γ t -
          -G * γ ^ 2 * (α * (1 - Real.exp (-t / lam))) * Real.exp (-t / lam) *
            (α * γ ^ 2 * (1 - 2 * α * (1 - Real.exp (-t / lam))) *
              Real.exp (-t / lam) / lam)) /
        stepShearDenom α lam γ t ^ 2) t :=
    hnum.div (hasDerivAt_stepShearDenom α lam γ t) hD
  refine hquot.congr_deriv ?_
  rw [stepShearSigma22_def, stepShearSigma12_def, stepShearRelaxModulus_def]
  exact (ode_alg_pack G α lam γ (Real.exp (-t / lam)) (stepShearDenom α lam γ t) hG hlam.ne' hD
    (stepShearDenom_eq_factor α lam γ t)).2.1

/-- For $G \ne 0$, $\lambda > 0$, $0 \le \alpha \le 1$, and $t \ge 0$, exact time derivative of
$\sigma_{12}(t)$, matching the fourth zero-shear-rate Giesekus ODE. -/
theorem hasDerivAt_stepShearSigma12 {G α lam γ t : ℝ} (hG : G ≠ 0) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stepShearSigma12 G α lam γ)
      (-(stepShearSigma12 G α lam γ t / lam) -
        α / (lam * G) * (stepShearSigma11 G α lam γ t +
          stepShearSigma22 G α lam γ t) * stepShearSigma12 G α lam γ t) t := by
  have hD : stepShearDenom α lam γ t ≠ 0 := (stepShearDenom_pos hα0 hα1 hlam ht).ne'
  have hu := hasDerivAt_exp_neg_div lam t
  have hnum := hu.const_mul G
  have hquot : HasDerivAt (stepShearSigma12 G α lam γ)
      (γ * ((G * (Real.exp (-t / lam) * (-1 / lam)) * stepShearDenom α lam γ t -
          G * Real.exp (-t / lam) *
            (α * γ ^ 2 * (1 - 2 * α * (1 - Real.exp (-t / lam))) *
              Real.exp (-t / lam) / lam)) /
        stepShearDenom α lam γ t ^ 2)) t :=
    (hnum.div (hasDerivAt_stepShearDenom α lam γ t) hD).const_mul γ
  refine hquot.congr_deriv ?_
  rw [stepShearSigma11_def, stepShearSigma22_def, stepShearSigma12_def, stepShearRelaxModulus_def]
  exact (ode_alg_pack G α lam γ (Real.exp (-t / lam)) (stepShearDenom α lam γ t) hG hlam.ne' hD
    (stepShearDenom_eq_factor α lam γ t)).2.2

/-- For $G \ne 0$, $\lambda > 0$, $0 \le \alpha \le 1$, and $t \ge 0$, the exact step-shear stress
components $(\sigma_{11}, \sigma_{22}, 0, \sigma_{12})$ are differentiable at $t$ and satisfy all
four zero-shear-rate Giesekus relaxation ODEs. -/
theorem stepShear_satisfies_giesekus_ode {G α lam γ t : ℝ} (hG : G ≠ 0) (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    DifferentiableAt ℝ (stepShearSigma11 G α lam γ) t ∧
    DifferentiableAt ℝ (stepShearSigma22 G α lam γ) t ∧
    DifferentiableAt ℝ (stepShearSigma12 G α lam γ) t ∧
    (deriv (stepShearSigma11 G α lam γ) t + stepShearSigma11 G α lam γ t / lam +
      α / (lam * G) * (stepShearSigma11 G α lam γ t ^ 2 +
        stepShearSigma12 G α lam γ t ^ 2) = 0) ∧
    (deriv (stepShearSigma22 G α lam γ) t + stepShearSigma22 G α lam γ t / lam +
      α / (lam * G) * (stepShearSigma22 G α lam γ t ^ 2 +
        stepShearSigma12 G α lam γ t ^ 2) = 0) ∧
    (deriv (fun _ : ℝ ↦ (0 : ℝ)) t + (0 : ℝ) / lam +
      α / (lam * G) * (0 : ℝ) ^ 2 = 0) ∧
    (deriv (stepShearSigma12 G α lam γ) t + stepShearSigma12 G α lam γ t / lam +
      α / (lam * G) * (stepShearSigma11 G α lam γ t +
        stepShearSigma22 G α lam γ t) * stepShearSigma12 G α lam γ t = 0) := by
  have hd11 := hasDerivAt_stepShearSigma11 (γ := γ) hG hlam hα0 hα1 ht
  have hd22 := hasDerivAt_stepShearSigma22 (γ := γ) hG hlam hα0 hα1 ht
  have hd12 := hasDerivAt_stepShearSigma12 (γ := γ) hG hlam hα0 hα1 ht
  refine ⟨hd11.differentiableAt, hd22.differentiableAt, hd12.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hd11.deriv]; ring
  · rw [hd22.deriv]; ring
  · simp
  · rw [hd12.deriv]; ring

/-- For physical single-mode Giesekus parameters `p.IsPhysical`, arbitrary step strain $\gamma$,
and elapsed time $t \ge 0$, all four componentwise Giesekus simple-shear ODE residuals vanish at
zero shear rate ($\dot{\gamma} = 0$). -/
theorem stepShear_giesekusResiduals_eq_zero {p : GiesekusParams} (hp : p.IsPhysical) (γ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    giesekusResidual11 p 0
      (deriv (stepShearSigma11 p.modulus p.anisotropy p.relaxTime γ) t)
      (stepShearSigma11 p.modulus p.anisotropy p.relaxTime γ t)
      (stepShearSigma12 p.modulus p.anisotropy p.relaxTime γ t) = 0 ∧
    giesekusResidual22 p
      (deriv (stepShearSigma22 p.modulus p.anisotropy p.relaxTime γ) t)
      (stepShearSigma22 p.modulus p.anisotropy p.relaxTime γ t)
      (stepShearSigma12 p.modulus p.anisotropy p.relaxTime γ t) = 0 ∧
    giesekusResidual33 p 0 0 = 0 ∧
    giesekusResidual12 p 0
      (deriv (stepShearSigma12 p.modulus p.anisotropy p.relaxTime γ) t)
      (stepShearSigma11 p.modulus p.anisotropy p.relaxTime γ t)
      (stepShearSigma22 p.modulus p.anisotropy p.relaxTime γ t)
      (stepShearSigma12 p.modulus p.anisotropy p.relaxTime γ t) = 0 := by
  obtain ⟨hG, hlam, hα0, hα1, -⟩ := p.isPhysical_iff.mp hp
  obtain ⟨-, -, -, h11, h22, -, h12⟩ :=
    stepShear_satisfies_giesekus_ode (γ := γ) hG.ne' hlam hα0 hα1 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [giesekusResidual11_def]; linarith
  · rw [giesekusResidual22_def]; exact h22
  · rw [giesekusResidual33_def]; ring
  · rw [giesekusResidual12_def]; linarith

/-! ### 3×3 tensor residual and matrix Riccati factorization -/

/-- The $3 \times 3$ symmetric extra-stress tensor $\bm{\sigma}(t)$ during step-shear relaxation
in the single-mode Giesekus model, with components $(\sigma_{11}, \sigma_{22}, 0, \sigma_{12})$. -/
noncomputable def stepShearMatrix (G α lam γ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => stepShearSigma11 G α lam γ t
    | 0, 1 => stepShearSigma12 G α lam γ t
    | 1, 0 => stepShearSigma12 G α lam γ t
    | 1, 1 => stepShearSigma22 G α lam γ t
    | _, _ => 0

/-- The $3 \times 3$ matrix Riccati factor
$M(t) = I + \frac{\alpha}{G}(1 - e^{-t/\lambda})\bm{\sigma}(0)$. -/
noncomputable def stepShearFactorMatrix (G α lam γ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (α / G * (1 - Real.exp (-t / lam))) • stepShearMatrix G α lam γ 0

theorem stepShearMatrix_def (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => stepShearSigma11 G α lam γ t
        | 0, 1 => stepShearSigma12 G α lam γ t
        | 1, 0 => stepShearSigma12 G α lam γ t
        | 1, 1 => stepShearSigma22 G α lam γ t
        | _, _ => 0 := by
  rfl

theorem stepShearFactorMatrix_def (G α lam γ t : ℝ) :
    stepShearFactorMatrix G α lam γ t =
      1 + (α / G * (1 - Real.exp (-t / lam))) • stepShearMatrix G α lam γ 0 := by
  rfl

@[simp] theorem stepShearMatrix_apply_00 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 0 0 = stepShearSigma11 G α lam γ t := by rfl
@[simp] theorem stepShearMatrix_apply_01 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 0 1 = stepShearSigma12 G α lam γ t := by rfl
@[simp] theorem stepShearMatrix_apply_02 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 0 2 = 0 := by rfl
@[simp] theorem stepShearMatrix_apply_10 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 1 0 = stepShearSigma12 G α lam γ t := by rfl
@[simp] theorem stepShearMatrix_apply_11 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 1 1 = stepShearSigma22 G α lam γ t := by rfl
@[simp] theorem stepShearMatrix_apply_12 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 1 2 = 0 := by rfl
@[simp] theorem stepShearMatrix_apply_20 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 2 0 = 0 := by rfl
@[simp] theorem stepShearMatrix_apply_21 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 2 1 = 0 := by rfl
@[simp] theorem stepShearMatrix_apply_22 (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t 2 2 = 0 := by rfl

/-- Symmetry of the $3 \times 3$ step-shear extra-stress tensor `stepShearMatrix`. -/
@[simp]
theorem stepShearMatrix_transpose (G α lam γ t : ℝ) :
    Matrix.transpose (stepShearMatrix G α lam γ t) = stepShearMatrix G α lam γ t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact identification of `stepShearMatrix` with the canonical symmetric simple-shear stress
tensor `shearStressMatrix` having diagonal entries
`(stepShearSigma11 G α lam γ t, stepShearSigma22 G α lam γ t, 0)` and shear entry
`stepShearSigma12 G α lam γ t`. -/
theorem stepShearMatrix_eq_shearStressMatrix (G α lam γ t : ℝ) :
    stepShearMatrix G α lam γ t =
      shearStressMatrix (stepShearSigma11 G α lam γ t) (stepShearSigma22 G α lam γ t) 0
        (stepShearSigma12 G α lam γ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      stepShearMatrix_apply_00, stepShearMatrix_apply_01, stepShearMatrix_apply_02,
      stepShearMatrix_apply_10, stepShearMatrix_apply_11, stepShearMatrix_apply_12,
      stepShearMatrix_apply_20, stepShearMatrix_apply_21, stepShearMatrix_apply_22,
      shearStressMatrix_00, shearStressMatrix_11, shearStressMatrix_22,
      shearStressMatrix_01, shearStressMatrix_10, shearStressMatrix_02,
      shearStressMatrix_20, shearStressMatrix_12, shearStressMatrix_21]

/-- For physical single-mode Giesekus parameters `p.IsPhysical`, arbitrary step strain $\gamma$,
and elapsed time $t \ge 0$, the $3 \times 3$ Giesekus tensor constitutive residual vanishes on
`stepShearMatrix` at zero shear rate ($\dot{\gamma} = 0$). -/
theorem giesekusTensorResidual_stepShearMatrix_eq_zero {p : GiesekusParams} (hp : p.IsPhysical)
    (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    giesekusTensorResidual p 0
      (shearStressMatrix
        (deriv (stepShearSigma11 p.modulus p.anisotropy p.relaxTime γ) t)
        (deriv (stepShearSigma22 p.modulus p.anisotropy p.relaxTime γ) t)
        0
        (deriv (stepShearSigma12 p.modulus p.anisotropy p.relaxTime γ) t))
      (stepShearMatrix p.modulus p.anisotropy p.relaxTime γ t) = 0 := by
  rw [stepShearMatrix_eq_shearStressMatrix, giesekusTensorResidual_shearStressMatrix_eq_zero_iff]
  exact stepShear_giesekusResiduals_eq_zero hp γ ht

/-- At initial time $t = 0$, the Riccati factor matrix $M(0)$ equals the $3 \times 3$ identity
matrix. -/
@[simp]
theorem stepShearFactorMatrix_zero (G α lam γ : ℝ) :
    stepShearFactorMatrix G α lam γ 0 = 1 := by
  rw [stepShearFactorMatrix_def]; simp

@[simp]
theorem stepShearFactorMatrix_alpha_zero (G lam γ t : ℝ) :
    stepShearFactorMatrix G 0 lam γ t = 1 := by
  rw [stepShearFactorMatrix_def]; simp

/-- For $G \ne 0$, the determinant of the Riccati factor matrix $M(t)$ equals the Holz et al.
denominator `stepShearDenom`. -/
theorem stepShearFactorMatrix_det {G α lam γ t : ℝ} (hG : G ≠ 0) :
    Matrix.det (stepShearFactorMatrix G α lam γ t) = stepShearDenom α lam γ t := by
  rw [Matrix.det_fin_three, stepShearDenom_eq_factor, stepShearFactorMatrix_def]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    stepShearMatrix_apply_00, stepShearMatrix_apply_01, stepShearMatrix_apply_02,
    stepShearMatrix_apply_10, stepShearMatrix_apply_11, stepShearMatrix_apply_12,
    stepShearMatrix_apply_20, stepShearMatrix_apply_21, stepShearMatrix_apply_22,
    stepShearSigma11_zero, stepShearSigma22_zero, stepShearSigma12_zero]
  norm_num
  field_simp [hG]
  ring

private lemma riccati_alg_pack (G α γ e d : ℝ) (hG : G ≠ 0) (hd : d ≠ 0)
    (hdeq : d = 1 + α * (1 - e) * (1 - α * (1 - e)) * γ ^ 2) :
    G * γ ^ 2 * (1 - α * (1 - e)) * e / d * (1 + α / G * (1 - e) * (G * γ ^ 2)) +
      γ * (G * e / d) * (α / G * (1 - e) * (G * γ)) = e * (G * γ ^ 2) ∧
    G * γ ^ 2 * (1 - α * (1 - e)) * e / d * (α / G * (1 - e) * (G * γ)) +
      γ * (G * e / d) = e * (G * γ) ∧
    γ * (G * e / d) * (1 + α / G * (1 - e) * (G * γ ^ 2)) +
      -G * γ ^ 2 * (α * (1 - e)) * e / d * (α / G * (1 - e) * (G * γ)) = e * (G * γ) ∧
    γ * (G * e / d) * (α / G * (1 - e) * (G * γ)) +
      -G * γ ^ 2 * (α * (1 - e)) * e / d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; rw [hdeq]; ring)

/-- For $G \ne 0$ and nonvanishing denominator `stepShearDenom`, the $3 \times 3$ matrix Riccati
factorization $\bm{\sigma}(t) M(t) = e^{-t/\lambda} \bm{\sigma}(0)$ holds for the exact step-shear
stress tensor of the single-mode Giesekus model. -/
theorem stepShearMatrix_mul_factor {G α lam γ t : ℝ} (hG : G ≠ 0)
    (hD : stepShearDenom α lam γ t ≠ 0) :
    stepShearMatrix G α lam γ t * stepShearFactorMatrix G α lam γ t =
      Real.exp (-t / lam) • stepShearMatrix G α lam γ 0 := by
  ext i j
  rw [stepShearFactorMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hpack := riccati_alg_pack G α γ (Real.exp (-t / lam)) (stepShearDenom α lam γ t) hG hD
    (stepShearDenom_eq_factor α lam γ t)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      stepShearMatrix_apply_00, stepShearMatrix_apply_01, stepShearMatrix_apply_02,
      stepShearMatrix_apply_10, stepShearMatrix_apply_11, stepShearMatrix_apply_12,
      stepShearMatrix_apply_20, stepShearMatrix_apply_21, stepShearMatrix_apply_22,
      stepShearSigma11_zero, stepShearSigma22_zero, stepShearSigma12_zero] <;>
    norm_num
  · rw [stepShearSigma11_def, stepShearSigma12_def, stepShearRelaxModulus_def]; exact hpack.1
  · rw [stepShearSigma11_def, stepShearSigma12_def, stepShearRelaxModulus_def]; exact hpack.2.1
  · rw [stepShearSigma22_def, stepShearSigma12_def, stepShearRelaxModulus_def]; exact hpack.2.2.1
  · rw [stepShearSigma22_def, stepShearSigma12_def, stepShearRelaxModulus_def]; exact hpack.2.2.2

/-! ### Long-time asymptotic separability and general non-separability -/

/-- Long-time asymptotic time-strain separability: for $G \ne 0$, $\lambda > 0$, and
$0 \le \alpha \le 1$, as $t \to \infty$ the ratio $G(t, \gamma) / G(t)$ converges to the damping
function $h(\gamma) = (1 + \alpha(1 - \alpha)\gamma^2)^{-1}$. -/
theorem stepShearRelaxModulus_asymptotic_separable {G α lam γ : ℝ} (hG : G ≠ 0)
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Filter.Tendsto
      (fun t ↦ stepShearRelaxModulus G α lam γ t / linearRelaxModulus G lam t)
      Filter.atTop (nhds (stepShearDamping α γ)) := by
  have hratio : (fun t ↦ stepShearRelaxModulus G α lam γ t / linearRelaxModulus G lam t) =
      fun t ↦ (stepShearDenom α lam γ t)⁻¹ := by
    funext t
    exact stepShearRelaxModulus_div_linearRelaxModulus hG
  rw [hratio, stepShearDamping_def]
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -t / lam) Filter.atTop Filter.atBot := by
    have hdiv : Filter.Tendsto (fun t : ℝ ↦ t / lam) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hlam Filter.tendsto_id
    have hcomp : Filter.Tendsto (fun t : ℝ ↦ -(t / lam)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hdiv
    simpa [neg_div] using hcomp
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t / lam)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hp : Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t / lam)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hden : Filter.Tendsto (stepShearDenom α lam γ) Filter.atTop
      (nhds (1 + α * (1 - α) * γ ^ 2)) := by
    have hfun : stepShearDenom α lam γ = fun t ↦
        1 + α * (1 - Real.exp (-t / lam)) * (1 - α * (1 - Real.exp (-t / lam))) * γ ^ 2 := by
      funext t
      exact stepShearDenom_eq_factor α lam γ t
    rw [hfun]
    have h1 : Filter.Tendsto (fun t ↦ α * (1 - Real.exp (-t / lam))) Filter.atTop (nhds α) := by
      simpa using hp.const_mul α
    have h2 : Filter.Tendsto (fun t ↦ 1 - α * (1 - Real.exp (-t / lam))) Filter.atTop
        (nhds (1 - α)) :=
      tendsto_const_nhds.sub h1
    simpa using (tendsto_const_nhds.add ((h1.mul h2).mul_const (γ ^ 2)))
  have hne : 1 + α * (1 - α) * γ ^ 2 ≠ 0 := by
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hpos : 0 < 1 + α * (1 - α) * γ ^ 2 := by positivity
    exact hpos.ne'
  exact hden.inv₀ hne

/-- The step-shear relaxation modulus of the single-mode Giesekus model is not time-strain
separable on $t \ge 0$ whenever $G \ne 0$, $\lambda > 0$, and $0 < \alpha < 1$. -/
theorem stepShearRelaxModulus_not_separable {G α lam : ℝ} (hG : G ≠ 0) (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∃ (g₁ g₂ : ℝ → ℝ), ∀ t ≥ 0, ∀ γ, stepShearRelaxModulus G α lam γ t = g₁ t * g₂ γ := by
  rintro ⟨g₁, g₂, hsep⟩
  have h00 : G = g₁ 0 * g₂ 0 := by simpa using hsep 0 le_rfl 0
  have h01 : G = g₁ 0 * g₂ 1 := by simpa using hsep 0 le_rfl 1
  have hg1_ne : g₁ 0 ≠ 0 := by
    intro hg
    rw [hg, zero_mul] at h00
    exact hG h00
  have hg2_eq : g₂ 1 = g₂ 0 := mul_left_cancel₀ hg1_ne (h01.symm.trans h00)
  have hlam0 : stepShearRelaxModulus G α lam 0 lam = g₁ lam * g₂ 0 := hsep lam hlam.le 0
  have hlam1 : stepShearRelaxModulus G α lam 1 lam = g₁ lam * g₂ 1 := hsep lam hlam.le 1
  have heq : stepShearRelaxModulus G α lam 1 lam = stepShearRelaxModulus G α lam 0 lam := by
    rw [hlam1, hlam0, hg2_eq]
  rw [stepShearRelaxModulus_gamma_zero, stepShearRelaxModulus_def, linearRelaxModulus_def] at heq
  have hnum_ne : G * Real.exp (-lam / lam) ≠ 0 := mul_ne_zero hG (Real.exp_ne_zero _)
  have hD_pos : 0 < stepShearDenom α lam 1 lam :=
    stepShearDenom_pos hα0.le hα1.le hlam hlam.le
  have hD_eq_one : stepShearDenom α lam 1 lam = 1 := by
    have hmul : G * Real.exp (-lam / lam) =
        G * Real.exp (-lam / lam) * stepShearDenom α lam 1 lam :=
      (div_eq_iff hD_pos.ne').mp heq
    have hmul' : G * Real.exp (-lam / lam) * stepShearDenom α lam 1 lam =
        G * Real.exp (-lam / lam) * 1 := by
      simpa using hmul.symm
    exact mul_left_cancel₀ hnum_ne hmul'
  rw [stepShearDenom_eq_factor] at hD_eq_one
  have hdiv : -lam / lam = -1 := by rw [neg_div, div_self hlam.ne']
  rw [hdiv, one_pow, mul_one] at hD_eq_one
  have hexp_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hp_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt
  have hp_lt : 1 - Real.exp (-1) < 1 := by linarith
  have hαp_lt : α * (1 - Real.exp (-1)) < 1 := by
    calc
      α * (1 - Real.exp (-1)) < 1 * 1 := mul_lt_mul'' hα1 hp_lt hα0.le hp_pos.le
      _ = 1 := one_mul 1
  have hprod_pos : 0 < α * (1 - Real.exp (-1)) * (1 - α * (1 - Real.exp (-1))) := by
    have h1 : 0 < 1 - α * (1 - Real.exp (-1)) := sub_pos.mpr hαp_lt
    positivity
  linarith

/-- Intended-domain check on the physical benchmark parameter set `GiesekusParams.benchmark`
($G = 1$, $\lambda = 1$, $\alpha = 3/10$, $\eta_s = 0$): the step-shear relaxation modulus is not
time-strain separable on $t \ge 0$. -/
theorem stepShearRelaxModulus_not_separable_benchmark :
    ¬ ∃ g₁ g₂ : ℝ → ℝ, ∀ t ≥ 0, ∀ γ,
      stepShearRelaxModulus GiesekusParams.benchmark.modulus GiesekusParams.benchmark.anisotropy
        GiesekusParams.benchmark.relaxTime γ t = g₁ t * g₂ γ := by
  apply stepShearRelaxModulus_not_separable
  · rw [GiesekusParams.benchmark_modulus]; norm_num
  · rw [GiesekusParams.benchmark_relaxTime]; norm_num
  · rw [GiesekusParams.benchmark_anisotropy]; norm_num
  · rw [GiesekusParams.benchmark_anisotropy]; norm_num

end Papers.arxiv_2301_11131

end
