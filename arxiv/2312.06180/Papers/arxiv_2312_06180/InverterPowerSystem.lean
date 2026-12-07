module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2312_06180.ReducedContraction

import Papers.arxiv_2312_06180.MatrixMeasure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inverter-Interfaced Power Source DAE System (Example IV.3)

Formalizes Section IV-B Example IV.3 (lines 1011–1107) of Yin,
Jayawardhana, and Trenn (*Contraction analysis of time-varying DAE systems via auxiliary ODE
systems*, arXiv:2312.06180v1) under standard Lean axioms:

1. **General and numerical closed-loop inverter-interfaced power source DAE models**:
   the parameterized droop-controlled active/reactive power DAE system (`inverterPowerDAE`) with
   differential state $w = (P, Q)$ and algebraic polar bus-voltage state $z = (\theta, V)$, the
   numerical closed-loop proportional-feedback specialization (`inverterPowerNumericalDAE`), their
   exact identification (`inverterPowerNumericalDAE_eq_inverterPowerDAE`), and the desired
   operating equilibrium $(P^*, Q^*) = (1, -1)$, $(\theta^*, V^*) = (0, 1)$ when $k_1 = k_2$
   (`isEquilibrium_inverterPowerNumericalDAE`).
2. **Variational partial Jacobians, algebraic sensitivity, and reduced Jacobian $J_M(V, \theta)$**:
   closed-form partial Jacobians (`inverterPowerNumericalDAE_jacFw`,
   `inverterPowerNumericalDAE_jacFz`, `inverterPowerNumericalDAE_jacGw`,
   `inverterPowerNumericalDAE_jacGz`), determinant $\det(\partial g / \partial z) = -2V$
   (`inverterPowerNumericalDAE_det_jacGz`), bounded algebraic sensitivity
   $\|(\partial g / \partial z)^{-1}(\partial g / \partial w)\|_1 \le 39/19$ on $V \in [0.95, 1.05]$
   (`inverterAlgSensitivity`, `inverterPowerNumericalDAE_inv_jacGz_mul_jacGw`,
   `norm_toLpCLM_one_inverterAlgSensitivity_le`), and reduced Jacobian $J_M(V, \theta)$ at $M = I_2$
   satisfying $\mu_1(J_M(V, \theta)) < -1.1$ for $k_1 = k_2 = 0.5$ across $V \in [0.95, 1.05]$ and
   $\theta \in \mathbb{R}$ (`inverterReducedJM`,
   `inverterPowerNumericalDAE_reducedVariationalMatrix`, `lpLogNorm_one_inverterReducedJM_lt`).
3. **Polar constraint resolution and end-to-end nonlinear local contraction and stability**:
   explicit polar algebraic inverse $\psi(P, Q)$ on $P - Q > 0$ (`inverterPolarMap`,
   `inverterPolarMap_g_eq_zero`, `eq_inverterPolarMap_of_g_eq_zero_of_sub_pos`,
   `eq_inverterPolarMap_of_g_eq_zero`), nonlinear $\ell^1$ local contraction for any convex
   operating region $W$ mapping into `inverterOperatingZ`
   (`isContractingOn_inverterPowerNumericalDAE_of_convex`,
   `isContractingOn_inverterPowerNumericalDAE`), and exponential convergence to the operating
   equilibrium on $W \times Z$ (`exp_convergence_inverterPowerNumericalDAE_of_convex`,
   `exp_convergence_inverterPowerNumericalDAE`).

## Main declarations

* `inverterPowerDAE`, `inverterPowerNumericalDAE`,
  `inverterPowerNumericalDAE_eq_inverterPowerDAE`,
  `isEquilibrium_inverterPowerNumericalDAE`.
* `inverterPowerNumericalDAE_jacFw`, `inverterPowerNumericalDAE_jacFz`,
  `inverterPowerNumericalDAE_jacGw`, `inverterPowerNumericalDAE_jacGz`,
  `inverterPowerNumericalDAE_det_jacGz`.
* `inverterAlgSensitivity`, `inverterPowerNumericalDAE_inv_jacGz_mul_jacGw`,
  `norm_toLpCLM_one_inverterAlgSensitivity_le`.
* `inverterReducedJM`, `inverterPowerNumericalDAE_reducedVariationalMatrix`,
  `inverterReducedJM_colSum_zero_lt`, `inverterReducedJM_colSum_one_lt`,
  `lpLogNorm_one_inverterReducedJM_lt`.
* `inverterOperatingW`, `inverterOperatingZ`, `inverterPolarMap`,
  `inverterPolarMap_g_eq_zero`, `eq_inverterPolarMap_of_g_eq_zero_of_sub_pos`,
  `eq_inverterPolarMap_of_g_eq_zero`, `isContractingOn_inverterPowerNumericalDAE_of_convex`,
  `exp_convergence_inverterPowerNumericalDAE_of_convex`,
  `isContractingOn_inverterPowerNumericalDAE`,
  `exp_convergence_inverterPowerNumericalDAE`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Droop-controlled inverter DAE (Eq. (50)) and numerical closed-loop system in Example IV.3
    (lines 1011–1063) ↔ `inverterPowerDAE`, `inverterPowerNumericalDAE`,
    `inverterPowerNumericalDAE_eq_inverterPowerDAE`, `isEquilibrium_inverterPowerNumericalDAE`.
  - Variational system, algebraic sensitivity bound, and reduced Jacobian $J_M(V, \theta)$ with
    $\mu_1(J_M(V, \theta)) < -1.1$ at $k_1 = k_2 = 0.5$ (lines 1064–1096) ↔
    `inverterPowerNumericalDAE_jacFw`, `inverterPowerNumericalDAE_jacFz`,
    `inverterPowerNumericalDAE_jacGw`, `inverterPowerNumericalDAE_jacGz`,
    `inverterAlgSensitivity`, `norm_toLpCLM_one_inverterAlgSensitivity_le`,
    `inverterReducedJM`, `inverterPowerNumericalDAE_reducedVariationalMatrix`,
    `lpLogNorm_one_inverterReducedJM_lt`.
  - Local contraction and exponential stability with respect to $(P^*, Q^*) = (1, -1)$ and
    $V\angle\theta = 1\angle 0$ (lines 1096–1097) ↔ `inverterOperatingW`, `inverterOperatingZ`,
    `inverterPolarMap`, `isContractingOn_inverterPowerNumericalDAE_of_convex`,
    `exp_convergence_inverterPowerNumericalDAE_of_convex`,
    `isContractingOn_inverterPowerNumericalDAE`,
    `exp_convergence_inverterPowerNumericalDAE`.

## Formalization Notes

* In the inline reduced variational equation on line 1078, the second term of $\delta\dot{P}$
  writes $\delta\theta$ in place of $\delta Q$; the reduced Jacobian matrix $J_M(V, \theta)$ on
  line 1091 has the intended $(1, 2)$ entry $-(\sin\theta + \cos\theta)/(2V)$ multiplying
  $\delta Q$, which is proved in `inverterPowerNumericalDAE_reducedVariationalMatrix`.
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal NNReal Topology

/-! ### 3. Inverter-interfaced power source DAE system -/

/-- General **inverter-interfaced power source DAE system** with differential state $w = (P, Q)$
and algebraic state $z = (\theta, V)$. -/
noncomputable def inverterPowerDAE (τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) : TimeInvariantDAE (Fin 2) (Fin 2) where
  f w z i :=
    if i = 0 then (1 / τ₁) * (-w 0 + Pref - d₁ * (z 0 - θref))
    else (1 / τ₂) * (-w 1 + Qref - d₂ * (z 1 - Vref)) + u w
  g w z i :=
    if i = 0 then w 0 - G * z 1 * Real.cos (z 0) - B * z 1 * Real.sin (z 0)
    else w 1 - G * z 1 * Real.sin (z 0) + B * z 1 * Real.cos (z 0)

/-- Definitional unfolding of `inverterPowerDAE`. -/
theorem inverterPowerDAE_def (τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) :
    inverterPowerDAE τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B u =
      { f := fun w z i ↦
          if i = 0 then (1 / τ₁) * (-w 0 + Pref - d₁ * (z 0 - θref))
          else (1 / τ₂) * (-w 1 + Qref - d₂ * (z 1 - Vref)) + u w
        g := fun w z i ↦
          if i = 0 then w 0 - G * z 1 * Real.cos (z 0) - B * z 1 * Real.sin (z 0)
          else w 1 - G * z 1 * Real.sin (z 0) + B * z 1 * Real.cos (z 0) } := by rfl

@[simp, grind =]
theorem inverterPowerDAE_f (τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (w z : Fin 2 → ℝ) (i : Fin 2) :
    (inverterPowerDAE τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B u).f w z i =
      if i = 0 then (1 / τ₁) * (-w 0 + Pref - d₁ * (z 0 - θref))
      else (1 / τ₂) * (-w 1 + Qref - d₂ * (z 1 - Vref)) + u w := by rfl

@[simp, grind =]
theorem inverterPowerDAE_g (τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (w z : Fin 2 → ℝ) (i : Fin 2) :
    (inverterPowerDAE τ₁ τ₂ d₁ d₂ Pref Qref θref Vref G B u).g w z i =
      if i = 0 then w 0 - G * z 1 * Real.cos (z 0) - B * z 1 * Real.sin (z 0)
      else w 1 - G * z 1 * Real.sin (z 0) + B * z 1 * Real.cos (z 0) := by rfl

/-- Numerical closed-loop inverter-interfaced power source DAE system under proportional feedback
$u = k_1 P + k_2 Q$. -/
noncomputable def inverterPowerNumericalDAE (k₁ k₂ : ℝ) : TimeInvariantDAE (Fin 2) (Fin 2) where
  f w z i :=
    if i = 0 then -3 * w 0 - z 0 + 3
    else -3 * w 1 - z 1 - 2 + k₁ * w 0 + k₂ * w 1
  g w z i :=
    if i = 0 then w 0 - z 1 * Real.cos (z 0) - z 1 * Real.sin (z 0)
    else w 1 - z 1 * Real.sin (z 0) + z 1 * Real.cos (z 0)

/-- Definitional unfolding of `inverterPowerNumericalDAE`. -/
theorem inverterPowerNumericalDAE_def (k₁ k₂ : ℝ) :
    inverterPowerNumericalDAE k₁ k₂ =
      { f := fun w z i ↦
          if i = 0 then -3 * w 0 - z 0 + 3
          else -3 * w 1 - z 1 - 2 + k₁ * w 0 + k₂ * w 1
        g := fun w z i ↦
          if i = 0 then w 0 - z 1 * Real.cos (z 0) - z 1 * Real.sin (z 0)
          else w 1 - z 1 * Real.sin (z 0) + z 1 * Real.cos (z 0) } := by rfl

@[simp, grind =]
theorem inverterPowerNumericalDAE_f (k₁ k₂ : ℝ) (w z : Fin 2 → ℝ) (i : Fin 2) :
    (inverterPowerNumericalDAE k₁ k₂).f w z i =
      if i = 0 then -3 * w 0 - z 0 + 3
      else -3 * w 1 - z 1 - 2 + k₁ * w 0 + k₂ * w 1 := by rfl

@[simp, grind =]
theorem inverterPowerNumericalDAE_g (k₁ k₂ : ℝ) (w z : Fin 2 → ℝ) (i : Fin 2) :
    (inverterPowerNumericalDAE k₁ k₂).g w z i =
      if i = 0 then w 0 - z 1 * Real.cos (z 0) - z 1 * Real.sin (z 0)
      else w 1 - z 1 * Real.sin (z 0) + z 1 * Real.cos (z 0) := by rfl

/-- `inverterPowerNumericalDAE k₁ k₂` coincides with `inverterPowerDAE` at
$\tau_1 = \tau_2 = d_1 = d_2 = 1/3$, $(P_{\mathrm{ref}}, Q_{\mathrm{ref}}, \theta_{\mathrm{ref}},
V_{\mathrm{ref}}) = (1, -1, 0, 1)$, $G = B = 1$, and $u(P, Q) = k_1 P + k_2 Q$. -/
theorem inverterPowerNumericalDAE_eq_inverterPowerDAE (k₁ k₂ : ℝ) :
    inverterPowerNumericalDAE k₁ k₂ =
      inverterPowerDAE (1 / 3) (1 / 3) (1 / 3) (1 / 3) 1 (-1) 0 1 1 1
        (fun w ↦ k₁ * w 0 + k₂ * w 1) := by
  ext w z i <;> fin_cases i <;> simp <;> ring

/-- Whenever $k_1 = k_2$, $(P^*, Q^*) = (1, -1)$, $(\theta^*, V^*) = (0, 1)$ is an equilibrium of
`inverterPowerNumericalDAE k₁ k₂`. -/
theorem isEquilibrium_inverterPowerNumericalDAE {k₁ k₂ : ℝ} (hk : k₁ = k₂) :
    (inverterPowerNumericalDAE k₁ k₂).IsEquilibrium ![1, -1] ![0, 1] := by
  rw [TimeInvariantDAE.isEquilibrium_iff]
  refine ⟨by ext i; fin_cases i; (· simp); (· simp [hk]; ring),
    by ext i; fin_cases i <;> simp⟩

private lemma toMatrix'_fderiv_fin2 {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ}
    (h0 : HasFDerivAt (fun y ↦ F y 0)
      (M 0 0 • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
        M 0 1 • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))) x)
    (h1 : HasFDerivAt (fun y ↦ F y 1)
      (M 1 0 • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
        M 1 1 • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))) x) :
    LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap = M := by
  let L : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
    if i = 0 then
      M 0 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        M 0 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    else
      M 1 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        M 1 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hF : HasFDerivAt F (ContinuousLinearMap.pi L) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [L] using h0
    · simpa [L] using h1
  rw [hF.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L, LinearMap.toMatrix'_apply]

/-- Partial Jacobian $\frac{\partial f}{\partial w}$ of `inverterPowerNumericalDAE k₁ k₂`. -/
theorem inverterPowerNumericalDAE_jacFw (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ) :
    (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacFw t w z =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -3 else 0)
        else (if j = 0 then k₁ else -3 + k₂) := by
  rw [TimeVaryingDAE.jacFw_def]
  simp_rw [TimeInvariantDAE.toTimeVaryingDAE_f]
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  refine toMatrix'_fderiv_fin2 ?_ ?_
  · exact (((((-3 : ℝ) • π₀).hasFDerivAt (x := w)).sub_const (z 0)).add_const 3).congr_fderiv
      (by ext v; simp [π₀])
  · simp only [inverterPowerNumericalDAE_f, one_ne_zero, ↓reduceIte]
    exact (((((((-3 : ℝ) • π₁).hasFDerivAt (x := w)).sub_const (z 1)).sub_const 2).fun_add
      ((k₁ • π₀).hasFDerivAt (x := w))).fun_add
      ((k₂ • π₁).hasFDerivAt (x := w))).congr_fderiv (by ext v; simp [π₀, π₁]; ring)

/-- Partial Jacobian $\frac{\partial f}{\partial z} = -I_2$ of `inverterPowerNumericalDAE k₁ k₂`. -/
theorem inverterPowerNumericalDAE_jacFz (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ) :
    (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacFz t w z =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [TimeVaryingDAE.jacFz_def]
  simp_rw [TimeInvariantDAE.toTimeVaryingDAE_f]
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  refine toMatrix'_fderiv_fin2 ?_ ?_
  · exact (((hasFDerivAt_const (-3 * w 0) z).sub (π₀.hasFDerivAt (x := z))).add_const
      3).congr_fderiv (by ext v; simp [π₀])
  · exact (((((hasFDerivAt_const (-3 * w 1) z).sub (π₁.hasFDerivAt (x := z))).sub_const
      2).add_const (k₁ * w 0)).add_const (k₂ * w 1)).congr_fderiv (by ext v; simp [π₁])

/-- Partial Jacobian $\frac{\partial g}{\partial w} = I_2$ of `inverterPowerNumericalDAE k₁ k₂`. -/
theorem inverterPowerNumericalDAE_jacGw (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ) :
    (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGw t w z =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [TimeVaryingDAE.jacGw_def]
  simp_rw [TimeInvariantDAE.toTimeVaryingDAE_g]
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  refine toMatrix'_fderiv_fin2 ?_ ?_
  · exact (((π₀.hasFDerivAt (x := w)).sub_const (z 1 * Real.cos (z 0))).sub_const
      (z 1 * Real.sin (z 0))).congr_fderiv (by ext v; simp [π₀])
  · exact (((π₁.hasFDerivAt (x := w)).sub_const (z 1 * Real.sin (z 0))).add_const
      (z 1 * Real.cos (z 0))).congr_fderiv (by ext v; simp [π₁])

/-- Partial Jacobian $\frac{\partial g}{\partial z}$ of `inverterPowerNumericalDAE k₁ k₂`. -/
theorem inverterPowerNumericalDAE_jacGz (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ) :
    (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGz t w z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then z 1 * (Real.sin (z 0) - Real.cos (z 0))
          else -(Real.cos (z 0) + Real.sin (z 0))
        else
          if j = 0 then -z 1 * (Real.cos (z 0) + Real.sin (z 0))
          else Real.cos (z 0) - Real.sin (z 0) := by
  rw [TimeVaryingDAE.jacGz_def]
  simp_rw [TimeInvariantDAE.toTimeVaryingDAE_g]
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hcos : HasFDerivAt (Real.cos ∘ π₀) ((-Real.sin (z 0)) • π₀) z :=
    HasDerivAt.comp_hasFDerivAt z (Real.hasDerivAt_cos (z 0)) π₀.hasFDerivAt
  have hsin : HasFDerivAt (Real.sin ∘ π₀) (Real.cos (z 0) • π₀) z :=
    HasDerivAt.comp_hasFDerivAt z (Real.hasDerivAt_sin (z 0)) π₀.hasFDerivAt
  have hvcos := (π₁.hasFDerivAt (x := z)).mul hcos
  have hvsin := (π₁.hasFDerivAt (x := z)).mul hsin
  refine toMatrix'_fderiv_fin2 ?_ ?_
  · exact (((hasFDerivAt_const (w 0) z).sub hvcos).sub hvsin).congr_fderiv
      (by ext v; simp [π₀, π₁]; ring)
  · exact (((hasFDerivAt_const (w 1) z).sub hvsin).add hvcos).congr_fderiv
      (by ext v; simp [π₀, π₁]; ring)

/-- Determinant $\det\left(\frac{\partial g}{\partial z}\right) = -2 z_1$ for
`inverterPowerNumericalDAE k₁ k₂`. -/
theorem inverterPowerNumericalDAE_det_jacGz (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ) :
    ((inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGz t w z).det = -2 * z 1 := by
  rw [inverterPowerNumericalDAE_jacGz, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  linear_combination -2 * z 1 * Real.sin_sq_add_cos_sq (z 0)

/-- The algebraic sensitivity matrix
$\left[\frac{\partial g}{\partial z}\right]^{-1}\frac{\partial g}{\partial w}(V, \theta)$ of the
closed-loop inverter DAE system. -/
noncomputable def inverterAlgSensitivity (V θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (Real.sin θ - Real.cos θ) / (2 * V) else -(Real.sin θ + Real.cos θ) / (2 * V)
    else (if j = 0 then -(Real.sin θ + Real.cos θ) / 2 else -(Real.sin θ - Real.cos θ) / 2)

/-- Definitional unfolding of `inverterAlgSensitivity`. -/
theorem inverterAlgSensitivity_def (V θ : ℝ) :
    inverterAlgSensitivity V θ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then (Real.sin θ - Real.cos θ) / (2 * V)
          else -(Real.sin θ + Real.cos θ) / (2 * V)
        else
          if j = 0 then -(Real.sin θ + Real.cos θ) / 2 else -(Real.sin θ - Real.cos θ) / 2 := by
  rfl

@[simp, grind =]
theorem inverterAlgSensitivity_apply (V θ : ℝ) (i j : Fin 2) :
    inverterAlgSensitivity V θ i j =
      if i = 0 then
        if j = 0 then (Real.sin θ - Real.cos θ) / (2 * V) else -(Real.sin θ + Real.cos θ) / (2 * V)
      else (if j = 0 then -(Real.sin θ + Real.cos θ) / 2 else -(Real.sin θ - Real.cos θ) / 2) := by
  rfl

/-- Whenever $V = z_1 \ne 0$, $\left(\frac{\partial g}{\partial z}\right)^{-1}
\frac{\partial g}{\partial w}$ equals `inverterAlgSensitivity (z 1) (z 0)`. -/
theorem inverterPowerNumericalDAE_inv_jacGz_mul_jacGw (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ)
    (hV : z 1 ≠ 0) :
    ((inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGz t w z)⁻¹ *
      (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGw t w z =
      inverterAlgSensitivity (z 1) (z 0) := by
  rw [inverterPowerNumericalDAE_jacGw, Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  rw [inverterPowerNumericalDAE_jacGz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, inverterAlgSensitivity_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
      Matrix.one_apply]
  · field_simp [hV]; linear_combination 2 * Real.sin_sq_add_cos_sq (z 0)
  · field_simp [hV]; ring
  · field_simp [hV]; ring
  · field_simp [hV]; linear_combination 2 * Real.sin_sq_add_cos_sq (z 0)

/-- Uniform $\ell^1$ operator-norm bound
$\left\|\left[\frac{\partial g}{\partial z}\right]^{-1}\frac{\partial g}{\partial w}\right\|_1
\le \frac{39}{19}$ across $V \in [0.95, 1.05]$ and $\theta \in \mathbb{R}$. -/
theorem norm_toLpCLM_one_inverterAlgSensitivity_le (V θ : ℝ)
    (hV : V ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ)) :
    ‖Matrix.toLpCLM 1 (inverterAlgSensitivity V θ)‖ ≤ 39 / 19 := by
  rw [norm_toLpCLM_one_eq_sup', Finset.sup'_le_iff]
  have hV_pos : 0 < V := by linarith [hV.1]
  have h2V_pos : 0 < 2 * V := by positivity
  have hinv_le : 1 / V ≤ 20 / 19 := by rw [div_le_iff₀ hV_pos]; linarith [hV.1]
  have hd : |Real.sin θ - Real.cos θ| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one θ, Real.abs_cos_le_one θ])
  have hs : |Real.sin θ + Real.cos θ| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one θ, Real.abs_cos_le_one θ])
  intro j _
  fin_cases j <;> rw [Fin.sum_univ_two] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inverterAlgSensitivity_apply, ↓reduceIte,
      one_ne_zero, neg_div, abs_neg]
  · rw [abs_div, abs_of_pos h2V_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.sin θ - Real.cos θ| / (2 * V) ≤ 1 / V := by
      rw [div_le_div_iff₀ h2V_pos hV_pos]; nlinarith
    linarith
  · rw [abs_div, abs_of_pos h2V_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.sin θ + Real.cos θ| / (2 * V) ≤ 1 / V := by
      rw [div_le_div_iff₀ h2V_pos hV_pos]; nlinarith
    linarith

/-- The reduced Jacobian matrix $J_M(V, \theta)$ of `inverterPowerNumericalDAE k₁ k₂` at
$M = I_2$. -/
noncomputable def inverterReducedJM (k₁ k₂ V θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -3 + (Real.sin θ - Real.cos θ) / (2 * V)
      else -(Real.sin θ + Real.cos θ) / (2 * V)
    else (if j = 0 then k₁ - (Real.sin θ + Real.cos θ) / 2
      else -3 + k₂ - (Real.sin θ - Real.cos θ) / 2)

/-- Definitional unfolding of `inverterReducedJM`. -/
theorem inverterReducedJM_def (k₁ k₂ V θ : ℝ) :
    inverterReducedJM k₁ k₂ V θ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -3 + (Real.sin θ - Real.cos θ) / (2 * V)
          else -(Real.sin θ + Real.cos θ) / (2 * V)
        else (if j = 0 then k₁ - (Real.sin θ + Real.cos θ) / 2
          else -3 + k₂ - (Real.sin θ - Real.cos θ) / 2) := by rfl

@[simp, grind =]
theorem inverterReducedJM_apply (k₁ k₂ V θ : ℝ) (i j : Fin 2) :
    inverterReducedJM k₁ k₂ V θ i j =
      if i = 0 then
        if j = 0 then -3 + (Real.sin θ - Real.cos θ) / (2 * V)
        else -(Real.sin θ + Real.cos θ) / (2 * V)
      else (if j = 0 then k₁ - (Real.sin θ + Real.cos θ) / 2
        else -3 + k₂ - (Real.sin θ - Real.cos θ) / 2) := by rfl

/-- Whenever $V = z_1 \ne 0$, the reduced variational Jacobian of `inverterPowerNumericalDAE k₁ k₂`
equals `inverterReducedJM k₁ k₂ (z 1) (z 0)`. -/
theorem inverterPowerNumericalDAE_reducedVariationalMatrix (k₁ k₂ t : ℝ) (w z : Fin 2 → ℝ)
    (hV : z 1 ≠ 0) :
    (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacFw t w z -
      (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacFz t w z *
        ((inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGz t w z)⁻¹ *
        (inverterPowerNumericalDAE k₁ k₂).toTimeVaryingDAE.jacGw t w z =
      inverterReducedJM k₁ k₂ (z 1) (z 0) := by
  rw [Matrix.mul_assoc, inverterPowerNumericalDAE_inv_jacGz_mul_jacGw k₁ k₂ t w z hV,
    inverterPowerNumericalDAE_jacFw, inverterPowerNumericalDAE_jacFz, Matrix.neg_mul,
    Matrix.one_mul, sub_neg_eq_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma inverter_abs_trig_weighted_lt {V : ℝ} (θ : ℝ)
    (hV : V ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ)) :
    |Real.sin θ - Real.cos θ| / (2 * V) + |Real.sin θ + Real.cos θ| / 2 < 11 / 10 ∧
    |Real.sin θ + Real.cos θ| / (2 * V) + |Real.sin θ - Real.cos θ| / 2 < 11 / 10 := by
  have hV_pos : 0 < V := by linarith [hV.1]
  have hV2_pos : 0 < 4 * V ^ 2 := by positivity
  have hdiv : 2 / (4 * V ^ 2) ≤ 200 / 361 := by rw [div_le_iff₀ hV2_pos]; nlinarith [hV.1]
  let a := |Real.sin θ - Real.cos θ|
  let b := |Real.sin θ + Real.cos θ|
  have hab : a ^ 2 + b ^ 2 = 2 := by
    dsimp only [a, b]; rw [sq_abs, sq_abs]; linear_combination 2 * Real.sin_sq_add_cos_sq θ
  have hcs1 :
      (a / (2 * V) + b / 2) ^ 2 + (b / (2 * V) - a / 2) ^ 2 =
        (a ^ 2 + b ^ 2) / (4 * V ^ 2) + (a ^ 2 + b ^ 2) / 4 := by ring
  have hcs2 :
      (b / (2 * V) + a / 2) ^ 2 + (a / (2 * V) - b / 2) ^ 2 =
        (a ^ 2 + b ^ 2) / (4 * V ^ 2) + (a ^ 2 + b ^ 2) / 4 := by ring
  rw [hab] at hcs1 hcs2
  have hsq1 : (a / (2 * V) + b / 2) ^ 2 < (11 / 10 : ℝ) ^ 2 := by
    linarith [sq_nonneg (b / (2 * V) - a / 2)]
  have hsq2 : (b / (2 * V) + a / 2) ^ 2 < (11 / 10 : ℝ) ^ 2 := by
    linarith [sq_nonneg (a / (2 * V) - b / 2)]
  exact ⟨by nlinarith [show 0 ≤ a / (2 * V) + b / 2 by positivity],
    by nlinarith [show 0 ≤ b / (2 * V) + a / 2 by positivity]⟩

/-- Column $0$ logarithmic norm sum of `inverterReducedJM (1 / 2) (1 / 2) V θ` is $< -11/10$. -/
theorem inverterReducedJM_colSum_zero_lt (V θ : ℝ) (hV : V ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ)) :
    inverterReducedJM (1 / 2) (1 / 2) V θ 0 0 +
      |inverterReducedJM (1 / 2) (1 / 2) V θ 1 0| < -(11 / 10 : ℝ) := by
  simp only [inverterReducedJM_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hV_pos : 0 < 2 * V := by linarith [hV.1]
  have h1 : (Real.sin θ - Real.cos θ) / (2 * V) ≤ |Real.sin θ - Real.cos θ| / (2 * V) :=
    div_le_div_of_nonneg_right (le_abs_self _) hV_pos.le
  have h2 : |1 / 2 - (Real.sin θ + Real.cos θ) / 2| ≤ 1 / 2 + |Real.sin θ + Real.cos θ| / 2 := by
    calc |1 / 2 - (Real.sin θ + Real.cos θ) / 2|
      _ ≤ |(1 / 2 : ℝ)| + |(Real.sin θ + Real.cos θ) / 2| := abs_sub _ _
      _ = 1 / 2 + |Real.sin θ + Real.cos θ| / 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [(inverter_abs_trig_weighted_lt θ hV).1]

/-- Column $1$ logarithmic norm sum of `inverterReducedJM (1 / 2) (1 / 2) V θ` is $< -11/10$. -/
theorem inverterReducedJM_colSum_one_lt (V θ : ℝ) (hV : V ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ)) :
    inverterReducedJM (1 / 2) (1 / 2) V θ 1 1 +
      |inverterReducedJM (1 / 2) (1 / 2) V θ 0 1| < -(11 / 10 : ℝ) := by
  simp only [inverterReducedJM_apply, Fin.isValue, one_ne_zero, ↓reduceIte, neg_div, abs_neg]
  have hV_pos : 0 < 2 * V := by linarith [hV.1]
  rw [abs_div, abs_of_pos hV_pos]
  have h1 : -((Real.sin θ - Real.cos θ) / 2) ≤ |Real.sin θ - Real.cos θ| / 2 := by
    linarith [neg_abs_le (Real.sin θ - Real.cos θ)]
  linarith [(inverter_abs_trig_weighted_lt θ hV).2]

/-- **Uniform $1$-norm matrix measure bound**: for $k_1 = k_2 = 1/2$, $V \in [0.95, 1.05]$, and
$\theta \in \mathbb{R}$, $\mu_1(J_M(V, \theta)) < -11/10 = -1.1$. -/
theorem lpLogNorm_one_inverterReducedJM_lt (V θ : ℝ) (hV : V ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ)) :
    Matrix.lpLogNorm 1 (inverterReducedJM (1 / 2) (1 / 2) V θ) < -(11 / 10 : ℝ) := by
  rw [lpLogNorm_one_lt_iff]
  intro j
  fin_cases j
  · simpa [Fin.univ_succ] using inverterReducedJM_colSum_zero_lt V θ hV
  · simpa [Fin.univ_succ] using inverterReducedJM_colSum_one_lt V θ hV

/-- Convex active-reactive power operating box $W = [0.98, 1.02] \times [-1.02, -0.98]$ around
$(P^*, Q^*) = (1, -1)$. -/
def inverterOperatingW : Set (Fin 2 → ℝ) :=
  { w | w 0 ∈ Icc (49 / 50 : ℝ) (51 / 50 : ℝ) ∧ w 1 ∈ Icc (-(51 / 50 : ℝ)) (-(49 / 50 : ℝ)) }

/-- Definitional unfolding of `inverterOperatingW`. -/
theorem inverterOperatingW_def :
    inverterOperatingW =
      { w : Fin 2 → ℝ |
        w 0 ∈ Icc (49 / 50 : ℝ) (51 / 50 : ℝ) ∧
        w 1 ∈ Icc (-(51 / 50 : ℝ)) (-(49 / 50 : ℝ)) } := by rfl

/-- Safe angle-voltage operating region $Z = [-\pi/2, \pi/2] \times [0.95, 1.05]$. -/
noncomputable def inverterOperatingZ : Set (Fin 2 → ℝ) :=
  { z | z 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ z 1 ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ) }

/-- Definitional unfolding of `inverterOperatingZ`. -/
theorem inverterOperatingZ_def :
    inverterOperatingZ =
      { z : Fin 2 → ℝ |
        z 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        z 1 ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ) } := by rfl

/-- Explicit polar algebraic inverse $\psi(P, Q) = \bigl(\arctan\frac{P + Q}{P - Q},\,
\sqrt{\frac{P^2 + Q^2}{2}}\bigr)$ resolving $0 = g(P, Q, \theta, V)$ on $P - Q > 0$. -/
noncomputable def inverterPolarMap (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then Real.arctan ((w 0 + w 1) / (w 0 - w 1))
    else Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2)

/-- Definitional unfolding of `inverterPolarMap`. -/
theorem inverterPolarMap_def (w : Fin 2 → ℝ) :
    inverterPolarMap w = fun i ↦
      if i = 0 then Real.arctan ((w 0 + w 1) / (w 0 - w 1))
      else Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2) := by rfl

@[simp, grind =]
theorem inverterPolarMap_apply (w : Fin 2 → ℝ) (i : Fin 2) :
    inverterPolarMap w i =
      if i = 0 then Real.arctan ((w 0 + w 1) / (w 0 - w 1))
      else Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2) := by rfl

/-- On $P - Q > 0$, `inverterPolarMap` solves $g(w, \psi(w)) = 0$ identically. -/
theorem inverterPolarMap_g_eq_zero (k₁ k₂ : ℝ) {w : Fin 2 → ℝ} (hw : 0 < w 0 - w 1) :
    (inverterPowerNumericalDAE k₁ k₂).g w (inverterPolarMap w) = 0 := by
  let r : ℝ := (w 0 + w 1) / (w 0 - w 1)
  let V : ℝ := Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2)
  have hsq_pos : 0 < (w 0 ^ 2 + w 1 ^ 2) / 2 := by
    by_contra hle
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    linarith
  have hV_pos : 0 < V := Real.sqrt_pos.mpr hsq_pos
  have hV_sq : V ^ 2 = (w 0 ^ 2 + w 1 ^ 2) / 2 := Real.sq_sqrt hsq_pos.le
  have hr_sq : 1 + r ^ 2 = (2 * V / (w 0 - w 1)) ^ 2 := by
    dsimp only [r]; field_simp [hw.ne']; nlinarith [hV_sq]
  have hsqrt_r : Real.sqrt (1 + r ^ 2) = 2 * V / (w 0 - w 1) := by
    rw [hr_sq, Real.sqrt_sq (by positivity)]
  have hVcos : V * Real.cos (Real.arctan r) = (w 0 - w 1) / 2 := by
    rw [Real.cos_arctan, hsqrt_r]; field_simp [hw.ne', hV_pos.ne']
  have hVsin : V * Real.sin (Real.arctan r) = (w 0 + w 1) / 2 := by
    rw [Real.sin_arctan, hsqrt_r]; dsimp only [r]; field_simp [hw.ne', hV_pos.ne']
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inverterPowerNumericalDAE_g,
    inverterPolarMap_apply, ↓reduceIte, one_ne_zero, Pi.zero_apply]
  · change w 0 - V * Real.cos (Real.arctan r) - V * Real.sin (Real.arctan r) = 0; linarith
  · change w 1 - V * Real.sin (Real.arctan r) + V * Real.cos (Real.arctan r) = 0; linarith

/-- Uniqueness of the polar algebraic solution whenever $P - Q > 0$ and $z \in
`inverterOperatingZ`. -/
theorem eq_inverterPolarMap_of_g_eq_zero_of_sub_pos {k₁ k₂ : ℝ} {w z : Fin 2 → ℝ}
    (hw : 0 < w 0 - w 1) (hz : z ∈ inverterOperatingZ)
    (hg : (inverterPowerNumericalDAE k₁ k₂).g w z = 0) :
    z = inverterPolarMap w := by
  have hg0 : w 0 - z 1 * Real.cos (z 0) - z 1 * Real.sin (z 0) = 0 := by simpa using congrFun hg 0
  have hg1 : w 1 - z 1 * Real.sin (z 0) + z 1 * Real.cos (z 0) = 0 := by simpa using congrFun hg 1
  have hz1_pos : 0 < z 1 := by linarith [hz.2.1]
  have h2cos : 2 * z 1 * Real.cos (z 0) = w 0 - w 1 := by linarith
  have h2sin : 2 * z 1 * Real.sin (z 0) = w 0 + w 1 := by linarith
  have hcos_pos : 0 < Real.cos (z 0) := by nlinarith
  have hz0_gt : -(Real.pi / 2) < z 0 := lt_of_le_of_ne hz.1.1 fun heq ↦ by
    rw [← heq, Real.cos_neg, Real.cos_pi_div_two] at hcos_pos; exact lt_irrefl 0 hcos_pos
  have hz0_lt : z 0 < Real.pi / 2 := lt_of_le_of_ne hz.1.2 fun heq ↦ by
    rw [heq, Real.cos_pi_div_two] at hcos_pos; exact lt_irrefl 0 hcos_pos
  have htan : Real.tan (z 0) = (w 0 + w 1) / (w 0 - w 1) := by
    rw [Real.tan_eq_sin_div_cos, ← h2sin, ← h2cos]; field_simp [hz1_pos.ne', hcos_pos.ne']
  have hsq_eq : (w 0 ^ 2 + w 1 ^ 2) / 2 = z 1 ^ 2 := by
    rw [show w 0 = z 1 * (Real.cos (z 0) + Real.sin (z 0)) by linarith,
      show w 1 = z 1 * (Real.sin (z 0) - Real.cos (z 0)) by linarith]
    linear_combination z 1 ^ 2 * Real.sin_sq_add_cos_sq (z 0)
  ext i
  fin_cases i
  · simp [← htan, Real.arctan_tan hz0_gt hz0_lt]
  · simp [hsq_eq, Real.sqrt_sq hz1_pos.le]

/-- Uniqueness of the polar algebraic solution on `inverterOperatingW × inverterOperatingZ`. -/
theorem eq_inverterPolarMap_of_g_eq_zero {k₁ k₂ : ℝ} {w z : Fin 2 → ℝ}
    (hw : w ∈ inverterOperatingW) (hz : z ∈ inverterOperatingZ)
    (hg : (inverterPowerNumericalDAE k₁ k₂).g w z = 0) :
    z = inverterPolarMap w :=
  eq_inverterPolarMap_of_g_eq_zero_of_sub_pos (by linarith [hw.1.1, hw.2.2]) hz hg

/-- **Nonlinear local contraction of `inverterPowerNumericalDAE (1 / 2) (1 / 2)`** on any convex
operating region $W$ with $P - Q > 0$ and $\sqrt{(P^2 + Q^2)/2} \in [0.95, 1.05]$ paired with
$Z = [-\pi/2, \pi/2] \times [0.95, 1.05]$ in the $\ell^1$ norm. -/
theorem isContractingOn_inverterPowerNumericalDAE_of_convex (t₀ : ℝ) {W : Set (Fin 2 → ℝ)}
    (hW_conv : Convex ℝ W) (hW_pos : ∀ w ∈ W, 0 < w 0 - w 1)
    (hW_V : ∀ w ∈ W, Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2) ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ)) :
    (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.IsContractingOn
      1 t₀ W inverterOperatingZ := by
  let U : Set (Fin 2 → ℝ) := { w | 0 < w 0 - w 1 }
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_apply 1))
  have hWU : W ⊆ U := fun w hw ↦ hW_pos w hw
  have hψ_diff : ∀ w ∈ W, DifferentiableAt ℝ inverterPolarMap w := by
    intro w hw
    have hdiff_pos : 0 < w 0 - w 1 := hWU hw
    have hsq_pos : 0 < (w 0 ^ 2 + w 1 ^ 2) / 2 := by
      by_contra hle
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      linarith
    have d0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) w := π₀.differentiableAt
    have d1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) w := π₁.differentiableAt
    rw [differentiableAt_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, inverterPolarMap_apply, ↓reduceIte, div_eq_mul_inv]
      have hinv := DifferentiableAt.comp w (differentiableAt_inv hdiff_pos.ne') (d0.fun_sub d1)
      have hrat : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) * (y 0 - y 1)⁻¹) w :=
        (d0.fun_add d1).fun_mul hinv
      exact Real.differentiable_arctan.differentiableAt.comp w hrat
    · simp only [Fin.mk_one, Fin.isValue, inverterPolarMap_apply, one_ne_zero, ↓reduceIte,
        div_eq_mul_inv]
      have hq : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y 0 ^ 2 + y 1 ^ 2) * (2 : ℝ)⁻¹) w :=
        ((d0.fun_pow 2).fun_add (d1.fun_pow 2)).fun_mul (differentiableAt_const (2 : ℝ)⁻¹)
      have hsq_pos' : 0 < (w 0 ^ 2 + w 1 ^ 2) * (2 : ℝ)⁻¹ := by rwa [← div_eq_mul_inv]
      exact (Real.hasDerivAt_sqrt hsq_pos'.ne').differentiableAt.comp w hq
  have hψ_mem : ∀ w ∈ W, inverterPolarMap w ∈ inverterOperatingZ := by
    intro w hw
    refine ⟨⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩, ?_⟩
    simpa only [Fin.isValue, inverterPolarMap_apply, one_ne_zero, ↓reduceIte] using hW_V w hw
  let q₀₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ := π₀.comp (ContinuousLinearMap.fst ℝ _ _)
  let q₀₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ := π₁.comp (ContinuousLinearMap.fst ℝ _ _)
  let q₁₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ := π₀.comp (ContinuousLinearMap.snd ℝ _ _)
  let q₁₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ := π₁.comp (ContinuousLinearMap.snd ℝ _ _)
  have hf_diff : ∀ w ∈ W,
      DifferentiableAt ℝ
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (inverterPowerNumericalDAE (1 / 2) (1 / 2)).f p.1 p.2)
        (w, inverterPolarMap w) := by
    intro w _; rw [differentiableAt_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, inverterPowerNumericalDAE_f, ↓reduceIte]
      exact (((q₀₀.differentiableAt).const_mul (-3)).fun_sub q₁₀.differentiableAt).add_const 3
    · simp only [Fin.mk_one, Fin.isValue, inverterPowerNumericalDAE_f, one_ne_zero, ↓reduceIte]
      exact (((((q₀₁.differentiableAt).const_mul (-3)).fun_sub q₁₁.differentiableAt).sub_const
        2).fun_add ((q₀₀.differentiableAt).const_mul (1 / 2))).fun_add
        ((q₀₁.differentiableAt).const_mul (1 / 2))
  have hg_diff : ∀ w ∈ W,
      DifferentiableAt ℝ
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (inverterPowerNumericalDAE (1 / 2) (1 / 2)).g p.1 p.2)
        (w, inverterPolarMap w) := by
    intro w _; rw [differentiableAt_pi]; intro i
    have hcos := DifferentiableAt.comp (w, inverterPolarMap w)
      Real.differentiable_cos.differentiableAt q₁₀.differentiableAt
    have hsin := DifferentiableAt.comp (w, inverterPolarMap w)
      Real.differentiable_sin.differentiableAt q₁₀.differentiableAt
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, inverterPowerNumericalDAE_g, ↓reduceIte]
      exact ((q₀₀.differentiableAt).fun_sub ((q₁₁.differentiableAt).fun_mul hcos)).fun_sub
        ((q₁₁.differentiableAt).fun_mul hsin)
    · simp only [Fin.mk_one, Fin.isValue, inverterPowerNumericalDAE_g, one_ne_zero, ↓reduceIte]
      exact ((q₀₁.differentiableAt).fun_sub ((q₁₁.differentiableAt).fun_mul hsin)).fun_add
        ((q₁₁.differentiableAt).fun_mul hcos)
  have hGz_unit : ∀ w ∈ W, ∀ z ∈ inverterOperatingZ,
      IsUnit ((inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.jacGz 0 w z).det := by
    intro _ _ z hz; rw [inverterPowerNumericalDAE_det_jacGz, isUnit_iff_ne_zero]; linarith [hz.2.1]
  have hAred_cont : ContinuousOn
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.jacFw 0 p.1 p.2 -
          (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.jacFz 0 p.1 p.2 *
            ((inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.jacGz 0 p.1 p.2)⁻¹ *
            (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.jacGw 0 p.1 p.2)
      (W ×ˢ inverterOperatingZ) := by
    refine ContinuousOn.congr (f := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      inverterReducedJM (1 / 2) (1 / 2) (p.2 1) (p.2 0)) ?_ fun p hp ↦
      inverterPowerNumericalDAE_reducedVariationalMatrix (1 / 2) (1 / 2) 0 p.1 p.2
        (by linarith [hp.2.2.1])
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hc0 : ContinuousOn q₁₀ (W ×ˢ inverterOperatingZ) := q₁₀.continuous.continuousOn
    have hc1 : ContinuousOn (fun p ↦ 2 * q₁₁ p) (W ×ˢ inverterOperatingZ) :=
      (continuous_const.mul q₁₁.continuous).continuousOn
    have hne : ∀ p ∈ W ×ˢ inverterOperatingZ, 2 * q₁₁ p ≠ 0 :=
      fun p hp ↦ by change 2 * p.2 1 ≠ 0; linarith [hp.2.2.1]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inverterReducedJM_apply, ↓reduceIte,
        one_ne_zero]
    · exact continuousOn_const.add
        (((Real.continuous_sin.comp_continuousOn hc0).sub
          (Real.continuous_cos.comp_continuousOn hc0)).div hc1 hne)
    · exact (((Real.continuous_sin.comp_continuousOn hc0).add
          (Real.continuous_cos.comp_continuousOn hc0)).neg).div hc1 hne
    · exact continuousOn_const.sub
        (((Real.continuous_sin.comp_continuousOn hc0).add
          (Real.continuous_cos.comp_continuousOn hc0)).div_const 2)
    · exact continuousOn_const.sub
        (((Real.continuous_sin.comp_continuousOn hc0).sub
          (Real.continuous_cos.comp_continuousOn hc0)).div_const 2)
  refine TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le
    (M := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (β := 11 / 10) (K_alg := 39 / 19)
    1 t₀ hW_conv hU_open hWU hψ_diff hψ_mem
    (fun w hw ↦ inverterPolarMap_g_eq_zero (1 / 2) (1 / 2) hw)
    (fun w hw _ hz hg ↦ eq_inverterPolarMap_of_g_eq_zero_of_sub_pos (hW_pos w hw) hz hg)
    hf_diff hg_diff hGz_unit hAred_cont (by simp) (by norm_num)
    (fun w _ z hz ↦ ?_) (fun w _ z hz ↦ ?_)
  · have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (by simp)
    rw [Matrix.one_mul, h1inv, Matrix.mul_one,
      inverterPowerNumericalDAE_reducedVariationalMatrix (1 / 2) (1 / 2) 0 w z
        (by linarith [hz.2.1])]
    exact (lpLogNorm_one_inverterReducedJM_lt (z 1) (z 0) hz.2).le
  · rw [inverterPowerNumericalDAE_inv_jacGz_mul_jacGw (1 / 2) (1 / 2) 0 w z
      (by linarith [hz.2.1]), ← Matrix.toLpCLM_def]
    exact norm_toLpCLM_one_inverterAlgSensitivity_le (z 1) (z 0) hz.2

/-- **Exponential convergence of `inverterPowerNumericalDAE (1 / 2) (1 / 2)`** to
$(P^*, Q^*) = (1, -1)$, $(\theta^*, V^*) = (0, 1)$ on any convex operating region $W$ containing
$(1, -1)$ with $P - Q > 0$ and $\sqrt{(P^2 + Q^2)/2} \in [0.95, 1.05]$ paired with
$Z = [-\pi/2, \pi/2] \times [0.95, 1.05]$ in the $\ell^1$ norm. -/
theorem exp_convergence_inverterPowerNumericalDAE_of_convex (t₀ : ℝ) {W : Set (Fin 2 → ℝ)}
    (hW_conv : Convex ℝ W) (hW_pos : ∀ w ∈ W, 0 < w 0 - w 1)
    (hW_V : ∀ w ∈ W, Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2) ∈ Icc (19 / 20 : ℝ) (21 / 20 : ℝ))
    (heq_mem : (![1, -1] : Fin 2 → ℝ) ∈ W) :
    ∃ c > 0, ∃ α > 0, ∀ w z,
      (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.IsSolution t₀ w z →
      (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ inverterOperatingZ) → ∀ t ≥ t₀,
        ‖WithLp.toLp 1 (Sum.elim (w t - ![1, -1]) (z t - ![0, 1]))‖ ≤
          c * Real.exp (-α * t) *
            ‖WithLp.toLp 1 (Sum.elim (w t₀ - ![1, -1]) (z t₀ - ![0, 1]))‖ := by
  refine TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContractingOn
    (isContractingOn_inverterPowerNumericalDAE_of_convex t₀ hW_conv hW_pos hW_V)
    (isEquilibrium_inverterPowerNumericalDAE rfl) heq_mem ?_
  refine ⟨⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩, ?_⟩
  simp; norm_num

/-- **End-to-end nonlinear local contraction of `inverterPowerNumericalDAE (1 / 2) (1 / 2)`** on
`inverterOperatingW × inverterOperatingZ` in the $\ell^1$ norm. -/
theorem isContractingOn_inverterPowerNumericalDAE (t₀ : ℝ) :
    (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.IsContractingOn
      1 t₀ inverterOperatingW inverterOperatingZ := by
  refine isContractingOn_inverterPowerNumericalDAE_of_convex t₀ ?_ ?_ ?_
  · exact fun _ hx _ hy _ _ ha hb hab ↦
      ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, convex_Icc _ _ hx.2 hy.2 ha hb hab⟩
  · exact fun w hw ↦ by linarith [hw.1.1, hw.2.2]
  · intro w hw
    have hs1 : (19 / 20 : ℝ) ≤ Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 20)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [hw.1.1, hw.2.2]))
    have hs2 : Real.sqrt ((w 0 ^ 2 + w 1 ^ 2) / 2) ≤ 21 / 20 :=
      (Real.sqrt_le_sqrt (by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2])).trans_eq
        (Real.sqrt_sq (by norm_num))
    exact ⟨hs1, hs2⟩

/-- **End-to-end exponential convergence of `inverterPowerNumericalDAE (1 / 2) (1 / 2)`** to
$(P^*, Q^*) = (1, -1)$, $(\theta^*, V^*) = (0, 1)$ on `inverterOperatingW × inverterOperatingZ` in
the $\ell^1$ norm. -/
theorem exp_convergence_inverterPowerNumericalDAE (t₀ : ℝ) :
    ∃ c > 0, ∃ α > 0, ∀ w z,
      (inverterPowerNumericalDAE (1 / 2) (1 / 2)).toTimeVaryingDAE.IsSolution t₀ w z →
      (∀ t ≥ t₀, w t ∈ inverterOperatingW ∧ z t ∈ inverterOperatingZ) → ∀ t ≥ t₀,
        ‖WithLp.toLp 1 (Sum.elim (w t - ![1, -1]) (z t - ![0, 1]))‖ ≤
          c * Real.exp (-α * t) *
            ‖WithLp.toLp 1 (Sum.elim (w t₀ - ![1, -1]) (z t₀ - ![0, 1]))‖ :=
  exp_convergence_inverterPowerNumericalDAE_of_convex t₀
    (fun _ hx _ hy _ _ ha hb hab ↦
      ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, convex_Icc _ _ hx.2 hy.2 ha hb hab⟩)
    (fun w hw ↦ by linarith [hw.1.1, hw.2.2])
    (fun w hw ↦ ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 20)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [hw.1.1, hw.2.2])),
      (Real.sqrt_le_sqrt (by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2])).trans_eq
        (Real.sqrt_sq (by norm_num))⟩)
    ⟨by simp; norm_num, by simp; norm_num⟩

end Papers.arxiv_2312_06180
