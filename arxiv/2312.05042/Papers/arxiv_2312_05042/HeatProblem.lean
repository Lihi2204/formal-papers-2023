module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, "A Robust Septic Hermite Collocation
technique for Dirichlet Boundary Condition Heat Conduction Equation", arXiv:2312.05042 (v1)
(2023-12-08), https://arxiv.org/abs/2312.05042v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Dirichlet Heat Conduction IBVP, Analytical Control Solution, and Discrete Error Norms

Formalization of the one-dimensional Dirichlet heat conduction initial-boundary value problem,
the Section 5 analytical control solution, and the Section 5 discrete $L_2$ and $L_\infty$
grid error norms from Kutluay, Yağmurlu, and Karakaş (`arXiv:2312.05042`).

## Main declarations

- **1D Dirichlet heat conduction IBVP**:
  - `PDE.SepticHermiteCollocation.IsHeatDirichletSolution`,
    `PDE.SepticHermiteCollocation.isHeatDirichletSolution_def`,
    `PDE.SepticHermiteCollocation.isHeatDirichletSolution_iff`,
    `PDE.SepticHermiteCollocation.IsHeatDirichletSolution.zero`,
    `PDE.SepticHermiteCollocation.IsHeatDirichletSolution.add`,
    `PDE.SepticHermiteCollocation.IsHeatDirichletSolution.smul`.
- **Section 5 analytical control problem**:
  - `PDE.SepticHermiteCollocation.controlInitialCond`,
    `PDE.SepticHermiteCollocation.controlInitialCond_def`,
    `PDE.SepticHermiteCollocation.controlInitialCond_apply`,
    `PDE.SepticHermiteCollocation.controlExactSolution`,
    `PDE.SepticHermiteCollocation.controlExactSolution_def`,
    `PDE.SepticHermiteCollocation.controlExactSolution_apply`,
    `PDE.SepticHermiteCollocation.controlExactSolution_zero_time`,
    `PDE.SepticHermiteCollocation.controlExactSolution_zero_space`,
    `PDE.SepticHermiteCollocation.controlExactSolution_one_space`,
    `PDE.SepticHermiteCollocation.isHeatDirichletSolution_controlExactSolution`,
    `PDE.SepticHermiteCollocation.controlExactSolution_pos_of_mem_Ioo`,
    `PDE.SepticHermiteCollocation.tendsto_controlExactSolution_atTop`.
- **Section 5 discrete error norms**:
  - `PDE.SepticHermiteCollocation.discreteL2Error`,
    `PDE.SepticHermiteCollocation.discreteL2Error_def`,
    `PDE.SepticHermiteCollocation.discreteL2Error_self`,
    `PDE.SepticHermiteCollocation.discreteL2Error_comm`,
    `PDE.SepticHermiteCollocation.discreteL2Error_nonneg`,
    `PDE.SepticHermiteCollocation.discreteL2Error_eq_zero_iff`,
    `PDE.SepticHermiteCollocation.discreteLInfError`,
    `PDE.SepticHermiteCollocation.discreteLInfError_def`,
    `PDE.SepticHermiteCollocation.discreteLInfError_self`,
    `PDE.SepticHermiteCollocation.discreteLInfError_comm`,
    `PDE.SepticHermiteCollocation.discreteLInfError_nonneg`,
    `PDE.SepticHermiteCollocation.discreteLInfError_eq_zero_iff`,
    `PDE.SepticHermiteCollocation.abs_sub_le_discreteLInfError`,
    `PDE.SepticHermiteCollocation.discreteLInfError_le_discreteL2Error`,
    `PDE.SepticHermiteCollocation.discreteL2Error_le_discreteLInfError`,
    `PDE.SepticHermiteCollocation.discreteError_benchmark`.

## Source correspondence

All references are to `main.tex`:
- Section 1 (, , , lines 99–112):
  `PDE.SepticHermiteCollocation.IsHeatDirichletSolution` and superposition lemmas
  (`IsHeatDirichletSolution.zero`, `IsHeatDirichletSolution.add`,
  `IsHeatDirichletSolution.smul`).
- Section 5 (`lines 538–548`, control problem on $[0, 1]$ with $f(x) = \sin(\pi x)$):
  `PDE.SepticHermiteCollocation.controlInitialCond`,
  `PDE.SepticHermiteCollocation.controlExactSolution`,
  `PDE.SepticHermiteCollocation.isHeatDirichletSolution_controlExactSolution`,
  `PDE.SepticHermiteCollocation.controlExactSolution_pos_of_mem_Ioo`,
  `PDE.SepticHermiteCollocation.tendsto_controlExactSolution_atTop`.
- Section 5 (`lines 552–556`, discrete $L_2$ and $L_\infty$ error norms):
  `PDE.SepticHermiteCollocation.discreteL2Error`,
  `PDE.SepticHermiteCollocation.discreteLInfError`, norm equivalence bounds, and
  `PDE.SepticHermiteCollocation.discreteError_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace PDE.SepticHermiteCollocation

open scoped Topology

/-! ### 1. 1D Dirichlet Heat Conduction IBVP -/

section HeatIBVP

/-- Classical solution predicate for the 1D homogeneous Dirichlet heat conduction initial-boundary
value problem $u_t = \alpha^2 u_{xx}$ on $[0, L] \times (0, \infty)$ with initial datum
$u(x, 0) = f(x)$ on $[0, L]$ and boundary values $u(0, t) = u(L, t) = 0$ for $t > 0$. -/
def IsHeatDirichletSolution (L α : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ Set.Icc 0 L,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      HasDerivAt (fun τ ↦ u x τ) (α ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) x) t) ∧
    (∀ x ∈ Set.Icc 0 L, u x 0 = f x) ∧
    (∀ t > 0, u 0 t = 0 ∧ u L t = 0)

/-- Definitional expansion of `IsHeatDirichletSolution`. -/
theorem isHeatDirichletSolution_def (L α : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHeatDirichletSolution L α f u =
      ((∀ t > 0, ∀ x ∈ Set.Icc 0 L,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          HasDerivAt (fun τ ↦ u x τ) (α ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) x) t) ∧
        (∀ x ∈ Set.Icc 0 L, u x 0 = f x) ∧
        (∀ t > 0, u 0 t = 0 ∧ u L t = 0)) := rfl

/-- Characterization of `IsHeatDirichletSolution`. -/
@[grind =]
theorem isHeatDirichletSolution_iff (L α : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHeatDirichletSolution L α f u ↔
      (∀ t > 0, ∀ x ∈ Set.Icc 0 L,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          HasDerivAt (fun τ ↦ u x τ) (α ^ 2 * iteratedDeriv 2 (fun y ↦ u y t) x) t) ∧
        (∀ x ∈ Set.Icc 0 L, u x 0 = f x) ∧
        (∀ t > 0, u 0 t = 0 ∧ u L t = 0) := Iff.rfl

/-- The identically zero space-time function solves the homogeneous Dirichlet heat equation with
zero initial datum. -/
theorem IsHeatDirichletSolution.zero (L α : ℝ) :
    IsHeatDirichletSolution L α 0 0 := by
  refine ⟨fun t _ x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hderiv : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 0
  have hiter : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv_const]
  refine ⟨differentiableAt_const 0, ?_, ?_⟩
  · simp [hderiv]
  · simpa [hiter] using hasDerivAt_const t (0 : ℝ)

/-- Superposition under addition for homogeneous Dirichlet heat solutions that are spatially
differentiable on a neighborhood of every point of `[0, L]` (ensuring additivity of the two-sided
spatial derivative at the endpoints `0` and `L`). -/
theorem IsHeatDirichletSolution.add {L α : ℝ} {f₁ f₂ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsHeatDirichletSolution L α f₁ u₁)
    (hu₂ : IsHeatDirichletSolution L α f₂ u₂)
    (hd₁ : ∀ t > 0, ∀ x ∈ Set.Icc 0 L,
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u₁ z t) y)
    (hd₂ : ∀ t > 0, ∀ x ∈ Set.Icc 0 L,
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u₂ z t) y) :
    IsHeatDirichletSolution L α (f₁ + f₂) (u₁ + u₂) := by
  refine ⟨fun t ht x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨h1x, h1xx, h1t⟩ := hu₁.1 t ht x hx
    obtain ⟨h2x, h2xx, h2t⟩ := hu₂.1 t ht x hx
    have hev : deriv (fun y ↦ (u₁ + u₂) y t) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun z ↦ u₁ z t) y + deriv (fun z ↦ u₂ z t) y := by
      filter_upwards [hd₁ t ht x hx, hd₂ t ht x hx] with y hy₁ hy₂
      exact deriv_add hy₁ hy₂
    have hsum_xx : DifferentiableAt ℝ (deriv (fun y ↦ (u₁ + u₂) y t)) x :=
      (hev.differentiableAt_iff).mpr (h1xx.add h2xx)
    have hiter : iteratedDeriv 2 (fun y ↦ (u₁ + u₂) y t) x =
        iteratedDeriv 2 (fun y ↦ u₁ y t) x + iteratedDeriv 2 (fun y ↦ u₂ y t) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_fun_add h1xx h2xx]
    refine ⟨h1x.add h2x, hsum_xx, ?_⟩
    refine (h1t.add h2t).congr_deriv ?_
    rw [hiter]
    ring
  · simp [Pi.add_apply, hu₁.2.1 x hx, hu₂.2.1 x hx]
  · obtain ⟨h10, h1L⟩ := hu₁.2.2 t ht
    obtain ⟨h20, h2L⟩ := hu₂.2.2 t ht
    simp [Pi.add_apply, h10, h1L, h20, h2L]

/-- Scalar-multiplication superposition for homogeneous Dirichlet heat solutions. -/
theorem IsHeatDirichletSolution.smul {L α : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHeatDirichletSolution L α f u) (c : ℝ) :
    IsHeatDirichletSolution L α (c • f) (c • u) := by
  by_cases hc : c = 0
  · subst hc
    simpa using IsHeatDirichletSolution.zero L α
  · have hderiv_smul : ∀ (g : ℝ → ℝ) (y : ℝ),
        deriv (fun z ↦ c * g z) y = c * deriv g y := by
      intro g y
      by_cases hg : DifferentiableAt ℝ g y
      · exact deriv_const_mul c hg
      · have hng : ¬ DifferentiableAt ℝ (fun z ↦ c * g z) y := by
          intro hcg
          apply hg
          have hinv := hcg.const_mul c⁻¹
          have heq : (fun z ↦ c⁻¹ * (c * g z)) = g := by
            ext z
            simp [hc]
          rwa [heq] at hinv
        rw [deriv_zero_of_not_differentiableAt hng, deriv_zero_of_not_differentiableAt hg, mul_zero]
    refine ⟨fun t ht x hx ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hux, huxx, hut⟩ := hu.1 t ht x hx
      have hderiv_fun : deriv (fun y ↦ (c • u) y t) = fun y ↦ c * deriv (fun z ↦ u z t) y :=
        funext fun y ↦ hderiv_smul (fun z ↦ u z t) y
      have hiter : iteratedDeriv 2 (fun y ↦ (c • u) y t) x =
          c * iteratedDeriv 2 (fun y ↦ u y t) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
          hderiv_fun]
        exact hderiv_smul (deriv (fun z ↦ u z t)) x
      refine ⟨hux.const_mul c, ?_, ?_⟩
      · rw [hderiv_fun]
        exact huxx.const_mul c
      · refine (hut.const_mul c).congr_deriv ?_
        rw [hiter]
        ring
    · simp [Pi.smul_apply, smul_eq_mul, hu.2.1 x hx]
    · obtain ⟨hu0, huL⟩ := hu.2.2 t ht
      simp [Pi.smul_apply, smul_eq_mul, hu0, huL]

end HeatIBVP

/-! ### 2. Section 5 Analytical Control Problem -/

section ControlProblem

/-- Initial condition $f(x) = \sin(\pi x)$ for the Section 5 analytical control problem on
$[0, 1]$. -/
def controlInitialCond (x : ℝ) : ℝ := Real.sin (Real.pi * x)

/-- Definitional expansion of `controlInitialCond`. -/
theorem controlInitialCond_def :
    controlInitialCond = fun x ↦ Real.sin (Real.pi * x) := rfl

/-- Pointwise evaluation of `controlInitialCond`. -/
@[simp, grind =]
theorem controlInitialCond_apply (x : ℝ) :
    controlInitialCond x = Real.sin (Real.pi * x) := rfl

/-- Exact analytical solution $u(x, t) = \sin(\pi x) / e^{\alpha^2 \pi^2 t}$ for the Section 5
Dirichlet heat conduction control problem on $[0, 1]$. -/
def controlExactSolution (α x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) / Real.exp (α ^ 2 * Real.pi ^ 2 * t)

/-- Definitional expansion of `controlExactSolution`. -/
theorem controlExactSolution_def (α : ℝ) :
    controlExactSolution α =
      fun x t ↦ Real.sin (Real.pi * x) / Real.exp (α ^ 2 * Real.pi ^ 2 * t) := rfl

/-- Pointwise evaluation of `controlExactSolution`. -/
@[simp, grind =]
theorem controlExactSolution_apply (α x t : ℝ) :
    controlExactSolution α x t =
      Real.sin (Real.pi * x) / Real.exp (α ^ 2 * Real.pi ^ 2 * t) := rfl

/-- At `t = 0`, `controlExactSolution α x 0` equals `controlInitialCond x`. -/
theorem controlExactSolution_zero_time (α x : ℝ) :
    controlExactSolution α x 0 = controlInitialCond x := by
  simp

/-- Left Dirichlet boundary value `controlExactSolution α 0 t = 0`. -/
theorem controlExactSolution_zero_space (α t : ℝ) :
    controlExactSolution α 0 t = 0 := by
  simp

/-- Right Dirichlet boundary value `controlExactSolution α 1 t = 0`. -/
theorem controlExactSolution_one_space (α t : ℝ) :
    controlExactSolution α 1 t = 0 := by
  simp

private lemma hasDerivAt_controlExactSolution_space (α x t : ℝ) :
    HasDerivAt (fun y ↦ controlExactSolution α y t)
      (Real.pi * Real.cos (Real.pi * x) / Real.exp (α ^ 2 * Real.pi ^ 2 * t)) x := by
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * (Real.pi * 1)) x :=
    (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  refine (hsin.div_const (Real.exp (α ^ 2 * Real.pi ^ 2 * t))).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_controlExactSolution_space (α x t : ℝ) :
    HasDerivAt (deriv (fun y ↦ controlExactSolution α y t))
      (-(Real.pi ^ 2 * Real.sin (Real.pi * x)) / Real.exp (α ^ 2 * Real.pi ^ 2 * t)) x := by
  have hderiv : deriv (fun y ↦ controlExactSolution α y t) =
      fun y ↦ Real.pi * Real.cos (Real.pi * y) / Real.exp (α ^ 2 * Real.pi ^ 2 * t) :=
    funext fun y ↦ (hasDerivAt_controlExactSolution_space α y t).deriv
  rw [hderiv]
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * (Real.pi * 1)) x :=
    (Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  refine ((hcos.const_mul Real.pi).div_const (Real.exp (α ^ 2 * Real.pi ^ 2 * t))).congr_deriv ?_
  ring

private lemma hasDerivAt_controlExactSolution_time (α x t : ℝ) :
    HasDerivAt (fun τ ↦ controlExactSolution α x τ)
      (-(α ^ 2 * Real.pi ^ 2 * Real.sin (Real.pi * x)) /
        Real.exp (α ^ 2 * Real.pi ^ 2 * t)) t := by
  have heq : (fun τ ↦ controlExactSolution α x τ) =
      fun τ ↦ Real.sin (Real.pi * x) * Real.exp (-(α ^ 2 * Real.pi ^ 2 * τ)) := by
    ext τ
    rw [controlExactSolution_apply, div_eq_mul_inv, Real.exp_neg]
  rw [heq]
  have harg : HasDerivAt (fun τ : ℝ ↦ -(α ^ 2 * Real.pi ^ 2 * τ))
      (-(α ^ 2 * Real.pi ^ 2 * 1)) t :=
    ((hasDerivAt_id t).const_mul (α ^ 2 * Real.pi ^ 2)).neg
  have hexp := (Real.hasDerivAt_exp (-(α ^ 2 * Real.pi ^ 2 * t))).comp t harg
  refine (hexp.const_mul (Real.sin (Real.pi * x))).congr_deriv ?_
  rw [Real.exp_neg, div_eq_mul_inv]
  ring

/-- The Section 5 analytical control function `controlExactSolution α` is a classical solution of
the 1D Dirichlet heat conduction IBVP on `[0, 1]` with diffusivity `α` and initial datum
`controlInitialCond`. -/
theorem isHeatDirichletSolution_controlExactSolution (α : ℝ) :
    IsHeatDirichletSolution 1 α controlInitialCond (controlExactSolution α) := by
  refine ⟨fun t _ x _ ↦ ?_, fun x _ ↦ controlExactSolution_zero_time α x,
    fun t _ ↦ ⟨controlExactSolution_zero_space α t, controlExactSolution_one_space α t⟩⟩
  have h1 := hasDerivAt_controlExactSolution_space α x t
  have h2 := hasDerivAt_deriv_controlExactSolution_space α x t
  have h3 := hasDerivAt_controlExactSolution_time α x t
  have hiter : iteratedDeriv 2 (fun y ↦ controlExactSolution α y t) x =
      -(Real.pi ^ 2 * Real.sin (Real.pi * x)) / Real.exp (α ^ 2 * Real.pi ^ 2 * t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.deriv
  refine ⟨h1.differentiableAt, h2.differentiableAt, ?_⟩
  refine h3.congr_deriv ?_
  rw [hiter]
  ring

/-- On the open interior `(0, 1)`, `controlExactSolution α x t` is strictly positive for all
`α, t : ℝ`. -/
theorem controlExactSolution_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (α t : ℝ) :
    0 < controlExactSolution α x t := by
  rw [controlExactSolution_apply]
  have hpx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx.1
  have hpx_lt : Real.pi * x < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.pi_pos
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpx_pos hpx_lt) (Real.exp_pos _)

/-- For nonzero diffusivity `α ≠ 0`, the control solution decays to `0` as `t → ∞` at every
spatial point `x : ℝ`. -/
theorem tendsto_controlExactSolution_atTop {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    Filter.Tendsto (fun t ↦ controlExactSolution α x t) Filter.atTop (nhds 0) := by
  have hc : 0 < α ^ 2 * Real.pi ^ 2 := mul_pos (sq_pos_iff.mpr hα) (sq_pos_iff.mpr Real.pi_ne_zero)
  have harg : Filter.Tendsto (fun t : ℝ ↦ α ^ 2 * Real.pi ^ 2 * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (α ^ 2 * Real.pi ^ 2 * t))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp harg
  have hdiv : Filter.Tendsto
      (fun t : ℝ ↦ Real.sin (Real.pi * x) / Real.exp (α ^ 2 * Real.pi ^ 2 * t))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hexp
  simpa only [controlExactSolution_apply] using hdiv

end ControlProblem

/-! ### 3. Section 5 Discrete $L_2$ and $L_\infty$ Error Norms -/

section DiscreteErrorNorms

/-- Discrete $L_2$ grid error norm $\sqrt{h \sum_{i=1}^N |u_i - (u_N)_i|^2}$ between grid vectors
`u` and `uN` with spatial step size `h`. -/
def discreteL2Error {N : ℕ} (h : ℝ) (u uN : Fin N → ℝ) : ℝ :=
  Real.sqrt (h * ∑ i : Fin N, |u i - uN i| ^ 2)

/-- Definitional expansion of `discreteL2Error`. -/
theorem discreteL2Error_def {N : ℕ} (h : ℝ) (u uN : Fin N → ℝ) :
    discreteL2Error h u uN = Real.sqrt (h * ∑ i : Fin N, |u i - uN i| ^ 2) := rfl

/-- Discrete $L_\infty$ grid error norm $\max_{1 \le i \le N} |u_i - (u_N)_i|$ between grid vectors
`u` and `uN` on a nonempty grid (`0 < N`). -/
def discreteLInfError {N : ℕ} (hN : 0 < N) (u uN : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ |u i - uN i|)

/-- Definitional expansion of `discreteLInfError`. -/
theorem discreteLInfError_def {N : ℕ} (hN : 0 < N) (u uN : Fin N → ℝ) :
    discreteLInfError hN u uN =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ |u i - uN i|) := rfl

/-- Reflexivity of `discreteL2Error`. -/
@[simp, grind =]
theorem discreteL2Error_self {N : ℕ} (h : ℝ) (u : Fin N → ℝ) :
    discreteL2Error h u u = 0 := by
  simp [discreteL2Error_def]

/-- Reflexivity of `discreteLInfError`. -/
@[simp, grind =]
theorem discreteLInfError_self {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    discreteLInfError hN u u = 0 := by
  rw [discreteLInfError_def]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ by simp
  · exact le_trans (by simp) (Finset.le_sup' (fun i ↦ |u i - u i|) (Finset.mem_univ ⟨0, hN⟩))

/-- Symmetry of `discreteL2Error`. -/
theorem discreteL2Error_comm {N : ℕ} (h : ℝ) (u uN : Fin N → ℝ) :
    discreteL2Error h u uN = discreteL2Error h uN u := by
  simp only [discreteL2Error_def]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm]

/-- Symmetry of `discreteLInfError`. -/
theorem discreteLInfError_comm {N : ℕ} (hN : 0 < N) (u uN : Fin N → ℝ) :
    discreteLInfError hN u uN = discreteLInfError hN uN u := by
  simp only [discreteLInfError_def]
  congr 1
  ext i
  exact abs_sub_comm (u i) (uN i)

/-- Nonnegativity of `discreteL2Error`. -/
theorem discreteL2Error_nonneg {N : ℕ} (h : ℝ) (u uN : Fin N → ℝ) :
    0 ≤ discreteL2Error h u uN :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `discreteLInfError`. -/
theorem discreteLInfError_nonneg {N : ℕ} (hN : 0 < N) (u uN : Fin N → ℝ) :
    0 ≤ discreteLInfError hN u uN :=
  (abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ |u i - uN i|) (Finset.mem_univ ⟨0, hN⟩))

/-- Every pointwise absolute error `|u i - uN i|` is bounded above by `discreteLInfError`. -/
theorem abs_sub_le_discreteLInfError {N : ℕ} (hN : 0 < N) (u uN : Fin N → ℝ) (i : Fin N) :
    |u i - uN i| ≤ discreteLInfError hN u uN :=
  Finset.le_sup' (fun j ↦ |u j - uN j|) (Finset.mem_univ i)

/-- Definiteness of `discreteL2Error` for positive step size `0 < h`. -/
theorem discreteL2Error_eq_zero_iff {N : ℕ} {h : ℝ} (hh : 0 < h) (u uN : Fin N → ℝ) :
    discreteL2Error h u uN = 0 ↔ u = uN := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by subst heq; exact discreteL2Error_self h u⟩
  rw [discreteL2Error_def] at h0
  have hnonneg : 0 ≤ h * ∑ i : Fin N, |u i - uN i| ^ 2 :=
    mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hprod : h * ∑ i : Fin N, |u i - uN i| ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp h0
  have hsum : ∑ i : Fin N, |u i - uN i| ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hh.ne'
  ext i
  have hi : |u i - uN i| ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hi))

/-- Definiteness of `discreteLInfError`. -/
theorem discreteLInfError_eq_zero_iff {N : ℕ} (hN : 0 < N) (u uN : Fin N → ℝ) :
    discreteLInfError hN u uN = 0 ↔ u = uN := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by subst heq; exact discreteLInfError_self hN u⟩
  ext i
  have hle : |u i - uN i| ≤ 0 := h0 ▸ abs_sub_le_discreteLInfError hN u uN i
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- Lower bound relating the discrete $L_\infty$ and $L_2$ error norms:
$\sqrt{h} \, L_\infty \le L_2$ whenever `0 ≤ h`. -/
theorem discreteLInfError_le_discreteL2Error {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h)
    (u uN : Fin N → ℝ) :
    Real.sqrt h * discreteLInfError hN u uN ≤ discreteL2Error h u uN := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hN⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty)
    (fun i ↦ |u i - uN i|)
  have hterm : h * |u i₀ - uN i₀| ^ 2 ≤ h * ∑ i : Fin N, |u i - uN i| ^ 2 :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i : Fin N ↦ |u i - uN i| ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)) hh
  have hsqrt := Real.sqrt_le_sqrt hterm
  rw [Real.sqrt_mul hh, Real.sqrt_sq (abs_nonneg _)] at hsqrt
  simpa only [discreteLInfError_def, discreteL2Error_def, hi₀] using hsqrt

/-- Upper bound relating the discrete $L_2$ and $L_\infty$ error norms:
$L_2 \le \sqrt{N h} \, L_\infty$ whenever `0 ≤ h`. -/
theorem discreteL2Error_le_discreteLInfError {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h)
    (u uN : Fin N → ℝ) :
    discreteL2Error h u uN ≤ Real.sqrt ((N : ℝ) * h) * discreteLInfError hN u uN := by
  have hsum : ∑ i : Fin N, |u i - uN i| ^ 2 ≤ (N : ℝ) * (discreteLInfError hN u uN) ^ 2 := by
    calc
      ∑ i : Fin N, |u i - uN i| ^ 2
        ≤ ∑ _i : Fin N, (discreteLInfError hN u uN) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_discreteLInfError hN u uN i) 2
      _ = (N : ℝ) * (discreteLInfError hN u uN) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmul : h * ∑ i : Fin N, |u i - uN i| ^ 2 ≤
      ((N : ℝ) * h) * (discreteLInfError hN u uN) ^ 2 := by
    calc
      h * ∑ i : Fin N, |u i - uN i| ^ 2
        ≤ h * ((N : ℝ) * (discreteLInfError hN u uN) ^ 2) := mul_le_mul_of_nonneg_left hsum hh
      _ = ((N : ℝ) * h) * (discreteLInfError hN u uN) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg N) hh),
    Real.sqrt_sq (discreteLInfError_nonneg hN u uN)] at hsqrt
  simpa only [discreteL2Error_def] using hsqrt

/-- Concrete benchmark evaluation of `discreteL2Error` and `discreteLInfError` on a 3-point grid
with step size `h = 1 / 4`, exact vector `![3, 2, 4]`, and numerical vector `![1, 1, 6]`. -/
theorem discreteError_benchmark :
    discreteL2Error (1 / 4) ![3, 2, 4] ![1, 1, 6] = 3 / 2 ∧
      discreteLInfError (Nat.succ_pos 2) ![3, 2, 4] ![1, 1, 6] = 2 := by
  constructor
  · rw [discreteL2Error_def, Fin.sum_univ_three]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [discreteLInfError_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
    · exact le_trans (by norm_num)
        (Finset.le_sup' (fun i : Fin 3 ↦ |(![3, 2, 4] : Fin 3 → ℝ) i - ![1, 1, 6] i|)
          (Finset.mem_univ (0 : Fin 3)))

end DiscreteErrorNorms

end PDE.SepticHermiteCollocation
