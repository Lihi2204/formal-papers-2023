module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Aldirany, Régis Cottereau, Marc
   Laforest, and Serge Prudhomme, "Multi-level Neural Networks for Accurate Solutions of
   Boundary-Value Problems", arXiv:2308.11503, https://arxiv.org/abs/2308.11503. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11503.BoundaryLayerAndHelmholtz

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue

/-!
# 1D and 2D Poisson Benchmark Boundary-Value Problems and Multi-Level Experiments

This module formalizes the exact solutions, source terms, classical $C^2$ uniqueness proofs,
continuous strong PINN loss scaling laws, boundary quotient limits, and feedforward /
Fourier-feature network parameter counts for the one-dimensional and two-dimensional Poisson
benchmark boundary-value problems in Sections 2.3, 3.1, 3.2, 4, 5.1, and 5.4 of Ziad Aldirany,
Régis Cottereau, Marc Laforest, and Serge Prudhomme, *Multi-level Neural Networks for Accurate
Solutions of Boundary-Value Problems* (`arXiv:2308.11503`), under standard Lean axioms.

## Main declarations

- **1D Poisson benchmark BVP (`\eqref{eq:poisson_problem}`, `\eqref{eq:solution_exact}`)**:
  `poisson1DExactSol`, `poisson1DSource`, `contDiff_poisson1DExactSol`,
  `contDiff_poisson1DSource`, `deriv_poisson1DExactSol`, `deriv2_poisson1DExactSol`,
  `poisson1DExactSol_ode`, `poisson1DExactSol_zero`, `poisson1DExactSol_one`,
  `eq_zero_of_poisson1D_eq_zero`, `eq_poisson1DExactSol_of_bvp`, `poisson1DOp`,
  `poisson1DExactSolC2`, `poisson1DOp_exactSol`, `poisson1DOpEuclid`.
- **Examples 1 and 2 (`Section 2.3`, `Section 3.1`, `k = 2`)**:
  `exampleOptimizersParamCount_eq`, `poisson1DOp_smul_inv_exactSol`,
  `strongPinnLoss_poisson1D_scaled`, `strongPinnLoss_poisson1D_scaled_example2`.
- **Example 3 (`Section 3.2`, `k = 10`, boundary quotient limit)**:
  `exampleHFMethodParams`, `exampleHFMethodParams_eq`, `tendsto_poisson1DExactSol_div_zero`,
  `tendsto_poisson1DExactSol_div_one`, `tendsto_poisson1DExactSol_div_zero_ten`,
  `tendsto_poisson1DExactSol_div_one_ten`.
- **Example 4 (`Section 4`, `k = 2`, `L = 3`) and Section 5.1 (`Table 1`, `k = 10`, `L = 3`)**:
  `exampleMultiLevel1Mu`, `exampleMultiLevel1ScaleProds`, `exampleMultiLevel1ScaleProds_eq`,
  `exampleMultiLevel1LevelParams`, `exampleMultiLevel1LevelParams_eq`,
  `exampleMultiLevel1TotalParams_eq`, `poisson1DK10LevelParams`, `poisson1DK10LevelParams_eq`,
  `poisson1DK10TotalParams_eq`.
- **2D Poisson benchmark BVP (`Section 5.4`, `\eqref{eq:poisson_2D}`, `Table 5`)**:
  `poisson2DExactSol`, `poisson2DSource`, `poisson2DExactSol_eq_boxSineMode`,
  `contDiff_poisson2DExactSol`, `poisson2DExactSol_pde`, `poisson2DExactSol_frontier`,
  `setIntegral_sq_poisson2DExactSol`, `setIntegral_sq_poisson2DSource`,
  `eq_unitSquareExactMode_of_bvp`, `eq_poisson2DExactSol_of_bvp`,
  `eq_poisson2DExactSol_of_contDiff_bvp`, `poisson2DLevelParams`, `poisson2DLevelParams_eq`,
  `poisson2DTotalParams_eq`.

## Source correspondence

From `ms.tex`:

- Section 2.3 (`\label{sec:optimizer}`, Example 1 `\label{example:optimizers}`,
  `\eqref{eq:poisson_problem}`, `\eqref{eq:solution_exact}`, lines 221–258):
  `poisson1DExactSol`, `poisson1DSource`, `poisson1DExactSol_ode`, `poisson1DExactSol_zero`,
  `poisson1DExactSol_one`, `eq_zero_of_poisson1D_eq_zero`, `eq_poisson1DExactSol_of_bvp`,
  `poisson1DOp`, `poisson1DOp_exactSol`, `exampleOptimizersParamCount_eq`.
- Section 3.1 (`\label{sec:normalize}`, Example 2 `\label{example:normalization}`, lines 267–308):
  `poisson1DOp_smul_inv_exactSol`, `poisson1DOpEuclid`, `strongPinnLoss_poisson1D_scaled`,
  `strongPinnLoss_poisson1D_scaled_example2`.
- Section 3.2 (`\label{sec:high_freq}`, Example 3 `\label{example:hf}`, lines 371–394):
  `exampleHFMethodParams`, `exampleHFMethodParams_eq`, `tendsto_poisson1DExactSol_div_zero`,
  `tendsto_poisson1DExactSol_div_one`, `tendsto_poisson1DExactSol_div_zero_ten`,
  `tendsto_poisson1DExactSol_div_one_ten`.
- Section 4 (`\label{sec:multi-nets}`, Example 4 `\label{example:multi_level1}`, lines 500–526):
  `exampleMultiLevel1Mu`, `exampleMultiLevel1ScaleProds`, `exampleMultiLevel1ScaleProds_eq`,
  `exampleMultiLevel1LevelParams`, `exampleMultiLevel1LevelParams_eq`,
  `exampleMultiLevel1TotalParams_eq`.
- Section 5.1 (`\label{subsec:poissonk10}`, Table 1 `\label{tbl:example_p10}`, lines 568–605):
  `poisson1DK10LevelParams`, `poisson1DK10LevelParams_eq`, `poisson1DK10TotalParams_eq`.
- Section 5.4 (`\label{subsec:Poisson2D}`, `\eqref{eq:poisson_2D}`, Table 5
  `\label{tbl:example_p15}`, lines 775–835):
  `poisson2DExactSol`, `poisson2DSource`, `poisson2DExactSol_eq_boxSineMode`,
  `contDiff_poisson2DExactSol`, `poisson2DExactSol_pde`, `poisson2DExactSol_frontier`,
  `setIntegral_sq_poisson2DExactSol`, `setIntegral_sq_poisson2DSource`,
  `eq_unitSquareExactMode_of_bvp`, `eq_poisson2DExactSol_of_bvp`,
  `eq_poisson2DExactSol_of_contDiff_bvp`, `poisson2DLevelParams`, `poisson2DLevelParams_eq`,
  `poisson2DTotalParams_eq`.
-/

public section

namespace Papers.arxiv_2308_11503

open Filter Laplacian MeasureTheory Set TopologicalSpace
open scoped Real Topology

private lemma eqOn_Icc_const_of_deriv_eq_zero_Ioo_poisson {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = f 0 := by
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hIoo : Set.EqOn f (fun _ ↦ f (1 / 2)) (Set.Ioo 0 1) := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hf_diff hf_deriv hx hmid
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  have hIcc : Set.EqOn f (fun _ ↦ f (1 / 2)) (Set.Icc 0 1) := by
    rw [← hcl]
    exact hIoo.closure hf_cont continuous_const
  have h0 : f 0 = f (1 / 2) := hIcc ⟨le_rfl, zero_le_one⟩
  exact fun x hx ↦ (hIcc hx).trans h0.symm

private lemma differentiable_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  exact hdf.clm_apply (differentiable_const (1 : ℝ))

/-! ### 1. 1D Poisson Benchmark BVP (`\eqref{eq:poisson_problem}`, `\eqref{eq:solution_exact}`) -/

section Poisson1D

/-- Exact solution `u(x) = exp(sin(k * π * x)) + x^3 - x - 1` (`\eqref{eq:solution_exact}`,
`ms.tex` line 242) to the 1D Poisson BVP `-∂_{xx} u = f` on `(0, 1)` with `u(0) = u(1) = 0`. -/
@[expose]
noncomputable def poisson1DExactSol (k : ℤ) (x : ℝ) : ℝ :=
  Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + x ^ 3 - x - 1

/-- Definitional expansion of `poisson1DExactSol`. -/
lemma poisson1DExactSol_def (k : ℤ) :
    poisson1DExactSol k =
      fun x ↦ Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + x ^ 3 - x - 1 := rfl

/-- Pointwise evaluation of `poisson1DExactSol`. -/
lemma poisson1DExactSol_apply (k : ℤ) (x : ℝ) :
    poisson1DExactSol k x =
      Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + x ^ 3 - x - 1 := rfl

/-- Exact source term `f(x) = -((k * π)^2 * (cos(k * π * x)^2 - sin(k * π * x)) *
exp(sin(k * π * x)) + 6 * x)` corresponding to `poisson1DExactSol k` under `-∂_{xx} u = f`. -/
@[expose]
noncomputable def poisson1DSource (k : ℤ) (x : ℝ) : ℝ :=
  -(((k : ℝ) * Real.pi) ^ 2 *
      (Real.cos ((k : ℝ) * Real.pi * x) ^ 2 - Real.sin ((k : ℝ) * Real.pi * x)) *
      Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 6 * x)

/-- Definitional expansion of `poisson1DSource`. -/
lemma poisson1DSource_def (k : ℤ) :
    poisson1DSource k =
      fun x ↦ -(((k : ℝ) * Real.pi) ^ 2 *
        (Real.cos ((k : ℝ) * Real.pi * x) ^ 2 - Real.sin ((k : ℝ) * Real.pi * x)) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 6 * x) := rfl

/-- Pointwise evaluation of `poisson1DSource`. -/
lemma poisson1DSource_apply (k : ℤ) (x : ℝ) :
    poisson1DSource k x =
      -(((k : ℝ) * Real.pi) ^ 2 *
          (Real.cos ((k : ℝ) * Real.pi * x) ^ 2 - Real.sin ((k : ℝ) * Real.pi * x)) *
          Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 6 * x) := rfl

/-- Smoothness (`C^∞`) of `poisson1DExactSol k` on `ℝ`. -/
theorem contDiff_poisson1DExactSol (k : ℤ) : ContDiff ℝ ⊤ (poisson1DExactSol k) := by
  rw [poisson1DExactSol_def]
  have harg : ContDiff ℝ ⊤ (fun x : ℝ ↦ (k : ℝ) * Real.pi * x) :=
    contDiff_const.mul contDiff_id
  exact (((Real.contDiff_exp.comp (Real.contDiff_sin.comp harg)).add
    (contDiff_id.pow 3)).sub contDiff_id).sub contDiff_const

/-- Smoothness (`C^∞`) of `poisson1DSource k` on `ℝ`. -/
theorem contDiff_poisson1DSource (k : ℤ) : ContDiff ℝ ⊤ (poisson1DSource k) := by
  rw [poisson1DSource_def]
  have harg : ContDiff ℝ ⊤ (fun x : ℝ ↦ (k : ℝ) * Real.pi * x) :=
    contDiff_const.mul contDiff_id
  have hcos2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * x) ^ 2) :=
    (Real.contDiff_cos.comp harg).pow 2
  have hsin : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * x)) :=
    Real.contDiff_sin.comp harg
  have hexp : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (Real.sin ((k : ℝ) * Real.pi * x))) :=
    Real.contDiff_exp.comp hsin
  exact ((contDiff_const.mul (hcos2.sub hsin)).mul hexp |>.add
    (contDiff_const.mul contDiff_id)).neg

/-- First derivative of `poisson1DExactSol k` on `ℝ`. -/
theorem deriv_poisson1DExactSol (k : ℤ) (x : ℝ) :
    deriv (poisson1DExactSol k) x =
      (k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 3 * x ^ 2 - 1 := by
  rw [poisson1DExactSol_def]
  have harg : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id' x).const_mul ((k : ℝ) * Real.pi)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.sin ((k : ℝ) * Real.pi * t)))
      (Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) *
        (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))) x :=
    harg.sin.exp
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have htot : HasDerivAt
      (fun t : ℝ ↦ Real.exp (Real.sin ((k : ℝ) * Real.pi * t)) + t ^ 3 - t - 1)
      ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 3 * x ^ 2 - 1) x := by
    convert ((hexp.add hpow).sub (hasDerivAt_id' x)).sub_const (1 : ℝ) using 1
    ring
  exact htot.deriv

/-- Second derivative of `poisson1DExactSol k` on `ℝ`. -/
theorem deriv2_poisson1DExactSol (k : ℤ) (x : ℝ) :
    deriv (deriv (poisson1DExactSol k)) x =
      ((k : ℝ) * Real.pi) ^ 2 *
        (Real.cos ((k : ℝ) * Real.pi * x) ^ 2 - Real.sin ((k : ℝ) * Real.pi * x)) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 6 * x := by
  have hd1 : deriv (poisson1DExactSol k) =
      fun t ↦ (k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * t)) + 3 * t ^ 2 - 1 :=
    funext (deriv_poisson1DExactSol k)
  rw [hd1]
  have harg : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id' x).const_mul ((k : ℝ) * Real.pi)
  have hcos : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t))
      ((k : ℝ) * Real.pi * (-Real.sin ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))) x :=
    harg.cos.const_mul ((k : ℝ) * Real.pi)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.sin ((k : ℝ) * Real.pi * t)))
      (Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) *
        (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))) x :=
    harg.sin.exp
  have hpow2 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t ^ 2) (3 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
  have htot : HasDerivAt
      (fun t : ℝ ↦ (k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * t)) + 3 * t ^ 2 - 1)
      (((k : ℝ) * Real.pi) ^ 2 *
        (Real.cos ((k : ℝ) * Real.pi * x) ^ 2 - Real.sin ((k : ℝ) * Real.pi * x)) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 6 * x) x := by
    convert ((hcos.mul hexp).add hpow2).sub_const (1 : ℝ) using 1
    ring
  exact htot.deriv

/-- Pointwise 1D Poisson ODE identity `-∂_{xx} u(x) = f(x)` for `poisson1DExactSol k`. -/
theorem poisson1DExactSol_ode (k : ℤ) (x : ℝ) :
    -deriv (deriv (poisson1DExactSol k)) x = poisson1DSource k x := by
  rw [deriv2_poisson1DExactSol, poisson1DSource_apply]

/-- Left homogeneous Dirichlet boundary condition `poisson1DExactSol k 0 = 0`. -/
@[simp]
theorem poisson1DExactSol_zero (k : ℤ) : poisson1DExactSol k 0 = 0 := by
  rw [poisson1DExactSol_apply]
  simp

/-- Right homogeneous Dirichlet boundary condition `poisson1DExactSol k 1 = 0` for all `k : ℤ`. -/
@[simp]
theorem poisson1DExactSol_one (k : ℤ) : poisson1DExactSol k 1 = 0 := by
  rw [poisson1DExactSol_apply, mul_one, Real.sin_int_mul_pi, Real.exp_zero]
  norm_num

/-- Classical `C^2` uniqueness for the homogeneous 1D Poisson problem `-v'' = 0` on `(0, 1)` with
`v(0) = v(1) = 0`, proved via Rolle's theorem (`exists_deriv_eq_zero`). -/
theorem eq_zero_of_poisson1D_eq_zero {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv v) x = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = 0 := by
  have hv_diff : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hdv_diff : Differentiable ℝ (deriv v) := differentiable_deriv_of_contDiff_two hv
  have hdv_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, deriv v x = deriv v 0 :=
    eqOn_Icc_const_of_deriv_eq_zero_Ioo_poisson hdv_diff.continuous
      hdv_diff.differentiableOn fun x hx ↦ neg_eq_zero.mp (hode x hx)
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero (zero_lt_one : (0 : ℝ) < 1)
    hv_diff.continuous.continuousOn (hv0.trans hv1.symm)
  have hdv0 : deriv v 0 = 0 :=
    (hdv_const c ⟨hc_mem.1.le, hc_mem.2.le⟩).symm.trans hc_deriv
  have hv_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = v 0 :=
    eqOn_Icc_const_of_deriv_eq_zero_Ioo_poisson hv_diff.continuous
      hv_diff.differentiableOn fun x hx ↦
        (hdv_const x ⟨hx.1.le, hx.2.le⟩).trans hdv0
  intro x hx
  exact (hv_const x hx).trans hv0

/-- Classical `C^2` uniqueness of `poisson1DExactSol k` for the 1D Poisson BVP
`-u''(x) = poisson1DSource k x` on `(0, 1)` with `u(0) = u(1) = 0`. -/
theorem eq_poisson1DExactSol_of_bvp (k : ℤ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x = poisson1DSource k x)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = poisson1DExactSol k x := by
  let v : ℝ → ℝ := fun x ↦ u x - poisson1DExactSol k x
  have he_cd2 : ContDiff ℝ 2 (poisson1DExactSol k) :=
    (contDiff_poisson1DExactSol k).of_le le_top
  have hv : ContDiff ℝ 2 v := hu.sub he_cd2
  have hu_diff1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have he_diff1 : Differentiable ℝ (poisson1DExactSol k) := he_cd2.differentiable two_ne_zero
  have hu_diff2 : Differentiable ℝ (deriv u) := differentiable_deriv_of_contDiff_two hu
  have he_diff2 : Differentiable ℝ (deriv (poisson1DExactSol k)) :=
    differentiable_deriv_of_contDiff_two he_cd2
  have hv_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv v) x = 0 := by
    intro x hx
    have hd1 : deriv v = deriv u - deriv (poisson1DExactSol k) :=
      funext fun t ↦ deriv_sub (hu_diff1 t) (he_diff1 t)
    have hd2 : deriv (deriv v) x =
        deriv (deriv u) x - deriv (deriv (poisson1DExactSol k)) x := by
      rw [hd1]
      exact deriv_sub (hu_diff2 x) (he_diff2 x)
    rw [hd2]
    have hu_x := hode x hx
    have he_x := poisson1DExactSol_ode k x
    linarith
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hv1 : v 1 = 0 := by simp [v, hu1]
  intro x hx
  exact sub_eq_zero.mp (eq_zero_of_poisson1D_eq_zero hv hv_ode hv0 hv1 x hx)

/-- Linear 1D negative second-derivative differential operator `A u = -u''` on `C2Fun1D`. -/
@[expose]
noncomputable def poisson1DOp : C2Fun1D →ₗ[ℝ] (ℝ → ℝ) where
  toFun u x := -deriv (deriv u.1) x
  map_add' u v := by
    have hu_cd : ContDiff ℝ 2 u.1 := (mem_C2Fun1D_iff u.1).mp u.2
    have hv_cd : ContDiff ℝ 2 v.1 := (mem_C2Fun1D_iff v.1).mp v.2
    have hu1 : Differentiable ℝ u.1 := hu_cd.differentiable two_ne_zero
    have hv1 : Differentiable ℝ v.1 := hv_cd.differentiable two_ne_zero
    have hu2 : Differentiable ℝ (deriv u.1) := differentiable_deriv_of_contDiff_two hu_cd
    have hv2 : Differentiable ℝ (deriv v.1) := differentiable_deriv_of_contDiff_two hv_cd
    ext x
    have hd1 : deriv (u.1 + v.1) = deriv u.1 + deriv v.1 :=
      funext fun t ↦ deriv_add (hu1 t) (hv1 t)
    change -deriv (deriv (u.1 + v.1)) x = -deriv (deriv u.1) x + -deriv (deriv v.1) x
    rw [hd1, deriv_add (hu2 x) (hv2 x)]
    ring
  map_smul' c u := by
    have hu_cd : ContDiff ℝ 2 u.1 := (mem_C2Fun1D_iff u.1).mp u.2
    have hu1 : Differentiable ℝ u.1 := hu_cd.differentiable two_ne_zero
    have hu2 : Differentiable ℝ (deriv u.1) := differentiable_deriv_of_contDiff_two hu_cd
    ext x
    have hd1 : deriv (c • u.1) = fun t ↦ c * deriv u.1 t :=
      funext fun t ↦ deriv_const_smul c (hu1 t)
    change -deriv (deriv (c • u.1)) x = c * -deriv (deriv u.1) x
    rw [hd1, deriv_const_mul c (hu2 x)]
    ring

/-- Definitional expansion of `poisson1DOp`. -/
lemma poisson1DOp_def (u : C2Fun1D) : poisson1DOp u = fun x ↦ -deriv (deriv u.1) x := rfl

/-- Pointwise evaluation of `poisson1DOp`. -/
@[simp]
lemma poisson1DOp_apply (u : C2Fun1D) (x : ℝ) : poisson1DOp u x = -deriv (deriv u.1) x := rfl

/-- `poisson1DExactSol k` viewed as an element of `C2Fun1D`. -/
@[expose]
noncomputable def poisson1DExactSolC2 (k : ℤ) : C2Fun1D :=
  ⟨poisson1DExactSol k,
    (mem_C2Fun1D_iff _).mpr ((contDiff_poisson1DExactSol k).of_le le_top)⟩

/-- Definitional expansion of `poisson1DExactSolC2`. -/
lemma poisson1DExactSolC2_def (k : ℤ) :
    poisson1DExactSolC2 k =
      ⟨poisson1DExactSol k,
        (mem_C2Fun1D_iff _).mpr ((contDiff_poisson1DExactSol k).of_le le_top)⟩ := rfl

/-- Pointwise evaluation of `poisson1DExactSolC2`. -/
@[simp]
lemma poisson1DExactSolC2_apply (k : ℤ) (x : ℝ) :
    (poisson1DExactSolC2 k).1 x = poisson1DExactSol k x := rfl

/-- Operator equation `poisson1DOp ⟨poisson1DExactSol k, ...⟩ = poisson1DSource k`. -/
theorem poisson1DOp_exactSol (k : ℤ) :
    poisson1DOp ⟨poisson1DExactSol k,
      (mem_C2Fun1D_iff _).mpr ((contDiff_poisson1DExactSol k).of_le le_top)⟩ =
      poisson1DSource k := by
  ext x
  exact poisson1DExactSol_ode k x

/-- Homogeneous Dirichlet boundary condition for `poisson1DExactSolC2 k`. -/
@[simp]
theorem dirichlet1DBoundary_poisson1DExactSolC2 (k : ℤ) :
    dirichlet1DBoundary (poisson1DExactSolC2 k) = (0, 0) :=
  Prod.ext (poisson1DExactSol_zero k) (poisson1DExactSol_one k)

end Poisson1D

/-! ### 2. Examples 1 and 2: Optimizer Benchmark and Source Normalization (`k = 2`) -/

section OptimizerAndNormalization

/-- Parameter count `61` for the single-hidden-layer network (`N_0 = 1`, `N_1 = 20`, `N_2 = 1`)
in Example 1 (`\label{example:optimizers}`, `ms.tex` line 246). -/
theorem exampleOptimizersParamCount_eq :
    hiddenWidthsParamCount 1 [20] 1 = 61 := by
  decide

/-- Scaled 1D Poisson solution (`Example 2`, `\label{example:normalization}`, `ms.tex`
lines 275–277): for any `μ ≠ 0`, `μ⁻¹ • poisson1DExactSol k` solves `-∂_{xx} u =
μ⁻¹ • poisson1DSource k` with homogeneous Dirichlet boundary conditions on `(0, 1)`. -/
theorem poisson1DOp_smul_inv_exactSol (k : ℤ) {μ : ℝ} (_hμ : μ ≠ 0) :
    poisson1DOp (μ⁻¹ • poisson1DExactSolC2 k) = μ⁻¹ • poisson1DSource k ∧
      dirichlet1DBoundary (μ⁻¹ • poisson1DExactSolC2 k) = (0, 0) := by
  refine ⟨?_, ?_⟩
  · rw [map_smul]
    exact congrArg (μ⁻¹ • ·) (poisson1DOp_exactSol k)
  · rw [map_smul, dirichlet1DBoundary_poisson1DExactSolC2]
    simp

/-- Euclidean-space 1D negative second-derivative operator on `EuclideanSpace ℝ (Fin 1)` for
evaluating `strongPinnLoss` over `(0, 1)`. -/
@[expose]
noncomputable def poisson1DOpEuclid : C2Fun1D →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) → ℝ) where
  toFun u x := poisson1DOp u (x 0)
  map_add' u v := by
    ext x
    change poisson1DOp (u + v) (x 0) = poisson1DOp u (x 0) + poisson1DOp v (x 0)
    rw [map_add]
    rfl
  map_smul' c u := by
    ext x
    change poisson1DOp (c • u) (x 0) = c • poisson1DOp u (x 0)
    rw [map_smul]
    rfl

/-- Definitional expansion of `poisson1DOpEuclid`. -/
lemma poisson1DOpEuclid_def (u : C2Fun1D) :
    poisson1DOpEuclid u = fun x : EuclideanSpace ℝ (Fin 1) ↦ poisson1DOp u (x 0) := rfl

/-- Pointwise evaluation of `poisson1DOpEuclid`. -/
@[simp]
lemma poisson1DOpEuclid_apply (u : C2Fun1D) (x : EuclideanSpace ℝ (Fin 1)) :
    poisson1DOpEuclid u x = poisson1DOp u (x 0) := rfl

/-- Continuous strong PINN loss scaling identity (`Example 2`, `ms.tex` line 302): scaling both
the source term `f` and candidate solution `uTilde` by `μ⁻¹` scales the continuous $L^2(0, 1)$
strong PINN loss by `(μ⁻¹)^2`. -/
theorem strongPinnLoss_poisson1D_scaled (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) (uTilde : C2Fun1D) :
    strongPinnLoss (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))
        (pinnResidual poisson1DOpEuclid (μ⁻¹ • f) (μ⁻¹ • uTilde)) =
      μ⁻¹ ^ 2 *
        strongPinnLoss (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))
          (pinnResidual poisson1DOpEuclid f uTilde) := by
  rw [pinnResidual_smul, strongPinnLoss_smul]

/-- Specialization of `strongPinnLoss_poisson1D_scaled` to the three scaling magnitudes
`μ ∈ {10⁻³, 1, 10³}` studied in Example 2 (`ms.tex` line 278) for `k = 2`. -/
theorem strongPinnLoss_poisson1D_scaled_example2 (uTilde : C2Fun1D) {μ : ℝ}
    (hμ : μ ∈ ({(10 : ℝ) ^ (-3 : ℤ), 1, (10 : ℝ) ^ (3 : ℤ)} : Set ℝ)) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ poisson1DSource 2 (x 0)
    strongPinnLoss (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))
        (pinnResidual poisson1DOpEuclid (μ⁻¹ • f) (μ⁻¹ • uTilde)) =
      μ⁻¹ ^ 2 *
        strongPinnLoss (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))
          (pinnResidual poisson1DOpEuclid f uTilde) := by
  intro f
  rcases hμ with rfl | rfl | rfl <;> exact strongPinnLoss_poisson1D_scaled _ f uTilde

end OptimizerAndNormalization

/-! ### 3. Example 3: High-Frequency 1D Poisson (`k = 10`) and Boundary Quotient Limit -/

section HighFrequency1D

/-- Parameter counts `[31, 101, 134]` for Methods 1, 2, and 3 in Example 3 (`\label{example:hf}`,
`ms.tex` lines 366–375, `d = 1`, `N_1 = 10`, `M = 4`):
- Method 1 (`N_0 = 1`, `[10]`, `N_{out} = 1`): `31`;
- Method 2 (`N_0 = 8`, `[10]`, `N_{out} = 1`): `101`;
- Method 3 (`N_0 = 8`, `[10]`, `N_{out} = 4`): `134`. -/
@[expose]
def exampleHFMethodParams : List ℕ :=
  [hiddenWidthsParamCount 1 [10] 1,
   hiddenWidthsParamCount (2 * 4 * 1) [10] 1,
   hiddenWidthsParamCount (2 * 4 * 1) [10] 4]

/-- Definitional expansion of `exampleHFMethodParams`. -/
lemma exampleHFMethodParams_def :
    exampleHFMethodParams =
      [hiddenWidthsParamCount 1 [10] 1,
       hiddenWidthsParamCount (2 * 4 * 1) [10] 1,
       hiddenWidthsParamCount (2 * 4 * 1) [10] 4] := rfl

/-- Verification of the parameter counts `[31, 101, 134]` for Methods 1, 2, and 3 in
Example 3. -/
theorem exampleHFMethodParams_eq :
    exampleHFMethodParams = [31, 101, 134] := by
  decide

private lemma hasDerivAt_poisson1DExactSol (k : ℤ) (x : ℝ) :
    HasDerivAt (poisson1DExactSol k)
      ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x) *
        Real.exp (Real.sin ((k : ℝ) * Real.pi * x)) + 3 * x ^ 2 - 1) x := by
  rw [← deriv_poisson1DExactSol k x]
  exact (((contDiff_poisson1DExactSol k).of_le le_top).differentiable two_ne_zero x).hasDerivAt

/-- Boundary quotient limit at `x = 0` (`ms.tex` lines 391–393): for every `k : ℤ`,
`lim_{x → 0} u(x) / (x (1 - x)) = k π - 1`. -/
theorem tendsto_poisson1DExactSol_div_zero (k : ℤ) :
    Filter.Tendsto (fun x : ℝ ↦ poisson1DExactSol k x / (x * (1 - x)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((k : ℝ) * Real.pi - 1)) := by
  have hd0 : HasDerivAt (poisson1DExactSol k) ((k : ℝ) * Real.pi - 1) 0 := by
    simpa using hasDerivAt_poisson1DExactSol k 0
  have hslope : Filter.Tendsto
      (fun x : ℝ ↦ x⁻¹ • (poisson1DExactSol k x - poisson1DExactSol k 0))
      (nhdsWithin 0 {0}ᶜ) (nhds ((k : ℝ) * Real.pi - 1)) := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hd0
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 - x)⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 - (0 : ℝ))⁻¹)) :=
    ((continuous_const.sub continuous_id).continuousAt.inv₀ (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hmul := hslope.mul hinv
  rw [sub_zero, inv_one, mul_one] at hmul
  refine hmul.congr fun x ↦ ?_
  rw [poisson1DExactSol_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Boundary quotient limit at `x = 1`: for every `k : ℤ`,
`lim_{x → 1} u(x) / (x (1 - x)) = -((-1)^k k π + 2)`. -/
theorem tendsto_poisson1DExactSol_div_one (k : ℤ) :
    Filter.Tendsto (fun x : ℝ ↦ poisson1DExactSol k x / (x * (1 - x)))
      (nhdsWithin 1 {1}ᶜ) (nhds (-((-1 : ℝ) ^ k * (k : ℝ) * Real.pi + 2))) := by
  have hd1 : HasDerivAt (poisson1DExactSol k)
      ((-1 : ℝ) ^ k * (k : ℝ) * Real.pi + 2) 1 := by
    have h := hasDerivAt_poisson1DExactSol k 1
    rw [mul_one, Real.cos_int_mul_pi, Real.sin_int_mul_pi, Real.exp_zero] at h
    convert h using 1
    ring
  have hslope : Filter.Tendsto
      (fun x : ℝ ↦ (x - 1)⁻¹ • (poisson1DExactSol k x - poisson1DExactSol k 1))
      (nhdsWithin 1 {1}ᶜ) (nhds ((-1 : ℝ) ^ k * (k : ℝ) * Real.pi + 2)) :=
    hasDerivAt_iff_tendsto_slope.mp hd1
  have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹)
      (nhdsWithin 1 {1}ᶜ) (nhds ((1 : ℝ)⁻¹)) :=
    (continuous_id.continuousAt.inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := (hslope.mul hinv).neg
  rw [inv_one, mul_one] at hmul
  refine hmul.congr fun x ↦ ?_
  rw [poisson1DExactSol_one, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  have hinv_neg : -((x - 1)⁻¹) = (1 - x)⁻¹ := by
    rw [← inv_neg]
    congr 1
    ring
  calc -((x - 1)⁻¹ * poisson1DExactSol k x * x⁻¹)
      = poisson1DExactSol k x * x⁻¹ * (-((x - 1)⁻¹)) := by ring
    _ = poisson1DExactSol k x * x⁻¹ * (1 - x)⁻¹ := by rw [hinv_neg]
    _ = poisson1DExactSol k x * ((1 - x)⁻¹ * x⁻¹) := by ring

/-- Specialization of `tendsto_poisson1DExactSol_div_zero` to `k = 10` (`ms.tex` line 393),
yielding boundary quotient limit `10 * π - 1` as `x → 0`. -/
theorem tendsto_poisson1DExactSol_div_zero_ten :
    Filter.Tendsto (fun x : ℝ ↦ poisson1DExactSol 10 x / (x * (1 - x)))
      (nhdsWithin 0 {0}ᶜ) (nhds (10 * Real.pi - 1)) := by
  simpa using tendsto_poisson1DExactSol_div_zero 10

/-- Specialization of `tendsto_poisson1DExactSol_div_one` to `k = 10`, yielding boundary
quotient limit `-(10 * π + 2)` as `x → 1`. -/
theorem tendsto_poisson1DExactSol_div_one_ten :
    Filter.Tendsto (fun x : ℝ ↦ poisson1DExactSol 10 x / (x * (1 - x)))
      (nhdsWithin 1 {1}ᶜ) (nhds (-(10 * Real.pi + 2))) := by
  convert tendsto_poisson1DExactSol_div_one 10 using 2
  norm_num

end HighFrequency1D

/-! ### 4. Example 4 (`k = 2`, `L = 3`) and Section 5.1 (`Table 1`, `k = 10`, `L = 3`) -/

section MultiLevelPoisson1D

/-- Scaling factor schedule `μ_i = {1, 10^3, 10^3, 10^2}` (`i = 0, ..., 3`) from Example 4
(`\label{example:multi_level1}`, `ms.tex` line 502). -/
@[expose]
def exampleMultiLevel1Mu : ℕ → ℝ
  | 0 => 1
  | 1 => 10 ^ 3
  | 2 => 10 ^ 3
  | 3 => 10 ^ 2
  | _ => 1

/-- Definitional expansion of `exampleMultiLevel1Mu`. -/
lemma exampleMultiLevel1Mu_def (i : ℕ) :
    exampleMultiLevel1Mu i =
      match i with
      | 0 => 1
      | 1 => 10 ^ 3
      | 2 => 10 ^ 3
      | 3 => 10 ^ 2
      | _ => 1 := by
  cases i <;> rfl

/-- Level-0 scaling factor `exampleMultiLevel1Mu 0 = 1`. -/
@[simp]
lemma exampleMultiLevel1Mu_zero : exampleMultiLevel1Mu 0 = 1 := rfl

/-- Level-1 scaling factor `exampleMultiLevel1Mu 1 = 10^3`. -/
@[simp]
lemma exampleMultiLevel1Mu_one : exampleMultiLevel1Mu 1 = 10 ^ 3 := rfl

/-- Level-2 scaling factor `exampleMultiLevel1Mu 2 = 10^3`. -/
@[simp]
lemma exampleMultiLevel1Mu_two : exampleMultiLevel1Mu 2 = 10 ^ 3 := rfl

/-- Level-3 scaling factor `exampleMultiLevel1Mu 3 = 10^2`. -/
@[simp]
lemma exampleMultiLevel1Mu_three : exampleMultiLevel1Mu 3 = 10 ^ 2 := rfl

/-- Cumulative scaling products `∏_{j=0}^i μ_j` (`i = 0, 1, 2, 3`) for Example 4. -/
@[expose]
def exampleMultiLevel1ScaleProds : List ℝ :=
  [scaleProd exampleMultiLevel1Mu 0,
   scaleProd exampleMultiLevel1Mu 1,
   scaleProd exampleMultiLevel1Mu 2,
   scaleProd exampleMultiLevel1Mu 3]

/-- Definitional expansion of `exampleMultiLevel1ScaleProds`. -/
lemma exampleMultiLevel1ScaleProds_def :
    exampleMultiLevel1ScaleProds =
      [scaleProd exampleMultiLevel1Mu 0,
       scaleProd exampleMultiLevel1Mu 1,
       scaleProd exampleMultiLevel1Mu 2,
       scaleProd exampleMultiLevel1Mu 3] := rfl

/-- Verification of the cumulative scaling products `[1, 10^3, 10^6, 10^8]` in Example 4. -/
theorem exampleMultiLevel1ScaleProds_eq :
    exampleMultiLevel1ScaleProds = [1, 10 ^ 3, 10 ^ 6, 10 ^ 8] := by
  simp only [exampleMultiLevel1ScaleProds_def, scaleProd_zero, scaleProd_succ,
    exampleMultiLevel1Mu_zero]
  norm_num

/-- Per-level scalar parameter counts `[41, 203, 645, 81]` for the four sine-Fourier networks
in Example 4 (`d = 1`, `n = 1`, `N_1 = [10, 20, 40, 20]`, `M = [1, 3, 5, 1]`). -/
@[expose]
def exampleMultiLevel1LevelParams : List ℕ :=
  [hiddenWidthsParamCount (2 * 1 * 1) [10] 1,
   hiddenWidthsParamCount (2 * 3 * 1) [20] 3,
   hiddenWidthsParamCount (2 * 5 * 1) [40] 5,
   hiddenWidthsParamCount (2 * 1 * 1) [20] 1]

/-- Definitional expansion of `exampleMultiLevel1LevelParams`. -/
lemma exampleMultiLevel1LevelParams_def :
    exampleMultiLevel1LevelParams =
      [hiddenWidthsParamCount (2 * 1 * 1) [10] 1,
       hiddenWidthsParamCount (2 * 3 * 1) [20] 3,
       hiddenWidthsParamCount (2 * 5 * 1) [40] 5,
       hiddenWidthsParamCount (2 * 1 * 1) [20] 1] := rfl

/-- Verification of the per-level parameter counts `[41, 203, 645, 81]` in Example 4. -/
theorem exampleMultiLevel1LevelParams_eq :
    exampleMultiLevel1LevelParams = [41, 203, 645, 81] := by
  decide

/-- Total parameter count `970` across the four levels in Example 4. -/
theorem exampleMultiLevel1TotalParams_eq :
    exampleMultiLevel1LevelParams.sum = 970 := by
  decide

/-- Per-level scalar parameter counts `[134, 386, 1008, 282]` for the four sine-Fourier
networks in Table 1 (`Section 5.1`, `\label{tbl:example_p10}`, `k = 10`, `d = 1`, `n = 1`,
`N_1 = [10, 20, 40, 40]`, `M = [4, 6, 8, 2]`). -/
@[expose]
def poisson1DK10LevelParams : List ℕ :=
  [hiddenWidthsParamCount (2 * 4 * 1) [10] 4,
   hiddenWidthsParamCount (2 * 6 * 1) [20] 6,
   hiddenWidthsParamCount (2 * 8 * 1) [40] 8,
   hiddenWidthsParamCount (2 * 2 * 1) [40] 2]

/-- Definitional expansion of `poisson1DK10LevelParams`. -/
lemma poisson1DK10LevelParams_def :
    poisson1DK10LevelParams =
      [hiddenWidthsParamCount (2 * 4 * 1) [10] 4,
       hiddenWidthsParamCount (2 * 6 * 1) [20] 6,
       hiddenWidthsParamCount (2 * 8 * 1) [40] 8,
       hiddenWidthsParamCount (2 * 2 * 1) [40] 2] := rfl

/-- Verification of the per-level parameter counts `[134, 386, 1008, 282]` in Table 1. -/
theorem poisson1DK10LevelParams_eq :
    poisson1DK10LevelParams = [134, 386, 1008, 282] := by
  decide

/-- Total parameter count `1810` across the four levels in Table 1 (`Section 5.1`). -/
theorem poisson1DK10TotalParams_eq :
    poisson1DK10LevelParams.sum = 1810 := by
  decide

end MultiLevelPoisson1D

/-! ### 5. 2D Poisson Benchmark BVP (`Section 5.4`, `\eqref{eq:poisson_2D}`, `Table 5`) -/

section Poisson2D

/-- Exact solution `u(x_0, x_1) = sin(π x_0) sin(π x_1)` (`Section 5.4`, `ms.tex` line 788) to
the 2D Poisson BVP `-Δ u = f` on `(0, 1)^2` with homogeneous Dirichlet boundary conditions. -/
@[expose]
noncomputable def poisson2DExactSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional expansion of `poisson2DExactSol`. -/
lemma poisson2DExactSol_def :
    poisson2DExactSol =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) :=
  rfl

/-- Pointwise evaluation of `poisson2DExactSol`. -/
lemma poisson2DExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DExactSol x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Exact source term `f(x_0, x_1) = 2 π^2 sin(π x_0) sin(π x_1)` corresponding to
`poisson2DExactSol` under `-Δ u = f`. -/
@[expose]
noncomputable def poisson2DSource (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional expansion of `poisson2DSource`. -/
lemma poisson2DSource_def :
    poisson2DSource =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Pointwise evaluation of `poisson2DSource`. -/
lemma poisson2DSource_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poisson2DSource x = 2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) :=
  rfl

/-- Pointwise identification of `poisson2DExactSol` with the fundamental product sine mode on
`TauCeti.PDE.unitSquareDomain`. -/
theorem poisson2DExactSol_eq_boxSineMode :
    poisson2DExactSol =
      TauCeti.PDE.boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext x
  rw [poisson2DExactSol_apply, TauCeti.PDE.boxSineMode_apply, Fin.prod_univ_two]
  simp only [Nat.cast_one, one_mul, sub_zero, div_one]

/-- Smoothness (`C^∞`) of `poisson2DExactSol` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_poisson2DExactSol : ContDiff ℝ ⊤ poisson2DExactSol := by
  rw [poisson2DExactSol_eq_boxSineMode]
  exact TauCeti.PDE.contDiff_boxSineMode _ _ _

/-- Pointwise 2D Poisson PDE identity `-Δ poisson2DExactSol x = poisson2DSource x`. -/
theorem poisson2DExactSol_pde (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ poisson2DExactSol x = poisson2DSource x := by
  rw [poisson2DExactSol_eq_boxSineMode, TauCeti.PDE.laplacian_boxSineMode, Fin.sum_univ_two]
  simp only [Nat.cast_one, one_mul, sub_zero, div_one, TauCeti.PDE.boxSineMode_apply,
    Fin.prod_univ_two]
  rw [poisson2DSource_apply]
  ring

/-- Homogeneous Dirichlet boundary condition `poisson2DExactSol x = 0` on
`frontier unitSquareDomain`. -/
theorem poisson2DExactSol_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    poisson2DExactSol x = 0 := by
  rw [poisson2DExactSol_eq_boxSineMode]
  exact TauCeti.PDE.boxSineMode_eq_zero_on_frontier (fun _ ↦ zero_lt_one) (fun _ ↦ 1)
    (by rw [← TauCeti.PDE.unitSquareDomain_def]; exact hx)

/-- Exact $L^2((0, 1)^2)$ squared norm `∫_{(0, 1)^2} u(x)^2 dx = 1 / 4` for
`poisson2DExactSol`. -/
theorem setIntegral_sq_poisson2DExactSol :
    ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      (poisson2DExactSol x) ^ 2 = 1 / 4 := by
  rw [poisson2DExactSol_eq_boxSineMode, TauCeti.PDE.unitSquareDomain_def,
    TauCeti.PDE.setIntegral_sq_boxSineMode (fun _ ↦ zero_lt_one) (fun _ ↦ one_pos),
    Fin.prod_univ_two]
  norm_num

/-- Exact $L^2((0, 1)^2)$ squared norm `∫_{(0, 1)^2} f(x)^2 dx = π^4` for
`poisson2DSource`. -/
theorem setIntegral_sq_poisson2DSource :
    ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      (poisson2DSource x) ^ 2 = Real.pi ^ 4 := by
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 2),
      (poisson2DSource x) ^ 2 = (2 * Real.pi ^ 2) ^ 2 * (poisson2DExactSol x) ^ 2 := fun x ↦ by
    rw [poisson2DSource_apply, poisson2DExactSol_apply]
    ring
  simp_rw [hsq, integral_const_mul, setIntegral_sq_poisson2DExactSol]
  ring

/-- Identification of `unitSquareExactMode` with the `unitSquareC2` embedding of
`poisson2DExactSol`. -/
theorem unitSquareExactMode_eq_ofContDiff :
    unitSquareExactMode =
      unitSquareC2OfContDiff poisson2DExactSol (contDiff_poisson2DExactSol.of_le le_top) := by
  ext x
  change TauCeti.PDE.boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) x =
    poisson2DExactSol x
  rw [poisson2DExactSol_eq_boxSineMode]

/-- Pointwise operator identity `unitSquareNegLaplacian unitSquareExactMode x = poisson2DSource x`
on `TauCeti.PDE.unitSquareDomain`. -/
theorem unitSquareNegLaplacian_exactMode_apply (x : TauCeti.PDE.unitSquareDomain) :
    unitSquareNegLaplacian unitSquareExactMode x = poisson2DSource x := by
  rw [unitSquareExactMode_eq_ofContDiff, unitSquareNegLaplacian_ofContDiff_apply,
    poisson2DExactSol_pde]

/-- Homogeneous Dirichlet boundary condition `unitSquareBoundaryEval unitSquareExactMode = 0`. -/
theorem unitSquareBoundaryEval_exactMode :
    unitSquareBoundaryEval unitSquareExactMode = 0 := by
  ext x
  rw [unitSquareExactMode_eq_ofContDiff, unitSquareBoundaryEval_apply,
    unitSquareC2OfContDiff_apply]
  exact poisson2DExactSol_frontier x.2

/-- Uniqueness of `unitSquareExactMode` in `unitSquareC2` for the 2D Poisson BVP (`Section 5.4`),
proved via `eq_zero_of_unitSquareNegLaplacian_eq_zero`. -/
theorem eq_unitSquareExactMode_of_bvp {u : unitSquareC2}
    (hpde : ∀ x : TauCeti.PDE.unitSquareDomain,
      unitSquareNegLaplacian u x = poisson2DSource x)
    (hbc : unitSquareBoundaryEval u = 0) :
    u = unitSquareExactMode := by
  have hA : unitSquareNegLaplacian (u - unitSquareExactMode) = 0 := by
    ext x
    rw [map_sub]
    change unitSquareNegLaplacian u x - unitSquareNegLaplacian unitSquareExactMode x = 0
    rw [hpde x, unitSquareNegLaplacian_exactMode_apply, sub_self]
  have hB : unitSquareBoundaryEval (u - unitSquareExactMode) = 0 := by
    rw [map_sub, hbc, unitSquareBoundaryEval_exactMode, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_unitSquareNegLaplacian_eq_zero _ hA hB)

/-- Classical `C^2` uniqueness on `unitSquareClosure` for elements of `unitSquareC2` solving the
2D Poisson BVP (`\eqref{eq:poisson_2D}`, `Section 5.4`). -/
theorem eq_poisson2DExactSol_of_bvp {u : unitSquareC2}
    (hpde : ∀ x : TauCeti.PDE.unitSquareDomain,
      unitSquareNegLaplacian u x = poisson2DSource x)
    (hbc : unitSquareBoundaryEval u = 0) (x : unitSquareClosure) :
    u.1 x = poisson2DExactSol x := by
  rw [eq_unitSquareExactMode_of_bvp hpde hbc, unitSquareExactMode_eq_ofContDiff,
    unitSquareC2OfContDiff_apply]

/-- Classical `C^2` uniqueness on `unitSquareClosure` for global `ContDiff ℝ 2` solutions of the
2D Poisson BVP (`\eqref{eq:poisson_2D}`, `Section 5.4`). -/
theorem eq_poisson2DExactSol_of_contDiff_bvp {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ 2 F)
    (hpde : ∀ x ∈ (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      -Δ F x = poisson2DSource x)
    (hbc : ∀ x ∈ frontier (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      F x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareClosure) :
    F x = poisson2DExactSol x := by
  let u : unitSquareC2 := unitSquareC2OfContDiff F hF
  have hu_pde : ∀ y : TauCeti.PDE.unitSquareDomain,
      unitSquareNegLaplacian u y = poisson2DSource y := fun y ↦ by
    rw [unitSquareNegLaplacian_ofContDiff_apply]
    exact hpde y.1 y.2
  have hu_bc : unitSquareBoundaryEval u = 0 := by
    ext y
    exact hbc y.1 y.2
  exact eq_poisson2DExactSol_of_bvp hu_pde hu_bc ⟨x, hx⟩

/-- Per-level scalar parameter counts `[171, 743, 2685, 241]` for the four sine-Fourier
networks in Table 5 (`Section 5.4`, `\label{tbl:example_p15}`, `d = 2`,
`hidden = [[10, 10], [20, 20], [40, 40], [40]]`, `M = [1, 3, 5, 1]`). -/
@[expose]
def poisson2DLevelParams : List ℕ :=
  [hiddenWidthsParamCount (2 * 1 * 2) [10, 10] 1,
   hiddenWidthsParamCount (2 * 3 * 2) [20, 20] 3,
   hiddenWidthsParamCount (2 * 5 * 2) [40, 40] 5,
   hiddenWidthsParamCount (2 * 1 * 2) [40] 1]

/-- Definitional expansion of `poisson2DLevelParams`. -/
lemma poisson2DLevelParams_def :
    poisson2DLevelParams =
      [hiddenWidthsParamCount (2 * 1 * 2) [10, 10] 1,
       hiddenWidthsParamCount (2 * 3 * 2) [20, 20] 3,
       hiddenWidthsParamCount (2 * 5 * 2) [40, 40] 5,
       hiddenWidthsParamCount (2 * 1 * 2) [40] 1] := rfl

/-- Verification of the per-level parameter counts `[171, 743, 2685, 241]` in Table 5. -/
theorem poisson2DLevelParams_eq :
    poisson2DLevelParams = [171, 743, 2685, 241] := by
  decide

/-- Total parameter count `3840` across the four levels in Table 5 (`Section 5.4`). -/
theorem poisson2DTotalParams_eq :
    poisson2DLevelParams.sum = 3840 := by
  decide

end Poisson2D

end Papers.arxiv_2308_11503

end
