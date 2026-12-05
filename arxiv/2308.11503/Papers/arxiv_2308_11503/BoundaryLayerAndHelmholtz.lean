module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Aldirany, Régis Cottereau, Marc
   Laforest, and Serge Prudhomme, "Multi-level Neural Networks for Accurate Solutions of
   Boundary-Value Problems", arXiv:2308.11503, https://arxiv.org/abs/2308.11503. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2308_11503.FourierNetworks
public import Papers.arxiv_2308_11503.MultiLevelPINN
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# 1D Convection-Diffusion Boundary-Layer and Helmholtz Boundary-Value Problems

This module formalizes the analytical solutions, qualitative properties, classical $C^2$
uniqueness proofs, inhomogeneous Dirichlet lift decomposition, and multi-level neural network
parameter counts for the two one-dimensional benchmark boundary-value problems in Sections 5.2 and
5.3 of Ziad Aldirany, Régis Cottereau, Marc Laforest, and Serge Prudhomme, *Multi-level Neural
Networks for Accurate Solutions of Boundary-Value Problems* (`arXiv:2308.11503`), under standard
Lean axioms.

## Main declarations

- **1D convection-diffusion boundary-layer problem (`Section 5.2`, `\eqref{eq:BL_problem}`)**:
  `convDiffExactSol`, `exp_one_div_sub_one_pos`, `contDiff_convDiffExactSol`,
  `convDiffExactSol_zero`, `convDiffExactSol_one`, `deriv_convDiffExactSol`,
  `deriv2_convDiffExactSol`, `convDiffExactSol_ode`, `convDiffExactSol_pos_of_mem_Ioo`,
  `deriv_convDiffExactSol_one_lt`, `deriv_convDiffExactSol_one_hundredth_lt`,
  `eq_zero_of_convDiff_eq_zero`, `eq_convDiffExactSol_of_bvp`,
  `boundaryLayerEpsOneLevelParams_eq`, `boundaryLayerEpsHundredthLevelParams_eq`.
- **1D Helmholtz problem (`Section 5.3`, `\eqref{eq:helmholtz}`)**:
  `helmholtzExactSol`, `contDiff_helmholtzExactSol`, `helmholtzExactSol_zero`,
  `helmholtzExactSol_one`, `deriv_helmholtzExactSol`, `deriv2_helmholtzExactSol`,
  `helmholtzExactSol_ode`, `sqrt_9200_mem_Ioo_pi`, `sin_sqrt_9200_pos`,
  `sin_sqrt_9200_ne_zero`, `helmholtzExactSol_sqrt_9200_one`, `eq_zero_of_helmholtz_eq_zero`,
  `eq_helmholtzExactSol_of_bvp`, `helmholtzBoundaryLift`, `helmholtzExactSol_sub_lift_bvp`,
  `helmholtzLiftedTrial`, `contDiff_helmholtzLiftedTrial`, `helmholtzLiftedTrial_endpoints`,
  `C2Fun1D`, `helmholtzOp1D`, `dirichlet1DBoundary`, `helmholtz_liftedMultiLevelApprox_spec`,
  `helmholtzLevelParams_eq`.

## Source correspondence

From `ms.tex`:

- Section 5.2 (`\label{subsec:BL}`, `\eqref{eq:BL_problem}`, lines 608–696):
  `convDiffExactSol`, `convDiffExactSol_zero`, `convDiffExactSol_one`, `convDiffExactSol_ode`,
  `convDiffExactSol_pos_of_mem_Ioo`, `deriv_convDiffExactSol_one_lt`,
  `deriv_convDiffExactSol_one_hundredth_lt`, `eq_zero_of_convDiff_eq_zero`,
  `eq_convDiffExactSol_of_bvp`.
- Table 2 (`\label{tbl:example_p13}`, lines 631–651): `boundaryLayerEpsOneLevelParams`,
  `boundaryLayerEpsOneLevelParams_eq`, `boundaryLayerEpsOneTotalParams_eq`.
- Table 3 (`\label{tbl:example_p14}`, lines 667–687): `boundaryLayerEpsHundredthLevelParams`,
  `boundaryLayerEpsHundredthLevelParams_eq`, `boundaryLayerEpsHundredthTotalParams_eq`.
- Section 5.3 (`\label{subsec:helmholtz}`, `\eqref{eq:helmholtz}`, lines 699–773):
  `helmholtzExactSol`, `helmholtzExactSol_zero`, `helmholtzExactSol_one`,
  `helmholtzExactSol_ode`, `sqrt_9200_mem_Ioo_pi`, `sin_sqrt_9200_pos`,
  `sin_sqrt_9200_ne_zero`, `eq_zero_of_helmholtz_eq_zero`, `eq_helmholtzExactSol_of_bvp`,
  `helmholtzBoundaryLift`, `helmholtzExactSol_sub_lift_bvp`, `helmholtzLiftedTrial`,
  `helmholtzLiftedTrial_endpoints`, `helmholtz_liftedMultiLevelApprox_spec`.
- Table 4 (`\label{tbl:example_p16}`, lines 722–743): `helmholtzLevelParams`,
  `helmholtzLevelParams_eq`, `helmholtzTotalParams_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11503

private lemma eqOn_Icc_const_of_deriv_eq_zero_Ioo {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1)) (hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 1))
    (hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = f 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rfl
  · have hsub_cc : Set.Icc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 :=
      fun z hz ↦ ⟨hz.1, hz.2.trans hx.2⟩
    have hsub_oo : Set.Ioo (0 : ℝ) x ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun z hz ↦ ⟨hz.1, hz.2.trans_le hx.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hx_pos
      (hf_cont.mono hsub_cc) (hf_diff.mono hsub_oo)
    have hfc : deriv f c = 0 := hf_deriv c (hsub_oo hc_mem)
    rw [hfc, eq_comm, div_eq_zero_iff] at hc_eq
    rcases hc_eq with hnum | hden
    · exact sub_eq_zero.mp hnum
    · linarith [sub_pos.mpr hx_pos]

/-! ### 1. 1D Convection-Diffusion Boundary-Layer Problem (`Section 5.2`) -/

section ConvectionDiffusionBoundaryLayer

/-- Exact solution `u(x) = x - (exp(x / ε) - 1) / (exp(1 / ε) - 1)` to the 1D convection-diffusion
boundary-layer BVP `-ε ∂_{xx} u(x) + ∂_x u(x) = 1` on `(0, 1)` with `u(0) = u(1) = 0`. -/
noncomputable def convDiffExactSol (ε x : ℝ) : ℝ :=
  x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1)

/-- Definitional expansion of `convDiffExactSol`. -/
lemma convDiffExactSol_def (ε x : ℝ) :
    convDiffExactSol ε x = x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := rfl

/-- Pointwise evaluation of `convDiffExactSol`. -/
lemma convDiffExactSol_apply (ε x : ℝ) :
    convDiffExactSol ε x = x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := rfl

/-- Strict positivity of the normalizing denominator `exp(1 / ε) - 1` for `ε > 0`. -/
theorem exp_one_div_sub_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.exp (1 / ε) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hε))

/-- Non-vanishing of the normalizing denominator `exp(1 / ε) - 1` for `ε > 0`. -/
theorem exp_one_div_sub_one_ne_zero {ε : ℝ} (hε : 0 < ε) : Real.exp (1 / ε) - 1 ≠ 0 :=
  (exp_one_div_sub_one_pos hε).ne'

/-- Smoothness (`C^∞`) of `convDiffExactSol ε` on `ℝ`. -/
theorem contDiff_convDiffExactSol (ε : ℝ) : ContDiff ℝ ⊤ (convDiffExactSol ε) := by
  have hfun : convDiffExactSol ε = fun x ↦ x - (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) :=
    funext (convDiffExactSol_def ε)
  rw [hfun]
  exact contDiff_id.sub
    (((Real.contDiff_exp.comp (contDiff_id.div_const ε)).sub contDiff_const).div_const _)

/-- Left Dirichlet boundary condition `convDiffExactSol ε 0 = 0`. -/
@[simp]
theorem convDiffExactSol_zero (ε : ℝ) : convDiffExactSol ε 0 = 0 := by
  rw [convDiffExactSol_def]
  simp

/-- Right Dirichlet boundary condition `convDiffExactSol ε 1 = 0` for `ε > 0`. -/
@[simp]
theorem convDiffExactSol_one {ε : ℝ} (hε : 0 < ε) : convDiffExactSol ε 1 = 0 := by
  rw [convDiffExactSol_def, div_self (exp_one_div_sub_one_ne_zero hε), sub_self]

/-- First derivative of `convDiffExactSol ε` for `ε ≠ 0`. -/
theorem deriv_convDiffExactSol {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    deriv (convDiffExactSol ε) x = 1 - (ε⁻¹ * Real.exp (x / ε)) / (Real.exp (1 / ε) - 1) := by
  let _ := hε
  have hfun : convDiffExactSol ε = (fun t : ℝ ↦ t) -
      fun t : ℝ ↦ (Real.exp (t / ε) - 1) / (Real.exp (1 / ε) - 1) :=
    funext (convDiffExactSol_def ε)
  rw [hfun]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / ε) ε⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).div_const ε
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / ε)) (Real.exp (x / ε) * ε⁻¹) x :=
    hdiv.exp
  have hquot : HasDerivAt (fun t : ℝ ↦ (Real.exp (t / ε) - 1) / (Real.exp (1 / ε) - 1))
      ((Real.exp (x / ε) * ε⁻¹) / (Real.exp (1 / ε) - 1)) x :=
    (hexp.sub_const 1).div_const (Real.exp (1 / ε) - 1)
  have htot := (hasDerivAt_id' x).sub hquot
  rw [htot.deriv, mul_comm (Real.exp (x / ε)) ε⁻¹]

/-- Second derivative of `convDiffExactSol ε` for `ε ≠ 0`. -/
theorem deriv2_convDiffExactSol {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    deriv (deriv (convDiffExactSol ε)) x =
      -((ε⁻¹) ^ 2 * Real.exp (x / ε)) / (Real.exp (1 / ε) - 1) := by
  have hd1 : deriv (convDiffExactSol ε) = (fun _ : ℝ ↦ (1 : ℝ)) -
      fun t : ℝ ↦ (ε⁻¹ * Real.exp (t / ε)) / (Real.exp (1 / ε) - 1) :=
    funext (deriv_convDiffExactSol hε)
  rw [hd1]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / ε) ε⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).div_const ε
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / ε)) (Real.exp (x / ε) * ε⁻¹) x :=
    hdiv.exp
  have hquot : HasDerivAt (fun t : ℝ ↦ (ε⁻¹ * Real.exp (t / ε)) / (Real.exp (1 / ε) - 1))
      ((ε⁻¹ * (Real.exp (x / ε) * ε⁻¹)) / (Real.exp (1 / ε) - 1)) x :=
    (hexp.const_mul ε⁻¹).div_const (Real.exp (1 / ε) - 1)
  have htot := (hasDerivAt_const x (1 : ℝ)).sub hquot
  rw [htot.deriv]
  ring

/-- Pointwise ODE residual identity `-ε ∂_{xx} u(x) + ∂_x u(x) = 1` for `convDiffExactSol ε`
(`ε > 0`). -/
theorem convDiffExactSol_ode {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -ε * deriv (deriv (convDiffExactSol ε)) x + deriv (convDiffExactSol ε) x = 1 := by
  rw [deriv2_convDiffExactSol hε.ne' x, deriv_convDiffExactSol hε.ne' x]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hε_ne]
  ring

/-- Strict interior positivity and upper bound `0 < convDiffExactSol ε x < x` for `ε > 0` and
`x ∈ (0, 1)`, proved via strict convexity of `Real.exp`. -/
theorem convDiffExactSol_pos_of_mem_Ioo {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < convDiffExactSol ε x ∧ convDiffExactSol ε x < x := by
  have hden : 0 < Real.exp (1 / ε) - 1 := exp_one_div_sub_one_pos hε
  have hnum_pos : 0 < Real.exp (x / ε) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hx.1 hε))
  have hupper : convDiffExactSol ε x < x := by
    rw [convDiffExactSol_def]
    linarith [div_pos hnum_pos hden]
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / ε))
    (one_div_pos.mpr hε).ne (sub_pos.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul] at hconv
  have hcomb : (1 - x) * (0 : ℝ) + x * (1 / ε) = x / ε := by ring
  rw [hcomb, Real.exp_zero, mul_one] at hconv
  have hnum_lt : Real.exp (x / ε) - 1 < x * (Real.exp (1 / ε) - 1) := by linarith
  have hfrac_lt : (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) < x :=
    (div_lt_iff₀ hden).mpr hnum_lt
  have hlower : 0 < convDiffExactSol ε x := by
    rw [convDiffExactSol_def]
    linarith
  exact ⟨hlower, hupper⟩

/-- Sharp boundary-layer slope bound at `x = 1`: `∂_x u(1) < 1 - ε⁻¹` for all `ε > 0`. -/
theorem deriv_convDiffExactSol_one_lt {ε : ℝ} (hε : 0 < ε) :
    deriv (convDiffExactSol ε) 1 < 1 - ε⁻¹ := by
  rw [deriv_convDiffExactSol hε.ne' 1]
  have hden : 0 < Real.exp (1 / ε) - 1 := exp_one_div_sub_one_pos hε
  have hone_lt : 1 < Real.exp (1 / ε) / (Real.exp (1 / ε) - 1) := by
    rw [one_lt_div hden]
    linarith
  have hmul : ε⁻¹ < (ε⁻¹ * Real.exp (1 / ε)) / (Real.exp (1 / ε) - 1) := by
    simpa [mul_div_assoc] using mul_lt_mul_of_pos_left hone_lt (inv_pos.mpr hε)
  linarith

/-- For viscosity `ε = 0.01`, the boundary-layer slope at `x = 1` satisfies `∂_x u(1) < -99`. -/
theorem deriv_convDiffExactSol_one_hundredth_lt :
    deriv (convDiffExactSol (1 / 100)) 1 < -99 := by
  have h := deriv_convDiffExactSol_one_lt (by norm_num : (0 : ℝ) < 1 / 100)
  linarith [show (1 : ℝ) - (1 / 100 : ℝ)⁻¹ = -99 by norm_num]

/-- Classical `C^2` uniqueness for the homogeneous 1D convection-diffusion equation
`-ε v'' + v' = 0` on `(0, 1)` with `v(0) = v(1) = 0` (`ε > 0`), proved via the integrating
factor `w(x) = exp(-x / ε) v'(x)` and Rolle's theorem. -/
theorem eq_zero_of_convDiff_eq_zero {ε : ℝ} (hε : 0 < ε) {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -ε * deriv (deriv v) x + deriv v x = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = 0 := by
  have hv1_diff : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hdv_cd : ContDiff ℝ 1 (deriv v) := ContDiff.deriv' (n := 1) hv
  have hdv_diff : Differentiable ℝ (deriv v) := hdv_cd.differentiable one_ne_zero
  let w : ℝ → ℝ := fun x ↦ Real.exp (-x / ε) * deriv v x
  have hw_diff : Differentiable ℝ w :=
    (Real.differentiable_exp.comp ((differentiable_id.neg).div_const ε)).mul hdv_diff
  have hw_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv w x = 0 := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / ε) (-ε⁻¹) x := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id' x).neg.div_const ε
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / ε)) (Real.exp (-x / ε) * (-ε⁻¹)) x :=
      h1.exp
    have h3 : HasDerivAt (deriv v) (deriv (deriv v) x) x := (hdv_diff x).hasDerivAt
    have hw_at : HasDerivAt w
        (Real.exp (-x / ε) * (-ε⁻¹) * deriv v x + Real.exp (-x / ε) * deriv (deriv v) x) x :=
      h2.mul h3
    rw [hw_at.deriv]
    have hode_x := hode x hx
    have hε_ne : ε ≠ 0 := hε.ne'
    calc Real.exp (-x / ε) * (-ε⁻¹) * deriv v x + Real.exp (-x / ε) * deriv (deriv v) x
        = -ε⁻¹ * Real.exp (-x / ε) * (-ε * deriv (deriv v) x + deriv v x) := by
          field_simp [hε_ne]
          ring
      _ = 0 := by rw [hode_x, mul_zero]
  have hw_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = w 0 :=
    eqOn_Icc_const_of_deriv_eq_zero_Ioo hw_diff.continuous.continuousOn
      hw_diff.differentiableOn hw_deriv
  obtain ⟨c, hc_mem, hc_deriv⟩ :=
    exists_deriv_eq_zero zero_lt_one hv.continuous.continuousOn (hv0.trans hv1.symm)
  have hw0 : w 0 = 0 := by
    have hwc : w c = w 0 := hw_const c (Set.Ioo_subset_Icc_self hc_mem)
    have hwc0 : w c = 0 := by simp [w, hc_deriv]
    exact hwc.symm.trans hwc0
  have hdv_zero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv v x = 0 := by
    intro x hx
    have hwx : Real.exp (-x / ε) * deriv v x = 0 :=
      (hw_const x (Set.Ioo_subset_Icc_self hx)).trans hw0
    exact (mul_eq_zero.mp hwx).resolve_left (Real.exp_ne_zero _)
  have hv_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = v 0 :=
    eqOn_Icc_const_of_deriv_eq_zero_Ioo hv.continuous.continuousOn
      hv1_diff.differentiableOn hdv_zero
  exact fun x hx ↦ (hv_const x hx).trans hv0

/-- Classical `C^2` uniqueness of `convDiffExactSol ε` for the 1D convection-diffusion BVP
`-ε u'' + u' = 1` on `(0, 1)` with `u(0) = u(1) = 0` (`ε > 0`). -/
theorem eq_convDiffExactSol_of_bvp {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -ε * deriv (deriv u) x + deriv u x = 1)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = convDiffExactSol ε x := by
  let v : ℝ → ℝ := fun x ↦ u x - convDiffExactSol ε x
  have hv_exact : ContDiff ℝ 2 (convDiffExactSol ε) :=
    (contDiff_convDiffExactSol ε).of_le le_top
  have hv : ContDiff ℝ 2 v := hu.sub hv_exact
  have hv_diff1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have he_diff1 : Differentiable ℝ (convDiffExactSol ε) := hv_exact.differentiable two_ne_zero
  have hv_cd1 : ContDiff ℝ 1 (deriv u) := ContDiff.deriv' (n := 1) hu
  have he_cd1 : ContDiff ℝ 1 (deriv (convDiffExactSol ε)) := ContDiff.deriv' (n := 1) hv_exact
  have hv_diff2 : Differentiable ℝ (deriv u) := hv_cd1.differentiable one_ne_zero
  have he_diff2 : Differentiable ℝ (deriv (convDiffExactSol ε)) := he_cd1.differentiable one_ne_zero
  have hv_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -ε * deriv (deriv v) x + deriv v x = 0 := by
    intro x hx
    have hd1 : deriv v = fun t ↦ deriv u t - deriv (convDiffExactSol ε) t :=
      funext fun t ↦ deriv_sub (hv_diff1 t) (he_diff1 t)
    have hd2 : deriv (deriv v) x =
        deriv (deriv u) x - deriv (deriv (convDiffExactSol ε)) x := by
      rw [hd1]
      exact deriv_sub (hv_diff2 x) (he_diff2 x)
    rw [hd2, hd1]
    have hu_x := hode x hx
    have he_x := convDiffExactSol_ode hε x
    linarith
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hv1 : v 1 = 0 := by simp [v, hu1, convDiffExactSol_one hε]
  intro x hx
  exact sub_eq_zero.mp (eq_zero_of_convDiff_eq_zero hε hv hv_ode hv0 hv1 x hx)

/-- Per-level scalar parameter counts `[21, 103, 325, 282]` for the four-level sine-Fourier
networks in Table 2 (`Section 5.2`, `ε = 1`, `d = 1`, `n = 1`, `(N₁, M) ∈ {(5, 1), (10, 3),
(20, 5), (40, 2)}`). -/
def boundaryLayerEpsOneLevelParams : List ℕ :=
  [hiddenWidthsParamCount (2 * 1 * 1) [5] 1,
   hiddenWidthsParamCount (2 * 3 * 1) [10] 3,
   hiddenWidthsParamCount (2 * 5 * 1) [20] 5,
   hiddenWidthsParamCount (2 * 2 * 1) [40] 2]

/-- Verification of the per-level parameter counts `[21, 103, 325, 282]` in Table 2 (`ε = 1`). -/
theorem boundaryLayerEpsOneLevelParams_eq :
    boundaryLayerEpsOneLevelParams = [21, 103, 325, 282] := by
  decide

/-- Total parameter count `731` across the four levels in Table 2 (`ε = 1`). -/
theorem boundaryLayerEpsOneTotalParams_eq :
    boundaryLayerEpsOneLevelParams.sum = 731 := by
  decide

/-- Per-level scalar parameter counts `[103, 165, 447, 203]` for the four-level sine-Fourier
networks in Table 3 (`Section 5.2`, `ε = 0.01`, `d = 1`, `n = 1`, `(N₁, M) ∈ {(10, 3), (10, 5),
(20, 7), (20, 3)}`). -/
def boundaryLayerEpsHundredthLevelParams : List ℕ :=
  [hiddenWidthsParamCount (2 * 3 * 1) [10] 3,
   hiddenWidthsParamCount (2 * 5 * 1) [10] 5,
   hiddenWidthsParamCount (2 * 7 * 1) [20] 7,
   hiddenWidthsParamCount (2 * 3 * 1) [20] 3]

/-- Verification of the per-level parameter counts `[103, 165, 447, 203]` in Table 3
(`ε = 0.01`). -/
theorem boundaryLayerEpsHundredthLevelParams_eq :
    boundaryLayerEpsHundredthLevelParams = [103, 165, 447, 203] := by
  decide

/-- Total parameter count `918` across the four levels in Table 3 (`ε = 0.01`). -/
theorem boundaryLayerEpsHundredthTotalParams_eq :
    boundaryLayerEpsHundredthLevelParams.sum = 918 := by
  decide

end ConvectionDiffusionBoundaryLayer

/-! ### 2. 1D Helmholtz Equation and Boundary Lift (`Section 5.3`) -/

section HelmholtzProblem

/-- Exact solution `u(x) = sin(κ x) / sin κ` to the 1D Helmholtz BVP `-∂_{xx} u(x) - κ² u(x) = 0`
on `(0, 1)` with `u(0) = 0` and `u(1) = 1`. -/
noncomputable def helmholtzExactSol (κ x : ℝ) : ℝ :=
  Real.sin (κ * x) / Real.sin κ

/-- Definitional expansion of `helmholtzExactSol`. -/
lemma helmholtzExactSol_def (κ x : ℝ) :
    helmholtzExactSol κ x = Real.sin (κ * x) / Real.sin κ := rfl

/-- Pointwise evaluation of `helmholtzExactSol`. -/
lemma helmholtzExactSol_apply (κ x : ℝ) :
    helmholtzExactSol κ x = Real.sin (κ * x) / Real.sin κ := rfl

/-- Smoothness (`C^∞`) of `helmholtzExactSol κ` on `ℝ`. -/
theorem contDiff_helmholtzExactSol (κ : ℝ) : ContDiff ℝ ⊤ (helmholtzExactSol κ) := by
  have hfun : helmholtzExactSol κ = fun x ↦ Real.sin (κ * x) / Real.sin κ :=
    funext (helmholtzExactSol_def κ)
  rw [hfun]
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (Real.sin κ)

/-- Left Dirichlet boundary condition `helmholtzExactSol κ 0 = 0`. -/
@[simp]
theorem helmholtzExactSol_zero (κ : ℝ) : helmholtzExactSol κ 0 = 0 := by
  rw [helmholtzExactSol_def]
  simp

/-- Right Dirichlet boundary condition `helmholtzExactSol κ 1 = 1` whenever `sin κ ≠ 0`. -/
@[simp]
theorem helmholtzExactSol_one {κ : ℝ} (hsin : Real.sin κ ≠ 0) : helmholtzExactSol κ 1 = 1 := by
  rw [helmholtzExactSol_def, mul_one, div_self hsin]

/-- First derivative of `helmholtzExactSol κ`. -/
theorem deriv_helmholtzExactSol (κ x : ℝ) :
    deriv (helmholtzExactSol κ) x = (κ * Real.cos (κ * x)) / Real.sin κ := by
  have hfun : helmholtzExactSol κ = fun t ↦ Real.sin (κ * t) / Real.sin κ :=
    funext (helmholtzExactSol_def κ)
  rw [hfun]
  have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ x := by
    simpa using (hasDerivAt_id' x).const_mul κ
  have hquot : HasDerivAt (fun t : ℝ ↦ Real.sin (κ * t) / Real.sin κ)
      ((Real.cos (κ * x) * κ) / Real.sin κ) x :=
    hmul.sin.div_const (Real.sin κ)
  rw [hquot.deriv, mul_comm (Real.cos (κ * x)) κ]

/-- Second derivative of `helmholtzExactSol κ`. -/
theorem deriv2_helmholtzExactSol (κ x : ℝ) :
    deriv (deriv (helmholtzExactSol κ)) x = -(κ ^ 2 * Real.sin (κ * x)) / Real.sin κ := by
  have hd1 : deriv (helmholtzExactSol κ) = fun t ↦ (κ * Real.cos (κ * t)) / Real.sin κ :=
    funext (deriv_helmholtzExactSol κ)
  rw [hd1]
  have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ x := by
    simpa using (hasDerivAt_id' x).const_mul κ
  have hquot : HasDerivAt (fun t : ℝ ↦ (κ * Real.cos (κ * t)) / Real.sin κ)
      ((κ * (-Real.sin (κ * x) * κ)) / Real.sin κ) x :=
    (hmul.cos.const_mul κ).div_const (Real.sin κ)
  rw [hquot.deriv]
  ring

/-- Pointwise Helmholtz ODE identity `-∂_{xx} u(x) - κ² u(x) = 0` for `helmholtzExactSol κ`. -/
theorem helmholtzExactSol_ode (κ x : ℝ) :
    -deriv (deriv (helmholtzExactSol κ)) x - κ ^ 2 * helmholtzExactSol κ x = 0 := by
  rw [deriv2_helmholtzExactSol κ x, helmholtzExactSol_def κ x]
  ring

/-- Non-resonance bracket `30 π < √9200 < 31 π` for the Helmholtz wave number `κ = √9200`. -/
theorem sqrt_9200_mem_Ioo_pi : 30 * Real.pi < Real.sqrt 9200 ∧ Real.sqrt 9200 < 31 * Real.pi := by
  have hlo_sq : (95.9 : ℝ) ^ 2 < 9200 := by norm_num
  have hhi_sq : (9200 : ℝ) < 96 ^ 2 := by norm_num
  have hlo : (95.9 : ℝ) < Real.sqrt 9200 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 95.9)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlo_sq
  have hhi : Real.sqrt 9200 < 96 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 96)]
    exact Real.sqrt_lt_sqrt (by norm_num) hhi_sq
  have hpi_gt := Real.pi_gt_d2
  have hpi_lt := Real.pi_lt_d2
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < sin(√9200)` at the Section 5.3 wave number `κ = √9200`. -/
theorem sin_sqrt_9200_pos : 0 < Real.sin (Real.sqrt 9200) := by
  obtain ⟨hlo, hhi⟩ := sqrt_9200_mem_Ioo_pi
  have hshift : Real.sqrt 9200 = (Real.sqrt 9200 - 30 * Real.pi) + (15 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hshift, Real.sin_periodic.nat_mul 15]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Non-vanishing `sin(√9200) ≠ 0`, guaranteeing well-posedness of the Dirichlet Helmholtz BVP
at `κ = √9200`. -/
theorem sin_sqrt_9200_ne_zero : Real.sin (Real.sqrt 9200) ≠ 0 :=
  sin_sqrt_9200_pos.ne'

/-- Right boundary evaluation `helmholtzExactSol (√9200) 1 = 1`. -/
theorem helmholtzExactSol_sqrt_9200_one : helmholtzExactSol (Real.sqrt 9200) 1 = 1 :=
  helmholtzExactSol_one sin_sqrt_9200_ne_zero

/-- Classical `C^2` uniqueness for the homogeneous 1D Helmholtz equation `-v'' - κ² v = 0` on
`(0, 1)` with `v(0) = v(1) = 0`, `κ ≠ 0`, and `sin κ ≠ 0`, proved via the Wronskian invariants
`E₁(x) = κ v(x) cos(κ x) - v'(x) sin(κ x)` and `E₂(x) = κ v(x) sin(κ x) + v'(x) cos(κ x)`. -/
theorem eq_zero_of_helmholtz_eq_zero {κ : ℝ} (hκ : κ ≠ 0) (hsin : Real.sin κ ≠ 0) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv v) x - κ ^ 2 * v x = 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = 0 := by
  have hv1_diff : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hdv_cd : ContDiff ℝ 1 (deriv v) := ContDiff.deriv' (n := 1) hv
  have hdv_diff : Differentiable ℝ (deriv v) := hdv_cd.differentiable one_ne_zero
  have hcos_diff : Differentiable ℝ (fun x : ℝ ↦ Real.cos (κ * x)) :=
    Real.differentiable_cos.comp (differentiable_id.const_mul κ)
  have hsin_diff : Differentiable ℝ (fun x : ℝ ↦ Real.sin (κ * x)) :=
    Real.differentiable_sin.comp (differentiable_id.const_mul κ)
  let E₁ : ℝ → ℝ := fun x ↦ κ * v x * Real.cos (κ * x) - deriv v x * Real.sin (κ * x)
  let E₂ : ℝ → ℝ := fun x ↦ κ * v x * Real.sin (κ * x) + deriv v x * Real.cos (κ * x)
  have hE₁_diff : Differentiable ℝ E₁ :=
    ((hv1_diff.const_mul κ).mul hcos_diff).sub (hdv_diff.mul hsin_diff)
  have hE₂_diff : Differentiable ℝ E₂ :=
    ((hv1_diff.const_mul κ).mul hsin_diff).add (hdv_diff.mul hcos_diff)
  have hE₁_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv E₁ x = 0 := by
    intro x hx
    have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ x := by
      simpa using (hasDerivAt_id' x).const_mul κ
    have hv_at : HasDerivAt v (deriv v x) x := (hv1_diff x).hasDerivAt
    have hdv_at : HasDerivAt (deriv v) (deriv (deriv v) x) x := (hdv_diff x).hasDerivAt
    have hE₁_at : HasDerivAt E₁
        ((κ * deriv v x * Real.cos (κ * x) + κ * v x * (-Real.sin (κ * x) * κ)) -
          (deriv (deriv v) x * Real.sin (κ * x) + deriv v x * (Real.cos (κ * x) * κ))) x :=
      ((hv_at.const_mul κ).mul hmul.cos).sub (hdv_at.mul hmul.sin)
    rw [hE₁_at.deriv]
    have hode_x := hode x hx
    calc (κ * deriv v x * Real.cos (κ * x) + κ * v x * (-Real.sin (κ * x) * κ)) -
          (deriv (deriv v) x * Real.sin (κ * x) + deriv v x * (Real.cos (κ * x) * κ))
        = (-deriv (deriv v) x - κ ^ 2 * v x) * Real.sin (κ * x) := by ring
      _ = 0 := by rw [hode_x, zero_mul]
  have hE₂_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv E₂ x = 0 := by
    intro x hx
    have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ x := by
      simpa using (hasDerivAt_id' x).const_mul κ
    have hv_at : HasDerivAt v (deriv v x) x := (hv1_diff x).hasDerivAt
    have hdv_at : HasDerivAt (deriv v) (deriv (deriv v) x) x := (hdv_diff x).hasDerivAt
    have hE₂_at : HasDerivAt E₂
        ((κ * deriv v x * Real.sin (κ * x) + κ * v x * (Real.cos (κ * x) * κ)) +
          (deriv (deriv v) x * Real.cos (κ * x) + deriv v x * (-Real.sin (κ * x) * κ))) x :=
      ((hv_at.const_mul κ).mul hmul.sin).add (hdv_at.mul hmul.cos)
    rw [hE₂_at.deriv]
    have hode_x := hode x hx
    calc (κ * deriv v x * Real.sin (κ * x) + κ * v x * (Real.cos (κ * x) * κ)) +
          (deriv (deriv v) x * Real.cos (κ * x) + deriv v x * (-Real.sin (κ * x) * κ))
        = -(-deriv (deriv v) x - κ ^ 2 * v x) * Real.cos (κ * x) := by ring
      _ = 0 := by rw [hode_x, neg_zero, zero_mul]
  have hE₁_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, E₁ x = E₁ 0 :=
    eqOn_Icc_const_of_deriv_eq_zero_Ioo hE₁_diff.continuous.continuousOn
      hE₁_diff.differentiableOn hE₁_deriv
  have hE₂_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, E₂ x = E₂ 0 :=
    eqOn_Icc_const_of_deriv_eq_zero_Ioo hE₂_diff.continuous.continuousOn
      hE₂_diff.differentiableOn hE₂_deriv
  have hE₁_zero : E₁ 0 = 0 := by simp [E₁, hv0]
  have hE₁_one : E₁ 1 = 0 := (hE₁_const 1 ⟨zero_le_one, le_rfl⟩).trans hE₁_zero
  have hdv1 : deriv v 1 = 0 := by
    have h1 : -deriv v 1 * Real.sin κ = 0 := by
      simpa [E₁, hv1] using hE₁_one
    exact neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hsin)
  have hE₂_one : E₂ 1 = 0 := by simp [E₂, hv1, hdv1]
  have hE₂_zero : E₂ 0 = 0 := (hE₂_const 1 ⟨zero_le_one, le_rfl⟩).symm.trans hE₂_one
  intro x hx
  have hE₁x : E₁ x = 0 := (hE₁_const x hx).trans hE₁_zero
  have hE₂x : E₂ x = 0 := (hE₂_const x hx).trans hE₂_zero
  have htrig : κ * v x = 0 := by
    calc κ * v x
        = κ * v x * (Real.cos (κ * x) ^ 2 + Real.sin (κ * x) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = E₁ x * Real.cos (κ * x) + E₂ x * Real.sin (κ * x) := by
          dsimp only [E₁, E₂]
          ring
      _ = 0 := by rw [hE₁x, hE₂x]; ring
  exact (mul_eq_zero.mp htrig).resolve_left hκ

/-- Classical `C^2` uniqueness of `helmholtzExactSol κ` for the 1D Helmholtz BVP
`-u'' - κ² u = 0` on `(0, 1)` with `u(0) = 0` and `u(1) = 1` (`κ ≠ 0`, `sin κ ≠ 0`). -/
theorem eq_helmholtzExactSol_of_bvp {κ : ℝ} (hκ : κ ≠ 0) (hsin : Real.sin κ ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x - κ ^ 2 * u x = 0)
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = helmholtzExactSol κ x := by
  let v : ℝ → ℝ := fun x ↦ u x - helmholtzExactSol κ x
  have hv_exact : ContDiff ℝ 2 (helmholtzExactSol κ) :=
    (contDiff_helmholtzExactSol κ).of_le le_top
  have hv : ContDiff ℝ 2 v := hu.sub hv_exact
  have hv_diff1 : Differentiable ℝ u := hu.differentiable two_ne_zero
  have he_diff1 : Differentiable ℝ (helmholtzExactSol κ) := hv_exact.differentiable two_ne_zero
  have hv_cd1 : ContDiff ℝ 1 (deriv u) := ContDiff.deriv' (n := 1) hu
  have he_cd1 : ContDiff ℝ 1 (deriv (helmholtzExactSol κ)) := ContDiff.deriv' (n := 1) hv_exact
  have hv_diff2 : Differentiable ℝ (deriv u) := hv_cd1.differentiable one_ne_zero
  have he_diff2 : Differentiable ℝ (deriv (helmholtzExactSol κ)) :=
    he_cd1.differentiable one_ne_zero
  have hv_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv v) x - κ ^ 2 * v x = 0 := by
    intro x hx
    have hd1 : deriv v = fun t ↦ deriv u t - deriv (helmholtzExactSol κ) t :=
      funext fun t ↦ deriv_sub (hv_diff1 t) (he_diff1 t)
    have hd2 : deriv (deriv v) x =
        deriv (deriv u) x - deriv (deriv (helmholtzExactSol κ)) x := by
      rw [hd1]
      exact deriv_sub (hv_diff2 x) (he_diff2 x)
    rw [hd2]
    have hu_x := hode x hx
    have he_x := helmholtzExactSol_ode κ x
    dsimp only [v]
    linarith
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hv1 : v 1 = 0 := by simp [v, hu1, helmholtzExactSol_one hsin]
  intro x hx
  exact sub_eq_zero.mp (eq_zero_of_helmholtz_eq_zero hκ hsin hv hv_ode hv0 hv1 x hx)

/-- Inhomogeneous Dirichlet boundary lift `uBar(x) = x` for the 1D Helmholtz BVP (`Section 5.3`,
`ms.tex` line 715), interpolating `uBar(0) = 0` and `uBar(1) = 1`. -/
def helmholtzBoundaryLift (x : ℝ) : ℝ := x

/-- Definitional expansion of `helmholtzBoundaryLift`. -/
lemma helmholtzBoundaryLift_def (x : ℝ) : helmholtzBoundaryLift x = x := rfl

/-- Boundary-lift decomposition for `helmholtzExactSol κ` (`sin κ ≠ 0`): the difference
`w(x) = u(x) - x` satisfies homogeneous Dirichlet boundary conditions `w(0) = w(1) = 0` and the
shifted Helmholtz equation `-∂_{xx} w(x) - κ² w(x) = κ² x`. -/
theorem helmholtzExactSol_sub_lift_bvp {κ : ℝ} (hsin : Real.sin κ ≠ 0) :
    let w := fun x ↦ helmholtzExactSol κ x - helmholtzBoundaryLift x
    w 0 = 0 ∧ w 1 = 0 ∧ ∀ x : ℝ, -deriv (deriv w) x - κ ^ 2 * w x = κ ^ 2 * x := by
  intro w
  refine ⟨by simp [w, helmholtzBoundaryLift_def],
    by simp [w, helmholtzBoundaryLift_def, helmholtzExactSol_one hsin], fun x ↦ ?_⟩
  have he_diff1 : Differentiable ℝ (helmholtzExactSol κ) :=
    ((contDiff_helmholtzExactSol κ).of_le le_top).differentiable two_ne_zero
  have hl_diff1 : Differentiable ℝ helmholtzBoundaryLift := differentiable_id
  have hd1 : deriv w = fun t ↦ deriv (helmholtzExactSol κ) t - 1 := by
    ext t
    change deriv (helmholtzExactSol κ - helmholtzBoundaryLift) t = deriv (helmholtzExactSol κ) t - 1
    rw [deriv_sub (he_diff1 t) (hl_diff1 t)]
    have hdl : deriv helmholtzBoundaryLift t = 1 := deriv_id t
    rw [hdl]
  have hd2 : deriv (deriv w) x = deriv (deriv (helmholtzExactSol κ)) x := by
    rw [hd1]
    exact deriv_sub_const 1
  rw [hd2]
  have hode := helmholtzExactSol_ode κ x
  dsimp only [w, helmholtzBoundaryLift_def]
  linarith

/-- Lifted 1D sine-Fourier trial function `x ↦ x₀ + sineFourierTrial (geomWaveNumbers 1 M) Φ ... x`
from Section 5.3 (`ms.tex` line 717), strongly enforcing `ũ₀(0) = 0` and `ũ₀(1) = 1`. -/
noncomputable def helmholtzLiftedTrial {M : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * 1) (hout : Φ.outDim = M) : (Fin 1 → ℝ) → ℝ :=
  liftedTrial (fun x : Fin 1 → ℝ ↦ helmholtzBoundaryLift (x 0))
    (geomWaveNumbers 1 M) Φ Real.tanh hin hout

/-- Definitional expansion of `helmholtzLiftedTrial`. -/
lemma helmholtzLiftedTrial_def {M : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * 1) (hout : Φ.outDim = M) :
    helmholtzLiftedTrial Φ hin hout =
      liftedTrial (fun x : Fin 1 → ℝ ↦ helmholtzBoundaryLift (x 0))
        (geomWaveNumbers 1 M) Φ Real.tanh hin hout := rfl

/-- Smoothness (`C^∞`) of `helmholtzLiftedTrial` on `Fin 1 → ℝ`. -/
theorem contDiff_helmholtzLiftedTrial {M : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * 1) (hout : Φ.outDim = M) :
    ContDiff ℝ ⊤ (helmholtzLiftedTrial Φ hin hout) :=
  contDiff_liftedTrial_tanh
    (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0) (geomWaveNumbers 1 M) Φ hin hout

/-- Strong inhomogeneous Dirichlet boundary enforcement for `helmholtzLiftedTrial`: for every
network `Φ`, `helmholtzLiftedTrial Φ hin hout ![0] = 0` and
`helmholtzLiftedTrial Φ hin hout ![1] = 1`. -/
theorem helmholtzLiftedTrial_endpoints {M : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * 1) (hout : Φ.outDim = M) :
    helmholtzLiftedTrial Φ hin hout ![0] = 0 ∧ helmholtzLiftedTrial Φ hin hout ![1] = 1 := by
  have hmem0 : WithLp.toLp 2 (![0] : Fin 1 → ℝ) ∈
      frontier (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [(TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)).isOpen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ by
      have h0 := (TauCeti.PDE.mem_openBox_iff _ _ _).mp h 0
      change (0 : ℝ) < 0 ∧ (0 : ℝ) < 1 at h0
      linarith⟩
    let δ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨WithLp.toLp 2 ![δ], (TauCeti.PDE.mem_openBox_iff _ _ _).mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      exact ⟨hδ_pos, hδ_lt_one⟩
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
      simp only [Real.dist_eq, Matrix.cons_val_zero, zero_sub, abs_neg, abs_of_pos hδ_pos,
        Real.sqrt_sq hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem1 : WithLp.toLp 2 (![1] : Fin 1 → ℝ) ∈
      frontier (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [(TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)).isOpen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h ↦ by
      have h0 := (TauCeti.PDE.mem_openBox_iff _ _ _).mp h 0
      change (0 : ℝ) < 1 ∧ (1 : ℝ) < 1 at h0
      linarith⟩
    let δ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨WithLp.toLp 2 ![1 - δ], (TauCeti.PDE.mem_openBox_iff _ _ _).mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      change (0 : ℝ) < 1 - δ ∧ 1 - δ < 1
      constructor <;> linarith
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
      have hdiff : (1 : ℝ) - (1 - δ) = δ := by ring
      simp only [Real.dist_eq, Matrix.cons_val_zero, hdiff, abs_of_pos hδ_pos,
        Real.sqrt_sq hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h0 := liftedTrial_eq_uBar_on_frontier_openBox one_pos
    (fun x : Fin 1 → ℝ ↦ helmholtzBoundaryLift (x 0)) Φ Real.tanh hin hout hmem0
  have h1 := liftedTrial_eq_uBar_on_frontier_openBox one_pos
    (fun x : Fin 1 → ℝ ↦ helmholtzBoundaryLift (x 0)) Φ Real.tanh hin hout hmem1
  simp only [helmholtzLiftedTrial_def, helmholtzBoundaryLift_def, Matrix.cons_val_zero] at h0 h1 ⊢
  exact ⟨h0, h1⟩

/-- Vector space of global `C^2` functions on `ℝ`. -/
def C2Fun1D : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | ContDiff ℝ 2 u}
  zero_mem' := show ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) from contDiff_const
  add_mem' {u v} hu hv := show ContDiff ℝ 2 (fun x : ℝ ↦ u x + v x) from hu.add hv
  smul_mem' c {u} hu := show ContDiff ℝ 2 (fun x : ℝ ↦ c • u x) from hu.const_smul c

@[simp]
lemma mem_C2Fun1D_iff (u : ℝ → ℝ) : u ∈ C2Fun1D ↔ ContDiff ℝ 2 u := ⟨fun h ↦ h, fun h ↦ h⟩

/-- Linear 1D Helmholtz differential operator `A u = -u'' - κ² u` on `C2Fun1D`. -/
noncomputable def helmholtzOp1D (κ : ℝ) : C2Fun1D →ₗ[ℝ] (ℝ → ℝ) where
  toFun u x := -deriv (deriv u.1) x - κ ^ 2 * u.1 x
  map_add' u v := by
    have hu_cd : ContDiff ℝ 2 u.1 := (mem_C2Fun1D_iff u.1).mp u.2
    have hv_cd : ContDiff ℝ 2 v.1 := (mem_C2Fun1D_iff v.1).mp v.2
    have hu1 : Differentiable ℝ u.1 := hu_cd.differentiable two_ne_zero
    have hv1 : Differentiable ℝ v.1 := hv_cd.differentiable two_ne_zero
    have hu2 : Differentiable ℝ (deriv u.1) :=
      (ContDiff.deriv' (n := 1) hu_cd).differentiable one_ne_zero
    have hv2 : Differentiable ℝ (deriv v.1) :=
      (ContDiff.deriv' (n := 1) hv_cd).differentiable one_ne_zero
    ext x
    change -deriv (deriv (u.1 + v.1)) x - κ ^ 2 * (u.1 x + v.1 x) =
      (-deriv (deriv u.1) x - κ ^ 2 * u.1 x) + (-deriv (deriv v.1) x - κ ^ 2 * v.1 x)
    have hd1 : deriv (u.1 + v.1) = deriv u.1 + deriv v.1 :=
      funext fun t ↦ deriv_add (hu1 t) (hv1 t)
    rw [hd1, deriv_add (hu2 x) (hv2 x)]
    ring
  map_smul' c u := by
    have hu_cd : ContDiff ℝ 2 u.1 := (mem_C2Fun1D_iff u.1).mp u.2
    have hu1 : Differentiable ℝ u.1 := hu_cd.differentiable two_ne_zero
    have hu2 : Differentiable ℝ (deriv u.1) :=
      (ContDiff.deriv' (n := 1) hu_cd).differentiable one_ne_zero
    ext x
    change -deriv (deriv (c • u.1)) x - κ ^ 2 * (c * u.1 x) =
      c * (-deriv (deriv u.1) x - κ ^ 2 * u.1 x)
    have hd1 : deriv (c • u.1) = c • deriv u.1 :=
      funext fun t ↦ deriv_const_smul c (hu1 t)
    rw [hd1, deriv_const_smul c (hu2 x)]
    simp only [smul_eq_mul]
    ring

/-- Linear boundary trace operator `B u = (u(0), u(1))` on `C2Fun1D`. -/
def dirichlet1DBoundary : C2Fun1D →ₗ[ℝ] ℝ × ℝ where
  toFun u := (u.1 0, u.1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear boundary lift `uBar(x) = x` viewed as an element of `C2Fun1D`. -/
def helmholtzBoundaryLiftC2 : C2Fun1D :=
  ⟨helmholtzBoundaryLift, (mem_C2Fun1D_iff _).mpr contDiff_id⟩

/-- Multi-level lifted residual telescoping and boundary-value preservation for the 1D Helmholtz
BVP (`Section 5.3`): if each homogeneous correction `uTilde i ∈ C2Fun1D` vanishes at `0` and `1`,
then `liftedMultiLevelApprox helmholtzBoundaryLiftC2 μ uTilde L` satisfies the inhomogeneous
Dirichlet conditions `(0, 1)` and its PDE residual telescopes onto the lifted level residual
with source `x ↦ κ² x`. -/
theorem helmholtz_liftedMultiLevelApprox_spec (κ : ℝ) (μ : ℕ → ℝ) (uTilde : ℕ → C2Fun1D)
    {L : ℕ} (hμ : ∀ i ≤ L, μ i ≠ 0)
    (hB : ∀ i ≤ L, dirichlet1DBoundary (uTilde i) = (0, 0)) :
    dirichlet1DBoundary (liftedMultiLevelApprox helmholtzBoundaryLiftC2 μ uTilde L) = (0, 1) ∧
      pinnResidual (helmholtzOp1D κ) 0
        (liftedMultiLevelApprox helmholtzBoundaryLiftC2 μ uTilde L) =
        (scaleProd μ L)⁻¹ •
          levelResidual (helmholtzOp1D κ) (fun x ↦ κ ^ 2 * x) μ uTilde L := by
  have hlift_b : dirichlet1DBoundary helmholtzBoundaryLiftC2 = (0, 1) := rfl
  have hlift_src : (0 : ℝ → ℝ) - helmholtzOp1D κ helmholtzBoundaryLiftC2 = fun x ↦ κ ^ 2 * x := by
    ext x
    change 0 - (-deriv (deriv id) x - κ ^ 2 * x) = κ ^ 2 * x
    have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [hd1, deriv_const]
    ring
  refine ⟨(boundary_liftedMultiLevelApprox_eq dirichlet1DBoundary
      helmholtzBoundaryLiftC2 μ uTilde hB).trans hlift_b, ?_⟩
  rw [pinnResidual_liftedMultiLevelApprox_eq (helmholtzOp1D κ) 0
    helmholtzBoundaryLiftC2 μ uTilde hμ, hlift_src]

/-- Per-level scalar parameter counts `[165, 447, 1129, 165]` for the four-level sine-Fourier
networks in Table 4 (`Section 5.3`, `κ = √9200`, `d = 1`, `n = 1`, `(N₁, M) ∈ {(10, 5), (20, 7),
(40, 9), (10, 5)}`). -/
def helmholtzLevelParams : List ℕ :=
  [hiddenWidthsParamCount (2 * 5 * 1) [10] 5,
   hiddenWidthsParamCount (2 * 7 * 1) [20] 7,
   hiddenWidthsParamCount (2 * 9 * 1) [40] 9,
   hiddenWidthsParamCount (2 * 5 * 1) [10] 5]

/-- Verification of the per-level parameter counts `[165, 447, 1129, 165]` in Table 4. -/
theorem helmholtzLevelParams_eq :
    helmholtzLevelParams = [165, 447, 1129, 165] := by
  decide

/-- Total parameter count `1906` across the four levels in Table 4 (`Section 5.3`). -/
theorem helmholtzTotalParams_eq :
    helmholtzLevelParams.sum = 1906 := by
  decide

end HelmholtzProblem

end Papers.arxiv_2308_11503
