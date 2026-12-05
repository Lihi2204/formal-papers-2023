module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E
   da Luz, "Asymmetric space-dependent systems: Partial stabilization through the addition of
   noise and exact solutions for a class of nonlinear Langevin equations",
   arXiv:2303.03188 (v1), https://arxiv.org/abs/2303.03188. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03188.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Exact Solutions for `μ = 2` and Concrete Stochastic Models

Formalization of Section 3.2 (`μ = 2`, Eqs. `eqSol2a`–`eqSol2d`) and Section 4 (`sec:examples-1`
and `sec:example-mu2`, Eqs. `eqPDF2`–`eqAp25`) of K. S. Fa, C.-L. Ho, Y. B. Matos, and
M. G. E. da Luz, *"Asymmetric space-dependent systems through stochastic noise: Partial
stabilization and exact solutions for a class of nonlinear Langevin equations"*,
`arXiv:2303.03188v1`.

## Main results

- `fokkerPlanckRhs_mu_two_eq`: rewrite of the Fokker-Planck operator for `μ = 2` in terms of
  `H(x) = |G(x)| D(x)` (Eq. `eqSol2a`).
- `changeOfVariables_mu_two`: transformation of the `μ = 2` Fokker-Planck operator to the
  constant-coefficient advection-diffusion operator in `x^*(x)` (Eqs. `eq2y`, `eqSol2b`).
- `muTwoPdf_solves_fokkerPlanck`, `muTwoPdf_drift_translation`, `muTwoPdf_eq_zero_a_translate`:
  verification that the shifted Gaussian in `x^*(x)` solves the `μ = 2` Fokker-Planck PDE and
  its drift-translation symmetry (Eqs. `eqSol2c`, `eqSol2d`).
- `unitDiffusion_pdf_and_moments`, `symmetricUnit_pdf_and_moments`, `symmetricUnit_odd_moment_zero`,
  `symmetricUnit_second_moment_scaling`: specialization `D(x) = 1`, `G(x) = x` for `μ ≠ 2`,
  symmetric reduction `a = 0`, vanishing odd moments, and `t^{2 / (2 - μ)}` anomalous diffusion
  scaling (Eqs. `eqPDF2`, `eqAS3`, `eqPDF3`, `eqAS1D4`).
- `prescriptionPdf_ito_eq_symmetricUnit`, `prescriptionMoment_ito_eq`: coincidence of the
  `λ`-prescription PDF and even moments at `λ = 0` (Ito prescription) with the `a = 0`
  unit-diffusion solution (Eqs. `eqPDF4`, `eqPDF5`).
- `brownianLoadForce_example`: recovery and unit normalization of the Brownian motion with load
  force density for `H(x) = √h` (Eq. `eqMod2a0`).
- `sakanoue_relations`, `sakanoue_boundary_limits`, `sakanoue_integral_eq_one`: differential
  identities, boundary asymptotics at `β = 0` vs. `α, β > 0`, and unit normalization on `(0, K)`
  for the Sakanoue generalized logistic population growth model (Eqs. `eqMod2a`–`eqAp25`).

## Source correspondence

Corresponds to `Langevin_KHML.tex` (Section 3.2 and Section 4).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2303_03188

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3.2: Exact Solutions for `μ = 2` -/

private lemma eventually_signReal_const {G : ℝ → ℝ} {x : ℝ}
    (hGc : ContinuousAt G x) (hGx : G x ≠ 0) :
    ∀ᶠ y in 𝓝 x, signReal (G y) = signReal (G x) := by
  rcases lt_trichotomy (G x) 0 with hneg | heq | hpos
  · filter_upwards [hGc.eventually (Iio_mem_nhds hneg)] with y hy
    rw [signReal_of_neg hy, signReal_of_neg hneg]
  · exact absurd heq hGx
  · filter_upwards [hGc.eventually (Ioi_mem_nhds hpos)] with y hy
    rw [signReal_of_pos hy, signReal_of_pos hpos]

private lemma eventually_abs_contDiffAt {G : ℝ → ℝ} {x : ℝ}
    (hGs : ContDiffAt ℝ 2 G x) (hGx : G x ≠ 0) : ContDiffAt ℝ 2 (fun y ↦ |G y|) x := by
  rcases lt_trichotomy (G x) 0 with hneg | heq | hpos
  · exact hGs.neg.congr_of_eventuallyEq
      (by filter_upwards [hGs.continuousAt.eventually (Iio_mem_nhds hneg)] with y hy
          exact abs_of_neg hy)
  · exact absurd heq hGx
  · exact hGs.congr_of_eventuallyEq
      (by filter_upwards [hGs.continuousAt.eventually (Ioi_mem_nhds hpos)] with y hy
          exact abs_of_pos hy)

private lemma contDiffAt_two_of_eventually_hasDerivAt {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (hg : ContDiffAt ℝ 1 g x) :
    ContDiffAt ℝ 2 f x := by
  obtain ⟨u, hfu, hu_open, hxu⟩ := eventually_nhds_iff.mp hf
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fun y ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (g y),
      ⟨u, hu_open.mem_nhds hxu, fun y hy ↦ (hfu y hy).hasFDerivAt⟩,
      contDiffAt_const.smulRight hg⟩

private lemma contDiffAt_of_eventually_hasDerivAt_inv {G D : ℝ → ℝ} {x : ℝ}
    (hG_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt G (1 / D y) y)
    (hD_smooth : ContDiffAt ℝ 2 D x) (hDx : D x ≠ 0) : ContDiffAt ℝ 2 G x :=
  contDiffAt_two_of_eventually_hasDerivAt hG_deriv
    (contDiffAt_const.div (hD_smooth.of_le (m := 1) (by norm_num)) hDx)

private lemma eventually_differentiableAt_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono
    fun _ hy ↦ hy.differentiableAt one_ne_zero

private lemma hasDerivAt_muTwoH {D G : ℝ → ℝ} {y : ℝ}
    (hGy : G y ≠ 0) (hDy : D y ≠ 0) (hG : HasDerivAt G (1 / D y) y)
    (hD : DifferentiableAt ℝ D y) :
    HasDerivAt (muTwoH D G) (signReal (G y) + |G y| * deriv D y) y := by
  have habs : HasDerivAt (fun w ↦ |G w|) (signReal (G y) * (1 / D y)) y :=
    (hasDerivAt_abs_of_ne_zero hGy).comp y hG
  have hmul : HasDerivAt (fun w ↦ |G w| * D w)
      ((signReal (G y) * (1 / D y)) * D y + |G y| * deriv D y) y := habs.mul hD.hasDerivAt
  have hsimp : (signReal (G y) * (1 / D y)) * D y + |G y| * deriv D y =
      signReal (G y) + |G y| * deriv D y := by field_simp [hDy]
  rw [hsimp] at hmul
  exact hmul.congr_of_eventuallyEq (EventuallyEq.of_eq (funext (muTwoH_apply D G)))

/-- Rewrite of the Fokker-Planck right-hand side for `μ = 2` in terms of `H(x) = |G(x)| D(x)`
(Section 3.2, Eq. `eqSol2a`). -/
theorem fokkerPlanckRhs_mu_two_eq (a b : ℝ) (D G : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hGx : G x ≠ 0) (hDx : D x ≠ 0)
    (hG_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt G (1 / D y) y)
    (hD_smooth : ContDiffAt ℝ 2 D x)
    (hρ_smooth : ContDiffAt ℝ 2 (fun w ↦ ρ w t) x) :
    fokkerPlanckRhs a b 2 D G ρ x t =
      -deriv (fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) x +
        b * deriv (fun y ↦ muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y) x := by
  have hGs := contDiffAt_of_eventually_hasDerivAt_inv hG_deriv hD_smooth hDx
  have habsG := eventually_abs_contDiffAt hGs hGx
  have hHs : ContDiffAt ℝ 2 (muTwoH D G) x := by
    rw [show muTwoH D G = fun y ↦ |G y| * D y from funext (muTwoH_apply D G)]
    exact habsG.mul hD_smooth
  have hsign_ev := eventually_signReal_const hGs.continuousAt hGx
  have hGy_ev := hGs.continuousAt.eventually_ne hGx
  have hDy_ev := hD_smooth.continuousAt.eventually_ne hDx
  have hD_diff_ev := eventually_differentiableAt_of_contDiffAt hD_smooth
  have hρ_diff_ev := eventually_differentiableAt_of_contDiffAt hρ_smooth
  have hH_diff_ev := eventually_differentiableAt_of_contDiffAt hHs
  have h_inner_ev :
      (fun y ↦ -stratonovichDrift a b 2 D G y * ρ y t +
        deriv (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) y) =ᶠ[𝓝 x]
      (fun y ↦ -(a - b * signReal (G y)) * muTwoH D G y * ρ y t +
        b * (muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y)) := by
    filter_upwards [hGy_ev, hDy_ev, hG_deriv, hD_diff_ev, hρ_diff_ev, hH_diff_ev] with
      y hGy hDy hG hD hρ hH
    have hH_deriv := (hasDerivAt_muTwoH hGy hDy hG hD).deriv
    have hdiff_eq : (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) =
        fun w ↦ b * (muTwoH D G w) ^ 2 * ρ w t := by
      ext w; simp only [diffusionCoeff_apply, muTwoH_apply, Real.rpow_two]; ring
    have hd1 : HasDerivAt (fun w ↦ muTwoH D G w * ρ w t)
        (deriv (muTwoH D G) y * ρ y t + muTwoH D G y * deriv (fun w ↦ ρ w t) y) y :=
      hH.hasDerivAt.mul hρ.hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ b * (muTwoH D G w) ^ 2 * ρ w t)
        ((b * (2 * muTwoH D G y ^ 1 * deriv (muTwoH D G) y)) * ρ y t +
          b * (muTwoH D G y) ^ 2 * deriv (fun w ↦ ρ w t) y) y :=
      ((hH.hasDerivAt.pow 2).const_mul b).mul hρ.hasDerivAt
    rw [hdiff_eq, hd1.deriv, hd2.deriv, hH_deriv]
    simp only [stratonovichDrift_apply, muTwoH_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.rpow_two, pow_one]
    ring
  have h1 : DifferentiableAt ℝ (fun y ↦ stratonovichDrift a b 2 D G y * ρ y t) x := by
    have hD' : ContDiffAt ℝ 1 (deriv D) x := hD_smooth.derivWithin (m := 1) (by norm_num)
    have hst : ContDiffAt ℝ 1 (stratonovichDrift a b 2 D G) x := by
      have h_eq : stratonovichDrift a b 2 D G = fun y ↦
          (a * |G y| + b * |G y| ^ 2 * deriv D y) * D y := by
        ext y; simp only [stratonovichDrift_apply, show (2 : ℝ) - 1 = 1 by norm_num,
          Real.rpow_one, Real.rpow_two]
      rw [h_eq]
      have habs1 := habsG.of_le (m := 1) (by norm_num)
      have hD1 := hD_smooth.of_le (m := 1) (by norm_num)
      exact (((contDiffAt_const.mul habs1).add
        ((contDiffAt_const.mul (habs1.pow 2)).mul hD')).mul hD1)
    exact (hst.mul (hρ_smooth.of_le (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun y ↦ deriv (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) y) x := by
    have hprod : ContDiffAt ℝ 2 (fun w ↦ b * (muTwoH D G w) ^ 2 * ρ w t) x :=
      (contDiffAt_const.mul (hHs.pow 2)).mul hρ_smooth
    have hderiv_s := hprod.derivWithin (m := 1) (by norm_num)
    have hdiff_eq : (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) =
        fun w ↦ b * (muTwoH D G w) ^ 2 * ρ w t := by
      ext w; simp only [diffusionCoeff_apply, muTwoH_apply, Real.rpow_two]; ring
    rw [hdiff_eq]
    exact hderiv_s.differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℝ (fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) x := by
    have h_ev : (fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) =ᶠ[𝓝 x]
        fun y ↦ (a - b * signReal (G x)) * muTwoH D G y * ρ y t :=
      hsign_ev.mono fun y hy ↦ by dsimp only; rw [hy]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h_ev
    exact (((contDiffAt_const (c := a - b * signReal (G x))).mul
      (hHs.of_le (m := 1) (by norm_num))).mul
      (hρ_smooth.of_le (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have h4 : DifferentiableAt ℝ
      (fun y ↦ muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y) x :=
    ((hHs.of_le (m := 1) (by norm_num)).mul
      ((hHs.mul hρ_smooth).derivWithin (m := 1) (by norm_num))).differentiableAt one_ne_zero
  simp only [fokkerPlanckRhs_apply]
  have h_lhs : -deriv (fun y ↦ stratonovichDrift a b 2 D G y * ρ y t) x +
      deriv (deriv (fun y ↦ diffusionCoeff b 2 D G y * ρ y t)) x =
      deriv (fun y ↦ -stratonovichDrift a b 2 D G y * ρ y t +
        deriv (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) y) x := by
    have hsum := h1.hasDerivAt.neg.add h2.hasDerivAt
    have hfn : ((-fun y ↦ stratonovichDrift a b 2 D G y * ρ y t) +
        fun y ↦ deriv (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) y) =
        fun y ↦ -stratonovichDrift a b 2 D G y * ρ y t +
          deriv (fun w ↦ diffusionCoeff b 2 D G w * ρ w t) y := by
      ext y; simp only [Pi.add_apply, Pi.neg_apply]; ring
    rw [← hsum.deriv, hfn]
  have h_rhs : -deriv (fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) x +
      b * deriv (fun y ↦ muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y) x =
      deriv (fun y ↦ -(a - b * signReal (G y)) * muTwoH D G y * ρ y t +
        b * (muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y)) x := by
    have hsum := h3.hasDerivAt.neg.add (h4.hasDerivAt.const_mul b)
    have hfn : ((-fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) +
        fun y ↦ b * (muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y)) =
        fun y ↦ -(a - b * signReal (G y)) * muTwoH D G y * ρ y t +
          b * (muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y) := by
      ext y; simp only [Pi.add_apply, Pi.neg_apply]; ring
    rw [← hsum.deriv, hfn]
  rw [h_lhs, h_rhs, h_inner_ev.deriv_eq]

/-- Change of variables `dx^* / dx = 1 / H(x)`, `ρ^*(x^*, t) = H(x) ρ(x, t)` reducing the `μ = 2`
Fokker-Planck operator to a constant-coefficient advection-diffusion operator (Section 3.2,
Eqs. `eq2y` and `eqSol2b`). -/
theorem changeOfVariables_mu_two (a b s : ℝ) (D G xStar : ℝ → ℝ) (ρ ρStar : ℝ → ℝ → ℝ)
    (x t : ℝ) (hGx : G x ≠ 0) (hDx : D x ≠ 0)
    (hG_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt G (1 / D y) y)
    (hD_smooth : ContDiffAt ℝ 2 D x)
    (hsign : ∀ᶠ y in 𝓝 x, signReal (G y) = s)
    (hxStar_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt xStar (1 / muTwoH D G y) y)
    (hρStar_smooth : ContDiffAt ℝ 2 (fun u ↦ ρStar u t) (xStar x))
    (hρ_eq : ∀ᶠ y in 𝓝 x, ρ y t = ρStar (xStar y) t / muTwoH D G y) :
    fokkerPlanckRhs a b 2 D G ρ x t =
      (-(a - b * s) * deriv (fun y ↦ ρStar y t) (xStar x) +
        b * deriv (deriv (fun y ↦ ρStar y t)) (xStar x)) / muTwoH D G x := by
  have hGs := contDiffAt_of_eventually_hasDerivAt_inv hG_deriv hD_smooth hDx
  have habsG := eventually_abs_contDiffAt hGs hGx
  have hHs : ContDiffAt ℝ 2 (muTwoH D G) x := by
    rw [show muTwoH D G = fun y ↦ |G y| * D y from funext (muTwoH_apply D G)]
    exact habsG.mul hD_smooth
  have hHx : muTwoH D G x ≠ 0 := by
    simp only [muTwoH_apply, ne_eq, mul_eq_zero, abs_eq_zero]
    exact not_or.mpr ⟨hGx, hDx⟩
  have hHy_ev := hHs.continuousAt.eventually_ne hHx
  have hxStar_s := contDiffAt_two_of_eventually_hasDerivAt hxStar_deriv
    (contDiffAt_const.div (hHs.of_le (m := 1) (by norm_num)) hHx)
  have hρ_smooth : ContDiffAt ℝ 2 (fun y ↦ ρ y t) x :=
    ((hρStar_smooth.comp x hxStar_s).div hHs hHx).congr_of_eventuallyEq hρ_eq
  rw [fokkerPlanckRhs_mu_two_eq a b D G ρ x t hGx hDx hG_deriv hD_smooth hρ_smooth]
  have hρStar_diff_ev := eventually_differentiableAt_of_contDiffAt hρStar_smooth
  have hρStar_comp_ev := hxStar_s.continuousAt.eventually hρStar_diff_ev
  have h_prod_ev : (fun y ↦ muTwoH D G y * ρ y t) =ᶠ[𝓝 x] (fun y ↦ ρStar (xStar y) t) := by
    filter_upwards [hHy_ev, hρ_eq] with y hHy hρy; rw [hρy, mul_div_cancel₀ _ hHy]
  have h_term1_ev : (fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) =ᶠ[𝓝 x]
      (fun y ↦ (a - b * s) * ρStar (xStar y) t) := by
    filter_upwards [hsign, h_prod_ev] with y hs hp; rw [hs, mul_assoc, hp]
  have hd1 : HasDerivAt (fun y ↦ (a - b * s) * ρStar (xStar y) t)
      ((a - b * s) * (deriv (fun u ↦ ρStar u t) (xStar x) * (1 / muTwoH D G x))) x :=
    ((hρStar_diff_ev.self_of_nhds.hasDerivAt).comp x hxStar_deriv.self_of_nhds).const_mul _
  have h_deriv1 : deriv (fun y ↦ (a - b * signReal (G y)) * muTwoH D G y * ρ y t) x =
      (a - b * s) * deriv (fun u ↦ ρStar u t) (xStar x) / muTwoH D G x := by
    rw [h_term1_ev.deriv_eq, hd1.deriv]; ring
  have h_inner_deriv_ev : (fun y ↦ muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y) =ᶠ[𝓝 x]
      (fun y ↦ deriv (fun u ↦ ρStar u t) (xStar y)) := by
    obtain ⟨U, hU_prop, hU_open, hxU⟩ := eventually_nhds_iff.mp (hHy_ev.and hρ_eq)
    filter_upwards [hHy_ev, hxStar_deriv, hρStar_comp_ev, hU_open.mem_nhds hxU] with
      y hHy hxS hρS hyU
    have hloc : (fun w ↦ muTwoH D G w * ρ w t) =ᶠ[𝓝 y] (fun w ↦ ρStar (xStar w) t) := by
      filter_upwards [hU_open.mem_nhds hyU] with w hw
      obtain ⟨hHw, hρw⟩ := hU_prop w hw
      rw [hρw, mul_div_cancel₀ _ hHw]
    have hc : HasDerivAt (fun w ↦ ρStar (xStar w) t)
        (deriv (fun u ↦ ρStar u t) (xStar y) * (1 / muTwoH D G y)) y :=
      hρS.hasDerivAt.comp y hxS
    rw [hloc.deriv_eq, hc.deriv]
    field_simp [hHy]
  have hd2_u : DifferentiableAt ℝ (deriv (fun u ↦ ρStar u t)) (xStar x) :=
    (hρStar_smooth.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hd2 : HasDerivAt (fun y ↦ deriv (fun u ↦ ρStar u t) (xStar y))
      (deriv (deriv (fun u ↦ ρStar u t)) (xStar x) * (1 / muTwoH D G x)) x :=
    hd2_u.hasDerivAt.comp x hxStar_deriv.self_of_nhds
  have h_deriv2 : deriv (fun y ↦ muTwoH D G y * deriv (fun w ↦ muTwoH D G w * ρ w t) y) x =
      deriv (deriv (fun u ↦ ρStar u t)) (xStar x) / muTwoH D G x := by
    rw [h_inner_deriv_ev.deriv_eq, hd2.deriv]; ring
  rw [h_deriv1, h_deriv2]; ring

private noncomputable def heatKernel1D (b C x0Star v u τ : ℝ) : ℝ :=
  C / Real.sqrt (4 * Real.pi * b * τ) * Real.exp (-(u - x0Star - v * τ) ^ 2 / (4 * b * τ))

private lemma heatKernel1D_contDiffAt_space (b C x0Star v u t : ℝ) :
    ContDiffAt ℝ 2 (fun w ↦ heatKernel1D b C x0Star v w t) u := by
  unfold heatKernel1D
  have hpoly : ContDiff ℝ 2 (fun w : ℝ ↦ -(w - x0Star - v * t) ^ 2 / (4 * b * t)) :=
    (((contDiff_id.sub contDiff_const).sub contDiff_const).pow 2).neg.div_const _
  exact contDiffAt_const.mul hpoly.contDiffAt.exp

private lemma heatKernel1D_solves_pde {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (C x0Star v u : ℝ) :
    deriv (fun τ ↦ heatKernel1D b C x0Star v u τ) t =
      -v * deriv (fun w ↦ heatKernel1D b C x0Star v w t) u +
        b * deriv (deriv (fun w ↦ heatKernel1D b C x0Star v w t)) u := by
  have hpi : (0 : ℝ) < 4 * Real.pi * b * t := by positivity
  have hsq_ne : Real.sqrt (4 * Real.pi * b * t) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsq_sq : Real.sqrt (4 * Real.pi * b * t) ^ 2 = 4 * Real.pi * b * t := Real.sq_sqrt hpi.le
  have hbt_ne : 4 * b * t ≠ 0 := by positivity
  have h_dx : ∀ w : ℝ, HasDerivAt (fun z ↦ heatKernel1D b C x0Star v z t)
      (heatKernel1D b C x0Star v w t * (-(w - x0Star - v * t) / (2 * b * t))) w := by
    intro w
    have hq : HasDerivAt (fun z ↦ -(z - x0Star - v * t) ^ 2 / (4 * b * t))
        (-(2 * (w - x0Star - v * t) ^ 1 * 1) / (4 * b * t)) w :=
      ((((hasDerivAt_id' w).sub_const x0Star).sub_const (v * t)).pow 2).neg.div_const (4 * b * t)
    refine (((Real.hasDerivAt_exp _).comp w hq).const_mul
      (C / Real.sqrt (4 * Real.pi * b * t))).congr_deriv ?_
    unfold heatKernel1D; field_simp [hbt_ne]; ring
  have h_dxx : HasDerivAt (deriv (fun z ↦ heatKernel1D b C x0Star v z t))
      (heatKernel1D b C x0Star v u t *
        ((u - x0Star - v * t) ^ 2 / (4 * b ^ 2 * t ^ 2) - 1 / (2 * b * t))) u := by
    rw [show deriv (fun z ↦ heatKernel1D b C x0Star v z t) =
      fun w ↦ heatKernel1D b C x0Star v w t * (-(w - x0Star - v * t) / (2 * b * t)) from
        funext fun w ↦ (h_dx w).deriv]
    have hlin : HasDerivAt (fun w ↦ -(w - x0Star - v * t) / (2 * b * t)) (-1 / (2 * b * t)) u :=
      (((hasDerivAt_id' u).sub_const x0Star).sub_const (v * t)).neg.div_const (2 * b * t)
    refine ((h_dx u).mul hlin).congr_deriv ?_
    field_simp [hbt_ne]; ring
  have h_dt : HasDerivAt (fun τ ↦ heatKernel1D b C x0Star v u τ)
      (heatKernel1D b C x0Star v u t *
        (-1 / (2 * t) + v * (u - x0Star - v * t) / (2 * b * t) +
          (u - x0Star - v * t) ^ 2 / (4 * b * t ^ 2))) t := by
    have hlin1 : HasDerivAt (fun τ ↦ 4 * Real.pi * b * τ) (4 * Real.pi * b * 1) t :=
      (hasDerivAt_id' t).const_mul (4 * Real.pi * b)
    have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (4 * Real.pi * b * τ))
        ((4 * Real.pi * b * 1) / (2 * Real.sqrt (4 * Real.pi * b * t))) t :=
      ((Real.hasDerivAt_sqrt hpi.ne').comp t hlin1).congr_deriv (by ring)
    have hpref : HasDerivAt (fun τ ↦ C * (Real.sqrt (4 * Real.pi * b * τ))⁻¹)
        (C * (-((4 * Real.pi * b * 1) / (2 * Real.sqrt (4 * Real.pi * b * t))) /
          Real.sqrt (4 * Real.pi * b * t) ^ 2)) t := (hsqrt.inv hsq_ne).const_mul C
    have hnum : HasDerivAt (fun τ ↦ -(u - x0Star - v * τ) ^ 2)
        (-(2 * (u - x0Star - v * t) ^ 1 * (0 - v * 1))) t :=
      (((hasDerivAt_const t (u - x0Star)).sub ((hasDerivAt_id' t).const_mul v)).pow 2).neg
    have hden : HasDerivAt (fun τ ↦ 4 * b * τ) (4 * b * 1) t :=
      (hasDerivAt_id' t).const_mul (4 * b)
    have hprod := hpref.mul ((Real.hasDerivAt_exp _).comp t (hnum.div hden hbt_ne))
    have h_eq : (fun τ ↦ heatKernel1D b C x0Star v u τ) =
        (fun τ ↦ C * (Real.sqrt (4 * Real.pi * b * τ))⁻¹) *
          (Real.exp ∘ ((fun τ ↦ -(u - x0Star - v * τ) ^ 2) / fun τ ↦ 4 * b * τ)) := by
      ext τ; simp [heatKernel1D, div_eq_mul_inv]
    rw [h_eq]
    refine hprod.congr_deriv ?_
    simp only [heatKernel1D, Pi.div_apply, Function.comp_apply, pow_one, mul_one, zero_sub]
    have h1 : -((4 * Real.pi * b) / (2 * Real.sqrt (4 * Real.pi * b * t))) /
        Real.sqrt (4 * Real.pi * b * t) ^ 2 =
        -(1 / (2 * t)) * (Real.sqrt (4 * Real.pi * b * t))⁻¹ := by
      rw [hsq_sq]; field_simp [hsq_ne, hpi.ne', ht.ne']
    rw [h1]; field_simp [hbt_ne, ht.ne']; ring
  rw [h_dt.deriv, (h_dx u).deriv, h_dxx.deriv]; field_simp [hbt_ne, ht.ne']; ring

/-- The shifted Gaussian `muTwoPdf` solves the `μ = 2` Fokker-Planck PDE (Section 3.2,
Eq. `eqSol2c`). -/
theorem muTwoPdf_solves_fokkerPlanck (a b C x0Star : ℝ) (D G xStar : ℝ → ℝ) (x t : ℝ)
    (hb : 0 < b) (ht : 0 < t) (hGx : G x ≠ 0) (hDx : D x ≠ 0)
    (hG_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt G (1 / D y) y)
    (hD_smooth : ContDiffAt ℝ 2 D x)
    (hxStar_deriv : ∀ᶠ y in 𝓝 x, HasDerivAt xStar (1 / muTwoH D G y) y) :
    deriv (muTwoPdf a b C x0Star D G xStar x) t =
      fokkerPlanckRhs a b 2 D G (muTwoPdf a b C x0Star D G xStar) x t := by
  have hGs := contDiffAt_of_eventually_hasDerivAt_inv hG_deriv hD_smooth hDx
  have hsign := eventually_signReal_const hGs.continuousAt hGx
  set s := signReal (G x)
  set v := a - b * s
  have h_cov := changeOfVariables_mu_two a b s D G xStar
    (muTwoPdf a b C x0Star D G xStar) (heatKernel1D b C x0Star v) x t
    hGx hDx hG_deriv hD_smooth hsign hxStar_deriv
    (heatKernel1D_contDiffAt_space b C x0Star v (xStar x) t)
    (by filter_upwards [hsign] with y hy; simp only [muTwoPdf_apply, heatKernel1D, hy, s, v]; ring)
  rw [h_cov, ← heatKernel1D_solves_pde hb ht C x0Star v (xStar x)]
  have h_time_fn : muTwoPdf a b C x0Star D G xStar x =
      fun τ ↦ (muTwoH D G x)⁻¹ * heatKernel1D b C x0Star v (xStar x) τ := by
    ext τ; simp only [muTwoPdf_apply, heatKernel1D, s, v]; ring
  rw [h_time_fn, deriv_const_mul_field, div_eq_inv_mul]

/-- Drift-translation symmetry of `muTwoPdf`: translating `x^*(x)` by `-(a - b sign(G(x))) t`
maps the zero-effective-drift Gaussian kernel to Eq. `eqSol2c` (Section 3.2, Eq. `eqSol2d`). -/
theorem muTwoPdf_drift_translation (a b C x0Star : ℝ) (D G xStar : ℝ → ℝ) (x t : ℝ) :
    muTwoPdf a b C x0Star D G xStar x t =
      C / (Real.sqrt (4 * Real.pi * b * t) * muTwoH D G x) *
        Real.exp (-((xStar x - (a - b * signReal (G x)) * t) - x0Star) ^ 2 / (4 * b * t)) := by
  simp only [muTwoPdf_apply]; ring_nf

/-- Translating `x^*(x)` by `-a t` relates `muTwoPdf` with drift `a` to `muTwoPdf` with `a = 0`
(Section 3.2, Eq. `eqSol2d`). -/
theorem muTwoPdf_eq_zero_a_translate (a b C x0Star : ℝ) (D G xStar : ℝ → ℝ) (x t : ℝ) :
    muTwoPdf a b C x0Star D G xStar x t =
      muTwoPdf 0 b C x0Star D G (fun y ↦ xStar y - a * t) x t := by
  simp only [muTwoPdf_apply]; ring_nf

/-! ### Section 4.1: Unit Diffusion `D(x) = 1`, `G(x) = x` (`μ ≠ 2`) -/

/-- Specialization of `similarityPdf` to `D(x) = 1` and `G(x) = x` (Section 4.1, Eq. `eqPDF2`). -/
theorem unitDiffusion_pdf_and_moments (a b μ C x t : ℝ) :
    similarityPdf a b μ C (fun _ ↦ 1) id x t = unitDiffusionPdf a b μ C x t := by
  simp [similarityPdf_apply, unitDiffusionPdf_apply]

/-- Symmetric specialization `a = 0` for `D(x) = 1`, `G(x) = x` (Section 4.1, Eqs. `eqPDF3` and
`eqAS1D4`). -/
theorem symmetricUnit_pdf_and_moments (b μ C0 x t : ℝ) (n : ℕ) :
    unitDiffusionPdf 0 b μ (similarityNormConst 0 b μ) x t = symmetricUnitPdf b μ x t ∧
      generalizedMomentFormula 0 b μ C0 t n =
        C0 * |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1) / (2 - μ)) *
          Real.Gamma (((n : ℝ) + 1 - μ) / (2 - μ)) *
          ((-1 : ℝ) ^ n + 1) * t ^ ((n : ℝ) / (2 - μ)) := by
  constructor
  · simp only [unitDiffusionPdf_apply, symmetricUnitPdf_apply, similarityNormConst_def,
      zero_div, zero_mul, zero_sub, add_zero, neg_zero, Real.rpow_zero, one_mul]; ring
  · simp only [generalizedMomentFormula_def, zero_div, sub_zero, mul_zero,
      Real.rpow_zero, one_mul, add_zero]; ring

/-- Odd moments of the symmetric unit-diffusion PDF vanish identically (Section 4.1,
Eq. `eqAS1D4`). -/
theorem symmetricUnit_odd_moment_zero (b μ C0 t : ℝ) {n : ℕ} (hn : Odd n) :
    generalizedMomentFormula 0 b μ C0 t n = 0 := by
  rw [(symmetricUnit_pdf_and_moments b μ C0 0 t n).2, hn.neg_one_pow]; ring

/-- Second-moment anomalous diffusion scaling `⟨x^2⟩ ∝ t^{2 / (2 - μ)}` for the symmetric
unit-diffusion model (Section 4.1, Eq. `eqAS1D4`). -/
theorem symmetricUnit_second_moment_scaling (b μ C0 t : ℝ) :
    generalizedMomentFormula 0 b μ C0 t 2 =
      (2 * C0 * |2 - μ| * (b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) *
        Real.Gamma ((3 - μ) / (2 - μ))) * t ^ ((2 : ℝ) / (2 - μ)) := by
  rw [(symmetricUnit_pdf_and_moments b μ C0 0 t 2).2]
  simp only [Nat.cast_ofNat]
  norm_num
  left
  ring

/-- At `λ = 0` (Ito prescription), `prescriptionPdf` coincides with `symmetricUnitPdf`
(Section 4.1, Eq. `eqPDF4`). -/
theorem prescriptionPdf_ito_eq_symmetricUnit (b μ x t : ℝ)
    (hb : 0 < b) (hμ : μ ≠ 2) (ht : 0 < t) :
    prescriptionPdf b μ 0 x t = symmetricUnitPdf b μ x t := by
  have habs_pos : 0 < |2 - μ| := abs_pos.mpr (sub_ne_zero.mpr hμ.symm)
  have h2μ_ne : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hb_rpow : (b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) =
      b ^ ((1 : ℝ) / (2 - μ)) * |2 - μ| ^ ((2 : ℝ) / (2 - μ)) := by
    rw [Real.mul_rpow hb.le (sq_nonneg _), ← sq_abs (2 - μ), ← Real.rpow_natCast |2 - μ| 2,
      ← Real.rpow_mul habs_pos.le]
    congr 2; norm_num; ring
  have habs_ratio : |2 - μ| ^ ((2 : ℝ) / (2 - μ)) / |2 - μ| =
      (|2 - μ| ^ (-μ / (2 - μ)))⁻¹ := by
    nth_rw 2 [← Real.rpow_one |2 - μ|]
    rw [← Real.rpow_sub habs_pos, ← Real.rpow_neg habs_pos.le]
    congr 1; field_simp [h2μ_ne]; ring
  have hbt_rpow : (b * t) ^ ((1 - μ) / (2 - μ)) =
      b ^ ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ)) := Real.mul_rpow hb.le ht.le
  have hb_ratio : b ^ ((1 : ℝ) / (2 - μ)) / b = (b ^ ((1 - μ) / (2 - μ)))⁻¹ := by
    nth_rw 2 [← Real.rpow_one b]
    rw [← Real.rpow_sub hb, ← Real.rpow_neg hb.le]
    congr 1; field_simp [h2μ_ne]; ring
  simp only [prescriptionPdf_apply, symmetricUnitPdf_apply]
  have h1 : -(1 - (0 : ℝ)) * μ = -μ := by ring
  have h2 : -(1 - 2 * (0 : ℝ)) * μ / (2 - μ) = -μ / (2 - μ) := by ring
  have h3 : (1 - (1 - (0 : ℝ)) * μ) / (2 - μ) = (1 - μ) / (2 - μ) := by ring
  rw [h1, h2, h3, hb_rpow, hbt_rpow]
  calc |x| ^ (-μ) / (2 * |2 - μ| ^ (-μ / (2 - μ)) * Real.Gamma ((1 - μ) / (2 - μ)) *
          (b ^ ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ)))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t))
      = (|2 - μ| ^ (-μ / (2 - μ)))⁻¹ * (b ^ ((1 - μ) / (2 - μ)))⁻¹ * |x| ^ (-μ) /
          (2 * Real.Gamma ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by ring
    _ = (|2 - μ| ^ ((2 : ℝ) / (2 - μ)) / |2 - μ|) * (b ^ ((1 : ℝ) / (2 - μ)) / b) * |x| ^ (-μ) /
          (2 * Real.Gamma ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by rw [← habs_ratio, ← hb_ratio]
    _ = b ^ ((1 : ℝ) / (2 - μ)) * |2 - μ| ^ ((2 : ℝ) / (2 - μ)) * |x| ^ (-μ) /
          (2 * b * |2 - μ| * Real.Gamma ((1 - μ) / (2 - μ)) * t ^ ((1 - μ) / (2 - μ))) *
        Real.exp (-|x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)) := by ring

/-- At `λ = 0` (Ito prescription) and `Even n`, the generalized moment formula at `a = 0`
coincides with `prescriptionMoment` (Section 4.1, Eq. `eqPDF5`). -/
theorem prescriptionMoment_ito_eq (b μ t : ℝ) {n : ℕ}
    (hb : 0 < b) (hμ : μ ≠ 2) (hn : Even n)
    (hΓ : Real.Gamma ((1 - μ) / (2 - μ)) ≠ 0) :
    generalizedMomentFormula 0 b μ (similarityNormConst 0 b μ) t n =
      prescriptionMoment b μ 0 t n := by
  have h2μ_ne : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have habs_ne : |2 - μ| ≠ 0 := abs_ne_zero.mpr h2μ_ne
  have hB_pos : 0 < b * (2 - μ) ^ 2 := mul_pos hb (sq_pos_of_ne_zero h2μ_ne)
  rw [(symmetricUnit_pdf_and_moments b μ (similarityNormConst 0 b μ) 0 t n).2,
    similarityNormConst_def, prescriptionMoment_def, hn.neg_one_pow]
  have h1 : ((n : ℝ) + 1 - (1 - (0 : ℝ)) * μ) / (2 - μ) = ((n : ℝ) + 1 - μ) / (2 - μ) := by ring
  have h2 : (1 - (1 - (0 : ℝ)) * μ) / (2 - μ) = (1 - μ) / (2 - μ) := by ring
  rw [h1, h2]
  simp only [zero_div, neg_zero, Real.rpow_zero, one_mul, sub_zero, add_zero]
  have hpow : (b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) *
      (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1) / (2 - μ)) =
      (b * (2 - μ) ^ 2) ^ ((n : ℝ) / (2 - μ)) := by
    rw [← Real.rpow_add hB_pos]; congr 1; field_simp [h2μ_ne]; ring
  calc (b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) /
        (|2 - μ| * (Real.Gamma ((1 - μ) / (2 - μ)) + Real.Gamma ((1 - μ) / (2 - μ)))) *
      |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1) / (2 - μ)) *
      Real.Gamma (((n : ℝ) + 1 - μ) / (2 - μ)) * (1 + 1) * t ^ ((n : ℝ) / (2 - μ))
      = ((b * (2 - μ) ^ 2) ^ ((1 : ℝ) / (2 - μ)) *
          (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1) / (2 - μ))) *
          Real.Gamma (((n : ℝ) + 1 - μ) / (2 - μ)) * t ^ ((n : ℝ) / (2 - μ)) /
          Real.Gamma ((1 - μ) / (2 - μ)) := by field_simp [habs_ne, hΓ]
    _ = (b * (2 - μ) ^ 2) ^ ((n : ℝ) / (2 - μ)) *
          Real.Gamma (((n : ℝ) + 1 - μ) / (2 - μ)) * t ^ ((n : ℝ) / (2 - μ)) /
          Real.Gamma ((1 - μ) / (2 - μ)) := by rw [hpow]

/-! ### Section 4.2: Examples for `μ = 2` (Brownian Motion with Load Force & Sakanoue Model) -/

private lemma integral_gaussian_kernel {σ2 : ℝ} (hσ : 0 < σ2) (m : ℝ) :
    ∫ y : ℝ, (1 / Real.sqrt (4 * Real.pi * σ2)) * Real.exp (-(y - m) ^ 2 / (4 * σ2)) = 1 := by
  have h4σ : 0 < 4 * σ2 := by positivity
  have hpi : 0 < 4 * Real.pi * σ2 := by positivity
  have hsq_ne : Real.sqrt (4 * Real.pi * σ2) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hshift : ∫ y : ℝ, Real.exp (-(y - m) ^ 2 / (4 * σ2)) =
      ∫ u : ℝ, Real.exp (-(1 / (4 * σ2)) * u ^ 2) := by
    have himg : (fun u : ℝ ↦ u + m) '' univ = univ := by
      ext y; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨y - m, sub_add_cancel y m⟩
    have hcov := integral_image_eq_integral_abs_deriv_smul
      (f := fun u : ℝ ↦ u + m) (f' := fun _ ↦ 1) (s := univ) MeasurableSet.univ
      (fun u _ ↦ ((hasDerivAt_id u).add_const m).hasDerivWithinAt)
      (fun u₁ _ u₂ _ h ↦ add_right_cancel h)
      (fun y ↦ Real.exp (-(y - m) ^ 2 / (4 * σ2)))
    rw [himg, setIntegral_univ, setIntegral_univ] at hcov
    rw [hcov]
    congr 1 with u
    simp only [abs_one, smul_eq_mul, one_mul, add_sub_cancel_right]; ring_nf
  rw [MeasureTheory.integral_const_mul, hshift, integral_gaussian (1 / (4 * σ2))]
  have hdiv : Real.pi / (1 / (4 * σ2)) = 4 * Real.pi * σ2 := by field_simp [h4σ.ne']
  rw [hdiv, one_div_mul_cancel hsq_ne]

/-- Brownian motion with load force (`H(x) = √h`, `G(x) = exp(x / √h)`,
`D(x) = √h exp(-x / √h)`): differential relations, explicit PDF (Eq. `eqMod2a0`), and unit
normalization on `ℝ` (Section 4.2). -/
theorem brownianLoadForce_example (a b h x0 x t : ℝ)
    (hh : 0 < h) (hb : 0 < b) (ht : 0 < t) :
    let sh := Real.sqrt h
    let G : ℝ → ℝ := fun y ↦ Real.exp (y / sh)
    let D : ℝ → ℝ := fun y ↦ sh * Real.exp (-y / sh)
    let xStar : ℝ → ℝ := fun y ↦ y / sh
    HasDerivAt G (1 / D x) x ∧
      muTwoH D G x = sh ∧
      HasDerivAt xStar (1 / muTwoH D G x) x ∧
      muTwoPdf a b 1 (x0 / sh) D G xStar x t =
        1 / Real.sqrt (4 * Real.pi * b * t * h) *
          Real.exp (-(x - x0 - sh * (a - b) * t) ^ 2 / (4 * b * h * t)) ∧
      ∫ y : ℝ, muTwoPdf a b 1 (x0 / sh) D G xStar y t = 1 := by
  intro sh G D xStar
  have hsh_pos : 0 < sh := Real.sqrt_pos.mpr hh
  have hsh_ne : sh ≠ 0 := hsh_pos.ne'
  have hsh_sq : sh ^ 2 = h := Real.sq_sqrt hh.le
  have hG_pos : ∀ y : ℝ, 0 < G y := fun y ↦ Real.exp_pos (y / sh)
  have hG_deriv : HasDerivAt G (1 / D x) x := by
    have hd := (Real.hasDerivAt_exp (x / sh)).comp x ((hasDerivAt_id' x).div_const sh)
    change HasDerivAt (Real.exp ∘ fun y : ℝ ↦ y / sh) (1 / D x) x
    refine hd.congr_deriv ?_
    simp only [D, one_div, mul_inv, neg_div, Real.exp_neg, inv_inv]; ring
  have hH_eq : ∀ y : ℝ, muTwoH D G y = sh := by
    intro y
    simp only [muTwoH_apply, abs_of_pos (hG_pos y), D, G]
    calc Real.exp (y / sh) * (sh * Real.exp (-y / sh))
        = sh * (Real.exp (y / sh) * Real.exp (-(y / sh))) := by ring_nf
      _ = sh * Real.exp (y / sh + -(y / sh)) := by rw [← Real.exp_add]
      _ = sh := by simp
  have hxStar_deriv : HasDerivAt xStar (1 / muTwoH D G x) x := by
    rw [hH_eq x]; simpa [xStar] using (hasDerivAt_id' x).div_const sh
  have hpdf_eq : ∀ y : ℝ, muTwoPdf a b 1 (x0 / sh) D G xStar y t =
      1 / Real.sqrt (4 * Real.pi * b * t * h) *
        Real.exp (-(y - (x0 + sh * (a - b) * t)) ^ 2 / (4 * b * h * t)) := by
    intro y
    have hsq_mul : Real.sqrt (4 * Real.pi * b * t) * sh =
        Real.sqrt (4 * Real.pi * b * t * h) := by
      simp only [sh]; rw [← Real.sqrt_mul (by positivity)]
    have hexp_arg : -(xStar y - x0 / sh - (a - b * signReal (G y)) * t) ^ 2 / (4 * b * t) =
        -(y - (x0 + sh * (a - b) * t)) ^ 2 / (4 * b * h * t) := by
      rw [signReal_of_pos (hG_pos y)]
      simp only [xStar, mul_one]
      have hlin : y / sh - x0 / sh - (a - b) * t =
          (y - (x0 + sh * (a - b) * t)) / sh := by field_simp [hsh_ne]; ring
      rw [hlin, div_pow, hsh_sq]; field_simp [hh.ne', hb.ne', ht.ne']
    simp only [muTwoPdf_apply, hH_eq y, hsq_mul, hexp_arg]
  refine ⟨hG_deriv, hH_eq x, hxStar_deriv, ?_, ?_⟩
  · rw [hpdf_eq x]; congr 2; ring
  · simp_rw [hpdf_eq]
    have h_int := integral_gaussian_kernel (σ2 := b * t * h) (by positivity)
      (x0 + sh * (a - b) * t)
    simpa only [mul_assoc, mul_comm h t] using h_int

private lemma sakanoue_denom_pos {K α β x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Ioo 0 K) :
    0 < β * K ^ α - (β - α) * x ^ α := by
  have hxα := Real.rpow_lt_rpow hx.1.le hx.2 hα
  have h1 := mul_pos hβ (sub_pos.mpr hxα)
  have h2 := mul_pos hα (Real.rpow_pos_of_pos hx.1 α)
  linarith

private lemma sakanoue_one_sub_pos {K α x : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hx : x ∈ Ioo 0 K) : 0 < 1 - (x / K) ^ α :=
  sub_pos.mpr (Real.rpow_lt_one (div_nonneg hx.1.le hK.le) ((div_lt_one hK).mpr hx.2) hα)

/-- Sakanoue generalized logistic population growth model on `(0, K)`: positivity, `H = |G| D`,
derivatives `G' = 1 / D` and `(x^*)' = 1 / H`, and exact PDF specialization (Section 4.2,
Eqs. `eqMod2a`–`eqAp25`). -/
theorem sakanoue_relations (a b K α β x0Star x t : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ Ioo 0 K) :
    0 < sakanoueG K α β x ∧
      0 < sakanoueD K α β x ∧
      0 < sakanoueH K α β x ∧
      muTwoH (sakanoueD K α β) (sakanoueG K α β) x = sakanoueH K α β x ∧
      HasDerivAt (sakanoueG K α β) (1 / sakanoueD K α β x) x ∧
      HasDerivAt (sakanoueXStar K α β) (1 / sakanoueH K α β x) x ∧
      muTwoPdf a b 1 x0Star (sakanoueD K α β) (sakanoueG K α β)
        (sakanoueXStar K α β) x t = sakanouePdf a b K α β x0Star x t := by
  have hx0 : 0 < x := hx.1
  have hden := sakanoue_denom_pos hα hβ hx
  have h1s := sakanoue_one_sub_pos hK hα hx
  have hxK_pos : 0 < x / K := div_pos hx0 hK
  have hKx_diff : 0 < K ^ α - x ^ α := sub_pos.mpr (Real.rpow_lt_rpow hx0.le hx.2 hα)
  have hKα_ne : K ^ α ≠ 0 := (Real.rpow_pos_of_pos hK α).ne'
  have hKβ_ne : K ^ β ≠ 0 := (Real.rpow_pos_of_pos hK β).ne'
  have hxα_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx0 α).ne'
  have hxβ_ne : x ^ β ≠ 0 := (Real.rpow_pos_of_pos hx0 β).ne'
  have hG_pos : 0 < sakanoueG K α β x := by
    rw [sakanoueG_apply]; exact div_pos (Real.rpow_pos_of_pos hxK_pos β) h1s
  have hD_pos : 0 < sakanoueD K α β x := by simp only [sakanoueD_apply]; positivity
  have hH_pos : 0 < sakanoueH K α β x := by simp only [sakanoueH_apply]; positivity
  have hH_eq : muTwoH (sakanoueD K α β) (sakanoueG K α β) x = sakanoueH K α β x := by
    rw [muTwoH_apply, abs_of_pos hG_pos]
    simp only [sakanoueG_apply, sakanoueD_apply, sakanoueH_apply, Real.div_rpow hx0.le hK.le,
      Real.rpow_sub hx0, Real.rpow_one]
    field_simp [hKα_ne, hKβ_ne, hxβ_ne, hKx_diff.ne', hden.ne', hx0.ne']
  have hG_deriv : HasDerivAt (sakanoueG K α β) (1 / sakanoueD K α β x) x := by
    have hnum : HasDerivAt (fun y ↦ (y / K) ^ β) (β * (x / K) ^ (β - 1) * (1 / K)) x := by
      have hd := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hxK_pos.ne')).comp x
        ((hasDerivAt_id' x).div_const K)
      exact hd.congr_deriv (by ring)
    have hsub : HasDerivAt (fun y ↦ 1 - (y / K) ^ α)
        (-(α * (x / K) ^ (α - 1) * (1 / K))) x := by
      have hd := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hxK_pos.ne')).comp x
        ((hasDerivAt_id' x).div_const K)).const_sub 1
      exact hd.congr_deriv (by ring)
    rw [funext (sakanoueG_apply K α β)]
    refine (hnum.div hsub h1s.ne').congr_deriv ?_
    simp only [sakanoueD_apply, Real.div_rpow hx0.le hK.le, Real.rpow_sub hx0, Real.rpow_sub hK,
      Real.rpow_one]
    field_simp [hKα_ne, hKβ_ne, hxα_ne, hxβ_ne, hKx_diff.ne', hden.ne', hx0.ne', hK.ne']
    ring
  have hxStar_deriv : HasDerivAt (sakanoueXStar K α β) (1 / sakanoueH K α β x) x := by
    have hlog := hG_deriv.log hG_pos.ne'
    rw [show sakanoueXStar K α β = fun y ↦ Real.log (sakanoueG K α β y) from
      funext fun y ↦ by simp only [sakanoueXStar_apply, sakanoueG_apply]]
    refine hlog.congr_deriv ?_
    rw [← hH_eq, muTwoH_apply, abs_of_pos hG_pos]
    field_simp [hG_pos.ne', hD_pos.ne']
  have hpdf_eq : muTwoPdf a b 1 x0Star (sakanoueD K α β) (sakanoueG K α β)
      (sakanoueXStar K α β) x t = sakanouePdf a b K α β x0Star x t := by
    simp only [muTwoPdf_apply, sakanouePdf_apply, hH_eq, signReal_of_pos hG_pos, mul_one]
  exact ⟨hG_pos, hD_pos, hH_pos, hH_eq, hG_deriv, hxStar_deriv, hpdf_eq⟩

/-- Boundary asymptotics of `x^*(x)` in the Sakanoue model: finite lower limit `0` at `x → 0⁺`
when `β = 0` (Shoener/Richards cases), versus divergence to `-∞` at `0⁺` and `+∞` at `K⁻` when
`α, β > 0` (Section 4.2, Eq. `eqAp21`). -/
theorem sakanoue_boundary_limits (K α β : ℝ) (hK : 0 < K) (hα : 0 < α) :
    Tendsto (sakanoueXStar K α 0) (𝓝[>] 0) (𝓝 0) ∧
      (0 < β → Tendsto (sakanoueXStar K α β) (𝓝[>] 0) atBot ∧
        Tendsto (sakanoueXStar K α β) (𝓝[<] K) atTop) := by
  have h_divK_zero : Tendsto (fun x : ℝ ↦ x / K) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).div_const K
  have h_rpow_α_zero : Tendsto (fun x : ℝ ↦ (x / K) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((Real.continuous_rpow_const hα.le).continuousAt).tendsto.comp h_divK_zero
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using hc
  have h_denom_one : Tendsto (fun x : ℝ ↦ 1 - (x / K) ^ α) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - (x / K) ^ α) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h_rpow_α_zero
    simpa [sub_zero] using hsub
  refine ⟨?_, fun hβ ↦ ⟨?_, ?_⟩⟩
  · have h_quot :
        Tendsto (fun x : ℝ ↦ (x / K) ^ (0 : ℝ) / (1 - (x / K) ^ α)) (𝓝[>] 0) (𝓝 1) := by
      have h_ev : (fun x : ℝ ↦ (x / K) ^ (0 : ℝ) / (1 - (x / K) ^ α)) =ᶠ[𝓝[>] 0]
          (fun x : ℝ ↦ (1 - (x / K) ^ α)⁻¹) := by
        filter_upwards [self_mem_nhdsWithin] with x _
        simp
      rw [tendsto_congr' h_ev]
      simpa using h_denom_one.inv₀ one_ne_zero
    have h_log := (Real.continuousAt_log one_ne_zero).tendsto.comp h_quot
    rw [show sakanoueXStar K α 0 =
      Real.log ∘ fun x : ℝ ↦ (x / K) ^ (0 : ℝ) / (1 - (x / K) ^ α) from
        funext fun x ↦ by simp only [sakanoueXStar_apply, Function.comp_apply]]
    simpa [Real.log_one] using h_log
  · have h_rpow_β_zero : Tendsto (fun x : ℝ ↦ (x / K) ^ β) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const hβ.le).continuousAt).tendsto.comp h_divK_zero
      simpa [Function.comp_def, Real.zero_rpow hβ.ne'] using hc
    have h_G_zero : Tendsto (sakanoueG K α β) (𝓝[>] 0) (𝓝 0) := by
      rw [show sakanoueG K α β = (fun x ↦ (x / K) ^ β) / fun x ↦ 1 - (x / K) ^ α from
        funext fun x ↦ by simp only [sakanoueG_apply, Pi.div_apply]]
      simpa [zero_div] using h_rpow_β_zero.div h_denom_one one_ne_zero
    have h_G_gt : Tendsto (sakanoueG K α β) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_G_zero ?_
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds hK))] with x hx
      exact (sakanoue_relations 0 1 K α β 0 x 1 hK hα hβ hx).1
    rw [show sakanoueXStar K α β = Real.log ∘ sakanoueG K α β from
      funext fun x ↦ by simp only [sakanoueXStar_apply, sakanoueG_apply, Function.comp_apply]]
    exact Real.tendsto_log_nhdsGT_zero.comp h_G_gt
  · have h_divK_one : Tendsto (fun x : ℝ ↦ x / K) (𝓝[<] K) (𝓝 1) := by
      simpa [div_self hK.ne'] using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto K)).div_const K
    have h_num_one : Tendsto (fun x : ℝ ↦ (x / K) ^ β) (𝓝[<] K) (𝓝 1) := by
      have hc := ((Real.continuous_rpow_const hβ.le).continuousAt).tendsto.comp h_divK_one
      simpa [Function.comp_def] using hc
    have h_den_zero : Tendsto (fun x : ℝ ↦ 1 - (x / K) ^ α) (𝓝[<] K) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const hα.le).continuousAt).tendsto.comp h_divK_one
      have h' : Tendsto (fun x : ℝ ↦ (x / K) ^ α) (𝓝[<] K) (𝓝 1) := by
        simpa [Function.comp_def] using hc
      have hsub : Tendsto (fun x : ℝ ↦ 1 - (x / K) ^ α) (𝓝[<] K) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub h'
      simpa [sub_self] using hsub
    have h_den_gt : Tendsto (fun x : ℝ ↦ 1 - (x / K) ^ α) (𝓝[<] K) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_den_zero ?_
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ioi_mem_nhds hK))] with x hx
      exact sakanoue_one_sub_pos hK hα ⟨hx.2, hx.1⟩
    have h_G_top : Tendsto (sakanoueG K α β) (𝓝[<] K) atTop := by
      rw [show sakanoueG K α β = fun x ↦ (x / K) ^ β * (1 - (x / K) ^ α)⁻¹ from
        funext fun x ↦ by simp only [sakanoueG_apply, div_eq_mul_inv]]
      exact Tendsto.pos_mul_atTop zero_lt_one h_num_one (tendsto_inv_nhdsGT_zero.comp h_den_gt)
    rw [show sakanoueXStar K α β = Real.log ∘ sakanoueG K α β from
      funext fun x ↦ by simp only [sakanoueXStar_apply, sakanoueG_apply, Function.comp_apply]]
    exact Real.tendsto_log_atTop.comp h_G_top

/-- Unit normalization `∫_0^K ρ(x, t) dx = 1` of the Sakanoue PDF for `α, β > 0` via the
diffeomorphism `y = x^*(x) : (0, K) → ℝ` (Section 4.2, Eq. `eqAp25`). -/
theorem sakanoue_integral_eq_one (a b K α β x0Star t : ℝ)
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (ht : 0 < t) :
    ∫ x in Ioo 0 K, sakanouePdf a b K α β x0Star x t = 1 := by
  set f := sakanoueXStar K α β
  set f' := fun x ↦ 1 / sakanoueH K α β x
  have hrel : ∀ x ∈ Ioo 0 K, 0 < sakanoueH K α β x ∧ HasDerivAt f (f' x) x := fun x hx ↦
    let hr := sakanoue_relations a b K α β x0Star x t hK hα hβ hx
    ⟨hr.2.2.1, hr.2.2.2.2.2.1⟩
  have hf_cont : ContinuousOn f (Ioo 0 K) :=
    fun x hx ↦ (hrel x hx).2.continuousAt.continuousWithinAt
  have hf_mono : StrictMonoOn f (Ioo 0 K) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 K) hf_cont fun x hx ↦ ?_
    rw [interior_Ioo] at hx; rw [(hrel x hx).2.deriv]; exact one_div_pos.mpr (hrel x hx).1
  have himg : f '' Ioo 0 K = univ := by
    have hconn : Set.OrdConnected (f '' Ioo 0 K) :=
      (isPreconnected_Ioo.image f hf_cont).ordConnected
    have hlim := (sakanoue_boundary_limits K α β hK hα).2 hβ
    ext y; simp only [mem_univ, iff_true]
    have hev1 : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 K ∧ f x < y := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds hK)),
        hlim.1.eventually (eventually_lt_atBot y)] with x hx hfx; exact ⟨hx, hfx⟩
    have hev2 : ∀ᶠ x in 𝓝[<] K, x ∈ Ioo 0 K ∧ y < f x := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ioi_mem_nhds hK)),
        hlim.2.eventually (eventually_gt_atTop y)] with x hx hfx; exact ⟨⟨hx.2, hx.1⟩, hfx⟩
    obtain ⟨x₁, hx₁, hy₁⟩ := hev1.exists
    obtain ⟨x₂, hx₂, hy₂⟩ := hev2.exists
    exact hconn.out ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨hy₁.le, hy₂.le⟩
  set g : ℝ → ℝ := fun y ↦ (1 / Real.sqrt (4 * Real.pi * b * t)) *
    Real.exp (-(y - (x0Star + (a - b) * t)) ^ 2 / (4 * b * t))
  have hcov := integral_image_eq_integral_abs_deriv_smul
    (f := f) (f' := f') (s := Ioo 0 K) measurableSet_Ioo
    (fun x hx ↦ (hrel x hx).2.hasDerivWithinAt) hf_mono.injOn g
  rw [himg, setIntegral_univ] at hcov
  have hint_eq : ∫ x in Ioo 0 K, sakanouePdf a b K α β x0Star x t =
      ∫ x in Ioo 0 K, |f' x| • g (f x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hf'_pos : 0 < f' x := one_div_pos.mpr (hrel x hx).1
    rw [abs_of_pos hf'_pos, smul_eq_mul]
    simp only [sakanouePdf_apply, f', f, g]; ring_nf
  rw [hint_eq, ← hcov]
  dsimp only [g]
  simpa only [mul_assoc] using
    integral_gaussian_kernel (σ2 := b * t) (mul_pos hb ht) (x0Star + (a - b) * t)

end

end Papers.arxiv_2303_03188
