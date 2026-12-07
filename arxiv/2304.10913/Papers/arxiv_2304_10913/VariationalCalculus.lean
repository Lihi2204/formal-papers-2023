module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Variational Calculus, $SE(2)$ Prolongation, and Noether's Theorem

Formalization of the 1D smooth variational calculus and Noether identities from Section 2 of
Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for variational shallow
water systems* (`arXiv:2304.10913v1`):

1. **Action of $SE(2) = SO(2) \ltimes \mathbb{R}^2$ on plane curves**:
   Prolongation formulas for first and second derivatives under rotation and translation, local
   inverse existence, transformation of integrand 1-forms, infinitesimal generator table, and
   invariance PDEs for second-order Lagrangians.
2. **Induced Group Action and Infinitesimal Criterion**:
   Pullback of the 1D action integral under smooth coordinate change of variables and
   differentiation under the integral sign at the group identity.
3. **1D First-Order Noether's Theorem**:
   Derivation of the infinitesimal criterion of invariance from a one-parameter family of
   transformations, rearrangement into the Euler–Lagrange term plus total derivative of conserved
   flux, and conservation on Euler–Lagrange solutions.
4. **1D Second-Order Noether's Theorem**:
   Second prolongation infinitesimal formula, second-order Euler–Lagrange operator, and
   second-order Noether identity.

## Main declarations

* `Papers.arxiv_2304_10913.se2Transform`, `Papers.arxiv_2304_10913.se2Transform_comp`,
  `Papers.arxiv_2304_10913.hasDerivAt_se2_prolongation1`,
  `Papers.arxiv_2304_10913.hasDerivAt_se2_prolongation2`,
  `Papers.arxiv_2304_10913.se2_infinitesimals_theta`,
  `Papers.arxiv_2304_10913.se2_invariant_lagrangian_pdes`.
* `Papers.arxiv_2304_10913.action1D_changeOfVariables`,
  `Papers.arxiv_2304_10913.infinitesimal_criterion_integral_1D`.
* `Papers.arxiv_2304_10913.eulerLagrange1D1`, `Papers.arxiv_2304_10913.noetherCrit1D1`,
  `Papers.arxiv_2304_10913.noetherFlux1D1`,
  `Papers.arxiv_2304_10913.hasDerivAt_oneParam_lag1D1_at_zero`,
  `Papers.arxiv_2304_10913.noether_identity_1D1`,
  `Papers.arxiv_2304_10913.noether_conservation_1D1`.
* `Papers.arxiv_2304_10913.eulerLagrange1D2`, `Papers.arxiv_2304_10913.noetherCrit1D2`,
  `Papers.arxiv_2304_10913.noetherFlux1D2`,
  `Papers.arxiv_2304_10913.hasDerivAt_prolongation2_at_zero`,
  `Papers.arxiv_2304_10913.noether_identity_1D2`,
  `Papers.arxiv_2304_10913.noether_conservation_1D2`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 118–127: `se2Transform`, `hasDerivAt_se2_prolongation1`,
    `hasDerivAt_se2_prolongation2`, `se2_integrand_eq`.
  * Lines 130–141: `action1D_changeOfVariables`,
    `infinitesimal_criterion_integral_1D`.
  * Lines 143–162: `se2_infinitesimals_a`, `se2_infinitesimals_b`, `se2_infinitesimals_theta`,
    `se2_infinitesimal_integrand_theta`, `se2_invariant_lagrangian_pdes`.
  * Lines 168–180:
    `hasDerivAt_oneParam_lag1D1_at_zero`, `noether_identity_1D1`, `noether_conservation_1D1`.
  * Lines 184–195: `hasDerivAt_prolongation2_at_zero`,
    `noether_identity_1D2`, `noether_conservation_1D2`.

## Formalization Notes

* Lines 150, 160 (`PotVortPrePr-FEMv2.tex`): the infinitesimal of `u_xx` under `θ` is printed
  as `-3 u_x u_xx` instead of `+3 u_x u_xx` (differentiating `u_xx / (cos θ - sin θ u_x)^3` at
  `θ = 0` yields `+3 u_x u_xx`). Formalized with the repaired sign `+3 u_x u_xx`; a formal
  counterexample appears in `Papers/arxiv_2304_10913/Errata.lean`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter Real Topology

/-! ### 1. Planar $SE(2) = SO(2) \ltimes \mathbb{R}^2$ Action and Prolongation -/

section SE2Action

/-- Planar Euclidean action `SE(2) = SO(2) ⋊ ℝ²` parameterized by rotation angle `θ` and
translation `(a, b)`: `(x, u) ↦ (cos θ * x - sin θ * u + a, sin θ * x + cos θ * u + b)`. -/
noncomputable def se2Transform (θ a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2 + a, Real.sin θ * p.1 + Real.cos θ * p.2 + b)

lemma se2Transform_def (θ a b : ℝ) (p : ℝ × ℝ) :
    se2Transform θ a b p =
      (Real.cos θ * p.1 - Real.sin θ * p.2 + a, Real.sin θ * p.1 + Real.cos θ * p.2 + b) := by
  rfl

@[simp]
lemma se2Transform_zero (p : ℝ × ℝ) : se2Transform 0 0 0 p = p := by
  ext <;> simp [se2Transform_def]

lemma se2Transform_fst (θ a b x u : ℝ) :
    (se2Transform θ a b (x, u)).1 = Real.cos θ * x - Real.sin θ * u + a := by rfl

lemma se2Transform_snd (θ a b x u : ℝ) :
    (se2Transform θ a b (x, u)).2 = Real.sin θ * x + Real.cos θ * u + b := by rfl

/-- Composition law of `SE(2) = SO(2) ⋊ ℝ²`, confirming `se2Transform` is a genuine semidirect
product action on `ℝ²`. -/
theorem se2Transform_comp (θ₁ a₁ b₁ θ₂ a₂ b₂ : ℝ) (p : ℝ × ℝ) :
    se2Transform θ₁ a₁ b₁ (se2Transform θ₂ a₂ b₂ p) =
      se2Transform (θ₁ + θ₂)
        (Real.cos θ₁ * a₂ - Real.sin θ₁ * b₂ + a₁)
        (Real.sin θ₁ * a₂ + Real.cos θ₁ * b₂ + b₁) p := by
  ext <;> simp only [se2Transform_def] <;> rw [Real.cos_add, Real.sin_add] <;> ring

/-- Transformed horizontal coordinate `g · x = cos θ * x - sin θ * u(x) + a` along a curve
`u : ℝ → ℝ`. -/
noncomputable def se2CurveX (θ a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.cos θ * x - Real.sin θ * u x + a

/-- Transformed vertical coordinate `g · u = sin θ * x + cos θ * u(x) + b` along a curve
`u : ℝ → ℝ`. -/
noncomputable def se2CurveU (θ b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sin θ * x + Real.cos θ * u x + b

lemma se2CurveX_def (θ a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    se2CurveX θ a u x = Real.cos θ * x - Real.sin θ * u x + a := by rfl

lemma se2CurveU_def (θ b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    se2CurveU θ b u x = Real.sin θ * x + Real.cos θ * u x + b := by rfl

lemma hasDerivAt_se2CurveX {θ a x ux : ℝ} {u : ℝ → ℝ} (hu : HasDerivAt u ux x) :
    HasDerivAt (se2CurveX θ a u) (Real.cos θ - Real.sin θ * ux) x := by
  have h1 : HasDerivAt (fun y ↦ Real.cos θ * y - Real.sin θ * u y + a)
      (Real.cos θ * 1 - Real.sin θ * ux + 0) x :=
    (((hasDerivAt_id x).const_mul (Real.cos θ)).sub (hu.const_mul (Real.sin θ))).add
      (hasDerivAt_const x a)
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_se2CurveU {θ b x ux : ℝ} {u : ℝ → ℝ} (hu : HasDerivAt u ux x) :
    HasDerivAt (se2CurveU θ b u) (Real.sin θ + Real.cos θ * ux) x := by
  have h1 : HasDerivAt (fun y ↦ Real.sin θ * y + Real.cos θ * u y + b)
      (Real.sin θ * 1 + Real.cos θ * ux + 0) x :=
    (((hasDerivAt_id x).const_mul (Real.sin θ)).add (hu.const_mul (Real.cos θ))).add
      (hasDerivAt_const x b)
  exact h1.congr_deriv (by ring)

private lemma hasStrictDerivAt_se2CurveX {θ a x ux : ℝ} {u : ℝ → ℝ}
    (hu : HasStrictDerivAt u ux x) :
    HasStrictDerivAt (se2CurveX θ a u) (Real.cos θ - Real.sin θ * ux) x := by
  have h1 : HasStrictDerivAt (fun y ↦ Real.cos θ * y - Real.sin θ * u y + a)
      (Real.cos θ * 1 - Real.sin θ * ux + 0) x :=
    (((hasStrictDerivAt_id x).const_mul (Real.cos θ)).sub (hu.const_mul (Real.sin θ))).add
      (hasStrictDerivAt_const x a)
  exact h1.congr_deriv (by ring)

/-- Transformation of a 1-form integrand `F(x, u(x)) dx` under `SE(2)`:
`F(g·x, g·u) * d(g·x)/dx = F(g·x, g·u) * (cos θ - sin θ * u_x)`. -/
theorem se2_integrand_eq {F : ℝ × ℝ → ℝ} {θ a b x ux : ℝ} {u : ℝ → ℝ}
    (hu : HasDerivAt u ux x) :
    F (se2Transform θ a b (x, u x)) * deriv (se2CurveX θ a u) x =
      F (se2CurveX θ a u x, se2CurveU θ b u x) * (Real.cos θ - Real.sin θ * ux) := by
  rw [(hasDerivAt_se2CurveX hu).deriv]
  rfl

/-- Local invertibility and first-order prolongation under `SE(2)`: if `u` has strict derivative
`ux` at `x` and `cos θ - sin θ * ux ≠ 0`, there exists a local inverse `xInv` of `se2CurveX θ a u`
at `xTilde`, and `uTilde ∘ xInv` has derivative `(sin θ + cos θ * ux) / (cos θ - sin θ * ux)`. -/
theorem hasDerivAt_se2_prolongation1 {θ a b x ux : ℝ} {u : ℝ → ℝ}
    (hu_strict : HasStrictDerivAt u ux x)
    (hdet : Real.cos θ - Real.sin θ * ux ≠ 0) :
    ∃ xInv : ℝ → ℝ,
      (∀ᶠ y in 𝓝 (se2CurveX θ a u x), se2CurveX θ a u (xInv y) = y) ∧
      xInv (se2CurveX θ a u x) = x ∧
      HasStrictDerivAt xInv (Real.cos θ - Real.sin θ * ux)⁻¹ (se2CurveX θ a u x) ∧
      HasDerivAt (se2CurveU θ b u ∘ xInv)
        ((Real.sin θ + Real.cos θ * ux) / (Real.cos θ - Real.sin θ * ux))
        (se2CurveX θ a u x) := by
  have hx_strict := hasStrictDerivAt_se2CurveX (θ := θ) (a := a) hu_strict
  let xInv := hx_strict.localInverse (se2CurveX θ a u) (Real.cos θ - Real.sin θ * ux) x hdet
  have hinv_deriv :
      HasStrictDerivAt xInv (Real.cos θ - Real.sin θ * ux)⁻¹ (se2CurveX θ a u x) :=
    hx_strict.to_localInverse hdet
  have hinv_left : ∀ᶠ y in 𝓝 (se2CurveX θ a u x), se2CurveX θ a u (xInv y) = y :=
    hx_strict.eventually_right_inverse hdet
  have hinv_at : xInv (se2CurveX θ a u x) = x :=
    (hx_strict.eventually_left_inverse hdet).self_of_nhds
  refine ⟨xInv, hinv_left, hinv_at, hinv_deriv, ?_⟩
  have hu_at : HasDerivAt (se2CurveU θ b u) (Real.sin θ + Real.cos θ * ux)
      (xInv (se2CurveX θ a u x)) := by
    rw [hinv_at]
    exact hasDerivAt_se2CurveU hu_strict.hasDerivAt
  convert hu_at.comp (se2CurveX θ a u x) hinv_deriv.hasDerivAt using 1
  rw [div_eq_mul_inv]

/-- Second-order prolongation under `SE(2)`: if `u` is `C²` at `x` and `cos θ - sin θ * u'(x) ≠ 0`,
there exists a local inverse `xInv` of `se2CurveX θ a u` at `xTilde` such that the second
derivative of `uTilde ∘ xInv` at `xTilde` equals `u''(x) / (cos θ - sin θ * u'(x)) ^ 3`. -/
theorem hasDerivAt_se2_prolongation2 {θ a b x : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u x)
    (hdet : Real.cos θ - Real.sin θ * deriv u x ≠ 0) :
    ∃ xInv : ℝ → ℝ,
      xInv (se2CurveX θ a u x) = x ∧
      HasDerivAt (fun y ↦ deriv (se2CurveU θ b u ∘ xInv) y)
        (deriv (deriv u) x / (Real.cos θ - Real.sin θ * deriv u x) ^ 3)
        (se2CurveX θ a u x) := by
  have hu_open : ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 u U := by
    obtain ⟨U, hU_open, hxU, hU⟩ :=
      (hu.contDiffWithinAt (s := Set.univ)).contDiffOn' (m := 2) le_rfl (by simp)
    refine ⟨U, hU_open, hxU, hU.mono fun z hz ↦ ⟨by simp, hz⟩⟩
  obtain ⟨U, hU_open, hxU, hU⟩ := hu_open
  have hdu_c1 : ContDiffOn ℝ 1 (deriv u) U :=
    hU.deriv_of_isOpen hU_open (by norm_num)
  have hdu_diff_x : DifferentiableAt ℝ (deriv u) x :=
    (hdu_c1.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hxU)
  have hdu_cont : ContinuousOn (deriv u) U := hdu_c1.continuousOn
  have hu_strict : HasStrictDerivAt u (deriv u x) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (eventually_of_mem (hU_open.mem_nhds hxU) fun z hz ↦
        ((hU.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hz)).hasDerivAt)
      (hdu_cont.continuousAt (hU_open.mem_nhds hxU))
  have hx_strict := hasStrictDerivAt_se2CurveX (θ := θ) (a := a) hu_strict
  let Φ := (hx_strict.hasStrictFDerivAt_equiv hdet).toOpenPartialHomeomorph (se2CurveX θ a u)
  let xInv := Φ.symm
  have hΦ_tgt : se2CurveX θ a u x ∈ Φ.target :=
    (hx_strict.hasStrictFDerivAt_equiv hdet).image_mem_toOpenPartialHomeomorph_target
  have hinv_at : xInv (se2CurveX θ a u x) = x := by
    change ((hx_strict.hasStrictFDerivAt_equiv hdet).localInverse (se2CurveX θ a u) _ x)
        (se2CurveX θ a u x) = x
    exact (hx_strict.hasStrictFDerivAt_equiv hdet).localInverse_apply_image
  have hinv_cont_tgt : ContinuousOn xInv Φ.target := Φ.continuousOn_symm
  have hdet_cont : ContinuousOn (fun z ↦ Real.cos θ - Real.sin θ * deriv u z) U :=
    continuousOn_const.sub (continuousOn_const.mul hdu_cont)
  have hU'_mem : {z ∈ U | Real.cos θ - Real.sin θ * deriv u z ≠ 0} ∈ 𝓝 x :=
    ((hdet_cont.continuousAt (hU_open.mem_nhds hxU)).eventually_ne hdet).and
      (hU_open.mem_nhds hxU) |>.mono fun _ ⟨hne, hz⟩ ↦ ⟨hz, hne⟩
  have h_tendsto : Tendsto xInv (𝓝 (se2CurveX θ a u x)) (𝓝 x) := by
    have ht := (hinv_cont_tgt.continuousAt (Φ.open_target.mem_nhds hΦ_tgt)).tendsto
    rwa [hinv_at] at ht
  have h_nhds_y : ∀ᶠ y in 𝓝 (se2CurveX θ a u x),
      y ∈ Φ.target ∧ xInv y ∈ U ∧ Real.cos θ - Real.sin θ * deriv u (xInv y) ≠ 0 :=
    Filter.inter_mem (Φ.open_target.mem_nhds hΦ_tgt) (h_tendsto hU'_mem)
  have h_eq : (fun y ↦ deriv (se2CurveU θ b u ∘ xInv) y) =ᶠ[𝓝 (se2CurveX θ a u x)]
      fun y ↦ (Real.sin θ + Real.cos θ * deriv u (xInv y)) /
        (Real.cos θ - Real.sin θ * deriv u (xInv y)) := by
    refine h_nhds_y.mono fun y ⟨hy_tgt, hy_U, hy_det⟩ ↦ ?_
    have hy_diff_u : DifferentiableAt ℝ u (xInv y) :=
      (hU.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hy_U)
    have hy_x : HasDerivAt (se2CurveX θ a u) (Real.cos θ - Real.sin θ * deriv u (xInv y))
        (xInv y) := hasDerivAt_se2CurveX hy_diff_u.hasDerivAt
    have hy_inv : HasDerivAt xInv (Real.cos θ - Real.sin θ * deriv u (xInv y))⁻¹ y :=
      Φ.hasDerivAt_symm hy_tgt hy_det hy_x
    have hy_u : HasDerivAt (se2CurveU θ b u) (Real.sin θ + Real.cos θ * deriv u (xInv y))
        (xInv y) := hasDerivAt_se2CurveU hy_diff_u.hasDerivAt
    have hy_comp : HasDerivAt (se2CurveU θ b u ∘ xInv)
        ((Real.sin θ + Real.cos θ * deriv u (xInv y)) /
          (Real.cos θ - Real.sin θ * deriv u (xInv y))) y := by
      convert hy_u.comp y hy_inv using 1
      rw [div_eq_mul_inv]
    exact hy_comp.deriv
  have hinv_at_deriv : HasDerivAt xInv (Real.cos θ - Real.sin θ * deriv u x)⁻¹
      (se2CurveX θ a u x) := by
    have := Φ.hasDerivAt_symm hΦ_tgt hdet
    rw [hinv_at] at this
    exact this (hasDerivAt_se2CurveX hu_strict.hasDerivAt)
  have hdu_comp : HasDerivAt (fun y ↦ deriv u (xInv y))
      (deriv (deriv u) x * (Real.cos θ - Real.sin θ * deriv u x)⁻¹) (se2CurveX θ a u x) := by
    have h1 : HasDerivAt (deriv u) (deriv (deriv u) x) (xInv (se2CurveX θ a u x)) := by
      rw [hinv_at]
      exact hdu_diff_x.hasDerivAt
    exact h1.comp (se2CurveX θ a u x) hinv_at_deriv
  have hnum : HasDerivAt (fun y ↦ Real.sin θ + Real.cos θ * deriv u (xInv y))
      (Real.cos θ * (deriv (deriv u) x * (Real.cos θ - Real.sin θ * deriv u x)⁻¹))
      (se2CurveX θ a u x) :=
    (hdu_comp.const_mul (Real.cos θ)).const_add (Real.sin θ)
  have hden : HasDerivAt (fun y ↦ Real.cos θ - Real.sin θ * deriv u (xInv y))
      (-(Real.sin θ * (deriv (deriv u) x * (Real.cos θ - Real.sin θ * deriv u x)⁻¹)))
      (se2CurveX θ a u x) :=
    (hdu_comp.const_mul (Real.sin θ)).const_sub (Real.cos θ)
  have hdiv : HasDerivAt
      (fun y ↦ (Real.sin θ + Real.cos θ * deriv u (xInv y)) /
        (Real.cos θ - Real.sin θ * deriv u (xInv y)))
      (deriv (deriv u) x / (Real.cos θ - Real.sin θ * deriv u x) ^ 3)
      (se2CurveX θ a u x) := by
    have hden0 : Real.cos θ - Real.sin θ * deriv u (xInv (se2CurveX θ a u x)) ≠ 0 := by
      rw [hinv_at]
      exact hdet
    have hq := hnum.div hden hden0
    rw [hinv_at] at hq
    refine hq.congr_deriv ?_
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hdet]
    linear_combination deriv (deriv u) x * hsc
  exact ⟨xInv, hinv_at, hdiv.congr_of_eventuallyEq h_eq⟩

/-- Algebraic prolongation map on `(ux, uxx)` under `SE(2)` rotation `θ` (away from vertical
tangents `cos θ - sin θ * ux = 0`). -/
noncomputable def se2Prolong1 (θ ux : ℝ) : ℝ :=
  (Real.sin θ + Real.cos θ * ux) / (Real.cos θ - Real.sin θ * ux)

/-- Algebraic second-order prolongation map on `(ux, uxx)` under `SE(2)` rotation `θ`. -/
noncomputable def se2Prolong2 (θ ux uxx : ℝ) : ℝ :=
  uxx / (Real.cos θ - Real.sin θ * ux) ^ 3

lemma se2Prolong1_def (θ ux : ℝ) :
    se2Prolong1 θ ux = (Real.sin θ + Real.cos θ * ux) / (Real.cos θ - Real.sin θ * ux) := by rfl

lemma se2Prolong2_def (θ ux uxx : ℝ) :
    se2Prolong2 θ ux uxx = uxx / (Real.cos θ - Real.sin θ * ux) ^ 3 := by rfl

@[simp]
lemma se2Prolong1_zero (ux : ℝ) : se2Prolong1 0 ux = ux := by
  simp [se2Prolong1_def]

@[simp]
lemma se2Prolong2_zero (ux uxx : ℝ) : se2Prolong2 0 ux uxx = uxx := by
  simp [se2Prolong2_def]

/-- Infinitesimals for translation parameter `a` in `SE(2)`: `(1, 0, 0, 0, 0)` on
`(x, u, u_x, u_xx, dx/dx)`. -/
theorem se2_infinitesimals_a (x u ux uxx : ℝ) :
    HasDerivAt (fun a ↦ (se2Transform 0 a 0 (x, u)).1) 1 0 ∧
    HasDerivAt (fun a ↦ (se2Transform 0 a 0 (x, u)).2) 0 0 ∧
    HasDerivAt (fun _ : ℝ ↦ se2Prolong1 0 ux) 0 0 ∧
    HasDerivAt (fun _ : ℝ ↦ se2Prolong2 0 ux uxx) 0 0 ∧
    HasDerivAt (fun _ : ℝ ↦ Real.cos 0 - Real.sin 0 * ux) 0 0 := by
  refine ⟨?_, hasDerivAt_const 0 _, hasDerivAt_const 0 _, hasDerivAt_const 0 _,
    hasDerivAt_const 0 _⟩
  simpa [se2Transform_def] using (hasDerivAt_id (0 : ℝ)).const_add (Real.cos 0 * x - Real.sin 0 * u)

/-- Infinitesimals for translation parameter `b` in `SE(2)`: `(0, 1, 0, 0, 0)` on
`(x, u, u_x, u_xx, dx/dx)`. -/
theorem se2_infinitesimals_b (x u ux uxx : ℝ) :
    HasDerivAt (fun b ↦ (se2Transform 0 0 b (x, u)).1) 0 0 ∧
    HasDerivAt (fun b ↦ (se2Transform 0 0 b (x, u)).2) 1 0 ∧
    HasDerivAt (fun _ : ℝ ↦ se2Prolong1 0 ux) 0 0 ∧
    HasDerivAt (fun _ : ℝ ↦ se2Prolong2 0 ux uxx) 0 0 ∧
    HasDerivAt (fun _ : ℝ ↦ Real.cos 0 - Real.sin 0 * ux) 0 0 := by
  refine ⟨hasDerivAt_const 0 _, ?_, hasDerivAt_const 0 _, hasDerivAt_const 0 _,
    hasDerivAt_const 0 _⟩
  simpa [se2Transform_def] using (hasDerivAt_id (0 : ℝ)).const_add (Real.sin 0 * x + Real.cos 0 * u)

/-- Infinitesimals for rotation parameter `θ` in `SE(2)`: `(-u, x, 1 + u_x^2, 3 u_x u_xx, -u_x)`
on `(x, u, u_x, u_xx, dx/dx)`. -/
theorem se2_infinitesimals_theta (x u ux uxx : ℝ) :
    HasDerivAt (fun θ ↦ (se2Transform θ 0 0 (x, u)).1) (-u) 0 ∧
    HasDerivAt (fun θ ↦ (se2Transform θ 0 0 (x, u)).2) x 0 ∧
    HasDerivAt (fun θ ↦ se2Prolong1 θ ux) (1 + ux ^ 2) 0 ∧
    HasDerivAt (fun θ ↦ se2Prolong2 θ ux uxx) (3 * ux * uxx) 0 ∧
    HasDerivAt (fun θ ↦ Real.cos θ - Real.sin θ * ux) (-ux) 0 := by
  have hx : HasDerivAt (fun θ ↦ Real.cos θ * x - Real.sin θ * u + 0)
      ((-Real.sin 0) * x - Real.cos 0 * u + 0) 0 :=
    (((Real.hasDerivAt_cos 0).mul_const x).sub ((Real.hasDerivAt_sin 0).mul_const u)).add
      (hasDerivAt_const 0 0)
  have hu : HasDerivAt (fun θ ↦ Real.sin θ * x + Real.cos θ * u + 0)
      (Real.cos 0 * x + (-Real.sin 0) * u + 0) 0 :=
    (((Real.hasDerivAt_sin 0).mul_const x).add ((Real.hasDerivAt_cos 0).mul_const u)).add
      (hasDerivAt_const 0 0)
  have hdx : HasDerivAt (fun θ ↦ Real.cos θ - Real.sin θ * ux)
      (-Real.sin 0 - Real.cos 0 * ux) 0 :=
    (Real.hasDerivAt_cos 0).sub ((Real.hasDerivAt_sin 0).mul_const ux)
  have hnum : HasDerivAt (fun θ ↦ Real.sin θ + Real.cos θ * ux)
      (Real.cos 0 + (-Real.sin 0) * ux) 0 :=
    (Real.hasDerivAt_sin 0).add ((Real.hasDerivAt_cos 0).mul_const ux)
  have hden0 : Real.cos 0 - Real.sin 0 * ux ≠ 0 := by simp
  have hp1 : HasDerivAt (fun θ ↦ se2Prolong1 θ ux) (1 + ux ^ 2) 0 := by
    have hq := hnum.div hdx hden0
    refine hq.congr_deriv ?_
    simp only [Real.cos_zero, Real.sin_zero]
    ring
  have hpow : HasDerivAt (fun θ ↦ (Real.cos θ - Real.sin θ * ux) ^ 3)
      (3 * (Real.cos 0 - Real.sin 0 * ux) ^ 2 * (-Real.sin 0 - Real.cos 0 * ux)) 0 :=
    hdx.pow 3
  have hp2 : HasDerivAt (fun θ ↦ se2Prolong2 θ ux uxx) (3 * ux * uxx) 0 := by
    have hq := (hasDerivAt_const (0 : ℝ) uxx).div hpow (pow_ne_zero 3 hden0)
    refine hq.congr_deriv ?_
    simp only [Real.cos_zero, Real.sin_zero]
    ring
  refine ⟨?_, ?_, hp1, hp2, ?_⟩
  · exact hx.congr_deriv (by simp)
  · exact hu.congr_deriv (by simp)
  · exact hdx.congr_deriv (by simp)

/-- Infinitesimal variation under `θ` of `F(g·x, g·u)` and the 1-form integrand
`F(g·x, g·u) d(g·x)/dx` at `θ = 0`. -/
theorem se2_infinitesimal_integrand_theta {F : ℝ × ℝ → ℝ} {x u ux : ℝ}
    (hF : DifferentiableAt ℝ F (x, u)) :
    HasDerivAt (fun θ ↦ F (se2Transform θ 0 0 (x, u)))
      (-u * fderiv ℝ F (x, u) (1, 0) + x * fderiv ℝ F (x, u) (0, 1)) 0 ∧
    HasDerivAt (fun θ ↦ F (se2Transform θ 0 0 (x, u)) * (Real.cos θ - Real.sin θ * ux))
      (-u * fderiv ℝ F (x, u) (1, 0) + x * fderiv ℝ F (x, u) (0, 1) - F (x, u) * ux) 0 := by
  have ⟨hx, hu, _, _, hdx⟩ := se2_infinitesimals_theta x u ux 0
  have hpair : HasDerivAt (fun θ ↦ se2Transform θ 0 0 (x, u)) (-u, x) 0 := hx.prodMk hu
  have hcomp0 : HasDerivAt (fun θ ↦ F (se2Transform θ 0 0 (x, u)))
      ((fderiv ℝ F (x, u)) (-u, x)) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F (x, u)) (se2Transform 0 0 0 (x, u)) := by
      simpa [se2Transform_zero] using hF.hasFDerivAt
    exact hF'.comp_hasDerivAt (0 : ℝ) hpair
  have heval : (fderiv ℝ F (x, u)) (-u, x) =
      -u * fderiv ℝ F (x, u) (1, 0) + x * fderiv ℝ F (x, u) (0, 1) := by
    have hsplit : (-u, x) = (-u) • (1, (0 : ℝ)) + x • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcomp : HasDerivAt (fun θ ↦ F (se2Transform θ 0 0 (x, u)))
      (-u * fderiv ℝ F (x, u) (1, 0) + x * fderiv ℝ F (x, u) (0, 1)) 0 :=
    heval ▸ hcomp0
  refine ⟨hcomp, (hcomp.mul hdx).congr_deriv ?_⟩
  simp only [se2Transform_zero, Real.cos_zero, Real.sin_zero]
  ring

/-- Three invariance PDEs for a second-order Lagrangian `L(x, u, u_x, u_xx) dx` invariant
under the `SE(2)` action (with the repaired `+3 u_x u_xx` coefficient). -/
theorem se2_invariant_lagrangian_pdes {L : ℝ × ℝ × ℝ × ℝ → ℝ} {x u ux uxx : ℝ}
    (hL : DifferentiableAt ℝ L (x, u, ux, uxx))
    (hinv : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0),
      L ((se2Transform p.1 p.2.1 p.2.2 (x, u)).1, (se2Transform p.1 p.2.1 p.2.2 (x, u)).2,
        se2Prolong1 p.1 ux, se2Prolong2 p.1 ux uxx) * (Real.cos p.1 - Real.sin p.1 * ux) =
      L (x, u, ux, uxx)) :
    fderiv ℝ L (x, u, ux, uxx) (1, 0, 0, 0) = 0 ∧
    fderiv ℝ L (x, u, ux, uxx) (0, 1, 0, 0) = 0 ∧
    -u * fderiv ℝ L (x, u, ux, uxx) (1, 0, 0, 0) +
      x * fderiv ℝ L (x, u, ux, uxx) (0, 1, 0, 0) +
      (1 + ux ^ 2) * fderiv ℝ L (x, u, ux, uxx) (0, 0, 1, 0) +
      3 * ux * uxx * fderiv ℝ L (x, u, ux, uxx) (0, 0, 0, 1) -
      ux * L (x, u, ux, uxx) = 0 := by
  have ha_ev : (fun a ↦ L ((se2Transform 0 a 0 (x, u)).1, (se2Transform 0 a 0 (x, u)).2,
      se2Prolong1 0 ux, se2Prolong2 0 ux uxx) * (Real.cos 0 - Real.sin 0 * ux)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ L (x, u, ux, uxx) :=
    ((continuous_const.prodMk
        (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_right
      (by simp)).eventually hinv
  have hb_ev : (fun b ↦ L ((se2Transform 0 0 b (x, u)).1, (se2Transform 0 0 b (x, u)).2,
      se2Prolong1 0 ux, se2Prolong2 0 ux uxx) * (Real.cos 0 - Real.sin 0 * ux)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ L (x, u, ux, uxx) :=
    ((continuous_const.prodMk
        (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_right
      (by simp)).eventually hinv
  have hθ_ev : (fun θ ↦ L ((se2Transform θ 0 0 (x, u)).1, (se2Transform θ 0 0 (x, u)).2,
      se2Prolong1 θ ux, se2Prolong2 θ ux uxx) * (Real.cos θ - Real.sin θ * ux)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ L (x, u, ux, uxx) :=
    ((continuous_id.prodMk
        (continuous_const.prodMk continuous_const)).continuousAt.tendsto.mono_right
      (by simp)).eventually hinv
  have ha_arg : HasDerivAt (fun a ↦ (x + a, u, ux, uxx)) ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add x).prodMk
      ((hasDerivAt_const (0 : ℝ) u).prodMk
        ((hasDerivAt_const (0 : ℝ) ux).prodMk (hasDerivAt_const (0 : ℝ) uxx)))
  have ha_d : HasDerivAt (fun a ↦ L (x + a, u, ux, uxx))
      (fderiv ℝ L (x, u, ux, uxx) (1, 0, 0, 0)) 0 := by
    have hL' : HasFDerivAt L (fderiv ℝ L (x, u, ux, uxx)) (x + 0, u, ux, uxx) := by
      simpa using hL.hasFDerivAt
    exact hL'.comp_hasDerivAt 0 ha_arg
  have ha_zero : fderiv ℝ L (x, u, ux, uxx) (1, 0, 0, 0) = 0 := by
    have ha_eq : (fun a ↦ L (x + a, u, ux, uxx)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ L (x, u, ux, uxx) := by
      simpa [se2Transform_def] using ha_ev
    exact ha_d.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq ha_eq)
  have hb_arg : HasDerivAt (fun b ↦ (x, u + b, ux, uxx)) ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk
      (((hasDerivAt_id (0 : ℝ)).const_add u).prodMk
        ((hasDerivAt_const (0 : ℝ) ux).prodMk (hasDerivAt_const (0 : ℝ) uxx)))
  have hb_d : HasDerivAt (fun b ↦ L (x, u + b, ux, uxx))
      (fderiv ℝ L (x, u, ux, uxx) (0, 1, 0, 0)) 0 := by
    have hL' : HasFDerivAt L (fderiv ℝ L (x, u, ux, uxx)) (x, u + 0, ux, uxx) := by
      simpa using hL.hasFDerivAt
    exact hL'.comp_hasDerivAt 0 hb_arg
  have hb_zero : fderiv ℝ L (x, u, ux, uxx) (0, 1, 0, 0) = 0 := by
    have hb_eq : (fun b ↦ L (x, u + b, ux, uxx)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ L (x, u, ux, uxx) := by
      simpa [se2Transform_def] using hb_ev
    exact hb_d.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hb_eq)
  have ⟨hx, hu, hp1, hp2, hdx⟩ := se2_infinitesimals_theta x u ux uxx
  have hargθ : HasDerivAt (fun θ ↦ ((se2Transform θ 0 0 (x, u)).1, (se2Transform θ 0 0 (x, u)).2,
      se2Prolong1 θ ux, se2Prolong2 θ ux uxx)) (-u, x, 1 + ux ^ 2, 3 * ux * uxx) 0 :=
    hx.prodMk (hu.prodMk (hp1.prodMk hp2))
  have hLθ : HasDerivAt (fun θ ↦ L ((se2Transform θ 0 0 (x, u)).1, (se2Transform θ 0 0 (x, u)).2,
      se2Prolong1 θ ux, se2Prolong2 θ ux uxx))
      ((fderiv ℝ L (x, u, ux, uxx)) (-u, x, 1 + ux ^ 2, 3 * ux * uxx)) 0 := by
    have hL' : HasFDerivAt L (fderiv ℝ L (x, u, ux, uxx))
        ((se2Transform 0 0 0 (x, u)).1, (se2Transform 0 0 0 (x, u)).2,
          se2Prolong1 0 ux, se2Prolong2 0 ux uxx) := by
      simpa [se2Transform_zero] using hL.hasFDerivAt
    exact hL'.comp_hasDerivAt 0 hargθ
  have hprodθ := hLθ.mul hdx
  have hcθ : HasDerivAt (fun θ ↦ L ((se2Transform θ 0 0 (x, u)).1, (se2Transform θ 0 0 (x, u)).2,
      se2Prolong1 θ ux, se2Prolong2 θ ux uxx) * (Real.cos θ - Real.sin θ * ux)) 0 0 :=
    (hasDerivAt_const 0 _).congr_of_eventuallyEq hθ_ev
  have h_eq := hprodθ.unique hcθ
  have hsplit : (-u, x, 1 + ux ^ 2, 3 * ux * uxx) =
      (-u) • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        x • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (1 + ux ^ 2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        (3 * ux * uxx) • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [se2Transform_zero, se2Prolong1_zero, se2Prolong2_zero, Real.cos_zero, Real.sin_zero,
    zero_mul, sub_zero, mul_one, hsplit, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h_eq
  refine ⟨ha_zero, hb_zero, ?_⟩
  linarith

end SE2Action

/-! ### 2. 1D First-Order Noether's Theorem -/

section FirstOrderNoether1D

/-- Partial derivative `∂L/∂x` of a first-order 1D Lagrangian `L : ℝ × ℝ × ℝ → ℝ`. -/
noncomputable def partial1Dx (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (1, 0, 0)

/-- Partial derivative `∂L/∂u` of a first-order 1D Lagrangian `L : ℝ × ℝ × ℝ → ℝ`. -/
noncomputable def partial1Du (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (0, 1, 0)

/-- Partial derivative `∂L/∂u_x` of a first-order 1D Lagrangian `L : ℝ × ℝ × ℝ → ℝ`. -/
noncomputable def partial1Dux (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (0, 0, 1)

lemma partial1Dx_def (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partial1Dx L p = fderiv ℝ L p (1, 0, 0) := by rfl

lemma partial1Du_def (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partial1Du L p = fderiv ℝ L p (0, 1, 0) := by rfl

lemma partial1Dux_def (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partial1Dux L p = fderiv ℝ L p (0, 0, 1) := by rfl

/-- First-order 1D Euler–Lagrange expression `E(L) = ∂L/∂u - d/dx (∂L/∂u_x)`. -/
noncomputable def eulerLagrange1D1 (L : ℝ × ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  partial1Du L (x, u x, deriv u x) - deriv (fun s ↦ partial1Dux L (s, u s, deriv u s)) x

lemma eulerLagrange1D1_def (L : ℝ × ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    eulerLagrange1D1 L u x =
      partial1Du L (x, u x, deriv u x) - deriv (fun s ↦ partial1Dux L (s, u s, deriv u s)) x := by
  rfl

/-- First-order 1D infinitesimal criterion of invariance expression:
`L_x ξ + L_u φ + L_{ux} (dφ/dx - u_x dξ/dx) + L dξ/dx`. -/
noncomputable def noetherCrit1D1 (L : ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  partial1Dx L (x, u x, deriv u x) * ξ x (u x) +
    partial1Du L (x, u x, deriv u x) * φ x (u x) +
    partial1Dux L (x, u x, deriv u x) *
      (deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x) +
    L (x, u x, deriv u x) * deriv (fun s ↦ ξ s (u s)) x

/-- Conserved flux expression `L ξ + (∂L/∂u_x) (φ - u_x ξ)` in 1D Noether's theorem. -/
noncomputable def noetherFlux1D1 (L : ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  L (x, u x, deriv u x) * ξ x (u x) +
    partial1Dux L (x, u x, deriv u x) * (φ x (u x) - deriv u x * ξ x (u x))

lemma noetherCrit1D1_def (L : ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    noetherCrit1D1 L ξ φ u x =
      partial1Dx L (x, u x, deriv u x) * ξ x (u x) +
        partial1Du L (x, u x, deriv u x) * φ x (u x) +
        partial1Dux L (x, u x, deriv u x) *
          (deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x) +
        L (x, u x, deriv u x) * deriv (fun s ↦ ξ s (u s)) x := by rfl

lemma noetherFlux1D1_def (L : ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    noetherFlux1D1 L ξ φ u x =
      L (x, u x, deriv u x) * ξ x (u x) +
        partial1Dux L (x, u x, deriv u x) * (φ x (u x) - deriv u x * ξ x (u x)) := by rfl

/-- Derivation of the first-order infinitesimal criterion from a one-parameter family of
transformations `(ε, s) ↦ (xTilde ε s, uTilde ε s)` satisfying `xTilde 0 s = s`,
`uTilde 0 s = u s`, and prolonged first derivative `uxTilde ε s` with
`dxTilde/ds * uxTilde = duTilde/ds`. -/
theorem hasDerivAt_oneParam_lag1D1_at_zero {L : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    {xTilde uTilde uxTilde : ℝ → ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {x : ℝ}
    (hL : DifferentiableAt ℝ L (x, u x, deriv u x))
    (hx0 : ∀ s, xTilde 0 s = s) (hu0 : ∀ s, uTilde 0 s = u s)
    (hux0 : uxTilde 0 x = deriv u x)
    (hchain : ∀ ε, deriv (xTilde ε) x * uxTilde ε x = deriv (uTilde ε) x)
    (hξ_at : HasDerivAt (fun ε ↦ xTilde ε x) (ξ x (u x)) 0)
    (hφ_at : HasDerivAt (fun ε ↦ uTilde ε x) (φ x (u x)) 0)
    (hdξ_at : HasDerivAt (fun ε ↦ deriv (xTilde ε) x) (deriv (fun s ↦ ξ s (u s)) x) 0)
    (hdφ_at : HasDerivAt (fun ε ↦ deriv (uTilde ε) x) (deriv (fun s ↦ φ s (u s)) x) 0)
    (hux_diff : DifferentiableAt ℝ (fun ε ↦ uxTilde ε x) 0) :
    HasDerivAt (fun ε ↦ L (xTilde ε x, uTilde ε x, uxTilde ε x) * deriv (xTilde ε) x)
      (noetherCrit1D1 L ξ φ u x) 0 := by
  have hdx0 : deriv (xTilde 0) x = 1 := by
    have : xTilde 0 = id := funext hx0
    simp [this]
  have hprol : HasDerivAt (fun ε ↦ uxTilde ε x)
      (deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x) 0 := by
    have h1 : HasDerivAt (fun ε ↦ deriv (xTilde ε) x * uxTilde ε x)
        (deriv (fun s ↦ ξ s (u s)) x * uxTilde 0 x +
          deriv (xTilde 0) x * deriv (fun ε ↦ uxTilde ε x) 0) 0 :=
      hdξ_at.mul hux_diff.hasDerivAt
    have h2 : (fun ε ↦ deriv (xTilde ε) x * uxTilde ε x) = fun ε ↦ deriv (uTilde ε) x :=
      funext hchain
    rw [h2] at h1
    have heq := h1.unique hdφ_at
    rw [hdx0, hux0, one_mul] at heq
    have hderiv_ux : deriv (fun ε ↦ uxTilde ε x) 0 =
        deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x := by
      linarith
    rw [← hderiv_ux]
    exact hux_diff.hasDerivAt
  have harg : HasDerivAt (fun ε ↦ (xTilde ε x, uTilde ε x, uxTilde ε x))
      (ξ x (u x), φ x (u x),
        deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x) 0 :=
    hξ_at.prodMk (hφ_at.prodMk hprol)
  have hL_pt : HasFDerivAt L (fderiv ℝ L (x, u x, deriv u x))
      (xTilde 0 x, uTilde 0 x, uxTilde 0 x) := by
    rw [hx0, hu0, hux0]
    exact hL.hasFDerivAt
  have hL0 : HasDerivAt (fun ε ↦ L (xTilde ε x, uTilde ε x, uxTilde ε x))
      ((fderiv ℝ L (x, u x, deriv u x))
        (ξ x (u x), φ x (u x),
          deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x)) 0 :=
    hL_pt.comp_hasDerivAt 0 harg
  have hprod := hL0.mul hdξ_at
  refine hprod.congr_deriv ?_
  have hpt : (xTilde 0 x, uTilde 0 x, uxTilde 0 x) = (x, u x, deriv u x) := by
    simp [hx0, hu0, hux0]
  have hsplit : (ξ x (u x), φ x (u x),
      deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x) =
      ξ x (u x) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        φ x (u x) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        (deriv (fun s ↦ φ s (u s)) x - deriv u x * deriv (fun s ↦ ξ s (u s)) x) •
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hpt, hdx0, hsplit, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [noetherCrit1D1_def, partial1Dx_def, partial1Du_def, partial1Dux_def]
  ring

/-- **1D First-Order Noether Identity**:
The infinitesimal criterion rearranges identically into
`(φ - u_x ξ) E(L) + d/dx (L ξ + L_{ux}(φ - u_x ξ))`. -/
theorem noether_identity_1D1 {L : ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hL : DifferentiableAt ℝ L (x, u x, deriv u x))
    (hu1 : DifferentiableAt ℝ u x) (hu2 : DifferentiableAt ℝ (deriv u) x)
    (hξ : DifferentiableAt ℝ (fun s ↦ ξ s (u s)) x)
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s (u s)) x)
    (hpux : DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, u s, deriv u s)) x) :
    noetherCrit1D1 L ξ φ u x =
      (φ x (u x) - deriv u x * ξ x (u x)) * eulerLagrange1D1 L u x +
        deriv (noetherFlux1D1 L ξ φ u) x := by
  have harg : HasDerivAt (fun s ↦ (s, u s, deriv u s)) (1, deriv u x, deriv (deriv u) x) x :=
    (hasDerivAt_id x).prodMk (hu1.hasDerivAt.prodMk hu2.hasDerivAt)
  have hLc : HasDerivAt (fun s ↦ L (s, u s, deriv u s))
      ((fderiv ℝ L (x, u x, deriv u x)) (1, deriv u x, deriv (deriv u) x)) x :=
    hL.hasFDerivAt.comp_hasDerivAt x harg
  have hL_eval : (fderiv ℝ L (x, u x, deriv u x)) (1, deriv u x, deriv (deriv u) x) =
      partial1Dx L (x, u x, deriv u x) +
        partial1Du L (x, u x, deriv u x) * deriv u x +
        partial1Dux L (x, u x, deriv u x) * deriv (deriv u) x := by
    have hs : (1, deriv u x, deriv (deriv u) x) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          deriv u x • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          deriv (deriv u) x • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hs, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [partial1Dx_def, partial1Du_def, partial1Dux_def]
    ring
  rw [hL_eval] at hLc
  have hQ : HasDerivAt (fun s ↦ φ s (u s) - deriv u s * ξ s (u s))
      (deriv (fun s ↦ φ s (u s)) x -
        (deriv (deriv u) x * ξ x (u x) + deriv u x * deriv (fun s ↦ ξ s (u s)) x)) x :=
    hφ.hasDerivAt.sub (hu2.hasDerivAt.mul hξ.hasDerivAt)
  have hflux : HasDerivAt (noetherFlux1D1 L ξ φ u)
      ((partial1Dx L (x, u x, deriv u x) + partial1Du L (x, u x, deriv u x) * deriv u x +
          partial1Dux L (x, u x, deriv u x) * deriv (deriv u) x) * ξ x (u x) +
          L (x, u x, deriv u x) * deriv (fun s ↦ ξ s (u s)) x +
        (deriv (fun s ↦ partial1Dux L (s, u s, deriv u s)) x * (φ x (u x) - deriv u x * ξ x (u x)) +
          partial1Dux L (x, u x, deriv u x) * (deriv (fun s ↦ φ s (u s)) x -
            (deriv (deriv u) x * ξ x (u x) + deriv u x * deriv (fun s ↦ ξ s (u s)) x)))) x :=
    (hLc.mul hξ.hasDerivAt).add (hpux.hasDerivAt.mul hQ)
  rw [hflux.deriv, noetherCrit1D1_def, eulerLagrange1D1_def]
  ring

/-- **1D First-Order Noether Conservation Law**: when the infinitesimal criterion and the
Euler–Lagrange equation both vanish, `d/dx (noetherFlux1D1 L ξ φ u) = 0`. -/
theorem noether_conservation_1D1 {L : ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hL : DifferentiableAt ℝ L (x, u x, deriv u x))
    (hu1 : DifferentiableAt ℝ u x) (hu2 : DifferentiableAt ℝ (deriv u) x)
    (hξ : DifferentiableAt ℝ (fun s ↦ ξ s (u s)) x)
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s (u s)) x)
    (hpux : DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, u s, deriv u s)) x)
    (hcrit : noetherCrit1D1 L ξ φ u x = 0)
    (hEL : eulerLagrange1D1 L u x = 0) :
    deriv (noetherFlux1D1 L ξ φ u) x = 0 := by
  have hid := noether_identity_1D1 hL hu1 hu2 hξ hφ hpux
  rw [hcrit, hEL, mul_zero, zero_add] at hid
  exact hid.symm

end FirstOrderNoether1D

section IntegralInvariance1D

/-- **Induced Group Action on a 1D Lagrangian Integral** (`\label{actLag}`, lines 130–134):
changing variables via `y = xTilde x` transforms the action integral on the transformed domain
`xTilde a..xTilde b` back to an integral over `a..b` multiplied by `d(xTilde)/dx`. -/
theorem action1D_changeOfVariables {a b : ℝ} {L : ℝ × ℝ × ℝ → ℝ}
    {xTilde uTilde : ℝ → ℝ}
    (hx : ContinuousOn xTilde (Set.uIcc a b))
    (hx' : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt xTilde (deriv xTilde x) x)
    (hdx : ContinuousOn (deriv xTilde) (Set.uIcc a b))
    (hu : ContinuousOn uTilde (xTilde '' Set.uIcc a b))
    (hdu : ContinuousOn (deriv uTilde) (xTilde '' Set.uIcc a b))
    (hL : ContinuousOn L ((fun y ↦ (y, uTilde y, deriv uTilde y)) '' (xTilde '' Set.uIcc a b))) :
    ∫ y in xTilde a..xTilde b, L (y, uTilde y, deriv uTilde y) =
      ∫ x in a..b, L (xTilde x, uTilde (xTilde x), deriv uTilde (xTilde x)) * deriv xTilde x := by
  let g : ℝ → ℝ := fun y ↦ L (y, uTilde y, deriv uTilde y)
  have hg : ContinuousOn g (xTilde '' Set.uIcc a b) :=
    hL.comp (continuousOn_id.prodMk (hu.prodMk hdu)) (fun _ hy ↦ Set.mem_image_of_mem _ hy)
  exact (intervalIntegral.integral_comp_mul_deriv'' hx
    (fun x hxm ↦ (hx' x hxm).hasDerivWithinAt) hdx hg).symm

/-- **1D Infinitesimal Criterion of Invariance for Action Integrals** (`\label{infcrit}`,
lines 138–141): for a smooth one-parameter family of transformations
`ε ↦ (xTilde ε, uTilde ε, uxTilde ε)` through the identity at `ε = 0`, if the transformed action
integral over `a..b` is invariant near `ε = 0`, differentiating under the integral sign at `ε = 0`
yields `∫ x in a..b, noetherCrit1D1 L ξ φ u x = 0`. -/
theorem infinitesimal_criterion_integral_1D {a b : ℝ}
    {L : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    {xTilde uTilde uxTilde : ℝ → ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ}
    {U : Set ℝ} (hU_open : IsOpen U) (h0U : (0 : ℝ) ∈ U)
    (hL_diff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ L (x, u x, deriv u x))
    (hF_c1 : ContDiffOn ℝ 1
      (Function.uncurry fun ε x ↦
        L (xTilde ε x, uTilde ε x, uxTilde ε x) * deriv (xTilde ε) x)
      (U ×ˢ Set.uIcc a b))
    (hx0 : ∀ s, xTilde 0 s = s) (hu0 : ∀ s, uTilde 0 s = u s)
    (hux0 : ∀ x ∈ Set.uIcc a b, uxTilde 0 x = deriv u x)
    (hchain : ∀ x ∈ Set.uIcc a b, ∀ ε, deriv (xTilde ε) x * uxTilde ε x = deriv (uTilde ε) x)
    (hξ_at : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun ε ↦ xTilde ε x) (ξ x (u x)) 0)
    (hφ_at : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun ε ↦ uTilde ε x) (φ x (u x)) 0)
    (hdξ_at : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun ε ↦ deriv (xTilde ε) x) (deriv (fun s ↦ ξ s (u s)) x) 0)
    (hdφ_at : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun ε ↦ deriv (uTilde ε) x) (deriv (fun s ↦ φ s (u s)) x) 0)
    (hux_diff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun ε ↦ uxTilde ε x) 0)
    (hinv : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∫ x in a..b, L (xTilde ε x, uTilde ε x, uxTilde ε x) * deriv (xTilde ε) x) =
        ∫ x in a..b, L (x, u x, deriv u x)) :
    ∫ x in a..b, noetherCrit1D1 L ξ φ u x = 0 := by
  let F : ℝ → ℝ → ℝ := fun ε x ↦ L (xTilde ε x, uTilde ε x, uxTilde ε x) * deriv (xTilde ε) x
  have hI_deriv : HasDerivAt (fun ε ↦ ∫ x in a..b, F ε x)
      ((∫ x in a..b, fderiv ℝ (fun ε ↦ F ε x) 0) 1) 0 :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hU_open.mem_nhds h0U) hF_c1).hasDerivAt
  have hF_deriv_left : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      (U ×ˢ Set.uIcc a b) :=
    (hF_c1.fderiv_left hU_open (n := 0)).continuousOn
  have hfd_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun ε ↦ F ε x) 0) (Set.uIcc a b) :=
    hF_deriv_left.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨h0U, hx⟩
  have hI_deriv' : HasDerivAt (fun ε ↦ ∫ x in a..b, F ε x)
      (∫ x in a..b, noetherCrit1D1 L ξ φ u x) 0 := by
    refine hI_deriv.congr_deriv ?_
    have hpt_eq : Set.EqOn (fun x ↦ (fderiv ℝ (fun ε ↦ F ε x) 0) 1)
        (noetherCrit1D1 L ξ φ u) (Set.uIcc a b) := fun x hx ↦ by
      have hpt := hasDerivAt_oneParam_lag1D1_at_zero (hL_diff x hx) hx0 hu0 (hux0 x hx)
        (hchain x hx) (hξ_at x hx) (hφ_at x hx) (hdξ_at x hx) (hdφ_at x hx) (hux_diff x hx)
      change (fderiv ℝ (fun ε ↦ F ε x) 0) 1 = noetherCrit1D1 L ξ φ u x
      rw [hpt.hasFDerivAt.fderiv]
      simp
    rcases le_total a b with hab | hba
    · have hint_Ioc : MeasureTheory.IntegrableOn (fun x ↦ fderiv ℝ (fun ε ↦ F ε x) 0)
          (Set.Ioc a b) := by
        rw [← Set.uIoc_of_le hab]
        exact intervalIntegrable_iff.mp hfd_cont.intervalIntegrable
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        ContinuousLinearMap.integral_apply hint_Ioc]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        hpt_eq (Set.uIcc_of_le hab ▸ Set.Ioc_subset_Icc_self hx)
    · have hint_Ioc : MeasureTheory.IntegrableOn (fun x ↦ fderiv ℝ (fun ε ↦ F ε x) 0)
          (Set.Ioc b a) := by
        rw [← Set.uIoc_of_le hba]
        exact intervalIntegrable_iff.mp hfd_cont.intervalIntegrable.symm
      rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
        intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
        neg_apply, ContinuousLinearMap.integral_apply hint_Ioc]
      congr 1
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        hpt_eq (Set.uIcc_comm b a ▸ Set.uIcc_of_le hba ▸ Set.Ioc_subset_Icc_self hx)
  have hconst : HasDerivAt (fun ε ↦ ∫ x in a..b, F ε x) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (∫ x in a..b, L (x, u x, deriv u x))).congr_of_eventuallyEq hinv
  exact hI_deriv'.unique hconst

end IntegralInvariance1D

/-! ### 3. 1D Second-Order Noether's Theorem -/

section SecondOrderNoether1D

/-- Partial derivatives of a second-order 1D Lagrangian `L : ℝ × ℝ × ℝ × ℝ → ℝ`. -/
noncomputable def partial1D2x (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (1, 0, 0, 0)

/-- Partial derivative `∂L/∂u` of a second-order 1D Lagrangian. -/
noncomputable def partial1D2u (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (0, 1, 0, 0)

/-- Partial derivative `∂L/∂u_x` of a second-order 1D Lagrangian. -/
noncomputable def partial1D2ux (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (0, 0, 1, 0)

/-- Partial derivative `∂L/∂u_{xx}` of a second-order 1D Lagrangian. -/
noncomputable def partial1D2uxx (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ L p (0, 0, 0, 1)

lemma partial1D2x_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    partial1D2x L p = fderiv ℝ L p (1, 0, 0, 0) := by rfl

lemma partial1D2u_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    partial1D2u L p = fderiv ℝ L p (0, 1, 0, 0) := by rfl

lemma partial1D2ux_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    partial1D2ux L p = fderiv ℝ L p (0, 0, 1, 0) := by rfl

lemma partial1D2uxx_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    partial1D2uxx L p = fderiv ℝ L p (0, 0, 0, 1) := by rfl

/-- Second-order 1D Euler–Lagrange expression
`E(L) = ∂L/∂u - d/dx (∂L/∂u_x) + d²/dx² (∂L/∂u_{xx})`. -/
noncomputable def eulerLagrange1D2 (L : ℝ × ℝ × ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let p := fun s ↦ (s, u s, deriv u s, deriv (deriv u) s)
  partial1D2u L (p x) - deriv (fun s ↦ partial1D2ux L (p s)) x +
    deriv (deriv (fun s ↦ partial1D2uxx L (p s))) x

lemma eulerLagrange1D2_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    eulerLagrange1D2 L u x =
      partial1D2u L (x, u x, deriv u x, deriv (deriv u) x) -
        deriv (fun s ↦ partial1D2ux L (s, u s, deriv u s, deriv (deriv u) s)) x +
        deriv (deriv (fun s ↦ partial1D2uxx L (s, u s, deriv u s, deriv (deriv u) s))) x := by
  rfl

/-- Second-order 1D infinitesimal criterion expression:
`L_x ξ + L_u φ + L_{ux} φ_{[x]} + L_{uxx} φ_{[xx]} + L dξ/dx`. -/
noncomputable def noetherCrit1D2 (L : ℝ × ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  let p := (x, u x, deriv u x, deriv (deriv u) x)
  let phi1 := fun s ↦ deriv (fun t ↦ φ t (u t)) s - deriv u s * deriv (fun t ↦ ξ t (u t)) s
  let phi2 := deriv phi1 x - deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x
  partial1D2x L p * ξ x (u x) +
    partial1D2u L p * φ x (u x) +
    partial1D2ux L p * phi1 x +
    partial1D2uxx L p * phi2 +
    L p * deriv (fun t ↦ ξ t (u t)) x

lemma noetherCrit1D2_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    noetherCrit1D2 L ξ φ u x =
      partial1D2x L (x, u x, deriv u x, deriv (deriv u) x) * ξ x (u x) +
        partial1D2u L (x, u x, deriv u x, deriv (deriv u) x) * φ x (u x) +
        partial1D2ux L (x, u x, deriv u x, deriv (deriv u) x) *
          (deriv (fun t ↦ φ t (u t)) x - deriv u x * deriv (fun t ↦ ξ t (u t)) x) +
        partial1D2uxx L (x, u x, deriv u x, deriv (deriv u) x) *
          (deriv (fun s ↦ deriv (fun t ↦ φ t (u t)) s -
              deriv u s * deriv (fun t ↦ ξ t (u t)) s) x -
            deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x) +
        L (x, u x, deriv u x, deriv (deriv u) x) * deriv (fun t ↦ ξ t (u t)) x := by rfl

/-- Second-order 1D Noether conserved flux:
`L ξ + L_{ux} Q + L_{uxx} dQ/dx - Q d/dx (L_{uxx})` where `Q = φ - u_x ξ`. -/
noncomputable def noetherFlux1D2 (L : ℝ × ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  let p := fun s ↦ (s, u s, deriv u s, deriv (deriv u) s)
  let Q := fun s ↦ φ s (u s) - deriv u s * ξ s (u s)
  L (p x) * ξ x (u x) +
    partial1D2ux L (p x) * Q x +
    partial1D2uxx L (p x) * deriv Q x -
    Q x * deriv (fun s ↦ partial1D2uxx L (p s)) x

lemma noetherFlux1D2_def (L : ℝ × ℝ × ℝ × ℝ → ℝ) (ξ φ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    noetherFlux1D2 L ξ φ u x =
      L (x, u x, deriv u x, deriv (deriv u) x) * ξ x (u x) +
        partial1D2ux L (x, u x, deriv u x, deriv (deriv u) x) *
          (φ x (u x) - deriv u x * ξ x (u x)) +
        partial1D2uxx L (x, u x, deriv u x, deriv (deriv u) x) *
          deriv (fun s ↦ φ s (u s) - deriv u s * ξ s (u s)) x -
        (φ x (u x) - deriv u x * ξ x (u x)) *
          deriv (fun s ↦ partial1D2uxx L (s, u s, deriv u s, deriv (deriv u) s)) x := by rfl

/-- Prolongation infinitesimal formula for `u_{xx}`: differentiating the chain rule
`dxTilde/ds * uxxTilde = d(uxTilde)/ds` at `ε = 0` yields
`φ_{[xx]} = d/dx (dφ/dx - u_x dξ/dx) - u_{xx} dξ/dx`. -/
theorem hasDerivAt_prolongation2_at_zero {u : ℝ → ℝ}
    {xTilde uxTilde uxxTilde : ℝ → ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {x : ℝ}
    (hx0 : ∀ s, xTilde 0 s = s)
    (huxx0 : uxxTilde 0 x = deriv (deriv u) x)
    (hchain2 : ∀ ε, deriv (xTilde ε) x * uxxTilde ε x = deriv (uxTilde ε) x)
    (hdξ_at : HasDerivAt (fun ε ↦ deriv (xTilde ε) x) (deriv (fun s ↦ ξ s (u s)) x) 0)
    (hdux_at : HasDerivAt (fun ε ↦ deriv (uxTilde ε) x)
      (deriv (fun s ↦ deriv (fun t ↦ φ t (u t)) s - deriv u s * deriv (fun t ↦ ξ t (u t)) s) x)
      0)
    (huxx_diff : DifferentiableAt ℝ (fun ε ↦ uxxTilde ε x) 0) :
    HasDerivAt (fun ε ↦ uxxTilde ε x)
      (deriv (fun s ↦ deriv (fun t ↦ φ t (u t)) s - deriv u s * deriv (fun t ↦ ξ t (u t)) s) x -
        deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x) 0 := by
  have hdx0 : deriv (xTilde 0) x = 1 := by
    have : xTilde 0 = id := funext hx0
    simp [this]
  have h1 : HasDerivAt (fun ε ↦ deriv (xTilde ε) x * uxxTilde ε x)
      (deriv (fun s ↦ ξ s (u s)) x * uxxTilde 0 x +
        deriv (xTilde 0) x * deriv (fun ε ↦ uxxTilde ε x) 0) 0 :=
    hdξ_at.mul huxx_diff.hasDerivAt
  have h2 : (fun ε ↦ deriv (xTilde ε) x * uxxTilde ε x) = fun ε ↦ deriv (uxTilde ε) x :=
    funext hchain2
  rw [h2] at h1
  have heq := h1.unique hdux_at
  rw [hdx0, huxx0, one_mul] at heq
  have hd : deriv (fun ε ↦ uxxTilde ε x) 0 =
      deriv (fun s ↦ deriv (fun t ↦ φ t (u t)) s - deriv u s * deriv (fun t ↦ ξ t (u t)) s) x -
        deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x := by
    linarith
  rw [← hd]
  exact huxx_diff.hasDerivAt

private lemma contDiffAt_deriv {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ n (deriv f) x := by
  obtain ⟨U, hU_open, hxU, hU⟩ :=
    (hf.contDiffWithinAt (s := Set.univ)).contDiffOn' (m := ((n + 1 : ℕ) : WithTop ℕ∞)) le_rfl
      (by simp)
  have hU' : ContDiffOn ℝ (n + 1 : ℕ) f U := hU.mono fun _ hz ↦ ⟨by simp, hz⟩
  exact (hU'.deriv_of_isOpen hU_open le_rfl).contDiffAt (hU_open.mem_nhds hxU)

/-- **1D Second-Order Noether Identity**:
`noetherCrit1D2 L ξ φ u x = E(L) * Q + d/dx (noetherFlux1D2 L ξ φ u)` with `Q = φ - u_x ξ`. -/
theorem noether_identity_1D2 {L : ℝ × ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hL : DifferentiableAt ℝ L (x, u x, deriv u x, deriv (deriv u) x))
    (hu : ContDiffAt ℝ 3 u x)
    (hξ : ContDiffAt ℝ 2 (fun s ↦ ξ s (u s)) x)
    (hφ : ContDiffAt ℝ 2 (fun s ↦ φ s (u s)) x)
    (hpux : DifferentiableAt ℝ (fun s ↦ partial1D2ux L (s, u s, deriv u s, deriv (deriv u) s)) x)
    (hpuxx : ContDiffAt ℝ 2 (fun s ↦ partial1D2uxx L (s, u s, deriv u s, deriv (deriv u) s)) x) :
    noetherCrit1D2 L ξ φ u x =
      eulerLagrange1D2 L u x * (φ x (u x) - deriv u x * ξ x (u x)) +
        deriv (noetherFlux1D2 L ξ φ u) x := by
  let p : ℝ → ℝ × ℝ × ℝ × ℝ := fun s ↦ (s, u s, deriv u s, deriv (deriv u) s)
  let Q : ℝ → ℝ := fun s ↦ φ s (u s) - deriv u s * ξ s (u s)
  let phi1 : ℝ → ℝ := fun s ↦
    deriv (fun t ↦ φ t (u t)) s - deriv u s * deriv (fun t ↦ ξ t (u t)) s
  have hdu : ContDiffAt ℝ 2 (deriv u) x := contDiffAt_deriv hu
  have hddu : ContDiffAt ℝ 1 (deriv (deriv u)) x := contDiffAt_deriv hdu
  have hdξ : ContDiffAt ℝ 1 (deriv (fun t ↦ ξ t (u t))) x := contDiffAt_deriv hξ
  have hdφ : ContDiffAt ℝ 1 (deriv (fun t ↦ φ t (u t))) x := contDiffAt_deriv hφ
  have hdpuxx : ContDiffAt ℝ 1
      (deriv (fun s ↦ partial1D2uxx L (s, u s, deriv u s, deriv (deriv u) s))) x :=
    contDiffAt_deriv hpuxx
  have harg : HasDerivAt p (1, deriv u x, deriv (deriv u) x, deriv (deriv (deriv u)) x) x :=
    (hasDerivAt_id x).prodMk
      ((hu.differentiableAt (by decide)).hasDerivAt.prodMk
        ((hdu.differentiableAt (by decide)).hasDerivAt.prodMk
          (hddu.differentiableAt (by decide)).hasDerivAt))
  have hLc : HasDerivAt (fun s ↦ L (p s))
      ((fderiv ℝ L (p x)) (1, deriv u x, deriv (deriv u) x, deriv (deriv (deriv u)) x)) x :=
    hL.hasFDerivAt.comp_hasDerivAt x harg
  have hL_eval : (fderiv ℝ L (p x)) (1, deriv u x, deriv (deriv u) x, deriv (deriv (deriv u)) x) =
      partial1D2x L (p x) +
        partial1D2u L (p x) * deriv u x +
        partial1D2ux L (p x) * deriv (deriv u) x +
        partial1D2uxx L (p x) * deriv (deriv (deriv u)) x := by
    have hs : (1, deriv u x, deriv (deriv u) x, deriv (deriv (deriv u)) x) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
          deriv u x • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          deriv (deriv u) x • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          deriv (deriv (deriv u)) x • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hs, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [partial1D2x_def, partial1D2u_def, partial1D2ux_def, partial1D2uxx_def]
    ring
  rw [hL_eval] at hLc
  have hdu_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 2 (deriv u) s := hdu.eventually (by decide)
  have hξ_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 2 (fun t ↦ ξ t (u t)) s := hξ.eventually (by decide)
  have hφ_ev : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ 2 (fun t ↦ φ t (u t)) s := hφ.eventually (by decide)
  have hQ_eq_ev : deriv Q =ᶠ[𝓝 x] fun s ↦ phi1 s - deriv (deriv u) s * ξ s (u s) := by
    filter_upwards [hdu_ev, hξ_ev, hφ_ev] with s hs_du hs_ξ hs_φ
    have hQs : HasDerivAt Q
        (deriv (fun t ↦ φ t (u t)) s -
          (deriv (deriv u) s * ξ s (u s) + deriv u s * deriv (fun t ↦ ξ t (u t)) s)) s :=
      (hs_φ.differentiableAt (by decide)).hasDerivAt.sub
        ((hs_du.differentiableAt (by decide)).hasDerivAt.mul
          (hs_ξ.differentiableAt (by decide)).hasDerivAt)
    rw [hQs.deriv]
    simp only [phi1]
    ring
  have hphi1_d : HasDerivAt phi1
      (deriv (deriv (fun t ↦ φ t (u t))) x -
        (deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x +
          deriv u x * deriv (deriv (fun t ↦ ξ t (u t))) x)) x :=
    (hdφ.differentiableAt (by decide)).hasDerivAt.sub
      ((hdu.differentiableAt (by decide)).hasDerivAt.mul
        (hdξ.differentiableAt (by decide)).hasDerivAt)
  have hphi1_eq : deriv phi1 x =
      deriv (deriv (fun t ↦ φ t (u t))) x -
        (deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x +
          deriv u x * deriv (deriv (fun t ↦ ξ t (u t))) x) := hphi1_d.deriv
  have hdQ_deriv : HasDerivAt (deriv Q)
      (deriv phi1 x - (deriv (deriv (deriv u)) x * ξ x (u x) +
        deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x)) x := by
    have hsub := ((hdφ.differentiableAt (by decide)).hasDerivAt.sub
      ((hdu.differentiableAt (by decide)).hasDerivAt.mul
        (hdξ.differentiableAt (by decide)).hasDerivAt)).sub
      ((hddu.differentiableAt (by decide)).hasDerivAt.mul
        (hξ.differentiableAt (by decide)).hasDerivAt)
    refine (hsub.congr_of_eventuallyEq hQ_eq_ev).congr_deriv ?_
    rw [hphi1_eq]
  have hQ_deriv : HasDerivAt Q (phi1 x - deriv (deriv u) x * ξ x (u x)) x := by
    have h1 := (hφ.differentiableAt (by decide)).hasDerivAt.sub
      ((hdu.differentiableAt (by decide)).hasDerivAt.mul
        (hξ.differentiableAt (by decide)).hasDerivAt)
    refine h1.congr_deriv ?_
    simp only [phi1]
    ring
  have hflux : HasDerivAt (noetherFlux1D2 L ξ φ u)
      (((partial1D2x L (p x) + partial1D2u L (p x) * deriv u x +
            partial1D2ux L (p x) * deriv (deriv u) x +
            partial1D2uxx L (p x) * deriv (deriv (deriv u)) x) * ξ x (u x) +
          L (p x) * deriv (fun t ↦ ξ t (u t)) x) +
        (deriv (fun s ↦ partial1D2ux L (p s)) x * Q x +
          partial1D2ux L (p x) * (phi1 x - deriv (deriv u) x * ξ x (u x))) +
        (deriv (fun s ↦ partial1D2uxx L (p s)) x * deriv Q x +
          partial1D2uxx L (p x) * (deriv phi1 x - (deriv (deriv (deriv u)) x * ξ x (u x) +
            deriv (deriv u) x * deriv (fun t ↦ ξ t (u t)) x))) -
        ((phi1 x - deriv (deriv u) x * ξ x (u x)) * deriv (fun s ↦ partial1D2uxx L (p s)) x +
          Q x * deriv (deriv (fun s ↦ partial1D2uxx L (p s))) x)) x :=
    (((hLc.mul (hξ.differentiableAt (by decide)).hasDerivAt).add
      (hpux.hasDerivAt.mul hQ_deriv)).add
      ((hpuxx.differentiableAt (by decide)).hasDerivAt.mul hdQ_deriv)).sub
      (hQ_deriv.mul (hdpuxx.differentiableAt (by decide)).hasDerivAt)
  have hdQ_val : deriv Q x = phi1 x - deriv (deriv u) x * ξ x (u x) := hQ_deriv.deriv
  rw [hflux.deriv, hdQ_val]
  simp only [noetherCrit1D2_def, eulerLagrange1D2_def, p, Q, phi1]
  ring

/-- **1D Second-Order Noether Conservation Law**: when the second-order infinitesimal criterion
and Euler–Lagrange equation both vanish, `d/dx (noetherFlux1D2 L ξ φ u) = 0`. -/
theorem noether_conservation_1D2 {L : ℝ × ℝ × ℝ × ℝ → ℝ} {ξ φ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hL : DifferentiableAt ℝ L (x, u x, deriv u x, deriv (deriv u) x))
    (hu : ContDiffAt ℝ 3 u x)
    (hξ : ContDiffAt ℝ 2 (fun s ↦ ξ s (u s)) x)
    (hφ : ContDiffAt ℝ 2 (fun s ↦ φ s (u s)) x)
    (hpux : DifferentiableAt ℝ (fun s ↦ partial1D2ux L (s, u s, deriv u s, deriv (deriv u) s)) x)
    (hpuxx : ContDiffAt ℝ 2 (fun s ↦ partial1D2uxx L (s, u s, deriv u s, deriv (deriv u) s)) x)
    (hcrit : noetherCrit1D2 L ξ φ u x = 0)
    (hEL : eulerLagrange1D2 L u x = 0) :
    deriv (noetherFlux1D2 L ξ φ u) x = 0 := by
  have hid := noether_identity_1D2 hL hu hξ hφ hpux hpuxx
  rw [hcrit, hEL, zero_mul, zero_add] at hid
  exact hid.symm

end SecondOrderNoether1D

section ConcreteWitnesses

/-- Joint non-vacuity witness for `se2_invariant_lagrangian_pdes`: the Euclidean curvature
1-form Lagrangian `L(x, u, u_x, u_{xx}) = u_{xx} / (1 + u_x^2)` is `C^1` and locally
`SE(2)`-invariant around the group identity at `(1, 2, 1, 3)` with `L = 3/2 ≠ 0`. -/
theorem se2_curvature_integrand_witness :
    let L : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2 / (1 + q.2.2.1 ^ 2)
    DifferentiableAt ℝ L (1, 2, 1, 3) ∧
    (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0),
      L ((se2Transform p.1 p.2.1 p.2.2 (1, 2)).1, (se2Transform p.1 p.2.1 p.2.2 (1, 2)).2,
        se2Prolong1 p.1 1, se2Prolong2 p.1 1 3) * (Real.cos p.1 - Real.sin p.1 * 1) =
      L (1, 2, 1, 3)) ∧
    L (1, 2, 1, 3) = 3 / 2 := by
  intro L
  have hd : DifferentiableAt ℝ L (1, 2, 1, 3) := by
    dsimp [L]
    fun_prop (disch := norm_num)
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.1 - Real.sin p.1 * (1 : ℝ)) := by
    fun_prop
  have hne : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0), Real.cos p.1 - Real.sin p.1 * (1 : ℝ) ≠ 0 :=
    hcont.continuousAt.eventually_ne (by simp)
  refine ⟨hd, hne.mono fun p hp ↦ ?_, by norm_num [L]⟩
  simp only [L, se2Prolong1_def, se2Prolong2_def]
  have hsq : Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.1
  have hp' : Real.cos p.1 - Real.sin p.1 ≠ 0 := by simpa only [mul_one] using hp
  have hid : 1 + ((Real.sin p.1 + Real.cos p.1 * 1) / (Real.cos p.1 - Real.sin p.1 * 1)) ^ 2 =
      2 / (Real.cos p.1 - Real.sin p.1) ^ 2 := by
    simp only [mul_one]
    rw [div_pow, one_add_div (pow_ne_zero 2 hp')]
    congr 1
    linear_combination 2 * hsq
  rw [hid]
  simp only [mul_one]
  field_simp [hp']
  ring

/-- Joint non-vacuity witness for `noether_conservation_1D1`: the free-particle Lagrangian
`L(x, u, u_x) = u_x^2 / 2` is translation-invariant (`ξ = 1`, `φ = 0`), has Euler–Lagrange
solution `u(x) = 3x + 1`, and satisfies `d/dx (noetherFlux1D1 L ξ φ u) = 0`. -/
theorem free_particle_noether_witness (x : ℝ) :
    let L : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2 ^ 2 / 2
    let ξ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → ℝ := fun s ↦ 3 * s + 1
    noetherCrit1D1 L ξ φ u x = 0 ∧ eulerLagrange1D1 L u x = 0 ∧
      deriv (noetherFlux1D1 L ξ φ u) x = 0 := by
  intro L ξ φ u
  have hdu : ∀ s, deriv u s = 3 := fun s ↦ by
    have hd : HasDerivAt (fun y ↦ 3 * y + 1) 3 s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul 3).add_const (1 : ℝ)
    exact hd.deriv
  have hL_fderiv : ∀ p : ℝ × ℝ × ℝ,
      HasFDerivAt L
        (p.2.2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    fun p ↦ by
      have hsnd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
        (hasFDerivAt_snd.comp p hasFDerivAt_snd)
      have hsq := hsnd.pow 2
      have hhalf : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (2 : ℝ)⁻¹ * q.2.2 ^ 2)
          ((2 : ℝ)⁻¹ • ((2 • p.2.2 ^ (2 - 1)) •
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
        hsq.const_smul (2 : ℝ)⁻¹
      convert hhalf using 1
      · ext q; simp [L, div_eq_mul_inv, mul_comm]
      · refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [two_smul, smul_eq_mul]
        ring
  have hp_val : ∀ p, partial1Dx L p = 0 ∧ partial1Du L p = 0 ∧ partial1Dux L p = p.2.2 := by
    intro p
    have hfd := (hL_fderiv p).fderiv
    refine ⟨?_, ?_, ?_⟩
    · simp [partial1Dx_def, hfd]
    · simp [partial1Du_def, hfd]
    · simp [partial1Dux_def, hfd]
  have hcrit : noetherCrit1D1 L ξ φ u x = 0 := by
    simp only [noetherCrit1D1_def, ξ, φ, deriv_const']
    rw [(hp_val _).1, (hp_val _).2.1, (hp_val _).2.2]
    ring
  have hEL : eulerLagrange1D1 L u x = 0 := by
    have hfun : (fun s ↦ partial1Dux L (s, u s, deriv u s)) = fun _ ↦ 3 :=
      funext fun s ↦ by rw [(hp_val _).2.2, hdu s]
    simp only [eulerLagrange1D1_def, (hp_val _).2.1, hfun, deriv_const']
    ring
  have hL_diff : DifferentiableAt ℝ L (x, u x, deriv u x) := (hL_fderiv _).differentiableAt
  have hu1 : DifferentiableAt ℝ u x := by fun_prop
  have hu2 : DifferentiableAt ℝ (deriv u) x := by
    have : deriv u = fun _ ↦ 3 := funext hdu
    rw [this]; exact differentiableAt_const 3
  have hpux : DifferentiableAt ℝ (fun s ↦ partial1Dux L (s, u s, deriv u s)) x := by
    have hfun : (fun s ↦ partial1Dux L (s, u s, deriv u s)) = fun _ ↦ 3 :=
      funext fun s ↦ by rw [(hp_val _).2.2, hdu s]
    rw [hfun]; exact differentiableAt_const 3
  exact ⟨hcrit, hEL, noether_conservation_1D1 hL_diff hu1 hu2
    (differentiableAt_const _) (differentiableAt_const _) hpux hcrit hEL⟩

/-- Joint non-vacuity witness for `noether_conservation_1D2`: the second-order Lagrangian
`L(x, u, u_x, u_{xx}) = u_{xx}^2 / 2` is `x`-translation-invariant (`ξ = 1`, `φ = 0`), has
Euler–Lagrange solution `u(x) = x^3 / 6 + x` (with `u'''(x) = 1 ≠ 0`), conserved flux
`noetherFlux1D2 L ξ φ u x = 1`, and `d/dx (noetherFlux1D2 L ξ φ u) = 0`. -/
theorem noether_1D2_cubic_witness (x : ℝ) :
    let L : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2 ^ 2 / 2
    let ξ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → ℝ := fun s ↦ s ^ 3 / 6 + s
    noetherCrit1D2 L ξ φ u x = 0 ∧ eulerLagrange1D2 L u x = 0 ∧
      noetherFlux1D2 L ξ φ u x = 1 ∧ deriv (noetherFlux1D2 L ξ φ u) x = 0 := by
  intro L ξ φ u
  have hdu : ∀ s, deriv u s = s ^ 2 / 2 + 1 := fun s ↦ by
    have hd : HasDerivAt u (s ^ 2 / 2 + 1) s := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6 + y) (3 * s ^ 2 / 6 + 1) s :=
        ((hasDerivAt_pow 3 s).div_const 6).add (hasDerivAt_id s)
      exact h1.congr_deriv (by ring)
    exact hd.deriv
  have hddu : ∀ s, deriv (deriv u) s = s := fun s ↦ by
    rw [funext hdu]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + 1) (2 * s / 2) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const 2).add_const (1 : ℝ)
    exact (hd.congr_deriv (by ring)).deriv
  have hL_fderiv : ∀ p : ℝ × ℝ × ℝ × ℝ,
      HasFDerivAt L
        (p.2.2.2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
        p := fun p ↦ by
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
        p := hasFDerivAt_snd.comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd)
    convert (hsnd.pow 2).const_smul (2 : ℝ)⁻¹ using 1
    · ext q; simp [L, div_eq_mul_inv, mul_comm]
    · refine ContinuousLinearMap.ext fun _ ↦ ?_
      simp [two_smul, smul_eq_mul]; ring
  have hp_val : ∀ p, partial1D2x L p = 0 ∧ partial1D2u L p = 0 ∧
      partial1D2ux L p = 0 ∧ partial1D2uxx L p = p.2.2.2 := fun p ↦ by
    have hfd := (hL_fderiv p).fderiv
    exact ⟨by simp [partial1D2x_def, hfd], by simp [partial1D2u_def, hfd],
      by simp [partial1D2ux_def, hfd], by simp [partial1D2uxx_def, hfd]⟩
  have hpuxx_fun : (fun s ↦ partial1D2uxx L (s, u s, deriv u s, deriv (deriv u) s)) = id :=
    funext fun s ↦ by simp [(hp_val _).2.2.2, hddu s]
  have hpux_fun : (fun s ↦ partial1D2ux L (s, u s, deriv u s, deriv (deriv u) s)) =
      fun _ ↦ 0 := funext fun s ↦ (hp_val _).2.2.1
  have hQ_fun : (fun s ↦ φ s (u s) - deriv u s * ξ s (u s)) = fun s ↦ -(s ^ 2 / 2 + 1) :=
    funext fun s ↦ by simp [ξ, φ, hdu s]
  have hcrit : noetherCrit1D2 L ξ φ u x = 0 := by
    simp only [noetherCrit1D2_def, ξ, φ, deriv_const', (hp_val _).1, (hp_val _).2.1,
      (hp_val _).2.2.1, (hp_val _).2.2.2, mul_zero, sub_zero, zero_mul, add_zero]
  have hEL : eulerLagrange1D2 L u x = 0 := by
    simp only [eulerLagrange1D2_def, (hp_val _).2.1, hpux_fun, hpuxx_fun, deriv_const', deriv_id']
    ring
  have hflux_fun : noetherFlux1D2 L ξ φ u = fun _ ↦ 1 := by
    ext s
    have hdQ_s : deriv (fun r ↦ φ r (u r) - deriv u r * ξ r (u r)) s = -s := by
      rw [hQ_fun]
      have hd : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2 + 1)) (-s) s :=
        ((((hasDerivAt_pow 2 s).div_const 2).add_const (1 : ℝ)).neg.congr_deriv (by ring))
      exact hd.deriv
    simp only [noetherFlux1D2_def, L, ξ, φ, (hp_val _).2.2.1, (hp_val _).2.2.2,
      hdu s, hddu s, hddu, hdQ_s, deriv_id'']
    ring
  refine ⟨hcrit, hEL, by rw [hflux_fun], by rw [hflux_fun, deriv_const']⟩

end ConcreteWitnesses

end Papers.arxiv_2304_10913
