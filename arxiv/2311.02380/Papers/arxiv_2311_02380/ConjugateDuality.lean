module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Herbert Egger and Michael Mandlmayr,
"On implicit interpolation models for nonlinear anisotropic magnetic material behavior",
arXiv:2311.02380 (v1), https://arxiv.org/abs/2311.02380v1.
Original paper copyright (c) 2023 Herbert Egger and Michael Mandlmayr, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2311_02380/README.md.
-/

public import Papers.arxiv_2311_02380.AxisCurves
public import Papers.arxiv_2311_02380.WeightedLp

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Axis Energy Duality and Nonlinear Proportional Conjugacy

Formalization of one-dimensional dual axis energies, Young and Legendre--Fenchel duality along
principal axes, proportionality equivalences between principal B--H curves and inverse axis
(co)energies, and two-dimensional Legendre--Fenchel conjugacy for the nonlinear proportional
anisotropic model in Egger and Mandlmayr (`arXiv:2311.02380v1`).

## Main declarations

* **One-dimensional dual axis energy and Young duality**:
  * `MagneticAnisotropy.axisEnergy`, `MagneticAnisotropy.invAxisEnergy`,
    `MagneticAnisotropy.hasDerivAt_axisEnergy`, `MagneticAnisotropy.contDiff_axisEnergy`,
    `MagneticAnisotropy.strictConvexOn_axisEnergy`, `MagneticAnisotropy.convexOn_axisEnergy`,
    `MagneticAnisotropy.invAxisEnergy_axisEnergy`, `MagneticAnisotropy.axisEnergy_invAxisEnergy`,
    `MagneticAnisotropy.strictConcaveOn_invAxisEnergy`,
    `MagneticAnisotropy.not_convexOn_invAxisEnergy`.
  * `MagneticAnisotropy.axisCoenergy_add_axisEnergy_self`,
    `MagneticAnisotropy.mul_le_axisCoenergy_add_axisEnergy`,
    `MagneticAnisotropy.mul_eq_axisCoenergy_add_axisEnergy_iff`,
    `MagneticAnisotropy.mul_eq_axisCoenergy_add_axisEnergy_iff_invBHCurve`.
  * `MagneticAnisotropy.axisEnergy_linearBHCurve`,
    `MagneticAnisotropy.invAxisEnergy_linearBHCurve`.
  * `MagneticAnisotropy.proportional_invAxisCoenergy_iff_eq_rescale`,
    `MagneticAnisotropy.proportional_invAxisCoenergy_iff_invAxisEnergy`.
* **Two-dimensional nonlinear proportional potentials and Legendre--Fenchel conjugacy**:
  * `MagneticAnisotropy.proportionalCoenergy`, `MagneticAnisotropy.proportionalEnergy`,
    `MagneticAnisotropy.proportionalDualFlux`, `MagneticAnisotropy.proportionalDualField`.
  * `MagneticAnisotropy.convexOn_proportionalCoenergy`,
    `MagneticAnisotropy.convexOn_proportionalEnergy`,
    `MagneticAnisotropy.isAxisCollinear_proportionalDualFlux`,
    `MagneticAnisotropy.proportionalCoenergy_linearBHCurve`,
    `MagneticAnisotropy.proportionalEnergy_linearBHCurve`.
  * `MagneticAnisotropy.inner_le_proportionalCoenergy_add_proportionalEnergy`,
    `MagneticAnisotropy.weightedLpNorm_dual_proportionalDualFlux`,
    `MagneticAnisotropy.inner_proportionalDualFlux`,
    `MagneticAnisotropy.inner_eq_proportionalCoenergy_add_proportionalEnergy_iff`,
    `MagneticAnisotropy.eq_proportionalDualFlux_iff`.
  * `MagneticAnisotropy.hasGradientAt_proportionalCoenergy`,
    `MagneticAnisotropy.fluxFromCoenergy_proportionalCoenergy`,
    `MagneticAnisotropy.hasGradientAt_proportionalEnergy`,
    `MagneticAnisotropy.fieldFromEnergy_proportionalEnergy`.
  * `MagneticAnisotropy.fenchelConjugate_proportionalEnergy`,
    `MagneticAnisotropy.fenchelConjugate_proportionalCoenergy`,
    `MagneticAnisotropy.fluxFromCoenergy_eq_iff_fieldFromEnergy_eq`.

## Source correspondence

* Section 1 (`\label{eq:1}`, `\label{eq:4}`, `anisotropic.tex:41–47, 70–76`): convex duality
  between magnetic energy `w(b)` and coenergy `w_*(h)` and equivalence of constitutive gradient
  laws `b = ∇_h w_*(h)` and `h = ∇_b w(b)`.
* Sections 2.1, 2.5, and 2.6 (`\label{ass:1}`, `\label{lem:5}`, `\label{eq:special}`,
  `\label{wec:2.6}`, `anisotropic.tex:94–106, 185–212`): transfer of principal-axis assumptions to
  the dual energy formulation, proportionality equivalence `\hat h_1(w_*) = \lambda \hat h_2(w_*)`
  versus `\hat b_1(w) = \lambda^{-1} \hat b_2(w)`, and convexity of the explicit proportional
  coenergy/energy functionals.
* Section 3 (`\label{eq:ex1}`, `\label{eq:ex1b}`, `anisotropic.tex:220–228, 254–271`): linear
  principal-axis dual energy formulas `\hat b_i(w) = \sqrt{2w} / c_i`, specialization of the
  proportional potentials to `exampleCoenergy` and `exampleEnergy`, and exact Legendre--Fenchel
  conjugacy for the nonlinear proportional setting with conjugate exponent `p = n / (n - 1)`.

## Formalization notes

* Section 2.6 (`\label{wec:2.6}`, `anisotropic.tex:208`) transfers the properties claimed for the
  inverse axis coenergies in Section 2.2 (`anisotropic.tex:112`) to the inverse axis energies
  `\hat b_i(w)`; since `axisEnergy` is strictly convex and strictly increasing on `[0, ∞)`,
  `invAxisEnergy` is strictly concave on `[0, ∞)` (`strictConcaveOn_invAxisEnergy`) rather than
  convex (`not_convexOn_invAxisEnergy`).
* Section 3 (`anisotropic.tex:269`) writes `h = \nabla_b w(h)` instead of `h = \nabla_b w(b)` when
  stating the equivalence with `b = \nabla_h w_*(h)`; formalized with argument `b` in
  `fluxFromCoenergy_eq_iff_fieldFromEnergy_eq`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_02380

namespace MagneticAnisotropy

/-! ### 1. One-Dimensional Dual Axis Energy and Young / Legendre--Fenchel Duality -/

section AxisEnergy

/-- Integrated dual axis energy `w_i(t) = ∫₀^t b⁻¹(s) ds`, defined as the axis coenergy of the
global inverse curve `invBHCurve b`. -/
noncomputable def axisEnergy (b : ℝ → ℝ) (t : ℝ) : ℝ := axisCoenergy (invBHCurve b) t

theorem axisEnergy_def (b : ℝ → ℝ) (t : ℝ) :
    axisEnergy b t = axisCoenergy (invBHCurve b) t := rfl

@[simp]
theorem axisEnergy_zero (b : ℝ → ℝ) : axisEnergy b 0 = 0 :=
  axisCoenergy_zero (invBHCurve b)

/-- Inverse axis energy function `w ↦ b̂_i(w)` for `w > 0`, extended by `0` on `w ≤ 0`, defined as
`invAxisCoenergy (invBHCurve b) w`. -/
noncomputable def invAxisEnergy (b : ℝ → ℝ) (w : ℝ) : ℝ := invAxisCoenergy (invBHCurve b) w

theorem invAxisEnergy_def (b : ℝ → ℝ) (w : ℝ) :
    invAxisEnergy b w = invAxisCoenergy (invBHCurve b) w := rfl

@[simp]
theorem invAxisEnergy_of_nonpos {b : ℝ → ℝ} {w : ℝ} (hw : w ≤ 0) : invAxisEnergy b w = 0 :=
  invAxisCoenergy_of_nonpos hw

/-- `invAxisEnergy b` vanishes at `0`. -/
theorem invAxisEnergy_zero (b : ℝ → ℝ) : invAxisEnergy b 0 = 0 :=
  invAxisEnergy_of_nonpos le_rfl

/-- Double-inverse identity `invBHCurve (invBHCurve b) s = b s` for a principal B--H curve. -/
theorem invBHCurve_invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) :
    invBHCurve (invBHCurve b) s = b s := by
  apply hb.invBHCurve.bijective.injective
  rw [apply_invBHCurve hb.invBHCurve s, invBHCurve_apply hb s]

/-- Dualizing `axisEnergy` along `invBHCurve b` recovers `axisCoenergy b`. -/
theorem axisEnergy_invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) :
    axisEnergy (invBHCurve b) s = axisCoenergy b s := by
  rw [axisEnergy_def, show invBHCurve (invBHCurve b) = b from funext (invBHCurve_invBHCurve hb)]

/-- Fundamental theorem of calculus for `axisEnergy`: its derivative is `invBHCurve b`. -/
theorem hasDerivAt_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    HasDerivAt (axisEnergy b) (invBHCurve b t) t :=
  hasDerivAt_axisCoenergy hb.invBHCurve t

/-- Derivative of `axisEnergy b`. -/
theorem deriv_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    deriv (axisEnergy b) t = invBHCurve b t :=
  (hasDerivAt_axisEnergy hb t).deriv

/-- `axisEnergy b` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ContDiff ℝ ∞ (axisEnergy b) :=
  contDiff_axisCoenergy hb.invBHCurve

/-- Evenness of `axisEnergy b`. -/
theorem axisEnergy_neg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    axisEnergy b (-t) = axisEnergy b t :=
  axisCoenergy_neg hb.invBHCurve t

/-- `axisEnergy b` depends only on `|t|`. -/
theorem axisEnergy_abs {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    axisEnergy b |t| = axisEnergy b t :=
  axisCoenergy_abs hb.invBHCurve t

/-- Nonnegativity of `axisEnergy b t`. -/
theorem axisEnergy_nonneg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (t : ℝ) :
    0 ≤ axisEnergy b t :=
  axisCoenergy_nonneg hb.invBHCurve t

theorem axisEnergy_eq_zero_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {t : ℝ} :
    axisEnergy b t = 0 ↔ t = 0 :=
  axisCoenergy_eq_zero_iff hb.invBHCurve

theorem axisEnergy_pos_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {t : ℝ} :
    0 < axisEnergy b t ↔ t ≠ 0 :=
  axisCoenergy_pos_iff hb.invBHCurve

/-- `axisEnergy b` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictMonoOn (axisEnergy b) (Set.Ici 0) :=
  strictMonoOn_axisCoenergy hb.invBHCurve

/-- `axisEnergy b` is strictly convex on `ℝ`. -/
theorem strictConvexOn_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictConvexOn ℝ Set.univ (axisEnergy b) :=
  strictConvexOn_axisCoenergy hb.invBHCurve

/-- `axisEnergy b` is convex on `ℝ`. -/
theorem convexOn_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ConvexOn ℝ Set.univ (axisEnergy b) :=
  convexOn_axisCoenergy hb.invBHCurve

/-- Nonnegativity of `invAxisEnergy b w`. -/
theorem invAxisEnergy_nonneg {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (w : ℝ) :
    0 ≤ invAxisEnergy b w :=
  invAxisCoenergy_nonneg hb.invBHCurve w

/-- Left inverse identity `invAxisEnergy b (axisEnergy b t) = t` for `0 ≤ t`. -/
theorem invAxisEnergy_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {t : ℝ} (ht : 0 ≤ t) :
    invAxisEnergy b (axisEnergy b t) = t :=
  invAxisCoenergy_axisCoenergy hb.invBHCurve ht

/-- Right inverse identity `axisEnergy b (invAxisEnergy b w) = w` for `0 ≤ w`. -/
theorem axisEnergy_invAxisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {w : ℝ} (hw : 0 ≤ w) :
    axisEnergy b (invAxisEnergy b w) = w :=
  axisCoenergy_invAxisCoenergy hb.invBHCurve hw

theorem invAxisEnergy_pos_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {w : ℝ} :
    0 < invAxisEnergy b w ↔ 0 < w :=
  invAxisCoenergy_pos_iff hb.invBHCurve

/-- `invAxisEnergy b` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_invAxisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    StrictConcaveOn ℝ (Set.Ici 0) (invAxisEnergy b) :=
  strictConcaveOn_invAxisCoenergy hb.invBHCurve

/-- `invAxisEnergy b` is not convex on `[0, ∞)`. -/
theorem not_convexOn_invAxisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    ¬ ConvexOn ℝ (Set.Ici 0) (invAxisEnergy b) :=
  not_convexOn_invAxisCoenergy hb.invBHCurve

/-- One-dimensional Young equality along a principal B--H curve:
`axisCoenergy b s + axisEnergy b (b s) = s * b s`. -/
theorem axisCoenergy_add_axisEnergy_self {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s : ℝ) :
    axisCoenergy b s + axisEnergy b (b s) = s * b s := by
  let φ : ℝ → ℝ := fun x ↦ axisCoenergy b x + axisEnergy b (b x) - x * b x
  have hderiv (x : ℝ) : HasDerivAt φ 0 x := by
    have h1 := hasDerivAt_axisCoenergy hb x
    have h2 := (hasDerivAt_axisEnergy hb (b x)).comp x (hb.differentiable x).hasDerivAt
    have h3 := (hasDerivAt_id x).mul (hb.differentiable x).hasDerivAt
    refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
    rw [invBHCurve_apply hb x, id_eq]
    ring
  have hconst : φ s = φ 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hderiv x).differentiableAt)
      (fun x ↦ (hderiv x).deriv) s 0
  have h0 : φ 0 = 0 := by
    simp [φ, hb.apply_zero]
  linarith

private lemma lt_axisCoenergy_add_axisEnergy_of_ne {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {s t : ℝ} (hne : t ≠ b s) :
    s * t < axisCoenergy b s + axisEnergy b t := by
  let ψ : ℝ → ℝ := fun x ↦ axisCoenergy b s + axisEnergy b x - s * x
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (invBHCurve b x - s) x := by
    have h1 := (hasDerivAt_axisEnergy hb x).const_add (axisCoenergy b s)
    have h2 : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    exact h1.fun_sub h2
  have hψ_cont : Continuous ψ :=
    (show Differentiable ℝ ψ from fun x ↦ (hψ_deriv x).differentiableAt).continuous
  have hψ0 : ψ (b s) = 0 := by
    dsimp [ψ]
    linarith [axisCoenergy_add_axisEnergy_self hb s]
  suffices 0 < ψ t by dsimp [ψ] at this; linarith
  rw [← hψ0]
  rcases hne.lt_or_gt with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Iic (b s)) hψ_cont.continuousOn ?_
      hlt.le le_rfl hlt
    rw [interior_Iic]
    intro x hx
    rw [(hψ_deriv x).deriv, sub_neg, ← invBHCurve_apply hb s]
    exact hb.invBHCurve.strictMono hx
  · refine strictMonoOn_of_deriv_pos (convex_Ici (b s)) hψ_cont.continuousOn ?_
      le_rfl hgt.le hgt
    rw [interior_Ici]
    intro x hx
    rw [(hψ_deriv x).deriv, sub_pos, ← invBHCurve_apply hb s]
    exact hb.invBHCurve.strictMono hx

/-- One-dimensional Young inequality pairing `axisCoenergy b` and `axisEnergy b`. -/
theorem mul_le_axisCoenergy_add_axisEnergy {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) (s t : ℝ) :
    s * t ≤ axisCoenergy b s + axisEnergy b t := by
  rcases eq_or_ne t (b s) with rfl | hne
  · exact (axisCoenergy_add_axisEnergy_self hb s).symm.le
  · exact (lt_axisCoenergy_add_axisEnergy_of_ne hb hne).le

/-- Equality holds in the one-dimensional Young inequality if and only if `t = b s`. -/
theorem mul_eq_axisCoenergy_add_axisEnergy_iff {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {s t : ℝ} :
    s * t = axisCoenergy b s + axisEnergy b t ↔ t = b s := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, ?_⟩
  · exact (lt_axisCoenergy_add_axisEnergy_of_ne hb hne).ne heq
  · rintro rfl
    exact (axisCoenergy_add_axisEnergy_self hb s).symm

/-- Equality holds in the one-dimensional Young inequality if and only if `s = invBHCurve b t`. -/
theorem mul_eq_axisCoenergy_add_axisEnergy_iff_invBHCurve {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {s t : ℝ} :
    s * t = axisCoenergy b s + axisEnergy b t ↔ s = invBHCurve b t := by
  rw [mul_eq_axisCoenergy_add_axisEnergy_iff hb]
  exact ⟨fun h ↦ by rw [h, invBHCurve_apply hb], fun h ↦ by rw [h, apply_invBHCurve hb]⟩

private lemma invBHCurve_linearBHCurve_eq {c : ℝ} (hc : c ≠ 0) :
    invBHCurve (linearBHCurve c) = linearBHCurve c⁻¹ := by
  ext t
  rw [invBHCurve_linearBHCurve hc t, linearBHCurve_apply]
  field_simp [hc]

/-- Explicit quadratic formula `(1 / 2) * c² * t²` for `axisEnergy (linearBHCurve c)` (`c ≠ 0`). -/
theorem axisEnergy_linearBHCurve {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    axisEnergy (linearBHCurve c) t = (1 / 2 : ℝ) * c ^ 2 * t ^ 2 := by
  rw [axisEnergy_def, invBHCurve_linearBHCurve_eq hc, axisCoenergy_linearBHCurve]
  field_simp [hc]

/-- Explicit square-root formula `√(2 w) / c` for `invAxisEnergy (linearBHCurve c)` (`0 < c`,
`0 ≤ w`). -/
theorem invAxisEnergy_linearBHCurve {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : 0 ≤ w) :
    invAxisEnergy (linearBHCurve c) w = Real.sqrt (2 * w) / c := by
  rw [invAxisEnergy_def, invBHCurve_linearBHCurve_eq hc.ne',
    invAxisCoenergy_linearBHCurve (inv_pos.2 hc) hw, div_eq_inv_mul]

/-- Proportionality `ĥ₁(w) = lam * ĥ₂(w)` of inverse axis coenergies on `(0, ∞)` is equivalent to
the principal-curve rescaling `b₁(s) = lam⁻¹ * b₂(lam⁻¹ * s)`. -/
theorem proportional_invAxisCoenergy_iff_eq_rescale {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {lam : ℝ} (hlam : 0 < lam) :
    (∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) ↔
      (∀ s : ℝ, b₁ s = lam⁻¹ * b₂ (lam⁻¹ * s)) := by
  constructor
  · intro hprop
    have hco_nonneg (r : ℝ) (hr : 0 ≤ r) : axisCoenergy b₁ (lam * r) = axisCoenergy b₂ r := by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · rw [mul_zero, axisCoenergy_zero, axisCoenergy_zero]
      · set w := axisCoenergy b₂ r
        have hw : 0 < w := (axisCoenergy_pos_iff hb₂).2 hr_pos.ne'
        have hinv : invAxisCoenergy b₁ w = lam * r := by
          rw [hprop w hw, invAxisCoenergy_axisCoenergy hb₂ hr]
        rw [← hinv, axisCoenergy_invAxisCoenergy hb₁ hw.le]
    have hco (r : ℝ) : axisCoenergy b₁ (lam * r) = axisCoenergy b₂ r := by
      rcases le_total 0 r with hr | hr
      · exact hco_nonneg r hr
      · rw [← axisCoenergy_neg hb₁ (lam * r), ← mul_neg, hco_nonneg (-r) (neg_nonneg.2 hr),
          axisCoenergy_neg hb₂ r]
    intro s
    set r := lam⁻¹ * s
    have hd1 : HasDerivAt (fun x ↦ axisCoenergy b₁ (lam * x)) (b₁ (lam * r) * lam) r :=
      (hasDerivAt_axisCoenergy hb₁ (lam * r)).comp r
        (by simpa using (hasDerivAt_id r).const_mul lam)
    have hd2 : HasDerivAt (axisCoenergy b₂) (b₂ r) r :=
      hasDerivAt_axisCoenergy hb₂ r
    have heq_deriv : b₁ (lam * r) * lam = b₂ r :=
      (hd1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hco x).symm)).unique hd2
    have hlr : lam * r = s := mul_inv_cancel_left₀ hlam.ne' s
    rw [hlr] at heq_deriv
    rw [← heq_deriv]
    field_simp [hlam.ne']
  · intro hresc w _
    rw [show b₁ = fun s ↦ lam⁻¹ * b₂ (lam⁻¹ * s) from funext hresc]
    exact invAxisCoenergy_rescale hb₂ hlam w

/-- Proportionality `ĥ₁(w) = lam * ĥ₂(w)` of inverse axis coenergies on `(0, ∞)` is equivalent to
inverse proportionality `b̂₁(w) = lam⁻¹ * b̂₂(w)` of inverse axis energies on `(0, ∞)`. -/
theorem proportional_invAxisCoenergy_iff_invAxisEnergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {lam : ℝ} (hlam : 0 < lam) :
    (∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) ↔
      (∀ w > 0, invAxisEnergy b₁ w = lam⁻¹ * invAxisEnergy b₂ w) := by
  simp only [invAxisEnergy_def]
  rw [proportional_invAxisCoenergy_iff_eq_rescale hb₁ hb₂ hlam,
    proportional_invAxisCoenergy_iff_eq_rescale hb₁.invBHCurve hb₂.invBHCurve (inv_pos.2 hlam)]
  simp only [inv_inv]
  constructor
  · intro h t
    apply hb₁.bijective.injective
    rw [apply_invBHCurve hb₁ t, h, inv_mul_cancel_left₀ hlam.ne',
      apply_invBHCurve hb₂ (lam * t), inv_mul_cancel_left₀ hlam.ne']
  · intro h s
    apply hb₁.invBHCurve.bijective.injective
    rw [invBHCurve_apply hb₁ s, h, mul_inv_cancel_left₀ hlam.ne',
      invBHCurve_apply hb₂ (lam⁻¹ * s), mul_inv_cancel_left₀ hlam.ne']

end AxisEnergy

/-! ### 2. Two-Dimensional Nonlinear Proportional Potentials and Legendre--Fenchel Conjugacy -/

section ProportionalModel

/-- Nonlinear anisotropic coenergy functional `w_*(h) = axisCoenergy b₂ (‖(h₀ / lam, h₁)‖_n)`
associated with proportional inverse axis coenergies `ĥ₁ = lam * ĥ₂`. -/
noncomputable def proportionalCoenergy (b₂ : ℝ → ℝ) (lam n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  axisCoenergy b₂ (weightedLpNorm lam 1 n h)

theorem proportionalCoenergy_def (b₂ : ℝ → ℝ) (lam n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    proportionalCoenergy b₂ lam n h = axisCoenergy b₂ (weightedLpNorm lam 1 n h) := rfl

@[simp, grind =]
theorem proportionalCoenergy_apply (b₂ : ℝ → ℝ) (lam n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    proportionalCoenergy b₂ lam n h = axisCoenergy b₂ (weightedLpNorm lam 1 n h) := rfl

/-- Nonlinear anisotropic energy functional `w(b) = axisEnergy b₂ (‖(lam * b₀, b₁)‖_p)`
associated with proportional inverse axis energies `b̂₁ = lam⁻¹ * b̂₂`. -/
noncomputable def proportionalEnergy (b₂ : ℝ → ℝ) (lam p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  axisEnergy b₂ (weightedLpNorm lam⁻¹ 1 p b)

theorem proportionalEnergy_def (b₂ : ℝ → ℝ) (lam p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    proportionalEnergy b₂ lam p b = axisEnergy b₂ (weightedLpNorm lam⁻¹ 1 p b) := rfl

@[simp, grind =]
theorem proportionalEnergy_apply (b₂ : ℝ → ℝ) (lam p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    proportionalEnergy b₂ lam p b = axisEnergy b₂ (weightedLpNorm lam⁻¹ 1 p b) := rfl

/-- `proportionalEnergy b₂ lam p` coincides with `proportionalCoenergy (invBHCurve b₂) lam⁻¹ p`. -/
theorem proportionalEnergy_eq_proportionalCoenergy (b₂ : ℝ → ℝ) (lam p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) :
    proportionalEnergy b₂ lam p b = proportionalCoenergy (invBHCurve b₂) lam⁻¹ p b := rfl

/-- Dual magnetic flux map `b(h) = ∇_h w_*(h)` for `proportionalCoenergy b₂ lam n`. -/
noncomputable def proportionalDualFlux (b₂ : ℝ → ℝ) (lam n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if h = 0 then 0
  else (b₂ (weightedLpNorm lam 1 n h) / weightedLpNorm lam 1 n h) • exampleDualFlux lam 1 n h

theorem proportionalDualFlux_def (b₂ : ℝ → ℝ) (lam n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    proportionalDualFlux b₂ lam n h =
      if h = 0 then 0
      else (b₂ (weightedLpNorm lam 1 n h) / weightedLpNorm lam 1 n h) •
        exampleDualFlux lam 1 n h := rfl

@[simp]
theorem proportionalDualFlux_zero (b₂ : ℝ → ℝ) (lam n : ℝ) :
    proportionalDualFlux b₂ lam n 0 = 0 := by
  simp [proportionalDualFlux_def]

/-- Away from `0`, `proportionalDualFlux b₂ lam n h` evaluates to the scalar-rescaled
`exampleDualFlux`. -/
theorem proportionalDualFlux_of_ne_zero (b₂ : ℝ → ℝ) (lam n : ℝ)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    proportionalDualFlux b₂ lam n h =
      (b₂ (weightedLpNorm lam 1 n h) / weightedLpNorm lam 1 n h) • exampleDualFlux lam 1 n h := by
  simp [proportionalDualFlux_def, hh]

/-- Dual magnetic field map `h(b) = ∇_b w(b)` for `proportionalEnergy b₂ lam p`. -/
noncomputable def proportionalDualField (b₂ : ℝ → ℝ) (lam p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if b = 0 then 0
  else
    (invBHCurve b₂ (weightedLpNorm lam⁻¹ 1 p b) / weightedLpNorm lam⁻¹ 1 p b) •
      exampleDualFlux lam⁻¹ 1 p b

theorem proportionalDualField_def (b₂ : ℝ → ℝ) (lam p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    proportionalDualField b₂ lam p b =
      if b = 0 then 0
      else
        (invBHCurve b₂ (weightedLpNorm lam⁻¹ 1 p b) / weightedLpNorm lam⁻¹ 1 p b) •
          exampleDualFlux lam⁻¹ 1 p b := rfl

@[simp]
theorem proportionalDualField_zero (b₂ : ℝ → ℝ) (lam p : ℝ) :
    proportionalDualField b₂ lam p 0 = 0 := by
  simp [proportionalDualField_def]

/-- Away from `0`, `proportionalDualField b₂ lam p b` evaluates to the scalar-rescaled
`exampleDualFlux`. -/
theorem proportionalDualField_of_ne_zero (b₂ : ℝ → ℝ) (lam p : ℝ)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) :
    proportionalDualField b₂ lam p b =
      (invBHCurve b₂ (weightedLpNorm lam⁻¹ 1 p b) / weightedLpNorm lam⁻¹ 1 p b) •
        exampleDualFlux lam⁻¹ 1 p b := by
  simp [proportionalDualField_def, hb]

/-- `proportionalDualField b₂ lam p` coincides with
`proportionalDualFlux (invBHCurve b₂) lam⁻¹ p`. -/
theorem proportionalDualField_eq_proportionalDualFlux (b₂ : ℝ → ℝ) (lam p : ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) :
    proportionalDualField b₂ lam p b = proportionalDualFlux (invBHCurve b₂) lam⁻¹ p b := rfl

/-- Global convexity of `proportionalCoenergy b₂ lam n` for `0 < lam` and `1 ≤ n`. -/
theorem convexOn_proportionalCoenergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n : ℝ} (hlam : 0 < lam) (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ (proportionalCoenergy b₂ lam n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx := weightedLpNorm_nonneg hlam zero_lt_one n x
  have hy := weightedLpNorm_nonneg hlam zero_lt_one n y
  have hxy := weightedLpNorm_nonneg hlam zero_lt_one n (a • x + b • y)
  have hnorm := (convexOn_weightedLpNorm hlam zero_lt_one hn).2 (mem_univ x) (mem_univ y) ha hb hab
  have hmono := (strictMonoOn_axisCoenergy hb₂).monotoneOn hxy
    (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) hnorm
  exact hmono.trans ((convexOn_axisCoenergy hb₂).2 (mem_univ _) (mem_univ _) ha hb hab)

/-- Global convexity of `proportionalEnergy b₂ lam p` for `0 < lam` and `1 ≤ p`. -/
theorem convexOn_proportionalEnergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (proportionalEnergy b₂ lam p) :=
  convexOn_proportionalCoenergy hb₂.invBHCurve (inv_pos.2 hlam) hp

private lemma odd_abs_mul_sign {f : ℝ → ℝ} (hf : Function.Odd f) (x : ℝ) :
    f |x| * Real.sign x = f x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx, hf x]
    ring
  · have h0 : f 0 = 0 := by have h := hf 0; rw [neg_zero] at h; linarith
    simp [h0]
  · rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- `proportionalDualFlux b₂ lam n` is collinear with the coordinate axes with principal B--H
curves `s ↦ lam⁻¹ * b₂ (lam⁻¹ * s)` and `b₂`. -/
theorem isAxisCollinear_proportionalDualFlux {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n : ℝ} (hlam : 0 < lam) (hn : 0 < n) :
    IsAxisCollinear (proportionalDualFlux b₂ lam n) (fun s ↦ lam⁻¹ * b₂ (lam⁻¹ * s)) b₂ := by
  rw [isAxisCollinear_iff]
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · rcases eq_or_ne h₁ 0 with rfl | hh₁
    · simp [hb₂.apply_zero]
    · have hh : planarVec h₁ 0 ≠ 0 := planarVec_ne_zero_iff.2 (Or.inl hh₁)
      have hN : weightedLpNorm lam 1 n (planarVec h₁ 0) = |lam⁻¹ * h₁| := by
        have hpos : 0 ≤ |h₁| / lam := div_nonneg (abs_nonneg h₁) hlam.le
        rw [weightedLpNorm_apply, planarVec_apply_zero, planarVec_apply_one, abs_zero, zero_div,
          Real.zero_rpow hn.ne', add_zero, ← Real.rpow_mul hpos, mul_one_div_cancel hn.ne',
          Real.rpow_one, div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.2 hlam)]
      have hN_pos : 0 < |lam⁻¹ * h₁| := abs_pos.2 (mul_ne_zero (inv_ne_zero hlam.ne') hh₁)
      rw [proportionalDualFlux_of_ne_zero b₂ lam n hh, exampleDualFlux_of_ne_zero hh, hN]
      ext i
      fin_cases i
      · simp only [PiLp.smul_apply, smul_eq_mul, planarVec_apply_zero]
        have hdiv : |h₁ / lam| = |lam⁻¹ * h₁| := by rw [div_eq_inv_mul]
        have hpow : |lam⁻¹ * h₁| ^ (2 - n) * |lam⁻¹ * h₁| ^ (n - 1) = |lam⁻¹ * h₁| := by
          rw [← Real.rpow_add hN_pos, show (2 - n) + (n - 1) = 1 by ring, Real.rpow_one]
        have hsign : Real.sign (lam⁻¹ * h₁) = Real.sign h₁ := by
          rcases lt_trichotomy h₁ 0 with hlt | rfl | hgt
          · rw [Real.sign_of_neg hlt,
              Real.sign_of_neg (mul_neg_of_pos_of_neg (inv_pos.2 hlam) hlt)]
          · exact False.elim (hh₁ rfl)
          · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos (inv_pos.2 hlam) hgt)]
        rw [hdiv]
        calc
          b₂ |lam⁻¹ * h₁| / |lam⁻¹ * h₁| *
              (|lam⁻¹ * h₁| ^ (2 - n) * |lam⁻¹ * h₁| ^ (n - 1) * Real.sign h₁ / lam) =
              b₂ |lam⁻¹ * h₁| / |lam⁻¹ * h₁| * (|lam⁻¹ * h₁| * Real.sign h₁ / lam) := by
            rw [hpow]
          _ = lam⁻¹ * (b₂ |lam⁻¹ * h₁| * Real.sign (lam⁻¹ * h₁)) := by
            rw [hsign]; field_simp [hN_pos.ne', hlam.ne']
          _ = lam⁻¹ * b₂ (lam⁻¹ * h₁) := by rw [odd_abs_mul_sign hb₂.odd]
      · simp
  · rcases eq_or_ne h₂ 0 with rfl | hh₂
    · simp [hb₂.apply_zero]
    · have hh : planarVec 0 h₂ ≠ 0 := planarVec_ne_zero_iff.2 (Or.inr hh₂)
      have hN : weightedLpNorm lam 1 n (planarVec 0 h₂) = |h₂| := by
        rw [weightedLpNorm_apply, planarVec_apply_zero, planarVec_apply_one, abs_zero, zero_div,
          Real.zero_rpow hn.ne', zero_add, div_one, ← Real.rpow_mul (abs_nonneg h₂),
          mul_one_div_cancel hn.ne', Real.rpow_one]
      have hN_pos : 0 < |h₂| := abs_pos.2 hh₂
      rw [proportionalDualFlux_of_ne_zero b₂ lam n hh, exampleDualFlux_of_ne_zero hh, hN]
      ext i
      fin_cases i
      · simp
      · simp only [PiLp.smul_apply, smul_eq_mul, planarVec_apply_one, div_one]
        have hpow : |h₂| ^ (2 - n) * |h₂| ^ (n - 1) = |h₂| := by
          rw [← Real.rpow_add hN_pos, show (2 - n) + (n - 1) = 1 by ring, Real.rpow_one]
        calc
          b₂ |h₂| / |h₂| * (|h₂| ^ (2 - n) * |h₂| ^ (n - 1) * Real.sign h₂) =
              b₂ |h₂| / |h₂| * (|h₂| * Real.sign h₂) := by rw [hpow]
          _ = b₂ |h₂| * Real.sign h₂ := by field_simp [hN_pos.ne']
          _ = b₂ h₂ := odd_abs_mul_sign hb₂.odd h₂

/-- Specializing `proportionalCoenergy` to `linearBHCurve c₂` with ratio `c₁ / c₂` recovers
`exampleCoenergy c₁ c₂ n`. -/
theorem proportionalCoenergy_linearBHCurve {c₁ c₂ n : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 0 < n) (h : EuclideanSpace ℝ (Fin 2)) :
    proportionalCoenergy (linearBHCurve c₂) (c₁ / c₂) n h = exampleCoenergy c₁ c₂ n h := by
  have hnorm : weightedLpNorm (c₁ / c₂) 1 n h = c₂ * weightedLpNorm c₁ c₂ n h := by
    have hsum : 0 ≤ (|h 0| / c₁) ^ n + (|h 1| / c₂) ^ n :=
      add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc₁.le) n)
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc₂.le) n)
    have hscale : (|h 0| / (c₁ / c₂)) ^ n + (|h 1| / 1) ^ n =
        c₂ ^ n * ((|h 0| / c₁) ^ n + (|h 1| / c₂) ^ n) := by
      have h0 : |h 0| / (c₁ / c₂) = c₂ * (|h 0| / c₁) := by field_simp [hc₂.ne']
      have h1 : |h 1| / 1 = c₂ * (|h 1| / c₂) := by field_simp [hc₂.ne']
      rw [h0, h1, Real.mul_rpow hc₂.le (div_nonneg (abs_nonneg _) hc₁.le),
        Real.mul_rpow hc₂.le (div_nonneg (abs_nonneg _) hc₂.le), mul_add]
    rw [weightedLpNorm_apply, hscale, Real.mul_rpow (Real.rpow_nonneg hc₂.le n) hsum,
      ← Real.rpow_mul hc₂.le, mul_one_div_cancel hn.ne', Real.rpow_one, weightedLpNorm_apply]
  rw [proportionalCoenergy_apply, hnorm, axisCoenergy_linearBHCurve, exampleCoenergy_apply]
  field_simp [hc₂.ne']

/-- Specializing `proportionalEnergy` to `linearBHCurve c₂` with ratio `c₁ / c₂` recovers
`exampleEnergy c₁ c₂ p`. -/
theorem proportionalEnergy_linearBHCurve {c₁ c₂ p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp : 0 < p) (b : EuclideanSpace ℝ (Fin 2)) :
    proportionalEnergy (linearBHCurve c₂) (c₁ / c₂) p b = exampleEnergy c₁ c₂ p b := by
  rw [proportionalEnergy_eq_proportionalCoenergy, invBHCurve_linearBHCurve_eq hc₂.ne',
    inv_div, show c₂ / c₁ = c₁⁻¹ / c₂⁻¹ by field_simp [hc₁.ne', hc₂.ne'],
    exampleEnergy_eq_exampleCoenergy]
  exact proportionalCoenergy_linearBHCurve (inv_pos.2 hc₁) (inv_pos.2 hc₂) hp b

/-- Two-dimensional Fenchel--Young inequality pairing `proportionalCoenergy b₂ lam n` and
`proportionalEnergy b₂ lam p` for conjugate exponents `1 < n`, `p = n / (n - 1)`. -/
theorem inner_le_proportionalCoenergy_add_proportionalEnergy {b₂ : ℝ → ℝ}
    (hb₂ : IsPrincipalBHCurve b₂) {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n)
    (hp : p = n / (n - 1)) (h b : EuclideanSpace ℝ (Fin 2)) :
    ⟪h, b⟫_ℝ ≤ proportionalCoenergy b₂ lam n h + proportionalEnergy b₂ lam p b := by
  have hhold := inner_le_weightedLpNorm_mul hlam zero_lt_one hn hp h b
  rw [inv_one] at hhold
  exact hhold.trans (mul_le_axisCoenergy_add_axisEnergy hb₂ _ _)

/-- The dual weighted $\ell^p$ norm of `proportionalDualFlux b₂ lam n h` equals
`b₂ (weightedLpNorm lam 1 n h)`. -/
theorem weightedLpNorm_dual_proportionalDualFlux {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm lam⁻¹ 1 p (proportionalDualFlux b₂ lam n h) =
      b₂ (weightedLpNorm lam 1 n h) := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  have hn_pos : 0 < n := hpq.pos
  have hp_pos : 0 < p := hpq.symm.pos
  rcases eq_or_ne h 0 with rfl | hh
  · rw [proportionalDualFlux_zero, weightedLpNorm_zero hp_pos, weightedLpNorm_zero hn_pos,
      hb₂.apply_zero]
  · set N := weightedLpNorm lam 1 n h
    have hN : 0 < N := (weightedLpNorm_pos_iff hlam zero_lt_one hn_pos).mpr hh
    have hbN : 0 < b₂ N := hb₂.apply_pos_iff.mpr hN
    have hdual := weightedLpNorm_dual_exampleDualFlux hlam zero_lt_one hn hp h
    rw [inv_one] at hdual
    rw [proportionalDualFlux_of_ne_zero b₂ lam n hh,
      weightedLpNorm_smul (inv_pos.mpr hlam) zero_lt_one hp_pos _ _,
      abs_of_pos (div_pos hbN hN), hdual, div_mul_cancel₀ _ hN.ne']

/-- Pairing `h` with `proportionalDualFlux b₂ lam n h` yields
`weightedLpNorm lam 1 n h * b₂ (weightedLpNorm lam 1 n h)`. -/
theorem inner_proportionalDualFlux (b₂ : ℝ → ℝ) {lam n : ℝ} (hlam : 0 < lam) (hn : 1 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    ⟪h, proportionalDualFlux b₂ lam n h⟫_ℝ =
      weightedLpNorm lam 1 n h * b₂ (weightedLpNorm lam 1 n h) := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  rcases eq_or_ne h 0 with rfl | hh
  · rw [proportionalDualFlux_zero, inner_zero_right, weightedLpNorm_zero hn_pos, zero_mul]
  · set N := weightedLpNorm lam 1 n h
    have hN : 0 < N := (weightedLpNorm_pos_iff hlam zero_lt_one hn_pos).mpr hh
    rw [proportionalDualFlux_of_ne_zero b₂ lam n hh, inner_smul_right,
      inner_exampleDualFlux hlam zero_lt_one hn h]
    change (b₂ N / N) * N ^ 2 = N * b₂ N
    field_simp [hN.ne']

/-- Fenchel--Young equality characterization for the nonlinear proportional potentials:
`⟪h, b⟫_ℝ = proportionalCoenergy b₂ lam n h + proportionalEnergy b₂ lam p b` if and only if
`b = proportionalDualFlux b₂ lam n h`. -/
theorem inner_eq_proportionalCoenergy_add_proportionalEnergy_iff {b₂ : ℝ → ℝ}
    (hb₂ : IsPrincipalBHCurve b₂) {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n)
    (hp : p = n / (n - 1)) {h b : EuclideanSpace ℝ (Fin 2)} :
    ⟪h, b⟫_ℝ = proportionalCoenergy b₂ lam n h + proportionalEnergy b₂ lam p b ↔
      b = proportionalDualFlux b₂ lam n h := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp
  have hn_pos : 0 < n := hpq.pos
  have hp_pos : 0 < p := hpq.symm.pos
  constructor
  · intro heq
    set N := weightedLpNorm lam 1 n h
    set M := weightedLpNorm lam⁻¹ 1 p b
    have hhold : ⟪h, b⟫_ℝ ≤ N * M := by
      simpa [N, M] using inner_le_weightedLpNorm_mul hlam zero_lt_one hn hp h b
    have hyoung : N * M ≤ axisCoenergy b₂ N + axisEnergy b₂ M :=
      mul_le_axisCoenergy_add_axisEnergy hb₂ N M
    have hNM_eq : N * M = axisCoenergy b₂ N + axisEnergy b₂ M := by
      change ⟪h, b⟫_ℝ = axisCoenergy b₂ N + axisEnergy b₂ M at heq
      linarith
    have hM_eq : M = b₂ N := (mul_eq_axisCoenergy_add_axisEnergy_iff hb₂).mp hNM_eq
    have hinner_eq : ⟪h, b⟫_ℝ = N * b₂ N := by
      rw [← hM_eq]
      change ⟪h, b⟫_ℝ = axisCoenergy b₂ N + axisEnergy b₂ M at heq
      linarith
    rcases eq_or_ne h 0 with rfl | hh
    · have hN0 : N = 0 := weightedLpNorm_zero hn_pos
      have hM0 : M = 0 := by rw [hM_eq, hN0, hb₂.apply_zero]
      rw [(weightedLpNorm_eq_zero_iff (inv_pos.mpr hlam) zero_lt_one hp_pos).mp hM0,
        proportionalDualFlux_zero]
    · have hN : 0 < N := (weightedLpNorm_pos_iff hlam zero_lt_one hn_pos).mpr hh
      have hbN : 0 < b₂ N := hb₂.apply_pos_iff.mpr hN
      let b' : EuclideanSpace ℝ (Fin 2) := (N / b₂ N) • b
      have hb'_norm : weightedLpNorm lam⁻¹ 1⁻¹ p b' = N := by
        rw [inv_one, weightedLpNorm_smul (inv_pos.mpr hlam) zero_lt_one hp_pos _ _,
          abs_of_pos (div_pos hN hbN)]
        change (N / b₂ N) * M = N
        rw [hM_eq, div_mul_cancel₀ _ hbN.ne']
      have hb'_eq : ⟪h, b'⟫_ℝ = exampleCoenergy lam 1 n h + exampleEnergy lam 1 p b' := by
        rw [inner_smul_right, hinner_eq, exampleCoenergy_apply, exampleEnergy_apply, hb'_norm]
        change (N / b₂ N) * (N * b₂ N) = (1 / 2 : ℝ) * N ^ 2 + (1 / 2 : ℝ) * N ^ 2
        field_simp [hbN.ne']
        ring
      have hb'_flux : b' = exampleDualFlux lam 1 n h :=
        (inner_eq_exampleCoenergy_add_exampleEnergy_iff hlam zero_lt_one hn hp h b').mp hb'_eq
      rw [proportionalDualFlux_of_ne_zero b₂ lam n hh, ← hb'_flux, smul_smul]
      have hcancel : (b₂ N / N) * (N / b₂ N) = 1 := by field_simp [hN.ne', hbN.ne']
      change _ = ((b₂ N / N) * (N / b₂ N)) • b
      rw [hcancel, one_smul]
  · rintro rfl
    rw [inner_proportionalDualFlux b₂ hlam hn h, proportionalCoenergy_apply,
      proportionalEnergy_apply, weightedLpNorm_dual_proportionalDualFlux hb₂ hlam hn hp h,
      axisCoenergy_add_axisEnergy_self hb₂]

/-- Inversion of the nonlinear dual constitutive maps:
`b = proportionalDualFlux b₂ lam n h ↔ h = proportionalDualField b₂ lam p b`. -/
theorem eq_proportionalDualFlux_iff {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    {h b : EuclideanSpace ℝ (Fin 2)} :
    b = proportionalDualFlux b₂ lam n h ↔ h = proportionalDualField b₂ lam p b := by
  have hpq := ((Real.holderConjugate_iff_eq_conjExponent hn).mpr hp).symm
  rw [← inner_eq_proportionalCoenergy_add_proportionalEnergy_iff hb₂ hlam hn hp,
    proportionalDualField_eq_proportionalDualFlux,
    ← inner_eq_proportionalCoenergy_add_proportionalEnergy_iff hb₂.invBHCurve
      (inv_pos.mpr hlam) hpq.lt hpq.conjugate_eq,
    real_inner_comm]
  have hsymm : proportionalCoenergy (invBHCurve b₂) lam⁻¹ p b +
      proportionalEnergy (invBHCurve b₂) lam⁻¹ n h =
      proportionalCoenergy b₂ lam n h + proportionalEnergy b₂ lam p b := by
    rw [← proportionalEnergy_eq_proportionalCoenergy,
      proportionalEnergy_apply (invBHCurve b₂), inv_inv, axisEnergy_invBHCurve hb₂,
      ← proportionalCoenergy_apply, add_comm]
  rw [hsymm]

/-- `proportionalDualField b₂ lam p` is collinear with the coordinate axes with principal H--B
curves `t ↦ lam * invBHCurve b₂ (lam * t)` and `invBHCurve b₂`. -/
theorem isAxisCollinear_proportionalDualField {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    IsAxisCollinear (proportionalDualField b₂ lam p)
      (fun t ↦ lam * invBHCurve b₂ (lam * t)) (invBHCurve b₂) := by
  simpa [proportionalDualField_eq_proportionalDualFlux, inv_inv] using
    isAxisCollinear_proportionalDualFlux hb₂.invBHCurve (inv_pos.2 hlam) hp

/-- Everywhere differentiability of `proportionalCoenergy`: for every `h : EuclideanSpace ℝ (Fin 2)`
(including `0` and both principal axes), `proportionalCoenergy b₂ lam n` has gradient
`proportionalDualFlux b₂ lam n h` at `h`. -/
theorem hasGradientAt_proportionalCoenergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n : ℝ} (hlam : 0 < lam) (hn : 1 < n) (h : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (proportionalCoenergy b₂ lam n) (proportionalDualFlux b₂ lam n h) h := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  rcases eq_or_ne h 0 with rfl | hh
  · rw [proportionalDualFlux_zero, hasGradientAt_iff_tendsto]
    obtain ⟨β₁, β₂, hβ₁, hβ⟩ := hb₂.deriv_bounds
    have hβ₂_pos : 0 < β₂ := hβ₁.trans_le ((hβ 0).1.trans (hβ 0).2)
    set C := (min lam 1)⁻¹ * max 1 ((2 : ℝ) ^ (1 / n - 1 / 2))
    have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (β₂ / 2) * C ^ 2 * ‖x‖) 0 :=
      (continuous_const.mul continuous_norm).continuousAt
    have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (β₂ / 2) * C ^ 2 * ‖x‖)
        (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun x ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
    simp only [sub_zero, proportionalCoenergy_apply, weightedLpNorm_zero hn_pos,
      axisCoenergy_zero, inner_zero_left, Real.norm_eq_abs,
      abs_of_nonneg (axisCoenergy_nonneg hb₂ _)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : (weightedLpNorm lam 1 n x) ^ 2 ≤ (C * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (weightedLpNorm_nonneg hlam zero_lt_one n x)
          (weightedLpNorm_le_mul_norm hlam zero_lt_one hn_pos x) 2
      have hco_le : axisCoenergy b₂ (weightedLpNorm lam 1 n x) ≤ (β₂ / 2) * (C * ‖x‖) ^ 2 :=
        (axisCoenergy_le_mul_sq hb₂ (fun s ↦ (hβ s).2) _).trans
          (mul_le_mul_of_nonneg_left hsq (div_nonneg hβ₂_pos.le zero_le_two))
      calc
        ‖x‖⁻¹ * axisCoenergy b₂ (weightedLpNorm lam 1 n x) ≤
            ‖x‖⁻¹ * ((β₂ / 2) * (C * ‖x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hco_le (inv_nonneg.mpr hnorm_pos.le)
        _ = (β₂ / 2) * C ^ 2 * ‖x‖ := by field_simp [hnorm_pos.ne']
  · set N := weightedLpNorm lam 1 n h
    have hN : 0 < N := (weightedLpNorm_pos_iff hlam zero_lt_one hn_pos).mpr hh
    let g : ℝ → ℝ := fun u ↦ axisCoenergy b₂ (Real.sqrt (2 * u))
    have hcomp_eq : proportionalCoenergy b₂ lam n = g ∘ exampleCoenergy lam 1 n := by
      ext x
      simp only [Function.comp_apply, g, proportionalCoenergy_apply, exampleCoenergy_apply]
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * (weightedLpNorm lam 1 n x) ^ 2) =
          (weightedLpNorm lam 1 n x) ^ 2 by ring,
        Real.sqrt_sq (weightedLpNorm_nonneg hlam zero_lt_one n x)]
    have h2u : 2 * exampleCoenergy lam 1 n h = N ^ 2 := by
      rw [exampleCoenergy_apply]; change 2 * ((1 / 2 : ℝ) * N ^ 2) = N ^ 2; ring
    have hsqrt_u : Real.sqrt (2 * exampleCoenergy lam 1 n h) = N := by
      rw [h2u, Real.sqrt_sq hN.le]
    have hsqrt_deriv : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * u)) (1 / N)
        (exampleCoenergy lam 1 n h) := by
      have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 (exampleCoenergy lam 1 n h) := by
        simpa using (hasDerivAt_id (exampleCoenergy lam 1 n h)).const_mul (2 : ℝ)
      have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (2 * exampleCoenergy lam 1 n h)))
          (2 * exampleCoenergy lam 1 n h) :=
        Real.hasDerivAt_sqrt (by rw [h2u]; exact (pow_pos hN 2).ne')
      refine (hsq.comp (exampleCoenergy lam 1 n h) hmul).congr_deriv ?_
      rw [hsqrt_u]
      field_simp [hN.ne']
    have hg_deriv : HasDerivAt g (b₂ N / N) (exampleCoenergy lam 1 n h) := by
      have hco : HasDerivAt (axisCoenergy b₂) (b₂ (Real.sqrt (2 * exampleCoenergy lam 1 n h)))
          (Real.sqrt (2 * exampleCoenergy lam 1 n h)) :=
        hasDerivAt_axisCoenergy hb₂ _
      refine (hco.comp (exampleCoenergy lam 1 n h) hsqrt_deriv).congr_deriv ?_
      rw [hsqrt_u, mul_one_div]
    have hu_grad := hasGradientAt_exampleCoenergy hlam zero_lt_one hn h
    rw [hasGradientAt_iff_hasFDerivAt, hcomp_eq, proportionalDualFlux_of_ne_zero b₂ lam n hh]
    exact (hg_deriv.comp_hasFDerivAt h
      (hasGradientAt_iff_hasFDerivAt.mp hu_grad)).congr_fderiv (map_smul _ _ _).symm

/-- The constitutive flux `fluxFromCoenergy (proportionalCoenergy b₂ lam n)` equals
`proportionalDualFlux b₂ lam n` everywhere. -/
theorem fluxFromCoenergy_proportionalCoenergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n : ℝ} (hlam : 0 < lam) (hn : 1 < n) (h : EuclideanSpace ℝ (Fin 2)) :
    fluxFromCoenergy (proportionalCoenergy b₂ lam n) h = proportionalDualFlux b₂ lam n h := by
  rw [fluxFromCoenergy_apply]
  exact (hasGradientAt_proportionalCoenergy hb₂ hlam hn h).gradient

/-- Everywhere differentiability of `proportionalEnergy`: for every `b : EuclideanSpace ℝ (Fin 2)`,
`proportionalEnergy b₂ lam p` has gradient `proportionalDualField b₂ lam p b` at `b`. -/
theorem hasGradientAt_proportionalEnergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (proportionalEnergy b₂ lam p) (proportionalDualField b₂ lam p b) b :=
  hasGradientAt_proportionalCoenergy hb₂.invBHCurve (inv_pos.mpr hlam) hp b

/-- The constitutive field `fieldFromEnergy (proportionalEnergy b₂ lam p)` equals
`proportionalDualField b₂ lam p` everywhere. -/
theorem fieldFromEnergy_proportionalEnergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 1 < p) (b : EuclideanSpace ℝ (Fin 2)) :
    fieldFromEnergy (proportionalEnergy b₂ lam p) b = proportionalDualField b₂ lam p b := by
  rw [fieldFromEnergy_apply]
  exact (hasGradientAt_proportionalEnergy hb₂ hlam hp b).gradient

/-- `proportionalCoenergy b₂ lam n` is the Legendre--Fenchel conjugate of
`proportionalEnergy b₂ lam p` for conjugate exponents `1 < n`, `p = n / (n - 1)`. -/
theorem fenchelConjugate_proportionalEnergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    (h : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun b ↦ (proportionalEnergy b₂ lam p b : EReal)) h =
      (proportionalCoenergy b₂ lam n h : EReal) := by
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le _ fun b ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [inner_le_proportionalCoenergy_add_proportionalEnergy hb₂ hlam hn hp h b]
  · let b₀ := proportionalDualFlux b₂ lam n h
    have hfy :=
      (inner_eq_proportionalCoenergy_add_proportionalEnergy_iff hb₂ hlam hn hp).mpr
        (rfl : b₀ = proportionalDualFlux b₂ lam n h)
    have hsub : ((proportionalCoenergy b₂ lam n h : ℝ) : EReal) =
        (innerₗ (EuclideanSpace ℝ (Fin 2)) b₀ h : EReal) -
          (proportionalEnergy b₂ lam p b₀ : EReal) := by
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      linarith
    rw [hsub]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun b ↦ (proportionalEnergy b₂ lam p b : EReal)) b₀ h

/-- `proportionalEnergy b₂ lam p` is the Legendre--Fenchel conjugate of
`proportionalCoenergy b₂ lam n` for conjugate exponents `1 < n`, `p = n / (n - 1)`. -/
theorem fenchelConjugate_proportionalCoenergy {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    (b : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun h ↦ (proportionalCoenergy b₂ lam n h : EReal)) b =
      (proportionalEnergy b₂ lam p b : EReal) := by
  have hpq := ((Real.holderConjugate_iff_eq_conjExponent hn).mpr hp).symm
  have hconj := fenchelConjugate_proportionalEnergy hb₂.invBHCurve
    (inv_pos.mpr hlam) hpq.lt hpq.conjugate_eq b
  have hfn : (fun h ↦ (proportionalEnergy (invBHCurve b₂) lam⁻¹ n h : EReal)) =
      fun h ↦ (proportionalCoenergy b₂ lam n h : EReal) := by
    ext h
    simp [proportionalEnergy_apply, inv_inv, axisEnergy_invBHCurve hb₂]
  rwa [hfn, ← proportionalEnergy_eq_proportionalCoenergy] at hconj

/-- Equivalence of constitutive gradient laws `b = ∇_h w_*(h)` and `h = ∇_b w(b)` for the
nonlinear proportional coenergy and energy functionals with conjugate exponents `1 < n`,
`p = n / (n - 1)`. -/
theorem fluxFromCoenergy_eq_iff_fieldFromEnergy_eq {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {lam n p : ℝ} (hlam : 0 < lam) (hn : 1 < n) (hp : p = n / (n - 1))
    {h b : EuclideanSpace ℝ (Fin 2)} :
    b = fluxFromCoenergy (proportionalCoenergy b₂ lam n) h ↔
      h = fieldFromEnergy (proportionalEnergy b₂ lam p) b := by
  have hp1 : 1 < p := ((Real.holderConjugate_iff_eq_conjExponent hn).mpr hp).symm.lt
  rw [fluxFromCoenergy_proportionalCoenergy hb₂ hlam hn h,
    fieldFromEnergy_proportionalEnergy hb₂ hlam hp1 b]
  exact eq_proportionalDualFlux_iff hb₂ hlam hn hp

end ProportionalModel

end MagneticAnisotropy

end Papers.arxiv_2311_02380
