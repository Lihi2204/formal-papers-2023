module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2304_02345.AsymptoticsRho
public import Papers.arxiv_2304_02345.Defs

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Fold Circle Convolution Kernel, Pushforward Operator, and Plancherel Identities

Rigorous construction of the two-circle inverse-angle parametrization, the canonical three-fold
pushforward density operator `T f` along `(θ₁, θ₂, θ₃) ↦ ω(θ₁) + ω(θ₂) + ω(θ₃)`, the exact
derivation of the explicit radial three-fold convolution formula `ρ = σ * σ * σ`, pointwise and `L²`
bounds for `T f`, and the Plancherel identity relating `‖E g‖_{L⁶(ℝ²)}⁶` to
`‖T(g ⊗ g ⊗ g)‖_{L²(ℝ²)}²` for Lars Becker, *Sharp Fourier extension for functions with localized
support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Two-circle inverse angles and pushforward identity**:
  - `Papers.arxiv_2304_02345.argE2`, `Papers.arxiv_2304_02345.twoCircleAnglePlus`,
    `Papers.arxiv_2304_02345.twoCircleAngleMinus`, `Papers.arxiv_2304_02345.twoCircleJacobian`
  - `Papers.arxiv_2304_02345.circlePoint_twoCircleAngle_add`
  - `Papers.arxiv_2304_02345.lintegral_twoCircle_eq_lintegral_disk`
- **Three-fold pushforward density, `ρ = σ * σ * σ`, and Plancherel identities**:
  - `Papers.arxiv_2304_02345.triplePushforwardENNReal`,
    `Papers.arxiv_2304_02345.triplePushforward`
  - `Papers.arxiv_2304_02345.lintegral_triplePushforwardENNReal_mul`
  - `Papers.arxiv_2304_02345.triplePushforwardENNReal_one_rotation`
  - `Papers.arxiv_2304_02345.triplePushforwardENNReal_one_eq_rhoFormula`
  - `Papers.arxiv_2304_02345.triplePushforwardENNReal_one_eq_zero_of_three_lt`
  - `Papers.arxiv_2304_02345.triplePushforwardENNReal_one_ae_eq_rhoFormula`
  - `Papers.arxiv_2304_02345.lintegral_mul_rhoFormula_eq`,
    `Papers.arxiv_2304_02345.lintegral_radial_rhoFormula_eq`
  - `Papers.arxiv_2304_02345.enorm_triplePushforward_le`,
    `Papers.arxiv_2304_02345.norm_triplePushforward_le`,
    `Papers.arxiv_2304_02345.enorm_sq_triplePushforward_le`,
    `Papers.arxiv_2304_02345.integral_triplePushforward_mul`,
    `Papers.arxiv_2304_02345.fourier_triplePushforward_prod`,
    `Papers.arxiv_2304_02345.integral_norm_pow_six_circleExtension`

## Source correspondence

`main.tex`:
- Section 3.1 (lines 162–181): `triplePushforward`, `integral_triplePushforward_mul`,
  `fourier_triplePushforward_prod`, `integral_norm_pow_six_circleExtension`.
- Section 3.3 & Section 5 (lines 336–345, 474–487, `\eqref{rhoformula}`):
  `triplePushforwardENNReal`, `triplePushforwardENNReal_one_eq_rhoFormula`,
  `lintegral_mul_rhoFormula_eq`, `lintegral_radial_rhoFormula_eq`,
  `enorm_sq_triplePushforward_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace

namespace Papers.arxiv_2304_02345

/-! ### 1. Two-Circle Inverse Angles and Pushforward Density -/

/-- Polar argument `Complex.arg ⟨y 0, y 1⟩` of a point `y ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def argE2 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg ⟨y 0, y 1⟩

/-- Positive branch `arg(y) + arccos(‖y‖ / 2)` of the two-circle inverse angle map. -/
noncomputable def twoCircleAnglePlus (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  argE2 y + Real.arccos (‖y‖ / 2)

/-- Negative branch `arg(y) - arccos(‖y‖ / 2)` of the two-circle inverse angle map. -/
noncomputable def twoCircleAngleMinus (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  argE2 y - Real.arccos (‖y‖ / 2)

/-- Jacobian density `(‖y‖ / 2) * √(4 - ‖y‖²)` for `(t₁, t₂) ↦ ω(t₁) + ω(t₂)`. -/
noncomputable def twoCircleJacobian (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖y‖ / 2) * Real.sqrt (4 - ‖y‖ ^ 2)

theorem argE2_def (y : EuclideanSpace ℝ (Fin 2)) : argE2 y = Complex.arg ⟨y 0, y 1⟩ := rfl
theorem twoCircleAnglePlus_def (y : EuclideanSpace ℝ (Fin 2)) :
    twoCircleAnglePlus y = argE2 y + Real.arccos (‖y‖ / 2) := rfl
theorem twoCircleAngleMinus_def (y : EuclideanSpace ℝ (Fin 2)) :
    twoCircleAngleMinus y = argE2 y - Real.arccos (‖y‖ / 2) := rfl
theorem twoCircleJacobian_def (y : EuclideanSpace ℝ (Fin 2)) :
    twoCircleJacobian y = (‖y‖ / 2) * Real.sqrt (4 - ‖y‖ ^ 2) := rfl

private noncomputable def e2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma e2ToComplex_apply (y : EuclideanSpace ℝ (Fin 2)) : e2ToComplex y = ⟨y 0, y 1⟩ := by
  apply Complex.ext
  · change (Complex.orthonormalBasisOneI.repr.symm y).re = y 0; simp
  · change (Complex.orthonormalBasisOneI.repr.symm y).im = y 1; simp

@[fun_prop] theorem measurable_argE2 : Measurable argE2 := by
  have h : argE2 = fun y ↦ Complex.arg (e2ToComplex y) := by ext y; simp [argE2, e2ToComplex_apply]
  rw [h]; exact Complex.measurable_arg.comp e2ToComplex.continuous.measurable

@[fun_prop] theorem measurable_twoCircleAnglePlus : Measurable twoCircleAnglePlus :=
  measurable_argE2.add (Real.measurable_arccos.comp (continuous_norm.measurable.div_const 2))

@[fun_prop] theorem measurable_twoCircleAngleMinus : Measurable twoCircleAngleMinus :=
  measurable_argE2.sub (Real.measurable_arccos.comp (continuous_norm.measurable.div_const 2))

@[fun_prop] theorem continuous_twoCircleJacobian : Continuous twoCircleJacobian := by
  unfold twoCircleJacobian; fun_prop

@[fun_prop] theorem measurable_twoCircleJacobian : Measurable twoCircleJacobian :=
  continuous_twoCircleJacobian.measurable

/-- Positivity of `twoCircleJacobian y` for `0 < ‖y‖ < 2`. -/
theorem twoCircleJacobian_pos {y : EuclideanSpace ℝ (Fin 2)} (hy0 : 0 < ‖y‖) (hy2 : ‖y‖ < 2) :
    0 < twoCircleJacobian y :=
  mul_pos (div_pos hy0 two_pos) (Real.sqrt_pos.mpr (by nlinarith))

/-- For `0 < ‖y‖ < 2`, the two unit-circle points at angles `twoCircleAngleMinus y` and
`twoCircleAnglePlus y` sum to `y`. -/
theorem circlePoint_twoCircleAngle_add {y : EuclideanSpace ℝ (Fin 2)}
    (hy0 : 0 < ‖y‖) (hy2 : ‖y‖ < 2) :
    circlePoint (twoCircleAngleMinus y) + circlePoint (twoCircleAnglePlus y) = y := by
  have hznorm : ‖(⟨y 0, y 1⟩ : ℂ)‖ = ‖y‖ := by
    rw [← e2ToComplex_apply]; exact e2ToComplex.norm_map y
  have hcos : ‖y‖ * Real.cos (argE2 y) = y 0 := by
    have h1 := Complex.norm_mul_cos_arg ⟨y 0, y 1⟩; rwa [hznorm, ← argE2_def] at h1
  have hsin : ‖y‖ * Real.sin (argE2 y) = y 1 := by
    have h1 := Complex.norm_mul_sin_arg ⟨y 0, y 1⟩; rwa [hznorm, ← argE2_def] at h1
  have hca : Real.cos (Real.arccos (‖y‖ / 2)) = ‖y‖ / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, circlePoint_apply_zero,
      twoCircleAngleMinus, twoCircleAnglePlus, Real.cos_sub, Real.cos_add]
    calc _ = 2 * Real.cos (Real.arccos (‖y‖ / 2)) * Real.cos (argE2 y) := by ring
      _ = ‖y‖ * Real.cos (argE2 y) := by rw [hca]; ring
      _ = y 0 := hcos
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, circlePoint_apply_one,
      twoCircleAngleMinus, twoCircleAnglePlus, Real.sin_sub, Real.sin_add]
    calc _ = 2 * Real.cos (Real.arccos (‖y‖ / 2)) * Real.sin (argE2 y) := by ring
      _ = ‖y‖ * Real.sin (argE2 y) := by rw [hca]; ring
      _ = y 1 := hsin

private lemma lintegral_Ioo_add_eq {g : ℝ → ℝ≥0∞}
    (hper : Function.Periodic g (2 * Real.pi)) (a : ℝ) :
    ∫⁻ x in Ioo a (a + 2 * Real.pi), g x = ∫⁻ x in Ioo 0 (2 * Real.pi), g x := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    show ∫⁻ x in Ioo 0 (2 * Real.pi), g x = ∫⁻ x in Ioc 0 (0 + 2 * Real.pi), g x by
      rw [zero_add]; exact setLIntegral_congr Ioo_ae_eq_Ioc]
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * Real.pi)) ℝ volume :=
    ⟨fun c s _ ↦ measure_preimage_add _ _ _⟩
  exact IsAddFundamentalDomain.setLIntegral_eq (isAddFundamentalDomain_Ioc Real.two_pi_pos a)
    (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) g hper.map_vadd_zmultiples

private lemma lintegral_E2_eq_polar (F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 2), F y =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo 0 (2 * Real.pi),
        ENNReal.ofReal r * F (r • circlePoint φ) := by
  have hmp : MeasurePreserving e2ToComplex.symm volume volume := e2ToComplex.symm.measurePreserving
  rw [(hmp.lintegral_comp hF).symm, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have he2 : ∀ φ, e2ToComplex.symm (Complex.polarCoord.symm (r, φ)) = r • circlePoint φ := by
      intro φ; apply e2ToComplex.injective
      rw [LinearIsometryEquiv.apply_symm_apply, e2ToComplex_apply, Complex.polarCoord_symm_apply]
      apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    simp_rw [smul_eq_mul, he2]
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      lintegral_Ioo_add_eq (fun φ ↦ by simp only [circlePoint_add_two_pi]) (-Real.pi)
  · refine ((Measurable.ennreal_ofReal measurable_fst).mul (hF.comp ?_)).aemeasurable
    exact (e2ToComplex.symm.continuous.comp
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm)).measurable

private lemma lintegral_Ioo_shift_right (g : ℝ → ℝ≥0∞) (a b c : ℝ) :
    ∫⁻ x in Ioo (a + c) (b + c), g x = ∫⁻ x in Ioo a b, g (x + c) := by
  have himg : (· + c) '' Ioo a b = Ioo (a + c) (b + c) := by
    ext u; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨h1, h2⟩, hx⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨u - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hmp := measurePreserving_add_right (volume : Measure ℝ) c
  have hemb := (Homeomorph.addRight c).measurableEmbedding
  rw [← himg, ← hmp.setLIntegral_comp_emb hemb g]

/-- Exact `2`-fold circle pushforward identity: integrating a coordinatewise `2π`-periodic
measurable `ℝ≥0∞`-valued function over `(0, 2π)²` equals the pushforward integral over the open
disk `Metric.ball 0 2` in `EuclideanSpace ℝ (Fin 2)` with Jacobian `twoCircleJacobian`. -/
theorem lintegral_twoCircle_eq_lintegral_disk {h : ℝ × ℝ → ℝ≥0∞}
    (hh : Measurable h)
    (hper₁ : ∀ a b, h (a + 2 * Real.pi, b) = h (a, b))
    (hper₂ : ∀ a b, h (a, b + 2 * Real.pi) = h (a, b)) :
    ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi), h (t₁, t₂) =
      ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
        (h (twoCircleAngleMinus y, twoCircleAnglePlus y) +
          h (twoCircleAnglePlus y, twoCircleAngleMinus y)) *
          ENNReal.ofReal (twoCircleJacobian y)⁻¹ := by
  have hper_diag : ∀ a b, h (a + 2 * Real.pi, b + 2 * Real.pi) = h (a, b) := fun a b ↦ by
    rw [hper₁, hper₂]
  -- Step A: change `(t₁, t₂)` to `(φ - δ, φ + δ)` with `φ ∈ (0, 2π)` and `δ ∈ (-π/2, π/2)`
  have hStepA :
      ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi), h (t₁, t₂) =
        2 * ∫⁻ δ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          ∫⁻ φ in Ioo 0 (2 * Real.pi), h (φ - δ, φ + δ) := by
    have hinner1 : ∀ t₁ : ℝ, ∫⁻ t₂ in Ioo 0 (2 * Real.pi), h (t₁, t₂) =
        2 * ∫⁻ δ in Ioo (-(Real.pi / 2)) (Real.pi / 2), h (t₁, t₁ + 2 * δ) := by
      intro t₁
      rw [← lintegral_Ioo_add_eq (fun t₂ ↦ hper₂ t₁ t₂) (t₁ - Real.pi)]
      have himg : (fun δ ↦ t₁ + 2 * δ) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) =
          Ioo (t₁ - Real.pi) (t₁ - Real.pi + 2 * Real.pi) := by
        ext u; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨δ, ⟨h1, h2⟩, hdu⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(u - t₁) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (f' := fun _ ↦ 2) (fun δ _ ↦ by
          have hd := ((hasDerivAt_id δ).const_mul 2).const_add t₁
          rw [mul_one] at hd; exact hd.hasDerivWithinAt)
        (fun x _ y _ hxy ↦ mul_left_cancel₀ two_ne_zero (add_left_cancel hxy)),
        show |(2 : ℝ)| = 2 by norm_num, ENNReal.ofReal_ofNat]
      exact lintegral_const_mul 2 (by fun_prop)
    simp_rw [hinner1]
    rw [lintegral_const_mul 2 (Measurable.lintegral_prod_right'
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ h (p.1, p.1 + 2 * p.2)))]
    congr 1
    rw [lintegral_lintegral_swap
      (by fun_prop : Measurable (Function.uncurry fun t₁ δ ↦ h (t₁, t₁ + 2 * δ))).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun δ _ ↦ ?_
    have hsh : ∫⁻ x in Ioo δ (δ + 2 * Real.pi), h (x - δ, x + δ) =
        ∫⁻ φ in Ioo 0 (2 * Real.pi), h (φ, φ + 2 * δ) := by
      have h0 := lintegral_Ioo_shift_right (fun x ↦ h (x - δ, x + δ)) 0 (2 * Real.pi) δ
      rw [zero_add, add_comm (2 * Real.pi) δ] at h0
      rw [h0]
      refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
      congr 1; ext <;> dsimp <;> ring
    exact hsh.symm.trans (lintegral_Ioo_add_eq (fun φ ↦ by
      rw [show φ + 2 * Real.pi - δ = (φ - δ) + 2 * Real.pi by ring,
        show φ + 2 * Real.pi + δ = (φ + δ) + 2 * Real.pi by ring]
      exact hper_diag (φ - δ) (φ + δ)) δ)
  -- Step B: fold `δ ∈ (-π/2, π/2)` onto `(0, π/2)`
  have hStepB :
      2 * ∫⁻ δ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          ∫⁻ φ in Ioo 0 (2 * Real.pi), h (φ - δ, φ + δ) =
        2 * ∫⁻ δ in Ioo 0 (Real.pi / 2),
          ∫⁻ φ in Ioo 0 (2 * Real.pi), (h (φ - δ, φ + δ) + h (φ + δ, φ - δ)) := by
    congr 1
    let G : ℝ → ℝ≥0∞ := fun δ ↦ ∫⁻ φ in Ioo 0 (2 * Real.pi), h (φ - δ, φ + δ)
    have hsplit : Ioo (-(Real.pi / 2)) (Real.pi / 2) =ᵐ[volume]
        Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2) := by
      have heq : Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2) =
          Ioo (-(Real.pi / 2)) (Real.pi / 2) \ {0} := by
        ext x; simp only [mem_union, mem_Ioo, mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith [Real.pi_pos]⟩, by linarith⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [Real.pi_pos], h2⟩, by linarith⟩),
          fun ⟨⟨h1, h2⟩, hx0⟩ ↦ (lt_or_gt_of_ne hx0).imp (fun hlt ↦ ⟨h1, hlt⟩)
            (fun hgt ↦ ⟨hgt, h2⟩)⟩
      rw [heq]
      exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))).symm
    change ∫⁻ δ in Ioo (-(Real.pi / 2)) (Real.pi / 2), G δ = _
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1])]
    have hneg : ∫⁻ δ in Ioo (-(Real.pi / 2)) 0, G δ =
        ∫⁻ δ in Ioo 0 (Real.pi / 2), ∫⁻ φ in Ioo 0 (2 * Real.pi), h (φ + δ, φ - δ) := by
      have himg : (fun δ : ℝ ↦ -δ) '' Ioo 0 (Real.pi / 2) = Ioo (-(Real.pi / 2)) 0 := by
        ext u; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨δ, ⟨h1, h2⟩, hdu⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨-u, ⟨by linarith, by linarith⟩, neg_neg u⟩⟩
      rw [← himg]
      have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 (Real.pi / 2))
        (f := fun δ : ℝ ↦ -δ) (f' := fun _ ↦ -1) measurableSet_Ioo
        (fun δ _ ↦ (hasDerivAt_id δ).neg.hasDerivWithinAt)
        (fun x _ y _ hxy ↦ neg_injective hxy) G
      rw [hj]; simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, G, sub_neg_eq_add,
        ← sub_eq_add_neg]
    rw [hneg, ← lintegral_add_left (Measurable.lintegral_prod_right'
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ h (p.2 + p.1, p.2 - p.1)))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun δ _ ↦ ?_
    dsimp only [G]; rw [add_comm, lintegral_add_left (by fun_prop)]
  -- Step C: substitute `r = 2 * cos δ ∈ (0, 2)`
  have hStepC :
      2 * ∫⁻ δ in Ioo 0 (Real.pi / 2),
          ∫⁻ φ in Ioo 0 (2 * Real.pi), (h (φ - δ, φ + δ) + h (φ + δ, φ - δ)) =
        ∫⁻ r in Ioo (0 : ℝ) 2, ∫⁻ φ in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal r *
            ((h (φ - Real.arccos (r / 2), φ + Real.arccos (r / 2)) +
              h (φ + Real.arccos (r / 2), φ - Real.arccos (r / 2))) *
              ENNReal.ofReal ((r / 2) * Real.sqrt (4 - r ^ 2))⁻¹) := by
    let H : ℝ → ℝ≥0∞ := fun δ ↦ ∫⁻ φ in Ioo 0 (2 * Real.pi), (h (φ - δ, φ + δ) + h (φ + δ, φ - δ))
    have himg : (fun r ↦ Real.arccos (r / 2)) '' Ioo (0 : ℝ) 2 = Ioo 0 (Real.pi / 2) := by
      ext δ; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr2⟩, rfl⟩
        exact ⟨Real.arccos_one ▸ Real.arccos_lt_arccos (by linarith) (by linarith) le_rfl,
          Real.arccos_zero ▸ Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)⟩
      · rintro ⟨hδ0, hδpi⟩
        refine ⟨2 * Real.cos δ, ⟨mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hδpi⟩), ?_⟩,
        ?_⟩
        · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, by linarith⟩ hδ0
          rw [Real.cos_zero] at hlt; linarith
        · rw [mul_div_cancel_left₀ _ two_ne_zero]; exact Real.arccos_cos hδ0.le (by linarith)
    change 2 * ∫⁻ δ in Ioo 0 (Real.pi / 2), H δ = _
    rw [← himg]
    have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 2)
      (f := fun r ↦ Real.arccos (r / 2)) (f' := fun r ↦ -(Real.sqrt (4 - r ^ 2))⁻¹)
      measurableSet_Ioo (fun r hr ↦ by
        have hd := HasDerivAt.comp r
          (Real.hasDerivAt_arccos (x := r / 2) (by linarith [hr.1]) (by linarith [hr.2]))
          (by simpa using (hasDerivAt_id r).div_const (2 : ℝ))
        have hsq : Real.sqrt (4 - r ^ 2) = 2 * Real.sqrt (1 - (r / 2) ^ 2) := by
          rw [show 4 - r ^ 2 = 4 * (1 - (r / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
        have hdeq : -(1 / Real.sqrt (1 - (r / 2) ^ 2)) * 2⁻¹ = -(Real.sqrt (4 - r ^ 2))⁻¹ := by
          rw [hsq]; field_simp
        rw [hdeq] at hd; exact hd.hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        have hc := congrArg Real.cos hEq
        rw [Real.cos_arccos (by linarith [hr₁.1]) (by linarith [hr₁.2]),
          Real.cos_arccos (by linarith [hr₂.1]) (by linarith [hr₂.2])] at hc; linarith) H
    have hH_meas : Measurable H := Measurable.lintegral_prod_right'
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ h (p.2 - p.1, p.2 + p.1) + h (p.2 + p.1, p.2 - p.1))
    rw [hj, ← lintegral_const_mul 2 (by fun_prop : Measurable fun r : ℝ ↦
      ENNReal.ofReal |-(Real.sqrt (4 - r ^ 2))⁻¹| * H (Real.arccos (r / 2)))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h4r : 0 < Real.sqrt (4 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
    have hcoef : (2 : ℝ≥0∞) * ENNReal.ofReal |(Real.sqrt (4 - r ^ 2))⁻¹| =
        ENNReal.ofReal r * ENNReal.ofReal ((r / 2) * Real.sqrt (4 - r ^ 2))⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr h4r), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul hr.1.le]
      congr 1; field_simp [hr.1.ne', h4r.ne']
    rw [abs_neg, ← mul_assoc, hcoef]
    change ENNReal.ofReal r * ENNReal.ofReal ((r / 2) * Real.sqrt (4 - r ^ 2))⁻¹ *
        ∫⁻ φ in Ioo 0 (2 * Real.pi), _ = _
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ by ring
  -- Step D: pass from polar coordinates `(r, φ) ∈ (0, 2) × (0, 2π)` to `Metric.ball 0 2`
  have hStepD :
      ∫⁻ r in Ioo (0 : ℝ) 2, ∫⁻ φ in Ioo 0 (2 * Real.pi),
          ENNReal.ofReal r *
            ((h (φ - Real.arccos (r / 2), φ + Real.arccos (r / 2)) +
              h (φ + Real.arccos (r / 2), φ - Real.arccos (r / 2))) *
              ENNReal.ofReal ((r / 2) * Real.sqrt (4 - r ^ 2))⁻¹) =
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
          (h (twoCircleAngleMinus y, twoCircleAnglePlus y) +
            h (twoCircleAnglePlus y, twoCircleAngleMinus y)) *
            ENNReal.ofReal (twoCircleJacobian y)⁻¹ := by
    let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2).indicator fun y ↦
        (h (twoCircleAngleMinus y, twoCircleAnglePlus y) +
          h (twoCircleAnglePlus y, twoCircleAngleMinus y)) *
          ENNReal.ofReal (twoCircleJacobian y)⁻¹
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    change _ = ∫⁻ y, F y
    rw [lintegral_E2_eq_polar F (Measurable.indicator (by fun_prop)
    Metric.isOpen_ball.measurableSet)]
    have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) 2 ∪ Ici 2 := by
      ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun h ↦ (lt_or_ge r 2).imp (fun h2 ↦ ⟨h, h2⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)⟩
    rw [hsplit, lintegral_union measurableSet_Ici
      (Set.disjoint_left.mpr fun r hr1 hr2 ↦ by linarith [hr1.2, mem_Ici.mp hr2]),
      setLIntegral_eq_zero measurableSet_Ici fun r hr ↦ setLIntegral_eq_zero measurableSet_Ioo
        fun φ _ ↦ by
          have hn : ‖r • circlePoint φ‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ici.mp hr]), norm_circlePoint,
            mul_one]
          have hnot : r • circlePoint φ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
            simp [Metric.mem_ball, dist_zero_right, hn, not_lt.mpr (mem_Ici.mp hr)]
          simp [F, indicator_of_notMem hnot], add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    have hnorm : ‖r • circlePoint φ‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_circlePoint, mul_one]
    have hmem : r • circlePoint φ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      simp [Metric.mem_ball, dist_zero_right, hnorm, hr.2]
    have harg : ∃ k : ℤ, argE2 (r • circlePoint φ) = φ + (k : ℝ) * (2 * Real.pi) := by
      have hz : (⟨(r • circlePoint φ) 0, (r • circlePoint φ) 1⟩ : ℂ) =
          (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by
        apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsub := Complex.arg_mul_cos_add_sin_mul_I_sub hr.1 φ
      exact ⟨⌊(Real.pi - φ) / (2 * Real.pi)⌋, by rw [argE2, hz]; linarith⟩
    obtain ⟨k, hk⟩ := harg
    have hperZ : ∀ a b : ℝ, ∀ n : ℤ,
        h (a + (n : ℝ) * (2 * Real.pi), b + (n : ℝ) * (2 * Real.pi)) = h (a, b) := by
      have hN : ∀ a b : ℝ, ∀ m : ℕ,
          h (a + (m : ℝ) * (2 * Real.pi), b + (m : ℝ) * (2 * Real.pi)) = h (a, b) := by
        intro a b m; induction m with
        | zero => simp
        | succ m ih =>
          push_cast
          rw [show a + ((m : ℝ) + 1) * (2 * Real.pi) = (a + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi
              by ring,
            show b + ((m : ℝ) + 1) * (2 * Real.pi) = (b + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi
              by ring, hper_diag, ih]
      intro a b n; rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · exact_mod_cast hN a b m
      · have h1 := hN (a + ((-m : ℤ) : ℝ) * (2 * Real.pi)) (b + ((-m : ℤ) : ℝ) * (2 * Real.pi)) m
        push_cast at h1 ⊢
        rw [show a + -(m : ℝ) * (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) = a by ring,
          show b + -(m : ℝ) * (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) = b by ring] at h1
        exact h1.symm
    simp only [F, indicator_of_mem hmem, twoCircleAngleMinus, twoCircleAnglePlus,
      twoCircleJacobian, hnorm, hk]
    rw [show h (φ + (k : ℝ) * (2 * Real.pi) - Real.arccos (r / 2),
          φ + (k : ℝ) * (2 * Real.pi) + Real.arccos (r / 2)) =
          h (φ - Real.arccos (r / 2), φ + Real.arccos (r / 2)) by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          hperZ (φ - Real.arccos (r / 2)) (φ + Real.arccos (r / 2)) k,
      show h (φ + (k : ℝ) * (2 * Real.pi) + Real.arccos (r / 2),
          φ + (k : ℝ) * (2 * Real.pi) - Real.arccos (r / 2)) =
          h (φ + Real.arccos (r / 2), φ - Real.arccos (r / 2)) by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          hperZ (φ + Real.arccos (r / 2)) (φ - Real.arccos (r / 2)) k]
  exact hStepA.trans (hStepB.trans (hStepC.trans hStepD))

/-! ### 2. Three-Fold Pushforward Operator and Explicit Formula for `ρ = σ * σ * σ` -/

/-- Nonnegative (`ℝ≥0∞`-valued) three-fold circle pushforward density along
`(θ₀, θ₁, θ₂) ↦ ω(θ₀) + ω(θ₁) + ω(θ₂)`. -/
noncomputable def triplePushforwardENNReal (f : (Fin 3 → ℝ) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 (2 * Real.pi),
    if ‖x - circlePoint t‖ < 2 then
      let y := x - circlePoint t
      (f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
        f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) *
        ENNReal.ofReal (twoCircleJacobian y)⁻¹
    else 0

/-- Complex-valued three-fold circle pushforward density `(T f)(x)` along
`(θ₀, θ₁, θ₂) ↦ ω(θ₀) + ω(θ₁) + ω(θ₂)`. -/
noncomputable def triplePushforward (f : (Fin 3 → ℝ) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ t in Ioo 0 (2 * Real.pi),
    if ‖x - circlePoint t‖ < 2 then
      let y := x - circlePoint t
      (((f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
          f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) : ℂ) *
        ((twoCircleJacobian y)⁻¹ : ℝ))
    else 0

theorem triplePushforwardENNReal_def (f : (Fin 3 → ℝ) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforwardENNReal f x =
      ∫⁻ t in Ioo 0 (2 * Real.pi),
        if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) *
            ENNReal.ofReal (twoCircleJacobian y)⁻¹
        else 0 := rfl

theorem triplePushforward_def (f : (Fin 3 → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward f x =
      ∫ t in Ioo 0 (2 * Real.pi),
        if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (((f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
              f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) : ℂ) *
            ((twoCircleJacobian y)⁻¹ : ℝ))
        else 0 := rfl

private lemma measurable_vec3 {α : Type*} [MeasurableSpace α]
    {a b c : α → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun x ↦ ![a x, b x, c x]) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private lemma measurable_sumThree : Measurable sumThree := by
  have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
    funext sumThree_def
  rw [heq]; fun_prop

private lemma measurable_prod_sub_circlePoint :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 - circlePoint p.2 :=
  measurable_fst.sub (measurable_circlePoint.comp measurable_snd)

private lemma measurable_tripleKernelENNReal {f : (Fin 3 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      if ‖p.1 - circlePoint p.2‖ < 2 then
        let y := p.1 - circlePoint p.2
        (f ![twoCircleAngleMinus y, twoCircleAnglePlus y, p.2] +
          f ![twoCircleAnglePlus y, twoCircleAngleMinus y, p.2]) *
          ENNReal.ofReal (twoCircleJacobian y)⁻¹
      else 0 := by
  have hy := measurable_prod_sub_circlePoint
  refine Measurable.ite (measurableSet_lt hy.norm measurable_const) ?_ measurable_const
  refine ((hf.comp (measurable_vec3 (measurable_twoCircleAngleMinus.comp hy)
    (measurable_twoCircleAnglePlus.comp hy) measurable_snd)).add
    (hf.comp (measurable_vec3 (measurable_twoCircleAnglePlus.comp hy)
      (measurable_twoCircleAngleMinus.comp hy) measurable_snd))).mul ?_
  exact Measurable.ennreal_ofReal (measurable_twoCircleJacobian.comp hy).inv

@[fun_prop] theorem measurable_triplePushforwardENNReal {f : (Fin 3 → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (triplePushforwardENNReal f) :=
  (measurable_tripleKernelENNReal hf).lintegral_prod_right'

/-- Exact `3`-fold pushforward identity for nonnegative measurable functions: integrating `φ * T f`
over `ℝ²` equals integrating `φ(ω(t₁) + ω(t₂) + ω(t₃)) * f(t₁, t₂, t₃)` over `(0, 2π)³`. -/
theorem lintegral_triplePushforwardENNReal_mul {φ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hφ : Measurable φ) {f : (Fin 3 → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ θ (i : Fin 3), f (Function.update θ i (θ i + 2 * Real.pi)) = f θ) :
    ∫⁻ x, φ x * triplePushforwardENNReal f x =
      ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi), φ (sumThree ![t₁, t₂, t₃]) * f ![t₁, t₂, t₃] := by
  let K : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun p ↦
    if ‖p.1 - circlePoint p.2‖ < 2 then
      let y := p.1 - circlePoint p.2
      (f ![twoCircleAngleMinus y, twoCircleAnglePlus y, p.2] +
        f ![twoCircleAnglePlus y, twoCircleAngleMinus y, p.2]) *
        ENNReal.ofReal (twoCircleJacobian y)⁻¹
    else 0
  have hK_meas : Measurable K := measurable_tripleKernelENNReal hf
  have hLHS : ∫⁻ x, φ x * triplePushforwardENNReal f x =
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi),
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
          φ (y + circlePoint t₃) *
            ((f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t₃] +
              f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t₃]) *
              ENNReal.ofReal (twoCircleJacobian y)⁻¹) := by
    have h1 : ∀ x : EuclideanSpace ℝ (Fin 2),
        φ x * triplePushforwardENNReal f x = ∫⁻ t₃ in Ioo 0 (2 * Real.pi), φ x * K (x, t₃) :=
      fun x ↦ (lintegral_const_mul (φ x)
        (hK_meas.comp (measurable_const.prodMk measurable_id))).symm
    simp_rw [h1]
    rw [lintegral_lintegral_swap ((hφ.comp measurable_fst).mul hK_meas).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t₃ _ ↦ ?_
    rw [← lintegral_add_right_eq_self (fun y ↦ φ y * K (y, t₃)) (circlePoint t₃)]
    have heq : ∀ y : EuclideanSpace ℝ (Fin 2),
        φ (y + circlePoint t₃) * K (y + circlePoint t₃, t₃) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2).indicator (fun y ↦
            φ (y + circlePoint t₃) *
              ((f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t₃] +
                f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t₃]) *
                ENNReal.ofReal (twoCircleJacobian y)⁻¹)) y := by
      intro y; simp only [K, add_sub_cancel_right]; by_cases hy : ‖y‖ < 2 <;> simp [hy]
    simp_rw [heq]; exact lintegral_indicator Metric.isOpen_ball.measurableSet _
  rw [hLHS]
  have hinner : ∀ t₃ : ℝ,
      ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
          φ (y + circlePoint t₃) *
            ((f ![twoCircleAngleMinus y, twoCircleAnglePlus y, t₃] +
              f ![twoCircleAnglePlus y, twoCircleAngleMinus y, t₃]) *
              ENNReal.ofReal (twoCircleJacobian y)⁻¹) =
        ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          φ (sumThree ![t₁, t₂, t₃]) * f ![t₁, t₂, t₃] := by
    intro t₃
    let h : ℝ × ℝ → ℝ≥0∞ := fun p ↦ φ (sumThree ![p.1, p.2, t₃]) * f ![p.1, p.2, t₃]
    have hv : Measurable fun p : ℝ × ℝ ↦ ![p.1, p.2, t₃] :=
      measurable_vec3 measurable_fst measurable_snd measurable_const
    have hh : Measurable h := (hφ.comp (measurable_sumThree.comp hv)).mul (hf.comp hv)
    have hper₁ : ∀ a b, h (a + 2 * Real.pi, b) = h (a, b) := fun a b ↦ by
      have hupd : ![a + 2 * Real.pi, b, t₃] =
          Function.update ![a, b, t₃] 0 (![a, b, t₃] 0 + 2 * Real.pi) := by
        ext i; fin_cases i <;> rfl
      simp only [h, hupd, hper]; congr 2; simp only [sumThree_def]; simp
    have hper₂ : ∀ a b, h (a, b + 2 * Real.pi) = h (a, b) := fun a b ↦ by
      have hupd : ![a, b + 2 * Real.pi, t₃] =
          Function.update ![a, b, t₃] 1 (![a, b, t₃] 1 + 2 * Real.pi) := by
        ext i; fin_cases i <;> rfl
      simp only [h, hupd, hper]; congr 2; simp only [sumThree_def]; simp
    rw [lintegral_twoCircle_eq_lintegral_disk hh hper₁ hper₂]
    have hball_ae : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 =ᵐ[volume]
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ {0} :=
      (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))).symm
    rw [setLIntegral_congr hball_ae, setLIntegral_congr hball_ae]
    refine setLIntegral_congr_fun
      (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)) fun y hy ↦ ?_
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
    have hy2 : ‖y‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
    have hsum1 :
        sumThree ![twoCircleAngleMinus y, twoCircleAnglePlus y, t₃] = y + circlePoint t₃ := by
      simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [circlePoint_twoCircleAngle_add hy0 hy2]
    have hsum2 :
        sumThree ![twoCircleAnglePlus y, twoCircleAngleMinus y, t₃] = y + circlePoint t₃ := by
      simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [add_comm (circlePoint (twoCircleAnglePlus y)), circlePoint_twoCircleAngle_add hy0 hy2]
    simp only [h, hsum1, hsum2, ← mul_add, mul_assoc]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' (by
    have hv := measurable_vec3 (measurable_snd.comp measurable_fst) measurable_snd
      (measurable_fst.comp measurable_fst)
    exact (hφ.comp (measurable_sumThree.comp hv)).mul (hf.comp hv))).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ lintegral_lintegral_swap ?_
  have hv : Measurable fun p : ℝ × ℝ ↦ ![t₁, p.2, p.1] :=
    measurable_vec3 measurable_const measurable_snd measurable_fst
  exact ((hφ.comp (measurable_sumThree.comp hv)).mul (hf.comp hv)).aemeasurable

/-! ### 3. Radial Symmetry, Explicit `ρ = σ * σ * σ` Identity, and `L²` / Plancherel Bounds -/

/-- Planar rotation by angle `φ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotE2 (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1]

theorem rotE2_def (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotE2 φ x =
      WithLp.toLp 2 ![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1] :=
  rfl

@[simp, grind =]
theorem rotE2_apply_zero (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotE2 φ x 0 = Real.cos φ * x 0 - Real.sin φ * x 1 := rfl

@[simp, grind =]
theorem rotE2_apply_one (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotE2 φ x 1 = Real.sin φ * x 0 + Real.cos φ * x 1 := rfl

private lemma rotE2_sub (φ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    rotE2 φ (x - y) = rotE2 φ x - rotE2 φ y := by
  ext i; fin_cases i <;> simp [rotE2] <;> ring

private lemma norm_rotE2 (φ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ‖rotE2 φ y‖ = ‖y‖ := by
  have hsq : ‖rotE2 φ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotE2_apply_zero, rotE2_apply_one]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.cos_sq_add_sin_sq φ
  nlinarith [norm_nonneg (rotE2 φ y), norm_nonneg y]

private lemma rotE2_circlePoint (φ t : ℝ) : rotE2 φ (circlePoint t) = circlePoint (t + φ) := by
  ext i; fin_cases i <;>
    simp [rotE2, circlePoint_def, Real.cos_add, Real.sin_add] <;> ring

/-- Rotation invariance of the three-fold pushforward density `triplePushforwardENNReal (fun _ ↦ 1)`
under planar rotation `rotE2 φ`. -/
theorem triplePushforwardENNReal_one_rotation (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforwardENNReal (fun _ ↦ 1) (rotE2 φ x) = triplePushforwardENNReal (fun _ ↦ 1) x := by
  let G : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      (2 : ℝ≥0∞) * ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
    else 0
  have hG_per : Function.Periodic G (2 * Real.pi) := fun t ↦ by
    simp only [G, circlePoint_add_two_pi]
  have hrot_eq : ∀ t : ℝ,
      (if ‖rotE2 φ x - circlePoint (t + φ)‖ < 2 then
          ((1 : ℝ≥0∞) + 1) * ENNReal.ofReal (twoCircleJacobian (rotE2 φ x - circlePoint (t + φ)))⁻¹
        else 0) = G t := by
    intro t
    have hdiff : rotE2 φ x - circlePoint (t + φ) = rotE2 φ (x - circlePoint t) := by
      rw [← rotE2_circlePoint, rotE2_sub]
    have hnorm : ‖rotE2 φ x - circlePoint (t + φ)‖ = ‖x - circlePoint t‖ := by
      rw [hdiff, norm_rotE2]
    have hjac : twoCircleJacobian (rotE2 φ x - circlePoint (t + φ)) =
        twoCircleJacobian (x - circlePoint t) := by
      simp only [twoCircleJacobian, hnorm]
    simp only [G, hnorm, hjac, one_add_one_eq_two]
  simp only [triplePushforwardENNReal_def, one_add_one_eq_two]
  change (∫⁻ t in Ioo 0 (2 * Real.pi),
      if ‖rotE2 φ x - circlePoint t‖ < 2 then
        (2 : ℝ≥0∞) * ENNReal.ofReal (twoCircleJacobian (rotE2 φ x - circlePoint t))⁻¹
      else 0) = ∫⁻ t in Ioo 0 (2 * Real.pi), G t
  rw [← lintegral_Ioo_add_eq hG_per (-φ),
    show Ioo (-φ) (-φ + 2 * Real.pi) = Ioo (0 + -φ) (2 * Real.pi + -φ) by ring_nf,
    lintegral_Ioo_shift_right]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    simpa only [one_add_one_eq_two, neg_add_cancel_right, sub_eq_add_neg] using hrot_eq (t - φ)

private lemma rotE2_neg_argE2 (x : EuclideanSpace ℝ (Fin 2)) :
    rotE2 (-argE2 x) x = WithLp.toLp 2 ![‖x‖, 0] := by
  by_cases hx : x = 0
  · subst hx; ext i; fin_cases i <;> simp [rotE2]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hznorm : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := by
      rw [← e2ToComplex_apply]; exact e2ToComplex.norm_map x
    have hcos : ‖x‖ * Real.cos (argE2 x) = x 0 := by
      have h1 := Complex.norm_mul_cos_arg ⟨x 0, x 1⟩; rwa [hznorm, ← argE2_def] at h1
    have hsin : ‖x‖ * Real.sin (argE2 x) = x 1 := by
      have h1 := Complex.norm_mul_sin_arg ⟨x 0, x 1⟩; rwa [hznorm, ← argE2_def] at h1
    have hnsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i
    · apply mul_left_cancel₀ hxn.ne'
      simp only [Fin.zero_eta, Fin.isValue, rotE2_apply_zero, Real.cos_neg, Real.sin_neg,
        Matrix.cons_val_zero]
      linear_combination x.ofLp 0 * hcos + x.ofLp 1 * hsin + hnsq
    · apply mul_left_cancel₀ hxn.ne'
      simp only [Fin.mk_one, Fin.isValue, rotE2_apply_one, Real.cos_neg, Real.sin_neg,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination x.ofLp 1 * hcos - x.ofLp 0 * hsin

private lemma triplePushforwardENNReal_one_eq_axis (x : EuclideanSpace ℝ (Fin 2)) :
    triplePushforwardENNReal (fun _ ↦ 1) x =
      triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![‖x‖, 0]) := by
  rw [← rotE2_neg_argE2 x, triplePushforwardENNReal_one_rotation]

private lemma norm_sq_axis_sub_circlePoint (r t : ℝ) :
    ‖WithLp.toLp 2 ![r, 0] - circlePoint t‖ ^ 2 = r ^ 2 - 2 * r * Real.cos t + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, circlePoint_apply_zero,
    circlePoint_apply_one]
  linear_combination Real.cos_sq_add_sin_sq t

private lemma integrableOn_rhoIntegrand {r : ℝ} (hr0 : 0 < r) (hr3 : r < 3) (hr1 : r ≠ 1) :
    IntegrableOn (rhoIntegrand r) (Ioo (rhoLower r) 1) := by
  set L := rhoLower r
  have hL1 : L < 1 := rhoLower_lt_one hr0 hr3
  have h1L : 0 < 1 - L := sub_pos.mpr hL1
  have hL_ge : -1 ≤ L := by
    have : (0 : ℝ) ≤ max 0 ((3 + r) * (r - 1) / (2 * r)) := le_max_left _ _
    dsimp only [L]; rw [rhoLower_def]; linarith
  set a := (1 - r) ^ 2 / (2 * r)
  have ha0 : 0 < a := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1.symm)) (by linarith)
  set δ := a / (1 - L)
  have hδ0 : 0 < δ := div_pos ha0 h1L
  let b := (3 + r) * (1 - r) / (2 * r)
  obtain ⟨m, hm0, hm_bound⟩ : ∃ m : ℝ, 0 < m ∧ ∀ v ∈ Ioo (0 : ℝ) 1,
      m * (1 - v) ≤ (1 + (1 - (1 - L) * v)) * (b + 1 + (1 - (1 - L) * v)) := by
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · have hL_eq : L = -1 := rhoLower_of_lt_one hr0 hlt
      have hb0 : 0 < b := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      refine ⟨2 * b, by positivity, fun v hv ↦ ?_⟩
      have h1u : 1 + (1 - (1 - L) * v) = 2 * (1 - v) := by rw [hL_eq]; ring
      have hbu : b ≤ b + 1 + (1 - (1 - L) * v) := by rw [hL_eq]; linarith [hv.2]
      rw [h1u, show 2 * b * (1 - v) = (2 * (1 - v)) * b by ring]
      exact mul_le_mul_of_nonneg_left hbu (by linarith [hv.2])
    · have hL_eq : L = -1 + (3 + r) * (r - 1) / (2 * r) := rhoLower_of_gt_one hgt
      have h1pL : 0 < 1 + L := by
        have : 0 < (3 + r) * (r - 1) / (2 * r) :=
          div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        linarith
      refine ⟨(1 + L) * (1 - L), by positivity, fun v hv ↦ ?_⟩
      have h1u : 1 + L ≤ 1 + (1 - (1 - L) * v) := by
        have : (1 - L) * v ≤ (1 - L) * 1 := mul_le_mul_of_nonneg_left hv.2.le h1L.le
        linarith
      have hbu : b + 1 + (1 - (1 - L) * v) = (1 - L) * (1 - v) := by
        dsimp only [b]; rw [hL_eq]; ring
      rw [hbu, show (1 + L) * (1 - L) * (1 - v) = (1 + L) * ((1 - L) * (1 - v)) by ring]
      exact mul_le_mul_of_nonneg_right h1u (mul_nonneg h1L.le (sub_nonneg.mpr hv.2.le))
  let cDen : ℝ := Real.sqrt ((1 - L) ^ 2 * m)
  have hcDen0 : 0 < cDen := Real.sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero h1L.ne') hm0)
  let C : ℝ := 2 / cDen
  let base : ℝ → ℝ := fun v ↦
    C * ((Real.sqrt v * Real.sqrt (v + δ))⁻¹ + (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹)
  have hbase_int : IntegrableOn base (Ioo 0 1) := by
    have h1 := integrableOn_inv_sqrt_mul_sqrt_add hδ0
    let sub1 := Homeomorph.subLeft (1 : ℝ)
    have hmp : MeasurePreserving sub1 volume volume := Measure.measurePreserving_sub_left volume 1
    have himg : sub1 '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext u; simp only [mem_image, mem_Ioo, sub1, Homeomorph.subLeft_apply]
      exact ⟨fun ⟨v, ⟨h1, h2⟩, hv⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨1 - u, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have h2 :
        IntegrableOn (fun v : ℝ ↦ (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹) (Ioo 0 1) := by
      rw [← himg, ← hmp.map_eq, sub1.measurableEmbedding.integrableOn_map_iff,
        preimage_image_eq _ sub1.injective] at h1
      exact h1
    exact (h1.add h2).const_mul C
  have hmeas_rho : Measurable (rhoIntegrand r) := by
    have heq : rhoIntegrand r = fun u ↦ (Real.sqrt (1 - u ^ 2) *
        Real.sqrt ((1 - r) ^ 2 / (2 * r) + 1 - u) *
        Real.sqrt ((3 + r) * (1 - r) / (2 * r) + 1 + u))⁻¹ :=
      funext (rhoIntegrand_def r)
    rw [heq]; fun_prop
  refine ⟨hmeas_rho.aestronglyMeasurable, ?_⟩
  have himg_aff : (fun v : ℝ ↦ 1 - (1 - L) * v) '' Ioo (0 : ℝ) 1 = Ioo L 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      have hmul1 : 0 < (1 - L) * v := mul_pos h1L hv1
      have hmul2 : (1 - L) * v < (1 - L) * 1 := mul_lt_mul_of_pos_left hv2 h1L
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu1, hu2⟩
      refine ⟨(1 - u) / (1 - L), ⟨div_pos (by linarith) h1L,
        (div_lt_one h1L).mpr (by linarith)⟩, ?_⟩
      field_simp; ring
  have hbound_pt : ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖rhoIntegrand r (1 - (1 - L) * v)‖ₑ ≤ ENNReal.ofReal (base v) := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    set u := 1 - (1 - L) * v
    have hu : u ∈ Ioo L 1 := by
      have hmul1 : 0 < (1 - L) * v := mul_pos h1L hv.1
      have hmul2 : (1 - L) * v < (1 - L) * 1 := mul_lt_mul_of_pos_left hv.2 h1L
      exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    have h1mu_eq : 1 - u = (1 - L) * v := by dsimp only [u]; ring
    have ha_eq : a + (1 - u) = (1 - L) * (v + δ) := by
      rw [h1mu_eq]; dsimp only [δ]; field_simp; ring
    have ha_nn : 0 ≤ a + 1 - u := by rw [add_sub_assoc, ha_eq]; positivity
    have hb_nn : 0 ≤ b + 1 + u := by
      have h1pu : 0 < 1 + u := by linarith [hu.1, hL_ge]
      nlinarith [hm_bound v hv]
    have hden_ge : cDen * (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ)) ≤
        Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u) := by
      have hrad_le : ((1 - L) ^ 2 * m) * (v * (1 - v) * (v + δ)) ≤
          (1 - u ^ 2) * (a + 1 - u) * (b + 1 + u) := by
        have h1 : ((1 - L) ^ 2 * m) * (v * (1 - v) * (v + δ)) =
            ((1 - L) * v) * ((1 - L) * (v + δ)) * (m * (1 - v)) := by ring
        have h2 : (1 - u ^ 2) * (a + 1 - u) * (b + 1 + u) =
            (1 - u) * (a + (1 - u)) * ((1 + u) * (b + 1 + u)) := by ring
        rw [h1, h2, ← h1mu_eq, ← ha_eq]
        exact mul_le_mul_of_nonneg_left (hm_bound v hv)
          (mul_nonneg (sub_nonneg.mpr hu.2.le) (add_nonneg ha0.le (sub_nonneg.mpr hu.2.le)))
      have hsq_rad := Real.sqrt_le_sqrt hrad_le
      have hsq_lhs : Real.sqrt (((1 - L) ^ 2 * m) * (v * (1 - v) * (v + δ))) =
          cDen * (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ)) := by
        rw [← Real.sqrt_sq (by positivity :
          0 ≤ cDen * (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ)))]
        congr 1; dsimp only [cDen]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg _) hm0.le), mul_pow, mul_pow,
          Real.sq_sqrt hv0.le, Real.sq_sqrt hv1.le, Real.sq_sqrt (add_nonneg hv0.le hδ0.le)]
      have hsq_rhs : Real.sqrt ((1 - u ^ 2) * (a + 1 - u) * (b + 1 + u)) =
          Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u) := by
        rw [← Real.sqrt_sq (by positivity :
          0 ≤ Real.sqrt (1 - u ^ 2) * Real.sqrt (a + 1 - u) * Real.sqrt (b + 1 + u))]
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hu.1, hu.2]),
          Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      rw [← hsq_lhs, ← hsq_rhs]
      exact hsq_rad
    have h1d_split : (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ))⁻¹ ≤
        2 * ((Real.sqrt v * Real.sqrt (v + δ))⁻¹ +
          (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹) := by
      have hpos1 : 0 < Real.sqrt v * Real.sqrt (v + δ) := by positivity
      have hpos2 : 0 < Real.sqrt (1 - v) * Real.sqrt (1 - v + δ) := by positivity
      by_cases hv_half : v ≤ 1 / 2
      · have hsq_ge : 1 / 2 ≤ Real.sqrt (1 - v) := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        have hinv_le : (Real.sqrt (1 - v))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        have h1 : (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ))⁻¹ =
            (Real.sqrt (1 - v))⁻¹ * (Real.sqrt v * Real.sqrt (v + δ))⁻¹ := by
          rw [mul_right_comm, mul_inv, mul_comm]
        rw [h1]
        have h2 : (Real.sqrt (1 - v))⁻¹ * (Real.sqrt v * Real.sqrt (v + δ))⁻¹ ≤
            2 * (Real.sqrt v * Real.sqrt (v + δ))⁻¹ :=
          mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hpos1.le)
        linarith [inv_nonneg.mpr hpos2.le]
      · push Not at hv_half
        have hsq_ge : 1 / 2 ≤ Real.sqrt v := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        have hinv_le : (Real.sqrt v)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        have h1 : (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ))⁻¹ ≤
            (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          have hle : Real.sqrt (1 - v + δ) ≤ Real.sqrt (v + δ) := Real.sqrt_le_sqrt (by linarith)
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        have h2 : (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹ =
            (Real.sqrt v)⁻¹ * (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹ := by
          rw [mul_assoc, mul_inv]
        have h3 : (Real.sqrt v)⁻¹ * (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹ ≤
            2 * (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹ :=
          mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hpos2.le)
        linarith [inv_nonneg.mpr hpos1.le]
    have hden_pos : 0 < cDen * (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ)) := by
      positivity
    have hle_real : rhoIntegrand r u ≤ base v := by
      dsimp only [base, C]; rw [rhoIntegrand_def]
      have hinv_den : (Real.sqrt (1 - u ^ 2) * Real.sqrt ((1 - r) ^ 2 / (2 * r) + 1 - u) *
          Real.sqrt ((3 + r) * (1 - r) / (2 * r) + 1 + u))⁻¹ ≤
          cDen⁻¹ * (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ))⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ hden_pos hden_ge
      calc
        (Real.sqrt (1 - u ^ 2) * Real.sqrt ((1 - r) ^ 2 / (2 * r) + 1 - u) *
            Real.sqrt ((3 + r) * (1 - r) / (2 * r) + 1 + u))⁻¹
          ≤ cDen⁻¹ * (Real.sqrt v * Real.sqrt (1 - v) * Real.sqrt (v + δ))⁻¹ := hinv_den
        _ ≤ cDen⁻¹ *
              (2 * ((Real.sqrt v * Real.sqrt (v + δ))⁻¹ +
                (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹)) :=
            mul_le_mul_of_nonneg_left h1d_split (by positivity)
        _ = 2 / cDen *
              ((Real.sqrt v * Real.sqrt (v + δ))⁻¹ +
                (Real.sqrt (1 - v) * Real.sqrt (1 - v + δ))⁻¹) := by ring
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by rw [rhoIntegrand_def]; positivity)]
    exact ENNReal.ofReal_le_ofReal hle_real
  change ∫⁻ u in Ioo L 1, ‖rhoIntegrand r u‖ₑ < ⊤
  rw [← himg_aff, lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1)
    (f := fun v : ℝ ↦ 1 - (1 - L) * v) (f' := fun _ ↦ -(1 - L)) measurableSet_Ioo
    (fun v _ ↦ by
      have hd := ((hasDerivAt_id v).const_mul (1 - L)).const_sub 1
      rw [mul_one] at hd; exact hd.hasDerivWithinAt)
    (fun v₁ _ v₂ _ hEq ↦ mul_left_cancel₀ h1L.ne' (sub_right_injective hEq))]
  have hle_int : ∫⁻ v in Ioo (0 : ℝ) 1,
      ENNReal.ofReal |-(1 - L)| * ‖rhoIntegrand r (1 - (1 - L) * v)‖ₑ ≤
      ENNReal.ofReal (1 - L) * ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (base v) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun v hv ↦ ?_
    rw [abs_neg, abs_of_pos h1L]
    exact mul_le_mul_of_nonneg_left (hbound_pt v hv) zero_le
  refine lt_of_le_of_lt hle_int (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have hbase_fin := hbase_int.2
  have hae_base : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (base v) = ‖base v‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv0 : 0 < v := hv.1
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have hnn : 0 ≤ base v := by dsimp only [base, C]; positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  rwa [lintegral_congr_ae hae_base]

/-- Explicit radial evaluation
`triplePushforwardENNReal (fun _ ↦ 1) x = ENNReal.ofReal (rhoFormula ‖x‖)`
for every `x ∈ EuclideanSpace ℝ (Fin 2)` with `0 < ‖x‖`, `‖x‖ < 3`, and `‖x‖ ≠ 1`. -/
theorem triplePushforwardENNReal_one_eq_rhoFormula {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < ‖x‖) (hx3 : ‖x‖ < 3) (hx1 : ‖x‖ ≠ 1) :
    triplePushforwardENNReal (fun _ ↦ 1) x = ENNReal.ofReal (rhoFormula ‖x‖) := by
  set r := ‖x‖
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
  rw [triplePushforwardENNReal_one_eq_axis x]
  change triplePushforwardENNReal (fun _ ↦ 1) x₀ = ENNReal.ofReal (rhoFormula r)
  let G : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x₀ - circlePoint t‖ < 2 then
      (2 : ℝ≥0∞) * ENNReal.ofReal (twoCircleJacobian (x₀ - circlePoint t))⁻¹
    else 0
  have hG_symm : ∀ t : ℝ, G (2 * Real.pi - t) = G t := by
    intro t
    have hnorm : ‖x₀ - circlePoint (2 * Real.pi - t)‖ = ‖x₀ - circlePoint t‖ := by
      have hsq : ‖x₀ - circlePoint (2 * Real.pi - t)‖ ^ 2 = ‖x₀ - circlePoint t‖ ^ 2 := by
        simp only [x₀, norm_sq_axis_sub_circlePoint, Real.cos_two_pi_sub]
      nlinarith [norm_nonneg (x₀ - circlePoint (2 * Real.pi - t)),
        norm_nonneg (x₀ - circlePoint t)]
    simp only [G, twoCircleJacobian, hnorm]
  have hsplit : Ioo 0 (2 * Real.pi) =ᵐ[volume] Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) := by
    have heq : Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) =
        Ioo 0 (2 * Real.pi) \ {Real.pi} := by
      ext t; simp only [mem_union, mem_Ioo, mem_sdiff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith [Real.pi_pos]⟩, by linarith⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [Real.pi_pos], h2⟩, by linarith⟩),
        fun ⟨⟨h1, h2⟩, hpi⟩ ↦ (lt_or_gt_of_ne hpi).imp (fun hlt ↦ ⟨h1, hlt⟩)
          (fun hgt ↦ ⟨hgt, h2⟩)⟩
    rw [heq]
    exact (sdiff_ae_eq_self.mpr
      (measure_mono_null inter_subset_right (measure_singleton Real.pi))).symm
  have hfold : triplePushforwardENNReal (fun _ ↦ 1) x₀ =
      ∫⁻ t in Ioo 0 Real.pi,
        if ‖x₀ - circlePoint t‖ < 2 then
          (4 : ℝ≥0∞) * ENNReal.ofReal (twoCircleJacobian (x₀ - circlePoint t))⁻¹
        else 0 := by
    simp only [triplePushforwardENNReal_def, one_add_one_eq_two]
    change ∫⁻ t in Ioo 0 (2 * Real.pi), G t = _
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1])]
    have himg : (fun t : ℝ ↦ 2 * Real.pi - t) '' Ioo 0 Real.pi = Ioo Real.pi (2 * Real.pi) := by
      ext u; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨t, ⟨h1, h2⟩, htu⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨2 * Real.pi - u, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hrefl : ∫⁻ t in Ioo Real.pi (2 * Real.pi), G t = ∫⁻ t in Ioo 0 Real.pi, G t := by
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 Real.pi)
        (f := fun t : ℝ ↦ 2 * Real.pi - t) (f' := fun _ ↦ -1) measurableSet_Ioo
        (fun t _ ↦ ((hasDerivAt_id t).const_sub (2 * Real.pi)).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ by linarith) G]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, hG_symm]
    rw [hrefl, ← two_mul, ← lintegral_const_mul' 2 _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [G]; split_ifs <;> simp [← mul_assoc]; norm_num
  rw [hfold]
  -- Change variables `u = cos t` (`t = arccos u`) from `(0, π)` onto `(rhoLower r, 1)`
  have hcos_bounds : ∀ t ∈ Ioo (0 : ℝ) Real.pi, -1 < Real.cos t ∧ Real.cos t < 1 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have h := Real.strictAntiOn_cos (⟨ht.1.le, ht.2.le⟩ : t ∈ Icc 0 Real.pi)
        (⟨Real.pi_pos.le, le_rfl⟩ : Real.pi ∈ Icc 0 Real.pi) ht.2
      rwa [Real.cos_pi] at h
    · have h := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)
        (⟨ht.1.le, ht.2.le⟩ : t ∈ Icc 0 Real.pi) ht.1
      rwa [Real.cos_zero] at h
  have hcond_iff : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      ‖x₀ - circlePoint t‖ < 2 ↔ rhoLower r < Real.cos t := by
    intro t ht
    have hnorm_iff : ‖x₀ - circlePoint t‖ < 2 ↔ r ^ 2 - 2 * r * Real.cos t + 1 < 4 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_two, norm_sq_axis_sub_circlePoint]
      norm_num
    rw [hnorm_iff]
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · rw [rhoLower_of_lt_one hx0 hlt]
      have h1 := (hcos_bounds t ht).1
      refine ⟨fun _ ↦ h1, fun _ ↦ ?_⟩
      nlinarith
    · rw [rhoLower_of_gt_one hgt]
      constructor
      · intro hsq
        have hnum : (3 + r) * (r - 1) < (1 + Real.cos t) * (2 * r) := by nlinarith
        have hdiv := (div_lt_iff₀ (by linarith : 0 < 2 * r)).mpr hnum
        linarith
      · intro hlow
        have hdiv : (3 + r) * (r - 1) / (2 * r) < 1 + Real.cos t := by linarith
        have hnum := (div_lt_iff₀ (by linarith : 0 < 2 * r)).mp hdiv
        nlinarith
  have hL_ge : -1 ≤ rhoLower r := by
    have : (0 : ℝ) ≤ max 0 ((3 + r) * (r - 1) / (2 * r)) := le_max_left _ _
    rw [rhoLower_def]; linarith
  have hL_lt : rhoLower r < 1 := rhoLower_lt_one hx0 hx3
  have himg_cos : Real.arccos '' Ioo (rhoLower r) 1 =
      Ioo 0 Real.pi ∩ {t | rhoLower r < Real.cos t} := by
    ext t; simp only [mem_image, mem_Ioo, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hu_m1 : -1 < u := by linarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Real.arccos_one ▸ Real.arccos_lt_arccos hu_m1.le hu2 le_rfl
      · exact Real.arccos_neg_one ▸ Real.arccos_lt_arccos le_rfl hu_m1 hu2.le
      · rwa [Real.cos_arccos hu_m1.le hu2.le]
    · rintro ⟨⟨ht1, ht2⟩, hcos⟩
      exact ⟨Real.cos t, ⟨hcos, (hcos_bounds t ⟨ht1, ht2⟩).2⟩,
        Real.arccos_cos ht1.le ht2.le⟩
  let F_t : ℝ → ℝ≥0∞ := fun t ↦
    (4 : ℝ≥0∞) * ENNReal.ofReal (twoCircleJacobian (x₀ - circlePoint t))⁻¹
  have hind_eq : ∫⁻ t in Ioo 0 Real.pi,
      (if ‖x₀ - circlePoint t‖ < 2 then F_t t else 0) =
      ∫⁻ t in Ioo 0 Real.pi ∩ {t | rhoLower r < Real.cos t}, F_t t := by
    have hmeas_cos : MeasurableSet {t : ℝ | rhoLower r < Real.cos t} :=
      measurableSet_lt measurable_const Real.measurable_cos
    rw [← lintegral_inter_add_sdiff _ (Ioo 0 Real.pi) hmeas_cos]
    have hzero : ∫⁻ t in Ioo 0 Real.pi \ {t | rhoLower r < Real.cos t},
        (if ‖x₀ - circlePoint t‖ < 2 then F_t t else 0) = 0 := by
      refine setLIntegral_eq_zero (measurableSet_Ioo.diff hmeas_cos) fun t ht ↦ ?_
      have hnot : ¬ (‖x₀ - circlePoint t‖ < 2) := fun h ↦ ht.2 ((hcond_iff t ht.1).mp h)
      simp [hnot]
    rw [hzero, add_zero]
    refine setLIntegral_congr_fun (measurableSet_Ioo.inter hmeas_cos) fun t ht ↦ ?_
    simp [(hcond_iff t ht.1).mpr ht.2]
  rw [hind_eq, ← himg_cos]
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (rhoLower r) 1)
    (f := Real.arccos) (f' := fun u ↦ -(Real.sqrt (1 - u ^ 2))⁻¹)
    measurableSet_Ioo (fun u hu ↦ by
      have hd := Real.hasDerivAt_arccos (by linarith [hu.1]) hu.2.ne
      simpa only [one_div] using hd.hasDerivWithinAt)
    (fun u₁ hu₁ u₂ hu₂ hEq ↦ (Real.arccos_inj (by linarith [hu₁.1]) hu₁.2.le
      (by linarith [hu₂.1]) hu₂.2.le).mp hEq) F_t
  rw [hj]
  have hsub_eq : ∫⁻ u in Ioo (rhoLower r) 1,
      ENNReal.ofReal |-(Real.sqrt (1 - u ^ 2))⁻¹| * F_t (Real.arccos u) =
      ∫⁻ u in Ioo (rhoLower r) 1, ENNReal.ofReal ((4 / r) * rhoIntegrand r u) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_m1 : -1 < u := by linarith [hu.1]
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.2]
    set A := (1 - r) ^ 2 / (2 * r) + 1 - u
    set B := (3 + r) * (1 - r) / (2 * r) + 1 + u
    have hA0 : 0 < A := by
      have : 0 ≤ (1 - r) ^ 2 / (2 * r) := div_nonneg (sq_nonneg _) (by linarith)
      dsimp only [A]; linarith [hu.2]
    have hB0 : 0 < B := by
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · have : 0 < (3 + r) * (1 - r) / (2 * r) :=
          div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        dsimp only [B]; linarith
      · have hL_eq : rhoLower r = -1 + (3 + r) * (r - 1) / (2 * r) := rhoLower_of_gt_one hgt
        have h1 := hu.1; rw [hL_eq] at h1
        have hB_eq : B = u - (-1 + (3 + r) * (r - 1) / (2 * r)) := by dsimp only [B]; ring
        linarith
    set y := x₀ - circlePoint (Real.arccos u)
    have hy_sq : ‖y‖ ^ 2 = (2 * r) * A := by
      dsimp only [y, x₀, A]
      rw [norm_sq_axis_sub_circlePoint, Real.cos_arccos hu_m1.le hu.2.le]
      field_simp; ring
    have hy4_sq : 4 - ‖y‖ ^ 2 = (2 * r) * B := by
      rw [hy_sq]; dsimp only [A, B]; field_simp; ring
    have hy_norm : ‖y‖ = Real.sqrt (2 * r) * Real.sqrt A := by
      rw [← Real.sqrt_sq (norm_nonneg y), hy_sq, Real.sqrt_mul (by linarith)]
    have hy4_sqrt : Real.sqrt (4 - ‖y‖ ^ 2) = Real.sqrt (2 * r) * Real.sqrt B := by
      rw [hy4_sq, Real.sqrt_mul (by linarith)]
    have hjac : twoCircleJacobian y = r * (Real.sqrt A * Real.sqrt B) := by
      rw [twoCircleJacobian_def, hy4_sqrt, hy_norm]
      have hsq2r : Real.sqrt (2 * r) * Real.sqrt (2 * r) = 2 * r :=
        Real.mul_self_sqrt (by linarith)
      calc
        Real.sqrt (2 * r) * Real.sqrt A / 2 * (Real.sqrt (2 * r) * Real.sqrt B)
            = (Real.sqrt (2 * r) * Real.sqrt (2 * r)) / 2 * (Real.sqrt A * Real.sqrt B) := by ring
        _ = r * (Real.sqrt A * Real.sqrt B) := by rw [hsq2r]; ring
    dsimp only [F_t]
    change ENNReal.ofReal |-(Real.sqrt (1 - u ^ 2))⁻¹| *
        ((4 : ℝ≥0∞) * ENNReal.ofReal (twoCircleJacobian y)⁻¹) = _
    rw [abs_neg, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h1u2)), hjac,
      ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), rhoIntegrand_def]
    congr 1; dsimp only [A, B]; field_simp
  rw [hsub_eq, rhoFormula_eq_setIntegral_Ioo hx0 hx3 hx1,
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_rhoIntegrand hx0 hx3 hx1)
      (ae_of_all _ fun u ↦ by rw [rhoIntegrand_def]; positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ENNReal.ofReal_mul (by positivity)

/-- Outside the ball of radius `3`, `triplePushforwardENNReal (fun _ ↦ 1)` vanishes identically. -/
theorem triplePushforwardENNReal_one_eq_zero_of_three_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 3 < ‖x‖) : triplePushforwardENNReal (fun _ ↦ 1) x = 0 := by
  rw [triplePushforwardENNReal_def]
  refine setLIntegral_eq_zero measurableSet_Ioo fun t _ ↦ ?_
  have htri : ‖x‖ ≤ ‖circlePoint t‖ + ‖x - circlePoint t‖ := norm_le_insert' x (circlePoint t)
  rw [norm_circlePoint] at htri
  have hnot : ¬ (‖x - circlePoint t‖ < 2) := by linarith
  simp [hnot]

private lemma volume_sphere_E2_eq_zero (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.sphere 0 R) = 0 := by
  have hs : MeasurableSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    Metric.isClosed_sphere.measurableSet
  rw [← lintegral_indicator_one hs]
  change ∫⁻ y, (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun _ ↦ 1) y = 0
  rw [lintegral_E2_eq_polar _ (measurable_const.indicator hs)]
  have hae : Ioi (0 : ℝ) =ᵐ[volume] Ioi (0 : ℝ) \ {R} :=
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton R))).symm
  rw [setLIntegral_congr hae]
  refine setLIntegral_eq_zero (measurableSet_Ioi.diff (measurableSet_singleton R)) fun r hr ↦ ?_
  refine setLIntegral_eq_zero measurableSet_Ioo fun φ _ ↦ ?_
  have hnot : r • circlePoint φ ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_circlePoint, mul_one]
    exact hr.2
  simp [indicator_of_notMem hnot]

/-- Almost-everywhere equality
`triplePushforwardENNReal (fun _ ↦ 1) x = ENNReal.ofReal (rhoFormula ‖x‖)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem triplePushforwardENNReal_one_ae_eq_rhoFormula :
    triplePushforwardENNReal (fun _ ↦ 1) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (rhoFormula ‖x‖) := by
  have hnull : volume
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 0 ∪
        Metric.sphere 0 1 ∪ Metric.sphere 0 3) = 0 := by
    have h1 := measure_union_null (volume_sphere_E2_eq_zero 0) (volume_sphere_E2_eq_zero 1)
    exact measure_union_null h1 (volume_sphere_E2_eq_zero 3)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  simp only [mem_compl_iff, mem_union, Metric.mem_sphere, dist_zero_right, not_or] at hx
  rcases hx with ⟨⟨hx0, hx1⟩, hx3⟩
  by_cases hlt3 : ‖x‖ < 3
  · exact triplePushforwardENNReal_one_eq_rhoFormula (norm_pos_iff.mpr (norm_ne_zero_iff.mp hx0))
      hlt3 hx1
  · push Not at hlt3
    have hgt3 : 3 < ‖x‖ := lt_of_le_of_ne hlt3 (Ne.symm hx3)
    rw [triplePushforwardENNReal_one_eq_zero_of_three_lt hgt3, rhoFormula_def]
    simp [not_lt.mpr hgt3.le]

/-- Three-fold pushforward identity for nonnegative radial test functions `φ ‖sumThree θ‖`
multiplied by a coordinatewise `2π`-periodic function `f`. -/
theorem lintegral_mul_rhoFormula_eq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    {f : (Fin 3 → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hper : ∀ θ (i : Fin 3), f (Function.update θ i (θ i + 2 * Real.pi)) = f θ) :
    ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi), φ ‖sumThree ![t₁, t₂, t₃]‖ * f ![t₁, t₂, t₃] =
      ∫⁻ x, φ ‖x‖ * triplePushforwardENNReal f x :=
  (lintegral_triplePushforwardENNReal_mul (hφ.comp continuous_norm.measurable) hf hper).symm

/-- Radial three-fold pushforward identity: integrating `φ ‖sumThree θ‖` over `(0, 2π)³` equals
integrating `φ ‖x‖ * ENNReal.ofReal (rhoFormula ‖x‖)` over `EuclideanSpace ℝ (Fin 2)`. -/
theorem lintegral_radial_rhoFormula_eq {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi), φ ‖sumThree ![t₁, t₂, t₃]‖ =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), φ ‖x‖ * ENNReal.ofReal (rhoFormula ‖x‖) := by
  have h1 := lintegral_mul_rhoFormula_eq (φ := φ) hφ (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    (fun _ _ ↦ rfl)
  simp only [mul_one] at h1
  rw [h1]
  refine lintegral_congr_ae ?_
  filter_upwards [triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hx
  rw [hx]

private lemma twoCircleJacobian_nonneg (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ twoCircleJacobian y :=
  mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two) (Real.sqrt_nonneg _)

/-- Pointwise `ℝ≥0∞` domination `‖triplePushforward f x‖ₑ ≤ triplePushforwardENNReal (‖f ·‖ₑ) x`. -/
theorem enorm_triplePushforward_le (f : (Fin 3 → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖triplePushforward f x‖ₑ ≤ triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x := by
  rw [triplePushforward_def, triplePushforwardENNReal_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_)
  by_cases hlt : ‖x - circlePoint t‖ < 2
  · simp only [hlt, ↓reduceIte]
    set y := x - circlePoint t
    have hj_nn : 0 ≤ (twoCircleJacobian y)⁻¹ := inv_nonneg.mpr (twoCircleJacobian_nonneg y)
    rw [eNorm_mul, ← ofReal_norm (((twoCircleJacobian y)⁻¹ : ℝ) : ℂ),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj_nn]
    exact mul_le_mul_of_nonneg_right (eNorm_add_le _ _) zero_le
  · simp [hlt]

/-- Pointwise norm bound on `triplePushforward f x` whenever the nonnegative pushforward
`triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x` is finite. -/
theorem norm_triplePushforward_le {f : (Fin 3 → ℝ) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hfin : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x ≠ ⊤) :
    ‖triplePushforward f x‖ ≤ (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hfin (enorm_triplePushforward_le f x)

/-- Cauchy–Schwarz pointwise squared bound for the three-fold pushforward operator:
`‖T f(x)‖ₑ² ≤ (T(|f|²))(x) · (T 1)(x)`. -/
theorem enorm_sq_triplePushforward_le {f : (Fin 3 → ℝ) → ℂ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖triplePushforward f x‖ₑ ^ 2 ≤
      triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
        triplePushforwardENNReal (fun _ ↦ 1) x := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
  have hsub : Measurable fun t : ℝ ↦ x - circlePoint t :=
    (continuous_const.sub continuous_circlePoint).measurable
  have hlt_meas : MeasurableSet {t : ℝ | ‖x - circlePoint t‖ < 2} :=
    measurableSet_lt hsub.norm measurable_const
  let w : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
    else 0
  let a : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      ‖f ![twoCircleAngleMinus (x - circlePoint t),
        twoCircleAnglePlus (x - circlePoint t), t]‖ₑ
    else 0
  let b : ℝ → ℝ≥0∞ := fun t ↦
    if ‖x - circlePoint t‖ < 2 then
      ‖f ![twoCircleAnglePlus (x - circlePoint t),
        twoCircleAngleMinus (x - circlePoint t), t]‖ₑ
    else 0
  have hw : Measurable w :=
    Measurable.ite hlt_meas
      (Measurable.ennreal_ofReal (measurable_twoCircleJacobian.comp hsub).inv) measurable_const
  have ha : Measurable a :=
    Measurable.ite hlt_meas
      (hf.eNorm.comp (measurable_vec3 (measurable_twoCircleAngleMinus.comp hsub)
        (measurable_twoCircleAnglePlus.comp hsub) measurable_id)) measurable_const
  have hb : Measurable b :=
    Measurable.ite hlt_meas
      (hf.eNorm.comp (measurable_vec3 (measurable_twoCircleAnglePlus.comp hsub)
        (measurable_twoCircleAngleMinus.comp hsub) measurable_id)) measurable_const
  have hcs : ∀ {u : ℝ → ℝ≥0∞}, Measurable u →
      (∫⁻ t, u t * w t ∂μ) ^ 2 ≤ (∫⁻ t, u t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ) := by
    intro u hu
    have hsplit : ∀ t : ℝ, u t * w t = (u t * w t ^ (1 / 2 : ℝ)) * w t ^ (1 / 2 : ℝ) := by
      intro t
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    simp_rw [hsplit]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hu.mul (hw.pow_const (1 / 2 : ℝ))).aemeasurable (hw.pow_const (1 / 2 : ℝ)).aemeasurable
    have hsq := pow_le_pow_left' hholder 2
    rw [mul_pow] at hsq
    simp_rw [← ENNReal.rpow_natCast _ 2] at hsq
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    have hl : ∀ t : ℝ, (u t * w t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = u t ^ 2 * w t := by
      intro t
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    have hr : ∀ t : ℝ, (w t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w t := by
      intro t
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    simp only [Pi.mul_apply, hl, hr] at hsq
    simpa only [ENNReal.rpow_natCast] using hsq
  have hsum_eq : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x =
      (∫⁻ t, a t * w t ∂μ) + (∫⁻ t, b t * w t ∂μ) := by
    rw [triplePushforwardENNReal_def,
      ← lintegral_add_left (f := fun t ↦ a t * w t) (ha.mul hw)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [a, b, w]; split_ifs <;> simp [add_mul]
  have hsq_sum_eq : triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x =
      (∫⁻ t, a t ^ 2 * w t ∂μ) + (∫⁻ t, b t ^ 2 * w t ∂μ) := by
    rw [triplePushforwardENNReal_def,
      ← lintegral_add_left (f := fun t ↦ a t ^ 2 * w t) ((ha.pow_const 2).mul hw)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [a, b, w]; split_ifs <;> simp [add_mul]
  have hone_eq : triplePushforwardENNReal (fun _ ↦ 1) x = 2 * ∫⁻ t, w t ∂μ := by
    rw [triplePushforwardENNReal_def, ← lintegral_const_mul 2 hw]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [w]; split_ifs <;> simp [one_add_one_eq_two]
  have hadd_sq : ∀ p q : ℝ≥0∞, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
    intro p q
    cases p with
    | top => simp
    | coe p =>
      cases q with
      | top => simp
      | coe q =>
        exact_mod_cast (by nlinarith [sq_nonneg ((p : ℝ) - q)] :
          ((p : ℝ) + q) ^ 2 ≤ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
  calc
    ‖triplePushforward f x‖ₑ ^ 2
        ≤ (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x) ^ 2 :=
          pow_le_pow_left' (enorm_triplePushforward_le f x) 2
    _ = ((∫⁻ t, a t * w t ∂μ) + (∫⁻ t, b t * w t ∂μ)) ^ 2 := by rw [hsum_eq]
    _ ≤ 2 * ((∫⁻ t, a t * w t ∂μ) ^ 2 + (∫⁻ t, b t * w t ∂μ) ^ 2) := hadd_sq _ _
    _ ≤ 2 * ((∫⁻ t, a t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ) +
          (∫⁻ t, b t ^ 2 * w t ∂μ) * (∫⁻ t, w t ∂μ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcs ha) (hcs hb)) zero_le
    _ = ((∫⁻ t, a t ^ 2 * w t ∂μ) + (∫⁻ t, b t ^ 2 * w t ∂μ)) * (2 * ∫⁻ t, w t ∂μ) := by
        rw [← add_mul]; ring
    _ = triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
          triplePushforwardENNReal (fun _ ↦ 1) x := by rw [hsq_sum_eq, hone_eq]

/-- Almost-everywhere identification, integrability, and integral conservation for the complex
three-fold pushforward `triplePushforward (fun θ ↦ (P θ : ℂ))` of a nonnegative periodic
measurable function `P` with finite iterated integral on `(0, 2π)³`. -/
theorem integrable_triplePushforward_of_nonneg {P : (Fin 3 → ℝ) → ℝ} (hP_meas : Measurable P)
    (hP_nn : ∀ θ, 0 ≤ P θ)
    (hP_per : ∀ θ i, P (Function.update θ i (θ i + 2 * Real.pi)) = P θ)
    (hP_fin : ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (P ![t₁, t₂, t₃]) < ⊤) :
    (∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      triplePushforward (fun θ ↦ (P θ : ℂ)) x =
        ((triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal (P θ)) x).toReal : ℂ)) ∧
      Integrable (triplePushforward fun θ ↦ (P θ : ℂ)) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), triplePushforward (fun θ ↦ (P θ : ℂ)) x =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi), (P ![t₁, t₂, t₃] : ℂ) := by
  let P_enn : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (P θ)
  have hP_enn_meas : Measurable P_enn := hP_meas.ennreal_ofReal
  have hpush_tot : ∫⁻ x : EuclideanSpace ℝ (Fin 2), triplePushforwardENNReal P_enn x < ⊤ := by
    have h1 := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
      hP_enn_meas (fun θ i ↦ by simp [P_enn, hP_per])
    simp only [one_mul] at h1
    rw [h1]; exact hP_fin
  have hae_fin : ∀ᵐ x : EuclideanSpace ℝ (Fin 2), triplePushforwardENNReal P_enn x < ⊤ :=
    ae_lt_top (measurable_triplePushforwardENNReal hP_enn_meas) hpush_tot.ne
  have hae_eq : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      triplePushforward (fun θ ↦ (P θ : ℂ)) x =
        ((triplePushforwardENNReal P_enn x).toReal : ℂ) := by
    filter_upwards [hae_fin] with x hx
    let g_r : ℝ → ℝ := fun t ↦
      if ‖x - circlePoint t‖ < 2 then
        let y := x - circlePoint t
        (P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
          P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) * (twoCircleJacobian y)⁻¹
      else 0
    have hg_meas : Measurable g_r := by
      have hy : Measurable fun t : ℝ ↦ x - circlePoint t :=
        (continuous_const.sub continuous_circlePoint).measurable
      refine Measurable.ite (measurableSet_lt hy.norm measurable_const) ?_ measurable_const
      exact ((hP_meas.comp (measurable_vec3 (measurable_twoCircleAngleMinus.comp hy)
        (measurable_twoCircleAnglePlus.comp hy) measurable_id)).add
        (hP_meas.comp (measurable_vec3 (measurable_twoCircleAnglePlus.comp hy)
          (measurable_twoCircleAngleMinus.comp hy) measurable_id))).mul
        (measurable_twoCircleJacobian.comp hy).inv
    have hg_nn : ∀ t, 0 ≤ g_r t := by
      intro t; dsimp only [g_r]; split_ifs
      · exact mul_nonneg (add_nonneg (hP_nn _) (hP_nn _))
          (inv_nonneg.mpr (twoCircleJacobian_nonneg _))
      · exact le_rfl
    have hg_enn : ∀ t, ENNReal.ofReal (g_r t) =
        if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (P_enn ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
            P_enn ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) *
            ENNReal.ofReal (twoCircleJacobian y)⁻¹
        else 0 := by
      intro t; dsimp only [g_r, P_enn]; split_ifs
      · rw [ENNReal.ofReal_mul (add_nonneg (hP_nn _) (hP_nn _)),
          ENNReal.ofReal_add (hP_nn _) (hP_nn _)]
      · simp
    have hg_int : IntegrableOn g_r (Ioo 0 (2 * Real.pi)) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hconv : ∫⁻ t in Ioo 0 (2 * Real.pi), ‖g_r t‖ₑ = triplePushforwardENNReal P_enn x := by
        rw [triplePushforwardENNReal_def]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn t), hg_enn]
      rw [hconv]; exact hx
    have hofReal_eq : triplePushforward (fun θ ↦ (P θ : ℂ)) x =
        ((∫ t in Ioo 0 (2 * Real.pi), g_r t : ℝ) : ℂ) := by
      rw [triplePushforward_def]
      have hcongr : (∫ t in Ioo 0 (2 * Real.pi),
          if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            ((P ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
              P ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] : ℂ) *
              ((twoCircleJacobian y)⁻¹ : ℝ))
          else 0) = ∫ t in Ioo 0 (2 * Real.pi), Complex.ofRealCLM (g_r t) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [g_r]; split_ifs <;> simp
      rw [hcongr, Complex.ofRealCLM.integral_comp_comm hg_int]; rfl
    rw [hofReal_eq]; congr 1
    have h2 := ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)
    have hconv : ∫⁻ t in Ioo 0 (2 * Real.pi), ENNReal.ofReal (g_r t) =
        triplePushforwardENNReal P_enn x := by
      rw [triplePushforwardENNReal_def]
      exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hg_enn t
    rw [hconv] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn) ENNReal.toReal_nonneg).mp
      (h2.trans (ENNReal.ofReal_toReal hx.ne).symm)
  have hreal_int : Integrable fun x : EuclideanSpace ℝ (Fin 2) ↦
      (triplePushforwardENNReal P_enn x).toReal := by
    refine ⟨(measurable_triplePushforwardENNReal hP_enn_meas).ennreal_toReal.aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hconv : ∫⁻ x, ‖(triplePushforwardENNReal P_enn x).toReal‖ₑ =
        ∫⁻ x, triplePushforwardENNReal P_enn x := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hx.ne]
    rw [hconv]; exact hpush_tot
  refine ⟨hae_eq, (hreal_int.ofReal).congr (hae_eq.mono fun x hx ↦ hx.symm), ?_⟩
  have hcongr_lhs : ∫ x : EuclideanSpace ℝ (Fin 2), triplePushforward (fun θ ↦ (P θ : ℂ)) x =
      Complex.ofRealCLM (∫ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforwardENNReal P_enn x).toReal) := by
    rw [integral_congr_ae hae_eq, ← Complex.ofRealCLM.integral_comp_comm hreal_int]; rfl
  rw [hcongr_lhs]
  have h3 := ofReal_integral_eq_lintegral_ofReal hreal_int
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  have hconv : ∫⁻ x, ENNReal.ofReal (triplePushforwardENNReal P_enn x).toReal =
      ∫⁻ x, triplePushforwardENNReal P_enn x := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_fin] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [hconv] at h3
  have hpush_eq := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    hP_enn_meas (fun θ i ↦ by simp [P_enn, hP_per])
  simp only [one_mul] at hpush_eq
  rw [hpush_eq] at h3
  let μI : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have hP_prod : Integrable (fun p : ℝ × ℝ × ℝ ↦ P ![p.1, p.2.1, p.2.2])
      (μI.prod (μI.prod μI)) := by
    refine ⟨(hP_meas.comp (measurable_vec3 measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ (by fun_prop)]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t₁ _ ↦ ?_) hP_fin
    rw [lintegral_prod _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioo fun t₂ _ ↦
      setLIntegral_mono' measurableSet_Ioo fun t₃ _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hP_nn _)]
  have hrhs_int : ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (P ![t₁, t₂, t₃]) =
      ENNReal.ofReal (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃]) := by
    have hP_prod_enn : ∫⁻ p, ENNReal.ofReal (P ![p.1, p.2.1, p.2.2]) ∂(μI.prod (μI.prod μI)) =
        ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (P ![t₁, t₂, t₃]) := by
      rw [lintegral_prod _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
      rw [lintegral_prod _ (by fun_prop)]
    have hP_prod_real : ∫ p, P ![p.1, p.2.1, p.2.2] ∂(μI.prod (μI.prod μI)) =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃] := by
      rw [integral_prod _ hP_prod]
      refine integral_congr_ae ?_
      filter_upwards [hP_prod.prod_right_ae] with t₁ ht₁
      exact integral_prod _ ht₁
    rw [← hP_prod_enn, ← hP_prod_real]
    exact (ofReal_integral_eq_lintegral_ofReal hP_prod (ae_of_all _ fun _ ↦ hP_nn _)).symm
  have hrhs_nn : 0 ≤ ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
      ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃] :=
    setIntegral_nonneg measurableSet_Ioo fun t₁ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun t₂ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun t₃ _ ↦ hP_nn _
  have hreal_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
      (triplePushforwardENNReal P_enn x).toReal) =
      ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃] :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) hrhs_nn).mp
      (h3.trans hrhs_int)
  rw [hreal_eq]
  have h1_int : Integrable (fun t₁ ↦ ∫ p23, P ![t₁, p23.1, p23.2] ∂(μI.prod μI)) μI :=
    hP_prod.integral_prod_left
  have h1_congr : (fun t₁ ↦ ∫ p23, P ![t₁, p23.1, p23.2] ∂(μI.prod μI)) =ᵐ[μI]
      fun t₁ ↦ ∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃] := by
    filter_upwards [hP_prod.prod_right_ae] with t₁ ht₁
    exact integral_prod _ ht₁
  have houter : Complex.ofRealCLM (∫ t₁ in Ioo 0 (2 * Real.pi),
      ∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃]) =
      ∫ t₁ in Ioo 0 (2 * Real.pi), Complex.ofRealCLM (∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃]) := by
    rw [← Complex.ofRealCLM.integral_comp_comm (h1_int.congr h1_congr)]
  rw [houter]
  refine integral_congr_ae ?_
  filter_upwards [hP_prod.prod_right_ae] with t₁ ht₁
  have h2_int : Integrable (fun t₂ ↦ ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃]) μI :=
    ht₁.integral_prod_left
  have hmid : Complex.ofRealCLM (∫ t₂ in Ioo 0 (2 * Real.pi),
      ∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃]) =
      ∫ t₂ in Ioo 0 (2 * Real.pi),
        Complex.ofRealCLM (∫ t₃ in Ioo 0 (2 * Real.pi), P ![t₁, t₂, t₃]) := by
    rw [← Complex.ofRealCLM.integral_comp_comm h2_int]
  rw [hmid]
  refine integral_congr_ae ?_
  filter_upwards [ht₁.prod_right_ae] with t₂ ht₂
  exact (Complex.ofRealCLM.integral_comp_comm ht₂).symm

end Papers.arxiv_2304_02345
