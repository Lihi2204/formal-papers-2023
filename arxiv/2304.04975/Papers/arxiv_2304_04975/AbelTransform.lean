module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v2), https://arxiv.org/abs/2304.04975v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.AbelBetaKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Abel Transform Pair, Beta-Kernel Bridge, and Weighted Moment Derivative

This module formalizes the Abel integral transform pair, its trigonometric representation,
its bridge to `MeasureTheory.abelBetaKernel`, its algebraic properties, and differentiation of the
weighted Abel moment from Section 3 of Alexei Rybkin, Efim Pelinovsky, and Noah Palmer,
*Inverse problem for the nonlinear long wave runup on a plane sloping beach*
(`arXiv:2304.04975v2`, Section 3).

Using the trigonometric substitution $s = x \sin \theta$ on $\theta \in [0, \pi / 2]$, the
endpoint singularity at $s = x$ is eliminated, yielding elementary proofs of linearity, scaling,
and differentiation under the integral sign for the weighted moment
$\int_0^x s f(s) / \sqrt{x^2 - s^2} \, ds$.

## Main declarations

- `Papers.arxiv_2304_04975.abelTransform`, `Papers.arxiv_2304_04975.abelTransform_def`: the
  forward Abel transform $(\mathcal{A} f)(x) = \int_0^x f(s) / \sqrt{x^2 - s^2} \, ds$.
- `Papers.arxiv_2304_04975.abelWeightedMoment`,
  `Papers.arxiv_2304_04975.abelWeightedMoment_def`: the first-moment Abel integral
  $\int_0^x s f(s) / \sqrt{x^2 - s^2} \, ds$.
- `Papers.arxiv_2304_04975.abelInvTransform`,
  `Papers.arxiv_2304_04975.abelInvTransform_def`: the inverse Abel operator
  $(\mathcal{A}^{-1} f)(x) = \frac{2}{\pi} \frac{d}{dx} \int_0^x s f(s) / \sqrt{x^2 - s^2} \, ds$.
- `Papers.arxiv_2304_04975.abelTransform_eq_integral_abelBetaKernel`,
  `Papers.arxiv_2304_04975.abelWeightedMoment_eq_integral_abelBetaKernel`: bridge identities
  expressing `abelTransform` and `abelWeightedMoment` via `MeasureTheory.abelBetaKernel`.
- `Papers.arxiv_2304_04975.abelTransform_eq_integral_sin`,
  `Papers.arxiv_2304_04975.abelWeightedMoment_eq_integral_sin`: trigonometric representations
  via $s = x \sin \theta$ on $[0, \pi / 2]$.
- `Papers.arxiv_2304_04975.abelTransform_zero`, `Papers.arxiv_2304_04975.abelTransform_add`,
  `Papers.arxiv_2304_04975.abelTransform_smul`, `Papers.arxiv_2304_04975.abelTransform_const`,
  `Papers.arxiv_2304_04975.abelTransform_id`, `Papers.arxiv_2304_04975.abelTransform_sq`,
  `Papers.arxiv_2304_04975.abelTransform_scale`: algebraic and elementary evaluations.
- `Papers.arxiv_2304_04975.hasDerivAt_abelWeightedMoment`,
  `Papers.arxiv_2304_04975.abelInvTransform_eq_of_contDiff`: derivative formula for the weighted
  Abel moment of a $C^1$ function on $[0, X]$.

## Source correspondence

- Source file: `RybkinetalAML2023.tex` (`arXiv:2304.04975v2`),
  Section 3 (*The shoreline equation*), unnumbered display equation defining the Abel transform
  pair $(\mathcal{A} f)(x)$ and $(\mathcal{A}^{-1} f)(x)$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2304_04975

section Definitions

/-- The forward Abel transform
$(\mathcal{A} f)(x) = \int_0^x \frac{f(s)}{\sqrt{x^2 - s^2}} \, ds$. -/
noncomputable def abelTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, f s / Real.sqrt (x ^ 2 - s ^ 2)

/-- Definitional unfolding of `abelTransform`. -/
theorem abelTransform_def (f : ℝ → ℝ) (x : ℝ) :
    abelTransform f x = ∫ s in (0 : ℝ)..x, f s / Real.sqrt (x ^ 2 - s ^ 2) :=
  rfl

/-- The weighted Abel moment
$\int_0^x \frac{s f(s)}{\sqrt{x^2 - s^2}} \, ds = (\mathcal{A}(s f))(x)$. -/
noncomputable def abelWeightedMoment (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, s * f s / Real.sqrt (x ^ 2 - s ^ 2)

/-- Definitional unfolding of `abelWeightedMoment`. -/
theorem abelWeightedMoment_def (f : ℝ → ℝ) (x : ℝ) :
    abelWeightedMoment f x = ∫ s in (0 : ℝ)..x, s * f s / Real.sqrt (x ^ 2 - s ^ 2) :=
  rfl

/-- The inverse Abel transform
$(\mathcal{A}^{-1} f)(x) = \frac{2}{\pi} \frac{d}{dx}
\int_0^x \frac{s f(s)}{\sqrt{x^2 - s^2}} \, ds$. -/
noncomputable def abelInvTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 / Real.pi) * deriv (abelWeightedMoment f) x

/-- Definitional unfolding of `abelInvTransform`. -/
theorem abelInvTransform_def (f : ℝ → ℝ) (x : ℝ) :
    abelInvTransform f x = (2 / Real.pi) * deriv (abelWeightedMoment f) x :=
  rfl

/-- The weighted Abel moment equals the forward Abel transform of $s \mapsto s f(s)$. -/
theorem abelWeightedMoment_eq_abelTransform (f : ℝ → ℝ) (x : ℝ) :
    abelWeightedMoment f x = abelTransform (fun s ↦ s * f s) x :=
  rfl

@[simp]
theorem abelTransform_at_zero (f : ℝ → ℝ) : abelTransform f 0 = 0 := by
  simp [abelTransform]

@[simp]
theorem abelWeightedMoment_at_zero (f : ℝ → ℝ) : abelWeightedMoment f 0 = 0 := by
  simp [abelWeightedMoment]

/-- For $x > 0$, the forward Abel transform equals the integral against the canonical
`MeasureTheory.abelBetaKernel` kernel. -/
theorem abelTransform_eq_integral_abelBetaKernel {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    abelTransform f x = ∫ s in (0 : ℝ)..x, f s * MeasureTheory.abelBetaKernel x s := by
  rw [abelTransform]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hx.le] at hs
  have hnonneg : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [MeasureTheory.abelBetaKernel_apply, div_eq_mul_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_neg hnonneg]

/-- For $x > 0$, the weighted Abel moment equals the first-moment integral against the canonical
`MeasureTheory.abelBetaKernel` kernel. -/
theorem abelWeightedMoment_eq_integral_abelBetaKernel {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    abelWeightedMoment f x = ∫ s in (0 : ℝ)..x, s * f s * MeasureTheory.abelBetaKernel x s := by
  rw [abelWeightedMoment_eq_abelTransform]
  exact abelTransform_eq_integral_abelBetaKernel hx

end Definitions

section TrigonometricRepresentation

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma sin_nonneg_Icc {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩

private lemma mul_sin_mem_Icc {x X θ : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) : x * Real.sin θ ∈ Icc 0 X :=
  ⟨mul_nonneg hx0 (sin_nonneg_Icc hθ), by nlinarith [Real.sin_le_one θ]⟩

private lemma mapsTo_mul_sin_uIcc {x X : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) :
    MapsTo (fun θ ↦ x * Real.sin θ) (uIcc 0 (Real.pi / 2)) (Icc 0 X) := by
  rw [uIcc_of_le (by positivity)]
  exact fun _ hθ ↦ mul_sin_mem_Icc hx0 hxX hθ

private lemma mapsTo_mul_sin_uIoc {x X : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) :
    MapsTo (fun θ ↦ x * Real.sin θ) (uIoc 0 (Real.pi / 2)) (Icc 0 X) :=
  (mapsTo_mul_sin_uIcc hx0 hxX).mono_left uIoc_subset_uIcc

private lemma image_mul_sin_Ioo {x : ℝ} (hx : 0 < x) :
    (fun θ ↦ x * Real.sin θ) '' Ioo 0 (Real.pi / 2) = Ioo 0 x := by
  ext y
  simp only [mem_image, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨mul_pos hx (sin_pos_Ioo hθ), ?_⟩
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (x := θ) (y := Real.pi / 2) (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
    rw [Real.sin_pi_div_two] at hlt
    nlinarith
  · rintro ⟨hy0, hyx⟩
    refine ⟨Real.arcsin (y / x), ⟨Real.arcsin_pos.mpr (div_pos hy0 hx),
      Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hx).mpr hyx)⟩, ?_⟩
    rw [Real.sin_arcsin (by linarith [div_pos hy0 hx]) (by linarith [(div_lt_one hx).mpr hyx]),
      mul_div_cancel₀ _ hx.ne']

private lemma injOn_mul_sin_Ioo {x : ℝ} (hx : 0 < x) :
    InjOn (fun θ ↦ x * Real.sin θ) (Ioo 0 (Real.pi / 2)) :=
  fun _ ha _ hb hab ↦ Real.strictMonoOn_sin.injOn
    ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
    ⟨by linarith [hb.1, Real.pi_pos], hb.2.le⟩
    (mul_left_cancel₀ hx.ne' hab)

private lemma sqrt_sub_mul_sin_sq {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Real.sqrt (x ^ 2 - (x * Real.sin θ) ^ 2) = x * Real.cos θ := by
  have hid : x ^ 2 - (x * Real.sin θ) ^ 2 = (x * Real.cos θ) ^ 2 := by
    calc x ^ 2 - (x * Real.sin θ) ^ 2 = x ^ 2 * (1 - Real.sin θ ^ 2) := by ring
      _ = x ^ 2 * Real.cos θ ^ 2 := by rw [Real.cos_sq']
      _ = (x * Real.cos θ) ^ 2 := by ring
  rw [hid, Real.sqrt_sq (mul_pos hx (cos_pos_Ioo hθ)).le]

/-- For $x > 0$, the trigonometric substitution $s = x \sin \theta$ converts the forward Abel
transform into the nonsingular integral $\int_0^{\pi / 2} f(x \sin \theta) \, d\theta$. -/
theorem abelTransform_eq_integral_sin {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    abelTransform f x = ∫ θ in (0 : ℝ)..(Real.pi / 2), f (x * Real.sin θ) := by
  rw [abelTransform, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    ← image_mul_sin_Ioo hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul x).hasDerivWithinAt)
      (injOn_mul_sin_Ioo hx)]
  have hcongr : EqOn
      (fun θ ↦
        |x * Real.cos θ| • (f (x * Real.sin θ) / Real.sqrt (x ^ 2 - (x * Real.sin θ) ^ 2)))
      (fun θ ↦ f (x * Real.sin θ)) (Ioo 0 (Real.pi / 2)) := by
    intro θ hθ
    dsimp only
    have hcos : 0 < x * Real.cos θ := mul_pos hx (cos_pos_Ioo hθ)
    rw [smul_eq_mul, abs_of_pos hcos, sqrt_sub_mul_sin_sq hx hθ, mul_div_cancel₀ _ hcos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity)]

/-- For $x \ge 0$, the weighted Abel moment satisfies
$\int_0^x \frac{s f(s)}{\sqrt{x^2 - s^2}} \, ds
= x \int_0^{\pi / 2} \sin \theta \, f(x \sin \theta) \, d\theta$. -/
theorem abelWeightedMoment_eq_integral_sin {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    abelWeightedMoment f x =
      x * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * f (x * Real.sin θ) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rw [abelWeightedMoment_eq_abelTransform, abelTransform_eq_integral_sin hxpos,
      ← intervalIntegral.integral_const_mul]
    congr 1 with θ
    ring

end TrigonometricRepresentation

section AlgebraicProperties

@[simp]
theorem abelTransform_zero (x : ℝ) : abelTransform 0 x = 0 := by
  simp [abelTransform]

/-- Scalar homogeneity of the Abel transform: $\mathcal{A}(c \cdot f) = c \, \mathcal{A} f$. -/
theorem abelTransform_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    abelTransform (c • f) x = c * abelTransform f x := by
  simp only [abelTransform, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    intervalIntegral.integral_const_mul]

/-- Additivity of the Abel transform on $[0, x]$ for continuous functions. -/
theorem abelTransform_add {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ContinuousOn f (Icc 0 x)) (hg : ContinuousOn g (Icc 0 x)) :
    abelTransform (f + g) x = abelTransform f x + abelTransform g x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · have hmap := mapsTo_mul_sin_uIcc hxpos.le le_rfl
    rw [abelTransform_eq_integral_sin hxpos, abelTransform_eq_integral_sin hxpos,
      abelTransform_eq_integral_sin hxpos]
    simp only [Pi.add_apply]
    exact intervalIntegral.integral_add
      (hf.comp (continuous_const.mul Real.continuous_sin).continuousOn hmap).intervalIntegrable
      (hg.comp (continuous_const.mul Real.continuous_sin).continuousOn hmap).intervalIntegrable

/-- The Abel transform of a constant function $c$ at $x > 0$ equals $c \pi / 2$. -/
theorem abelTransform_const {c x : ℝ} (hx : 0 < x) :
    abelTransform (fun _ ↦ c) x = c * (Real.pi / 2) := by
  rw [abelTransform_eq_integral_sin hx, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm]

/-- The Abel transform of the identity function at $x \ge 0$ equals $x$. -/
theorem abelTransform_id {x : ℝ} (hx : 0 ≤ x) : abelTransform id x = x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ -Real.cos θ) (f' := fun θ ↦ Real.sin θ)
        (fun θ _ ↦ by convert (Real.hasDerivAt_cos θ).neg using 1; ring)
        (Real.continuous_sin.intervalIntegrable 0 (Real.pi / 2))
      simpa using h
    rw [abelTransform_eq_integral_sin hxpos]
    simp [intervalIntegral.integral_const_mul, hsin]

/-- The Abel transform of $s \mapsto s^2$ at $x \ge 0$ equals $\frac{\pi}{4} x^2$. -/
theorem abelTransform_sq {x : ℝ} (hx : 0 ≤ x) :
    abelTransform (fun s ↦ s ^ 2) x = (Real.pi / 4) * x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rw [abelTransform_eq_integral_sin hxpos]
    have hsq : ∀ θ : ℝ, (x * Real.sin θ) ^ 2 = x ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by ring
    simp_rw [hsq, intervalIntegral.integral_const_mul]
    have hcos_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 := by
      simpa [Real.sin_pi_div_two_sub] using intervalIntegral.integral_comp_sub_left
        (fun θ ↦ Real.sin θ ^ 2) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    have hsum : (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 + Real.cos θ ^ 2)) =
        Real.pi / 2 := by
      simp [Real.sin_sq_add_cos_sq]
    rw [intervalIntegral.integral_add (f := fun θ ↦ Real.sin θ ^ 2) (g := fun θ ↦ Real.cos θ ^ 2)
      ((Real.continuous_sin.pow 2).intervalIntegrable 0 (Real.pi / 2))
      ((Real.continuous_cos.pow 2).intervalIntegrable 0 (Real.pi / 2))] at hsum
    have hpi : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by linarith
    rw [hpi]
    ring

/-- Positive dilation covariance: $\mathcal{A}(f(c\,\cdot))(x) = (\mathcal{A} f)(c x)$ for $c > 0$
and $x \ge 0$. -/
theorem abelTransform_scale {f : ℝ → ℝ} {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    abelTransform (fun s ↦ f (c * s)) x = abelTransform f (c * x) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rw [abelTransform_eq_integral_sin hxpos, abelTransform_eq_integral_sin (mul_pos hc hxpos)]
    congr 1 with θ
    ring_nf

end AlgebraicProperties

section DerivativeOfMoment

private lemma hasDerivAt_integral_sin_mul {f : ℝ → ℝ} {x X : ℝ} (hx0 : 0 < x) (hxX : x < X)
    (hf : ContDiffOn ℝ 1 f (Icc 0 X)) :
    HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * f (t * Real.sin θ))
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ 2 * derivWithin f (Icc 0 X) (x * Real.sin θ)) x := by
  have hX : 0 < X := hx0.trans hxX
  set g : ℝ → ℝ := derivWithin f (Icc 0 X)
  have hg_cont : ContinuousOn g (Icc 0 X) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hX) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hX.le⟩)
  set ε : ℝ := min (x / 2) ((X - x) / 2)
  have hε : 0 < ε := lt_min (half_pos hx0) (half_pos (sub_pos.mpr hxX))
  have h_ball : Metric.ball x ε ⊆ Ioo 0 X := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have h1 : ε ≤ x / 2 := min_le_left _ _
    have h2 : ε ≤ (X - x) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have h_meas : ∀ᶠ t in nhds x, AEStronglyMeasurable (fun θ ↦ Real.sin θ * f (t * Real.sin θ))
      (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hε) fun t ht ↦ ?_
    obtain ⟨ht0, htX⟩ := h_ball ht
    exact (Real.continuous_sin.continuousOn.mul (hf.continuousOn.comp
      (continuous_const.mul Real.continuous_sin).continuousOn
      (mapsTo_mul_sin_uIoc ht0.le htX.le))).aestronglyMeasurable measurableSet_uIoc
  have h_int : Integrable (fun θ ↦ Real.sin θ * f (x * Real.sin θ))
      (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    rw [uIoc_of_le (by positivity)]
    exact (Real.continuous_sin.continuousOn.mul (hf.continuousOn.comp
      (continuous_const.mul Real.continuous_sin).continuousOn
      (mapsTo_mul_sin_uIcc hx0.le hxX.le))).intervalIntegrable.1
  have h_f'_meas : AEStronglyMeasurable (fun θ ↦ Real.sin θ ^ 2 * g (x * Real.sin θ))
      (volume.restrict (uIoc 0 (Real.pi / 2))) :=
    ((Real.continuous_sin.pow 2).continuousOn.mul (hg_cont.comp
      (continuous_const.mul Real.continuous_sin).continuousOn
      (mapsTo_mul_sin_uIoc hx0.le hxX.le))).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ θ ∂volume.restrict (uIoc 0 (Real.pi / 2)),
      ∀ t ∈ Metric.ball x ε, ‖Real.sin θ ^ 2 * g (t * Real.sin θ)‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity)]
    refine Filter.Eventually.of_forall fun θ hθ t ht ↦ ?_
    obtain ⟨ht0, htX⟩ := h_ball ht
    rw [norm_mul, Real.norm_eq_abs, abs_pow, sq_abs]
    have hsin_le : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one θ, Real.neg_one_le_sin θ]
    calc Real.sin θ ^ 2 * ‖g (t * Real.sin θ)‖
        ≤ 1 * M := mul_le_mul hsin_le
          (hM _ (mul_sin_mem_Icc ht0.le htX.le (Ioc_subset_Icc_self hθ)))
          (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have h_diff : ∀ᵐ θ ∂volume.restrict (uIoc 0 (Real.pi / 2)),
      ∀ t ∈ Metric.ball x ε, HasDerivAt (fun u ↦ Real.sin θ * f (u * Real.sin θ))
        (Real.sin θ ^ 2 * g (t * Real.sin θ)) t := by
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity)]
    refine Filter.Eventually.of_forall fun θ hθ t ht ↦ ?_
    obtain ⟨ht0, htX⟩ := h_ball ht
    have hmem : t * Real.sin θ ∈ Ioo 0 X :=
      ⟨mul_pos ht0 (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans_lt (by linarith [Real.pi_pos])⟩),
        by nlinarith [Real.sin_le_one θ]⟩
    have hf_deriv : HasDerivAt f (g (t * Real.sin θ)) (t * Real.sin θ) := by
      have hd := (hf.differentiableOn one_ne_zero _ (Ioo_subset_Icc_self hmem)).differentiableAt
        (Icc_mem_nhds hmem.1 hmem.2)
      have hdw : g (t * Real.sin θ) = deriv f (t * Real.sin θ) :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)
      rw [hdw]
      exact hd.hasDerivAt
    have h_comp := (hf_deriv.comp t ((hasDerivAt_id t).mul_const (Real.sin θ))).const_mul
      (Real.sin θ)
    dsimp only [Function.comp, id] at h_comp
    convert h_comp using 1
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x hε) h_meas h_int h_f'_meas h_bound
    (intervalIntegrable_const (c := M)).1 h_diff).2
  simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hmain

/-- Derivative of the weighted Abel moment for a $C^1$ function $f$ on $[0, X]$ at
$x \in (0, X)$:
$$\frac{d}{dx} \int_0^x \frac{s f(s)}{\sqrt{x^2 - s^2}} \, ds = f(0) + x \, (\mathcal{A} f')(x).$$
-/
theorem hasDerivAt_abelWeightedMoment {f : ℝ → ℝ} {x X : ℝ} (hx0 : 0 < x) (hxX : x < X)
    (hf : ContDiffOn ℝ 1 f (Icc 0 X)) :
    HasDerivAt (abelWeightedMoment f) (f 0 + x * abelTransform (deriv f) x) x := by
  have hX : 0 < X := hx0.trans hxX
  set g : ℝ → ℝ := derivWithin f (Icc 0 X)
  have hg_cont : ContinuousOn g (Icc 0 X) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hX) le_rfl
  set I : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * f (t * Real.sin θ)
  have hprod : HasDerivAt (fun t ↦ t * I t)
      (1 * I x + x * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * g (x * Real.sin θ)) x :=
    (hasDerivAt_id x).mul (hasDerivAt_integral_sin_mul hx0 hxX hf)
  have hev : abelWeightedMoment f =ᶠ[nhds x] fun t ↦ t * I t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun _ ht ↦
      abelWeightedMoment_eq_integral_sin (le_of_lt ht)
  have h_ibp :
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * (x * Real.cos θ * g (x * Real.sin θ)) =
        -f 0 + I x := by
    have hv : ∀ θ ∈ uIcc 0 (Real.pi / 2),
        HasDerivWithinAt (fun θ ↦ f (x * Real.sin θ))
          (x * Real.cos θ * g (x * Real.sin θ)) (uIcc 0 (Real.pi / 2)) θ := by
      intro θ hθ
      rw [uIcc_of_le (by positivity)] at hθ ⊢
      have hfw : HasDerivWithinAt f (g (x * Real.sin θ)) (Icc 0 X) (x * Real.sin θ) :=
        (hf.differentiableOn one_ne_zero _ (mul_sin_mem_Icc hx0.le hxX.le hθ)).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun θ ↦ f (x * Real.sin θ))
          (g (x * Real.sin θ) * (x * Real.cos θ)) (Icc 0 (Real.pi / 2)) θ :=
        hfw.comp θ (((Real.hasDerivAt_sin θ).const_mul x).hasDerivWithinAt)
          (fun _ hφ ↦ mul_sin_mem_Icc hx0.le hxX.le hφ)
      convert hcomp using 1
      ring
    have hv' : IntervalIntegrable (fun θ ↦ x * Real.cos θ * g (x * Real.sin θ))
        volume 0 (Real.pi / 2) :=
      ((continuous_const.mul Real.continuous_cos).continuousOn.mul (hg_cont.comp
        (continuous_const.mul Real.continuous_sin).continuousOn
        (mapsTo_mul_sin_uIcc hx0.le hxX.le))).intervalIntegrable
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) hv
      (Real.continuous_sin.neg.intervalIntegrable _ _) hv'
    simp only [Real.cos_pi_div_two, zero_mul, Real.cos_zero, one_mul, Real.sin_zero, mul_zero,
      zero_sub, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hparts
    exact hparts
  have h_abel_g : abelTransform (deriv f) x =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g (x * Real.sin θ) := by
    rw [abelTransform_eq_integral_sin hx0, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hmem : x * Real.sin θ ∈ Ioo 0 X :=
      ⟨mul_pos hx0 (sin_pos_Ioo hθ), by nlinarith [Real.sin_le_one θ]⟩
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)).symm
  have h_split :
      x * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * g (x * Real.sin θ) =
        x * (∫ θ in (0 : ℝ)..(Real.pi / 2), g (x * Real.sin θ)) -
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * (x * Real.cos θ * g (x * Real.sin θ)) := by
    have hmap := mapsTo_mul_sin_uIcc hx0.le hxX.le
    have hg_int : IntervalIntegrable (fun θ ↦ g (x * Real.sin θ)) volume 0 (Real.pi / 2) :=
      (hg_cont.comp (continuous_const.mul Real.continuous_sin).continuousOn hmap).intervalIntegrable
    have hcos_int : IntervalIntegrable
        (fun θ ↦ Real.cos θ * (x * Real.cos θ * g (x * Real.sin θ))) volume 0 (Real.pi / 2) :=
      (Real.continuous_cos.continuousOn.mul
        ((continuous_const.mul Real.continuous_cos).continuousOn.mul
          (hg_cont.comp (continuous_const.mul Real.continuous_sin).continuousOn
            hmap))).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hg_int.const_mul x) hcos_int]
    congr 1 with θ
    have hsc := Real.sin_sq_add_cos_sq θ
    calc x * (Real.sin θ ^ 2 * g (x * Real.sin θ))
        = x * ((1 - Real.cos θ ^ 2) * g (x * Real.sin θ)) := by
          rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith]
      _ = x * g (x * Real.sin θ) -
            Real.cos θ * (x * Real.cos θ * g (x * Real.sin θ)) := by ring
  convert hprod.congr_of_eventuallyEq hev using 1
  calc f 0 + x * abelTransform (deriv f) x
      = I x + (x * abelTransform (deriv f) x - (-f 0 + I x)) := by ring
    _ = I x + (x * (∫ θ in (0 : ℝ)..(Real.pi / 2), g (x * Real.sin θ)) -
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.cos θ * (x * Real.cos θ * g (x * Real.sin θ))) := by rw [h_abel_g, h_ibp]
    _ = 1 * I x + x * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * g (x * Real.sin θ) := by
        rw [one_mul, h_split]

/-- Explicit formula for the inverse Abel transform of a $C^1$ function $f$ on $[0, X]$ at
$x \in (0, X)$:
$$(\mathcal{A}^{-1} f)(x) = \frac{2}{\pi} \left( f(0) + x \, (\mathcal{A} f')(x) \right).$$ -/
theorem abelInvTransform_eq_of_contDiff {f : ℝ → ℝ} {x X : ℝ} (hx0 : 0 < x) (hxX : x < X)
    (hf : ContDiffOn ℝ 1 f (Icc 0 X)) :
    abelInvTransform f x = (2 / Real.pi) * (f 0 + x * abelTransform (deriv f) x) := by
  rw [abelInvTransform, (hasDerivAt_abelWeightedMoment hx0 hxX hf).deriv]

end DerivativeOfMoment

end Papers.arxiv_2304_04975
