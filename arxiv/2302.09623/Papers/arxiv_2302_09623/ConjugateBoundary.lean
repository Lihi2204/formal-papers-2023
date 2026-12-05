module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Miodrag Mateljević,
   "Estimates of partial derivatives for harmonic functions on the unit disc", arXiv:2302.09623,
   https://arxiv.org/abs/2302.09623v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09623.PoissonFatou
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.RadialUniqueness
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Privalov's Radial Limit Theorem and Mashreghi's Theorem A

This module establishes the radial boundary behavior of conjugate Poisson integrals, the circular
Hilbert transform, and Mashreghi's Theorem A from Section 1.1 of Adel Khalfallah and Miodrag
Mateljević, *Estimates of partial derivatives for harmonic functions on the unit disc*
(`arXiv:2302.09623v1`):

* Privalov's radial limit theorem $\lim_{r \to 1^-} \tilde{P}[\phi](r w) = H(\phi)(w)$ a.e. on
  $\mathbb{T}$ (`main.tex:427-433`), a.e. convergence of the principal-value truncations
  $H_\varepsilon(\phi)(w) \to H(\phi)(w)$ as $\varepsilon \to 0^+$, and strong measurability of
  $H(\phi)$.
* **Theorem A** (`main.tex:439-442`, citing Mashreghi): if $\phi \in L^1(\mathbb{T})$ and
  $H(\phi) \in L^1(\mathbb{T})$, then $P[H(\phi)](z) = \tilde{P}[\phi](z)$ for all
  $z \in \mathbb{D}$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instProbUnitCircleCB :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-! ### Linearity and congruence helpers on $\mathbb{D}$ -/

/-- Solution of the complex Dirichlet problem on $\overline{\mathbb{D}}$: if $f$ is harmonic on
$\mathbb{D}$ and continuous on $\overline{\mathbb{D}}$, then $f(z) = P[f](z)$ for all
$z \in \overline{\mathbb{D}}$. -/
theorem eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hc : ContinuousOn f (closedBall (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    f z = Complex.complexPoissonIntegral f z :=
  Complex.eqOn_closedBall_of_harmonicOnNhd_of_continuousOn hf hc
    (Complex.harmonicOnNhd_complexPoissonIntegral (hc.mono sphere_subset_closedBall))
    (Complex.continuousOn_complexPoissonIntegral (hc.mono sphere_subset_closedBall))
    (fun _ hζ ↦ (Complex.complexPoissonIntegral_eq_self_of_mem_sphere hζ).symm) hz

private lemma integrable_unitPoissonKernel_mul {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ : ℂ ↦ (unitPoissonKernel (z * conj ζ) : ℂ) * φ ζ)
      Complex.unitCircleMeasure := by
  rw [integrable_unitCircleMeasure_iff_unitAddCircle]
  have hc := continuous_poissonKernel_toUnitCircle hz
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ
  refine (hg.norm.const_mul MK).mono'
    (((Complex.continuous_ofReal.comp hc).congr fun s ↦ by
        simp only [Function.comp_apply, unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)])
          |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ?_)
  rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s), norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _)

private lemma integrable_conjPoissonKernel_mul {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ : ℂ ↦ (conjPoissonKernel (z * conj ζ) : ℂ) * φ ζ)
      Complex.unitCircleMeasure := by
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hK_cont : ContinuousOn (fun ζ : ℂ ↦ (conjPoissonKernel (z * conj ζ) : ℂ))
      Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    simp_rw [conjPoissonKernel_def]
    refine Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn ?_)
    refine (continuousOn_const.add (continuousOn_const.mul hconj_cont.continuousOn)).div
      (continuousOn_const.sub (continuousOn_const.mul hconj_cont.continuousOn)) ?_
    intro ζ hζ h0
    have h1 : ‖z * conj ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hζ, mul_one] at h1
    exact (mem_ball_zero_iff.mp hz).ne h1
  obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  refine (hφ.norm.const_mul MK).mono'
    ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      (hK_cont.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with ζ hζ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hMK ζ hζ) (norm_nonneg _)

private lemma integrable_cauchyKernel_mul {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ : ℂ ↦ (1 - z * conj ζ)⁻¹ * φ ζ) Complex.unitCircleMeasure := by
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hK_cont : ContinuousOn (fun ζ : ℂ ↦ (1 - z * conj ζ)⁻¹) Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    refine (continuousOn_const.sub (continuousOn_const.mul hconj_cont.continuousOn)).inv₀ ?_
    intro ζ hζ h0
    dsimp only [Pi.sub_apply, Pi.mul_apply] at h0
    have h1 : ‖z * conj ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hζ, mul_one] at h1
    exact (mem_ball_zero_iff.mp hz).ne h1
  obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  refine (hφ.norm.const_mul MK).mono'
    ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      (hK_cont.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with ζ hζ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hMK ζ hζ) (norm_nonneg _)

theorem complexPoissonIntegral_add {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Integrable φ₁ Complex.unitCircleMeasure)
    (hφ₂ : Integrable φ₂ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral (fun w ↦ φ₁ w + φ₂ w) z =
      Complex.complexPoissonIntegral φ₁ z + Complex.complexPoissonIntegral φ₂ z := by
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure (hφ₁.fun_add hφ₂) hz,
    complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₁ hz,
    complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₂ hz,
    ← integral_add (integrable_unitPoissonKernel_mul hφ₁ hz)
      (integrable_unitPoissonKernel_mul hφ₂ hz)]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  ring

theorem complexPoissonIntegral_const_mul (c : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral (fun w ↦ c * φ w) z =
      c * Complex.complexPoissonIntegral φ z := by
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure (hφ.const_mul c) hz,
    complexPoissonIntegral_eq_integral_unitCircleMeasure hφ hz, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  ring

theorem complexPoissonIntegral_congr_ae {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Integrable φ₁ Complex.unitCircleMeasure)
    (hae : φ₁ =ᵐ[Complex.unitCircleMeasure] φ₂) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral φ₁ z = Complex.complexPoissonIntegral φ₂ z := by
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ₁ hz,
    complexPoissonIntegral_eq_integral_unitCircleMeasure (hφ₁.congr hae) hz]
  exact integral_congr_ae (hae.mono fun ζ hζ ↦ by dsimp only; rw [hζ])

theorem conjPoissonIntegral_add {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Integrable φ₁ Complex.unitCircleMeasure)
    (hφ₂ : Integrable φ₂ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjPoissonIntegral (fun w ↦ φ₁ w + φ₂ w) z =
      conjPoissonIntegral φ₁ z + conjPoissonIntegral φ₂ z := by
  rw [conjPoissonIntegral_def, conjPoissonIntegral_def, conjPoissonIntegral_def,
    ← integral_add (integrable_conjPoissonKernel_mul hφ₁ hz)
      (integrable_conjPoissonKernel_mul hφ₂ hz)]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  ring

theorem conjPoissonIntegral_const_mul (c : ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    conjPoissonIntegral (fun w ↦ c * φ w) z = c * conjPoissonIntegral φ z := by
  rw [conjPoissonIntegral_def, conjPoissonIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  ring

theorem conjPoissonIntegral_sub {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Integrable φ₁ Complex.unitCircleMeasure)
    (hφ₂ : Integrable φ₂ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjPoissonIntegral (fun w ↦ φ₁ w - φ₂ w) z =
      conjPoissonIntegral φ₁ z - conjPoissonIntegral φ₂ z := by
  rw [conjPoissonIntegral_def, conjPoissonIntegral_def, conjPoissonIntegral_def,
    ← integral_sub (integrable_conjPoissonKernel_mul hφ₁ hz)
      (integrable_conjPoissonKernel_mul hφ₂ hz)]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  ring

theorem boundaryRieszProj_sub {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Integrable φ₁ Complex.unitCircleMeasure)
    (hφ₂ : Integrable φ₂ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    boundaryRieszProj (fun w ↦ φ₁ w - φ₂ w) z =
      boundaryRieszProj φ₁ z - boundaryRieszProj φ₂ z := by
  rw [boundaryRieszProj_def, boundaryRieszProj_def, boundaryRieszProj_def,
    ← integral_sub (integrable_cauchyKernel_mul hφ₁ hz) (integrable_cauchyKernel_mul hφ₂ hz)]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  ring

/-! ### Privalov's radial limit theorem (`main.tex:427-433`) -/

/-- The conjugate Poisson integral of any constant function vanishes on $\mathbb{D}$. -/
@[simp]
theorem conjPoissonIntegral_const (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjPoissonIntegral (fun _ ↦ c) z = 0 := by
  have hC : boundaryRieszProj (fun _ ↦ c) z = c := by
    rw [boundaryRieszProj_eq_circleIntegral]
    have hc : (∮ w in C(0, 1), c / (w - z)) = c * ∮ w in C(0, 1), (w - z)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      exact circleIntegral.integral_const_mul (c := 0) (R := 1) c (fun w ↦ (w - z)⁻¹)
    rw [hc, circleIntegral.integral_sub_inv_of_mem_ball hz]
    field_simp [Real.two_pi_pos.ne', Complex.I_ne_zero]
  have hrel := complexPoissonIntegral_add_I_mul_conjPoissonIntegral (integrable_const c) hz
  rw [Complex.complexPoissonIntegral_const c hz,
    Complex.complexPoissonIntegral_const c (mem_ball_self zero_lt_one), hC] at hrel
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hrel)

/-- Rotation-reflection formula rewriting an integral against `Complex.unitCircleMeasure` as an
integral over `Ioo (-Real.pi) Real.pi` centered at `w ∈ sphere 0 1`. -/
private lemma integral_unitCircleMeasure_eq_Ioo_rot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (G : ℂ → E) :
    ∫ ζ, G ζ ∂Complex.unitCircleMeasure =
      (2 * Real.pi)⁻¹ • ∫ u in Ioo (-Real.pi) Real.pi,
        G (w * Complex.exp (-Complex.I * (u : ℂ))) := by
  let u_circle : Circle := ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
  set θ₀ : ℝ := Complex.arg w
  have hw_eq : w = Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    have hu := congrArg Subtype.val (Circle.exp_arg u_circle)
    simpa [u_circle, θ₀, Circle.coe_exp, mul_comm] using hu.symm
  have hper : Function.Periodic (fun v : ℝ ↦ G (Complex.unitCircleParam v)) (2 * Real.pi) := by
    intro v
    dsimp only
    rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def]
    congr 1
    rw [show Complex.I * ((v + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (v : ℂ) + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [Complex.integral_unitCircleMeasure_eq]
  congr 1
  have hshift := hper.intervalIntegral_add_eq (θ₀ - Real.pi) 0
  rw [show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring, zero_add] at hshift
  rw [← hshift]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ ↦ G (Complex.unitCircleParam v)) θ₀ (a := -Real.pi) (b := Real.pi)
  rw [sub_neg_eq_add] at hsub
  rw [← hsub, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [hw_eq, Complex.unitCircleParam_def, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma integrableOn_Ioc_rot {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    IntegrableOn (fun u : ℝ ↦ φ (w * Complex.exp (-Complex.I * (u : ℂ))))
      (Ioc (-Real.pi) Real.pi) volume := by
  let u_c : Circle := ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
  set θ₀ : ℝ := Complex.arg w
  have hw_arg : w = Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    simpa [u_c, θ₀, Circle.coe_exp, mul_comm] using
      (congrArg Subtype.val (Circle.exp_arg u_c)).symm
  have hper : Function.Periodic (fun v : ℝ ↦ φ (Complex.unitCircleParam v)) (2 * Real.pi) := by
    intro v
    dsimp only
    rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def]
    congr 1
    rw [show Complex.I * ((v + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (v : ℂ) + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hint0 : IntervalIntegrable (fun v : ℝ ↦ φ (Complex.unitCircleParam v))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      (Complex.integrable_unitCircleMeasure_iff.mp hφ)
  have hint_shift := (hper.intervalIntegrable₀ Real.two_pi_pos.ne' hint0
    (θ₀ + Real.pi) (θ₀ - Real.pi)).comp_sub_left θ₀
  rw [show θ₀ - (θ₀ + Real.pi) = -Real.pi by ring,
    show θ₀ - (θ₀ - Real.pi) = Real.pi by ring] at hint_shift
  have hsub_int : IntegrableOn (fun u : ℝ ↦ φ (Complex.unitCircleParam (θ₀ - u)))
      (Ioc (-Real.pi) Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hint_shift
  refine hsub_int.congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [hw_arg, Complex.unitCircleParam_def, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma abs_conjPoissonKernel_le_pi_mul_unitPoissonKernel {r u : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hu : |u| ≤ 1 - r) :
    |conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ)))| ≤
      Real.pi * unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hden_eq : ‖1 - z‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos u := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = r * Real.cos u := by simp [z, mul_comm Complex.I]
    have him : z.im = r * Real.sin u := by simp [z, mul_comm Complex.I]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq u]
  have hden_pos : 0 < 1 + r ^ 2 - 2 * r * Real.cos u := by
    have h1z : 1 - z ≠ 0 := fun h ↦ hr1.ne (by rw [← hz_norm, (sub_eq_zero.mp h).symm, norm_one])
    rw [← hden_eq]
    exact pow_pos (norm_pos_iff.mpr h1z) 2
  rw [conjPoissonKernel_polar, unitPoissonKernel_def, hz_norm, hden_eq, abs_div,
    abs_of_pos hden_pos, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hr0]
  have hsin : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  have h1r2 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

private lemma abs_conjPoissonKernel_sub_cot_le_pi_mul_unitPoissonKernel {r u : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hu_pi : u ∈ Ioo (-Real.pi) Real.pi) (hu_gt : 1 - r < |u|) :
    |conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) -
        (Real.tan (u / 2))⁻¹| ≤
      Real.pi * unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) := by
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr1
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hcos_u : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  have hsin_u : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    have h2 := Real.sin_two_mul (u / 2)
    rwa [show 2 * (u / 2) = u by ring] at h2
  have hden_eq : 1 + r ^ 2 - 2 * r * Real.cos u = h ^ 2 + 4 * r * Real.sin (u / 2) ^ 2 := by
    rw [hcos_u]; dsimp [h]; ring
  have hden_norm : ‖1 - z‖ ^ 2 = h ^ 2 + 4 * r * Real.sin (u / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = r * Real.cos u := by simp [z, mul_comm Complex.I]
    have him : z.im = r * Real.sin u := by simp [z, mul_comm Complex.I]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq u, hden_eq]
  have hden_pos : 0 < h ^ 2 + 4 * r * Real.sin (u / 2) ^ 2 := by
    have : 0 ≤ 4 * r * Real.sin (u / 2) ^ 2 := by positivity
    positivity
  have hsin_ge : |u| / Real.pi ≤ |Real.sin (u / 2)| := by
    have h1 := Real.mul_le_sin (x := |u| / 2) (by positivity)
      (by linarith [abs_lt.mpr hu_pi])
    rw [show 2 / Real.pi * (|u| / 2) = |u| / Real.pi by ring] at h1
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at h1 ⊢
      exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hu0] at h1 ⊢
      have hneg : -(u / 2) = -u / 2 := by ring
      rw [← hneg, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (u / 2))]
  have hsin_pos : 0 < |Real.sin (u / 2)| :=
    (div_pos (hh_pos.trans hu_gt) Real.pi_pos).trans_le hsin_ge
  have hsin_ne : Real.sin (u / 2) ≠ 0 := abs_pos.mp hsin_pos
  have hcos_pos : 0 < Real.cos (u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_pi.1], by linarith [hu_pi.2]⟩
  have hcot : (Real.tan (u / 2))⁻¹ = Real.cos (u / 2) / Real.sin (u / 2) := by
    rw [Real.tan_eq_sin_div_cos, inv_div]
  have hdiff : conjPoissonKernel z - (Real.tan (u / 2))⁻¹ =
      -(h ^ 2 * Real.cos (u / 2)) /
        (Real.sin (u / 2) * (h ^ 2 + 4 * r * Real.sin (u / 2) ^ 2)) := by
    rw [conjPoissonKernel_polar, hden_eq, hsin_u, hcot]
    field_simp [hsin_ne, hden_pos.ne']
    ring
  rw [hdiff, unitPoissonKernel_def, hz_norm, hden_norm, abs_div, abs_neg, abs_mul,
    abs_of_pos (pow_pos hh_pos 2), abs_of_pos hcos_pos, abs_mul, abs_of_pos hden_pos,
    mul_div_assoc']
  rw [div_le_div_iff₀ (mul_pos hsin_pos hden_pos) hden_pos]
  have hcos_le : Real.cos (u / 2) ≤ 1 := Real.cos_le_one _
  have hsin_gt : h / Real.pi ≤ |Real.sin (u / 2)| :=
    ((div_le_div_iff_of_pos_right Real.pi_pos).mpr hu_gt.le).trans hsin_ge
  have h1 : h ≤ Real.pi * |Real.sin (u / 2)| := by
    linarith [(div_le_iff₀ Real.pi_pos).mp hsin_gt]
  have h1r2 : h ≤ 1 - r ^ 2 := by dsimp [h]; nlinarith
  have hstep : h ^ 2 * Real.cos (u / 2) ≤ Real.pi * (1 - r ^ 2) * |Real.sin (u / 2)| := by
    calc
      h ^ 2 * Real.cos (u / 2) ≤ h ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hcos_le (sq_nonneg h)
      _ = h * h := by ring
      _ ≤ (1 - r ^ 2) * (Real.pi * |Real.sin (u / 2)|) :=
        mul_le_mul h1r2 h1 hh_pos.le (by nlinarith)
      _ = Real.pi * (1 - r ^ 2) * |Real.sin (u / 2)| := by ring
  linarith [mul_le_mul_of_nonneg_right hstep hden_pos.le]

private lemma norm_conjPoissonIntegral_sub_hilbertTrunc_le {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : UnitAddCircle) :
    ‖conjPoissonIntegral φ ((r : ℂ) * toUnitCircle t) -
        circleHilbertTransformTrunc (1 - r) φ (toUnitCircle t)‖ ≤
      Real.pi * ∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * toUnitCircle t) (toUnitCircle s) *
          ‖φ (toUnitCircle s) - φ (toUnitCircle t)‖ := by
  set w : ℂ := toUnitCircle t
  have hw : w ∈ sphere (0 : ℂ) 1 := toUnitCircle_mem_sphere t
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := mul_toUnitCircle_mem_ball hr0 hr1 t
  have hh_pos : 0 < 1 - r := sub_pos.mpr hr1
  let ψ : ℂ → ℂ := fun ζ ↦ φ ζ - φ w
  have hψ : Integrable ψ Complex.unitCircleMeasure := hφ.sub (integrable_const (φ w))
  have htan_meas : Measurable Real.tan := by
    rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.measurable_sin.fun_div Real.measurable_cos
  have hmeas_cot : Measurable (fun u : ℝ ↦ (Real.tan (u / 2) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp
      (htan_meas.comp (measurable_id.div_const 2))).fun_inv
  have hconj_sub : conjPoissonIntegral φ ((r : ℂ) * w) =
      conjPoissonIntegral ψ ((r : ℂ) * w) := by
    rw [show ψ = fun ζ ↦ φ ζ - φ w from rfl, conjPoissonIntegral_sub hφ (integrable_const _) hz,
      conjPoissonIntegral_const (φ w) hz, sub_zero]
  have hhilb_sub : circleHilbertTransformTrunc (1 - r) φ w =
      circleHilbertTransformTrunc (1 - r) ψ w := by
    let S : Set ℝ := {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ 1 - r < |u|}
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioc.inter (measurableSet_lt measurable_const measurable_norm)
    have hcot_bdd : ∃ C : ℝ, ∀ u ∈ S, ‖(Real.tan (u / 2) : ℂ)⁻¹‖ ≤ C := by
      refine ⟨Real.pi / (1 - r), fun u ⟨⟨hu1, hu2⟩, habs⟩ ↦ ?_⟩
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      by_cases hu_pi : u = Real.pi
      · subst hu_pi
        simp only [Real.tan_pi_div_two, abs_zero, inv_zero]
        positivity
      · have hu_Ioo : u ∈ Ioo (-Real.pi) Real.pi := ⟨hu1, lt_of_le_of_ne hu2 hu_pi⟩
        have hcos_le : Real.cos (u / 2) ≤ 1 := Real.cos_le_one _
        have hcos_pos : 0 < Real.cos (u / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_Ioo.1], by linarith [hu_Ioo.2]⟩
        have hsin_ge : |u| / Real.pi ≤ |Real.sin (u / 2)| := by
          have h1 := Real.mul_le_sin (x := |u| / 2) (by positivity)
            (by linarith [abs_lt.mpr hu_Ioo])
          rw [show 2 / Real.pi * (|u| / 2) = |u| / Real.pi by ring] at h1
          rcases le_or_gt 0 u with hu0 | hu0
          · rw [abs_of_nonneg hu0] at h1 ⊢; exact h1.trans (le_abs_self _)
          · rw [abs_of_neg hu0] at h1 ⊢
            rw [show -u / 2 = -(u / 2) by ring, Real.sin_neg] at h1
            linarith [neg_le_abs (Real.sin (u / 2))]
        have hsin_pos : 0 < |Real.sin (u / 2)| :=
          (div_pos (hh_pos.trans habs) Real.pi_pos).trans_le hsin_ge
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, inv_div]
        refine (div_le_div_of_nonneg_right hcos_le hsin_pos.le).trans ?_
        rw [one_div_le hsin_pos (div_pos Real.pi_pos hh_pos), one_div_div]
        exact ((div_le_div_iff_of_pos_right Real.pi_pos).mpr habs.le).trans hsin_ge
    obtain ⟨C_cot, hC_cot⟩ := hcot_bdd
    have hφ_rot_int := integrableOn_Ioc_rot hφ hw
    have hint_S_φ : IntegrableOn
        (fun u : ℝ ↦ φ (w * Complex.exp (-Complex.I * (u : ℂ))) / (Real.tan (u / 2) : ℂ)) S
        volume := by
      have hsub : S ⊆ Ioc (-Real.pi) Real.pi := fun _ hu ↦ hu.1
      refine ((hφ_rot_int.mono_set hsub).norm.const_mul C_cot).mono'
        ((hφ_rot_int.mono_set hsub).aestronglyMeasurable.fun_mul
          hmeas_cot.aestronglyMeasurable |>.congr
            (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem hS_meas] with u hu
      rw [div_eq_mul_inv, norm_mul, mul_comm C_cot]
      exact mul_le_mul_of_nonneg_left (hC_cot u hu) (norm_nonneg _)
    have hint_S_c : IntegrableOn (fun u : ℝ ↦ φ w / (Real.tan (u / 2) : ℂ)) S volume := by
      have hfin : volume S < ⊤ :=
        lt_of_le_of_lt (measure_mono fun _ hu ↦ hu.1)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      refine ((integrableOn_const (hs := hfin.ne) (C := C_cot * ‖φ w‖))).mono'
        ((integrableOn_const (hs := hfin.ne) (C := φ w)).aestronglyMeasurable.fun_mul
          hmeas_cot.aestronglyMeasurable |>.congr
            (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem hS_meas] with u hu
      rw [div_eq_mul_inv, norm_mul, mul_comm C_cot]
      exact mul_le_mul_of_nonneg_left (hC_cot u hu) (norm_nonneg _)
    rw [circleHilbertTransformTrunc_def, circleHilbertTransformTrunc_def]
    congr 1
    simp_rw [ψ, sub_div]
    rw [integral_sub hint_S_φ hint_S_c, hilbertTransform_printed_const_numerator_zero (φ w) hh_pos,
      sub_zero]
  rw [hconj_sub, hhilb_sub]
  have hww : ∀ u : ℝ, (r : ℂ) * w * conj (w * Complex.exp (-Complex.I * (u : ℂ))) =
      (r : ℂ) * Complex.exp (Complex.I * (u : ℂ)) := fun u ↦ by
    have hwc : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow, Complex.ofReal_one]
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    calc
      (r : ℂ) * w * (conj w * Complex.exp (Complex.I * (u : ℂ)))
          = (r : ℂ) * (w * conj w) * Complex.exp (Complex.I * (u : ℂ)) := by ring
      _ = (r : ℂ) * Complex.exp (Complex.I * (u : ℂ)) := by rw [hwc, mul_one]
  have hconj_Ioo : conjPoissonIntegral ψ ((r : ℂ) * w) =
      ((2 * Real.pi : ℂ))⁻¹ * ∫ u in Ioo (-Real.pi) Real.pi,
        (conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ) *
          ψ (w * Complex.exp (-Complex.I * (u : ℂ))) := by
    rw [conjPoissonIntegral_def, integral_unitCircleMeasure_eq_Ioo_rot hw, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [hww u]
  have hhilb_Ioo : circleHilbertTransformTrunc (1 - r) ψ w =
      ((2 * Real.pi : ℂ))⁻¹ * ∫ u in Ioo (-Real.pi) Real.pi,
        ({u : ℝ | 1 - r < |u|}.indicator
          (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))) /
            (Real.tan (u / 2) : ℂ)) u) := by
    rw [circleHilbertTransformTrunc_def]
    congr 1
    have hset_ae : {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ 1 - r < |u|} =ᵐ[volume]
        Ioo (-Real.pi) Real.pi ∩ {u : ℝ | 1 - r < |u|} := by
      change Ioc (-Real.pi) Real.pi ∩ {u : ℝ | 1 - r < |u|} =ᵐ[volume] _
      exact Ioo_ae_eq_Ioc.symm.inter EventuallyEqSet.rfl
    have hm_gt : MeasurableSet {u : ℝ | 1 - r < |u|} := by
      change MeasurableSet {u : ℝ | 1 - r < ‖u‖}
      exact measurableSet_lt measurable_const measurable_norm
    rw [setIntegral_congr_set hset_ae, ← setIntegral_indicator hm_gt]
  have hP_Ioo : ∫ s : UnitAddCircle,
      poissonKernel 0 ((r : ℂ) * w) (toUnitCircle s) * ‖ψ (toUnitCircle s)‖ =
      (2 * Real.pi)⁻¹ * ∫ u in Ioo (-Real.pi) Real.pi,
        unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
          ‖ψ (w * Complex.exp (-Complex.I * (u : ℂ)))‖ := by
    have h1 : ∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * w) (toUnitCircle s) * ‖ψ (toUnitCircle s)‖ =
        ∫ ζ, unitPoissonKernel ((r : ℂ) * w * conj ζ) * ‖ψ ζ‖ ∂Complex.unitCircleMeasure := by
      rw [integral_unitCircleMeasure_eq_unitAddCircle]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
    rw [h1, integral_unitCircleMeasure_eq_Ioo_rot hw, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [hww u]
  have hψ_Ioo_int : IntegrableOn
      (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))))
      (Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_Ioc_rot hψ hw).mono_set Ioo_subset_Ioc_self
  have hPK_cont : Continuous (fun u : ℝ ↦
      unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) := by
    have hnot : ∀ u : ℝ, 1 - (r : ℂ) * Complex.exp (Complex.I * (u : ℂ)) ≠ 0 := fun u h0 ↦ by
      have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      exact hr1.ne h1
    simp_rw [unitPoissonKernel_def]
    refine Continuous.div (by fun_prop) ?_ fun u ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnot u))
    exact (continuous_const.sub
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).norm.pow 2
  obtain ⟨MP, hMP⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    hPK_cont.continuousOn
  have hint_rhs_Ioo : IntegrableOn (fun u : ℝ ↦
      Real.pi * (unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
        ‖ψ (w * Complex.exp (-Complex.I * (u : ℂ)))‖)) (Ioo (-Real.pi) Real.pi) volume := by
    refine ((hψ_Ioo_int.norm.const_mul (Real.pi * MP))).mono'
      ((hPK_cont.aestronglyMeasurable.mul
        hψ_Ioo_int.norm.aestronglyMeasurable).const_mul Real.pi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hnn : 0 ≤ unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) := by
      rw [unitPoissonKernel_def]
      refine div_nonneg ?_ (sq_nonneg _)
      rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (mul_nonneg hnn (norm_nonneg _))),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hMP u (Ioo_subset_Icc_self hu)))
        Real.pi_pos.le) (norm_nonneg _)
  have hQ_cont : Continuous (fun u : ℝ ↦
      (conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ)) := by
    have hnot : ∀ u : ℝ, 1 - (r : ℂ) * Complex.exp (Complex.I * (u : ℂ)) ≠ 0 := fun u h0 ↦ by
      have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      exact hr1.ne h1
    simp_rw [conjPoissonKernel_def]
    refine Complex.continuous_ofReal.comp (Complex.continuous_im.comp ?_)
    exact (continuous_const.add
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).div
      (continuous_const.sub
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))) hnot
  have hint_Q_Ioo : IntegrableOn (fun u : ℝ ↦
      (conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ) *
        ψ (w * Complex.exp (-Complex.I * (u : ℂ)))) (Ioo (-Real.pi) Real.pi) volume := by
    obtain ⟨MQ, hMQ⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hQ_cont.continuousOn
    refine (hψ_Ioo_int.norm.const_mul MQ).mono'
      (hQ_cont.aestronglyMeasurable.fun_mul hψ_Ioo_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMQ u (Ioo_subset_Icc_self hu)) (norm_nonneg _)
  have hpt_bound : ∀ u ∈ Ioo (-Real.pi) Real.pi,
      ‖(conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ) *
          ψ (w * Complex.exp (-Complex.I * (u : ℂ))) -
        {u : ℝ | 1 - r < |u|}.indicator
          (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))) /
            (Real.tan (u / 2) : ℂ)) u‖ ≤
        Real.pi * (unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
          ‖ψ (w * Complex.exp (-Complex.I * (u : ℂ)))‖) := by
    intro u hu
    by_cases hgt : 1 - r < |u|
    · rw [indicator_of_mem hgt, div_eq_mul_inv, ← Complex.ofReal_inv,
        show (conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ) *
            ψ (w * Complex.exp (-Complex.I * (u : ℂ))) -
          ψ (w * Complex.exp (-Complex.I * (u : ℂ))) * (((Real.tan (u / 2))⁻¹ : ℝ) : ℂ) =
          (((conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) -
            (Real.tan (u / 2))⁻¹ : ℝ) : ℂ)) * ψ (w * Complex.exp (-Complex.I * (u : ℂ))) by
          push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (abs_conjPoissonKernel_sub_cot_le_pi_mul_unitPoissonKernel hr0 hr1 hu hgt) (norm_nonneg _)
    · rw [indicator_of_notMem hgt, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (abs_conjPoissonKernel_le_pi_mul_unitPoissonKernel hr0 hr1 (not_lt.mp hgt)) (norm_nonneg _)
  have hint_diff : IntegrableOn (fun u : ℝ ↦
      (conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ) *
        ψ (w * Complex.exp (-Complex.I * (u : ℂ))) -
      {u : ℝ | 1 - r < |u|}.indicator
        (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))) / (Real.tan (u / 2) : ℂ)) u)
      (Ioo (-Real.pi) Real.pi) volume := by
    have hmeas_ind : AEStronglyMeasurable
        ({u : ℝ | 1 - r < |u|}.indicator
          (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))) / (Real.tan (u / 2) : ℂ)))
        (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      ((hψ_Ioo_int.aestronglyMeasurable.fun_mul
        hmeas_cot.aestronglyMeasurable).congr
          (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).indicator
            (measurableSet_lt measurable_const measurable_norm)
    refine hint_rhs_Ioo.mono'
      ((hQ_cont.aestronglyMeasurable.fun_mul hψ_Ioo_int.aestronglyMeasurable).fun_sub hmeas_ind) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hpt_bound u hu
  have hint_ind : IntegrableOn
      ({u : ℝ | 1 - r < |u|}.indicator
        (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))) / (Real.tan (u / 2) : ℂ)))
      (Ioo (-Real.pi) Real.pi) volume := by
    refine (hint_Q_Ioo.sub hint_diff).congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    simp only [Pi.sub_apply, sub_sub_cancel]
  rw [hconj_Ioo, hhilb_Ioo, ← mul_sub, ← integral_sub hint_Q_Ioo hint_ind, norm_mul,
    norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_of_nonneg Real.two_pi_pos.le]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ u in Ioo (-Real.pi) Real.pi,
        ((conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) : ℂ) *
            ψ (w * Complex.exp (-Complex.I * (u : ℂ))) -
          {u : ℝ | 1 - r < |u|}.indicator
            (fun u : ℝ ↦ ψ (w * Complex.exp (-Complex.I * (u : ℂ))) /
              (Real.tan (u / 2) : ℂ)) u)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ u in Ioo (-Real.pi) Real.pi,
            Real.pi * (unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
              ‖ψ (w * Complex.exp (-Complex.I * (u : ℂ)))‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
            (inv_nonneg.mpr Real.two_pi_pos.le)
          exact setIntegral_mono_on hint_diff.norm hint_rhs_Ioo measurableSet_Ioo hpt_bound
    _ = Real.pi * ((2 * Real.pi)⁻¹ * ∫ u in Ioo (-Real.pi) Real.pi,
          unitPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
            ‖ψ (w * Complex.exp (-Complex.I * (u : ℂ)))‖) := by
          rw [integral_const_mul]
          ring
    _ = Real.pi * ∫ s : UnitAddCircle,
          poissonKernel 0 ((r : ℂ) * w) (toUnitCircle s) * ‖ψ (toUnitCircle s)‖ := by
          rw [← hP_Ioo]

private lemma ae_tendsto_conjPoissonIntegral_sub_hilbertTrunc {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    ∀ᵐ w ∂Complex.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ conjPoissonIntegral φ ((r : ℂ) * w) -
        circleHilbertTransformTrunc (1 - r) φ w) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [ae_unitCircleMeasure_iff_unitAddCircle]
  have hg := integrable_unitCircleMeasure_iff_unitAddCircle.mp hφ
  filter_upwards [ae_tendsto_poissonKernel_norm_sub_zero hg] with t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ht.const_mul Real.pi)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  rw [sub_zero]
  exact norm_conjPoissonIntegral_sub_hilbertTrunc_le hφ hr0.le hr1 t

private lemma im_complexPoissonIntegral_ofReal {ψ : ℂ → ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (Complex.complexPoissonIntegral (fun w ↦ (ψ w : ℂ)) z).im = 0 := by
  rw [Complex.complexPoissonIntegral_apply_of_mem_ball hz]
  simp

private lemma one_le_re_complexPoissonIntegral_add_one {ψ : ℂ → ℝ}
    (hψ : Integrable ψ Complex.unitCircleMeasure) (hnn : ∀ w, 0 ≤ ψ w) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    1 ≤ (Complex.complexPoissonIntegral (fun w ↦ ((ψ w + 1 : ℝ) : ℂ)) z).re := by
  have h1 : Integrable (fun w ↦ ((ψ w + 1 : ℝ) : ℂ)) Complex.unitCircleMeasure :=
    ((hψ.fun_add (integrable_const 1)).norm).mono'
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hψ.fun_add (integrable_const 1)).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by rw [Complex.norm_real])
  have hint := integrable_unitCircleMeasure_iff_unitAddCircle.mp
    (integrable_unitPoissonKernel_mul h1 hz)
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure h1 hz,
    integral_unitCircleMeasure_eq_unitAddCircle,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  have hc := continuous_poissonKernel_toUnitCircle hz
  have hge : ∀ s : UnitAddCircle,
      poissonKernel 0 z (toUnitCircle s) ≤
        Complex.reCLM ((unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) *
          ((ψ (toUnitCircle s) + 1 : ℝ) : ℂ)) := fun s ↦ by
    rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
    simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hK := poissonKernel_toUnitCircle_nonneg (mem_ball_zero_iff.mp hz).le s
    have hψs := hnn (toUnitCircle s)
    nlinarith
  calc
    (1 : ℝ) = ∫ s : UnitAddCircle, poissonKernel 0 z (toUnitCircle s) :=
      (integral_poissonKernel_toUnitCircle hz).symm
    _ ≤ ∫ s : UnitAddCircle, Complex.reCLM
          ((unitPoissonKernel (z * conj (toUnitCircle s)) : ℂ) *
            ((ψ (toUnitCircle s) + 1 : ℝ) : ℂ)) :=
      integral_mono
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Complex.reCLM.integrable_comp hint) hge

private lemma im_conjPoissonIntegral_ofReal {ψ : ℂ → ℝ}
    (hψ : Integrable ψ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (conjPoissonIntegral (fun w ↦ (ψ w : ℂ)) z).im = 0 := by
  have hψc : Integrable (fun w ↦ (ψ w : ℂ)) Complex.unitCircleMeasure :=
    hψ.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ by rw [Complex.norm_real])
  have hint := integrable_conjPoissonKernel_mul hψc hz
  rw [conjPoissonIntegral_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  simp [← Complex.ofReal_mul]

private lemma ae_exists_tendsto_conjPoissonIntegral_of_nonneg {ψ : ℂ → ℝ}
    (hψ : Integrable ψ Complex.unitCircleMeasure) (hnn : ∀ w, 0 ≤ ψ w) :
    ∀ᵐ w ∂Complex.unitCircleMeasure,
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ conjPoissonIntegral (fun ζ ↦ (ψ ζ : ℂ)) ((r : ℂ) * w))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  let ψ₁ : ℂ → ℂ := fun w ↦ ((ψ w + 1 : ℝ) : ℂ)
  have hψ₁ : Integrable ψ₁ Complex.unitCircleMeasure :=
    Complex.ofRealCLM.integrable_comp (hψ.fun_add (integrable_const 1))
  have hψc : Integrable (fun w ↦ (ψ w : ℂ)) Complex.unitCircleMeasure :=
    Complex.ofRealCLM.integrable_comp hψ
  let F₁ : ℂ → ℂ := fun z ↦ -Complex.complexPoissonIntegral ψ₁ 0 + 2 * boundaryRieszProj ψ₁ z
  have hF₁_eq : ∀ z ∈ ball (0 : ℂ) 1,
      F₁ z = Complex.complexPoissonIntegral ψ₁ z +
        Complex.I * conjPoissonIntegral (fun w ↦ (ψ w : ℂ)) z := by
    intro z hz
    have hrel := (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hψ₁ hz).symm
    have hsplit : conjPoissonIntegral ψ₁ z = conjPoissonIntegral (fun w ↦ (ψ w : ℂ)) z := by
      have hsum : ψ₁ = fun w ↦ (ψ w : ℂ) + 1 := by ext w; simp [ψ₁]
      rw [hsum, conjPoissonIntegral_add hψc (integrable_const 1) hz,
        conjPoissonIntegral_const 1 hz, add_zero]
    rw [← hsplit]
    exact hrel
  have hF₁_re : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ (F₁ z).re := by
    intro z hz
    rw [hF₁_eq z hz]
    have him := im_conjPoissonIntegral_ofReal hψ hz
    have hre := one_le_re_complexPoissonIntegral_add_one hψ hnn hz
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_sub, him, neg_zero, add_zero]
    exact hre
  have hF₁_norm : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ ‖F₁ z‖ := fun z hz ↦
    (hF₁_re z hz).trans ((le_abs_self _).trans (Complex.abs_re_le_norm (F₁ z)))
  have hF₁_diff : DifferentiableOn ℂ F₁ (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).add ((differentiableOn_boundaryRieszProj hψ₁).const_mul 2)
  let g : ℂ → ℂ := fun z ↦ (F₁ z)⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hF₁_diff.inv fun z hz ↦ norm_ne_zero_iff.mp ((zero_lt_one.trans_le (hF₁_norm z hz)).ne')
  have hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hF₁_norm z hz)
  have hg_bdd : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
    Complex.isBoundedHolomorphicOn_iff.mpr ⟨hg_diff, 1, zero_le_one, hg_le⟩
  let B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hg_bdd
  have hg0_ne : g 0 ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mp
      ((zero_lt_one.trans_le (hF₁_norm 0 (mem_ball_self zero_lt_one))).ne'))
  have hae_lim := Complex.fatouRadialLimitProperty B
  have hae_ne : ∀ᵐ t : UnitAddCircle ∂volume,
      ¬ Tendsto (fun r : ℝ ↦ g ((r : ℂ) * toUnitCircle t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [ae_iff]
    by_contra hpos
    set S : Set UnitAddCircle :=
      {t : UnitAddCircle | ¬ ¬ Tendsto (fun r : ℝ ↦ g ((r : ℂ) * toUnitCircle t))
        (𝓝[<] (1 : ℝ)) (𝓝 0)}
    set E : Set ℝ := ((2 * Real.pi)⁻¹ * ·) ⁻¹' (((↑) : ℝ → UnitAddCircle) ⁻¹' S)
    have hE : volume E ≠ 0 := by
      rw [Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne'), inv_inv,
        abs_of_pos Real.two_pi_pos]
      refine mul_ne_zero (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' fun h0 ↦ hpos ?_
      rwa [AddCircle.volume_preimage_coe_eq_zero_iff] at h0
    have heq := TauCeti.eqOn_const_ball_of_tendsto_circleMap (a := 0) hg_diff hg_le hE
      fun θ hθ ↦ by
        have ht : Tendsto (fun r : ℝ ↦ g ((r : ℂ) *
            toUnitCircle (((2 * Real.pi)⁻¹ * θ : ℝ) : UnitAddCircle))) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
          not_not.mp hθ
        refine ht.congr fun r ↦ ?_
        rw [toUnitCircle_mk, mul_inv_cancel_left₀ Real.two_pi_pos.ne',
          Complex.unitCircleParam_eq_circleMap]
        simp [circleMap]
    exact hg0_ne (heq (mem_ball_self zero_lt_one))
  rw [ae_unitCircleMeasure_iff_unitAddCircle]
  filter_upwards [hae_lim, hae_ne] with t ⟨L, hL⟩ hne0
  have hg_tend : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * toUnitCircle t)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    rw [Complex.hasRadialBoundaryLimitAt_iff] at hL
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hz := mul_toUnitCircle_mem_ball hr0.le hr1 t
    rw [toUnitCircle_def] at hz ⊢
    rw [Complex.bcfZeroExtend_of_mem B.1 hz]
    rfl
  have hL_ne : L ≠ 0 := fun h0 ↦ hne0 (h0 ▸ hg_tend)
  have hF₁_tend : Tendsto (fun r : ℝ ↦ F₁ ((r : ℂ) * toUnitCircle t))
      (𝓝[<] (1 : ℝ)) (𝓝 L⁻¹) := by
    simpa [g] using hg_tend.inv₀ hL_ne
  refine ⟨(((L⁻¹).im : ℝ) : ℂ), ?_⟩
  have him_tend : Tendsto (fun r : ℝ ↦ ((F₁ ((r : ℂ) * toUnitCircle t)).im : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (((L⁻¹).im : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Complex.continuous_im.tendsto _).comp hF₁_tend)
  refine him_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz := mul_toUnitCircle_mem_ball hr0.le hr1 t
  rw [hF₁_eq _ hz]
  have himP : (Complex.complexPoissonIntegral ψ₁ ((r : ℂ) * toUnitCircle t)).im = 0 :=
    im_complexPoissonIntegral_ofReal hz
  have himQ : (conjPoissonIntegral (fun w ↦ (ψ w : ℂ)) ((r : ℂ) * toUnitCircle t)).im = 0 :=
    im_conjPoissonIntegral_ofReal hψ hz
  apply Complex.ext
  · simp [himP, himQ]
  · simp [himQ]

private lemma ae_exists_tendsto_conjPoissonIntegral {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    ∀ᵐ w ∂Complex.unitCircleMeasure,
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ conjPoissonIntegral φ ((r : ℂ) * w))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  let φ₁ : ℂ → ℝ := fun w ↦ max (φ w).re 0
  let φ₂ : ℂ → ℝ := fun w ↦ max (-(φ w).re) 0
  let φ₃ : ℂ → ℝ := fun w ↦ max (φ w).im 0
  let φ₄ : ℂ → ℝ := fun w ↦ max (-(φ w).im) 0
  have hre_int : Integrable (fun w ↦ (φ w).re) Complex.unitCircleMeasure :=
    Complex.reCLM.integrable_comp hφ
  have him_int : Integrable (fun w ↦ (φ w).im) Complex.unitCircleMeasure :=
    Complex.imCLM.integrable_comp hφ
  have hφ₁ : Integrable φ₁ Complex.unitCircleMeasure := hre_int.pos_part
  have hφ₂ : Integrable φ₂ Complex.unitCircleMeasure := hre_int.neg.pos_part
  have hφ₃ : Integrable φ₃ Complex.unitCircleMeasure := him_int.pos_part
  have hφ₄ : Integrable φ₄ Complex.unitCircleMeasure := him_int.neg.pos_part
  have toC : ∀ ψ : ℂ → ℝ, Integrable ψ Complex.unitCircleMeasure →
      Integrable (fun w ↦ (ψ w : ℂ)) Complex.unitCircleMeasure := fun _ hψi ↦
    Complex.ofRealCLM.integrable_comp hψi
  filter_upwards [ae_exists_tendsto_conjPoissonIntegral_of_nonneg hφ₁ (fun _ ↦ le_max_right _ _),
    ae_exists_tendsto_conjPoissonIntegral_of_nonneg hφ₂ (fun _ ↦ le_max_right _ _),
    ae_exists_tendsto_conjPoissonIntegral_of_nonneg hφ₃ (fun _ ↦ le_max_right _ _),
    ae_exists_tendsto_conjPoissonIntegral_of_nonneg hφ₄ (fun _ ↦ le_max_right _ _),
    Complex.ae_mem_unitCircleSet] with w ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ ⟨L₃, hL₃⟩ ⟨L₄, hL₄⟩ hw
  rw [Complex.unitCircleSet_def] at hw
  refine ⟨(L₁ - L₂) + Complex.I * (L₃ - L₄), ?_⟩
  refine ((hL₁.sub hL₂).add ((hL₃.sub hL₄).const_mul Complex.I)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
      Complex.norm_of_nonneg hr0.le]
    exact hr1
  have hdecomp : φ = fun ζ ↦ ((φ₁ ζ : ℂ) - (φ₂ ζ : ℂ)) +
      Complex.I * ((φ₃ ζ : ℂ) - (φ₄ ζ : ℂ)) := by
    ext ζ
    dsimp only [φ₁, φ₂, φ₃, φ₄]
    have hre_s : max (φ ζ).re 0 - max (-(φ ζ).re) 0 = (φ ζ).re := by
      rcases le_or_gt 0 (φ ζ).re with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h.le, max_eq_left (by linarith), zero_sub, neg_neg]
    have him_s : max (φ ζ).im 0 - max (-(φ ζ).im) 0 = (φ ζ).im := by
      rcases le_or_gt 0 (φ ζ).im with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h.le, max_eq_left (by linarith), zero_sub, neg_neg]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hre_s, him_s, mul_comm Complex.I,
      Complex.re_add_im]
  have h12_int : Integrable (fun ζ ↦ (φ₁ ζ : ℂ) - (φ₂ ζ : ℂ)) Complex.unitCircleMeasure :=
    (toC φ₁ hφ₁).sub (toC φ₂ hφ₂)
  have h34_int : Integrable (fun ζ ↦ (φ₃ ζ : ℂ) - (φ₄ ζ : ℂ)) Complex.unitCircleMeasure :=
    (toC φ₃ hφ₃).sub (toC φ₄ hφ₄)
  conv_rhs => rw [hdecomp]
  rw [conjPoissonIntegral_add h12_int (h34_int.const_mul Complex.I) hz,
    conjPoissonIntegral_sub (toC φ₁ hφ₁) (toC φ₂ hφ₂) hz,
    conjPoissonIntegral_const_mul Complex.I _,
    conjPoissonIntegral_sub (toC φ₃ hφ₃) (toC φ₄ hφ₄) hz]

/-- For every $\phi \in L^1(\mathbb{T})$, the truncated Hilbert transform $H_\varepsilon(\phi)(w)$
converges to $H(\phi)(w)$ as $\varepsilon \to 0^+$ for almost every $w \in \mathbb{T}$. -/
theorem ae_tendsto_circleHilbertTransformTrunc {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    ∀ᵐ w ∂Complex.unitCircleMeasure,
      Tendsto (fun ε : ℝ ↦ circleHilbertTransformTrunc ε φ w)
        (𝓝[>] (0 : ℝ)) (𝓝 (circleHilbertTransform φ w)) := by
  filter_upwards [ae_exists_tendsto_conjPoissonIntegral hφ,
    ae_tendsto_conjPoissonIntegral_sub_hilbertTrunc hφ] with w ⟨L, hL⟩ hdiff
  have hmap : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hsub : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id
      rw [sub_zero] at hsub
      exact hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact sub_lt_self 1 hε
  have h1 : Tendsto (fun ε : ℝ ↦ conjPoissonIntegral φ (((1 - ε : ℝ) : ℂ) * w))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := hL.comp hmap
  have h2 : Tendsto (fun ε : ℝ ↦ conjPoissonIntegral φ (((1 - ε : ℝ) : ℂ) * w) -
      circleHilbertTransformTrunc ε φ w) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hdiff.comp hmap).congr fun ε ↦ by simp only [Function.comp_apply, sub_sub_cancel]
  have htrunc : Tendsto (fun ε : ℝ ↦ circleHilbertTransformTrunc ε φ w)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using h1.sub h2
  rwa [circleHilbertTransform_def, htrunc.limUnder_eq]

/-- **Privalov's Radial Limit Theorem** (`main.tex:427-433`): for every $\phi \in L^1(\mathbb{T})$,
$\tilde{P}[\phi]$ has radial limits almost everywhere on $\mathbb{T}$ given by the Hilbert transform
$\lim_{r \to 1^-} \tilde{P}[\phi](r w) = H(\phi)(w)$. -/
theorem ae_tendsto_conjPoissonIntegral_radial {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    ∀ᵐ w ∂Complex.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ conjPoissonIntegral φ ((r : ℂ) * w))
        (𝓝[<] (1 : ℝ)) (𝓝 (circleHilbertTransform φ w)) := by
  filter_upwards [ae_tendsto_circleHilbertTransformTrunc hφ,
    ae_tendsto_conjPoissonIntegral_sub_hilbertTrunc hφ] with w htrunc hdiff
  have hmap : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id
      rw [sub_self] at hsub
      exact hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  simpa using hdiff.add (htrunc.comp hmap)

/-- For every $\phi \in L^1(\mathbb{T})$, `circleHilbertTransform φ` is `AEStronglyMeasurable` on
`Complex.unitCircleMeasure`. -/
theorem aestronglyMeasurable_circleHilbertTransform {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    AEStronglyMeasurable (circleHilbertTransform φ) Complex.unitCircleMeasure := by
  let rad : ℕ → ℝ := fun n ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)
  have hrad_mem : ∀ n : ℕ, rad n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [rad]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨sub_pos.mpr ((div_lt_one hpos).mpr hgt), sub_lt_self 1 (by positivity)⟩
  have hrad_lim : Tendsto rad atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hrad_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rad] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n w ↦ conjPoissonIntegral φ ((rad n : ℂ) * w)) (fun n ↦ ?_) ?_
  · have hharm := harmonicOnNhd_harmonicConjugate
      (harmonicOnNhd_complexPoissonIntegral_of_integrable hφ)
    have hcont : ContinuousOn (fun w : ℂ ↦ conjPoissonIntegral φ ((rad n : ℂ) * w))
        (sphere (0 : ℂ) 1) := by
      have hdil_c : Continuous (fun w : ℂ ↦ (rad n : ℂ) * w) :=
        (continuous_const (y := (rad n : ℂ))).mul continuous_id
      refine (hharm.continuousOn.comp hdil_c.continuousOn fun w hw ↦
        ?_).congr fun w hw ↦ ?_
      · rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg (hrad_mem n).1.le]
        exact (hrad_mem n).2
      · refine (harmonicConjugate_complexPoissonIntegral hφ ?_).symm
        rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw, mul_one,
          Complex.norm_of_nonneg (hrad_mem n).1.le]
        exact (hrad_mem n).2
    exact Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      ((hcont.comp_continuous Complex.continuous_unitCircleParam fun θ ↦ by
        rw [← Complex.unitCircleSet_def]
        exact Complex.unitCircleParam_mem_unitCircleSet θ).aestronglyMeasurable)
  · filter_upwards [ae_tendsto_conjPoissonIntegral_radial hφ] with w hw
    exact hw.comp hrad_lim

/-! ### Mashreghi's Theorem A (`main.tex:439-442`) -/

private lemma conjPoissonIntegral_conj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjPoissonIntegral (fun w ↦ conj (φ w)) z = conj (conjPoissonIntegral φ z) := by
  have hint := integrable_conjPoissonKernel_mul hφ hz
  rw [conjPoissonIntegral_def, conjPoissonIntegral_def]
  have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  simp

theorem ae_circleHilbertTransform_conj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    circleHilbertTransform (fun w ↦ conj (φ w)) =ᵐ[Complex.unitCircleMeasure]
      fun w ↦ conj (circleHilbertTransform φ w) := by
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hφc : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  filter_upwards [ae_tendsto_conjPoissonIntegral_radial hφ,
    ae_tendsto_conjPoissonIntegral_radial hφc, Complex.ae_mem_unitCircleSet] with w hw1 hw2 hw_mem
  rw [Complex.unitCircleSet_def] at hw_mem
  have hw1_c : Tendsto (fun r : ℝ ↦ conj (conjPoissonIntegral φ ((r : ℂ) * w)))
      (𝓝[<] (1 : ℝ)) (𝓝 (conj (circleHilbertTransform φ w))) :=
    (hconj_cont.tendsto _).comp hw1
  refine tendsto_nhds_unique hw2 (hw1_c.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw_mem, mul_one,
      Complex.norm_of_nonneg hr0.le]
    exact hr1
  exact (conjPoissonIntegral_conj hφ hz).symm

theorem ae_circleHilbertTransform_add {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : Integrable φ₁ Complex.unitCircleMeasure)
    (hφ₂ : Integrable φ₂ Complex.unitCircleMeasure) :
    circleHilbertTransform (fun w ↦ φ₁ w + φ₂ w) =ᵐ[Complex.unitCircleMeasure]
      fun w ↦ circleHilbertTransform φ₁ w + circleHilbertTransform φ₂ w := by
  filter_upwards [ae_tendsto_conjPoissonIntegral_radial hφ₁,
    ae_tendsto_conjPoissonIntegral_radial hφ₂,
    ae_tendsto_conjPoissonIntegral_radial (hφ₁.fun_add hφ₂),
    Complex.ae_mem_unitCircleSet] with w hw1 hw2 hw12 hw_mem
  rw [Complex.unitCircleSet_def] at hw_mem
  refine tendsto_nhds_unique hw12 ((hw1.add hw2).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hz : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw_mem, mul_one,
      Complex.norm_of_nonneg hr0.le]
    exact hr1
  exact (conjPoissonIntegral_add hφ₁ hφ₂ hz).symm

theorem ae_circleHilbertTransform_const_mul (c : ℂ) {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    circleHilbertTransform (fun w ↦ c * φ w) =ᵐ[Complex.unitCircleMeasure]
      fun w ↦ c * circleHilbertTransform φ w := by
  filter_upwards [ae_tendsto_conjPoissonIntegral_radial hφ,
    ae_tendsto_conjPoissonIntegral_radial (hφ.const_mul c)] with w hw hwc
  refine tendsto_nhds_unique hwc ((hw.const_mul c).congr' ?_)
  filter_upwards with r
  exact (conjPoissonIntegral_const_mul c φ ((r : ℂ) * w)).symm

private lemma norm_one_add_mul_ge {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 1 ≤ w.re) :
    1 ≤ ‖1 + (η : ℂ) * w‖ ∧ η * ‖w‖ ≤ ‖1 + (η : ℂ) * w‖ := by
  have hre : 1 ≤ (1 + (η : ℂ) * w).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have h1 : 1 ≤ ‖1 + (η : ℂ) * w‖ :=
    hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨h1, ?_⟩
  have hsq : (η * ‖w‖) ^ 2 ≤ ‖1 + (η : ℂ) * w‖ ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    nlinarith
  nlinarith [norm_nonneg w, norm_nonneg (1 + (η : ℂ) * w)]

private lemma mashreghi_theoremA_real {ψ : ℂ → ℝ}
    (hψ : Integrable ψ Complex.unitCircleMeasure)
    (hHψ : Integrable (circleHilbertTransform (fun w ↦ (ψ w : ℂ))) Complex.unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral (circleHilbertTransform (fun w ↦ (ψ w : ℂ))) z =
      conjPoissonIntegral (fun w ↦ (ψ w : ℂ)) z := by
  let ψ_c : ℂ → ℂ := fun w ↦ (ψ w : ℂ)
  have hψc : Integrable ψ_c Complex.unitCircleMeasure := Complex.ofRealCLM.integrable_comp hψ
  let ψ_pos : ℂ → ℝ := fun w ↦ max (ψ w) 0
  let ψ_neg : ℂ → ℝ := fun w ↦ max (-ψ w) 0
  have hpos_int : Integrable ψ_pos Complex.unitCircleMeasure := hψ.pos_part
  have hneg_int : Integrable ψ_neg Complex.unitCircleMeasure := hψ.neg.pos_part
  let φ₁ : ℂ → ℂ := fun w ↦ ((ψ_pos w + 1 : ℝ) : ℂ)
  let φ₂ : ℂ → ℂ := fun w ↦ ((ψ_neg w + 1 : ℝ) : ℂ)
  have hφ₁ : Integrable φ₁ Complex.unitCircleMeasure :=
    Complex.ofRealCLM.integrable_comp (hpos_int.fun_add (integrable_const 1))
  have hφ₂ : Integrable φ₂ Complex.unitCircleMeasure :=
    Complex.ofRealCLM.integrable_comp (hneg_int.fun_add (integrable_const 1))
  let F₁ : ℂ → ℂ := fun ζ ↦ -Complex.complexPoissonIntegral φ₁ 0 + 2 * boundaryRieszProj φ₁ ζ
  let F₂ : ℂ → ℂ := fun ζ ↦ -Complex.complexPoissonIntegral φ₂ 0 + 2 * boundaryRieszProj φ₂ ζ
  let F : ℂ → ℂ := fun ζ ↦ F₁ ζ - F₂ ζ
  have hφ_diff : ∀ w, φ₁ w - φ₂ w = ψ_c w := fun w ↦ by
    dsimp [φ₁, φ₂, ψ_pos, ψ_neg, ψ_c]
    rcases le_or_gt 0 (ψ w) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; push_cast; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; push_cast; ring
  have hF₁_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      F₁ ζ = Complex.complexPoissonIntegral φ₁ ζ + Complex.I * conjPoissonIntegral φ₁ ζ :=
    fun ζ hζ ↦ (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hφ₁ hζ).symm
  have hF₂_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      F₂ ζ = Complex.complexPoissonIntegral φ₂ ζ + Complex.I * conjPoissonIntegral φ₂ ζ :=
    fun ζ hζ ↦ (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hφ₂ hζ).symm
  have hF_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      F ζ = Complex.complexPoissonIntegral ψ_c ζ + Complex.I * conjPoissonIntegral ψ_c ζ := by
    intro ζ hζ
    have hP0 : Complex.complexPoissonIntegral φ₁ 0 - Complex.complexPoissonIntegral φ₂ 0 =
        Complex.complexPoissonIntegral ψ_c 0 := by
      rw [complexPoissonIntegral_zero hφ₁, complexPoissonIntegral_zero hφ₂,
        complexPoissonIntegral_zero hψc, ← integral_sub hφ₁ hφ₂]
      exact integral_congr_ae (Eventually.of_forall hφ_diff)
    have hC : boundaryRieszProj φ₁ ζ - boundaryRieszProj φ₂ ζ = boundaryRieszProj ψ_c ζ := by
      rw [← boundaryRieszProj_sub hφ₁ hφ₂ hζ]
      simp_rw [hφ_diff]
    dsimp [F, F₁, F₂]
    rw [show (-Complex.complexPoissonIntegral φ₁ 0 + 2 * boundaryRieszProj φ₁ ζ) -
          (-Complex.complexPoissonIntegral φ₂ 0 + 2 * boundaryRieszProj φ₂ ζ) =
        -(Complex.complexPoissonIntegral φ₁ 0 - Complex.complexPoissonIntegral φ₂ 0) +
          2 * (boundaryRieszProj φ₁ ζ - boundaryRieszProj φ₂ ζ) by ring,
      hP0, hC]
    exact (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hψc hζ).symm
  have hF₁_re : ∀ ζ ∈ ball (0 : ℂ) 1, 1 ≤ (F₁ ζ).re := fun ζ hζ ↦ by
    rw [hF₁_eq ζ hζ]
    have him : (conjPoissonIntegral φ₁ ζ).im = 0 :=
      im_conjPoissonIntegral_ofReal (hpos_int.fun_add (integrable_const 1)) hζ
    have hre := one_le_re_complexPoissonIntegral_add_one hpos_int (fun _ ↦ le_max_right _ _) hζ
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_sub, him, neg_zero, add_zero]
    exact hre
  have hF₂_re : ∀ ζ ∈ ball (0 : ℂ) 1, 1 ≤ (F₂ ζ).re := fun ζ hζ ↦ by
    rw [hF₂_eq ζ hζ]
    have him : (conjPoissonIntegral φ₂ ζ).im = 0 :=
      im_conjPoissonIntegral_ofReal (hneg_int.fun_add (integrable_const 1)) hζ
    have hre := one_le_re_complexPoissonIntegral_add_one hneg_int (fun _ ↦ le_max_right _ _) hζ
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      zero_sub, him, neg_zero, add_zero]
    exact hre
  have hF₁_diff : DifferentiableOn ℂ F₁ (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).add ((differentiableOn_boundaryRieszProj hφ₁).const_mul 2)
  have hF₂_diff : DifferentiableOn ℂ F₂ (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).add ((differentiableOn_boundaryRieszProj hφ₂).const_mul 2)
  let f₁ : ℂ → ℂ := fun w ↦ φ₁ w + Complex.I * circleHilbertTransform φ₁ w
  let f₂ : ℂ → ℂ := fun w ↦ φ₂ w + Complex.I * circleHilbertTransform φ₂ w
  let f : ℂ → ℂ := fun w ↦ ψ_c w + Complex.I * circleHilbertTransform ψ_c w
  have hf_int : Integrable f Complex.unitCircleMeasure :=
    hψc.fun_add (hHψ.const_mul Complex.I)
  have hae_im₁ : ∀ᵐ w ∂Complex.unitCircleMeasure, (circleHilbertTransform φ₁ w).im = 0 := by
    have hc := ae_circleHilbertTransform_conj hφ₁
    have hself : (fun w ↦ conj (φ₁ w)) = φ₁ := by ext w; simp [φ₁]
    rw [hself] at hc
    exact hc.mono fun w hw ↦ Complex.conj_eq_iff_im.mp hw.symm
  have hae_im₂ : ∀ᵐ w ∂Complex.unitCircleMeasure, (circleHilbertTransform φ₂ w).im = 0 := by
    have hc := ae_circleHilbertTransform_conj hφ₂
    have hself : (fun w ↦ conj (φ₂ w)) = φ₂ := by ext w; simp [φ₂]
    rw [hself] at hc
    exact hc.mono fun w hw ↦ Complex.conj_eq_iff_im.mp hw.symm
  have hae_re₁ : ∀ᵐ w ∂Complex.unitCircleMeasure, 1 ≤ (f₁ w).re := by
    filter_upwards [hae_im₁] with w him
    change 1 ≤ (((max (ψ w) 0 + 1 : ℝ) : ℂ) + Complex.I * circleHilbertTransform φ₁ w).re
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, him, neg_zero, add_zero]
    linarith [le_max_right (ψ w) 0]
  have hae_re₂ : ∀ᵐ w ∂Complex.unitCircleMeasure, 1 ≤ (f₂ w).re := by
    filter_upwards [hae_im₂] with w him
    change 1 ≤ (((max (-ψ w) 0 + 1 : ℝ) : ℂ) + Complex.I * circleHilbertTransform φ₂ w).re
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, him, neg_zero, add_zero]
    linarith [le_max_right (-ψ w) 0]
  have hae_F_lim : ∀ᵐ w ∂Complex.unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ F₁ ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f₁ w)) ∧
        Tendsto (fun r : ℝ ↦ F₂ ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f₂ w)) ∧
        Tendsto (fun r : ℝ ↦ F ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f w)) := by
    filter_upwards [ae_tendsto_complexPoissonIntegral_radial hφ₁,
      ae_tendsto_conjPoissonIntegral_radial hφ₁,
      ae_tendsto_complexPoissonIntegral_radial hφ₂,
      ae_tendsto_conjPoissonIntegral_radial hφ₂,
      ae_tendsto_complexPoissonIntegral_radial hψc,
      ae_tendsto_conjPoissonIntegral_radial hψc,
      Complex.ae_mem_unitCircleSet] with w hP₁ hQ₁ hP₂ hQ₂ hP hQ hw_mem
    rw [Complex.unitCircleSet_def] at hw_mem
    have hball_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hw_mem, mul_one,
        Complex.norm_of_nonneg hr0.le]
      exact hr1
    refine ⟨(hP₁.add (hQ₁.const_mul Complex.I)).congr'
        (hball_ev.mono fun r hr ↦ (hF₁_eq _ hr).symm),
      (hP₂.add (hQ₂.const_mul Complex.I)).congr'
        (hball_ev.mono fun r hr ↦ (hF₂_eq _ hr).symm),
      (hP.add (hQ.const_mul Complex.I)).congr'
        (hball_ev.mono fun r hr ↦ (hF_eq _ hr).symm)⟩
  let η : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp [η]; positivity
  let G : ℕ → ℂ → ℂ := fun n ζ ↦
    F ζ / ((1 + (η n : ℂ) * F₁ ζ) * (1 + (η n : ℂ) * F₂ ζ))
  let g_bdy : ℕ → ℂ → ℂ := fun n w ↦
    f w / ((1 + (η n : ℂ) * f₁ w) * (1 + (η n : ℂ) * f₂ w))
  have hG_bdd : ∀ (n : ℕ) {ζ : ℂ}, ζ ∈ ball (0 : ℂ) 1 → ‖G n ζ‖ ≤ 2 / η n := fun n {ζ} hζ ↦ by
    obtain ⟨hb1_1, hb1_η⟩ := norm_one_add_mul_ge (hη_pos n) (hF₁_re ζ hζ)
    obtain ⟨hb2_1, hb2_η⟩ := norm_one_add_mul_ge (hη_pos n) (hF₂_re ζ hζ)
    have hd1_pos : 0 < ‖1 + (η n : ℂ) * F₁ ζ‖ := zero_lt_one.trans_le hb1_1
    have hd2_pos : 0 < ‖1 + (η n : ℂ) * F₂ ζ‖ := zero_lt_one.trans_le hb2_1
    dsimp [G, F]
    rw [sub_div]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul]
    have ht1 : ‖F₁ ζ‖ / (‖1 + (η n : ℂ) * F₁ ζ‖ * ‖1 + (η n : ℂ) * F₂ ζ‖) ≤ 1 / η n := by
      rw [div_le_div_iff₀ (mul_pos hd1_pos hd2_pos) (hη_pos n)]
      nlinarith [norm_nonneg (F₁ ζ)]
    have ht2 : ‖F₂ ζ‖ / (‖1 + (η n : ℂ) * F₁ ζ‖ * ‖1 + (η n : ℂ) * F₂ ζ‖) ≤ 1 / η n := by
      rw [div_le_div_iff₀ (mul_pos hd1_pos hd2_pos) (hη_pos n)]
      nlinarith [norm_nonneg (F₂ ζ)]
    linarith [show 1 / η n + 1 / η n = 2 / η n by ring]
  have hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) (ball (0 : ℂ) 1) := fun n ↦ by
    refine (hF₁_diff.sub hF₂_diff).div
      (((differentiableOn_const 1).add (hF₁_diff.const_mul _)).mul
        ((differentiableOn_const 1).add (hF₂_diff.const_mul _))) ?_
    intro ζ hζ
    obtain ⟨hb1_1, _⟩ := norm_one_add_mul_ge (hη_pos n) (hF₁_re ζ hζ)
    obtain ⟨hb2_1, _⟩ := norm_one_add_mul_ge (hη_pos n) (hF₂_re ζ hζ)
    exact mul_ne_zero (norm_ne_zero_iff.mp (zero_lt_one.trans_le hb1_1).ne')
      (norm_ne_zero_iff.mp (zero_lt_one.trans_le hb2_1).ne')
  have hg_bdy_int : ∀ n : ℕ, Integrable (g_bdy n) Complex.unitCircleMeasure := fun n ↦ by
    have hm1 := aestronglyMeasurable_circleHilbertTransform hφ₁
    have hm2 := aestronglyMeasurable_circleHilbertTransform hφ₂
    have hmf₁ : AEStronglyMeasurable f₁ Complex.unitCircleMeasure :=
      hφ₁.aestronglyMeasurable.fun_add (hm1.const_mul Complex.I)
    have hmf₂ : AEStronglyMeasurable f₂ Complex.unitCircleMeasure :=
      hφ₂.aestronglyMeasurable.fun_add (hm2.const_mul Complex.I)
    have hden_meas : AEStronglyMeasurable
        (fun w ↦ ((1 + (η n : ℂ) * f₁ w) * (1 + (η n : ℂ) * f₂ w))⁻¹)
        Complex.unitCircleMeasure :=
      ((aestronglyMeasurable_const.fun_add (hmf₁.const_mul _)).fun_mul
        (aestronglyMeasurable_const.fun_add (hmf₂.const_mul _))).aemeasurable.fun_inv
          |>.aestronglyMeasurable
    refine hf_int.norm.mono' (hf_int.aestronglyMeasurable.fun_mul hden_meas |>.congr
      (Eventually.of_forall fun w ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [hae_re₁, hae_re₂] with w hr1 hr2
    obtain ⟨hb1, _⟩ := norm_one_add_mul_ge (hη_pos n) hr1
    obtain ⟨hb2, _⟩ := norm_one_add_mul_ge (hη_pos n) hr2
    dsimp [g_bdy]
    rw [norm_div, norm_mul]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hb1 hb2)
  have hG_eq_P : ∀ n : ℕ, G n z = Complex.complexPoissonIntegral (g_bdy n) z := fun n ↦ by
    let rad : ℕ → ℝ := fun k ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2)
    have hrad_mem : ∀ k : ℕ, rad k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
      dsimp [rad]
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hgt : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨sub_pos.mpr ((div_lt_one hpos).mpr hgt), sub_lt_self 1 (by positivity)⟩
    have hrad_lim : Tendsto rad atTop (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hrad_mem k).2⟩
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rad] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hEq_k : ∀ k : ℕ, G n ((rad k : ℂ) * z) =
        Complex.complexPoissonIntegral (fun w ↦ G n ((rad k : ℂ) * w)) z := fun k ↦ by
      have hk0 := (hrad_mem k).1
      have hk1 := (hrad_mem k).2
      have hdil_an : AnalyticOnNhd ℂ (fun ζ ↦ G n ((rad k : ℂ) * ζ)) (ball (0 : ℂ) 1) := by
        refine ((hG_diff n).analyticOnNhd isOpen_ball).comp
          (analyticOnNhd_const.mul analyticOnNhd_id) fun ζ hζ ↦ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hk0.le]
        exact (mul_le_of_le_one_right hk0.le (mem_ball_zero_iff.mp hζ).le).trans_lt hk1
      have hdil_harm : InnerProductSpace.HarmonicOnNhd
          (fun ζ ↦ G n ((rad k : ℂ) * ζ)) (ball (0 : ℂ) 1) := by
        have h := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hdil_an
          (analyticOnNhd_const (v := (0 : ℂ)))
        simpa using h
      have hdil_cont : ContinuousOn (fun ζ ↦ G n ((rad k : ℂ) * ζ)) (closedBall (0 : ℂ) 1) := by
        refine (hG_diff n).continuousOn.comp
          (continuous_const.mul continuous_id).continuousOn fun ζ hζ ↦ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hk0.le]
        exact (mul_le_of_le_one_right hk0.le (mem_closedBall_zero_iff.mp hζ)).trans_lt hk1
      exact eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn
        hdil_harm hdil_cont (ball_subset_closedBall hz)
    have hL_lim : Tendsto (fun k : ℕ ↦ G n ((rad k : ℂ) * z)) atTop (𝓝 (G n z)) := by
      have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * z) :=
        Complex.continuous_ofReal.mul continuous_const
      have h1 : Tendsto (fun k : ℕ ↦ (rad k : ℂ) * z) atTop (𝓝 z) := by
        have ht := (hc.tendsto 1).comp (hrad_lim.mono_right nhdsWithin_le_nhds)
        rwa [Complex.ofReal_one, one_mul] at ht
      exact ((((hG_diff n).analyticOnNhd isOpen_ball) z hz).continuousAt.tendsto).comp h1
    have hK_cont := continuous_poissonKernel_toUnitCircle hz
    obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
    have hR_lim : Tendsto
        (fun k : ℕ ↦ Complex.complexPoissonIntegral (fun w ↦ G n ((rad k : ℂ) * w)) z)
        atTop (𝓝 (Complex.complexPoissonIntegral (g_bdy n) z)) := by
      have hcongr_k : ∀ k : ℕ,
          Complex.complexPoissonIntegral (fun w ↦ G n ((rad k : ℂ) * w)) z =
            ∫ s : UnitAddCircle,
              (poissonKernel 0 z (toUnitCircle s) : ℂ) * G n ((rad k : ℂ) * toUnitCircle s) :=
        fun k ↦ by
          have hint_k : Integrable (fun w ↦ G n ((rad k : ℂ) * w)) Complex.unitCircleMeasure :=
            (memLp_radial_slice_of_continuousOn (p := 1) (hG_diff n).continuousOn
              (hrad_mem k).1.le (hrad_mem k).2).integrable le_rfl
          rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hint_k hz,
            integral_unitCircleMeasure_eq_unitAddCircle]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
      have hcongr_lim : Complex.complexPoissonIntegral (g_bdy n) z =
          ∫ s : UnitAddCircle,
            (poissonKernel 0 z (toUnitCircle s) : ℂ) * g_bdy n (toUnitCircle s) := by
        rw [complexPoissonIntegral_eq_integral_unitCircleMeasure (hg_bdy_int n) hz,
          integral_unitCircleMeasure_eq_unitAddCircle]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
      simp_rw [hcongr_k, hcongr_lim]
      refine tendsto_integral_of_dominated_convergence
        (fun _ : UnitAddCircle ↦ MK * (2 / η n))
        (fun k ↦ ?_) (integrable_const _) (fun k ↦ Eventually.of_forall fun s ↦ ?_) ?_
      · have hcont_s : Continuous (fun s : UnitAddCircle ↦
            G n ((rad k : ℂ) * toUnitCircle s)) :=
          (hG_diff n).continuousOn.comp_continuous
            (continuous_const.mul continuous_toUnitCircle)
            (mul_toUnitCircle_mem_ball (hrad_mem k).1.le (hrad_mem k).2)
        exact ((Complex.continuous_ofReal.comp hK_cont).mul hcont_s).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hMK s (mem_univ s))
          (hG_bdd n (mul_toUnitCircle_mem_ball (hrad_mem k).1.le (hrad_mem k).2 s))
          (norm_nonneg _) ((norm_nonneg _).trans (hMK s (mem_univ s)))
      · filter_upwards [ae_unitCircleMeasure_iff_unitAddCircle
            (P := fun w ↦ Tendsto (fun r : ℝ ↦ F₁ ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f₁ w)) ∧
              Tendsto (fun r : ℝ ↦ F₂ ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f₂ w)) ∧
              Tendsto (fun r : ℝ ↦ F ((r : ℂ) * w)) (𝓝[<] (1 : ℝ)) (𝓝 (f w))) |>.mp hae_F_lim,
          ae_unitCircleMeasure_iff_unitAddCircle (P := fun w ↦ 1 ≤ (f₁ w).re) |>.mp hae_re₁,
          ae_unitCircleMeasure_iff_unitAddCircle (P := fun w ↦ 1 ≤ (f₂ w).re) |>.mp hae_re₂]
          with s ⟨ht1, ht2, htF⟩ hr1 hr2
        obtain ⟨hb1, _⟩ := norm_one_add_mul_ge (hη_pos n) hr1
        obtain ⟨hb2, _⟩ := norm_one_add_mul_ge (hη_pos n) hr2
        have hden_ne : (1 + (η n : ℂ) * f₁ (toUnitCircle s)) *
            (1 + (η n : ℂ) * f₂ (toUnitCircle s)) ≠ 0 :=
          mul_ne_zero (norm_ne_zero_iff.mp (zero_lt_one.trans_le hb1).ne')
            (norm_ne_zero_iff.mp (zero_lt_one.trans_le hb2).ne')
        have hGs : Tendsto (fun k : ℕ ↦ G n ((rad k : ℂ) * toUnitCircle s))
            atTop (𝓝 (g_bdy n (toUnitCircle s))) :=
          (htF.comp hrad_lim).div
            (((tendsto_const_nhds.add ((ht1.comp hrad_lim).const_mul _))).mul
              (tendsto_const_nhds.add ((ht2.comp hrad_lim).const_mul _))) hden_ne
        exact hGs.const_mul _
    exact tendsto_nhds_unique hL_lim (hR_lim.congr fun k ↦ (hEq_k k).symm)
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hη_lim_c : Tendsto (fun n : ℕ ↦ (η n : ℂ)) atTop (𝓝 0) := by
    have ht := (Complex.continuous_ofReal.tendsto 0).comp hη_lim
    rw [Complex.ofReal_zero] at ht
    exact ht.congr fun _ ↦ rfl
  have hGn_z : Tendsto (fun n : ℕ ↦ G n z) atTop (𝓝 (F z)) := by
    have hd : Tendsto
        (fun n : ℕ ↦ (1 + (η n : ℂ) * F₁ z) * (1 + (η n : ℂ) * F₂ z)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 + (η n : ℂ) * F₁ z) atTop (𝓝 (1 + 0 * F₁ z)) :=
        (tendsto_const_nhds (x := (1 : ℂ))).add (hη_lim_c.mul_const (F₁ z))
      have h2 : Tendsto (fun n : ℕ ↦ 1 + (η n : ℂ) * F₂ z) atTop (𝓝 (1 + 0 * F₂ z)) :=
        (tendsto_const_nhds (x := (1 : ℂ))).add (hη_lim_c.mul_const (F₂ z))
      simpa using h1.mul h2
    have hdiv := (tendsto_const_nhds (x := F z)).div hd one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hK_cont := continuous_poissonKernel_toUnitCircle hz
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hPn_z : Tendsto (fun n : ℕ ↦ Complex.complexPoissonIntegral (g_bdy n) z)
      atTop (𝓝 (Complex.complexPoissonIntegral f z)) := by
    have hcongr_n : ∀ n : ℕ, Complex.complexPoissonIntegral (g_bdy n) z =
        ∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) * g_bdy n (toUnitCircle s) := fun n ↦ by
      rw [complexPoissonIntegral_eq_integral_unitCircleMeasure (hg_bdy_int n) hz,
        integral_unitCircleMeasure_eq_unitAddCircle]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
    have hcongr_f : Complex.complexPoissonIntegral f z =
        ∫ s : UnitAddCircle,
          (poissonKernel 0 z (toUnitCircle s) : ℂ) * f (toUnitCircle s) := by
      rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hf_int hz,
        integral_unitCircleMeasure_eq_unitAddCircle]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [unitPoissonKernel_mul_conj (toUnitCircle_mem_sphere s)]
    simp_rw [hcongr_n, hcongr_f]
    have hf_u_int := integrable_unitCircleMeasure_iff_unitAddCircle.mp hf_int
    refine tendsto_integral_of_dominated_convergence
      (fun s : UnitAddCircle ↦ MK * ‖f (toUnitCircle s)‖)
      (fun n ↦ ((Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable).fun_mul
        (integrable_unitCircleMeasure_iff_unitAddCircle.mp (hg_bdy_int n)).aestronglyMeasurable)
      (hf_u_int.norm.const_mul MK)
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_unitCircleMeasure_iff_unitAddCircle
          (P := fun w ↦ 1 ≤ (f₁ w).re) |>.mp hae_re₁,
        ae_unitCircleMeasure_iff_unitAddCircle
          (P := fun w ↦ 1 ≤ (f₂ w).re) |>.mp hae_re₂] with s hr1 hr2
      obtain ⟨hb1, _⟩ := norm_one_add_mul_ge (hη_pos n) hr1
      obtain ⟨hb2, _⟩ := norm_one_add_mul_ge (hη_pos n) hr2
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hMK s (mem_univ s)) ?_ (norm_nonneg _)
        ((norm_nonneg _).trans (hMK s (mem_univ s)))
      dsimp [g_bdy]
      rw [norm_div, norm_mul]
      exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hb1 hb2)
    · filter_upwards with s
      have hd : Tendsto
          (fun n : ℕ ↦ (1 + (η n : ℂ) * f₁ (toUnitCircle s)) *
            (1 + (η n : ℂ) * f₂ (toUnitCircle s))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 + (η n : ℂ) * f₁ (toUnitCircle s))
            atTop (𝓝 (1 + 0 * f₁ (toUnitCircle s))) :=
          (tendsto_const_nhds (x := (1 : ℂ))).add (hη_lim_c.mul_const (f₁ (toUnitCircle s)))
        have h2 : Tendsto (fun n : ℕ ↦ 1 + (η n : ℂ) * f₂ (toUnitCircle s))
            atTop (𝓝 (1 + 0 * f₂ (toUnitCircle s))) :=
          (tendsto_const_nhds (x := (1 : ℂ))).add (hη_lim_c.mul_const (f₂ (toUnitCircle s)))
        simpa using h1.mul h2
      have hg_s : Tendsto (fun n : ℕ ↦ g_bdy n (toUnitCircle s))
          atTop (𝓝 (f (toUnitCircle s))) := by
        have hdiv := (tendsto_const_nhds (x := f (toUnitCircle s))).div hd one_ne_zero
        rw [div_one] at hdiv
        exact hdiv.congr fun _ ↦ rfl
      exact hg_s.const_mul _
  have hF_eq_Pf : F z = Complex.complexPoissonIntegral f z :=
    tendsto_nhds_unique hGn_z (hPn_z.congr fun n ↦ (hG_eq_P n).symm)
  rw [hF_eq z hz, show f = fun w ↦ ψ_c w + Complex.I * circleHilbertTransform ψ_c w from rfl,
    complexPoissonIntegral_add hψc (hHψ.const_mul Complex.I) hz,
    complexPoissonIntegral_const_mul Complex.I hHψ hz] at hF_eq_Pf
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -hF_eq_Pf)

/-- **Theorem A** (`main.tex:439-442`, citing Mashreghi): if $\phi \in L^1(\mathbb{T})$ and its
Hilbert transform $H(\phi) = \tilde{\phi}$ also belongs to $L^1(\mathbb{T})$, then
$P[H(\phi)](z) = \tilde{P}[\phi](z)$ for all $z \in \mathbb{D}$. -/
theorem mashreghi_theoremA {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure)
    (hHφ : Integrable (circleHilbertTransform φ) Complex.unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral (circleHilbertTransform φ) z =
      conjPoissonIntegral φ z := by
  let φ_re : ℂ → ℝ := fun w ↦ (φ w).re
  let φ_im : ℂ → ℝ := fun w ↦ (φ w).im
  have hre_int : Integrable φ_re Complex.unitCircleMeasure := Complex.reCLM.integrable_comp hφ
  have him_int : Integrable φ_im Complex.unitCircleMeasure := Complex.imCLM.integrable_comp hφ
  have hφc : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  have hHφc : Integrable (fun w ↦ conj (circleHilbertTransform φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hHφ
  have hre_eq : (fun w ↦ (φ_re w : ℂ)) = fun w ↦ (2⁻¹ : ℂ) * (φ w + conj (φ w)) := by
    ext w
    apply Complex.ext
    · simp [φ_re]; ring
    · simp [φ_re]
  have him_eq : (fun w ↦ (φ_im w : ℂ)) = fun w ↦ (-Complex.I * 2⁻¹) * (φ w - conj (φ w)) := by
    ext w
    apply Complex.ext
    · simp [φ_im]; ring
    · simp [φ_im]
  have hae_Hre : circleHilbertTransform (fun w ↦ (φ_re w : ℂ)) =ᵐ[Complex.unitCircleMeasure]
      fun w ↦ (2⁻¹ : ℂ) * (circleHilbertTransform φ w + conj (circleHilbertTransform φ w)) := by
    rw [hre_eq]
    refine (ae_circleHilbertTransform_const_mul (2⁻¹ : ℂ) (hφ.fun_add hφc)).trans ?_
    filter_upwards [ae_circleHilbertTransform_add hφ hφc,
      ae_circleHilbertTransform_conj hφ] with w hw_add hw_conj
    rw [hw_add, hw_conj]
  have hae_Him : circleHilbertTransform (fun w ↦ (φ_im w : ℂ)) =ᵐ[Complex.unitCircleMeasure]
      fun w ↦ (-Complex.I * 2⁻¹) *
        (circleHilbertTransform φ w - conj (circleHilbertTransform φ w)) := by
    have hsub_eq : (fun w ↦ (-Complex.I * 2⁻¹) * (φ w - conj (φ w))) =
        fun w ↦ (-Complex.I * 2⁻¹) * (φ w + (-1 : ℂ) * conj (φ w)) := by
      ext w; ring
    rw [him_eq, hsub_eq]
    refine (ae_circleHilbertTransform_const_mul (-Complex.I * 2⁻¹)
      (hφ.fun_add (hφc.const_mul (-1)))).trans ?_
    filter_upwards [ae_circleHilbertTransform_add hφ (hφc.const_mul (-1)),
      ae_circleHilbertTransform_const_mul (-1 : ℂ) hφc,
      ae_circleHilbertTransform_conj hφ] with w hw_add hw_neg hw_conj
    rw [hw_add, hw_neg, hw_conj]
    ring
  have hHre_int : Integrable (circleHilbertTransform (fun w ↦ (φ_re w : ℂ)))
      Complex.unitCircleMeasure :=
    ((hHφ.fun_add hHφc).const_mul (2⁻¹ : ℂ)).congr hae_Hre.symm
  have hHim_int : Integrable (circleHilbertTransform (fun w ↦ (φ_im w : ℂ)))
      Complex.unitCircleMeasure :=
    ((hHφ.sub hHφc).const_mul (-Complex.I * 2⁻¹)).congr hae_Him.symm
  have hA_re := mashreghi_theoremA_real hre_int hHre_int hz
  have hA_im := mashreghi_theoremA_real him_int hHim_int hz
  have hφ_split : φ = fun w ↦ (φ_re w : ℂ) + Complex.I * (φ_im w : ℂ) := by
    ext w
    dsimp [φ_re, φ_im]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hre_c_int : Integrable (fun w ↦ (φ_re w : ℂ)) Complex.unitCircleMeasure :=
    hre_int.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hre_int.aestronglyMeasurable) (Eventually.of_forall fun w ↦ by rw [Complex.norm_real])
  have him_c_int : Integrable (fun w ↦ (φ_im w : ℂ)) Complex.unitCircleMeasure :=
    him_int.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable
      him_int.aestronglyMeasurable) (Eventually.of_forall fun w ↦ by rw [Complex.norm_real])
  have hae_Hsplit : circleHilbertTransform φ =ᵐ[Complex.unitCircleMeasure]
      fun w ↦ circleHilbertTransform (fun ζ ↦ (φ_re ζ : ℂ)) w +
        Complex.I * circleHilbertTransform (fun ζ ↦ (φ_im ζ : ℂ)) w := by
    conv_lhs => rw [hφ_split]
    refine (ae_circleHilbertTransform_add hre_c_int (him_c_int.const_mul Complex.I)).trans ?_
    filter_upwards [ae_circleHilbertTransform_const_mul Complex.I him_c_int] with w hw
    rw [hw]
  rw [complexPoissonIntegral_congr_ae hHφ hae_Hsplit hz,
    complexPoissonIntegral_add hHre_int (hHim_int.const_mul Complex.I) hz,
    complexPoissonIntegral_const_mul Complex.I hHim_int hz, hA_re, hA_im]
  conv_rhs => rw [hφ_split]
  rw [conjPoissonIntegral_add hre_c_int (him_c_int.const_mul Complex.I) hz,
    conjPoissonIntegral_const_mul Complex.I _]

end Papers.arxiv_2302_09623
