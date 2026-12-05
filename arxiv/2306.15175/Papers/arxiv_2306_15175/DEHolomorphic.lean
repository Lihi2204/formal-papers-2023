module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15175.DEStripBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Analytic Continuation of the Double-Exponential Transformation

This module defines the branch-cut-free analytic continuation `deTransformHol` of the
Double-Exponential conformal map on the open strip `stripDomain (Real.pi / 2)`, proves its
holomorphy, and establishes the corresponding logarithmic, strip-kernel, boundary-weight, and
Hölder decay estimates on `deDomainHol d`, all under standard Lean axioms:

* Definition `deTransformHol` and image domain `deDomainHol` with real-axis compatibility
  (`deTransformHol_ofReal`, `ofReal_mem_deDomainHol`).
* Exponential identities (`exp_neg_deTransformHol`, `one_sub_exp_neg_deTransformHol`),
  non-vanishing (`deTransformHol_ne_zero`), and holomorphy (`differentiableOn_deTransformHol`,
  `differentiableOn_deTransformHol_strip`).
* Logarithmic bound (`norm_deTransformHol_le`), uniform strip bounds
  (`norm_exp_neg_le_of_mem_deDomainHol`, `norm_one_sub_exp_neg_le_of_mem_deDomainHol`),
  boundary-weight bounds (`norm_inv_deTransformHol_mul_inv_one_add_exp_neg_pi_sinh_le`,
  `norm_one_sub_exp_neg_le_of_mem_deDomainHol_maki`), and Hölder boundary-subtraction estimate
  (`boundarySub_bound_of_mem_deDomainHol`).
-/

public section

open Complex Real Set Filter Topology

namespace Papers.arxiv_2306_15175

/-! ### 1. Definition and Basic Identities -/

/-- Branch-cut-free analytic continuation of the Double-Exponential transformation on
`stripDomain (Real.pi / 2)`. -/
noncomputable def deTransformHol (ζ : ℂ) : ℂ :=
  if ζ.re ≤ 0 then
    Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))
  else
    (Real.pi : ℂ) * Complex.sinh ζ +
      Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))

/-- Definitional expansion of `deTransformHol`. -/
theorem deTransformHol_def (ζ : ℂ) :
    deTransformHol ζ =
      if ζ.re ≤ 0 then
        Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))
      else
        (Real.pi : ℂ) * Complex.sinh ζ +
          Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))) := by
  rfl

/-- Evaluation of `deTransformHol` in the closed left half-plane `ζ.re ≤ 0`. -/
theorem deTransformHol_eq_of_re_nonpos {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    deTransformHol ζ = Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ)) := by
  rw [deTransformHol_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hζ)]

/-- Evaluation of `deTransformHol` in the open right half-plane `0 < ζ.re`. -/
theorem deTransformHol_eq_of_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) :
    deTransformHol ζ =
      (Real.pi : ℂ) * Complex.sinh ζ +
        Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))) := by
  rw [deTransformHol_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hζ h)]

/-- Image domain `deTransformHol '' stripDomain d` in `ℂ`. -/
noncomputable def deDomainHol (d : ℝ) : Set ℂ :=
  deTransformHol '' stripDomain d

/-- Membership characterization for `deDomainHol`. -/
@[simp, grind =]
theorem mem_deDomainHol_iff {d : ℝ} {z : ℂ} :
    z ∈ deDomainHol d ↔ ∃ ζ ∈ stripDomain d, deTransformHol ζ = z := by
  rfl

/-- Compatibility of `deTransformHol` and `deTransform` on real arguments. -/
@[simp, grind =]
theorem deTransformHol_ofReal (x : ℝ) : deTransformHol (x : ℂ) = (deTransform x : ℂ) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deTransformHol_eq_of_re_nonpos (by simpa using hx)]
    exact deTransformC_ofReal x
  · rw [deTransformHol_eq_of_re_pos (by simpa using hx)]
    have hpos1 : (0 : ℝ) < 1 + Real.exp (-(Real.pi * Real.sinh x)) := by positivity
    have hid : 1 + Real.exp (Real.pi * Real.sinh x) =
        Real.exp (Real.pi * Real.sinh x) * (1 + Real.exp (-(Real.pi * Real.sinh x))) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    have hreal :
        Real.pi * Real.sinh x + Real.log (1 + Real.exp (-(Real.pi * Real.sinh x))) =
          deTransform x := by
      rw [deTransform_def, hid, Real.log_mul (Real.exp_pos _).ne' hpos1.ne', Real.log_exp]
    rw [← hreal]
    push_cast
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_log hpos1.le]

/-- Every positive real number belongs to `deDomainHol d` whenever `0 < d`. -/
theorem ofReal_mem_deDomainHol {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    (t : ℂ) ∈ deDomainHol d := by
  refine ⟨(deInv t : ℂ), ?_, ?_⟩
  · rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]
    exact hd
  · rw [deTransformHol_ofReal, deTransform_deInv ht]

/-! ### 2. Slit-Plane Membership, Exponential Identities, and Holomorphy -/

private theorem sinh_add_mul_I (x y : ℝ) :
    Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private theorem pi_mul_sinh_eq (ζ : ℂ) :
    (Real.pi : ℂ) * Complex.sinh ζ =
      ((Real.pi * Real.sinh ζ.re * Real.cos ζ.im : ℝ) : ℂ) +
        ((Real.pi * Real.cosh ζ.re * Real.sin ζ.im : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im ζ, sinh_add_mul_I]
  push_cast; ring

private theorem pi_mul_sinh_re (ζ : ℂ) :
    ((Real.pi : ℂ) * Complex.sinh ζ).re = Real.pi * Real.sinh ζ.re * Real.cos ζ.im := by
  rw [pi_mul_sinh_eq]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
    add_zero]

private theorem pi_mul_sinh_im (ζ : ℂ) :
    ((Real.pi : ℂ) * Complex.sinh ζ).im = Real.pi * Real.cosh ζ.re * Real.sin ζ.im := by
  rw [pi_mul_sinh_eq]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
    add_zero]

private theorem abs_sin_lt_one_of_abs_lt {y : ℝ} (hy : |y| < Real.pi / 2) :
    |Real.sin y| < 1 := by
  have hcosy : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  have hsq : Real.sin y ^ 2 < 1 := by nlinarith only [Real.sin_sq_add_cos_sq y, sq_pos_of_pos hcosy]
  nlinarith only [hsq, sq_abs (Real.sin y), abs_nonneg (Real.sin y)]

private theorem one_add_exp_pi_sinh_re_pos_of_nonpos {ζ : ℂ} (hre : ζ.re ≤ 0)
    (him : |ζ.im| < Real.pi / 2) :
    0 < (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ)).re := by
  rw [Complex.add_re, Complex.one_re, Complex.exp_re, pi_mul_sinh_re, pi_mul_sinh_im]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosy : 0 < Real.cos ζ.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp him], by linarith [abs_lt.mp him]⟩
  rcases lt_or_eq_of_le hre with hlt | heq
  · have hneg : Real.pi * Real.sinh ζ.re * Real.cos ζ.im < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpi (Real.sinh_neg_iff.mpr hlt)) hcosy
    have hexp_lt : Real.exp (Real.pi * Real.sinh ζ.re * Real.cos ζ.im) < 1 :=
      Real.exp_lt_one_iff.mpr hneg
    nlinarith only [hexp_lt, Real.neg_one_le_cos (Real.pi * Real.cosh ζ.re * Real.sin ζ.im),
      Real.exp_pos (Real.pi * Real.sinh ζ.re * Real.cos ζ.im)]
  · rw [heq, Real.sinh_zero, mul_zero, zero_mul, Real.exp_zero, one_mul, Real.cosh_zero, mul_one]
    have hsy_lt : |Real.sin ζ.im| < 1 := abs_sin_lt_one_of_abs_lt him
    have hθ_abs : |Real.pi * Real.sin ζ.im / 2| < Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hpi, hsy_lt]
    have hcos_half : 0 < Real.cos (Real.pi * Real.sin ζ.im / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hθ_abs], by linarith [abs_lt.mp hθ_abs]⟩
    have h2 := Real.cos_two_mul (Real.pi * Real.sin ζ.im / 2)
    rw [show 2 * (Real.pi * Real.sin ζ.im / 2) = Real.pi * Real.sin ζ.im by ring] at h2
    nlinarith only [h2, sq_pos_of_pos hcos_half]

private theorem one_add_exp_neg_pi_sinh_re_pos_of_nonneg {ζ : ℂ} (hre : 0 ≤ ζ.re)
    (him : |ζ.im| < Real.pi / 2) :
    0 < (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))).re := by
  have h := one_add_exp_pi_sinh_re_pos_of_nonpos (ζ := -ζ) (by simpa using neg_nonpos.mpr hre)
    (by simpa using him)
  rwa [Complex.sinh_neg, mul_neg] at h

private theorem ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz

private theorem one_add_exp_pi_sinh_ne_zero {ζ : ℂ} (him : |ζ.im| < Real.pi / 2) :
    1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) ≠ 0 := by
  rcases le_or_gt ζ.re 0 with hre | hre
  · exact ne_zero_of_re_pos (one_add_exp_pi_sinh_re_pos_of_nonpos hre him)
  · have hpos := ne_zero_of_re_pos (one_add_exp_neg_pi_sinh_re_pos_of_nonneg hre.le him)
    have hid : 1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) =
        Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) *
          (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))) := by
      rw [mul_add, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, add_comm]
    rw [hid]
    exact mul_ne_zero (Complex.exp_ne_zero _) hpos

private theorem one_add_exp_neg_pi_sinh_ne_zero {ζ : ℂ} (him : |ζ.im| < Real.pi / 2) :
    1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)) ≠ 0 := by
  have h := one_add_exp_pi_sinh_ne_zero (ζ := -ζ) (by simpa using him)
  rwa [Complex.sinh_neg, mul_neg] at h

/-- Exponential identity `exp(-deTransformHol ζ) = (1 + exp(π * sinh ζ))⁻¹` on
`stripDomain (π / 2)`. -/
theorem exp_neg_deTransformHol {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    Complex.exp (-deTransformHol ζ) = (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))⁻¹ := by
  rcases le_or_gt ζ.re 0 with hre | hre
  · rw [deTransformHol_eq_of_re_nonpos hre, Complex.exp_neg,
      Complex.exp_log (one_add_exp_pi_sinh_ne_zero hζ)]
  · rw [deTransformHol_eq_of_re_pos hre, neg_add, Complex.exp_add,
      Complex.exp_neg (Complex.log _), Complex.exp_log (one_add_exp_neg_pi_sinh_ne_zero hζ),
      Complex.exp_neg]
    rw [← mul_inv, mul_add, mul_one, mul_inv_cancel₀ (Complex.exp_ne_zero _), add_comm]

/-- Complementary exponential identity `1 - exp(-deTransformHol ζ) = (1 + exp(-π * sinh ζ))⁻¹`
on `stripDomain (π / 2)`. -/
theorem one_sub_exp_neg_deTransformHol {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    1 - Complex.exp (-deTransformHol ζ) =
      (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))⁻¹ := by
  rw [exp_neg_deTransformHol hζ]
  exact one_sub_inv_one_add_exp _ (one_add_exp_pi_sinh_ne_zero hζ)

/-- Non-vanishing of `deTransformHol ζ` on `stripDomain (π / 2)`. -/
theorem deTransformHol_ne_zero {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) : deTransformHol ζ ≠ 0 := by
  intro h0
  have hexp := exp_neg_deTransformHol hζ
  rw [h0, neg_zero, Complex.exp_zero] at hexp
  have h1 : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) = 1 := by
    simpa using congrArg Inv.inv hexp.symm
  have h2 : Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) = 0 := by linear_combination h1
  exact Complex.exp_ne_zero _ h2

private theorem abs_log_im_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |(Complex.log z).im| < Real.pi / 2 := by
  rw [Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

private theorem differentiableAt_deTransformHol {ζ₀ : ℂ} (hζ₀ : |ζ₀.im| < Real.pi / 2) :
    DifferentiableAt ℂ deTransformHol ζ₀ := by
  let f₁ : ℂ → ℂ := fun ζ ↦ Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))
  let f₂ : ℂ → ℂ := fun ζ ↦
    (Real.pi : ℂ) * Complex.sinh ζ +
      Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))
  have hf₁_diff : ∀ {ζ : ℂ},
      (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ)) ∈ Complex.slitPlane →
      DifferentiableAt ℂ f₁ ζ := by
    intro ζ hsp
    have hinner : DifferentiableAt ℂ
        (fun z : ℂ ↦ 1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh z)) ζ := by
      fun_prop
    exact (Complex.differentiableAt_log hsp).comp ζ hinner
  have hf₂_diff : ∀ {ζ : ℂ},
      (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))) ∈ Complex.slitPlane →
      DifferentiableAt ℂ f₂ ζ := by
    intro ζ hsp
    have hinner : DifferentiableAt ℂ
        (fun z : ℂ ↦ 1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh z))) ζ := by
      fun_prop
    have hlog : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh z)))) ζ :=
      DifferentiableAt.comp (g := Complex.log) ζ (Complex.differentiableAt_log hsp) hinner
    dsimp only [f₂]
    exact ((Complex.differentiable_sinh.differentiableAt).const_mul (Real.pi : ℂ)).add hlog
  rcases lt_trichotomy ζ₀.re 0 with hlt | heq | hgt
  · have hU : {ζ : ℂ | ζ.re < 0} ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_re continuous_const).mem_nhds hlt
    refine (hf₁_diff (Complex.mem_slitPlane_iff.mpr
      (Or.inl (one_add_exp_pi_sinh_re_pos_of_nonpos hlt.le hζ₀)))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem hU fun ζ hζ ↦ deTransformHol_eq_of_re_nonpos hζ.le
  · have hU1 : {ζ : ℂ | |((Real.pi : ℂ) * Complex.sinh ζ).im| < Real.pi} ∈ 𝓝 ζ₀ := by
      refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
      change |((Real.pi : ℂ) * Complex.sinh ζ₀).im| < Real.pi
      rw [pi_mul_sinh_im, heq, Real.cosh_zero, mul_one, abs_mul, abs_of_pos Real.pi_pos]
      have hsy := abs_sin_lt_one_of_abs_lt hζ₀
      nlinarith only [Real.pi_pos, hsy]
    have hU2 : {ζ : ℂ | 0 < (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ)).re} ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (one_add_exp_pi_sinh_re_pos_of_nonpos heq.le hζ₀)
    have hU3 : {ζ : ℂ | 0 < (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))).re} ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (one_add_exp_neg_pi_sinh_re_pos_of_nonneg heq.ge hζ₀)
    have hU : ∀ᶠ ζ in 𝓝 ζ₀,
        |((Real.pi : ℂ) * Complex.sinh ζ).im| < Real.pi ∧
          0 < (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ)).re ∧
          0 < (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))).re :=
      Filter.inter_mem hU1 (Filter.inter_mem hU2 hU3)
    refine (hf₁_diff (Complex.mem_slitPlane_iff.mpr
      (Or.inl (one_add_exp_pi_sinh_re_pos_of_nonpos heq.le hζ₀)))).congr_of_eventuallyEq ?_
    filter_upwards [hU] with ζ ⟨hw_im, hre1, hre2⟩
    rcases le_or_gt ζ.re 0 with hle | hgt'
    · exact deTransformHol_eq_of_re_nonpos hle
    · rw [deTransformHol_eq_of_re_pos hgt']
      let w : ℂ := (Real.pi : ℂ) * Complex.sinh ζ
      let d : ℂ := Complex.log (1 + Complex.exp w) - (w + Complex.log (1 + Complex.exp (-w)))
      have hne1 : 1 + Complex.exp w ≠ 0 := ne_zero_of_re_pos hre1
      have hne2 : 1 + Complex.exp (-w) ≠ 0 := ne_zero_of_re_pos hre2
      have hexp_d : Complex.exp d = 1 := by
        dsimp [d]
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hne1, Complex.exp_log hne2]
        have hid : 1 + Complex.exp w = Complex.exp w * (1 + Complex.exp (-w)) := by
          rw [mul_add, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, add_comm]
        rw [hid]
        exact div_self (mul_ne_zero (Complex.exp_ne_zero w) hne2)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_d
      have hdim_lt : |d.im| < 2 * Real.pi := by
        have h1 := abs_log_im_lt_pi_div_two_of_re_pos hre1
        have h2 := abs_log_im_lt_pi_div_two_of_re_pos hre2
        dsimp [d]
        have htri1 : |(Complex.log (1 + Complex.exp w)).im -
            (w.im + (Complex.log (1 + Complex.exp (-w))).im)| ≤
            |(Complex.log (1 + Complex.exp w)).im| +
              |w.im + (Complex.log (1 + Complex.exp (-w))).im| := abs_sub _ _
        have htri2 : |w.im + (Complex.log (1 + Complex.exp (-w))).im| ≤
            |w.im| + |(Complex.log (1 + Complex.exp (-w))).im| := abs_add_le _ _
        linarith
      have hk_eq : d.im = (k : ℝ) * (2 * Real.pi) := by
        rw [hk]
        simp [mul_assoc]
      have hk_abs : |(k : ℝ)| < 1 := by
        rw [hk_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdim_lt
        nlinarith only [hdim_lt, Real.pi_pos]
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact (sub_eq_zero.mp hk).symm
  · have hU : {ζ : ℂ | 0 < ζ.re} ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_const continuous_re).mem_nhds hgt
    refine (hf₂_diff (Complex.mem_slitPlane_iff.mpr
      (Or.inl (one_add_exp_neg_pi_sinh_re_pos_of_nonneg hgt.le hζ₀)))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem hU fun ζ hζ ↦ deTransformHol_eq_of_re_pos hζ

/-- Holomorphy of `deTransformHol` on `stripDomain (Real.pi / 2)`. -/
theorem differentiableOn_deTransformHol :
    DifferentiableOn ℂ deTransformHol (stripDomain (Real.pi / 2)) :=
  fun _ hζ ↦ (differentiableAt_deTransformHol hζ).differentiableWithinAt

/-- Holomorphy of `deTransformHol` on `stripDomain d` for any `d ≤ Real.pi / 2`. -/
theorem differentiableOn_deTransformHol_strip {d : ℝ} (hd : d ≤ Real.pi / 2) :
    DifferentiableOn ℂ deTransformHol (stripDomain d) :=
  differentiableOn_deTransformHol.mono fun _ hζ ↦ lt_of_lt_of_le hζ hd

/-! ### 3. Logarithmic Bound on `stripDomain (π / 2)` -/

private theorem norm_sinh_add_mul_I_le (x y : ℝ) :
    ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.cosh x := by
  have hsq : ‖Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ Real.cosh x ^ 2 := by
    rw [sinh_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith only [Real.cos_sq_add_sin_sq y, Real.cosh_sq_sub_sinh_sq x,
      sq_nonneg (Real.sin y), sq_nonneg (Real.sinh x)]
  nlinarith only [hsq, norm_nonneg (Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)), Real.cosh_pos x]

private theorem norm_deTransformHol_le_of_pos_small {x y : ℝ} (hx : 0 < x)
    (hy : |y| < Real.pi / 2) (hsmall : Real.cosh x * |Real.sin y| < 1) :
    ‖deTransformHol ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
  let ζ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let w : ℂ := (Real.pi : ℂ) * Complex.sinh ζ
  have hζ_re : ζ.re = x := by simp [ζ]
  have hζ_im : ζ.im = y := by simp [ζ]
  have hw_eq : w = ((Real.pi * Real.sinh x * Real.cos y : ℝ) : ℂ) +
      ((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    dsimp [w, ζ]; rw [sinh_add_mul_I]; push_cast; ring
  have hw_re : w.re = Real.pi * Real.sinh x * Real.cos y := by
    rw [hw_eq]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
      add_zero]
  have hw_im : w.im = Real.pi * Real.cosh x * Real.sin y := by
    rw [hw_eq]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero]
  have hw_im_abs : |w.im| < Real.pi := by
    rw [hw_im, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos x), mul_assoc]
    nlinarith only [Real.pi_pos, hsmall]
  have h1w_re : 0 < (1 + Complex.exp (-w)).re :=
    one_add_exp_neg_pi_sinh_re_pos_of_nonneg (by rw [hζ_re]; exact hx.le) (by rwa [hζ_im])
  have h1w_ne : 1 + Complex.exp (-w) ≠ 0 := ne_zero_of_re_pos h1w_re
  have harg_abs : |Complex.arg (1 + Complex.exp (-w))| < Real.pi / 2 := by
    simpa [Complex.log_im] using abs_log_im_lt_pi_div_two_of_re_pos h1w_re
  have h1w_im : (1 + Complex.exp (-w)).im =
      -Real.exp (-Real.pi * Real.sinh x * Real.cos y) * Real.sin w.im := by
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im, Complex.neg_re, Complex.neg_im,
      Real.sin_neg, hw_re]
    ring
  let z : ℂ := w + Complex.log (1 + Complex.exp (-w))
  have hz_im_abs : -Real.pi < z.im ∧ z.im ≤ Real.pi := by
    have him_eq : z.im = w.im + Complex.arg (1 + Complex.exp (-w)) := by
      dsimp [z]; rw [Complex.log_im]
    rcases le_or_gt 0 w.im with hw0 | hw0
    · have hsin_nn : 0 ≤ Real.sin w.im :=
        Real.sin_nonneg_of_nonneg_of_le_pi hw0 (by linarith [abs_lt.mp hw_im_abs])
      have him_np : (1 + Complex.exp (-w)).im ≤ 0 := by
        rw [h1w_im]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hsin_nn
      have harg_np : Complex.arg (1 + Complex.exp (-w)) ≤ 0 := by
        rcases eq_or_lt_of_le him_np with him0 | him_neg
        · have hreal : 1 + Complex.exp (-w) = (((1 + Complex.exp (-w)).re : ℝ) : ℂ) := by
            conv_lhs => rw [← Complex.re_add_im (1 + Complex.exp (-w)), him0]
            simp
          rw [hreal, Complex.arg_ofReal_of_nonneg h1w_re.le]
        · exact (Complex.arg_neg_iff.mpr him_neg).le
      exact ⟨by linarith [abs_lt.mp harg_abs], by linarith [abs_lt.mp hw_im_abs]⟩
    · have hsin_neg : Real.sin w.im < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hw0 (by linarith [abs_lt.mp hw_im_abs])
      have him_pos : 0 ≤ (1 + Complex.exp (-w)).im := by
        rw [h1w_im]
        nlinarith only [Real.exp_pos (-Real.pi * Real.sinh x * Real.cos y), hsin_neg]
      have harg_nn : 0 ≤ Complex.arg (1 + Complex.exp (-w)) :=
        Complex.arg_nonneg_iff.mpr him_pos
      exact ⟨by linarith [abs_lt.mp hw_im_abs], by linarith [abs_lt.mp harg_abs]⟩
  have hexp_z : Complex.exp z = 1 + Complex.exp w := by
    dsimp [z]
    rw [Complex.exp_add, Complex.exp_log h1w_ne, mul_add, mul_one, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, add_comm]
  have hde_eq : deTransformHol ζ = Complex.log (1 + Complex.exp w) := by
    rw [deTransformHol_eq_of_re_pos (by rw [hζ_re]; exact hx)]
    change z = Complex.log (1 + Complex.exp w)
    rw [← hexp_z, Complex.log_exp hz_im_abs.1 hz_im_abs.2]
  rw [hde_eq]
  exact abs_log_one_add_exp_pi_sinh_le hy

private theorem two_mul_c_le_one_sub_c_mul_exp_sub_one {x y : ℝ} (hx : 0 < x)
    (hy : |y| < Real.pi / 2) (hlarge : 1 ≤ Real.cosh x * |Real.sin y|) :
    let c := Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y
    let a := Real.pi * Real.sinh x * Real.cos y
    2 * c ≤ (1 - c) * (Real.exp a - 1) := by
  intro c a
  have hpi : 0 < Real.pi := Real.pi_pos
  set u : ℝ := |Real.sin y|
  have hu_pos : 0 < u := by
    by_contra hu0
    have hu_eq : u = 0 := le_antisymm (not_lt.mp hu0) (abs_nonneg _)
    rw [hu_eq, mul_zero] at hlarge
    linarith
  have hu_lt1 : u < 1 := abs_sin_lt_one_of_abs_lt hy
  have hcosy : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  have hcs_y : u ^ 2 + Real.cos y ^ 2 = 1 := by
    rw [show u ^ 2 = Real.sin y ^ 2 from sq_abs _]
    exact Real.sin_sq_add_cos_sq y
  have hφ_abs : |(Real.pi / 2) * Real.sin y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    nlinarith only [hpi, hu_lt1]
  have hcosφ_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hφ_abs], by linarith [abs_lt.mp hφ_abs]⟩
  have hcosφ_eq : Real.cos ((Real.pi / 2) * Real.sin y) = Real.cos ((Real.pi / 2) * u) := by
    rw [← Real.cos_abs ((Real.pi / 2) * Real.sin y), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hc_pos : 0 < c := mul_pos hcosφ_pos hcosy
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hch_sh : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hcosy_le : Real.cos y ≤ Real.sinh x * u := by
    have hc_sq : 1 ≤ Real.cosh x ^ 2 * u ^ 2 := by nlinarith only [hlarge]
    have hsq : Real.cos y ^ 2 ≤ (Real.sinh x * u) ^ 2 := by nlinarith only [hc_sq, hch_sh, hcs_y]
    have hmul_nn : 0 ≤ Real.sinh x * u := mul_nonneg hsinh_pos.le hu_pos.le
    nlinarith only [hsq, hcosy, hmul_nn]
  have ha_ge : Real.pi * Real.cos y ^ 2 ≤ a * u := by
    have hmul := mul_le_mul_of_nonneg_left hcosy_le (by positivity : 0 ≤ Real.pi * Real.cos y)
    dsimp [a]
    nlinarith only [hmul]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  by_cases hu_half : u ≤ 1 / 2
  · have hc_le_cos : c ≤ Real.cos y := by
      dsimp [c]
      exact mul_le_of_le_one_left hcosy.le (Real.cos_le_one _)
    have h1mc : u ^ 2 / 2 ≤ 1 - c := by
      have h1 : u ^ 2 = (1 - Real.cos y) * (1 + Real.cos y) := by linarith [hcs_y]
      have h2 : 1 + Real.cos y ≤ 2 := by linarith [Real.cos_le_one y]
      have h3 : u ^ 2 / 2 ≤ 1 - Real.cos y := by nlinarith only [h1, h2, hcosy]
      linarith
    have hau : 9 / 4 ≤ a * u := by
      have hcos_sq : 3 / 4 ≤ Real.cos y ^ 2 := by nlinarith only [hcs_y, hu_pos, hu_half]
      nlinarith only [ha_ge, hcos_sq, Real.pi_gt_three]
    have ha_ge_92 : 9 / 2 ≤ a := by nlinarith only [hau, hu_pos, hu_half, ha_pos]
    have hexp_ge : a ^ 2 / 2 + a ^ 3 / 6 ≤ Real.exp a - 1 := by
      have hsum := Real.sum_le_exp_of_nonneg ha_pos.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one] at hsum
      norm_num at hsum
      linarith
    have hprod1 : 2 ≤ (u ^ 2 / 2) * (a ^ 2 / 2 + a ^ 3 / 6) := by
      have hsq : 81 / 16 ≤ (a * u) ^ 2 := by nlinarith only [hau]
      have hrew : (u ^ 2 / 2) * (a ^ 2 / 2 + a ^ 3 / 6) =
          (a * u) ^ 2 / 4 + (a * u) ^ 2 * a / 12 := by ring
      rw [hrew]
      nlinarith only [hsq, ha_ge_92]
    have hc_le1 : c ≤ 1 := hc_le_cos.trans (Real.cos_le_one y)
    have hmul := mul_le_mul h1mc hexp_ge (by positivity) (by linarith)
    linarith
  · push Not at hu_half
    have h1mu2_nn : 0 ≤ 1 - u ^ 2 := by
      rw [show 1 - u ^ 2 = Real.cos y ^ 2 by linarith [hcs_y]]
      positivity
    have hcosφ_le_sin : Real.cos ((Real.pi / 2) * u) ≤ (Real.pi / 3) * (1 - u ^ 2) := by
      rw [show (Real.pi / 2) * u = Real.pi / 2 - (Real.pi / 2) * (1 - u) by ring,
        Real.cos_pi_div_two_sub]
      have hsin_le := Real.sin_le (x := (Real.pi / 2) * (1 - u)) (by nlinarith only [hpi, hu_lt1])
      have h1u : (Real.pi / 2) * (1 - u) ≤ (Real.pi / 3) * (1 - u ^ 2) := by
        have hpos_1u : 0 ≤ Real.pi * (1 - u) := by nlinarith only [hpi, hu_lt1]
        nlinarith only [hpos_1u, hu_half]
      exact hsin_le.trans h1u
    have hcosφ_le_pi4 : Real.cos ((Real.pi / 2) * u) ≤ Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith only [hpi, hu_lt1])
        (by nlinarith only [hpi, hu_half])
    have hc_lt_58 : c < 5 / 8 := by
      have hc_sq : c ^ 2 < (5 / 8) ^ 2 := by
        have h1 : Real.cos ((Real.pi / 2) * u) ^ 2 ≤ 1 / 2 := by
          have h := pow_le_pow_left₀ (by rw [← hcosφ_eq]; exact hcosφ_pos.le) hcosφ_le_pi4 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at h
          linarith
        have h2 : Real.cos y ^ 2 < 3 / 4 := by nlinarith only [hcs_y, hu_half]
        have hrew : c ^ 2 = Real.cos ((Real.pi / 2) * u) ^ 2 * Real.cos y ^ 2 := by
          dsimp [c]; rw [hcosφ_eq, mul_pow]
        rw [hrew]
        nlinarith only [h1, h2, sq_nonneg (Real.cos ((Real.pi / 2) * u)), sq_nonneg (Real.cos y)]
      nlinarith only [hc_sq, hc_pos]
    have hc_le_bd : c ≤ (Real.pi / 3) * (1 - u ^ 2) * Real.cos y := by
      dsimp [c]; rw [hcosφ_eq]
      exact mul_le_mul_of_nonneg_right hcosφ_le_sin hcosy.le
    have huc_le : u * Real.cos y ≤ 1 / 2 := by
      nlinarith only [hcs_y, sq_nonneg (u - Real.cos y)]
    have ha_ge' : Real.pi * (1 - u ^ 2) ≤ a * u := by
      rw [show 1 - u ^ 2 = Real.cos y ^ 2 by linarith [hcs_y]]
      exact ha_ge
    have hc_mul_u : c * u ≤ (Real.pi / 6) * (1 - u ^ 2) := by
      calc c * u ≤ ((Real.pi / 3) * (1 - u ^ 2) * Real.cos y) * u :=
            mul_le_mul_of_nonneg_right hc_le_bd hu_pos.le
        _ = (Real.pi / 3) * (1 - u ^ 2) * (u * Real.cos y) := by ring
        _ ≤ (Real.pi / 3) * (1 - u ^ 2) * (1 / 2) :=
            mul_le_mul_of_nonneg_left huc_le (by positivity)
        _ = (Real.pi / 6) * (1 - u ^ 2) := by ring
    have h2c_le : 2 * c ≤ (1 - c) * a := by
      have h1mc : 3 / 8 < 1 - c := by linarith
      have hau_16 : (16 / 3) * (c * u) ≤ a * u := by
        have h1 : (16 / 3) * (c * u) ≤ (8 / 9) * Real.pi * (1 - u ^ 2) := by linarith [hc_mul_u]
        have h2 : (8 / 9) * Real.pi * (1 - u ^ 2) ≤ Real.pi * (1 - u ^ 2) := by
          nlinarith only [hpi, h1mu2_nn]
        linarith [ha_ge']
      have hcu_nn : 0 ≤ c * u := mul_nonneg hc_pos.le hu_pos.le
      have hprod : 2 * (c * u) ≤ (1 - c) * ((16 / 3) * (c * u)) := by
        nlinarith only [h1mc, hcu_nn]
      have hmul : 2 * c * u ≤ (1 - c) * a * u := by
        have h3 : (1 - c) * ((16 / 3) * (c * u)) ≤ (1 - c) * (a * u) :=
          mul_le_mul_of_nonneg_left hau_16 (by linarith)
        linarith
      exact le_of_mul_le_mul_right hmul hu_pos
    exact h2c_le.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp a]) (by linarith))

private theorem norm_deTransformHol_le_of_pos_large {x y : ℝ} (hx : 0 < x)
    (hy : |y| < Real.pi / 2) (hlarge : 1 ≤ Real.cosh x * |Real.sin y|) :
    ‖deTransformHol ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
  let ζ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let w : ℂ := (Real.pi : ℂ) * Complex.sinh ζ
  have hζ_re : ζ.re = x := by simp [ζ]
  rw [deTransformHol_eq_of_re_pos (by rw [hζ_re]; exact hx)]
  have htri : ‖w + Complex.log (1 + Complex.exp (-w))‖ ≤
      ‖w‖ + ‖Complex.log (1 + Complex.exp (-w))‖ := norm_add_le _ _
  have hw_le : ‖w‖ ≤ Real.pi * Real.cosh x := by
    dsimp [w, ζ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_sinh_add_mul_I_le x y) Real.pi_pos.le
  have hlog_le : ‖Complex.log (1 + Complex.exp (-w))‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y))) := by
    have h1 := abs_log_one_add_exp_pi_sinh_le (x := -x) (y := -y) (by simpa [abs_neg] using hy)
    have harg :
        (Real.pi : ℂ) * Complex.sinh (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) = -w := by
      dsimp [w, ζ]
      rw [show ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        -((x : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring, Complex.sinh_neg, mul_neg]
    have hcos : Real.cos ((Real.pi / 2) * Real.sin (-y)) * Real.cos (-y) =
        Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y := by
      rw [Real.sin_neg, mul_neg, Real.cos_neg, Real.cos_neg]
    have hreal : -Real.pi * Real.sinh (-x) * Real.cos (-y) =
        Real.pi * Real.sinh x * Real.cos y := by
      rw [Real.sinh_neg, Real.cos_neg]; ring
    rwa [harg, hcos, Real.cosh_neg, hreal] at h1
  set c : ℝ := Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y
  set a : ℝ := Real.pi * Real.sinh x * Real.cos y
  set E : ℝ := Real.exp (-a)
  have hcosy : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  have hφ_abs : |(Real.pi / 2) * Real.sin y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    nlinarith only [Real.pi_pos, abs_sin_lt_one_of_abs_lt hy]
  have hcosφ : 0 < Real.cos ((Real.pi / 2) * Real.sin y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hφ_abs], by linarith [abs_lt.mp hφ_abs]⟩
  have hc_pos : 0 < c := mul_pos hcosφ hcosy
  have hE_pos : 0 < E := Real.exp_pos _
  have hEa : E * Real.exp a = 1 := by
    dsimp [E]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlog_rewrite :
      (1 / c) * (Real.pi * Real.cosh x / (1 + Real.exp a)) =
        (Real.pi * Real.cosh x) * ((1 / c) * E / (1 + E)) := by
    have hden1 : 0 < 1 + Real.exp a := by positivity
    have hden2 : 0 < 1 + E := by positivity
    have hid : (1 : ℝ) / (1 + Real.exp a) = E / (1 + E) := by
      rw [div_eq_div_iff hden1.ne' hden2.ne']
      nlinarith only [hEa]
    calc (1 / c) * (Real.pi * Real.cosh x / (1 + Real.exp a))
        = (Real.pi * Real.cosh x) * (1 / c) * (1 / (1 + Real.exp a)) := by ring
      _ = (Real.pi * Real.cosh x) * (1 / c) * (E / (1 + E)) := by rw [hid]
      _ = (Real.pi * Real.cosh x) * ((1 / c) * E / (1 + E)) := by ring
  have hkey := two_mul_c_le_one_sub_c_mul_exp_sub_one hx hy hlarge
  dsimp only at hkey
  change 2 * c ≤ (1 - c) * (Real.exp a - 1) at hkey
  have hfrac : 1 + (1 / c) * E / (1 + E) ≤ (1 / c) / (1 + E) := by
    have hden : 0 < c * (1 + E) := by positivity
    rw [← sub_nonneg]
    have hid : (1 / c) / (1 + E) - (1 + (1 / c) * E / (1 + E)) =
        (1 - c - (1 + c) * E) / (c * (1 + E)) := by
      field_simp [hc_pos.ne', (by positivity : (0 : ℝ) < 1 + E)]
      ring
    rw [hid]
    refine div_nonneg ?_ hden.le
    have hmul : (1 + c) * E * Real.exp a ≤ (1 - c) * Real.exp a := by
      calc (1 + c) * E * Real.exp a = (1 + c) * (E * Real.exp a) := by ring
        _ = 1 + c := by rw [hEa, mul_one]
        _ ≤ (1 - c) * Real.exp a := by linarith
    have hexp_pos : 0 < Real.exp a := Real.exp_pos a
    nlinarith only [hmul, hexp_pos]
  calc ‖w + Complex.log (1 + Complex.exp (-w))‖
      ≤ ‖w‖ + ‖Complex.log (1 + Complex.exp (-w))‖ := htri
    _ ≤ Real.pi * Real.cosh x +
          (Real.pi * Real.cosh x) * ((1 / c) * E / (1 + E)) := by
        linarith [hw_le, hlog_le, hlog_rewrite]
    _ = (Real.pi * Real.cosh x) * (1 + (1 / c) * E / (1 + E)) := by ring
    _ ≤ (Real.pi * Real.cosh x) * ((1 / c) / (1 + E)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (1 / c) *
          (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
        dsimp [E, a]
        rw [show -Real.pi * Real.sinh x * Real.cos y =
          -(Real.pi * Real.sinh x * Real.cos y) by ring]
        ring

/-- Logarithmic bound for `deTransformHol` on `stripDomain (π / 2)`. -/
theorem norm_deTransformHol_le {x y : ℝ} (hy : |y| < Real.pi / 2) :
    ‖deTransformHol ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
  rcases le_or_gt x 0 with hx | hx
  · have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re ≤ 0 := by simpa using hx
    rw [deTransformHol_eq_of_re_nonpos hre]
    exact abs_log_one_add_exp_pi_sinh_le hy
  · by_cases hsmall : Real.cosh x * |Real.sin y| < 1
    · exact norm_deTransformHol_le_of_pos_small hx hy hsmall
    · exact norm_deTransformHol_le_of_pos_large hx hy (not_lt.mp hsmall)

/-! ### 4. Strip and Boundary-Treatment Bounds on `deDomainHol` -/

private theorem cos_pi_half_sin_pos_and_le {d y : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hy : |y| ≤ d) :
    0 < Real.cos ((Real.pi / 2) * Real.sin d) ∧
      Real.cos ((Real.pi / 2) * Real.sin d) ≤ Real.cos ((Real.pi / 2) * Real.sin y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsd1 : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hcos_d_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [hpi, hsd0], by nlinarith only [hpi, hsd1]⟩
  have hsy_le : |Real.sin y| ≤ Real.sin d := by
    have h1 : Real.sin |y| ≤ Real.sin d :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (x := |y|) (y := d)
        (by linarith [abs_nonneg y, Real.pi_pos]) hd.le hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at h1 hy
      rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy, hd, hpi]))]
    · rw [abs_of_nonpos hy0, Real.sin_neg] at h1
      rwa [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy0
        (by linarith [abs_of_nonpos hy0, hy, hd, hpi]))]
  refine ⟨hcos_d_pos, ?_⟩
  rw [← Real.cos_abs ((Real.pi / 2) * Real.sin y)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith only [hpi, hsd1]) ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  nlinarith only [hpi, hsy_le]

/-- Uniform bound on `‖exp(-z)‖` for `z ∈ deDomainHol d`. -/
theorem norm_exp_neg_le_of_mem_deDomainHol {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    {z : ℂ} (hz : z ∈ deDomainHol d) :
    ‖Complex.exp (-z)‖ ≤ 1 / Real.cos ((Real.pi / 2) * Real.sin d) := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hy : |ζ.im| < Real.pi / 2 := hζ.trans hd
  rw [exp_neg_deTransformHol hy, ← Complex.re_add_im ζ]
  obtain ⟨hcos_pos, hcos_le⟩ := cos_pi_half_sin_pos_and_le hd0 hd hζ.le
  have hexp_pos : 0 < Real.exp (Real.pi * Real.sinh ζ.re * Real.cos ζ.im) := Real.exp_pos _
  exact (norm_inv_one_add_exp_pi_sinh_le hy).trans (one_div_le_one_div_of_le hcos_pos
    (by nlinarith only [hcos_pos, hcos_le, hexp_pos]))

/-- Uniform bound on `‖1 - exp(-z)‖` for `z ∈ deDomainHol d`. -/
theorem norm_one_sub_exp_neg_le_of_mem_deDomainHol {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    {z : ℂ} (hz : z ∈ deDomainHol d) :
    ‖1 - Complex.exp (-z)‖ ≤ 1 / Real.cos ((Real.pi / 2) * Real.sin d) := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hy : |ζ.im| < Real.pi / 2 := hζ.trans hd
  rw [one_sub_exp_neg_deTransformHol hy, ← Complex.re_add_im ζ]
  obtain ⟨hcos_pos, hcos_le⟩ := cos_pi_half_sin_pos_and_le hd0 hd hζ.le
  have hexp_pos : 0 < Real.exp (-Real.pi * Real.sinh ζ.re * Real.cos ζ.im) := Real.exp_pos _
  exact (norm_inv_one_add_exp_neg_pi_sinh_le hy).trans (one_div_le_one_div_of_le hcos_pos
    (by nlinarith only [hcos_pos, hcos_le, hexp_pos]))

/-- Boundary-weight estimate on `stripDomain d` for `deTransformHol`. -/
theorem norm_inv_deTransformHol_mul_inv_one_add_exp_neg_pi_sinh_le {d : ℝ} (hd0 : 0 < d)
    (hd : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    ‖(1 / deTransformHol ζ) * (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))))‖ ≤
      cD d / Real.log (1 + cD d) := by
  let z := deTransformHol ζ
  have hz_mem : z ∈ deDomainHol d := ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hy : |ζ.im| < Real.pi / 2 := hζ.trans hd
  have hz_ne : z ≠ 0 := deTransformHol_ne_zero hy
  have hid : (1 / deTransformHol ζ) *
      (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))) =
      (1 - Complex.exp (-z)) / z := by
    change (1 / z) * (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))) = _
    rw [one_div, one_div, ← one_sub_exp_neg_deTransformHol hy]
    ring
  obtain ⟨hcos_pos, _⟩ := cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)
  have hcos_lt1 : Real.cos ((Real.pi / 2) * Real.sin d) < 1 := by
    have hsd1 : Real.sin d < 1 := by
      simpa [Real.sin_pi_div_two] using
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
    have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by nlinarith only [Real.pi_pos, hsd1]) (mul_pos (by positivity) hsd0)
  let γ := -Real.log (Real.cos ((Real.pi / 2) * Real.sin d))
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg hcos_pos hcos_lt1)
  have hexp_γ : Real.exp γ = 1 / Real.cos ((Real.pi / 2) * Real.sin d) := by
    dsimp [γ]; rw [Real.exp_neg, Real.exp_log hcos_pos, one_div]
  have hre : -γ ≤ z.re := by
    have h1 := norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz_mem
    rw [Complex.norm_exp, neg_re, ← hexp_γ, Real.exp_le_exp] at h1
    linarith
  rw [hid]
  have hbound := norm_one_sub_exp_neg_div_le hγ_pos hz_ne hre
  rwa [show 1 + Real.exp γ = cD d by rw [hexp_γ, cD_def],
    show 2 + Real.exp γ = 1 + cD d by rw [hexp_γ, cD_def]; ring] at hbound

/-- Rewritten boundary-weight bound on `deDomainHol d`. -/
theorem norm_one_sub_exp_neg_le_of_mem_deDomainHol_maki {d : ℝ} (hd0 : 0 < d)
    (hd : d < Real.pi / 2) {z : ℂ} (hz : z ∈ deDomainHol d) :
    ‖1 - Complex.exp (-z)‖ ≤ (cD d / Real.log (1 + cD d)) * ‖z‖ := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  have hζ' := hζ
  rw [mem_stripDomain_iff] at hζ'
  have hz_ne : deTransformHol ζ ≠ 0 := deTransformHol_ne_zero (hζ'.trans hd)
  have h := norm_inv_deTransformHol_mul_inv_one_add_exp_neg_pi_sinh_le hd0 hd hζ
  have hid : (1 - Complex.exp (-deTransformHol ζ)) / deTransformHol ζ =
      (1 / deTransformHol ζ) * (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))) := by
    rw [one_sub_exp_neg_deTransformHol (hζ'.trans hd)]; ring
  rw [← div_mul_cancel₀ (1 - Complex.exp (-deTransformHol ζ)) hz_ne, hid, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Hölder decay of the boundary-subtracted function on `deDomainHol d`. -/
theorem boundarySub_bound_of_mem_deDomainHol {d H μ : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hH : 0 < H) (hμ0 : 0 < μ) (hμ : μ ≤ 1) {f : ℂ → ℂ} {p q : ℂ}
    (hq : ∀ z ∈ deDomainHol d, ‖f z - q‖ ≤ H * ‖z‖ ^ μ)
    (hp : ∀ z ∈ deDomainHol d, ‖f z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ μ)
    {z : ℂ} (hz : z ∈ deDomainHol d) :
    ‖boundarySub f p q z‖ ≤
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1) *
        ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ := by
  obtain ⟨hcos_pos, _⟩ := cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)
  have hcD_pos : 0 < cD d / Real.log (1 + cD d) := by
    have hc : 1 < cD d := by rw [cD_def]; linarith [one_div_pos.mpr hcos_pos]
    exact div_pos (by linarith) (Real.log_pos (by linarith))
  refine (boundarySub_bound_general hH hμ0 hμ hμ hcos_pos hcD_pos (norm_nonneg z)
    (hq z hz) (hp z hz) (norm_one_sub_exp_neg_le_of_mem_deDomainHol hd0 hd hz)
    (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz)
    (norm_one_sub_exp_neg_le_of_mem_deDomainHol_maki hd0 hd hz)).trans_eq ?_
  ring

end Papers.arxiv_2306_15175
