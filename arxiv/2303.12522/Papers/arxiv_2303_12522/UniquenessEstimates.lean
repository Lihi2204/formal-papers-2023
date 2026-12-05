module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IntervalHeat.Linear
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spatial Integration-by-Parts and Derivative Estimates for Uniqueness (`arXiv:2303.12522`)

This module proves the spatial integration-by-parts identities and 1D Sobolev/Young energy
derivative bounds for the nonlinear cross terms `I₁`, `I₂`, `I₃` appearing in Section 5,
Theorem 5.1 of Bies and Cieślak (`arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».ibp_theta_sq_ut1`: integration by parts for
  `∫ θ^2 u_{1,tx} dx = -2 ∫ θ θ_x u_{1,t} dx` (`u_{1,t} ∈ H¹₀`).
* `Papers.«arxiv-2303.12522».ibp_theta2_theta_ut`: integration by parts for
  `∫ θ₂ θ u_{tx} dx = -∫ u_t θ_{2,x} θ dx - ∫ u_t θ₂ θ_x dx` (`u_t ∈ H¹₀`).
* `Papers.«arxiv-2303.12522».energy_deriv_bound_at`: absorbs all `θ_x` terms into `-‖θ_x‖²` to
  produce the Gronwall differential bound (`\eqref{uniin2}` + `\eqref{prawie}`).

## Source correspondence

* `main.tex`:
  * Section 5, proof of Theorem 5.1, `\eqref{uniin2}`–`\eqref{prawie}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_ue (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_ue {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_ue {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_ue hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_lp_sq_eq_integral_Ioo_ue {a b : ℝ} (hab : a ≤ b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖f‖ ^ 2 = ∫ x in Ioo a b, (f : ℝ → ℝ) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lp_eq_intervalIntegral_ue hab,
    intervalIntegral_eq_setIntegral_Ioo_ue hab]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- Integration by parts for `∫_a^b θ^2 u_{1,tx} dx = -2 ∫_a^b θ θ_x u_{1,t} dx` when
`v = u_{1,t} ∈ H¹₀(a, b)`. -/
theorem ibp_theta_sq_ut1 {a b : ℝ} (hab : a < b)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in a..b, (W1p.value θ : ℝ → ℝ) x ^ 2 * (W1p.gradient v.1 : ℝ → ℝ) x =
      -2 * ∫ x in a..b,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value v.1 : ℝ → ℝ) x := by
  let rθ : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)
  let rv : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab v.1 (projIcc a b hab.le x)
  have hrθ_ac : AbsolutelyContinuousOnInterval rθ a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab θ
  have hrv_ac : AbsolutelyContinuousOnInterval rv a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab v.1
  have hrθ_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt rθ ((W1p.gradient θ : ℝ → ℝ) x) x :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab θ
  have hrv_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt rv ((W1p.gradient v.1 : ℝ → ℝ) x) x :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab v.1
  have hsq_der : ∀ᵐ x, x ∈ uIoc a b →
      HasDerivAt (fun y ↦ rθ y * rθ y) (2 * rθ x * (W1p.gradient θ : ℝ → ℝ) x) x := by
    filter_upwards [hrθ_der] with x hx hxmem
    convert (hx hxmem).mul (hx hxmem) using 1; ring
  have hibp := (hrθ_ac.mul hrθ_ac).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hrv_ac
    hsq_der hrv_der
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab v.2
  have hva : rv a = 0 := by
    dsimp only [rv]; rw [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    have h1 := congrArg Prod.fst htr; rwa [W1p.intervalTraceL_apply] at h1
  have hvb : rv b = 0 := by
    dsimp only [rv]; rw [projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
    have h2 := congrArg Prod.snd htr; rwa [W1p.intervalTraceL_apply] at h2
  rw [hva, hvb, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  change ∫ x in a..b, (rθ x * rθ x) * (W1p.gradient v.1 : ℝ → ℝ) x =
    -∫ x in a..b, (2 * rθ x * (W1p.gradient θ : ℝ → ℝ) x) * rv x at hibp
  have hlhs : ∫ x in a..b, (rθ x * rθ x) * (W1p.gradient v.1 : ℝ → ℝ) x =
      ∫ x in a..b, (W1p.value θ : ℝ → ℝ) x ^ 2 * (W1p.gradient v.1 : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_ue hab.le,
      intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ] with x hx
    dsimp only [rθ]; rw [← hx, sq]
  have hrhs : ∫ x in a..b, (2 * rθ x * (W1p.gradient θ : ℝ → ℝ) x) * rv x =
      2 * ∫ x in a..b,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value v.1 : ℝ → ℝ) x := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral_eq_setIntegral_Ioo_ue hab.le,
      intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ,
      W1p.value_ae_eq_intervalRepresentativeL hab v.1] with x hx1 hx2
    dsimp only [rθ, rv]; rw [← hx1, ← hx2]; ring
  rw [← hlhs, hibp, hrhs]; ring

/-- Integration by parts for `∫_a^b θ₂ θ u_{tx} dx = -∫_a^b u_t θ_{2,x} θ dx -
∫_a^b u_t θ₂ θ_x dx` when `v = u_t ∈ H¹₀(a, b)`. -/
theorem ibp_theta2_theta_ut {a b : ℝ} (hab : a < b)
    (θ₂ θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in a..b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x *
        (W1p.gradient v.1 : ℝ → ℝ) x =
      -(∫ x in a..b,
          (W1p.value v.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x) -
        ∫ x in a..b,
          (W1p.value v.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x := by
  let r₂ : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab θ₂ (projIcc a b hab.le x)
  let rθ : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)
  let rv : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab v.1 (projIcc a b hab.le x)
  have hr₂_ac : AbsolutelyContinuousOnInterval r₂ a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab θ₂
  have hrθ_ac : AbsolutelyContinuousOnInterval rθ a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab θ
  have hrv_ac : AbsolutelyContinuousOnInterval rv a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab v.1
  have hr₂_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt r₂ ((W1p.gradient θ₂ : ℝ → ℝ) x) x :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab θ₂
  have hrθ_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt rθ ((W1p.gradient θ : ℝ → ℝ) x) x :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab θ
  have hrv_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt rv ((W1p.gradient v.1 : ℝ → ℝ) x) x :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab v.1
  have hprod_der : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt (fun y ↦ r₂ y * rθ y)
      ((W1p.gradient θ₂ : ℝ → ℝ) x * rθ x + r₂ x * (W1p.gradient θ : ℝ → ℝ) x) x := by
    filter_upwards [hr₂_der, hrθ_der] with x hx₂ hxθ hxmem
    exact (hx₂ hxmem).mul (hxθ hxmem)
  have hibp := (hr₂_ac.mul hrθ_ac).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hrv_ac
    hprod_der hrv_der
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab v.2
  have hva : rv a = 0 := by
    dsimp only [rv]; rw [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    have h1 := congrArg Prod.fst htr; rwa [W1p.intervalTraceL_apply] at h1
  have hvb : rv b = 0 := by
    dsimp only [rv]; rw [projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
    have h2 := congrArg Prod.snd htr; rwa [W1p.intervalTraceL_apply] at h2
  rw [hva, hvb, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  change ∫ x in a..b, (r₂ x * rθ x) * (W1p.gradient v.1 : ℝ → ℝ) x =
    -∫ x in a..b, ((W1p.gradient θ₂ : ℝ → ℝ) x * rθ x + r₂ x * (W1p.gradient θ : ℝ → ℝ) x) * rv x
    at hibp
  have hlhs : ∫ x in a..b, (r₂ x * rθ x) * (W1p.gradient v.1 : ℝ → ℝ) x =
      ∫ x in a..b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x *
        (W1p.gradient v.1 : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_ue hab.le,
      intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₂,
      W1p.value_ae_eq_intervalRepresentativeL hab θ] with x hx₂ hxθ
    dsimp only [r₂, rθ]; rw [← hx₂, ← hxθ]
  have hrhs1 : ∫ x in a..b, (W1p.gradient θ₂ : ℝ → ℝ) x * rθ x * rv x =
      ∫ x in a..b,
        (W1p.value v.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_ue hab.le,
      intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ,
      W1p.value_ae_eq_intervalRepresentativeL hab v.1] with x hxθ hxv
    dsimp only [rθ, rv]; rw [← hxθ, ← hxv]; ring
  have hrhs2 : ∫ x in a..b, r₂ x * (W1p.gradient θ : ℝ → ℝ) x * rv x =
      ∫ x in a..b,
        (W1p.value v.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_ue hab.le,
      intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₂,
      W1p.value_ae_eq_intervalRepresentativeL hab v.1] with x hx₂ hxv
    dsimp only [r₂, rv]; rw [← hx₂, ← hxv]; ring
  have hi_a : IntervalIntegrable (fun x ↦ (W1p.gradient θ₂ : ℝ → ℝ) x * rθ x * rv x)
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    refine (((Lp.memLp (W1p.gradient θ₂)).integrable_mul
        (Lp.memLp (W1p.value θ))).norm.const_mul
        (sobolevIntervalConst (b - a) * ‖v.1‖)).mono' ?_ ?_
    · exact ((Lp.aestronglyMeasurable (W1p.gradient θ₂)).mul
        (((W1p.intervalRepresentativeL hab θ).continuous.comp
          continuous_projIcc).aestronglyMeasurable)).mul
        (((W1p.intervalRepresentativeL hab v.1).continuous.comp
          continuous_projIcc).aestronglyMeasurable)
    · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ] with x hxθ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_mul, hxθ]
      dsimp only [rθ, rv]
      calc |(W1p.gradient θ₂ : ℝ → ℝ) x| *
            |W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)| *
            |W1p.intervalRepresentativeL hab v.1 (projIcc a b hab.le x)|
          ≤ |(W1p.gradient θ₂ : ℝ → ℝ) x| *
              |W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)| *
              (sobolevIntervalConst (b - a) * ‖v.1‖) :=
            mul_le_mul_of_nonneg_left
              (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab v.1
                (projIcc a b hab.le x))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (sobolevIntervalConst (b - a) * ‖v.1‖) *
              (|(W1p.gradient θ₂ : ℝ → ℝ) x| *
                |W1p.intervalRepresentativeL hab θ (projIcc a b hab.le x)|) := by ring
  have hi_b : IntervalIntegrable (fun x ↦ r₂ x * (W1p.gradient θ : ℝ → ℝ) x * rv x)
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    refine (((Lp.memLp (W1p.gradient θ)).integrable_mul
        (Lp.memLp (W1p.value θ₂))).norm.const_mul
        (sobolevIntervalConst (b - a) * ‖v.1‖)).mono' ?_ ?_
    · exact ((((W1p.intervalRepresentativeL hab θ₂).continuous.comp
          continuous_projIcc).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (W1p.gradient θ))).mul
        (((W1p.intervalRepresentativeL hab v.1).continuous.comp
          continuous_projIcc).aestronglyMeasurable)
    · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₂] with x hx₂
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_mul, hx₂]
      dsimp only [r₂, rv]
      calc |W1p.intervalRepresentativeL hab θ₂ (projIcc a b hab.le x)| *
            |(W1p.gradient θ : ℝ → ℝ) x| *
            |W1p.intervalRepresentativeL hab v.1 (projIcc a b hab.le x)|
          ≤ |W1p.intervalRepresentativeL hab θ₂ (projIcc a b hab.le x)| *
              |(W1p.gradient θ : ℝ → ℝ) x| * (sobolevIntervalConst (b - a) * ‖v.1‖) :=
            mul_le_mul_of_nonneg_left
              (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab v.1
                (projIcc a b hab.le x))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (sobolevIntervalConst (b - a) * ‖v.1‖) *
              (|(W1p.gradient θ : ℝ → ℝ) x| *
                |W1p.intervalRepresentativeL hab θ₂ (projIcc a b hab.le x)|) := by ring
  have hsum_eq : (∫ x in a..b,
        ((W1p.gradient θ₂ : ℝ → ℝ) x * rθ x + r₂ x * (W1p.gradient θ : ℝ → ℝ) x) * rv x) =
      (∫ x in a..b, (W1p.gradient θ₂ : ℝ → ℝ) x * rθ x * rv x) +
        (∫ x in a..b, r₂ x * (W1p.gradient θ : ℝ → ℝ) x * rv x) := by
    have hfun : (fun x ↦
          ((W1p.gradient θ₂ : ℝ → ℝ) x * rθ x + r₂ x * (W1p.gradient θ : ℝ → ℝ) x) * rv x) =
        fun x ↦ (W1p.gradient θ₂ : ℝ → ℝ) x * rθ x * rv x +
          r₂ x * (W1p.gradient θ : ℝ → ℝ) x * rv x := funext fun x ↦ by ring
    rw [hfun, intervalIntegral.integral_add hi_a hi_b]
  rw [← hlhs, hibp, hsum_eq, hrhs1, hrhs2]
  ring

private lemma bound_I1_ue {a b μ M_ut1 : ℝ} (hab : a < b)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_t₁ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hut1_linf : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab u_t₁.1 x| ≤ M_ut1) :
    μ * (-2 * ∫ x in a..b,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t₁.1 : ℝ → ℝ) x) ≤
      (1 / 8 : ℝ) * ‖W1p.gradient θ‖ ^ 2 +
        8 * μ ^ 2 * M_ut1 ^ 2 * ‖W1p.value θ‖ ^ 2 := by
  have hi_lhs : Integrable (fun x ↦
      -2 * μ * ((W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x *
        (W1p.value u_t₁.1 : ℝ → ℝ) x)) (volume.restrict (Ioo a b)) := by
    refine (((Lp.memLp (W1p.value θ)).integrable_mul
        (Lp.memLp (W1p.gradient θ))).norm.const_mul (2 * |μ| * M_ut1)).mono' ?_ ?_
    · exact (aestronglyMeasurable_const.mul
        (((Lp.aestronglyMeasurable (W1p.value θ)).mul
          (Lp.aestronglyMeasurable (W1p.gradient θ))).mul
          (Lp.aestronglyMeasurable (W1p.value u_t₁.1))))
    · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u_t₁.1] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hx]
      calc 2 * |μ| * (|(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| *
            |W1p.intervalRepresentativeL hab u_t₁.1 (projIcc a b hab.le x)|)
          ≤ 2 * |μ| * (|(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| * M_ut1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hut1_linf _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
              (by positivity)
        _ = 2 * |μ| * M_ut1 * (|(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x|) := by
            ring
  have hi1_r : Integrable (fun x ↦ (1 / 8 : ℝ) * (W1p.gradient θ : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient θ)).integrable_sq.const_mul _
  have hi2_r : Integrable (fun x ↦ 8 * μ ^ 2 * M_ut1 ^ 2 * (W1p.value θ : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.value θ)).integrable_sq.const_mul _
  have hmono := integral_mono_ae hi_lhs (hi1_r.add hi2_r) ?_
  · dsimp only [Pi.add_apply] at hmono
    rw [MeasureTheory.integral_const_mul, integral_add hi1_r hi2_r,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← norm_lp_sq_eq_integral_Ioo_ue hab.le (W1p.gradient θ),
      ← norm_lp_sq_eq_integral_Ioo_ue hab.le (W1p.value θ)] at hmono
    rw [show μ * (-2 * ∫ x in a..b, (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x *
        (W1p.value u_t₁.1 : ℝ → ℝ) x) =
        -2 * μ * ∫ x in Ioo a b, (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x *
          (W1p.value u_t₁.1 : ℝ → ℝ) x by
      rw [intervalIntegral_eq_setIntegral_Ioo_ue hab.le]; ring]
    exact hmono
  · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u_t₁.1] with x hx
    have h1 : -2 * μ * ((W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x *
        (W1p.value u_t₁.1 : ℝ → ℝ) x) ≤
        2 * |μ| * M_ut1 * |(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| := by
      calc -2 * μ * ((W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x *
            (W1p.value u_t₁.1 : ℝ → ℝ) x)
          ≤ |-2 * μ * ((W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x *
              (W1p.value u_t₁.1 : ℝ → ℝ) x)| := le_abs_self _
        _ = 2 * |μ| * (|(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| *
              |W1p.intervalRepresentativeL hab u_t₁.1 (projIcc a b hab.le x)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hx]
        _ ≤ 2 * |μ| * (|(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| * M_ut1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hut1_linf _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
              (by positivity)
        _ = 2 * |μ| * M_ut1 * |(W1p.value θ : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| := by
            ring
    dsimp only [Pi.add_apply]
    rw [← sq_abs μ, ← sq_abs ((W1p.gradient θ : ℝ → ℝ) x), ← sq_abs ((W1p.value θ : ℝ → ℝ) x)]
    nlinarith only [h1,
      sq_nonneg (|(W1p.gradient θ : ℝ → ℝ) x| - 8 * |μ| * M_ut1 * |(W1p.value θ : ℝ → ℝ) x|)]

private lemma bound_I2_ue {a b μ C_2 : ℝ} (hab : a < b) (hC2 : 0 ≤ C_2)
    (θ₂ θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_t : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hθ2_grad : ‖W1p.gradient θ₂‖ ≤ C_2) :
    -μ * ∫ x in a..b,
        (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x ≤
      (1 / 8 : ℝ) * ‖W1p.gradient θ‖ ^ 2 + (1 / 8 : ℝ) * ‖W1p.value θ‖ ^ 2 +
        2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 * ‖W1p.value u_t.1‖ ^ 2 := by
  have := isFiniteMeasure_Ioo_ue a b
  have hcs_sq : (∫ x in Ioo a b, |(W1p.value u_t.1 : ℝ → ℝ) x| *
      |(W1p.gradient θ₂ : ℝ → ℝ) x|) ^ 2 ≤
      ‖W1p.value u_t.1‖ ^ 2 * ‖W1p.gradient θ₂‖ ^ 2 := by
    have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (Lp.memLp (W1p.value u_t.1)).abs (Lp.memLp (W1p.gradient θ₂)).abs
    change (∫ x in Ioo a b, |(W1p.value u_t.1 : ℝ → ℝ) x| * |(W1p.gradient θ₂ : ℝ → ℝ) x|) ^ 2 ≤
      (∫ x in Ioo a b, |(W1p.value u_t.1 : ℝ → ℝ) x| ^ 2) *
        (∫ x in Ioo a b, |(W1p.gradient θ₂ : ℝ → ℝ) x| ^ 2) at h
    have h1 : ∫ x in Ioo a b, (|(W1p.value u_t.1 : ℝ → ℝ) x|) ^ 2 = ‖W1p.value u_t.1‖ ^ 2 := by
      rw [norm_lp_sq_eq_integral_Ioo_ue hab.le]
      exact integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
    have h2 : ∫ x in Ioo a b, (|(W1p.gradient θ₂ : ℝ → ℝ) x|) ^ 2 = ‖W1p.gradient θ₂‖ ^ 2 := by
      rw [norm_lp_sq_eq_integral_Ioo_ue hab.le]
      exact integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
    rwa [h1, h2] at h
  have hcs : ∫ x in Ioo a b, |(W1p.value u_t.1 : ℝ → ℝ) x| * |(W1p.gradient θ₂ : ℝ → ℝ) x| ≤
      ‖W1p.value u_t.1‖ * C_2 := by
    have hle : (∫ x in Ioo a b, |(W1p.value u_t.1 : ℝ → ℝ) x| *
        |(W1p.gradient θ₂ : ℝ → ℝ) x|) ^ 2 ≤ (‖W1p.value u_t.1‖ * C_2) ^ 2 := by
      rw [mul_pow]
      exact hcs_sq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hθ2_grad 2) (sq_nonneg _))
    exact le_of_sq_le_sq hle (mul_nonneg (norm_nonneg _) hC2)
  have hi_abs : Integrable (fun x ↦
      (sobolevIntervalConst (b - a) * ‖θ‖) *
        (|(W1p.value u_t.1 : ℝ → ℝ) x| * |(W1p.gradient θ₂ : ℝ → ℝ) x|))
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp (W1p.value u_t.1)).abs.integrable_mul
      (Lp.memLp (W1p.gradient θ₂)).abs).const_mul _
  have hi_int : Integrable (fun x ↦
      (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) := by
    refine (((Lp.memLp (W1p.value u_t.1)).integrable_mul
        (Lp.memLp (W1p.gradient θ₂))).norm.const_mul
        (sobolevIntervalConst (b - a) * ‖θ‖)).mono' ?_ ?_
    · exact (((Lp.aestronglyMeasurable (W1p.value u_t.1)).mul
        (Lp.aestronglyMeasurable (W1p.gradient θ₂))).mul
        (Lp.aestronglyMeasurable (W1p.value θ)))
    · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul,
        mul_comm (sobolevIntervalConst (b - a) * ‖θ‖), hx]
      exact mul_le_mul_of_nonneg_left
        (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab θ (projIcc a b hab.le x))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hpt_bd : |∫ x in Ioo a b, (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
      (W1p.value θ : ℝ → ℝ) x| ≤
      (sobolevIntervalConst (b - a) * ‖θ‖) * (‖W1p.value u_t.1‖ * C_2) := by
    refine (abs_integral_le_integral_abs.trans
      (integral_mono_ae hi_int.abs hi_abs ?_)).trans ?_
    · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ] with x hx
      rw [abs_mul, abs_mul, hx, mul_comm (sobolevIntervalConst (b - a) * ‖θ‖)]
      exact mul_le_mul_of_nonneg_left
        (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab θ (projIcc a b hab.le x))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcs
        (mul_nonneg (sobolevIntervalConst_nonneg _) (norm_nonneg _))
  have hmain : -μ * ∫ x in a..b, (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
      (W1p.value θ : ℝ → ℝ) x ≤
      (|μ| * sobolevIntervalConst (b - a) * C_2) * ‖θ‖ * ‖W1p.value u_t.1‖ := by
    rw [intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
    calc -μ * ∫ x in Ioo a b, (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
          (W1p.value θ : ℝ → ℝ) x
        ≤ |-μ * ∫ x in Ioo a b, (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
            (W1p.value θ : ℝ → ℝ) x| := le_abs_self _
      _ = |μ| * |∫ x in Ioo a b, (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
            (W1p.value θ : ℝ → ℝ) x| := by rw [abs_mul, abs_neg]
      _ ≤ |μ| * ((sobolevIntervalConst (b - a) * ‖θ‖) * (‖W1p.value u_t.1‖ * C_2)) :=
          mul_le_mul_of_nonneg_left hpt_bd (abs_nonneg _)
      _ = (|μ| * sobolevIntervalConst (b - a) * C_2) * ‖θ‖ * ‖W1p.value u_t.1‖ := by ring
  have hnorm_sq : ‖θ‖ ^ 2 = ‖W1p.value θ‖ ^ 2 + ‖W1p.gradient θ‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq θ
  have hsq : (|μ| * sobolevIntervalConst (b - a) * C_2) ^ 2 =
      (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, ← mul_pow, ← mul_pow]
  rw [← hsq]
  nlinarith only [hmain, hnorm_sq,
    sq_nonneg (‖θ‖ - 4 * (|μ| * sobolevIntervalConst (b - a) * C_2) * ‖W1p.value u_t.1‖)]

private lemma bound_I3_ue {a b μ M_θ2 : ℝ} (hab : a < b)
    (θ₂ θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_t : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hθ2_linf : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab θ₂ x| ≤ M_θ2) :
    -μ * ∫ x in a..b,
        (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x ≤
      (1 / 8 : ℝ) * ‖W1p.gradient θ‖ ^ 2 +
        2 * μ ^ 2 * M_θ2 ^ 2 * ‖W1p.value u_t.1‖ ^ 2 := by
  have hi_lhs : Integrable (fun x ↦
      -μ * ((W1p.value u_t.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x *
        (W1p.gradient θ : ℝ → ℝ) x)) (volume.restrict (Ioo a b)) := by
    refine (((Lp.memLp (W1p.value u_t.1)).integrable_mul
        (Lp.memLp (W1p.gradient θ))).norm.const_mul (|μ| * M_θ2)).mono' ?_ ?_
    · exact (aestronglyMeasurable_const.mul
        (((Lp.aestronglyMeasurable (W1p.value u_t.1)).mul
          (Lp.aestronglyMeasurable (W1p.value θ₂))).mul
          (Lp.aestronglyMeasurable (W1p.gradient θ))))
    · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₂] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_neg, abs_mul, abs_mul,
        abs_mul, hx]
      calc |μ| * (|(W1p.value u_t.1 : ℝ → ℝ) x| *
            |W1p.intervalRepresentativeL hab θ₂ (projIcc a b hab.le x)| *
            |(W1p.gradient θ : ℝ → ℝ) x|)
          ≤ |μ| * (|(W1p.value u_t.1 : ℝ → ℝ) x| * M_θ2 * |(W1p.gradient θ : ℝ → ℝ) x|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hθ2_linf _) (abs_nonneg _)) (abs_nonneg _))
              (abs_nonneg _)
        _ = |μ| * M_θ2 * (|(W1p.value u_t.1 : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x|) := by
            ring
  have hi1_r : Integrable (fun x ↦ (1 / 8 : ℝ) * (W1p.gradient θ : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient θ)).integrable_sq.const_mul _
  have hi2_r : Integrable (fun x ↦ 2 * μ ^ 2 * M_θ2 ^ 2 * (W1p.value u_t.1 : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.value u_t.1)).integrable_sq.const_mul _
  have hmono := integral_mono_ae hi_lhs (hi1_r.add hi2_r) ?_
  · dsimp only [Pi.add_apply] at hmono
    rw [MeasureTheory.integral_const_mul, integral_add hi1_r hi2_r,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← norm_lp_sq_eq_integral_Ioo_ue hab.le (W1p.gradient θ),
      ← norm_lp_sq_eq_integral_Ioo_ue hab.le (W1p.value u_t.1)] at hmono
    rwa [intervalIntegral_eq_setIntegral_Ioo_ue hab.le]
  · filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₂] with x hx
    have h1 : -μ * ((W1p.value u_t.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x *
        (W1p.gradient θ : ℝ → ℝ) x) ≤
        |μ| * M_θ2 * |(W1p.value u_t.1 : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| := by
      calc -μ * ((W1p.value u_t.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x *
            (W1p.gradient θ : ℝ → ℝ) x)
          ≤ |-μ * ((W1p.value u_t.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x *
              (W1p.gradient θ : ℝ → ℝ) x)| := le_abs_self _
        _ = |μ| * (|(W1p.value u_t.1 : ℝ → ℝ) x| *
              |W1p.intervalRepresentativeL hab θ₂ (projIcc a b hab.le x)| *
              |(W1p.gradient θ : ℝ → ℝ) x|) := by
            rw [abs_mul, abs_neg, abs_mul, abs_mul, hx]
        _ ≤ |μ| * (|(W1p.value u_t.1 : ℝ → ℝ) x| * M_θ2 * |(W1p.gradient θ : ℝ → ℝ) x|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hθ2_linf _) (abs_nonneg _)) (abs_nonneg _))
              (abs_nonneg _)
        _ = |μ| * M_θ2 * |(W1p.value u_t.1 : ℝ → ℝ) x| * |(W1p.gradient θ : ℝ → ℝ) x| := by
            ring
    dsimp only [Pi.add_apply]
    rw [← sq_abs μ, ← sq_abs ((W1p.gradient θ : ℝ → ℝ) x), ← sq_abs ((W1p.value u_t.1 : ℝ → ℝ) x)]
    nlinarith only [h1,
      sq_nonneg (|(W1p.gradient θ : ℝ → ℝ) x| - 4 * |μ| * M_θ2 * |(W1p.value u_t.1 : ℝ → ℝ) x|)]

/-- Pointwise-in-time energy derivative bound (`\eqref{uniin2}` + `\eqref{prawie}`) absorbing all
`‖θ_x‖²` terms into `-‖θ_x‖²` for `ϵ = 1/8`. -/
theorem energy_deriv_bound_at {a b μ M_ut1 M_θ2 C_2 : ℝ} (hab : a < b) (hC2 : 0 ≤ C_2)
    (θ₂ θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_t₁ u_t : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {lhs_mom rhs_θt : ℝ}
    (hmom_eq : lhs_mom = μ * ⟪W1p.gradient θ, W1p.value u_t.1⟫_ℝ)
    (hent_eq : rhs_θt + ‖W1p.gradient θ‖ ^ 2 =
      μ * (∫ x in a..b,
        (W1p.value θ : ℝ → ℝ) x ^ 2 * (W1p.gradient u_t₁.1 : ℝ → ℝ) x) +
      μ * (∫ x in a..b,
        (W1p.value θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x * (W1p.gradient u_t.1 : ℝ → ℝ) x))
    (hut1_linf : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab u_t₁.1 x| ≤ M_ut1)
    (hθ2_linf : ∀ x : Icc a b, |W1p.intervalRepresentativeL hab θ₂ x| ≤ M_θ2)
    (hθ2_grad : ‖W1p.gradient θ₂‖ ≤ C_2) :
    lhs_mom + rhs_θt ≤
      (8 * μ ^ 2 * M_ut1 ^ 2 + 1 / 8) * ‖W1p.value θ‖ ^ 2 +
        (2 * μ ^ 2 + 2 * (μ * sobolevIntervalConst (b - a) * C_2) ^ 2 +
          2 * μ ^ 2 * M_θ2 ^ 2) * ‖W1p.value u_t.1‖ ^ 2 := by
  have hmom_le : lhs_mom ≤ (1 / 8 : ℝ) * ‖W1p.gradient θ‖ ^ 2 +
      2 * μ ^ 2 * ‖W1p.value u_t.1‖ ^ 2 := by
    rw [hmom_eq]
    have h1 : μ * ⟪W1p.gradient θ, W1p.value u_t.1⟫_ℝ ≤
        |μ| * ‖W1p.gradient θ‖ * ‖W1p.value u_t.1‖ := by
      calc μ * ⟪W1p.gradient θ, W1p.value u_t.1⟫_ℝ
          ≤ |μ * ⟪W1p.gradient θ, W1p.value u_t.1⟫_ℝ| := le_abs_self _
        _ = |μ| * |⟪W1p.gradient θ, W1p.value u_t.1⟫_ℝ| := abs_mul _ _
        _ ≤ |μ| * (‖W1p.gradient θ‖ * ‖W1p.value u_t.1‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = |μ| * ‖W1p.gradient θ‖ * ‖W1p.value u_t.1‖ := by ring
    rw [← sq_abs μ]
    nlinarith only [h1, sq_nonneg (‖W1p.gradient θ‖ - 4 * |μ| * ‖W1p.value u_t.1‖)]
  have hibp1 := ibp_theta_sq_ut1 hab θ u_t₁
  have hibp2 := ibp_theta2_theta_ut hab θ₂ θ u_t
  have hent_split : rhs_θt + ‖W1p.gradient θ‖ ^ 2 =
      (μ * (-2 * ∫ x in a..b,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t₁.1 : ℝ → ℝ) x)) +
      (-μ * ∫ x in a..b,
        (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x) +
      (-μ * ∫ x in a..b,
        (W1p.value u_t.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x) := by
    rw [hent_eq, hibp1, hibp2]; ring
  have hI1_le := bound_I1_ue (μ := μ) hab θ u_t₁ hut1_linf
  have hI2_le := bound_I2_ue (μ := μ) hab hC2 θ₂ θ u_t hθ2_grad
  have hI3_le := bound_I3_ue (μ := μ) hab θ₂ θ u_t hθ2_linf
  linarith only [hmom_le, hent_split, hI1_le, hI2_le, hI3_le, sq_nonneg ‖W1p.gradient θ‖]

end Papers.arxiv_2303_12522
