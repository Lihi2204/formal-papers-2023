module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeraoulia Rafik, "Amazing behavior and
   transition to chaos of some sequences using Collatz like problems and Quibic duffing",
   arXiv:2302.01904 (v1), https://arxiv.org/abs/2302.01904v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_01904.CubicQuinticDuffing
public import «Papers».arxiv_2302_01904.CubicQuinticHomoclinic
public import Mathlib.MeasureTheory.Integral.ExpDecay

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Positivity

/-!
# Cubic-Quintic Duffing Melnikov Integral and Chaos-Suppression Threshold

This module formalizes the Melnikov integral, its unconditional exponential-decay integrability,
periodicity, odd-parity reduction, strict positivity of the damping dissipation integral, and the
chaos-suppression / zero-crossing thresholds (Section 5 eq. `(M5)` and Appendix eqs. `(c5)`–`(c6)`)
of Zeraoulia Rafik, *"Amazing behavior and transition to chaos of some sequences using Collatz like
problems and Quibic duffing"* (`arXiv:2302.01904v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_01904.duffingMelnikov`,
  `Papers.arxiv_2302_01904.integrable_deriv_duffingHomoclinicPos`,
  `Papers.arxiv_2302_01904.integrable_deriv_duffingHomoclinicPos_sq`,
  `Papers.arxiv_2302_01904.integrable_deriv_duffingHomoclinicPos_trig`,
  `Papers.arxiv_2302_01904.integrable_duffingMelnikovIntegrand`,
  `Papers.arxiv_2302_01904.periodic_duffingMelnikov`,
  `Papers.arxiv_2302_01904.duffingMelnikov_eq`,
  `Papers.arxiv_2302_01904.dissipationIntegral_pos`,
  `Papers.arxiv_2302_01904.duffingMelnikov_neg_of_damping_dominates`,
  `Papers.arxiv_2302_01904.exists_duffingMelnikov_eq_zero_of_forcing_dominates`,
  `Papers.arxiv_2302_01904.duffing_intended_domain_witness`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.01904v1`):
  - Section 5 eq. `(M5)` & Appendix eqs. `(c5)`–`(c6)` (lines 500–508, 643–651):
    `duffingMelnikov`, `integrable_duffingMelnikovIntegrand`, `periodic_duffingMelnikov`,
    `duffingMelnikov_eq`, `dissipationIntegral_pos`, `duffingMelnikov_neg_of_damping_dominates`,
    `exists_duffingMelnikov_eq_zero_of_forcing_dominates`, `duffing_intended_domain_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01904

open Filter Function MeasureTheory Set
open scoped Topology

section MelnikovIntegral

/-- Melnikov integral
$M(t_0) = \int_{-\infty}^{+\infty} \dot{x}^0(t)\bigl[\gamma \cos(\omega(t + t_0)) -
\delta \dot{x}^0(t)\bigr]\,dt$
for the cubic-quintic Duffing homoclinic orbit `duffingHomoclinicPos a b c`. -/
noncomputable def duffingMelnikov (a b c γ ω δ t₀ : ℝ) : ℝ :=
  ∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t *
    (γ * Real.cos (ω * (t + t₀)) - δ * deriv (duffingHomoclinicPos a b c) t)

/-- Definitional unfolding of `duffingMelnikov`. -/
lemma duffingMelnikov_def (a b c γ ω δ t₀ : ℝ) :
    duffingMelnikov a b c γ ω δ t₀ =
      ∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t *
        (γ * Real.cos (ω * (t + t₀)) - δ * deriv (duffingHomoclinicPos a b c) t) := rfl

/-- Evaluation lemma for `duffingMelnikov`. -/
@[simp, grind =]
lemma duffingMelnikov_apply (a b c γ ω δ t₀ : ℝ) :
    duffingMelnikov a b c γ ω δ t₀ =
      ∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t *
        (γ * Real.cos (ω * (t + t₀)) - δ * deriv (duffingHomoclinicPos a b c) t) := rfl

private lemma integrable_exp_neg_abs {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ ↦ Real.exp (-(k * |t|))) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-k * t)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hk
  have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp (-(k * |t|))) (Ioi 0) := by
    refine hIoi.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
    ring_nf
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-(k * |t|))) (Iic 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr hIci
    have hpre : ((fun t : ℝ ↦ -t) ⁻¹' Ioi 0) = Iio (0 : ℝ) := by
      ext t; simp
    rw [hpre] at hcomp
    have hIio : IntegrableOn (fun t : ℝ ↦ Real.exp (-(k * |t|))) (Iio 0) := by
      refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Iio
      simp [abs_neg]
    exact (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr hIio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIci

/-- Unconditional integrability of `deriv (duffingHomoclinicPos a b c)` on `ℝ` for `0 < a` and
`0 < c`. -/
theorem integrable_deriv_duffingHomoclinicPos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Integrable (deriv (duffingHomoclinicPos a b c)) := by
  have hc1 : ContDiff ℝ 1 (deriv (duffingHomoclinicPos a b c)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_duffingHomoclinicPos ha hc)).2.2
  have haes : AEStronglyMeasurable (deriv (duffingHomoclinicPos a b c)) :=
    hc1.continuous.aestronglyMeasurable
  set C := duffingHomoclinicAmp a b c * Real.sqrt a /
      ((1 + duffingHomoclinicLambda a b c) *
        Real.sqrt (1 + duffingHomoclinicLambda a b c)) * 2
  have hint : Integrable (fun t : ℝ ↦ C * Real.exp (-(Real.sqrt a * |t|))) :=
    (integrable_exp_neg_abs (Real.sqrt_pos.mpr ha)).const_mul C
  refine hint.mono haes (Filter.Eventually.of_forall fun t ↦ ?_)
  have hle := abs_deriv_duffingHomoclinicPos_le (b := b) ha hc t
  have hC_pos : 0 ≤ C * Real.exp (-(Real.sqrt a * |t|)) := by
    have hr := one_add_duffingHomoclinicLambda_pos (b := b) ha hc
    have hA := duffingHomoclinicAmp_pos (b := b) ha hc
    positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hC_pos]
  linarith

/-- Unconditional integrability of `(deriv (duffingHomoclinicPos a b c)) ^ 2` on `ℝ` for `0 < a`
and `0 < c`. -/
theorem integrable_deriv_duffingHomoclinicPos_sq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (deriv (duffingHomoclinicPos a b c) t) ^ 2) := by
  have hc1 : ContDiff ℝ 1 (deriv (duffingHomoclinicPos a b c)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_duffingHomoclinicPos ha hc)).2.2
  have haes : AEStronglyMeasurable (fun t : ℝ ↦ (deriv (duffingHomoclinicPos a b c) t) ^ 2) :=
    (hc1.continuous.pow 2).aestronglyMeasurable
  set C0 := duffingHomoclinicAmp a b c * Real.sqrt a /
      ((1 + duffingHomoclinicLambda a b c) *
        Real.sqrt (1 + duffingHomoclinicLambda a b c)) * 2
  have hC0 : 0 ≤ C0 := by
    have hr := one_add_duffingHomoclinicLambda_pos (b := b) ha hc
    have hA := duffingHomoclinicAmp_pos (b := b) ha hc
    positivity
  have hbound_int : Integrable (fun t : ℝ ↦ C0 * |deriv (duffingHomoclinicPos a b c) t|) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_deriv_duffingHomoclinicPos (b := b) ha hc).norm.const_mul C0
  refine hbound_int.mono haes (Filter.Eventually.of_forall fun t ↦ ?_)
  have hle : |deriv (duffingHomoclinicPos a b c) t| ≤ C0 := by
    have h1 := abs_deriv_duffingHomoclinicPos_le (b := b) ha hc t
    have hexp : Real.exp (-(Real.sqrt a * |t|)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.sqrt a * |t| := mul_nonneg (Real.sqrt_nonneg a) (abs_nonneg t)
      linarith
    calc |deriv (duffingHomoclinicPos a b c) t|
        ≤ C0 * Real.exp (-(Real.sqrt a * |t|)) := by linarith
      _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hexp hC0
      _ = C0 := mul_one C0
  rw [Real.norm_eq_abs, abs_sq, Real.norm_of_nonneg (mul_nonneg hC0 (abs_nonneg _)), sq,
    ← abs_mul_abs_self]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Unconditional integrability of `deriv x^0(t) * cos(ω t)` and `deriv x^0(t) * sin(ω t)` on
`ℝ` for `0 < a` and `0 < c`. -/
theorem integrable_deriv_duffingHomoclinicPos_trig {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ deriv (duffingHomoclinicPos a b c) t * Real.cos (ω * t)) ∧
      Integrable (fun t : ℝ ↦ deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)) := by
  have hc1 : ContDiff ℝ 1 (deriv (duffingHomoclinicPos a b c)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_duffingHomoclinicPos ha hc)).2.2
  have hint := (integrable_deriv_duffingHomoclinicPos (b := b) ha hc).norm
  constructor
  · refine hint.mono (hc1.continuous.mul (Real.continuous_cos.comp (continuous_const.mul
        continuous_id))).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · refine hint.mono (hc1.continuous.mul (Real.continuous_sin.comp (continuous_const.mul
        continuous_id))).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Unconditional integrability of the full Melnikov integrand on `ℝ` for `0 < a` and `0 < c`. -/
theorem integrable_duffingMelnikovIntegrand {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (γ ω δ t₀ : ℝ) :
    Integrable (fun t : ℝ ↦ deriv (duffingHomoclinicPos a b c) t *
      (γ * Real.cos (ω * (t + t₀)) - δ * deriv (duffingHomoclinicPos a b c) t)) := by
  have htrig := integrable_deriv_duffingHomoclinicPos_trig (b := b) ha hc ω
  have hcos : Integrable (fun t : ℝ ↦
      γ * Real.cos (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.cos (ω * t))) :=
    htrig.1.const_mul _
  have hsin : Integrable (fun t : ℝ ↦
      γ * Real.sin (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t))) :=
    htrig.2.const_mul _
  have hsq : Integrable (fun t : ℝ ↦
      δ * (deriv (duffingHomoclinicPos a b c) t) ^ 2) :=
    (integrable_deriv_duffingHomoclinicPos_sq ha hc).const_mul δ
  have heq : (fun t : ℝ ↦ deriv (duffingHomoclinicPos a b c) t *
      (γ * Real.cos (ω * (t + t₀)) - δ * deriv (duffingHomoclinicPos a b c) t)) =
      fun t ↦
        γ * Real.cos (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.cos (ω * t)) -
          γ * Real.sin (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)) -
          δ * (deriv (duffingHomoclinicPos a b c) t) ^ 2 := by
    funext t
    rw [show ω * (t + t₀) = ω * t + ω * t₀ by ring, Real.cos_add]
    ring
  rw [heq]
  exact (hcos.sub hsin).sub hsq

/-- Periodicity of the Melnikov function `duffingMelnikov` in `t₀` whenever `ω ≠ 0`. -/
theorem periodic_duffingMelnikov {a b c γ ω δ : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (duffingMelnikov a b c γ ω δ) (2 * Real.pi / |ω|) := by
  intro t₀
  rw [duffingMelnikov_apply, duffingMelnikov_apply]
  congr 1 with t
  have hper : Real.cos (ω * (t + (t₀ + 2 * Real.pi / |ω|))) = Real.cos (ω * (t + t₀)) := by
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · rw [abs_of_neg hneg]
      have hid : ω * (t + (t₀ + 2 * Real.pi / -ω)) = ω * (t + t₀) - 2 * Real.pi := by
        field_simp [hω]
        ring
      rw [hid, Real.cos_sub_two_pi]
    · rw [abs_of_pos hpos]
      have hid : ω * (t + (t₀ + 2 * Real.pi / ω)) = ω * (t + t₀) + 2 * Real.pi := by
        field_simp [hω]
        ring
      rw [hid, Real.cos_add_two_pi]
  rw [hper]

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, f (-t) = -f t) :
    ∫ t : ℝ, f t = 0 := by
  have hcomp : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp'
      (f := (Homeomorph.neg ℝ).toMeasurableEquiv) f
  have hneg : ∫ t : ℝ, f (-t) = -(∫ t : ℝ, f t) := by
    simp_rw [hf, integral_neg]
  linarith

/-- Exact parity decomposition of `duffingMelnikov`: because `duffingHomoclinicPos` is even and
its derivative is odd, the `cos(ω t)` component vanishes identically and
`M(t₀) = -γ sin(ω t₀) ∫ (x⁰)'(t) sin(ω t) dt - δ ∫ (x⁰)'(t)² dt`. -/
theorem duffingMelnikov_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (γ ω δ t₀ : ℝ) :
    duffingMelnikov a b c γ ω δ t₀ =
      -γ * Real.sin (ω * t₀) *
          (∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)) -
        δ * (∫ t : ℝ, (deriv (duffingHomoclinicPos a b c) t) ^ 2) := by
  have htrig := integrable_deriv_duffingHomoclinicPos_trig (b := b) ha hc ω
  have hsq : Integrable (fun t : ℝ ↦ (deriv (duffingHomoclinicPos a b c) t) ^ 2) :=
    integrable_deriv_duffingHomoclinicPos_sq ha hc
  have hcos_odd : ∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t * Real.cos (ω * t) = 0 := by
    refine integral_odd_eq_zero fun t ↦ ?_
    rw [deriv_duffingHomoclinicPos_neg ha hc t, mul_neg, Real.cos_neg]
    ring
  have heq : (fun t : ℝ ↦ deriv (duffingHomoclinicPos a b c) t *
      (γ * Real.cos (ω * (t + t₀)) - δ * deriv (duffingHomoclinicPos a b c) t)) =
      fun t ↦
        (γ * Real.cos (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.cos (ω * t)) -
          γ * Real.sin (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t))) -
          δ * (deriv (duffingHomoclinicPos a b c) t) ^ 2 := by
    funext t
    rw [show ω * (t + t₀) = ω * t + ω * t₀ by ring, Real.cos_add]
    ring
  rw [duffingMelnikov_apply, heq]
  have hsub1 : Integrable (fun t : ℝ ↦
      γ * Real.cos (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.cos (ω * t)) -
        γ * Real.sin (ω * t₀) * (deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t))) :=
    (htrig.1.const_mul _).sub (htrig.2.const_mul _)
  rw [integral_sub hsub1 (hsq.const_mul _),
    integral_sub (htrig.1.const_mul _) (htrig.2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hcos_odd]
  ring

/-- Strictly positive damping dissipation integral: `0 < ∫ (x⁰)'(t)² dt` for all `0 < a` and
`0 < c`. -/
theorem dissipationIntegral_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < ∫ t : ℝ, (deriv (duffingHomoclinicPos a b c) t) ^ 2 := by
  have hc1 : ContDiff ℝ 1 (deriv (duffingHomoclinicPos a b c)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_duffingHomoclinicPos ha hc)).2.2
  have hcont : Continuous (fun t : ℝ ↦ (deriv (duffingHomoclinicPos a b c) t) ^ 2) :=
    hc1.continuous.pow 2
  have hint := integrable_deriv_duffingHomoclinicPos_sq (b := b) ha hc
  have hnonneg : (0 : ℝ → ℝ) ≤ fun t : ℝ ↦ (deriv (duffingHomoclinicPos a b c) t) ^ 2 :=
    fun t ↦ sq_nonneg _
  have hne0 : (deriv (duffingHomoclinicPos a b c) 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    rw [deriv_duffingHomoclinicPos_eq ha hc 1]
    have hA := (duffingHomoclinicAmp_pos (b := b) ha hc).ne'
    have hsa := (Real.sqrt_pos.mpr ha).ne'
    have hcosh := (Real.cosh_pos (Real.sqrt a * 1)).ne'
    have hsinh : Real.sinh (Real.sqrt a * 1) ≠ 0 := by
      rw [mul_one]
      exact Real.sinh_eq_zero.not.mpr hsa
    have hD := cosh_sq_add_lambda_strict_pos (b := b) ha hc (Real.sqrt a * 1)
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) hsa) hcosh) hsinh)
      (mul_ne_zero hD.ne' (Real.sqrt_pos.mpr hD).ne')
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hne0

/-- Chaos-suppression / no-transverse-zero criterion: when `δ > 0` and the damping dissipation
`δ ∫ (x⁰)'(t)² dt` strictly dominates `|γ| |∫ (x⁰)'(t) sin(ω t) dt|`, `duffingMelnikov` is
strictly negative for all `t₀ : ℝ`, so no simple Melnikov zeros occur. -/
theorem duffingMelnikov_neg_of_damping_dominates {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {γ ω δ : ℝ}
    (hdom : |γ| * |∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)| <
      δ * ∫ t : ℝ, (deriv (duffingHomoclinicPos a b c) t) ^ 2) (t₀ : ℝ) :
    duffingMelnikov a b c γ ω δ t₀ < 0 := by
  rw [duffingMelnikov_eq ha hc]
  set I := ∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)
  set J := ∫ t : ℝ, (deriv (duffingHomoclinicPos a b c) t) ^ 2
  have hle : |-γ * Real.sin (ω * t₀) * I| ≤ |γ| * |I| := by
    rw [abs_mul, abs_mul, abs_neg]
    calc |γ| * |Real.sin (ω * t₀)| * |I|
        ≤ |γ| * 1 * |I| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg γ)) (abs_nonneg I)
      _ = |γ| * |I| := by ring
  linarith [le_abs_self (-γ * Real.sin (ω * t₀) * I)]

/-- Melnikov zero-crossing criterion: when `|γ| |∫ (x⁰)'(t) sin(ω t) dt| > |δ| ∫ (x⁰)'(t)² dt`
(with `ω ≠ 0`), `duffingMelnikov` attains both strictly positive and strictly negative values and
therefore admits a zero `t₀` with `duffingMelnikov a b c γ ω δ t₀ = 0`. -/
theorem exists_duffingMelnikov_eq_zero_of_forcing_dominates {a b c : ℝ} (ha : 0 < a)
    (hc : 0 < c) {γ ω δ : ℝ} (hω : ω ≠ 0)
    (hdom : |δ| * ∫ t : ℝ, (deriv (duffingHomoclinicPos a b c) t) ^ 2 <
      |γ| * |∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)|) :
    ∃ t₀ : ℝ, duffingMelnikov a b c γ ω δ t₀ = 0 := by
  set I := ∫ t : ℝ, deriv (duffingHomoclinicPos a b c) t * Real.sin (ω * t)
  set J := ∫ t : ℝ, (deriv (duffingHomoclinicPos a b c) t) ^ 2
  have hJ : 0 < J := dissipationIntegral_pos ha hc
  have hprod_ne : γ * I ≠ 0 := by
    intro h0
    have hzero : |γ| * |I| = 0 := by
      rw [← abs_mul, h0, abs_zero]
    have hnonneg : 0 ≤ |δ| * J := mul_nonneg (abs_nonneg δ) hJ.le
    linarith
  have habs_lt : |δ * J| < |γ * I| := by
    rw [abs_mul, abs_mul, abs_of_pos hJ]
    exact hdom
  let tPlus : ℝ := if 0 < -(γ * I) then (Real.pi / 2) / ω else (-Real.pi / 2) / ω
  let tMinus : ℝ := if 0 < -(γ * I) then (-Real.pi / 2) / ω else (Real.pi / 2) / ω
  have hM_plus : 0 < duffingMelnikov a b c γ ω δ tPlus := by
    rw [duffingMelnikov_eq ha hc]
    by_cases hneg : 0 < -(γ * I)
    · have htP : tPlus = (Real.pi / 2) / ω := ite_eq_left_iff.mpr fun h ↦ (h hneg).elim
      have hsin : Real.sin (ω * tPlus) = 1 := by
        rw [htP, mul_div_cancel₀ _ hω, Real.sin_pi_div_two]
      rw [show -γ * Real.sin (ω * tPlus) * I = -(γ * I) * Real.sin (ω * tPlus) by ring, hsin,
        mul_one]
      have hval : -(γ * I) = |γ * I| := by rw [← abs_neg, abs_of_pos hneg]
      linarith [le_abs_self (δ * J)]
    · have hpos_prod : 0 < γ * I := lt_of_le_of_ne (by linarith) hprod_ne.symm
      have htP : tPlus = (-Real.pi / 2) / ω := ite_eq_right_iff.mpr fun h ↦ (hneg h).elim
      have hsin : Real.sin (ω * tPlus) = -1 := by
        rw [htP, mul_div_cancel₀ _ hω, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
          Real.sin_neg, Real.sin_pi_div_two]
      rw [show -γ * Real.sin (ω * tPlus) * I = -(γ * I) * Real.sin (ω * tPlus) by ring, hsin]
      have hval : γ * I = |γ * I| := (abs_of_pos hpos_prod).symm
      linarith [le_abs_self (δ * J)]
  have hM_minus : duffingMelnikov a b c γ ω δ tMinus < 0 := by
    rw [duffingMelnikov_eq ha hc]
    by_cases hneg : 0 < -(γ * I)
    · have htM : tMinus = (-Real.pi / 2) / ω := ite_eq_left_iff.mpr fun h ↦ (h hneg).elim
      have hsin : Real.sin (ω * tMinus) = -1 := by
        rw [htM, mul_div_cancel₀ _ hω, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
          Real.sin_neg, Real.sin_pi_div_two]
      rw [show -γ * Real.sin (ω * tMinus) * I = -(γ * I) * Real.sin (ω * tMinus) by ring, hsin]
      have hval : -(γ * I) = |γ * I| := by rw [← abs_neg, abs_of_pos hneg]
      linarith [neg_le_abs (δ * J)]
    · have hpos_prod : 0 < γ * I := lt_of_le_of_ne (by linarith) hprod_ne.symm
      have htM : tMinus = (Real.pi / 2) / ω := ite_eq_right_iff.mpr fun h ↦ (hneg h).elim
      have hsin : Real.sin (ω * tMinus) = 1 := by
        rw [htM, mul_div_cancel₀ _ hω, Real.sin_pi_div_two]
      rw [show -γ * Real.sin (ω * tMinus) * I = -(γ * I) * Real.sin (ω * tMinus) by ring, hsin,
        mul_one]
      have hval : γ * I = |γ * I| := (abs_of_pos hpos_prod).symm
      linarith [neg_le_abs (δ * J)]
  have hcont_M : Continuous (duffingMelnikov a b c γ ω δ) := by
    have heq : duffingMelnikov a b c γ ω δ = fun t₀ ↦ -γ * Real.sin (ω * t₀) * I - δ * J :=
      funext fun t₀ ↦ duffingMelnikov_eq ha hc γ ω δ t₀
    rw [heq]
    exact ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).mul continuous_const).sub continuous_const
  rcases le_or_gt tMinus tPlus with hle | hlt
  · obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc hle hcont_M.continuousOn
      ⟨hM_minus.le, hM_plus.le⟩
    exact ⟨t₀, ht₀⟩
  · obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' hlt.le hcont_M.continuousOn
      ⟨hM_minus.le, hM_plus.le⟩
    exact ⟨t₀, ht₀⟩

/-- Joint intended-domain witness `(a, b, c) = (1, -1, 1)`: simultaneously satisfies `0 < a`,
`0 < c`, positive equilibrium `duffingEquilPos 1 (-1) 1 > 0`, classical Duffing ODE solubility and
`K = 0` homoclinic asymptotic connection for `duffingHomoclinicPos 1 (-1) 1`, phase-plane interior
trapping, unconditional Melnikov integrability, and strictly positive dissipation integral. -/
theorem duffing_intended_domain_witness :
    0 < (1 : ℝ) ∧
      0 < duffingEquilPos 1 (-1) 1 ∧
      0 < duffingStiffness 1 (-1) 1 (duffingEquilPos 1 (-1) 1) ∧
      IsCubicQuinticDuffingSol 1 (-1) 1 (duffingHomoclinicPos 1 (-1) 1) ∧
      (∀ t : ℝ, duffingEnergy 1 (-1) 1 (duffingHomoclinicPos 1 (-1) 1 t)
        (deriv (duffingHomoclinicPos 1 (-1) 1) t) = 0) ∧
      Tendsto (duffingHomoclinicPos 1 (-1) 1) atTop (𝓝 0) ∧
      Integrable (deriv (duffingHomoclinicPos 1 (-1) 1)) ∧
      0 < ∫ t : ℝ, (deriv (duffingHomoclinicPos 1 (-1) 1) t) ^ 2 :=
  ⟨one_pos, duffingEquilPos_pos one_pos one_pos,
    (duffingStiffness_duffingEquilPos_eq one_pos one_pos).2,
    isCubicQuinticDuffingSol_duffingHomoclinicPos one_pos one_pos,
    duffingEnergy_duffingHomoclinicPos one_pos one_pos,
    tendsto_duffingHomoclinicPos_atTop one_pos one_pos,
    integrable_deriv_duffingHomoclinicPos one_pos one_pos,
    dissipationIntegral_pos one_pos one_pos⟩

end MelnikovIntegral

end Papers.arxiv_2302_01904
