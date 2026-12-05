module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangmei Sun, Fangqin Ye, Liuchang Zhou, "A
   Ces\`aro-like operator from Besov spaces to some spaces of analytic functions",
   arXiv:2305.02717, https://arxiv.org/abs/2305.02717v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCarleson.Defs
public import PaperLib.Analysis.Complex.LogarithmicCarleson.Kernel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Reproducing-Kernel Characterizations on $[0, 1)$ (`arXiv:2305.02717`, Section 2)

Formalizes the four-way reproducing-kernel equivalences for $(\alpha, s)$-logarithmic Carleson
measures and vanishing $(\alpha, s)$-logarithmic Carleson measures on $[0, 1)$ from Section 2 of
Fangmei Sun, Fangqin Ye, and Liuchang Zhou, *"A Cesàro-like operator from Besov spaces to some
spaces of analytic functions"* (`arXiv:2305.02717v1`).

## Main declarations

* `Prop22CondII`, `Prop22CondIII`, `Prop22CondIV`, `prop_2_2_tfae`, `prop_2_2_i_iff_ii`,
  `prop_2_2_i_iff_iii`, `prop_2_2_i_iff_iv`: four-way reproducing-kernel equivalence for
  $(\alpha, s)$-logarithmic Carleson measures on $[0, 1)$.
* `Prop23CondII`, `Prop23CondIII`, `Prop23CondIV`, `prop_2_3_tfae`, `prop_2_3_i_iff_ii`,
  `prop_2_3_i_iff_iii`, `prop_2_3_i_iff_iv`: vanishing four-way reproducing-kernel equivalence on
  $[0, 1)$ as $|a| \to 1^-$.

## Source correspondence

In `main.tex` (`arXiv:2305.02717v1`):
* Proposition 2.2 (`\label{LemA}`, lines 294–392): `Prop22CondII`, `Prop22CondIII`,
  `Prop22CondIV`, `prop_2_2_tfae`, `prop_2_2_i_iff_ii`, `prop_2_2_i_iff_iii`,
  `prop_2_2_i_iff_iv`.
* Proposition 2.3 (`\label{LemB}`, lines 405–425): `Prop23CondII`, `Prop23CondIII`,
  `Prop23CondIV`, `prop_2_3_tfae`, `prop_2_3_i_iff_ii`, `prop_2_3_i_iff_iii`,
  `prop_2_3_i_iff_iv`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2305_02717

private lemma one_le_log_exp_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

private lemma measure_Ico_le_of_ratio_le {α s C : ℝ} (hC : 0 ≤ C)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t < 1)
    (hratio : Complex.unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C) :
    ν.real (Ico t 1) ≤ C * ((1 - t) ^ s / (Real.log (Real.exp 1 / (1 - t))) ^ α) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlog_pos : 0 < (Real.log (Real.exp 1 / (1 - t))) ^ α :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_log_exp_div h1t (by linarith))) α
  have hpow_pos : 0 < (1 - t) ^ s := Real.rpow_pos_of_pos h1t s
  rw [Complex.unitIntervalLogCarlesonRatio_def,
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Ico t 1)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hratio
  have hmul := (ENNReal.ofReal_le_ofReal_iff hC).mp hratio
  calc ν.real (Ico t 1)
      = (ν.real (Ico t 1) * ((Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s)) *
          ((1 - t) ^ s / (Real.log (Real.exp 1 / (1 - t))) ^ α) := by
        field_simp [hlog_pos.ne', hpow_pos.ne']
    _ ≤ C * ((1 - t) ^ s / (Real.log (Real.exp 1 / (1 - t))) ^ α) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)


/-! ### Four-Way Kernel Characterizations -/

section Propositions22And23

/-- Integrability and uniform boundedness on `Metric.ball (0 : ℂ) 1` of the radialized
reproducing-kernel integral
$\int_{[0, 1)} \frac{(1 - |a|)^t (\log(e / (1 - |a|)))^\alpha}{(1 - x)^r (1 - |a|x)^{s + t - r}}
\, d\nu(x)$. -/
def Prop22CondII (α s t r : ℝ) (ν : Measure ℝ) : Prop :=
  (∀ a ∈ ball (0 : ℂ) 1,
    IntegrableOn
      (fun x : ℝ ↦ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * (1 - ‖a‖ * x) ^ (s + t - r)))
      (Ico (0 : ℝ) 1) ν) ∧
  ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
    ∫ x in Ico (0 : ℝ) 1,
      (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * (1 - ‖a‖ * x) ^ (s + t - r)) ∂ν ≤ C

/-- Integrability and uniform boundedness on `Metric.ball (0 : ℂ) 1` of the modulus
reproducing-kernel integral
$\int_{[0, 1)} \frac{(1 - |a|)^t (\log(e / (1 - |a|)))^\alpha}{(1 - x)^r |1 - ax|^{s + t - r}}
\, d\nu(x)$. -/
def Prop22CondIII (α s t r : ℝ) (ν : Measure ℝ) : Prop :=
  (∀ a ∈ ball (0 : ℂ) 1,
    IntegrableOn
      (fun x : ℝ ↦ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)))
      (Ico (0 : ℝ) 1) ν) ∧
  ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
    ∫ x in Ico (0 : ℝ) 1,
      (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)) ∂ν ≤ C

/-- Integrability and uniform boundedness on `Metric.ball (0 : ℂ) 1` of the norm of the
complex-valued reproducing-kernel integral
$\left\|\int_{[0, 1)} \frac{(1 - |a|)^t (\log(e / (1 - |a|)))^\alpha}
{(1 - x)^r (1 - ax)^{s + t - r}} \, d\nu(x)\right\|$. -/
def Prop22CondIV (α s t r : ℝ) (ν : Measure ℝ) : Prop :=
  (∀ a ∈ ball (0 : ℂ) 1,
    IntegrableOn
      (fun x : ℝ ↦
        (((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α : ℝ) : ℂ) /
          (((1 - x) ^ r : ℝ) * (1 - a * (x : ℂ)) ^ ((s + t - r : ℝ) : ℂ)))
      (Ico (0 : ℝ) 1) ν) ∧
  ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
    ‖∫ x in Ico (0 : ℝ) 1,
      (((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α : ℝ) : ℂ) /
        (((1 - x) ^ r : ℝ) * (1 - a * (x : ℂ)) ^ ((s + t - r : ℝ) : ℂ)) ∂ν‖ ≤ C

/-- Integrability and boundary vanishing as `‖a‖ → 1⁻` of the radialized reproducing-kernel
integral. -/
def Prop23CondII (α s t r : ℝ) (ν : Measure ℝ) : Prop :=
  (∀ a ∈ ball (0 : ℂ) 1,
    IntegrableOn
      (fun x : ℝ ↦ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * (1 - ‖a‖ * x) ^ (s + t - r)))
      (Ico (0 : ℝ) 1) ν) ∧
  Tendsto
    (fun a : ℂ ↦ ∫ x in Ico (0 : ℝ) 1,
      (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * (1 - ‖a‖ * x) ^ (s + t - r)) ∂ν)
    (Filter.comap norm (nhdsWithin 1 (Iio 1))) (𝓝 0)

/-- Integrability and boundary vanishing as `‖a‖ → 1⁻` of the modulus reproducing-kernel
integral. -/
def Prop23CondIII (α s t r : ℝ) (ν : Measure ℝ) : Prop :=
  (∀ a ∈ ball (0 : ℂ) 1,
    IntegrableOn
      (fun x : ℝ ↦ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)))
      (Ico (0 : ℝ) 1) ν) ∧
  Tendsto
    (fun a : ℂ ↦ ∫ x in Ico (0 : ℝ) 1,
      (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)) ∂ν)
    (Filter.comap norm (nhdsWithin 1 (Iio 1))) (𝓝 0)

/-- Integrability and boundary vanishing as `‖a‖ → 1⁻` of the complex-valued reproducing-kernel
integral. -/
def Prop23CondIV (α s t r : ℝ) (ν : Measure ℝ) : Prop :=
  (∀ a ∈ ball (0 : ℂ) 1,
    IntegrableOn
      (fun x : ℝ ↦
        (((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α : ℝ) : ℂ) /
          (((1 - x) ^ r : ℝ) * (1 - a * (x : ℂ)) ^ ((s + t - r : ℝ) : ℂ)))
      (Ico (0 : ℝ) 1) ν) ∧
  Tendsto
    (fun a : ℂ ↦ ∫ x in Ico (0 : ℝ) 1,
      (((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α : ℝ) : ℂ) /
        (((1 - x) ^ r : ℝ) * (1 - a * (x : ℂ)) ^ ((s + t - r : ℝ) : ℂ)) ∂ν)
    (Filter.comap norm (nhdsWithin 1 (Iio 1))) (𝓝 0)

private def radK (α s t r : ℝ) (a : ℂ) (x : ℝ) : ℝ :=
  (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
    ((1 - x) ^ r * (1 - ‖a‖ * x) ^ (s + t - r))

private def modK (α s t r : ℝ) (a : ℂ) (x : ℝ) : ℝ :=
  (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
    ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r))

private def cplxK (α s t r : ℝ) (a : ℂ) (x : ℝ) : ℂ :=
  (((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α : ℝ) : ℂ) /
    (((1 - x) ^ r : ℝ) * (1 - a * (x : ℂ)) ^ ((s + t - r : ℝ) : ℂ))

private lemma norm_cplxK {α s t r : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : ‖cplxK α s t r a x‖ = modK α s t r a x := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have hlog : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
    zero_le_one.trans (one_le_log_exp_div h1a (by linarith [norm_nonneg a]))
  have hnum_nn : 0 ≤ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α :=
    mul_nonneg (Real.rpow_nonneg h1a.le t) (Real.rpow_nonneg hlog α)
  have hre : 0 < (1 - a * (x : ℂ)).re := by
    have hmul : ‖a * (x : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]; nlinarith [norm_nonneg a, hx.2]
    have hle := Complex.re_le_norm (a * (x : ℂ))
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hne : (1 - a * (x : ℂ)) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  dsimp [cplxK, modK]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnum_nn,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le r),
    Complex.norm_cpow_of_ne_zero hne, Complex.ofReal_im, mul_zero, Real.exp_zero,
    div_one, Complex.ofReal_re]

private lemma integrable_unitInterval_kernel_base {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun x : ℝ ↦ (1 - ‖a‖) ^ t / ‖1 - a * (x : ℂ)‖ ^ (s + t)) (Ico (0 : ℝ) 1) ν := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have hmeas : Measurable (fun x : ℝ ↦ (1 - ‖a‖) ^ t / ‖1 - a * (x : ℂ)‖ ^ (s + t)) :=
    measurable_const.div
      (((continuous_const.sub
        (continuous_const.mul Complex.continuous_ofReal)).norm.measurable).pow_const _)
  refine IntegrableOn.of_bound (measure_lt_top ν (Ico 0 1)) hmeas.aestronglyMeasurable
    ((1 - ‖a‖) ^ t / (1 - ‖a‖) ^ (s + t)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have hlow : 1 - ‖a‖ ≤ ‖1 - a * (x : ℂ)‖ := by
    calc 1 - ‖a‖ ≤ 1 - ‖a‖ * x := by nlinarith [norm_nonneg a, hx.1, hx.2]
      _ = ‖(1 : ℂ)‖ - ‖a * (x : ℂ)‖ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
      _ ≤ ‖(1 : ℂ) - a * (x : ℂ)‖ := norm_sub_norm_le _ _
  rw [Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg h1a.le t) (Real.rpow_nonneg (norm_nonneg _) _))]
  gcongr

private lemma logCarlesonKernelIntegral_embed_le {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (ht : 0 < t) (hr : 0 ≤ r) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hint : IntegrableOn (modK α s t r a) (Ico (0 : ℝ) 1) ν) :
    Complex.logCarlesonKernelIntegral α s t (Complex.diskRadialEmbedMeasure ν) a ≤
      2 ^ t * ∫ x in Ico (0 : ℝ) 1, modK α s t r a x ∂ν := by
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have h1a_sq_ge : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by nlinarith
  have h1a_sq_le : 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) := by nlinarith
  have h1a_sq_pos : 0 < 1 - ‖a‖ ^ 2 := lt_of_lt_of_le h1a h1a_sq_ge
  have hlog_sq : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) :=
    zero_le_one.trans (one_le_log_exp_div h1a_sq_pos (by nlinarith))
  have hlog_le : Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
    Real.log_le_log (div_pos (Real.exp_pos 1) h1a_sq_pos)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le h1a h1a_sq_ge)
  have hbase_int := integrable_unitInterval_kernel_base (ν := ν) hs ht ha
  have hconj_eq : ∀ x : ℝ, ‖1 - starRingEnd ℂ a * (x : ℂ)‖ = ‖1 - a * (x : ℂ)‖ := fun x ↦ by
    have heq : starRingEnd ℂ (1 - a * (x : ℂ)) = 1 - starRingEnd ℂ a * (x : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [← heq, Complex.norm_conj]
  have h1at : (1 - ‖a‖) ^ t ≠ 0 := (Real.rpow_pos_of_pos h1a t).ne'
  have hlow_ball : ∀ z ∈ ball (0 : ℂ) 1, 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := fun z hz ↦ by
    calc 1 - ‖a‖ ≤ 1 - ‖a‖ * ‖z‖ := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
      _ = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * z‖ := by simp
      _ ≤ ‖(1 : ℂ) - starRingEnd ℂ a * z‖ := norm_sub_norm_le _ _
  have hcont_ball : ContinuousOn
      (fun z : ℂ ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)) (ball (0 : ℂ) 1) :=
    continuousOn_const.div
      (((continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousOn).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
      fun z hz ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le h1a (hlow_ball z hz)) _).ne'
  have hball_int : IntegrableOn
      (fun z : ℂ ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t))
      (ball (0 : ℂ) 1) (Complex.diskRadialEmbedMeasure ν) := by
    refine IntegrableOn.of_bound (measure_lt_top (Complex.diskRadialEmbedMeasure ν) (ball 0 1))
      (hcont_ball.aestronglyMeasurable isOpen_ball.measurableSet)
      ((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ (s + t)) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hlow := hlow_ball z hz
    rw [Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg h1a_sq_pos.le t) (Real.rpow_nonneg (norm_nonneg _) _))]
    gcongr
  have hconj_int : IntegrableOn
      (fun x : ℝ ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * (x : ℂ)‖ ^ (s + t))
      (Ico (0 : ℝ) 1) ν :=
    IntegrableOn.congr_fun (hbase_int.const_mul ((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ t))
      (fun x _ ↦ by rw [hconj_eq]; field_simp [h1at]) measurableSet_Ico
  have hmap_eq :
      ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)
        ∂(Complex.diskRadialEmbedMeasure ν) =
      ((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ t) *
        ∫ x in Ico (0 : ℝ) 1, (1 - ‖a‖) ^ t / ‖1 - a * (x : ℂ)‖ ^ (s + t) ∂ν := by
    have h1 :
        ∫ z in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)
          ∂(Complex.diskRadialEmbedMeasure ν) =
        ∫ z, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t)
          ∂(Complex.diskRadialEmbedMeasure ν) := by
      conv_rhs =>
        rw [← setIntegral_univ,
          show (univ : Set ℂ) = ball (0 : ℂ) 1 ∪ (ball (0 : ℂ) 1)ᶜ from (union_compl_self _).symm,
          setIntegral_union disjoint_compl_right isOpen_ball.measurableSet.compl hball_int
            (IntegrableOn.of_measure_zero
              (Complex.diskRadialEmbedMeasure_ball_compl_eq_zero hsupp)),
          setIntegral_measure_zero _ (Complex.diskRadialEmbedMeasure_ball_compl_eq_zero hsupp),
          add_zero]
    have h2 :
        ∫ x in Ico (0 : ℝ) 1, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * (x : ℂ)‖ ^ (s + t) ∂ν =
        ∫ x, (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * (x : ℂ)‖ ^ (s + t) ∂ν := by
      conv_rhs =>
        rw [← setIntegral_univ,
          show (univ : Set ℝ) = Ico (0 : ℝ) 1 ∪ (Ico (0 : ℝ) 1)ᶜ from (union_compl_self _).symm,
          setIntegral_union disjoint_compl_right measurableSet_Ico.compl hconj_int
            (IntegrableOn.of_measure_zero hsupp),
          setIntegral_measure_zero _ hsupp, add_zero]
    have hmeas_z : AEStronglyMeasurable
        (fun z : ℂ ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * z‖ ^ (s + t))
        (Measure.map Complex.ofReal ν) :=
      (Measurable.const_div
        (Measurable.pow_const
          ((continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable) _)
        _).aestronglyMeasurable
    rw [h1, Complex.diskRadialEmbedMeasure_def,
      integral_map Complex.continuous_ofReal.aemeasurable hmeas_z, ← h2, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by rw [hconj_eq]; field_simp [h1at]
  have hpt : ∀ x ∈ Ico (0 : ℝ) 1,
      (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
        (((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ t) * ((1 - ‖a‖) ^ t / ‖1 - a * (x : ℂ)‖ ^ (s + t))) ≤
      2 ^ t * modK α s t r a x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x_le_norm : 1 - x ≤ ‖1 - a * (x : ℂ)‖ := by
      calc 1 - x ≤ 1 - ‖a‖ * x := by nlinarith [hx.1, hx.2]
        _ = ‖(1 : ℂ)‖ - ‖a * (x : ℂ)‖ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
        _ ≤ ‖(1 : ℂ) - a * (x : ℂ)‖ := norm_sub_norm_le _ _
    have hnorm_pos : 0 < ‖1 - a * (x : ℂ)‖ := lt_of_lt_of_le h1x h1x_le_norm
    have hden_le : (1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r) ≤
        ‖1 - a * (x : ℂ)‖ ^ (s + t) := by
      calc (1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)
          ≤ ‖1 - a * (x : ℂ)‖ ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1x.le h1x_le_norm hr)
              (Real.rpow_nonneg hnorm_pos.le _)
        _ = ‖1 - a * (x : ℂ)‖ ^ (s + t) := by rw [← Real.rpow_add hnorm_pos]; congr 1; ring
    have hlog_rpow : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α ≤
        (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α := Real.rpow_le_rpow hlog_sq hlog_le hα
    have hsq_ratio : (1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ t ≤ 2 ^ t := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos h1a t), ← Real.mul_rpow zero_le_two h1a.le]
      exact Real.rpow_le_rpow h1a_sq_pos.le h1a_sq_le ht.le
    have hquot_le : (1 - ‖a‖) ^ t / ‖1 - a * (x : ℂ)‖ ^ (s + t) ≤
        (1 - ‖a‖) ^ t / ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg h1a.le t)
        (mul_pos (Real.rpow_pos_of_pos h1x r) (Real.rpow_pos_of_pos hnorm_pos (s + t - r))) hden_le
    have hlog_a_nn : 0 ≤ (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α :=
      Real.rpow_nonneg (hlog_sq.trans hlog_le) α
    dsimp [modK]
    calc (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α *
          (((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ t) * ((1 - ‖a‖) ^ t / ‖1 - a * (x : ℂ)‖ ^ (s + t)))
        ≤ (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α *
            (2 ^ t * ((1 - ‖a‖) ^ t / ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r)))) := by
          gcongr
      _ = 2 ^ t * ((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
            ((1 - x) ^ r * ‖1 - a * (x : ℂ)‖ ^ (s + t - r))) := by ring
  rw [Complex.logCarlesonKernelIntegral_def, hmap_eq, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_mono_on
    ((hbase_int.const_mul ((1 - ‖a‖ ^ 2) ^ t / (1 - ‖a‖) ^ t)).const_mul
      ((Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ α))
    (hint.const_mul (2 ^ t)) measurableSet_Ico hpt

private lemma prop22_mod_le_rad {α s t r : ℝ} (ht : 0 < t) (hr_lt : r < s)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ modK α s t r a x ∧ modK α s t r a x ≤ radK α s t r a x := by
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1ax : 0 < 1 - ‖a‖ * x := by nlinarith [hx.1, hx.2]
  have hlog : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
    zero_le_one.trans (one_le_log_exp_div h1a (by linarith))
  have hlow : 1 - ‖a‖ * x ≤ ‖1 - a * (x : ℂ)‖ := by
    calc 1 - ‖a‖ * x = ‖(1 : ℂ)‖ - ‖a * (x : ℂ)‖ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
      _ ≤ ‖(1 : ℂ) - a * (x : ℂ)‖ := norm_sub_norm_le _ _
  dsimp [modK, radK]
  refine ⟨div_nonneg (mul_nonneg (Real.rpow_nonneg h1a.le t) (Real.rpow_nonneg hlog α))
    (mul_nonneg (Real.rpow_nonneg h1x.le r) (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
  gcongr; linarith

private lemma integrableOn_modK {α s t r : ℝ} (ht : 0 < t) (hr_lt : r < s)
    {ν : Measure ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hint_ii : IntegrableOn (radK α s t r a) (Ico (0 : ℝ) 1) ν) :
    IntegrableOn (modK α s t r a) (Ico (0 : ℝ) 1) ν := by
  have hmeas : Measurable (modK α s t r a) :=
    measurable_const.div <| ((measurable_const.sub measurable_id).pow_const _).mul
      (((continuous_const.sub
        (continuous_const.mul Complex.continuous_ofReal)).norm.measurable).pow_const _)
  refine hint_ii.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  obtain ⟨hnn, hle⟩ := prop22_mod_le_rad (α := α) ht hr_lt ha hx
  rwa [Real.norm_of_nonneg hnn]

private lemma prop22_condII_imp_condIII {α s t r : ℝ} (ht : 0 < t) (hr_lt : r < s)
    {ν : Measure ℝ} (hii : Prop22CondII α s t r ν) : Prop22CondIII α s t r ν := by
  rcases hii with ⟨hint_ii, C, hC⟩
  exact ⟨fun a ha ↦ integrableOn_modK ht hr_lt ha (hint_ii a ha), C, fun a ha ↦
    (setIntegral_mono_on (integrableOn_modK ht hr_lt ha (hint_ii a ha)) (hint_ii a ha)
      measurableSet_Ico fun x hx ↦ (prop22_mod_le_rad ht hr_lt ha hx).2).trans (hC a ha)⟩

private lemma integrableOn_cplxK {α s t r : ℝ} {ν : Measure ℝ} {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hint_iii : IntegrableOn (modK α s t r a) (Ico (0 : ℝ) 1) ν) :
    IntegrableOn (cplxK α s t r a) (Ico (0 : ℝ) 1) ν := by
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hcont : ContinuousOn (cplxK α s t r a) (Ico (0 : ℝ) 1) := by
    refine continuousOn_const.div ?_ fun x hx ↦ mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) r).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl fun hzero ↦ by
        have hnorm := congrArg norm (sub_eq_zero.mp hzero).symm
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1, norm_one] at hnorm
        nlinarith [hx.2]))
    refine ContinuousOn.mul
      (Complex.continuous_ofReal.continuousOn.comp
        ((continuous_const.sub continuous_id).continuousOn.rpow_const fun y hy ↦
          Or.inl (sub_pos.mpr hy.2).ne') fun _ _ ↦ mem_univ _)
      (ContinuousOn.cpow_const
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        fun y hy ↦ ?_)
    rw [Complex.mem_slitPlane_iff]; left
    have hmul : ‖a * (y : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]; nlinarith [hy.2]
    have hle := Complex.re_le_norm (a * (y : ℂ))
    simp only [Complex.sub_re, Complex.one_re]; linarith
  refine hint_iii.mono' (hcont.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [norm_cplxK ha hx]

private lemma prop22_condIII_imp_condIV {α s t r : ℝ}
    {ν : Measure ℝ} (hiii : Prop22CondIII α s t r ν) : Prop22CondIV α s t r ν := by
  rcases hiii with ⟨hint_iii, C, hC⟩
  refine ⟨fun a ha ↦ integrableOn_cplxK ha (hint_iii a ha), C, fun a ha ↦ ?_⟩
  calc ‖∫ x in Ico (0 : ℝ) 1, cplxK α s t r a x ∂ν‖
      ≤ ∫ x in Ico (0 : ℝ) 1, ‖cplxK α s t r a x‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ x in Ico (0 : ℝ) 1, modK α s t r a x ∂ν :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ norm_cplxK ha hx
    _ ≤ C := hC a ha

private lemma prop22_radial_eq_re_cplx {α s t r : ℝ} {ν : Measure ℝ}
    (hint_iv : ∀ a ∈ ball (0 : ℂ) 1, IntegrableOn (cplxK α s t r a) (Ico (0 : ℝ) 1) ν)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    let a₀ : ℂ := ((‖a‖ : ℝ) : ℂ)
    a₀ ∈ ball (0 : ℂ) 1 ∧ IntegrableOn (radK α s t r a) (Ico (0 : ℝ) 1) ν ∧
      ∫ x in Ico (0 : ℝ) 1, radK α s t r a x ∂ν =
        (∫ x in Ico (0 : ℝ) 1, cplxK α s t r a₀ x ∂ν).re := by
  intro a₀
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha₀_norm : ‖a₀‖ = ‖a‖ := by dsimp [a₀]; rw [Complex.norm_real, Real.norm_of_nonneg ha0]
  have ha₀ : a₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, ha₀_norm]; exact ha1
  have hpt : ∀ x ∈ Ico (0 : ℝ) 1, (cplxK α s t r a₀ x).re = radK α s t r a x := fun x hx ↦ by
    have h1ax_pos : 0 < 1 - ‖a‖ * x := by nlinarith [hx.1, hx.2]
    have hsub_eq : (1 : ℂ) - a₀ * (x : ℂ) = ((1 - ‖a‖ * x : ℝ) : ℂ) := by
      dsimp [a₀]; push_cast; ring
    dsimp [cplxK, radK]
    rw [ha₀_norm, hsub_eq, ← Complex.ofReal_cpow h1ax_pos.le, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re]
  refine ⟨ha₀, (hint_iv a₀ ha₀).re.congr_fun hpt measurableSet_Ico, ?_⟩
  rw [← RCLike.re_to_complex, ← integral_re (hint_iv a₀ ha₀)]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦ (hpt x hx).symm

private lemma prop22_condIV_imp_condII {α s t r : ℝ}
    {ν : Measure ℝ} (hiv : Prop22CondIV α s t r ν) : Prop22CondII α s t r ν := by
  rcases hiv with ⟨hint_iv, C, hC⟩
  refine ⟨fun a ha ↦ (prop22_radial_eq_re_cplx hint_iv ha).2.1, C, fun a ha ↦ ?_⟩
  obtain ⟨ha₀, _, heq⟩ := prop22_radial_eq_re_cplx hint_iv ha
  dsimp [radK, cplxK] at heq
  rw [heq]; exact (Complex.re_le_norm _).trans (hC _ ha₀)

private lemma prop22_condIII_imp_condI {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0)
    (hiii : Prop22CondIII α s t r ν) : Complex.IsUnitIntervalLogCarleson α s ν := by
  rcases hiii with ⟨hint_iii, C, hC⟩
  rw [← Complex.isLogCarlesonMeasure_diskRadialEmbedMeasure_iff hα hs hsupp,
    Complex.isLogCarlesonMeasure_iff_kernel hα hs ht
      (Complex.diskRadialEmbedMeasure_ball_compl_eq_zero hsupp)]
  exact ⟨2 ^ t * C, fun a ha ↦ (logCarlesonKernelIntegral_embed_le hα hs ht hr hsupp ha
    (hint_iii a ha)).trans (mul_le_mul_of_nonneg_left (hC a ha) (by positivity))⟩

private lemma prop23_condII_imp_condIII {α s t r : ℝ} (ht : 0 < t) (hr_lt : r < s)
    {ν : Measure ℝ} (hii : Prop23CondII α s t r ν) : Prop23CondIII α s t r ν := by
  rcases hii with ⟨hint_ii, htend_ii⟩
  refine ⟨fun a ha ↦ integrableOn_modK ht hr_lt ha (hint_ii a ha),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ii ?_ ?_⟩
  · rw [Filter.eventually_comap]
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
    subst hua
    exact setIntegral_nonneg measurableSet_Ico fun x hx ↦
      (prop22_mod_le_rad ht hr_lt (mem_ball_zero_iff.mpr hu.2) hx).1
  · rw [Filter.eventually_comap]
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
    subst hua
    have ha : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hu.2
    exact setIntegral_mono_on (integrableOn_modK ht hr_lt ha (hint_ii a ha))
      (hint_ii a ha) measurableSet_Ico fun x hx ↦ (prop22_mod_le_rad ht hr_lt ha hx).2

private lemma prop23_condIII_imp_condIV
    {α s t r : ℝ} {ν : Measure ℝ} (hiii : Prop23CondIII α s t r ν) :
    Prop23CondIV α s t r ν := by
  rcases hiii with ⟨hint_iii, htend_iii⟩
  refine ⟨fun a ha ↦ integrableOn_cplxK ha (hint_iii a ha), ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_iii
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  rw [Filter.eventually_comap]
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
  subst hua
  have ha : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hu.2
  calc ‖∫ x in Ico (0 : ℝ) 1, cplxK α s t r a x ∂ν‖
      ≤ ∫ x in Ico (0 : ℝ) 1, ‖cplxK α s t r a x‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ x in Ico (0 : ℝ) 1, modK α s t r a x ∂ν :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ norm_cplxK ha hx

private lemma prop23_condIV_imp_condII {α s t r : ℝ}
    {ν : Measure ℝ} (hiv : Prop23CondIV α s t r ν) : Prop23CondII α s t r ν := by
  rcases hiv with ⟨hint_iv, htend_iv⟩
  refine ⟨fun a ha ↦ (prop22_radial_eq_re_cplx hint_iv ha).2.1, ?_⟩
  let g : ℂ → ℂ := fun a ↦ ((‖a‖ : ℝ) : ℂ)
  have hg_tend : Tendsto g (Filter.comap norm (nhdsWithin 1 (Iio 1)))
      (Filter.comap norm (nhdsWithin 1 (Iio 1))) := by
    rw [tendsto_comap_iff]
    have hcomp : norm ∘ g = norm := by
      ext a; dsimp [g]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
    rw [hcomp]; exact tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_zero_iff_norm_tendsto_zero.mp htend_iv).comp hg_tend) ?_ ?_
  · rw [Filter.eventually_comap]
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
    subst hua
    refine setIntegral_nonneg measurableSet_Ico fun x hx ↦ ?_
    have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr hu.2
    have hlog : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
      zero_le_one.trans (one_le_log_exp_div h1a (by linarith [hu.1]))
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1a.le t) (Real.rpow_nonneg hlog α))
      (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le r)
        (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hx.1, hx.2]) _))
  · rw [Filter.eventually_comap]
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
    subst hua
    obtain ⟨_, _, heq⟩ := prop22_radial_eq_re_cplx hint_iv (mem_ball_zero_iff.mpr hu.2)
    dsimp only [Function.comp_apply, g]
    dsimp [radK, cplxK] at heq
    rw [heq]; exact Complex.re_le_norm _

private lemma prop23_condIII_imp_condI {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0)
    (hiii : Prop23CondIII α s t r ν) : Complex.IsVanishingUnitIntervalLogCarleson α s ν := by
  rcases hiii with ⟨hint_iii, htend_iii⟩
  rw [← Complex.isVanishingLogCarlesonMeasure_diskRadialEmbedMeasure_iff hα hs hsupp,
    Complex.isVanishingLogCarlesonMeasure_iff_kernel hα hs ht
      (Complex.diskRadialEmbedMeasure_ball_compl_eq_zero hsupp)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend_iii.const_mul (2 ^ t)) ?_ ?_
  · rw [Filter.eventually_comap]
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
    subst hua; exact Complex.logCarlesonKernelIntegral_nonneg _ (mem_ball_zero_iff.mpr hu.2)
  · rw [Filter.eventually_comap]
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with u hu a hua
    subst hua
    have ha : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hu.2
    exact logCarlesonKernelIntegral_embed_le hα hs ht hr hsupp ha (hint_iii a ha)

private lemma setLIntegral_iUnion_of_pairwise {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : ℕ → Set α} (hs_meas : ∀ n, MeasurableSet (s n))
    (hs_disj : Pairwise (Function.onFun Disjoint s)) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ n, s n, f x ∂ν = ∑' n, ∫⁻ x in s n, f x ∂ν := by
  rw [Measure.restrict_iUnion hs_disj hs_meas, lintegral_sum_measure]

private lemma integrableOn_and_integral_le_of_lintegral_ofReal_le {f : ℝ → ℝ} {S : Set ℝ}
    {ν : Measure ℝ} {B : ℝ} (hS : MeasurableSet S) (hf_meas : Measurable f)
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) (hB : 0 ≤ B)
    (hlint : ∫⁻ x in S, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal B) :
    IntegrableOn f S ν ∧ ∫ x in S, f x ∂ν ≤ B := by
  have hlint_eq : ∫⁻ x in S, ‖f x‖ₑ ∂ν = ∫⁻ x in S, ENNReal.ofReal (f x) ∂ν :=
    setLIntegral_congr_fun hS fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x hx)]
  refine ⟨⟨hf_meas.aestronglyMeasurable, by
      rw [HasFiniteIntegral, hlint_eq]; exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hS hf_nn)
    hf_meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlint).trans_eq (ENNReal.toReal_ofReal hB)

private lemma integrableOn_one_sub_rpow_neg_and_le {s r C δ : ℝ} (_hs : 0 < s) (hr : 0 ≤ r)
    (hr_lt : r < s) (hC : 0 ≤ C) (hδ0 : 0 < δ)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hmeas_bound : ∀ y ∈ Ico (1 - δ) 1, ν.real (Ico y 1) ≤ C * (1 - y) ^ s) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-r)) (Ico (1 - δ) 1) ν ∧
      ∫ x in Ico (1 - δ) 1, (1 - x) ^ (-r) ∂ν ≤
        C * 2 ^ r * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹ * δ ^ (s - r) := by
  let J : ℕ → Set ℝ := fun m ↦
    Ico (1 - (1 / 2 : ℝ) ^ m * δ) (1 - (1 / 2 : ℝ) ^ (m + 1) * δ)
  have hJ_meas : ∀ m : ℕ, MeasurableSet (J m) := fun _ ↦ measurableSet_Ico
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (J a) (J b) := fun {a b} hab ↦
      Set.disjoint_left.mpr fun x hxa hxb ↦ by
        have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
        nlinarith [hxa.2, hxb.1]
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hdisj_lt hlt
    · exact absurd rfl hmn
    · exact (hdisj_lt hgt).symm
  have hJ_union : (⋃ m : ℕ, J m) = Ico (1 - δ) 1 := by
    ext x; simp only [mem_iUnion, mem_Ico, J]; constructor
    · rintro ⟨m, hxm1, hxm2⟩
      have hm_le1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hm1_pos : 0 < (1 / 2 : ℝ) ^ (m + 1) * δ := by positivity
      exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx2
      have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * δ) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const δ
      have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m * δ < 1 - x :=
        (hlim.eventually (Iio_mem_nhds h1x_pos)).exists
      classical
      let m₀ := Nat.find hex
      have hm₀ : (1 / 2 : ℝ) ^ m₀ * δ < 1 - x := Nat.find_spec hex
      have hm₀_ne : m₀ ≠ 0 := by intro h0; rw [h0, pow_zero, one_mul] at hm₀; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
      rw [hk, Nat.succ_eq_add_one] at hm₀
      exact ⟨k, by linarith [not_lt.mp (Nat.find_min hex (show k < m₀ by omega))], by linarith⟩
  have hq_lt1 : (1 / 2 : ℝ) ^ (s - r) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq_nn : 0 ≤ (1 / 2 : ℝ) ^ (s - r) := by positivity
  set B : ℝ := C * 2 ^ r * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹ * δ ^ (s - r)
  have hB_nn : 0 ≤ B := by have : 0 < 1 - (1 / 2 : ℝ) ^ (s - r) := sub_pos.mpr hq_lt1; positivity
  refine integrableOn_and_integral_le_of_lintegral_ofReal_le measurableSet_Ico
    ((measurable_const.sub measurable_id).pow_const _)
    (fun _ hx ↦ Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _) hB_nn ?_
  rw [← hJ_union, setLIntegral_iUnion_of_pairwise hJ_meas hJ_disj]
  have hterm : ∀ m : ℕ,
      ∫⁻ x in J m, ENNReal.ofReal ((1 - x) ^ (-r)) ∂ν ≤
        ENNReal.ofReal (C * 2 ^ r * δ ^ (s - r) * ((1 / 2 : ℝ) ^ (s - r)) ^ m) := by
    intro m
    set y_m : ℝ := 1 - (1 / 2 : ℝ) ^ m * δ
    have hy_mem : y_m ∈ Ico (1 - δ) 1 := by
      have hm_le1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hm_pos : 0 < (1 / 2 : ℝ) ^ m * δ := by positivity
      exact ⟨by dsimp [y_m]; nlinarith, by dsimp [y_m]; linarith⟩
    have hJ_sub : J m ⊆ Ico y_m 1 := fun x hx ↦
      ⟨hx.1, by linarith [hx.2, (show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) * δ by positivity)]⟩
    have h2mr : ((1 / 2 : ℝ) ^ m) ^ (-r) = ((2 : ℝ) ^ r) ^ m := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        mul_comm (m : ℝ) r, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hpt : ∀ x ∈ J m,
        ENNReal.ofReal ((1 - x) ^ (-r)) ≤
          ENNReal.ofReal (2 ^ r * δ ^ (-r) * ((2 : ℝ) ^ r) ^ m) := fun x hx ↦
      ENNReal.ofReal_le_ofReal <|
        (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) ^ (m + 1) * δ)
          (by linarith [hx.2]) (by linarith)).trans_eq <| by
          rw [pow_succ', mul_assoc, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hδ0.le, h2mr, one_div, Real.inv_rpow zero_le_two,
            Real.rpow_neg (by positivity), inv_inv]; ring
    calc ∫⁻ x in J m, ENNReal.ofReal ((1 - x) ^ (-r)) ∂ν
        ≤ ∫⁻ _x in J m, ENNReal.ofReal (2 ^ r * δ ^ (-r) * ((2 : ℝ) ^ r) ^ m) ∂ν :=
          setLIntegral_mono' (hJ_meas m) hpt
      _ = ENNReal.ofReal (2 ^ r * δ ^ (-r) * ((2 : ℝ) ^ r) ^ m) * ν (J m) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 ^ r * δ ^ (-r) * ((2 : ℝ) ^ r) ^ m) *
            ENNReal.ofReal (C * (1 - y_m) ^ s) := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (J m))]
          exact ENNReal.ofReal_le_ofReal
            ((ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hJ_sub)).trans
              (hmeas_bound y_m hy_mem))
      _ = ENNReal.ofReal ((2 ^ r * δ ^ (-r) * ((2 : ℝ) ^ r) ^ m) * (C * (1 - y_m) ^ s)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (C * 2 ^ r * δ ^ (s - r) * ((1 / 2 : ℝ) ^ (s - r)) ^ m) := by
          congr 1
          have h1ym : 1 - y_m = (1 / 2 : ℝ) ^ m * δ := by dsimp [y_m]; ring
          rw [h1ym, Real.mul_rpow (by positivity) hδ0.le, one_div, inv_pow,
            Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two]
          have hdelta_pow : δ ^ (-r) * δ ^ s = δ ^ (s - r) := by
            rw [← Real.rpow_add hδ0]; congr 1; ring
          have hpow_sr : ((2 : ℝ) ^ (s - r)) ^ m = (2 : ℝ) ^ ((s - r) * (m : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
          have h2_pow : (2 : ℝ) ^ ((m : ℝ) * r) * ((2 : ℝ) ^ ((m : ℝ) * s))⁻¹ =
              ((2 ^ (s - r))⁻¹) ^ m := by
            rw [inv_pow _ m, hpow_sr, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
            congr 1; ring
          calc (2 ^ r * δ ^ (-r) * (2 ^ r) ^ m) *
                (C * (((2 : ℝ) ^ ((m : ℝ) * s))⁻¹ * δ ^ s))
              = C * 2 ^ r * (δ ^ (-r) * δ ^ s) *
                  ((2 : ℝ) ^ ((m : ℝ) * r) * ((2 : ℝ) ^ ((m : ℝ) * s))⁻¹) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ r) m, ← Real.rpow_mul zero_le_two,
                  mul_comm r (m : ℝ)]; ring
            _ = C * 2 ^ r * δ ^ (s - r) * ((2 ^ (s - r))⁻¹) ^ m := by rw [hdelta_pow, h2_pow]
  calc ∑' m : ℕ, ∫⁻ x in J m, ENNReal.ofReal ((1 - x) ^ (-r)) ∂ν
      ≤ ∑' m : ℕ, ENNReal.ofReal (C * 2 ^ r * δ ^ (s - r) * ((1 / 2 : ℝ) ^ (s - r)) ^ m) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, C * 2 ^ r * δ ^ (s - r) * ((1 / 2 : ℝ) ^ (s - r)) ^ m) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)]
        exact (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    _ = ENNReal.ofReal B := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]; congr 1; dsimp [B]; ring

private lemma radialKernelIntegral_bound_small_norm {α s t r C_glob : ℝ} (hα : 0 ≤ α)
    (hs : 0 < s) (hr : 0 ≤ r) (hr_lt : r < s) (hC_glob : 0 ≤ C_glob)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hglob : ∀ x ∈ Ico (0 : ℝ) 1,
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_glob)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha_half : ‖a‖ ≤ 1 / 2) :
    IntegrableOn (radK α s t r a) (Ico (0 : ℝ) 1) ν ∧
    ∫ x in Ico (0 : ℝ) 1, radK α s t r a x ∂ν ≤
      max 1 ((1 / 2 : ℝ) ^ t) * (Real.log (2 * Real.exp 1)) ^ α *
        max 1 ((1 / 2 : ℝ) ^ (-(s + t - r))) *
        (C_glob * 2 ^ r * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹) := by
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a_ge : 1 / 2 ≤ 1 - ‖a‖ := by linarith
  have h1a_pos : 0 < 1 - ‖a‖ := by linarith
  have hbase := integrableOn_one_sub_rpow_neg_and_le hs hr hr_lt hC_glob zero_lt_one
    (fun y hy ↦ by
      norm_num at hy
      have h1 := measure_Ico_le_of_ratio_le hC_glob hy.1 hy.2 (hglob y hy)
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      have hden : 1 ≤ (Real.log (Real.exp 1 / (1 - y))) ^ α :=
        Real.one_le_rpow (one_le_log_exp_div h1y (by linarith)) hα
      exact h1.trans (mul_le_mul_of_nonneg_left
        (div_le_self (Real.rpow_nonneg h1y.le s) hden) hC_glob))
  norm_num at hbase
  set M₀ : ℝ := max 1 ((1 / 2 : ℝ) ^ t) * (Real.log (2 * Real.exp 1)) ^ α *
    max 1 ((1 / 2 : ℝ) ^ (-(s + t - r)))
  have hlog2_nn : 0 ≤ (Real.log (2 * Real.exp 1)) ^ α :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])) α
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hpt : ∀ x ∈ Ico (0 : ℝ) 1, radK α s t r a x ≤ M₀ * (1 - x) ^ (-r) := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hnum_t : (1 - ‖a‖) ^ t ≤ max 1 ((1 / 2 : ℝ) ^ t) := by
      by_cases ht_nn : 0 ≤ t
      · exact (Real.rpow_le_one h1a_pos.le (by linarith) ht_nn).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1a_ge (by linarith)).trans
          (le_max_right _ _)
    have hlog1 : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
      zero_le_one.trans (one_le_log_exp_div h1a_pos (by linarith))
    have hnum_log : (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α ≤ (Real.log (2 * Real.exp 1)) ^ α := by
      refine Real.rpow_le_rpow hlog1 (Real.log_le_log (div_pos (Real.exp_pos 1) h1a_pos) ?_) hα
      rw [div_le_iff₀ h1a_pos]; nlinarith [Real.exp_pos 1]
    have h1ax_ge : 1 / 2 ≤ 1 - ‖a‖ * x := by nlinarith [hx.1, hx.2]
    have hden_ax : (1 - ‖a‖ * x) ^ (-(s + t - r)) ≤ max 1 ((1 / 2 : ℝ) ^ (-(s + t - r))) := by
      by_cases hexp : 0 ≤ -(s + t - r)
      · exact (Real.rpow_le_one (by linarith) (by nlinarith [hx.1]) hexp).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1ax_ge (by linarith)).trans
          (le_max_right _ _)
    dsimp [radK]
    rw [show (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α /
        ((1 - x) ^ r * (1 - ‖a‖ * x) ^ (s + t - r)) =
        ((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ α *
          (1 - ‖a‖ * x) ^ (-(s + t - r))) * (1 - x) ^ (-r) by
        rw [Real.rpow_neg h1x.le, Real.rpow_neg (by linarith), div_eq_mul_inv, mul_inv_rev]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1x.le _)
    dsimp [M₀]; gcongr
  have hmeas : Measurable (radK α s t r a) :=
    measurable_const.div <| ((measurable_const.sub measurable_id).pow_const _).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _)
  have hint : IntegrableOn (radK α s t r a) (Ico (0 : ℝ) 1) ν := by
    refine (hbase.1.const_mul M₀).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_of_nonneg (by
      have h1ax : 0 < 1 - ‖a‖ * x := by nlinarith [hx.1, hx.2]
      dsimp [radK]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1a_pos.le t)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_div h1a_pos (by linarith))) α))
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le r) (Real.rpow_nonneg h1ax.le _)))]
    exact hpt x hx
  refine ⟨hint, ?_⟩
  calc ∫ x in Ico (0 : ℝ) 1, radK α s t r a x ∂ν
      ≤ ∫ x in Ico (0 : ℝ) 1, M₀ * (1 - x) ^ (-r) ∂ν :=
        setIntegral_mono_on hint (hbase.1.const_mul M₀) measurableSet_Ico hpt
    _ = M₀ * ∫ x in Ico (0 : ℝ) 1, (1 - x) ^ (-r) ∂ν := integral_const_mul _ _
    _ ≤ M₀ * (C_glob * 2 ^ r * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹ * (1 : ℝ) ^ (s - r)) :=
        mul_le_mul_of_nonneg_left (hbase.2.trans_eq (by simp)) hM₀_nn
    _ = M₀ * (C_glob * 2 ^ r * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹) := by simp

private lemma tendsto_add_three_rpow_mul_two_pow_neg_zero {α t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * (t / 3)))) atTop (𝓝 0) := by
  set m : ℕ := Nat.ceil α
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul
    (Real.exp (3 * Real.log 2 * (t / 3)) * (Real.log 2 * (t / 3)) ^ (-(m : ℝ)))
  rw [mul_zero] at hlim
  have hc_pos : 0 < Real.log 2 * (t / 3) := mul_pos (Real.log_pos one_lt_two) (by positivity)
  have harg : Tendsto (fun k : ℕ ↦ (Real.log 2 * (t / 3)) * ((k : ℝ) + 3)) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim.comp harg)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards with k
  dsimp only [Function.comp_apply]
  set x : ℝ := (k : ℝ) + 3
  have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx_rpow : x ^ α ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (Nat.le_ceil α)
  have h2pow : (2 : ℝ) ^ (-((k : ℝ) * (t / 3))) =
      Real.exp (3 * Real.log 2 * (t / 3)) * Real.exp (-(Real.log 2 * (t / 3) * x)) := by
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]; dsimp [x]; congr 1; ring
  have hxm : x ^ (m : ℝ) = (Real.log 2 * (t / 3)) ^ (-(m : ℝ)) *
      ((Real.log 2 * (t / 3)) * x) ^ m := by
    rw [← Real.rpow_natCast ((Real.log 2 * (t / 3)) * x) m,
      Real.mul_rpow hc_pos.le (by positivity), ← mul_assoc,
      ← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  calc x ^ α * (2 : ℝ) ^ (-((k : ℝ) * (t / 3)))
      ≤ x ^ (m : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (t / 3))) :=
        mul_le_mul_of_nonneg_right hx_rpow (by positivity)
    _ = Real.exp (3 * Real.log 2 * (t / 3)) * (Real.log 2 * (t / 3)) ^ (-(m : ℝ)) *
          (((Real.log 2 * (t / 3)) * x) ^ m * Real.exp (-((Real.log 2 * (t / 3)) * x))) := by
        rw [h2pow, hxm]; ring

private def prop22LogBound (α t : ℝ) : ℝ :=
  max (sSup (range fun k : ℕ ↦ ((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * (t / 3))))) 1

private lemma prop22LogBound_pos (α t : ℝ) : 0 < prop22LogBound α t :=
  zero_lt_one.trans_le (le_max_right _ 1)

private lemma add_three_rpow_mul_two_pow_neg_le {α t : ℝ} (ht : 0 < t) (k : ℕ) :
    ((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * (t / 3))) ≤ prop22LogBound α t :=
  (le_csSup (tendsto_add_three_rpow_mul_two_pow_neg_zero ht).bddAbove_range
    (mem_range_self k)).trans (le_max_left _ 1)

private def prop22K1 (α s t r : ℝ) : ℝ :=
  2 ^ (α + s) * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹ +
    2 ^ (2 * s - r) * prop22LogBound α t * (1 - (1 / 2 : ℝ) ^ (t / 3))⁻¹

private def prop22K2 (α s t r : ℝ) : ℝ :=
  2 ^ (2 * s - r) * prop22LogBound α t * 4 ^ (t / 3) * (1 - (1 / 2 : ℝ) ^ (t / 3))⁻¹

private lemma prop22K1_pos {α s t r : ℝ} (ht : 0 < t) (hr_lt : r < s) : 0 < prop22K1 α s t r := by
  have h1 : 0 < 1 - (1 / 2 : ℝ) ^ (s - r) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have h2 : 0 < 1 - (1 / 2 : ℝ) ^ (t / 3) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  have h3 := prop22LogBound_pos α t; dsimp [prop22K1]; positivity

private lemma prop22K2_pos {α s t r : ℝ} (ht : 0 < t) : 0 < prop22K2 α s t r := by
  have h2 : 0 < 1 - (1 / 2 : ℝ) ^ (t / 3) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  have h3 := prop22LogBound_pos α t; dsimp [prop22K2]; positivity

private lemma radialKernelIntegral_shell0 {α s t r C_small : ℝ} (hα : 0 ≤ α)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hr_lt : r < s) (hC_small : 0 < C_small)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℂ}
    (hsmall : ∀ x ∈ Ico (0 : ℝ) 1, 1 - 2 * (1 - ‖a‖) ≤ x →
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_small)
    (ha : a ∈ ball (0 : ℂ) 1) (ha_gt : 1 / 2 < ‖a‖) :
    ∫⁻ x in Ico (1 - 2 * (1 - ‖a‖)) 1, ENNReal.ofReal (radK α s t r a x) ∂ν ≤
      ENNReal.ofReal (C_small * (2 ^ (α + s) * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹)) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set δ : ℝ := 1 - ‖a‖
  have hδ_pos : 0 < δ := sub_pos.mpr ha1
  have h2δ_lt1 : 2 * δ < 1 := by dsimp [δ]; linarith
  set G_sr : ℝ := (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹
  have hG_sr_pos : 0 < G_sr :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)))
  have hlog_δ : 1 ≤ Real.log (Real.exp 1 / δ) := one_le_log_exp_div hδ_pos (by linarith)
  have hlog_2δ : 1 ≤ Real.log (Real.exp 1 / (2 * δ)) :=
    one_le_log_exp_div (by positivity) (by linarith)
  have hlog_cmp : Real.log (Real.exp 1 / δ) ≤ 2 * Real.log (Real.exp 1 / (2 * δ)) := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2 := Real.log_le_log zero_lt_two h2_le
    have hdiv : Real.log (Real.exp 1 / δ) = Real.log 2 + Real.log (Real.exp 1 / (2 * δ)) := by
      rw [← Real.log_mul two_ne_zero (div_pos (Real.exp_pos 1) (by positivity)).ne']
      congr 1; field_simp [hδ_pos.ne']
    linarith
  set C' : ℝ := C_small * 2 ^ α / (Real.log (Real.exp 1 / δ)) ^ α
  have hbase0 := integrableOn_one_sub_rpow_neg_and_le hs hr hr_lt (by positivity : 0 ≤ C')
    (by positivity : 0 < 2 * δ)
    (fun y hy ↦ by
      have hy01 : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
      have h1 := measure_Ico_le_of_ratio_le hC_small.le hy01.1 hy01.2 (hsmall y hy01 hy.1)
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      have hlog_y : Real.log (Real.exp 1 / (2 * δ)) ≤ Real.log (Real.exp 1 / (1 - y)) :=
        Real.log_le_log (div_pos (Real.exp_pos 1) (by positivity))
          (div_le_div_of_nonneg_left (Real.exp_pos 1).le h1y (by linarith [hy.1]))
      have hlog_rpow : (Real.log (Real.exp 1 / δ)) ^ α ≤
          2 ^ α * (Real.log (Real.exp 1 / (1 - y))) ^ α := by
        calc (Real.log (Real.exp 1 / δ)) ^ α
            ≤ (2 * Real.log (Real.exp 1 / (2 * δ))) ^ α :=
              Real.rpow_le_rpow (zero_le_one.trans hlog_δ) hlog_cmp hα
          _ = 2 ^ α * (Real.log (Real.exp 1 / (2 * δ))) ^ α :=
              Real.mul_rpow zero_le_two (zero_le_one.trans hlog_2δ)
          _ ≤ 2 ^ α * (Real.log (Real.exp 1 / (1 - y))) ^ α := by gcongr
      have hden_pos : 0 < (Real.log (Real.exp 1 / (1 - y))) ^ α :=
        Real.rpow_pos_of_pos ((zero_lt_one.trans_le hlog_2δ).trans_le hlog_y) α
      have hinv : ((Real.log (Real.exp 1 / (1 - y))) ^ α)⁻¹ ≤
          2 ^ α / (Real.log (Real.exp 1 / δ)) ^ α := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_δ) α),
          inv_mul_le_iff₀ hden_pos, mul_comm _ ((2 : ℝ) ^ α)]
        exact hlog_rpow
      calc ν.real (Ico y 1)
          ≤ C_small * ((1 - y) ^ s / (Real.log (Real.exp 1 / (1 - y))) ^ α) := h1
        _ = (C_small * ((Real.log (Real.exp 1 / (1 - y))) ^ α)⁻¹) * (1 - y) ^ s := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (C_small * (2 ^ α / (Real.log (Real.exp 1 / δ)) ^ α)) * (1 - y) ^ s := by gcongr
        _ = C' * (1 - y) ^ s := by dsimp [C']; ring)
  set M_pt : ℝ := (Real.log (Real.exp 1 / δ)) ^ α / δ ^ (s - r)
  have hM_pt_nn : 0 ≤ M_pt := by positivity
  have hpt0 : ∀ x ∈ Ico (1 - 2 * δ) 1,
      ENNReal.ofReal (radK α s t r a x) ≤ ENNReal.ofReal (M_pt * (1 - x) ^ (-r)) := by
    intro x hx; refine ENNReal.ofReal_le_ofReal ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h1ax : δ ≤ 1 - ‖a‖ * x := by dsimp [δ]; nlinarith [hx.2]
    have hden_ax : δ ^ (s + t - r) ≤ (1 - ‖a‖ * x) ^ (s + t - r) :=
      Real.rpow_le_rpow hδ_pos.le h1ax (by linarith)
    have hrewrite : M_pt * (1 - x) ^ (-r) =
        δ ^ t * (Real.log (Real.exp 1 / δ)) ^ α / ((1 - x) ^ r * δ ^ (s + t - r)) := by
      dsimp [M_pt]; rw [Real.rpow_neg h1x.le]
      have hδ_split : δ ^ t * δ ^ (s - r) = δ ^ (s + t - r) := by
        rw [← Real.rpow_add hδ_pos]; congr 1; ring
      have h1 : (1 - x) ^ r ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
      have h2 : δ ^ (s - r) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
      have h3 : δ ^ (s + t - r) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
      field_simp [h1, h2, h3]; linarith
    dsimp [radK]; rw [hrewrite]
    have hr_nn : 0 ≤ (1 - x) ^ r := Real.rpow_nonneg h1x.le r
    have hstr : 0 ≤ s + t - r := by linarith
    gcongr
  calc ∫⁻ x in Ico (1 - 2 * δ) 1, ENNReal.ofReal (radK α s t r a x) ∂ν
      ≤ ∫⁻ x in Ico (1 - 2 * δ) 1, ENNReal.ofReal (M_pt * (1 - x) ^ (-r)) ∂ν :=
        setLIntegral_mono' measurableSet_Ico hpt0
    _ = ENNReal.ofReal M_pt * ∫⁻ x in Ico (1 - 2 * δ) 1, ENNReal.ofReal ((1 - x) ^ (-r)) ∂ν := by
        simp_rw [ENNReal.ofReal_mul hM_pt_nn]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M_pt * ENNReal.ofReal (C' * 2 ^ r * G_sr * (2 * δ) ^ (s - r)) := by
        gcongr
        have hle_int := ENNReal.ofReal_le_ofReal hbase0.2
        rwa [ofReal_integral_eq_lintegral_ofReal hbase0.1
          (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦
            Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)] at hle_int
    _ = ENNReal.ofReal (M_pt * (C' * 2 ^ r * G_sr * (2 * δ) ^ (s - r))) :=
        (ENNReal.ofReal_mul hM_pt_nn).symm
    _ = ENNReal.ofReal (C_small * (2 ^ (α + s) * G_sr)) := by
        congr 1; dsimp [M_pt, C', G_sr]
        rw [Real.mul_rpow zero_le_two hδ_pos.le, Real.rpow_add zero_lt_two,
          show (2 : ℝ) ^ s = (2 : ℝ) ^ r * (2 : ℝ) ^ (s - r) by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring]
        have hlog_ne : (Real.log (Real.exp 1 / δ)) ^ α ≠ 0 :=
          (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_δ) α).ne'
        have hδ_ne : δ ^ (s - r) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
        field_simp [hlog_ne, hδ_ne]

private lemma radialKernelIntegral_shell_succ {α s t r C_small C_glob δ₀ : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hr_lt : r < s)
    (hC_small : 0 < C_small) (hC_glob : 0 < C_glob) (hδ₀_pos : 0 < δ₀)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsmall : ∀ x ∈ Ico (0 : ℝ) 1, 1 - δ₀ < x →
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_small)
    (hglob : ∀ x ∈ Ico (0 : ℝ) 1,
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_glob)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha_gt : 1 / 2 < ‖a‖) (k : ℕ) :
    ∫⁻ x in Ico (max 0 (1 - 2 ^ (k + 2) * (1 - ‖a‖))) (max 0 (1 - 2 ^ (k + 1) * (1 - ‖a‖))),
      ENNReal.ofReal (radK α s t r a x) ∂ν ≤
      ENNReal.ofReal ((C_small * 2 ^ (2 * s - r) * prop22LogBound α t +
        C_glob * 2 ^ (2 * s - r) * prop22LogBound α t * (4 * (1 - ‖a‖) / δ₀) ^ (t / 3)) *
        ((1 / 2 : ℝ) ^ (t / 3)) ^ k) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set δ : ℝ := 1 - ‖a‖
  have hδ_pos : 0 < δ := sub_pos.mpr ha1
  have hlog_δ : 1 ≤ Real.log (Real.exp 1 / δ) := one_le_log_exp_div hδ_pos (by linarith)
  set M_αt : ℝ := prop22LogBound α t
  have hM_αt_pos : 0 < M_αt := prop22LogBound_pos α t
  set q : ℝ := (1 / 2 : ℝ) ^ (t / 3)
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hq_nn : 0 ≤ q := by positivity
  by_cases hempty : 1 ≤ (2 : ℝ) ^ (k + 1) * δ
  · have hstep : (2 : ℝ) ^ (k + 1) * δ ≤ (2 : ℝ) ^ (k + 2) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hδ_pos.le
    rw [max_eq_left (by linarith), max_eq_left (by linarith), Ico_self,
      Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
  · push Not at hempty
    set w_k : ℝ := max 0 (1 - 2 ^ (k + 2) * δ)
    have h2k2_pos : (0 : ℝ) < 2 ^ (k + 2) * δ := by positivity
    have hw_mem : w_k ∈ Ico (0 : ℝ) 1 := ⟨le_max_left 0 _, max_lt zero_lt_one (by linarith)⟩
    have h1wk_pos : 0 < 1 - w_k := sub_pos.mpr hw_mem.2
    have h1wk_le : 1 - w_k ≤ (2 : ℝ) ^ (k + 2) * δ := by
      dsimp [w_k]; linarith [le_max_right (0 : ℝ) (1 - 2 ^ (k + 2) * δ)]
    have hsub_wk : Ico w_k (max 0 (1 - 2 ^ (k + 1) * δ)) ⊆ Ico w_k 1 := fun x hx ↦
      ⟨hx.1, lt_of_lt_of_le hx.2 (max_le zero_le_one (by
        have : (0 : ℝ) < 2 ^ (k + 1) * δ := by positivity
        linarith))⟩
    have hlog_wk_ge1 : 1 ≤ Real.log (Real.exp 1 / (1 - w_k)) :=
      one_le_log_exp_div h1wk_pos (by linarith [hw_mem.1])
    have hlog_wk_cmp : Real.log (Real.exp 1 / δ) ≤
        ((k : ℝ) + 3) * Real.log (Real.exp 1 / (1 - w_k)) := by
      have harg : Real.exp 1 / δ ≤ (Real.exp 1) ^ (k + 2) * (Real.exp 1 / (1 - w_k)) := by
        rw [div_le_iff₀ hδ_pos]
        have h2e : (2 : ℝ) ^ (k + 2) ≤ (Real.exp 1) ^ (k + 2) :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        calc Real.exp 1 = Real.exp 1 * ((1 - w_k) / (1 - w_k)) := by field_simp [h1wk_pos.ne']
          _ ≤ Real.exp 1 * (((Real.exp 1) ^ (k + 2) * δ) / (1 - w_k)) := by
              gcongr; exact h1wk_le.trans (mul_le_mul_of_nonneg_right h2e hδ_pos.le)
          _ = (Real.exp 1) ^ (k + 2) * (Real.exp 1 / (1 - w_k)) * δ := by ring
      calc Real.log (Real.exp 1 / δ)
          ≤ Real.log ((Real.exp 1) ^ (k + 2) * (Real.exp 1 / (1 - w_k))) :=
            Real.log_le_log (div_pos (Real.exp_pos 1) hδ_pos) harg
        _ = ((k : ℝ) + 2) + Real.log (Real.exp 1 / (1 - w_k)) := by
            rw [Real.log_mul (pow_ne_zero _ (Real.exp_ne_zero 1))
              (div_pos (Real.exp_pos 1) h1wk_pos).ne', Real.log_pow, Real.log_exp]; push_cast; ring
        _ ≤ ((k : ℝ) + 3) * Real.log (Real.exp 1 / (1 - w_k)) := by nlinarith
    let C_k : ℝ := if (2 : ℝ) ^ (k + 2) * δ < δ₀ then C_small else C_glob
    have hC_k_nn : 0 ≤ C_k := by dsimp [C_k]; split_ifs <;> positivity
    have hmeas_wk : ν.real (Ico w_k 1) ≤
        C_k * ((1 - w_k) ^ s / (Real.log (Real.exp 1 / (1 - w_k))) ^ α) := by
      dsimp [C_k]; split_ifs with hlt_δ₀
      · exact measure_Ico_le_of_ratio_le hC_small.le hw_mem.1 hw_mem.2
          (hsmall w_k hw_mem (by linarith))
      · exact measure_Ico_le_of_ratio_le hC_glob.le hw_mem.1 hw_mem.2 (hglob w_k hw_mem)
    set P_k : ℝ := δ ^ t * (Real.log (Real.exp 1 / δ)) ^ α /
      (((2 : ℝ) ^ (k + 1) * δ) ^ r * ((2 : ℝ) ^ k * δ) ^ (s + t - r))
    have hpt_k : ∀ x ∈ Ico w_k (max 0 (1 - 2 ^ (k + 1) * δ)),
        ENNReal.ofReal (radK α s t r a x) ≤ ENNReal.ofReal P_k := by
      intro x hx; refine ENNReal.ofReal_le_ofReal ?_
      have h1x_gt : (2 : ℝ) ^ (k + 1) * δ < 1 - x := by
        have := hx.2; rw [max_eq_right (by linarith)] at this; linarith
      have h1ax_ge : (2 : ℝ) ^ k * δ ≤ 1 - ‖a‖ * x := by
        have h1 : 1 - ‖a‖ * x = δ + ‖a‖ * (1 - x) := by dsimp [δ]; ring
        have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) * δ) ≤ ‖a‖ * (1 - x) :=
          (mul_lt_mul'' ha_gt h1x_gt (by norm_num) (by positivity)).le
        have h3 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) * δ) = (2 : ℝ) ^ k * δ := by rw [pow_succ']; ring
        linarith
      dsimp [radK, P_k]; have : (0 : ℝ) < 2 ^ (k + 1) * δ := by positivity
      have : 0 ≤ (1 - x) ^ r := Real.rpow_nonneg (by linarith) r
      have : 0 ≤ s + t - r := by linarith
      gcongr
    have hshell_bound :
        ∫⁻ x in Ico w_k (max 0 (1 - 2 ^ (k + 1) * δ)), ENNReal.ofReal (radK α s t r a x) ∂ν ≤
          ENNReal.ofReal (C_k * 2 ^ (2 * s - r) *
            (((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t)))) := by
      calc ∫⁻ x in Ico w_k (max 0 (1 - 2 ^ (k + 1) * δ)), ENNReal.ofReal (radK α s t r a x) ∂ν
          ≤ ∫⁻ _x in Ico w_k (max 0 (1 - 2 ^ (k + 1) * δ)), ENNReal.ofReal P_k ∂ν :=
            setLIntegral_mono' measurableSet_Ico hpt_k
        _ = ENNReal.ofReal P_k * ν (Ico w_k (max 0 (1 - 2 ^ (k + 1) * δ))) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal P_k *
              ENNReal.ofReal (C_k * ((1 - w_k) ^ s / (Real.log (Real.exp 1 / (1 - w_k))) ^ α)) := by
            gcongr; rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
            exact ENNReal.ofReal_le_ofReal
              ((ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub_wk)).trans hmeas_wk)
        _ = ENNReal.ofReal
              (P_k * (C_k * ((1 - w_k) ^ s / (Real.log (Real.exp 1 / (1 - w_k))) ^ α))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (C_k * 2 ^ (2 * s - r) *
              (((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hwk_s : (1 - w_k) ^ s ≤ ((2 : ℝ) ^ (k + 2) * δ) ^ s :=
              Real.rpow_le_rpow h1wk_pos.le h1wk_le hs.le
            have hlog_pow : (Real.log (Real.exp 1 / δ)) ^ α ≤
                ((k : ℝ) + 3) ^ α * (Real.log (Real.exp 1 / (1 - w_k))) ^ α :=
              (Real.rpow_le_rpow (zero_le_one.trans hlog_δ) hlog_wk_cmp hα).trans_eq
                (Real.mul_rpow (by positivity) (zero_le_one.trans hlog_wk_ge1))
            have hbound1 :
                P_k * (C_k * ((1 - w_k) ^ s / (Real.log (Real.exp 1 / (1 - w_k))) ^ α)) ≤
                (δ ^ t * (((k : ℝ) + 3) ^ α * (Real.log (Real.exp 1 / (1 - w_k))) ^ α) /
                  (((2 : ℝ) ^ (k + 1) * δ) ^ r * ((2 : ℝ) ^ k * δ) ^ (s + t - r))) *
                (C_k * (((2 : ℝ) ^ (k + 2) * δ) ^ s /
                  (Real.log (Real.exp 1 / (1 - w_k))) ^ α)) := by dsimp [P_k]; gcongr
            refine hbound1.trans_eq ?_
            rw [Real.mul_rpow (by positivity) hδ_pos.le, Real.mul_rpow (by positivity) hδ_pos.le,
              Real.mul_rpow (by positivity) hδ_pos.le, ← Real.rpow_natCast (2 : ℝ) (k + 1),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) (k + 2),
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
            push_cast
            have hlog_ne : (Real.log (Real.exp 1 / (1 - w_k))) ^ α ≠ 0 :=
              (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog_wk_ge1) α).ne'
            have hδ_split : δ ^ t * δ ^ s = δ ^ r * δ ^ (s + t - r) := by
              rw [← Real.rpow_add hδ_pos, ← Real.rpow_add hδ_pos]; congr 1; ring
            have h2_split : (2 : ℝ) ^ (((k : ℝ) + 2) * s) =
                (2 : ℝ) ^ (2 * s - r) * (2 : ℝ) ^ (-((k : ℝ) * t)) *
                  ((2 : ℝ) ^ (((k : ℝ) + 1) * r) * (2 : ℝ) ^ ((k : ℝ) * (s + t - r))) := by
              rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                ← Real.rpow_add zero_lt_two]; congr 1; ring
            have hden_ne : (((2 : ℝ) ^ (((k : ℝ) + 1) * r) * δ ^ r) *
                ((2 : ℝ) ^ ((k : ℝ) * (s + t - r)) * δ ^ (s + t - r))) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne'
                (Real.rpow_pos_of_pos hδ_pos _).ne')
                (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two _).ne'
                (Real.rpow_pos_of_pos hδ_pos _).ne')
            calc (δ ^ t * (((k : ℝ) + 3) ^ α * (Real.log (Real.exp 1 / (1 - w_k))) ^ α) /
                    (((2 : ℝ) ^ (((k : ℝ) + 1) * r) * δ ^ r) *
                      ((2 : ℝ) ^ ((k : ℝ) * (s + t - r)) * δ ^ (s + t - r)))) *
                  (C_k * (((2 : ℝ) ^ (((k : ℝ) + 2) * s) * δ ^ s) /
                    (Real.log (Real.exp 1 / (1 - w_k))) ^ α))
                = ((C_k * ((k : ℝ) + 3) ^ α * (δ ^ t * δ ^ s) * (2 : ℝ) ^ (((k : ℝ) + 2) * s)) /
                    (((2 : ℝ) ^ (((k : ℝ) + 1) * r) * δ ^ r) *
                      ((2 : ℝ) ^ ((k : ℝ) * (s + t - r)) * δ ^ (s + t - r)))) *
                    ((Real.log (Real.exp 1 / (1 - w_k))) ^ α /
                      (Real.log (Real.exp 1 / (1 - w_k))) ^ α) := by ring
              _ = C_k * 2 ^ (2 * s - r) * (((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t))) := by
                  rw [div_self hlog_ne, mul_one, hδ_split, h2_split,
                    show C_k * ((k : ℝ) + 3) ^ α * (δ ^ r * δ ^ (s + t - r)) *
                        ((2 : ℝ) ^ (2 * s - r) * (2 : ℝ) ^ (-((k : ℝ) * t)) *
                          ((2 : ℝ) ^ (((k : ℝ) + 1) * r) * (2 : ℝ) ^ ((k : ℝ) * (s + t - r)))) =
                      (C_k * 2 ^ (2 * s - r) * (((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t)))) *
                        (((2 : ℝ) ^ (((k : ℝ) + 1) * r) * δ ^ r) *
                          ((2 : ℝ) ^ ((k : ℝ) * (s + t - r)) * δ ^ (s + t - r))) by ring,
                    mul_div_cancel_right₀ _ hden_ne]
    have hqk_eq : q ^ k = (2 : ℝ) ^ (-((k : ℝ) * (t / 3))) := by
      dsimp [q]; rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (t / 3)) k, ← Real.rpow_mul (by positivity),
        one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]; congr 2; ring
    have hkt_bound : ((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t)) ≤ M_αt * q ^ k * q ^ k := by
      have h2 : (2 : ℝ) ^ (-((k : ℝ) * t)) = (2 : ℝ) ^ (-((k : ℝ) * (t / 3))) * q ^ k * q ^ k := by
        rw [hqk_eq, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
      rw [h2, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_three_rpow_mul_two_pow_neg_le (α := α) ht k) (pow_nonneg hq_nn k)) (pow_nonneg hq_nn k)
    refine hshell_bound.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [C_k]; split_ifs with hlt_δ₀
    · have hq1 : q ^ k ≤ 1 := pow_le_one₀ hq_nn hq_lt1.le
      calc C_small * 2 ^ (2 * s - r) * (((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t)))
          ≤ C_small * 2 ^ (2 * s - r) * (M_αt * q ^ k * 1) :=
            mul_le_mul_of_nonneg_left
              (hkt_bound.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))) (by positivity)
        _ ≤ (C_small * 2 ^ (2 * s - r) * M_αt +
              C_glob * 2 ^ (2 * s - r) * M_αt * (4 * δ / δ₀) ^ (t / 3)) * q ^ k := by
            linarith [show 0 ≤ C_glob * 2 ^ (2 * s - r) * M_αt * (4 * δ / δ₀) ^ (t / 3) * q ^ k by
              positivity]
    · push Not at hlt_δ₀
      have h2k_ge : δ₀ / (4 * δ) ≤ (2 : ℝ) ^ k := by
        rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ^ (k + 2) * δ = 4 * δ * (2 : ℝ) ^ k := by rw [pow_add]; norm_num; ring
        linarith
      have hqk_le : q ^ k ≤ (4 * δ / δ₀) ^ (t / 3) := by
        rw [hqk_eq, show -((k : ℝ) * (t / 3)) = (-(k : ℝ)) * (t / 3) by ring,
          Real.rpow_mul zero_le_two, Real.rpow_neg zero_le_two, Real.rpow_natCast]
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [inv_le_comm₀ (by positivity) (by positivity)]; simpa [inv_div] using h2k_ge
      calc C_glob * 2 ^ (2 * s - r) * (((k : ℝ) + 3) ^ α * (2 : ℝ) ^ (-((k : ℝ) * t)))
          ≤ C_glob * 2 ^ (2 * s - r) * (M_αt * (4 * δ / δ₀) ^ (t / 3) * q ^ k) :=
            mul_le_mul_of_nonneg_left (hkt_bound.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqk_le hM_αt_pos.le) (pow_nonneg hq_nn k))) (by positivity)
        _ ≤ (C_small * 2 ^ (2 * s - r) * M_αt +
              C_glob * 2 ^ (2 * s - r) * M_αt * (4 * δ / δ₀) ^ (t / 3)) * q ^ k := by
            linarith [show 0 ≤ C_small * 2 ^ (2 * s - r) * M_αt * q ^ k by positivity]

private def prop22Shell (δ : ℝ) (k : ℕ) : Set ℝ :=
  Ico (max 0 (1 - 2 ^ (k + 1) * δ)) (if k = 0 then 1 else max 0 (1 - 2 ^ k * δ))

private lemma prop22Shell_pairwise_disjoint (δ : ℝ) (hδ_pos : 0 < δ) :
    Pairwise (Function.onFun Disjoint (prop22Shell δ)) := by
  have hl_anti : Antitone (fun k : ℕ ↦ max (0 : ℝ) (1 - 2 ^ (k + 1) * δ)) := fun m n hmn ↦
    max_le_max_left 0 <| by
      have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hmn 1)
      nlinarith
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst hk; simp only [prop22Shell, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, mem_Ico] at hxm hxn
    exact not_lt_of_ge ((hl_anti (by omega : m ≤ k)).trans hxm.1) hxn.2
  · exact (hmn rfl).elim
  · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    subst hk; simp only [prop22Shell, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, mem_Ico] at hxm hxn
    exact not_lt_of_ge ((hl_anti (by omega : n ≤ k)).trans hxn.1) hxm.2

private lemma iUnion_prop22Shell_eq {δ : ℝ} (hδ_pos : 0 < δ) :
    (⋃ k : ℕ, prop22Shell δ k) = Ico (0 : ℝ) 1 := by
  ext x; simp only [mem_iUnion, mem_Ico, prop22Shell]; constructor
  · rintro ⟨k, hxk1, hxk2⟩
    have hu1 : (if k = 0 then (1 : ℝ) else max 0 (1 - 2 ^ k * δ)) ≤ 1 := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have : (0 : ℝ) < 2 ^ (m + 1) * δ := by positivity
        exact max_le zero_le_one (by linarith)
    exact ⟨(le_max_left 0 _).trans hxk1, hxk2.trans_le hu1⟩
  · rintro ⟨hx0, hx1⟩
    have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * δ) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const hδ_pos
    have hex : ∃ k : ℕ, 1 - x ≤ (2 : ℝ) ^ (k + 1) * δ :=
      (hlim.eventually (eventually_ge_atTop (1 - x))).exists
    classical
    let k₀ := Nat.find hex
    refine ⟨k₀, max_le hx0 (by linarith [Nat.find_spec hex]), ?_⟩
    cases hk₀_eq : k₀ with
    | zero => simp [hx1]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hmin := Nat.find_min hex (show m < k₀ by omega); exact lt_max_of_lt_right (by linarith)

private lemma lintegral_shell_geom_sum {δ B0 A q : ℝ} (hδ_pos : 0 < δ)
    (hB0 : 0 ≤ B0) (hA : 0 ≤ A) (hq_nn : 0 ≤ q) (hq_lt1 : q < 1)
    {ν : Measure ℝ} {g : ℝ → ℝ≥0∞}
    (h0 : ∫⁻ x in prop22Shell δ 0, g x ∂ν ≤ ENNReal.ofReal B0)
    (hsucc : ∀ k : ℕ, ∫⁻ x in prop22Shell δ (k + 1), g x ∂ν ≤ ENNReal.ofReal (A * q ^ k)) :
    ∫⁻ x in Ico (0 : ℝ) 1, g x ∂ν ≤ ENNReal.ofReal (B0 + A * (1 - q)⁻¹) := by
  have h1 : (∑' k : ℕ, ∫⁻ x in prop22Shell δ (k + 1), g x ∂ν) ≤ ENNReal.ofReal (A * (1 - q)⁻¹) := by
    calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (A * q ^ k) := tsum_le_tsum hsucc
      _ = ENNReal.ofReal (∑' k : ℕ, A * q ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hA (pow_nonneg hq_nn k))
            ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left A)).symm
      _ = ENNReal.ofReal (A * (1 - q)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
  rw [← iUnion_prop22Shell_eq hδ_pos,
    setLIntegral_iUnion_of_pairwise (s := prop22Shell δ) (fun _ ↦ measurableSet_Ico)
      (prop22Shell_pairwise_disjoint δ hδ_pos), ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ', add_comm]
    exact (add_le_add h0 ((sum_le_tsum (Finset.range M)).trans h1)).trans_eq
      (ENNReal.ofReal_add hB0 (by positivity)).symm

private lemma radialKernelIntegral_bound_large_norm {α s t r C_small C_glob δ₀ : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hr_lt : r < s)
    (hC_small : 0 < C_small) (hC_glob : 0 < C_glob) (hδ₀_pos : 0 < δ₀)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsmall : ∀ x ∈ Ico (0 : ℝ) 1, 1 - δ₀ < x →
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_small)
    (hglob : ∀ x ∈ Ico (0 : ℝ) 1,
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_glob)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha_gt : 1 / 2 < ‖a‖)
    (hδ_lt : 2 * (1 - ‖a‖) < δ₀) :
    IntegrableOn (radK α s t r a) (Ico (0 : ℝ) 1) ν ∧
    ∫ x in Ico (0 : ℝ) 1, radK α s t r a x ∂ν ≤
      prop22K1 α s t r * C_small +
        prop22K2 α s t r * C_glob * ((1 - ‖a‖) / δ₀) ^ (t / 3) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hδ_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have hlog_δ : 1 ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) := one_le_log_exp_div hδ_pos (by linarith)
  have hq_lt1 : ((1 / 2 : ℝ) ^ (t / 3)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hB0_eq : prop22Shell (1 - ‖a‖) 0 = Ico (1 - 2 * (1 - ‖a‖)) 1 := by
    simp [prop22Shell, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 2 * (1 - ‖a‖))]
  have hshell0 := radialKernelIntegral_shell0 hα hs ht hr hr_lt hC_small
    (fun x hx hx_ge ↦ hsmall x hx (by linarith)) ha ha_gt
  rw [← hB0_eq] at hshell0
  have hA_tot_nn : 0 ≤ C_small * 2 ^ (2 * s - r) * prop22LogBound α t +
      C_glob * 2 ^ (2 * s - r) * prop22LogBound α t * (4 * (1 - ‖a‖) / δ₀) ^ (t / 3) := by
    have := prop22LogBound_pos (α := α) (t := t); positivity
  have hB0_nn : 0 ≤ C_small * (2 ^ (α + s) * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹) := by
    have : 0 < 1 - (1 / 2 : ℝ) ^ (s - r) :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)); positivity
  have hB_tot_nn : 0 ≤ prop22K1 α s t r * C_small +
      prop22K2 α s t r * C_glob * ((1 - ‖a‖) / δ₀) ^ (t / 3) := by
    have := prop22K1_pos (α := α) (s := s) (r := r) ht hr_lt
    have := prop22K2_pos (α := α) (s := s) (t := t) (r := r) ht; positivity
  have hAtot_Gt :
      C_small * (2 ^ (α + s) * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹) +
        (C_small * 2 ^ (2 * s - r) * prop22LogBound α t +
          C_glob * 2 ^ (2 * s - r) * prop22LogBound α t * (4 * (1 - ‖a‖) / δ₀) ^ (t / 3)) *
          (1 - (1 / 2 : ℝ) ^ (t / 3))⁻¹ =
      prop22K1 α s t r * C_small +
        prop22K2 α s t r * C_glob * ((1 - ‖a‖) / δ₀) ^ (t / 3) := by
    have h4 : (4 * (1 - ‖a‖) / δ₀) ^ (t / 3) = 4 ^ (t / 3) * ((1 - ‖a‖) / δ₀) ^ (t / 3) := by
      rw [show 4 * (1 - ‖a‖) / δ₀ = 4 * ((1 - ‖a‖) / δ₀) by ring,
        Real.mul_rpow zero_le_four (by positivity)]
    dsimp [prop22K1, prop22K2]; rw [h4]; ring
  refine integrableOn_and_integral_le_of_lintegral_ofReal_le measurableSet_Ico
    (measurable_const.div <| ((measurable_const.sub measurable_id).pow_const _).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _))
    (fun x hx ↦ by
      have h1ax : 0 < 1 - ‖a‖ * x := by nlinarith [norm_nonneg a, hx.1, hx.2]
      dsimp [radK]; exact div_nonneg (mul_nonneg (Real.rpow_nonneg hδ_pos.le t)
        (Real.rpow_nonneg (zero_le_one.trans hlog_δ) α))
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le r) (Real.rpow_nonneg h1ax.le _)))
    hB_tot_nn
    ((lintegral_shell_geom_sum hδ_pos hB0_nn hA_tot_nn (by positivity) hq_lt1 hshell0 fun k ↦ by
      rw [show prop22Shell (1 - ‖a‖) (k + 1) =
        Ico (max 0 (1 - 2 ^ (k + 2) * (1 - ‖a‖))) (max 0 (1 - 2 ^ (k + 1) * (1 - ‖a‖))) by
        simp [prop22Shell]]
      exact radialKernelIntegral_shell_succ hα hs ht hr hr_lt hC_small hC_glob hδ₀_pos
        hsmall hglob ha ha_gt k).trans_eq (by rw [hAtot_Gt]))

private lemma prop22_condI_imp_condII {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hi : Complex.IsUnitIntervalLogCarleson α s ν) :
    Prop22CondII α s t r ν := by
  rcases hi with ⟨C_raw, hC_raw⟩
  set C_glob : ℝ := max C_raw 1
  have hC_glob : 0 < C_glob := zero_lt_one.trans_le (le_max_right C_raw 1)
  have hglob : ∀ x ∈ Ico (0 : ℝ) 1,
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_glob :=
    fun x hx ↦ (hC_raw x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left C_raw 1))
  set B_small : ℝ := max 1 ((1 / 2 : ℝ) ^ t) * (Real.log (2 * Real.exp 1)) ^ α *
    max 1 ((1 / 2 : ℝ) ^ (-(s + t - r))) * (C_glob * 2 ^ r * (1 - (1 / 2 : ℝ) ^ (s - r))⁻¹)
  set B_large : ℝ := prop22K1 α s t r * C_glob + prop22K2 α s t r * C_glob
  refine ⟨fun a ha ↦ ?_, max B_small B_large, fun a ha ↦ ?_⟩
  · by_cases hhalf : ‖a‖ ≤ 1 / 2
    · exact (radialKernelIntegral_bound_small_norm hα hs hr hr_lt hC_glob.le hglob ha hhalf).1
    · push Not at hhalf; have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      exact (radialKernelIntegral_bound_large_norm hα hs ht hr hr_lt hC_glob hC_glob zero_lt_one
        (fun x hx _ ↦ hglob x hx) hglob ha hhalf (by linarith)).1
  · by_cases hhalf : ‖a‖ ≤ 1 / 2
    · exact (radialKernelIntegral_bound_small_norm hα hs hr hr_lt hC_glob.le hglob ha hhalf).2.trans
        (le_max_left _ _)
    · push Not at hhalf; have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have h1 := (radialKernelIntegral_bound_large_norm hα hs ht hr hr_lt hC_glob hC_glob
        zero_lt_one (fun x hx _ ↦ hglob x hx) hglob ha hhalf (by linarith)).2
      have hrpow1 : ((1 - ‖a‖) / 1) ^ (t / 3) ≤ 1 := by
        rw [div_one]
        exact Real.rpow_le_one (sub_nonneg.mpr ha1.le) (by linarith [norm_nonneg a]) (by positivity)
      have hK2 := prop22K2_pos (α := α) (s := s) (t := t) (r := r) ht
      exact h1.trans ((by gcongr : prop22K1 α s t r * C_glob +
        prop22K2 α s t r * C_glob * ((1 - ‖a‖) / 1) ^ (t / 3) ≤
        prop22K1 α s t r * C_glob + prop22K2 α s t r * C_glob * 1).trans
        ((by dsimp [B_large]; ring : _ = B_large).trans_le (le_max_right _ _)))

/-- Four-way reproducing-kernel equivalence for `Complex.IsUnitIntervalLogCarleson α s ν`:
for `0 < t`, `0 ≤ α`, `0 ≤ r`, `r < s`, and a finite Borel measure `ν` on `ℝ` concentrated on
`[0, 1)`, `Complex.IsUnitIntervalLogCarleson α s ν`, `Prop22CondII α s t r ν`,
`Prop22CondIII α s t r ν`, and `Prop22CondIV α s t r ν` are mutually equivalent. -/
theorem prop_2_2_tfae {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    List.TFAE [Complex.IsUnitIntervalLogCarleson α s ν,
      Prop22CondII α s t r ν, Prop22CondIII α s t r ν, Prop22CondIV α s t r ν] := by
  tfae_have 1 → 2 := prop22_condI_imp_condII hα hs ht hr hr_lt
  tfae_have 2 → 3 := prop22_condII_imp_condIII ht hr_lt
  tfae_have 3 → 4 := prop22_condIII_imp_condIV
  tfae_have 4 → 2 := prop22_condIV_imp_condII
  tfae_have 3 → 1 := prop22_condIII_imp_condI hα hs ht hr hsupp
  tfae_finish

/-- Equivalence between `Complex.IsUnitIntervalLogCarleson α s ν` and `Prop22CondII α s t r ν`. -/
theorem prop_2_2_i_iff_ii {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsUnitIntervalLogCarleson α s ν ↔ Prop22CondII α s t r ν :=
  (prop_2_2_tfae hα hs ht hr hr_lt hsupp).out 1 2

/-- Equivalence between `Complex.IsUnitIntervalLogCarleson α s ν` and `Prop22CondIII α s t r ν`. -/
theorem prop_2_2_i_iff_iii {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsUnitIntervalLogCarleson α s ν ↔ Prop22CondIII α s t r ν :=
  (prop_2_2_tfae hα hs ht hr hr_lt hsupp).out 1 3

/-- Equivalence between `Complex.IsUnitIntervalLogCarleson α s ν` and `Prop22CondIV α s t r ν`. -/
theorem prop_2_2_i_iff_iv {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsUnitIntervalLogCarleson α s ν ↔ Prop22CondIV α s t r ν :=
  (prop_2_2_tfae hα hs ht hr hr_lt hsupp).out 1 4

private lemma prop23_condI_imp_condII {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0)
    (hi : Complex.IsVanishingUnitIntervalLogCarleson α s ν) :
    Prop23CondII α s t r ν := by
  have hbdd : Complex.IsUnitIntervalLogCarleson α s ν := by
    rw [← Complex.isLogCarlesonMeasure_diskRadialEmbedMeasure_iff hα hs hsupp]
    exact ((Complex.isVanishingLogCarlesonMeasure_diskRadialEmbedMeasure_iff hα hs hsupp).mpr
      hi).isLogCarlesonMeasure
  obtain ⟨hint_ii, _, _⟩ := prop22_condI_imp_condII hα hs ht hr hr_lt hbdd
  rcases hbdd with ⟨C_raw, hC_raw⟩
  set C_glob : ℝ := max C_raw 1
  have hC_glob : 0 < C_glob := zero_lt_one.trans_le (le_max_right C_raw 1)
  have hglob : ∀ x ∈ Ico (0 : ℝ) 1,
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_glob :=
    fun x hx ↦ (hC_raw x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left C_raw 1))
  refine ⟨hint_ii, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hK1 := prop22K1_pos (α := α) (s := s) (r := r) ht hr_lt
  have hK2 := prop22K2_pos (α := α) (s := s) (t := t) (r := r) ht
  set C_small : ℝ := ε / (2 * prop22K1 α s t r)
  have hC_small : 0 < C_small := by positivity
  have hvan_ev := (Complex.isVanishingUnitIntervalLogCarleson_iff.mp hi).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hC_small))
  rcases Metric.mem_nhdsWithin_iff.mp hvan_ev with ⟨r₀, hr₀_pos, hr₀_sub⟩
  set δ₀ : ℝ := min r₀ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀_pos zero_lt_one
  set η : ℝ := min (1 / 2) (min (δ₀ / 2)
    (δ₀ * (ε / (2 * (prop22K2 α s t r * C_glob))) ^ (3 / t)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  rw [Filter.eventually_comap]
  filter_upwards [Ioo_mem_nhdsLT (a := (1 : ℝ) - η) (b := 1) (by linarith)] with u hu a hua
  subst hua
  have ha : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hu.2
  have h1a_lt_η : 1 - ‖a‖ < η := by linarith [hu.1]
  have ha_gt : 1 / 2 < ‖a‖ := by
    have : 1 - ‖a‖ < 1 / 2 := h1a_lt_η.trans_le (min_le_left _ _); linarith
  have h2δ_lt : 2 * (1 - ‖a‖) < δ₀ := by
    have : 1 - ‖a‖ < δ₀ / 2 := h1a_lt_η.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hsmall : ∀ x ∈ Ico (0 : ℝ) 1, 1 - δ₀ < x →
      Complex.unitIntervalLogCarlesonRatio α s ν x ≤ ENNReal.ofReal C_small := by
    intro x hx hx_gt; refine (hr₀_sub ⟨?_, hx.2⟩).le
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    exact lt_of_lt_of_le (by linarith) (min_le_left r₀ 1)
  have h2 := (radialKernelIntegral_bound_large_norm hα hs ht hr hr_lt hC_small hC_glob hδ₀_pos
    hsmall hglob ha ha_gt h2δ_lt).2
  have hnonneg : 0 ≤ ∫ x in Ico (0 : ℝ) 1, radK α s t r a x ∂ν := by
    refine setIntegral_nonneg measurableSet_Ico fun x hx ↦ ?_
    have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr hu.2
    have hlog : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
      zero_le_one.trans (one_le_log_exp_div h1a (by linarith [norm_nonneg a]))
    dsimp [radK]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1a.le t) (Real.rpow_nonneg hlog α))
      (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hx.2).le r)
        (Real.rpow_nonneg (by nlinarith [norm_nonneg a, hu.2, hx.1, hx.2]) _))
  have hterm1 : prop22K1 α s t r * C_small = ε / 2 := by dsimp [C_small]; field_simp [hK1.ne']
  have hterm2 : prop22K2 α s t r * C_glob * ((1 - ‖a‖) / δ₀) ^ (t / 3) < ε / 2 := by
    have hlt1 : 1 - ‖a‖ < δ₀ * (ε / (2 * (prop22K2 α s t r * C_glob))) ^ (3 / t) :=
      h1a_lt_η.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hdiv_lt : (1 - ‖a‖) / δ₀ < (ε / (2 * (prop22K2 α s t r * C_glob))) ^ (3 / t) := by
      rw [div_lt_iff₀ hδ₀_pos]; linarith
    have hrpow_lt : ((1 - ‖a‖) / δ₀) ^ (t / 3) < ε / (2 * (prop22K2 α s t r * C_glob)) := by
      calc ((1 - ‖a‖) / δ₀) ^ (t / 3)
          < ((ε / (2 * (prop22K2 α s t r * C_glob))) ^ (3 / t)) ^ (t / 3) :=
            Real.rpow_lt_rpow (div_nonneg (sub_nonneg.mpr hu.2.le) hδ₀_pos.le) hdiv_lt
              (by positivity)
        _ = ε / (2 * (prop22K2 α s t r * C_glob)) := by
            rw [← Real.rpow_mul (by positivity),
              show (3 / t) * (t / 3) = (1 : ℝ) by field_simp [ht.ne'], Real.rpow_one]
    have hK2C_pos : 0 < prop22K2 α s t r * C_glob := by positivity
    calc prop22K2 α s t r * C_glob * ((1 - ‖a‖) / δ₀) ^ (t / 3)
        < (prop22K2 α s t r * C_glob) * (ε / (2 * (prop22K2 α s t r * C_glob))) :=
          mul_lt_mul_of_pos_left hrpow_lt hK2C_pos
      _ = ε / 2 := by field_simp [hK2C_pos.ne']
  change |∫ x in Ico (0 : ℝ) 1, radK α s t r a x ∂ν - 0| < ε
  rw [sub_zero, abs_of_nonneg hnonneg]; linarith

/-- Four-way vanishing reproducing-kernel equivalence for
`Complex.IsVanishingUnitIntervalLogCarleson α s ν`: for `0 < t`, `0 ≤ α`, `0 ≤ r`, `r < s`,
and a finite Borel measure `ν` on `ℝ` concentrated on `[0, 1)`,
`Complex.IsVanishingUnitIntervalLogCarleson α s ν`, `Prop23CondII α s t r ν`,
`Prop23CondIII α s t r ν`, and `Prop23CondIV α s t r ν` are mutually equivalent. -/
theorem prop_2_3_tfae {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    List.TFAE [Complex.IsVanishingUnitIntervalLogCarleson α s ν,
      Prop23CondII α s t r ν, Prop23CondIII α s t r ν, Prop23CondIV α s t r ν] := by
  tfae_have 1 → 2 := prop23_condI_imp_condII hα hs ht hr hr_lt hsupp
  tfae_have 2 → 3 := prop23_condII_imp_condIII ht hr_lt
  tfae_have 3 → 4 := prop23_condIII_imp_condIV
  tfae_have 4 → 2 := prop23_condIV_imp_condII
  tfae_have 3 → 1 := prop23_condIII_imp_condI hα hs ht hr hsupp
  tfae_finish

/-- Equivalence between `Complex.IsVanishingUnitIntervalLogCarleson α s ν` and
`Prop23CondII α s t r ν`. -/
theorem prop_2_3_i_iff_ii {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsVanishingUnitIntervalLogCarleson α s ν ↔ Prop23CondII α s t r ν :=
  (prop_2_3_tfae hα hs ht hr hr_lt hsupp).out 1 2

/-- Equivalence between `Complex.IsVanishingUnitIntervalLogCarleson α s ν` and
`Prop23CondIII α s t r ν`. -/
theorem prop_2_3_i_iff_iii {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsVanishingUnitIntervalLogCarleson α s ν ↔ Prop23CondIII α s t r ν :=
  (prop_2_3_tfae hα hs ht hr hr_lt hsupp).out 1 3

/-- Equivalence between `Complex.IsVanishingUnitIntervalLogCarleson α s ν` and
`Prop23CondIV α s t r ν`. -/
theorem prop_2_3_i_iff_iv {α s t r : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (hr : 0 ≤ r) (hr_lt : r < s) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsVanishingUnitIntervalLogCarleson α s ν ↔ Prop23CondIV α s t r ν :=
  (prop_2_3_tfae hα hs ht hr hr_lt hsupp).out 1 4

end Propositions22And23

end Papers.arxiv_2305_02717
