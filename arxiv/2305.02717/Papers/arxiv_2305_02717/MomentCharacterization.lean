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
public import PaperLib.Analysis.Complex.CesaroOperator.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Characterization of Logarithmic Carleson Measures (`arXiv:2305.02717`, Section 2.1–2.2)

Formalizes Proposition 2.1 and Remark 2 of Fangmei Sun, Fangqin Ye, and Liuchang Zhou, *"A
Cesàro-like operator from Besov spaces to some spaces of analytic functions"* (`arXiv:2305.02717v1`,
lines 202–268):

* **Proposition 2.1 (`prop_2_1_bounded`, `prop_2_1_bounded_iff_forall`, `prop_2_1_vanishing`)**:
  characterization of $(\alpha, s)$-logarithmic Carleson measures and vanishing
  $(\alpha, s)$-logarithmic Carleson measures on $[0, 1)$ via the asymptotic decay of their power
  moments $\mu_n = \int_{[0, 1)} t^n \, d\mu(t)$ of order
  $O((n + 1)^{-s} (\log(n + 1))^{-\alpha})$ and $o((n + 1)^{-s} (\log(n + 1))^{-\alpha})$.
* **Remark 2 (`remark_2_counterexample`)**: necessity of support on $[0, 1)$, witnessed on
  $\mathbb{D}$ by the weighted area measure $d\nu_s(w) = (1 - |w|^2)^{s-2} \, dA(w)$ ($s > 1$,
  $\alpha > 0$), which has vanishing positive moments yet fails to be an $(\alpha, s)$-logarithmic
  Carleson measure.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2305_02717

/-! ### Section 2.1: Moment Characterization (Proposition 2.1) -/

section Proposition21

private lemma one_le_log_exp_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

private lemma moment_denom_pos {s α : ℝ} (_hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    0 < ((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_pos (Real.rpow_pos_of_pos hn1 s) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) α)

private lemma measure_Ico_le_of_ratio_le {α s C : ℝ} (hC : 0 ≤ C)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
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

private lemma measureMoment_eq_integral_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    measureMoment ν n = (n : ℝ) * ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * ν.real (Ico t 1) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ₂ : Measure ℝ := ν.restrict (Ico (0 : ℝ) 1)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  let g : ℝ × ℝ → ℝ := S.indicator (fun p : ℝ × ℝ ↦ (n : ℝ) * p.1 ^ (n - 1))
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_fst.pow_const (n - 1))).indicator hS_meas
  have hg_int : Integrable g (μ₁.prod μ₂) := by
    refine Integrable.mono' (integrable_const (n : ℝ)) hg_meas.aestronglyMeasurable ?_
    dsimp only [μ₁, μ₂]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ico)]
    refine Eventually.of_forall fun p hp ↦ ?_
    dsimp [g]; by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hp.1.1.le _))]
      have : p.1 ^ (n - 1) ≤ 1 := pow_le_one₀ hp.1.1.le hp.1.2.le
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [indicator_of_notMem hpS, abs_zero]; exact Nat.cast_nonneg n
  have hswap := integral_integral_swap (f := fun t x ↦ g (t, x)) hg_int
  have hlhs : ∫ t, (∫ x, g (t, x) ∂μ₂) ∂μ₁ =
      (n : ℝ) * ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * ν.real (Ico t 1) := by
    dsimp only [μ₁]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hslice : ∀ x : ℝ, g (t, x) = (Ico t 1).indicator (fun _ ↦ (n : ℝ) * t ^ (n - 1)) x :=
      fun x ↦ by
        dsimp [g, S]; by_cases hx : x ∈ Ico t 1
        · rw [indicator_of_mem hx, indicator_of_mem (show t ≤ x ∧ x < 1 from hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (show ¬ (t ≤ x ∧ x < 1) from hx)]
    simp_rw [hslice]; rw [integral_indicator measurableSet_Ico, setIntegral_const]
    simp only [μ₂, Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico_left ht.1.le), smul_eq_mul, Measure.real]; ring
  have hrhs : ∫ x, (∫ t, g (t, x) ∂μ₁) ∂μ₂ = measureMoment ν n := by
    rw [measureMoment_def]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    have hslice : ∀ t : ℝ, (Ioo (0 : ℝ) 1).indicator (fun t ↦ g (t, x)) t =
        (Ioc (0 : ℝ) x).indicator (fun t ↦ (n : ℝ) * t ^ (n - 1)) t := fun t ↦ by
      dsimp [g, S]; by_cases ht_ioc : t ∈ Ioc (0 : ℝ) x
      · rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht_ioc.1, lt_of_le_of_lt ht_ioc.2 hx.2⟩),
          indicator_of_mem (show t ≤ x ∧ x < 1 from ⟨ht_ioc.2, hx.2⟩), indicator_of_mem ht_ioc]
      · rw [indicator_of_notMem ht_ioc]; by_cases ht_ioo : t ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem ht_ioo, indicator_of_notMem]
          rintro ⟨htx, _⟩; exact ht_ioc ⟨ht_ioo.1, htx⟩
        · rw [indicator_of_notMem ht_ioo]
    have heq1 : ∫ t, g (t, x) ∂μ₁ = ∫ t in Ioc (0 : ℝ) x, (n : ℝ) * t ^ (n - 1) := by
      dsimp only [μ₁]; rw [← integral_indicator measurableSet_Ioo]
      simp_rw [hslice]; rw [integral_indicator measurableSet_Ioc]
    rw [heq1, ← intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_pow n t)
        ((continuous_const.mul (continuous_pow (n - 1))).continuousOn.intervalIntegrable),
      zero_pow (by omega : n ≠ 0), sub_zero]
  rw [hlhs, hrhs] at hswap; exact hswap.symm

private lemma integral_pow_mul_one_sub_rpow_le {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s ≤
      max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1)) * ((n : ℝ) + 1) ^ (-s) := by
  have hs1_pos : 0 < s + 1 := by linarith
  set C₀ : ℝ := max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1))
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, tsub_self, pow_zero, one_mul, one_add_one_eq_two]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ s) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith)), Real.zero_rpow hs1_pos.ne', sub_zero,
      Real.one_rpow, Real.rpow_neg zero_le_two]
    have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'
    calc 1 / (s + 1) = (2 ^ s / (s + 1)) * ((2 : ℝ) ^ s)⁻¹ := by field_simp [h2s]
      _ ≤ C₀ * ((2 : ℝ) ^ s)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · set m : ℝ := (n : ℝ) - 1
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) (Ioo (0 : ℝ) 1) :=
      (((continuous_pow (n - 1)).continuousOn.mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr hs.le)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_exp :
        IntegrableOn (fun t : ℝ ↦ Real.exp (-m * (1 - t)) * (1 - t) ^ s) (Ioo (0 : ℝ) 1) :=
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn.mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr hs.le)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
        t ^ (n - 1) * (1 - t) ^ s ≤ Real.exp (-m * (1 - t)) * (1 - t) ^ s := by
      intro t ht
      have ht_le : t ≤ Real.exp (-(1 - t)) := by
        simpa [sub_eq_add_neg] using Real.add_one_le_exp (t - 1)
      have hpow_le : t ^ (n - 1) ≤ Real.exp (-m * (1 - t)) := by
        calc t ^ (n - 1) ≤ (Real.exp (-(1 - t))) ^ (n - 1) := pow_le_pow_left₀ ht.1.le ht_le _
          _ = Real.exp ((n - 1 : ℕ) * (-(1 - t))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-m * (1 - t)) := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; dsimp [m]; ring_nf
      exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (sub_pos.mpr ht.2).le s)
    have h1 := setIntegral_mono_on hint_lhs hint_exp measurableSet_Ioo hpt
    have h2 : ∫ t in Ioo (0 : ℝ) 1, Real.exp (-m * (1 - t)) * (1 - t) ^ s =
        m ^ (-(s + 1)) * ∫ u in Ioo (0 : ℝ) m, Real.exp (-u) * u ^ s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm_pos.le]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ Real.exp (-m * x) * x ^ s) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have hscale := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (a := (0 : ℝ)) (b := 1) hm_pos.ne'
      simp only [sub_self, sub_zero, mul_zero, mul_one, smul_eq_mul] at hsub hscale
      have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (-m * x) * x ^ s =
          m ^ (-s) * ∫ x in (0 : ℝ)..1, Real.exp (-(m * x)) * (m * x) ^ s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le zero_le_one] at hx
        rw [Real.mul_rpow hm_pos.le hx.1, ← mul_assoc, ← mul_assoc,
          mul_comm (m ^ (-s)) (Real.exp (-(m * x))), mul_assoc (Real.exp (-(m * x))),
          ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, mul_one, neg_mul]
      rw [hsub, hcongr, hscale, ← mul_assoc, ← Real.rpow_neg_one m, ← Real.rpow_add hm_pos]; ring_nf
    have h3 : ∫ u in Ioo (0 : ℝ) m, Real.exp (-u) * u ^ s ≤ Real.Gamma (s + 1) := by
      rw [Real.Gamma_eq_integral hs1_pos]
      have hint_ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi (0 : ℝ)) := by
        simpa [mul_comm, show s + 1 - 1 = s by ring] using Real.GammaIntegral_convergent hs1_pos
      calc ∫ u in Ioo (0 : ℝ) m, Real.exp (-u) * u ^ s
          ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ s :=
            setIntegral_mono_set hint_ioi (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
              mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le s))
              (Eventually.of_forall Ioo_subset_Ioi_self)
        _ = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s + 1 - 1) :=
            setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [add_sub_cancel_right]
    have hm_rpow : m ^ (-(s + 1)) ≤ 3 ^ (s + 1) * ((n : ℝ) + 1) ^ (-(s + 1)) := by
      have hm_ge : ((n : ℝ) + 1) / 3 ≤ m := by dsimp [m]; linarith
      calc m ^ (-(s + 1)) ≤ (((n : ℝ) + 1) / 3) ^ (-(s + 1)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge (by linarith)
        _ = 3 ^ (s + 1) * ((n : ℝ) + 1) ^ (-(s + 1)) := by
            rw [Real.div_rpow (by positivity) zero_le_three, div_eq_mul_inv,
              Real.rpow_neg zero_le_three, inv_inv, mul_comm]
    have hGamma_pos : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos hs1_pos
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpow_split : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(s + 1)) = ((n : ℝ) + 1) ^ (-s) := by
      have h1 : ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (-(s + 1)) = ((n : ℝ) + 1) ^ (-s) := by
        rw [← Real.rpow_add hn1_pos]; ring_nf
      rwa [Real.rpow_one] at h1
    calc (n : ℝ) * ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s
        ≤ ((n : ℝ) + 1) * (m ^ (-(s + 1)) * Real.Gamma (s + 1)) := by
          refine mul_le_mul (by linarith) ?_ (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
            mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le s))
            (by positivity)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hm_pos.le _))
      _ ≤ ((n : ℝ) + 1) *
            (3 ^ (s + 1) * ((n : ℝ) + 1) ^ (-(s + 1)) * Real.Gamma (s + 1)) := by gcongr
      _ = (3 ^ (s + 1) * Real.Gamma (s + 1)) *
            (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(s + 1))) := by ring
      _ = (3 ^ (s + 1) * Real.Gamma (s + 1)) * ((n : ℝ) + 1) ^ (-s) := by rw [hpow_split]
      _ ≤ C₀ * ((n : ℝ) + 1) ^ (-s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

private lemma tendsto_tail_ratio_zero {α s : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * Real.exp (-(((n : ℝ) - 1) / Real.sqrt ((n : ℝ) + 1))) *
        (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil (2 + 2 * s + α)
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (Real.exp 2 * 2 ^ α)
  rw [mul_zero] at hlim
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim.comp hsqrt)
    (Eventually.of_forall fun n ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith); positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  set y : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy_gt1 : 1 < y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
  have hy_sq : y ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hy2 : y ^ (2 : ℝ) = y ^ (2 : ℕ) := Real.rpow_natCast y 2
  have hlog_le : (Real.log ((n : ℝ) + 1)) ^ α ≤ 2 ^ α * y ^ α := by
    have hlog_eq : Real.log ((n : ℝ) + 1) = 2 * Real.log y := by
      rw [← hy_sq, Real.log_pow]; norm_num
    rw [hlog_eq, ← Real.mul_rpow zero_le_two hy_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg zero_le_two (Real.log_nonneg hy_gt1.le))
      (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hy_pos).trans (by linarith))
        zero_le_two) hα
  have hns_le : ((n : ℝ) + 1) ^ s ≤ y ^ (2 * s) := by rw [← hy_sq, ← hy2, ← Real.rpow_mul hy_pos.le]
  have hprod_y : y ^ (2 : ℝ) * y ^ (2 * s) * y ^ α ≤ y ^ (k : ℝ) := by
    rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]
    exact Real.rpow_le_rpow_of_exponent_le hy_gt1.le (Nat.le_ceil _)
  have hexp_le : Real.exp (-(((n : ℝ) - 1) / y)) ≤ Real.exp 2 * Real.exp (-y) := by
    have hsub : -(((n : ℝ) - 1) / y) ≤ 2 + (-y) := by
      rw [show -(((n : ℝ) - 1) / y) = 2 / y - y by field_simp [hy_pos.ne']; linarith]
      linarith [div_le_self zero_le_two hy_gt1.le]
    exact (Real.exp_le_exp.mpr hsub).trans_eq (Real.exp_add 2 (-y))
  have hlog_nn : 0 ≤ (Real.log ((n : ℝ) + 1)) ^ α :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) α
  have hn_le : (n : ℝ) ≤ y ^ (2 : ℝ) := by rw [hy2, hy_sq]; linarith
  dsimp only [Function.comp_apply]
  calc (n : ℝ) * Real.exp (-(((n : ℝ) - 1) / y)) *
        (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)
      = ((n : ℝ) * ((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) *
          Real.exp (-(((n : ℝ) - 1) / y)) := by ring
    _ ≤ (y ^ (2 : ℝ) * y ^ (2 * s) * (2 ^ α * y ^ α)) * (Real.exp 2 * Real.exp (-y)) := by gcongr
    _ = Real.exp 2 * 2 ^ α * ((y ^ (2 : ℝ) * y ^ (2 * s) * y ^ α) * Real.exp (-y)) := by ring
    _ ≤ Real.exp 2 * 2 ^ α * (y ^ k * Real.exp (-y)) := by rw [← Real.rpow_natCast y k]; gcongr

private lemma measureMoment_master_bound {α s C_small C_glob δ₀ : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (hC_small : 0 ≤ C_small) (hC_glob : 0 ≤ C_glob)
    (_hδ₀ : 0 < δ₀) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hbound_small : ∀ t ∈ Ico (0 : ℝ) 1, 1 - δ₀ < t →
      Complex.unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C_small)
    (hbound_glob : ∀ t ∈ Ico (0 : ℝ) 1,
      Complex.unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C_glob)
    {n : ℕ} (hn : 1 ≤ n) (hn_large : 1 / Real.sqrt ((n : ℝ) + 1) < δ₀) :
    measureMoment ν n ≤
      C_glob * ((n : ℝ) * Real.exp (-(((n : ℝ) - 1) / Real.sqrt ((n : ℝ) + 1)))) +
        C_small * 2 ^ α * max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1)) /
          (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hn1_ge2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_n_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog_n_rpow_pos : 0 < (Real.log ((n : ℝ) + 1)) ^ α := Real.rpow_pos_of_pos hlog_n_pos α
  set y : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hy_gt1 : 1 < y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
  set t₁ : ℝ := 1 - 1 / y
  have ht₁_pos : 0 < t₁ := sub_pos.mpr ((div_lt_one hy_pos).mpr hy_gt1)
  have ht₁_lt1 : t₁ < 1 := sub_lt_self 1 (div_pos one_pos hy_pos)
  let f : ℝ → ℝ := fun t ↦ t ^ (n - 1) * ν.real (Ico t 1)
  have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    have hanti : Antitone (fun t : ℝ ↦ ν.real (Ico t 1)) := fun _ _ hab ↦
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Ico_subset_Ico_left hab))
    let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      ((measurable_id.pow_const (n - 1)).mul hanti.measurable).aestronglyMeasurable (ν.real univ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [f, Measure.real]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) ENNReal.toReal_nonneg)]
    calc t ^ (n - 1) * ENNReal.toReal (ν (Ico t 1))
        ≤ 1 * ENNReal.toReal (ν univ) := mul_le_mul (pow_le_one₀ ht.1.le ht.2.le)
          (ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ _)))
          ENNReal.toReal_nonneg zero_le_one
      _ = ENNReal.toReal (ν univ) := one_mul _
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, f t =
      (∫ t in Ioo (0 : ℝ) t₁, f t) + (∫ t in Ioo t₁ 1, f t) := by
    have hf_ioc : IntegrableOn f (Ioc (0 : ℝ) 1) := hf_int.congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc ht₁_pos.le ht₁_lt1.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_ioc.mono_set (Ioc_subset_Ioc_right ht₁_lt1.le))
        (hf_ioc.mono_set (Ioc_subset_Ioc_left ht₁_pos.le))]
  have hleft : (n : ℝ) * ∫ t in Ioo (0 : ℝ) t₁, f t ≤
      C_glob * ((n : ℝ) * Real.exp (-(((n : ℝ) - 1) / y))) := by
    have hpt_l : ∀ t ∈ Ioo (0 : ℝ) t₁, f t ≤ C_glob * Real.exp (-(((n : ℝ) - 1) / y)) := by
      intro t ht
      have ht01 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans ht₁_lt1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht01.2
      have hden : 1 ≤ (Real.log (Real.exp 1 / (1 - t))) ^ α :=
        Real.one_le_rpow (one_le_log_exp_div h1t (by linarith [ht01.1])) hα
      have hmeas_le : ν.real (Ico t 1) ≤ C_glob := by
        have h1 := measure_Ico_le_of_ratio_le hC_glob ht01.1 ht01.2 (hbound_glob t ht01)
        have hnum : (1 - t) ^ s ≤ 1 := Real.rpow_le_one h1t.le (by linarith [ht01.1]) hs.le
        exact h1.trans ((mul_le_mul_of_nonneg_left
          ((div_le_one (zero_lt_one.trans_le hden)).mpr (hnum.trans hden)) hC_glob).trans_eq
          (mul_one C_glob))
      have ht_le_exp : t ≤ Real.exp (-(1 / y)) :=
        (ht.2.le.trans_eq (by dsimp [t₁]; ring)).trans (Real.add_one_le_exp _)
      have hpow_le : t ^ (n - 1) ≤ Real.exp (-(((n : ℝ) - 1) / y)) := by
        calc t ^ (n - 1) ≤ (Real.exp (-(1 / y))) ^ (n - 1) := pow_le_pow_left₀ ht.1.le ht_le_exp _
          _ = Real.exp ((n - 1 : ℕ) * (-(1 / y))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(((n : ℝ) - 1) / y)) := by rw [Nat.cast_sub hn, Nat.cast_one]; ring_nf
      rw [mul_comm C_glob]
      exact mul_le_mul hpow_le hmeas_le ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hvol : ENNReal.toReal (ENNReal.ofReal t₁) ≤ 1 := by
      rw [ENNReal.toReal_ofReal ht₁_pos.le]; exact ht₁_lt1.le
    calc (n : ℝ) * ∫ t in Ioo (0 : ℝ) t₁, f t
        ≤ (n : ℝ) * ∫ _t in Ioo (0 : ℝ) t₁, (C_glob * Real.exp (-(((n : ℝ) - 1) / y))) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hf_int.mono_set (Ioo_subset_Ioo_right ht₁_lt1.le))
              (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo hpt_l) (by positivity)
      _ ≤ C_glob * ((n : ℝ) * Real.exp (-(((n : ℝ) - 1) / y))) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, smul_eq_mul]
          calc (n : ℝ) * (ENNReal.toReal (ENNReal.ofReal t₁) *
                (C_glob * Real.exp (-(((n : ℝ) - 1) / y))))
              ≤ (n : ℝ) * (1 * (C_glob * Real.exp (-(((n : ℝ) - 1) / y)))) := by gcongr
            _ = C_glob * ((n : ℝ) * Real.exp (-(((n : ℝ) - 1) / y))) := by ring
  have hright : (n : ℝ) * ∫ t in Ioo t₁ 1, f t ≤
      C_small * 2 ^ α * max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1)) /
        (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
    have hint_full : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) (Ioo (0 : ℝ) 1) :=
      (((continuous_pow (n - 1)).continuousOn.mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr hs.le)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    set K : ℝ := C_small * 2 ^ α / (Real.log ((n : ℝ) + 1)) ^ α
    have hK_nonneg : 0 ≤ K := by positivity
    have hpt_r : ∀ t ∈ Ioo t₁ 1, f t ≤ K * (t ^ (n - 1) * (1 - t) ^ s) := by
      intro t ht
      have ht01 : t ∈ Ico (0 : ℝ) 1 := ⟨(ht₁_pos.trans ht.1).le, ht.2⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t_le : 1 - t ≤ 1 / y := by have := ht.1; dsimp [t₁] at this; linarith
      have hlog1 : 1 ≤ Real.log (Real.exp 1 / (1 - t)) := one_le_log_exp_div h1t (by linarith)
      have hlog_cmp : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (Real.exp 1 / (1 - t)) := by
        have hlog_eq : Real.log ((n : ℝ) + 1) = 2 * Real.log y := by
          dsimp [y]
          rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Real.log_pow]; norm_num
        have hy_le_div : y ≤ Real.exp 1 / (1 - t) := by
          rw [le_div_iff₀ h1t]
          have : y * (1 - t) ≤ y * (1 / y) := mul_le_mul_of_nonneg_left h1t_le hy_pos.le
          rw [mul_one_div_cancel hy_pos.ne'] at this; linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [hlog_eq]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hy_pos hy_le_div) zero_le_two
      have hlog_rpow : (Real.log ((n : ℝ) + 1)) ^ α ≤
          2 ^ α * (Real.log (Real.exp 1 / (1 - t))) ^ α :=
        (Real.rpow_le_rpow hlog_n_pos.le hlog_cmp hα).trans_eq
          (Real.mul_rpow zero_le_two (zero_le_one.trans hlog1))
      have hinv_le : ((Real.log (Real.exp 1 / (1 - t))) ^ α)⁻¹ ≤
          2 ^ α / (Real.log ((n : ℝ) + 1)) ^ α := by
        rw [le_div_iff₀ hlog_n_rpow_pos,
          inv_mul_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) α),
          mul_comm _ ((2 : ℝ) ^ α)]; exact hlog_rpow
      have hmeas_le := measure_Ico_le_of_ratio_le hC_small ht01.1 ht01.2
        (hbound_small t ht01 (by dsimp [t₁] at ht; linarith [ht.1]))
      have : 0 ≤ t ^ (n - 1) * (1 - t) ^ s :=
        mul_nonneg (pow_nonneg ht01.1 _) (Real.rpow_nonneg h1t.le s)
      dsimp [f, K]
      calc t ^ (n - 1) * ν.real (Ico t 1)
          ≤ t ^ (n - 1) * (C_small * ((1 - t) ^ s / (Real.log (Real.exp 1 / (1 - t))) ^ α)) :=
            mul_le_mul_of_nonneg_left hmeas_le (pow_nonneg ht01.1 _)
        _ = (C_small * ((Real.log (Real.exp 1 / (1 - t))) ^ α)⁻¹) *
              (t ^ (n - 1) * (1 - t) ^ s) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (C_small * (2 ^ α / (Real.log ((n : ℝ) + 1)) ^ α)) *
              (t ^ (n - 1) * (1 - t) ^ s) := by gcongr
        _ = (C_small * 2 ^ α / (Real.log ((n : ℝ) + 1)) ^ α) *
              (t ^ (n - 1) * (1 - t) ^ s) := by ring
    have hint_sub : ∫ t in Ioo t₁ 1, t ^ (n - 1) * (1 - t) ^ s ≤
        ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s :=
      setIntegral_mono_set hint_full (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le s))
        (Eventually.of_forall (Ioo_subset_Ioo_left ht₁_pos.le))
    calc (n : ℝ) * ∫ t in Ioo t₁ 1, f t
        ≤ (n : ℝ) * ∫ t in Ioo t₁ 1, K * (t ^ (n - 1) * (1 - t) ^ s) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hf_int.mono_set (Ioo_subset_Ioo_left ht₁_pos.le))
              ((hint_full.mono_set (Ioo_subset_Ioo_left ht₁_pos.le)).const_mul K)
              measurableSet_Ioo hpt_r) (by positivity)
      _ = K * ((n : ℝ) * ∫ t in Ioo t₁ 1, t ^ (n - 1) * (1 - t) ^ s) := by
          rw [integral_const_mul]; ring
      _ ≤ K * ((n : ℝ) * ∫ t in Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s) := by gcongr
      _ ≤ K * (max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1)) * ((n : ℝ) + 1) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (integral_pow_mul_one_sub_rpow_le hs hn) hK_nonneg
      _ = C_small * 2 ^ α * max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1)) /
            (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
          dsimp [K]; rw [Real.rpow_neg hn1_pos.le]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [measureMoment_eq_integral_Ioo hn]
  change (n : ℝ) * ∫ t in Ioo (0 : ℝ) 1, f t ≤ _
  rw [hsplit, mul_add]; exact add_le_add hleft hright

private lemma one_sub_inv_pow_ge_exp_neg_two {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
  have hinv_le : (1 - 1 / (n : ℝ))⁻¹ ≤ Real.exp (2 / (n : ℝ)) := by
    calc (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne', hnm1_pos.ne']; ring
      _ ≤ 1 + 2 / (n : ℝ) := by
          linarith [(show 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) by
            rw [div_le_div_iff₀ hnm1_pos hn_pos]; linarith)]
      _ ≤ Real.exp (2 / (n : ℝ)) := by simpa [add_comm] using Real.add_one_le_exp (2 / (n : ℝ))
  have hpow_le : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ Real.exp 2 := by
    calc ((1 - 1 / (n : ℝ)) ^ n)⁻¹ = ((1 - 1 / (n : ℝ))⁻¹) ^ n := (inv_pow _ n).symm
      _ ≤ (Real.exp (2 / (n : ℝ))) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr hbase_pos.le) hinv_le n
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
  calc Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    _ ≤ (1 - 1 / (n : ℝ)) ^ n := inv_le_of_inv_le₀ (pow_pos hbase_pos n) hpow_le

private lemma unitIntervalRatio_le_of_floor {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ} (ht_lo : 1 / 2 ≤ t) (ht_hi : t < 1) :
    let n : ℕ := Nat.floor (1 / (1 - t))
    2 ≤ n ∧
      Complex.unitIntervalLogCarlesonRatio α s ν t ≤
        ENNReal.ofReal (Real.exp 2 * 2 ^ α *
          (measureMoment ν n * (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α))) := by
  intro n
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_hi
  have hn2 : 2 ≤ n := Nat.le_floor (by rw [le_div_iff₀ h1t_pos]; push_cast; linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have h3_le : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hlog_n_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hn_le : (n : ℝ) ≤ 1 / (1 - t) := Nat.floor_le (by positivity)
  have hlt_np1 : 1 / (1 - t) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht_ge : 1 - 1 / (n : ℝ) ≤ t := by
    have : (n : ℝ) * (1 - t) ≤ 1 := (le_div_iff₀ h1t_pos).mp hn_le
    have : 1 - t ≤ 1 / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
    linarith
  have h1t_gt : 1 / ((n : ℝ) + 1) < 1 - t := by
    have : 1 < ((n : ℝ) + 1) * (1 - t) := (div_lt_iff₀ h1t_pos).mp hlt_np1
    rw [div_lt_iff₀ hn1_pos]; linarith
  refine ⟨hn2, ?_⟩
  have hpow_ge : Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ n := one_sub_inv_pow_ge_exp_neg_two hn2
  have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_pos]; linarith
  have hmom_ge : Real.exp (-2) * ν.real (Ico t 1) ≤ measureMoment ν n := by
    have hint_pow : IntegrableOn (fun x : ℝ ↦ x ^ n) (Ico (0 : ℝ) 1) ν :=
      ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ico_subset_Icc_self
    calc Real.exp (-2) * ν.real (Ico t 1)
        ≤ (1 - 1 / (n : ℝ)) ^ n * ν.real (Ico t 1) :=
          mul_le_mul_of_nonneg_right hpow_ge ENNReal.toReal_nonneg
      _ = ∫ _x in Ico t 1, (1 - 1 / (n : ℝ)) ^ n ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ico t 1, x ^ n ∂ν :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
            (hint_pow.mono_set (Ico_subset_Ico_left (by linarith))) measurableSet_Ico
            fun _ hx ↦ pow_le_pow_left₀ hbase_nn (ht_ge.trans hx.1) n
      _ ≤ measureMoment ν n := by
          rw [measureMoment_def]; exact setIntegral_mono_set hint_pow
            (ae_restrict_of_forall_mem measurableSet_Ico fun _ hx ↦ pow_nonneg hx.1 n)
            (Eventually.of_forall (Ico_subset_Ico_left (by linarith)))
  have hmeas_le : ν.real (Ico t 1) ≤ Real.exp 2 * measureMoment ν n := by
    calc ν.real (Ico t 1) = Real.exp 2 * (Real.exp (-2) * ν.real (Ico t 1)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp 2 * measureMoment ν n := mul_le_mul_of_nonneg_left hmom_ge (Real.exp_pos 2).le
  have hden_le : ((n : ℝ) + 1) ^ (-s) ≤ (1 - t) ^ s := by
    rw [Real.rpow_neg hn1_pos.le, ← Real.inv_rpow hn1_pos.le]
    exact Real.rpow_le_rpow (by positivity) (by simpa [one_div] using h1t_gt.le) hs.le
  have hinv_den : 1 / (1 - t) ^ s ≤ ((n : ℝ) + 1) ^ s := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos h1t_pos s)]
    have h1 : ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) ^ (-s) = 1 := by
      rw [← Real.rpow_add hn1_pos, add_neg_cancel, Real.rpow_zero]
    calc 1 = ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) ^ (-s) := h1.symm
      _ ≤ ((n : ℝ) + 1) ^ s * (1 - t) ^ s :=
          mul_le_mul_of_nonneg_left hden_le (Real.rpow_pos_of_pos hn1_pos s).le
  have hlog_le : (Real.log (Real.exp 1 / (1 - t))) ^ α ≤ 2 ^ α * (Real.log ((n : ℝ) + 1)) ^ α := by
    have hexp_lt3 : Real.exp 1 < 3 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      have hb2 : |Real.exp 1 - ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)| < 1 / 4 :=
        hb.trans_lt (by simp [Nat.succ_eq_add_one]; norm_num)
      have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith [(abs_lt.mp hb2).2]
    have harg_le : Real.exp 1 / (1 - t) ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
      have : Real.exp 1 / (1 - t) < 3 * ((n : ℝ) + 1) := by
        rw [div_lt_iff₀ h1t_pos]
        have : 1 < ((n : ℝ) + 1) * (1 - t) := (div_lt_iff₀ h1t_pos).mp hlt_np1
        nlinarith
      rw [sq]; nlinarith
    have hlog1 : 0 ≤ Real.log (Real.exp 1 / (1 - t)) :=
      zero_le_one.trans (one_le_log_exp_div h1t_pos (by linarith))
    exact (Real.rpow_le_rpow hlog1
      ((Real.log_le_log (div_pos (Real.exp_pos 1) h1t_pos) harg_le).trans_eq
        (by rw [Real.log_pow]; norm_num)) hα).trans_eq (Real.mul_rpow zero_le_two hlog_n_nn)
  rw [Complex.unitIntervalLogCarlesonRatio_def,
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Ico t 1)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ν.real (Ico t 1) * ((Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s)
      ≤ (Real.exp 2 * measureMoment ν n) *
          (2 ^ α * (Real.log ((n : ℝ) + 1)) ^ α * ((n : ℝ) + 1) ^ s) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul hmeas_le (mul_le_mul hlog_le hinv_den (by positivity) (by positivity))
          (mul_nonneg
            (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_div h1t_pos (by linarith))) α)
            (by positivity)) (mul_nonneg (Real.exp_pos 2).le (measureMoment_nonneg ν n))
    _ = Real.exp 2 * 2 ^ α *
          (measureMoment ν n * (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)) := by ring

/-- For `0 ≤ α`, `0 < s`, and a finite Borel measure `ν` on `ℝ` concentrated on `[0, 1)`, `ν`
satisfies `Complex.IsUnitIntervalLogCarleson α s ν` iff
`measureMoment ν n ≤ C / ((n + 1) ^ s * (Real.log (n + 1)) ^ α)` for some `C : ℝ` and all
`1 ≤ n`. -/
theorem prop_2_1_bounded_iff_forall {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (_hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsUnitIntervalLogCarleson α s ν ↔
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        measureMoment ν n ≤ C / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
  constructor
  · rintro ⟨C, hC⟩
    set C₀ : ℝ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right C 0
    obtain ⟨M₀, hM₀⟩ := (tendsto_tail_ratio_zero (s := s) hα).bddAbove_range
    set M : ℝ := max M₀ 0
    set K_beta : ℝ := max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1))
    refine ⟨C₀ * M + C₀ * 2 ^ α * K_beta, fun n hn ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden_pos := moment_denom_pos (α := α) hs hn
    have hsqrt_lt : 1 / Real.sqrt ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr hn1_pos)]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hmaster := measureMoment_master_bound hα hs hC₀ hC₀ zero_lt_one
      (fun t ht _ ↦ (hC t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
      (fun t ht ↦ (hC t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))) hn hsqrt_lt
    have htail_le : (n : ℝ) * Real.exp (-(((n : ℝ) - 1) / Real.sqrt ((n : ℝ) + 1))) ≤
        M / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
      rw [le_div_iff₀ hden_pos]; exact (hM₀ (mem_range_self n)).trans (le_max_left M₀ 0)
    calc measureMoment ν n
        ≤ C₀ * ((n : ℝ) * Real.exp (-(((n : ℝ) - 1) / Real.sqrt ((n : ℝ) + 1)))) +
            C₀ * 2 ^ α * K_beta / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := hmaster
      _ ≤ C₀ * (M / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)) +
            C₀ * 2 ^ α * K_beta / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by gcongr
      _ = (C₀ * M + C₀ * 2 ^ α * K_beta) /
            (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by ring
  · rintro ⟨C, hC⟩
    set C₀ : ℝ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right C 0
    set B₁ : ℝ := Real.exp 2 * 2 ^ α * C₀
    set B₂ : ℝ := ν.real univ * ((Real.log (2 * Real.exp 1)) ^ α / (1 / 2 : ℝ) ^ s)
    refine ⟨max B₁ B₂, fun t ht ↦ ?_⟩
    by_cases hhalf : 1 / 2 ≤ t
    · obtain ⟨hn2, hratio⟩ := unitIntervalRatio_le_of_floor (ν := ν) hα hs hhalf ht.2
      set n : ℕ := Nat.floor (1 / (1 - t))
      have hden_pos := moment_denom_pos (α := α) hs (by omega : 1 ≤ n)
      have hmom :=
        (hC n (by omega)).trans (div_le_div_of_nonneg_right (le_max_left C 0) hden_pos.le)
      rw [le_div_iff₀ hden_pos] at hmom
      exact hratio.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hmom (by positivity)).trans (le_max_left B₁ B₂)))
    · push Not at hhalf
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have hlog1 : 0 ≤ Real.log (Real.exp 1 / (1 - t)) :=
        zero_le_one.trans (one_le_log_exp_div h1t_pos (by linarith [ht.1]))
      have hlog2 : 0 ≤ Real.log (2 * Real.exp 1) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have harg : Real.exp 1 / (1 - t) ≤ 2 * Real.exp 1 := by
        rw [div_le_iff₀ h1t_pos]; nlinarith [Real.exp_pos 1]
      have hw_le : (Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s ≤
          (Real.log (2 * Real.exp 1)) ^ α / (1 / 2 : ℝ) ^ s :=
        div_le_div₀ (Real.rpow_nonneg hlog2 α)
          (Real.rpow_le_rpow hlog1 (Real.log_le_log (div_pos (Real.exp_pos 1) h1t_pos) harg) hα)
          (Real.rpow_pos_of_pos (by norm_num) s)
          (Real.rpow_le_rpow (by norm_num) (by linarith) hs.le)
      rw [Complex.unitIntervalLogCarlesonRatio_def,
        ← ENNReal.ofReal_toReal (measure_ne_top ν (Ico t 1)),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmeas :=
        ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ (Ico t 1)))
      exact (mul_le_mul hmeas hw_le (by positivity) ENNReal.toReal_nonneg).trans
        (le_max_right B₁ B₂)

/-- For `0 ≤ α`, `0 < s`, and a finite Borel measure `ν` on `ℝ` concentrated on `[0, 1)`, `ν`
satisfies `Complex.IsUnitIntervalLogCarleson α s ν` iff
$\mu_n = O((n + 1)^{-s} (\log(n + 1))^{-\alpha})$ as $n \to \infty$. -/
theorem prop_2_1_bounded {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsUnitIntervalLogCarleson α s ν ↔
      Asymptotics.IsBigO atTop (measureMoment ν)
        (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)) := by
  rw [prop_2_1_bounded_iff_forall hα hs hsupp]; constructor
  · rintro ⟨C, hC⟩; rw [Asymptotics.isBigO_iff]; refine ⟨max C 0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos := moment_denom_pos (α := α) hs hn
    rw [Real.norm_of_nonneg (measureMoment_nonneg ν n), Real.norm_of_nonneg (by positivity),
      one_div, ← div_eq_mul_inv]
    exact (hC n hn).trans (div_le_div_of_nonneg_right (le_max_left C 0) hden_pos.le)
  · intro hO; rw [Asymptotics.isBigO_iff] at hO; rcases hO with ⟨C, hC⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let S : Finset ℕ := Finset.Icc 1 (max N 1)
    let f_val : ℕ → ℝ :=
      fun n ↦ measureMoment ν n * (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)
    set M_fin : ℝ := S.sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩ f_val
    refine ⟨max (max C 0) (max M_fin 0), fun n hn ↦ ?_⟩
    have hden_pos := moment_denom_pos (α := α) hs hn
    by_cases hnN : max N 1 ≤ n
    · have h1 := hN n ((le_max_left N 1).trans hnN)
      rw [Real.norm_of_nonneg (measureMoment_nonneg ν n), Real.norm_of_nonneg (by positivity),
        one_div, ← div_eq_mul_inv] at h1
      exact h1.trans
        (div_le_div_of_nonneg_right ((le_max_left C 0).trans (le_max_left _ _)) hden_pos.le)
    · push Not at hnN; rw [le_div_iff₀ hden_pos]
      exact ((Finset.le_sup' f_val (Finset.mem_Icc.mpr ⟨hn, hnN.le⟩)).trans
        (le_max_left M_fin 0)).trans (le_max_right _ _)

/-- For `0 ≤ α`, `0 < s`, and a finite Borel measure `ν` on `ℝ` concentrated on `[0, 1)`, `ν`
satisfies `Complex.IsVanishingUnitIntervalLogCarleson α s ν` iff
$\mu_n = o((n + 1)^{-s} (\log(n + 1))^{-\alpha})$ as $n \to \infty$. -/
theorem prop_2_1_vanishing {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    Complex.IsVanishingUnitIntervalLogCarleson α s ν ↔
      Asymptotics.IsLittleO atTop (measureMoment ν)
        (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α)) := by
  constructor
  · intro hvan
    have hbdd : Complex.IsUnitIntervalLogCarleson α s ν := by
      rw [← Complex.isLogCarlesonMeasure_diskRadialEmbedMeasure_iff hα hs hsupp]
      exact ((Complex.isVanishingLogCarlesonMeasure_diskRadialEmbedMeasure_iff hα hs hsupp).mpr
        hvan).isLogCarlesonMeasure
    rcases hbdd with ⟨C_raw, hC_raw⟩
    set C_glob : ℝ := max C_raw 1
    have hC_glob : 0 < C_glob := zero_lt_one.trans_le (le_max_right C_raw 1)
    set K_beta : ℝ := max (2 ^ s / (s + 1)) (3 ^ (s + 1) * Real.Gamma (s + 1))
    have hK_beta : 0 < K_beta := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    set C_small : ℝ := ε / (2 * (2 ^ α * K_beta))
    have hC_small : 0 < C_small := by positivity
    have hvan_ev := (Complex.isVanishingUnitIntervalLogCarleson_iff.mp hvan).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hC_small))
    rcases Metric.mem_nhdsWithin_iff.mp hvan_ev with ⟨r₀, hr₀_pos, hr₀_sub⟩
    set δ₀ : ℝ := min r₀ 1
    have hδ₀_pos : 0 < δ₀ := lt_min hr₀_pos zero_lt_one
    have htail_ev := (tendsto_tail_ratio_zero (s := s) hα).eventually
      (Iio_mem_nhds (div_pos (half_pos hε) hC_glob))
    have hsqrt_ev : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt ((n : ℝ) + 1) < δ₀ :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))).eventually
        (Iio_mem_nhds hδ₀_pos)
    filter_upwards [eventually_ge_atTop 1, htail_ev, hsqrt_ev] with n hn htail hsq
    have hden_pos := moment_denom_pos (α := α) hs hn
    have hsmall_fn : ∀ t ∈ Ico (0 : ℝ) 1, 1 - δ₀ < t →
        Complex.unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C_small := by
      intro t ht ht_gt; refine (hr₀_sub ⟨?_, ht.2⟩).le
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      exact lt_of_lt_of_le (by linarith) (min_le_left r₀ 1)
    have hmaster := measureMoment_master_bound hα hs hC_small.le hC_glob.le hδ₀_pos
      hsmall_fn (fun t ht ↦ (hC_raw t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left C_raw 1)))
      hn hsq
    have hterm1 : C_glob * ((n : ℝ) * Real.exp (-(((n : ℝ) - 1) / Real.sqrt ((n : ℝ) + 1)))) ≤
        (ε / 2) / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
      rw [le_div_iff₀ hden_pos]; have h1 := (mul_lt_mul_of_pos_left htail hC_glob).le
      rwa [mul_div_cancel₀ _ hC_glob.ne', ← mul_assoc] at h1
    have hterm2 : C_small * 2 ^ α * K_beta /
        (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) =
        (ε / 2) / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by
      congr 1; dsimp [C_small]
      have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
      field_simp [h2a, hK_beta.ne']
    dsimp [K_beta] at hterm2
    have hhalf :
        ε / 2 / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) +
          ε / 2 / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) =
        ε / (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α) := by ring
    rw [Real.norm_of_nonneg (measureMoment_nonneg ν n), Real.norm_of_nonneg (by positivity),
      one_div, ← div_eq_mul_inv]; linarith
  · intro ho
    rw [Complex.isVanishingUnitIntervalLogCarleson_iff, ENNReal.tendsto_nhds_zero]; intro ε hε
    obtain ⟨r, _, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr0
    set c_const : ℝ := Real.exp 2 * 2 ^ α
    have hc_pos : 0 < c_const := by positivity
    rw [Asymptotics.isLittleO_iff] at ho
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ho (div_pos (half_pos hr_pos) hc_pos))
    set N₀ : ℕ := max N 2
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) + 1 := Nat.cast_add_one_pos N₀
    set δ : ℝ := min (1 / 2) (1 / ((N₀ : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [Ioo_mem_nhdsLT (a := (1 : ℝ) - δ) (b := 1) (by linarith)] with t ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_lt_δ : 1 - t < δ := by linarith [ht.1]
    have ht_half : 1 / 2 ≤ t := by
      have : 1 - t < 1 / 2 := h1t_lt_δ.trans_le (min_le_left _ _); linarith
    obtain ⟨hn2, hratio⟩ := unitIntervalRatio_le_of_floor (ν := ν) hα hs ht_half ht.2
    set n : ℕ := Nat.floor (1 / (1 - t))
    have hn_ge_N₀ : N₀ ≤ n := Nat.le_floor <| by
      have h1t_lt : 1 - t < 1 / ((N₀ : ℝ) + 1) := h1t_lt_δ.trans_le (min_le_right _ _)
      rw [le_div_iff₀ h1t_pos]
      have : ((N₀ : ℝ) + 1) * (1 - t) < 1 := by rw [← lt_div_iff₀' hN₀_pos]; exact h1t_lt
      linarith
    have hden_pos := moment_denom_pos (α := α) hs (by omega : 1 ≤ n)
    have hmom := hN n ((le_max_left N 2).trans hn_ge_N₀)
    rw [Real.norm_of_nonneg (measureMoment_nonneg ν n), Real.norm_of_nonneg (by positivity),
      one_div, ← div_eq_mul_inv, le_div_iff₀ hden_pos] at hmom
    refine hratio.trans ((ENNReal.ofReal_le_ofReal ?_).trans hr_lt.le)
    calc c_const * (measureMoment ν n * (((n : ℝ) + 1) ^ s * (Real.log ((n : ℝ) + 1)) ^ α))
        ≤ c_const * (r / 2 / c_const) := mul_le_mul_of_nonneg_left hmom hc_pos.le
      _ = r / 2 := by field_simp [hc_pos.ne']
      _ ≤ r := by linarith

end Proposition21

/-! ### Section 2.2: Disc Counterexample (Remark 2) -/

section Remark2

private lemma circleAverage_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    Real.circleAverage (fun w : ℂ ↦ w ^ n) 0 r = 0 := by
  rw [Real.circleAverage_def]
  suffices h : ∫ θ in (0 : ℝ)..(2 * Real.pi), (circleMap 0 r θ) ^ n = 0 by rw [h, smul_zero]
  let c : ℂ := (n : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  have hcongr : ∀ θ : ℝ, (circleMap 0 r θ) ^ n = (r : ℂ) ^ n * Complex.exp (c * (θ : ℂ)) :=
    fun θ ↦ by dsimp [c]; rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
  simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (c * (θ : ℂ))) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
  have hcont : ContinuousOn (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) (uIcc 0 (2 * Real.pi)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show c * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
      dsimp [c]; push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I, sub_self, mul_zero]

/-- For `0 < α` and `1 < s`, the weighted disc area measure
`dν_s(w) = (1 - |w|^2)^{s - 2} dA(w)` is a finite Borel measure on `ℂ` that fails to be an
$(\alpha, s)$-logarithmic Carleson measure, yet all its positive holomorphic moments
$\int_{\mathbb{D}} w^n \, d\nu_s(w)$ ($n \ge 1$) vanish. -/
theorem remark_2_counterexample {α s : ℝ} (hα : 0 < α) (hs : 1 < s) :
    let ν_s := Complex.weightedDiskAreaMeasure (s - 2)
    IsFiniteMeasure ν_s ∧
      ¬ Complex.IsLogCarlesonMeasure α s ν_s ∧
      ∀ n : ℕ, 1 ≤ n → ∫ w in ball (0 : ℂ) 1, w ^ n ∂ν_s = 0 := by
  intro ν_s
  let hfact : Fact (-1 < s - 2) := ⟨by linarith⟩
  refine ⟨inferInstance, Complex.not_isLogCarlesonMeasure_weightedDiskAreaMeasure hα hs, ?_⟩
  intro n hn
  have hset_eq : ∫ w in ball (0 : ℂ) 1, w ^ n ∂ν_s = ∫ w, w ^ n ∂ν_s := by
    conv_rhs => rw [← setIntegral_univ]
    exact setIntegral_congr_set (f := fun w : ℂ ↦ w ^ n) (by
      filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure (s - 2)] with w hw
      exact ⟨fun _ ↦ mem_univ w, fun _ ↦ hw⟩)
  have hint : Integrable (fun w : ℂ ↦ w ^ n) ν_s :=
    Integrable.of_bound (continuous_pow n).aestronglyMeasurable 1
      ((Complex.ae_norm_lt_one_weightedDiskAreaMeasure (s - 2)).mono fun w hw ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw.le)
  rw [hset_eq, Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
  rw [circleAverage_pow_eq_zero hn r, smul_zero]

end Remark2

end Papers.arxiv_2305_02717
