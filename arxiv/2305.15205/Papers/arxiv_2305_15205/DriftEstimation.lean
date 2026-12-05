module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliya Mishura, Anton Yurchenko-Tytarenko,
   "Parameter estimation in rough Bessel model", arXiv:2305.15205,
   https://arxiv.org/abs/2305.15205v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15205.RoughBesselContinuity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Continuous-Time Drift Parameter Estimation for Rough Bessel Processes

This module formalizes Section 4 of `arXiv:2305.15205v1`:

1. **Continuous-time drift estimator**: defines
   `driftEstimator f T = f T / ∫ t in (0 : ℝ)..T, (f t)⁻¹` (`\widehat{a}(T)` in
   `\label{eq: estimator of a 1}`).
2. **Asymptotic lower growth of `∫_0^T (X^H(t))⁻¹ dt`** (`\label{lemma: growth of 1 over X}`,
   Lemma 4.3): proves via Cauchy–Schwarz `(∫_0^T X^H) (∫_0^T (X^H)⁻¹) ≥ T^2`, the integrated
   rough Bessel equation, Theorem 4.2 (`T^{H + δ}` envelope of `B^H`), and Corollary 2.1
   (eventual constancy of `R^H`) that almost surely
   `liminf_{T → ∞} (√T)⁻¹ ∫_0^T (X^H(t))⁻¹ dt > 0`.
3. **Strong consistency of `\widehat{a}(T)`** (Theorem 4.4): proves that for `0 < H < 1/2`,
   `x₀ > 0`, `a > 0`, and `σ ≥ 0`, almost surely `\widehat{a}(T) → a` as `T → ∞`, without prior
   knowledge of `H` or `σ`.
4. **Joint non-vacuity witness**: constructs an explicit canonical fractional Brownian motion
   (`H = 3/10`) and positive parameter tuple `(x₀ = 1, a = 2, σ = 1, T = 1)` jointly satisfying
   the continuity, Dini uniform approximation, long-time positivity, and drift-consistency
   theorems.

## Main declarations

* `Papers.arxiv_2305_15205.driftEstimator`,
  `Papers.arxiv_2305_15205.driftEstimator_def`:
  continuous-time drift estimator `\widehat{a}(T)`.
* `Papers.arxiv_2305_15205.ae_eventually_sqrt_le_integral_inv_roughBessel`,
  `Papers.arxiv_2305_15205.ae_liminf_inv_sqrt_mul_integral_inv_roughBessel_pos`:
  asymptotic `√T` lower bound and positive `liminf` for `∫_0^T (X^H(t))⁻¹ dt` (Lemma 4.3).
* `Papers.arxiv_2305_15205.ae_tendsto_driftEstimator`:
  strong consistency `\widehat{a}(T) → a` almost surely as `T → ∞` (Theorem 4.4).
* `Papers.arxiv_2305_15205.exists_roughBessel_joint_witness`:
  canonical fractional Brownian motion non-vacuity witness jointly satisfying all hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2305.15205v1`):
  * `\label{eq: estimator of a 1}`: `driftEstimator`, `driftEstimator_def`.
  * `\label{lemma: growth of 1 over X}`, `\label{eq: asymptotics 1}`:
    `ae_eventually_sqrt_le_integral_inv_roughBessel`,
    `ae_liminf_inv_sqrt_mul_integral_inv_roughBessel_pos`.
  * Theorem 4.4 (`\widehat{a}(T) → a` a.s.): `ae_tendsto_driftEstimator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_15205

/-- Continuous-time drift estimator `\widehat{a}(T) = X^H(T) / ∫_0^T (X^H(t))⁻¹ dt`
on `[0, T]`. -/
@[expose] def driftEstimator (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  f T / ∫ t in (0 : ℝ)..T, (f t)⁻¹

/-- Definitional unfolding of `driftEstimator`. -/
theorem driftEstimator_def (f : ℝ → ℝ) (T : ℝ) :
    driftEstimator f T = f T / ∫ t in (0 : ℝ)..T, (f t)⁻¹ := rfl

private lemma tendsto_sqrt_atTop' : Tendsto Real.sqrt atTop atTop := by
  simpa only [← Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)

private lemma sq_le_integral_mul_integral_inv {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_pos : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), 0 < f t)
    (hf_int : IntervalIntegrable f volume 0 T)
    (hf_inv_int : IntervalIntegrable (fun t ↦ (f t)⁻¹) volume 0 T) :
    T ^ 2 ≤ (∫ t in (0 : ℝ)..T, f t) * (∫ t in (0 : ℝ)..T, (f t)⁻¹) := by
  set J : ℝ := ∫ t in (0 : ℝ)..T, f t
  set I : ℝ := ∫ t in (0 : ℝ)..T, (f t)⁻¹
  have hJ_int : IntegrableOn f (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hf_int
  have hI_int : IntegrableOn (fun t ↦ (f t)⁻¹) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hf_inv_int
  have hvol_pos : 0 < volume.restrict (Ioc 0 T) (Ioc 0 T) := by
    rw [Measure.restrict_apply_self, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr hT
  have hsupp_f : volume.restrict (Ioc 0 T) (Ioc 0 T) ≤
      volume.restrict (Ioc 0 T) (Function.support f) := by
    refine measure_mono_ae ?_
    filter_upwards [hf_pos] with t ht _
    exact ht.ne'
  have hsupp_inv : volume.restrict (Ioc 0 T) (Ioc 0 T) ≤
      volume.restrict (Ioc 0 T) (Function.support fun t ↦ (f t)⁻¹) := by
    refine measure_mono_ae ?_
    filter_upwards [hf_pos] with t ht _
    exact (inv_pos.mpr ht).ne'
  have hJ_pos : 0 < J := by
    dsimp only [J]
    rw [intervalIntegral.integral_of_le hT.le]
    exact (integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hJ_int).mpr
      (hvol_pos.trans_le hsupp_f)
  have hI_pos : 0 < I := by
    dsimp only [I]
    rw [intervalIntegral.integral_of_le hT.le]
    exact (integral_pos_iff_support_of_nonneg_ae
      (hf_pos.mono fun _ h ↦ (inv_pos.mpr h).le) hI_int).mpr (hvol_pos.trans_le hsupp_inv)
  set alpha : ℝ := Real.sqrt (I / J)
  have halpha_pos : 0 < alpha := Real.sqrt_pos.mpr (div_pos hI_pos hJ_pos)
  have halpha_sq : alpha ^ 2 = I / J := Real.sq_sqrt (div_nonneg hI_pos.le hJ_pos.le)
  have hae_amgm : (fun _ : ℝ ↦ 2 * alpha) ≤ᵐ[volume.restrict (Icc 0 T)]
      fun t : ℝ ↦ alpha ^ 2 * f t + (f t)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hf_pos] with t ht
    have hsq : 0 ≤ (alpha * f t - 1) ^ 2 := sq_nonneg _
    have hmul : 2 * alpha * f t ≤ (alpha ^ 2 * f t + (f t)⁻¹) * f t := by
      calc 2 * alpha * f t ≤ alpha ^ 2 * f t ^ 2 + 1 := by linarith
        _ = (alpha ^ 2 * f t + (f t)⁻¹) * f t := by field_simp [ht.ne']
    exact le_of_mul_le_mul_right hmul ht
  have hint_mono := intervalIntegral.integral_mono_ae_restrict hT.le
    (intervalIntegrable_const (c := 2 * alpha))
    ((hf_int.const_mul (alpha ^ 2)).add hf_inv_int) hae_amgm
  have hlhs : (∫ _ in (0 : ℝ)..T, 2 * alpha) = 2 * alpha * T := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hrhs : (∫ t in (0 : ℝ)..T, (alpha ^ 2 * f t + (f t)⁻¹)) = alpha ^ 2 * J + I := by
    rw [intervalIntegral.integral_add (hf_int.const_mul (alpha ^ 2)) hf_inv_int,
      intervalIntegral.integral_const_mul]
  rw [hlhs, hrhs, halpha_sq, div_mul_cancel₀ _ hJ_pos.ne'] at hint_mono
  have h1 : alpha * T ≤ I := by linarith
  have h2 : (alpha * T) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, halpha_sq] at h2
  have h3 : I * T ^ 2 ≤ I ^ 2 * J := by
    calc I * T ^ 2 = (I / J * T ^ 2) * J := by field_simp [hJ_pos.ne']
      _ ≤ I ^ 2 * J := mul_le_mul_of_nonneg_right h2 hJ_pos.le
  have h4 : I * T ^ 2 ≤ I * (J * I) := by linarith [show I ^ 2 * J = I * (J * I) by ring]
  exact le_of_mul_le_mul_left h4 hI_pos

private lemma continuousOn_roughBesselRemainder_Ici {Ω : Type*} {x0 a sigma : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hL_cont : ContinuousOn (fun t : ℝ ↦ roughBesselLocalTime x0 a sigma B t ω) (Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ roughBesselRemainder x0 a sigma B t ω) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have hint : IntervalIntegrable (fun s ↦ (roughBessel x0 a sigma B s ω)⁻¹) volume 0 (t + 1) := by
    simpa only [one_div] using intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 ht1
  have hprim : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (roughBessel x0 a sigma B s ω)⁻¹)
      (Icc 0 (t + 1)) := by
    rw [← uIcc_of_le ht1]
    exact intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le ht1]; exact ⟨le_rfl, ht1⟩)
  have hsub : ContinuousOn (fun r ↦ roughBesselRemainder x0 a sigma B r ω) (Icc 0 (t + 1)) :=
    ((hL_cont.mono Icc_subset_Ici_self).sub hprim).congr fun r _ ↦
      roughBesselRemainder_def x0 a sigma B r ω
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    refine mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun s hs ↦ ?_⟩
    exact ⟨hs.2, hs.1.le⟩
  exact (hsub.continuousWithinAt ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma bounded_of_continuousOn_Ici_of_eventually_const {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Ici 0)) {tauR : ℝ} (htauR : 0 < tauR)
    (hR_const : ∀ t₁ t₂ : ℝ, tauR ≤ t₁ → t₁ < t₂ → R t₁ = R t₂) :
    ∃ MR > 0, ∀ t : ℝ, 0 ≤ t → |R t| ≤ MR := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hR_cont.mono Icc_subset_Ici_self)
  refine ⟨max M0 1, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t tauR with hle | hgt
  · exact (hM0 t ⟨ht, hle⟩).trans (le_max_left _ _)
  · rw [← hR_const tauR t le_rfl hgt]
    exact (hM0 tauR ⟨htauR.le, le_rfl⟩).trans (le_max_left _ _)

private lemma eventual_sqrt_le_integral_inv_roughBessel {Ω : Type*}
    {H x0 a sigma delta xi tau_d tauR : ℝ}
    (hH₀ : 0 < H) (hH_half : H < 1 / 2) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    (hdelta : delta = (1 / 2 - H) / 2) (htau_d : 0 < tau_d) (htauR : 0 < tauR)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hX_cont : ContinuousOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω) (Ici 0))
    (hL_cont : ContinuousOn (fun t : ℝ ↦ roughBesselLocalTime x0 a sigma B t ω) (Ici 0))
    (hB_env : ∀ T : ℝ, tau_d < T → ∀ s ∈ Icc 0 T, |B s.toNNReal ω| ≤ xi * T ^ (H + delta))
    (hR_const : ∀ t₁ t₂ : ℝ, tauR ≤ t₁ → t₁ < t₂ →
      roughBesselRemainder x0 a sigma B t₁ ω = roughBesselRemainder x0 a sigma B t₂ ω) :
    ∃ c > 0, ∃ tau > 0, ∀ T : ℝ, tau ≤ T →
      c * Real.sqrt T ≤ ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹ := by
  by_contra hnot
  push Not at hnot
  let X : ℝ → ℝ := fun t ↦ roughBessel x0 a sigma B t ω
  let R : ℝ → ℝ := fun t ↦ roughBesselRemainder x0 a sigma B t ω
  have hR_cont : ContinuousOn R (Ici 0) :=
    continuousOn_roughBesselRemainder_Ici hx0 ha hsigma hB hB0 hL_cont
  obtain ⟨MR, hMR_pos, hMR⟩ :=
    bounded_of_continuousOn_Ici_of_eventually_const hR_cont htauR hR_const
  let T_min : ℝ := max (max (tau_d + 1) tauR) 1
  have hT_min_pos : 0 < T_min := by positivity
  choose T hT_ge hT_lt using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity) (max T_min ((n : ℝ) + 1)) (by positivity)
  have hT_ge1 : ∀ n : ℕ, 1 ≤ T n := fun n ↦
    (le_max_right _ _).trans ((le_max_left _ _).trans (hT_ge n))
  have hT_pos : ∀ n : ℕ, 0 < T n := fun n ↦ zero_lt_one.trans_le (hT_ge1 n)
  have hT_gt_taud : ∀ n : ℕ, tau_d < T n := fun n ↦ by
    have h1 : tau_d + 1 ≤ T n :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (hT_ge n))
    linarith
  have hT_atTop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right T_min ((n : ℝ) + 1)).trans (hT_ge n))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let I : ℕ → ℝ := fun n ↦ ∫ t in (0 : ℝ)..(T n), (X t)⁻¹
  let J : ℕ → ℝ := fun n ↦ ∫ t in (0 : ℝ)..(T n), X t
  have hI_nn : ∀ n : ℕ, 0 ≤ I n := fun n ↦
    intervalIntegral.integral_nonneg (hT_pos n).le fun t ht ↦
      inv_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 ht.1)
  have hI_div_lim : Tendsto (fun n : ℕ ↦ I n / Real.sqrt (T n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (hI_nn n) (Real.sqrt_nonneg _)) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsq_pos : 0 < Real.sqrt (T n) := Real.sqrt_pos.mpr (hT_pos n)
    exact (div_le_iff₀ hsq_pos).mpr (hT_lt n).le
  have hCS : ∀ n : ℕ, T n ^ 2 ≤ J n * I n := fun n ↦ by
    refine sq_le_integral_mul_integral_inv (hT_pos n)
      (ae_roughBessel_pos hx0 ha hsigma hB hB0 (hT_pos n).le)
      ((hX_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (hT_pos n).le) ?_
    simpa only [one_div] using intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 (hT_pos n).le
  have hI_pos : ∀ n : ℕ, 0 < I n := fun n ↦ by
    by_contra hle; push Not at hle
    have h0 : I n = 0 := le_antisymm hle (hI_nn n)
    have h1 := hCS n; rw [h0, mul_zero] at h1
    nlinarith [sq_pos_of_pos (hT_pos n)]
  have hJ_atTop : Tendsto (fun n : ℕ ↦ J n / (T n * Real.sqrt (T n))) atTop atTop := by
    have hlow : ∀ n : ℕ, (I n / Real.sqrt (T n))⁻¹ ≤
        J n / (T n * Real.sqrt (T n)) := fun n ↦ by
      have hTp := hT_pos n
      have hsq_p : 0 < Real.sqrt (T n) := Real.sqrt_pos.mpr hTp
      have hIp := hI_pos n
      have hdiv_p : 0 < I n / Real.sqrt (T n) := div_pos hIp hsq_p
      rw [inv_eq_one_div, div_le_div_iff₀ hdiv_p (mul_pos hTp hsq_p), one_mul]
      refine le_of_mul_le_mul_right ?_ hsq_p
      have h1 : (T n * Real.sqrt (T n)) * Real.sqrt (T n) = T n ^ 2 := by
        calc (T n * Real.sqrt (T n)) * Real.sqrt (T n)
            = T n * (Real.sqrt (T n) ^ 2) := by ring
          _ = T n * T n := by rw [Real.sq_sqrt hTp.le]
          _ = T n ^ 2 := (sq _).symm
      have h2 : J n * (I n / Real.sqrt (T n)) * Real.sqrt (T n) = J n * I n := by
        field_simp [hsq_p.ne']
      calc (T n * Real.sqrt (T n)) * Real.sqrt (T n)
          = T n ^ 2 := h1
        _ ≤ J n * I n := hCS n
        _ = J n * (I n / Real.sqrt (T n)) * Real.sqrt (T n) := h2.symm
    refine tendsto_atTop_mono hlow ?_
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hI_div_lim (Eventually.of_forall fun n ↦ div_pos (hI_pos n) (Real.sqrt_pos.mpr (hT_pos n))))
  have hJ_split : ∀ n : ℕ, J n = x0 * T n +
      a * (∫ t in (0 : ℝ)..(T n), ∫ s in (0 : ℝ)..t, (X s)⁻¹) +
      sigma * (∫ t in (0 : ℝ)..(T n), B t.toNNReal ω) +
      a * (∫ t in (0 : ℝ)..(T n), R t) := fun n ↦ by
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ x0) volume 0 (T n) := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ a * ∫ s in (0 : ℝ)..t, (X s)⁻¹)
        volume 0 (T n) := by
      have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (X s)⁻¹) (Icc 0 (T n)) := by
        have hi : IntervalIntegrable (fun s ↦ (X s)⁻¹) volume 0 (T n) := by
          simpa only [one_div] using
            intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 (hT_pos n).le
        rw [← uIcc_of_le (hT_pos n).le]
        exact intervalIntegral.continuousOn_primitive_interval' hi
          (by rw [uIcc_of_le (hT_pos n).le]; exact ⟨le_rfl, (hT_pos n).le⟩)
      exact (continuousOn_const.mul hprim).intervalIntegrable_of_Icc (hT_pos n).le
    have hint3 : IntervalIntegrable (fun t : ℝ ↦ sigma * B t.toNNReal ω) volume 0 (T n) :=
      (continuous_const.mul hB).intervalIntegrable 0 (T n)
    have hint4 : IntervalIntegrable (fun t : ℝ ↦ a * R t) volume 0 (T n) :=
      ((continuousOn_const.mul hR_cont).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        (hT_pos n).le
    have hcongr : EqOn X (fun t : ℝ ↦ x0 + a * (∫ s in (0 : ℝ)..t, (X s)⁻¹) +
        sigma * B t.toNNReal ω + a * R t) (uIcc 0 (T n)) := fun t _ ↦
      roughBessel_eq_integral_add_remainder x0 ha.ne' sigma B t ω
    dsimp only [J]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add ((hint1.add hint2).add hint3) hint4,
      intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hlim1 : Tendsto (fun n : ℕ ↦ (x0 * T n) / (T n * Real.sqrt (T n))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (x0 * T n) / (T n * Real.sqrt (T n))) =
        fun n ↦ x0 / Real.sqrt (T n) := by
      ext n; field_simp [(hT_pos n).ne']
    rw [heq]; exact (tendsto_const_nhds (x := x0)).div_atTop (tendsto_sqrt_atTop'.comp hT_atTop)
  have hlim2 : Tendsto (fun n : ℕ ↦
      (a * ∫ t in (0 : ℝ)..(T n), ∫ s in (0 : ℝ)..t, (X s)⁻¹) / (T n * Real.sqrt (T n)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (mul_nonneg ha.le
      (intervalIntegral.integral_nonneg (hT_pos n).le fun t ht ↦
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          inv_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1)))
      (mul_nonneg (hT_pos n).le (Real.sqrt_nonneg _))) (fun n ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := a)).mul hI_div_lim)
    have hTp := hT_pos n
    have hinner : (∫ t in (0 : ℝ)..(T n), ∫ s in (0 : ℝ)..t, (X s)⁻¹) ≤ T n * I n := by
      have hmono : (∫ t in (0 : ℝ)..(T n), ∫ s in (0 : ℝ)..t, (X s)⁻¹) ≤
          ∫ _ in (0 : ℝ)..(T n), I n := by
        have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (X s)⁻¹) (Icc 0 (T n)) := by
          have hi : IntervalIntegrable (fun s ↦ (X s)⁻¹) volume 0 (T n) := by
            simpa only [one_div] using
              intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 hTp.le
          rw [← uIcc_of_le hTp.le]
          exact intervalIntegral.continuousOn_primitive_interval' hi
            (by rw [uIcc_of_le hTp.le]; exact ⟨le_rfl, hTp.le⟩)
        refine intervalIntegral.integral_mono_on hTp.le (hprim.intervalIntegrable_of_Icc hTp.le)
          intervalIntegrable_const fun t ht ↦ ?_
        have hi : IntervalIntegrable (fun s ↦ (X s)⁻¹) volume 0 (T n) := by
          simpa only [one_div] using intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 hTp.le
        have ht_u : t ∈ uIcc 0 (T n) := by rwa [uIcc_of_le hTp.le]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (uIcc_subset_uIcc_left ht_u)) (hi.mono_set (uIcc_subset_uIcc_right ht_u))
        have htail : 0 ≤ ∫ s in t..(T n), (X s)⁻¹ :=
          intervalIntegral.integral_nonneg ht.2 fun s hs ↦
            inv_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 (ht.1.trans hs.1))
        dsimp only [I]; linarith
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc (a * ∫ t in (0 : ℝ)..(T n), ∫ s in (0 : ℝ)..t, (X s)⁻¹) / (T n * Real.sqrt (T n))
        ≤ (a * (T n * I n)) / (T n * Real.sqrt (T n)) := by gcongr
      _ = a * (I n / Real.sqrt (T n)) := by field_simp [hTp.ne']
  have hlim3 : Tendsto (fun n : ℕ ↦
      (sigma * ∫ t in (0 : ℝ)..(T n), B t.toNNReal ω) / (T n * Real.sqrt (T n)))
      atTop (𝓝 0) := by
    have hlim3_rhs : Tendsto (fun n : ℕ ↦ sigma * xi * T n ^ (H + delta - 1 / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := sigma * xi)).mul
        ((tendsto_rpow_neg_atTop (show 0 < -(H + delta - 1 / 2) by linarith)).comp hT_atTop)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim3_rhs)
    have hTp := hT_pos n
    have hB_int : |∫ t in (0 : ℝ)..(T n), B t.toNNReal ω| ≤ (xi * T n ^ (H + delta)) * T n := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := xi * T n ^ (H + delta)) (a := 0) (b := T n) (f := fun t ↦ B t.toNNReal ω)
        fun t ht ↦ by
          rw [uIoc_of_le hTp.le] at ht
          rw [Real.norm_eq_abs]
          exact hB_env (T n) (hT_gt_taud n) t ⟨ht.1.le, ht.2⟩
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hTp.le] at h1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hsigma,
      abs_of_pos (mul_pos hTp (Real.sqrt_pos.mpr hTp))]
    have hpow : (T n ^ (H + delta) * T n) / (T n * Real.sqrt (T n)) =
        T n ^ (H + delta - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hTp]
      field_simp [hTp.ne', (Real.rpow_pos_of_pos hTp (1 / 2 : ℝ)).ne']
    calc sigma * |∫ t in (0 : ℝ)..(T n), B t.toNNReal ω| / (T n * Real.sqrt (T n))
        ≤ (sigma * ((xi * T n ^ (H + delta)) * T n)) / (T n * Real.sqrt (T n)) := by gcongr
      _ = sigma * xi * ((T n ^ (H + delta) * T n) / (T n * Real.sqrt (T n))) := by ring
      _ = sigma * xi * T n ^ (H + delta - 1 / 2) := by rw [hpow]
  have hlim4 : Tendsto (fun n : ℕ ↦
      (a * ∫ t in (0 : ℝ)..(T n), R t) / (T n * Real.sqrt (T n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := a * MR)).div_atTop (tendsto_sqrt_atTop'.comp hT_atTop)))
    have hTp := hT_pos n
    have hR_int : |∫ t in (0 : ℝ)..(T n), R t| ≤ MR * T n := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := MR) (a := 0) (b := T n) (f := R) fun t ht ↦ by
          rw [uIoc_of_le hTp.le] at ht
          rw [Real.norm_eq_abs]; exact hMR t ht.1.le
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hTp.le] at h1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ha,
      abs_of_pos (mul_pos hTp (Real.sqrt_pos.mpr hTp))]
    calc a * |∫ t in (0 : ℝ)..(T n), R t| / (T n * Real.sqrt (T n))
        ≤ (a * (MR * T n)) / (T n * Real.sqrt (T n)) := by gcongr
      _ = (a * MR) / Real.sqrt (T n) := by field_simp [hTp.ne']
  have hJ_zero : Tendsto (fun n : ℕ ↦ J n / (T n * Real.sqrt (T n))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ J n / (T n * Real.sqrt (T n))) =
        fun n ↦ (x0 * T n) / (T n * Real.sqrt (T n)) +
          (a * ∫ t in (0 : ℝ)..(T n), ∫ s in (0 : ℝ)..t, (X s)⁻¹) / (T n * Real.sqrt (T n)) +
          (sigma * ∫ t in (0 : ℝ)..(T n), B t.toNNReal ω) / (T n * Real.sqrt (T n)) +
          (a * ∫ t in (0 : ℝ)..(T n), R t) / (T n * Real.sqrt (T n)) := by
      ext n; rw [hJ_split n]; ring
    rw [heq]; simpa using ((hlim1.add hlim2).add hlim3).add hlim4
  exact not_tendsto_atTop_of_tendsto_nhds hJ_zero hJ_atTop

/-- **Asymptotic `√T` lower bound for `∫_0^T (X^H(t))⁻¹ dt`**: for `0 < H < 1/2`, `x₀ > 0`, `a > 0`,
and `σ ≥ 0`, almost surely there exist `c > 0` and `τ > 0` such that `c √T ≤ ∫_0^T (X^H(t))⁻¹ dt`
for all `T ≥ τ`. -/
theorem ae_eventually_sqrt_le_integral_inv_roughBessel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P, ∃ c > 0, ∃ tau > 0, ∀ T : ℝ, tau ≤ T →
      c * Real.sqrt T ≤ ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹ := by
  let delta : ℝ := (1 / 2 - H) / 2
  have hdelta : 0 < delta := by dsimp only [delta]; linarith
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
    ae_continuousOn_roughBessel hB hH₀ hx0 ha hsigma,
    ae_continuousOn_roughBesselLocalTime hB hH₀ hx0 ha hsigma,
    ae_eventually_sup_abs_le_rpow hB hH₀ hdelta,
    ae_eventually_roughBesselRemainder_const hB hH₀ hH_half hx0 ha hsigma]
    with ω hB_cont hB0 hX_cont hL_cont ⟨tau_d, htau_d, xi, _, hB_env⟩ ⟨tauR, htauR, hR_const⟩
  exact eventual_sqrt_le_integral_inv_roughBessel hH₀ hH_half hx0 ha hsigma rfl htau_d htauR
    (hB_cont.comp continuous_real_toNNReal) hB0 hX_cont hL_cont hB_env
    fun t₁ t₂ ht₁ ht₁₂ ↦ (hR_const t₁ t₂ ht₁ ht₁₂).1

private lemma eventual_integral_inv_roughBessel_le_sqrt {Ω : Type*}
    {H x0 a sigma delta xi tau_d : ℝ}
    (hH₀ : 0 < H) (hH_half : H < 1 / 2) (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma)
    (hdelta : delta = (1 / 2 - H) / 2) (hxi : 0 < xi)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (hB0 : B 0 ω = 0)
    (hX_cont : ContinuousOn (fun t : ℝ ↦ roughBessel x0 a sigma B t ω) (Ici 0))
    (hB_env : ∀ T : ℝ, tau_d < T → ∀ s ∈ Icc 0 T, |B s.toNNReal ω| ≤ xi * T ^ (H + delta)) :
    ∃ C > 0, ∀ T : ℝ, max (tau_d + 1) 1 ≤ T →
      (∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹) ≤ C * Real.sqrt T := by
  let B_coeff : ℝ := 2 * sigma * xi / a + 1
  have hB_coeff_pos : 0 < B_coeff := by dsimp only [B_coeff]; positivity
  refine ⟨Real.sqrt (B_coeff ^ 2 + 4 / a) + 1, by positivity, fun T hT ↦ ?_⟩
  have hT_ge1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hT_gt_taud : tau_d < T := by linarith [le_max_left (tau_d + 1) 1]
  let Y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (roughBessel x0 a sigma B s ω)⁻¹
  have hi_T : IntervalIntegrable (fun s ↦ (roughBessel x0 a sigma B s ω)⁻¹) volume 0 T := by
    simpa only [one_div] using intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 hT_pos.le
  have hY_cont : ContinuousOn Y (Icc 0 T) := by
    rw [← uIcc_of_le hT_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi_T
      (by rw [uIcc_of_le hT_pos.le]; exact ⟨le_rfl, hT_pos.le⟩)
  have hY0 : Y 0 = 0 := intervalIntegral.integral_same
  let B0 : ℝ := (2 * sigma * xi / a) * T ^ (H + delta) + 1
  have hB0_pos : 0 < B0 := by dsimp only [B0]; positivity
  have hB0_le : B0 ≤ B_coeff * Real.sqrt T := by
    have hpow1 : T ^ (H + delta) ≤ Real.sqrt T := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by rw [hdelta]; linarith)
    have h1_le : 1 ≤ Real.sqrt T := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT_ge1
    dsimp only [B0, B_coeff]
    nlinarith [show 0 ≤ 2 * sigma * xi / a by positivity]
  rcases le_or_gt (Y T) B0 with hle | hgt
  · calc Y T ≤ B0 := hle
      _ ≤ B_coeff * Real.sqrt T := hB0_le
      _ ≤ (Real.sqrt (B_coeff ^ 2 + 4 / a) + 1) * Real.sqrt T := by
          gcongr
          calc B_coeff = Real.sqrt (B_coeff ^ 2) := (Real.sqrt_sq hB_coeff_pos.le).symm
            _ ≤ Real.sqrt (B_coeff ^ 2 + 4 / a) :=
                Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 / a by positivity])
            _ ≤ Real.sqrt (B_coeff ^ 2 + 4 / a) + 1 := le_add_of_nonneg_right zero_le_one
  · let S : Set ℝ := {t ∈ Icc 0 T | Y t ≤ B0}
    have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, hT_pos.le⟩, by linarith [hY0]⟩⟩
    have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
    let t0 : ℝ := sSup S
    have ht0_ge0 : 0 ≤ t0 := le_csSup hS_bdd ⟨⟨le_rfl, hT_pos.le⟩, by linarith [hY0]⟩
    have ht0_leT : t0 ≤ T := csSup_le hS_ne fun _ ht ↦ ht.1.2
    have hS_closed : IsClosed S :=
      hY_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht0_mem : t0 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht0_le_B0 : Y t0 ≤ B0 := ht0_mem.2
    have ht0_ltT : t0 < T := lt_of_le_of_ne ht0_leT fun h ↦ by
      have := ht0_le_B0; rw [h] at this; linarith
    have hY_ge_B0 : ∀ t ∈ Icc t0 T, B0 ≤ Y t := by
      intro t ht
      by_contra hlt_B0; push Not at hlt_B0
      obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht.2
        (hY_cont.mono (Icc_subset_Icc_left (ht0_ge0.trans ht.1))) ⟨hlt_B0.le, hgt.le⟩
      have hu_mem : u ∈ S := ⟨⟨ht0_ge0.trans (ht.1.trans hu.1), hu.2⟩, hu_eq.le⟩
      have hu_le : u ≤ t0 := le_csSup hS_bdd hu_mem
      have ht_eq : t = t0 := le_antisymm (hu.1.trans hu_le) ht.1
      have hu_eq' : u = t0 := le_antisymm hu_le (ht.1.trans hu.1)
      rw [hu_eq'] at hu_eq
      rw [ht_eq] at hlt_B0
      linarith
    have hX_low : ∀ t ∈ Icc t0 T, (a / 2) * Y t ≤ roughBessel x0 a sigma B t ω := by
      intro t ht
      have ht_mem : t ∈ Icc 0 T := ⟨ht0_ge0.trans ht.1, ht.2⟩
      have hR_nn : 0 ≤ roughBesselRemainder x0 a sigma B t ω := by
        rw [roughBesselRemainder_def, sub_nonneg, intervalIntegral.integral_of_le ht_mem.1]
        have hi_t : IntegrableOn (fun s ↦ (roughBessel x0 a sigma B s ω)⁻¹) (Ioc 0 t) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1).mp
            (by simpa only [one_div] using
              intervalIntegrable_inv_roughBessel hx0 ha hsigma hB hB0 ht_mem.1)
        have hae_nn : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
            0 ≤ (roughBessel x0 a sigma B s ω)⁻¹ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact inv_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1.le)
        have h1 : ENNReal.ofReal (∫ s in Ioc 0 t, (roughBessel x0 a sigma B s ω)⁻¹) ≤
            ENNReal.ofReal (roughBesselLocalTime x0 a sigma B t ω) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi_t hae_nn]
          simpa only [one_div] using
            lintegral_inv_roughBessel_le_localTime hx0 ha hsigma hB hB0 ht_mem.1
        exact (ENNReal.ofReal_le_ofReal_iff
          (roughBesselLocalTime_nonneg hx0 ha hsigma hB hB0 ht_mem.1)).mp h1
      have hB_ge : -(xi * T ^ (H + delta)) ≤ B t.toNNReal ω :=
        (abs_le.mp (hB_env T hT_gt_taud t ht_mem)).1
      have h_eq := roughBessel_eq_integral_add_remainder x0 ha.ne' sigma B t ω
      have hYt : B0 ≤ Y t := hY_ge_B0 t ht
      have h1 : (a / 2) * B0 = sigma * xi * T ^ (H + delta) + a / 2 := by
        dsimp only [B0]; field_simp [ha.ne']
      nlinarith
    have hX_pos_on : ∀ t ∈ Icc t0 T, 0 < roughBessel x0 a sigma B t ω := fun t ht ↦
      lt_of_lt_of_le (mul_pos (half_pos ha) (hB0_pos.trans_le (hY_ge_B0 t ht))) (hX_low t ht)
    have hX_cont_on : ContinuousOn (fun t ↦ roughBessel x0 a sigma B t ω) (Icc t0 T) :=
      hX_cont.mono fun _ ht ↦ ht0_ge0.trans ht.1
    have hinv_cont : ContinuousOn (fun t ↦ (roughBessel x0 a sigma B t ω)⁻¹) (Icc t0 T) :=
      hX_cont_on.inv₀ fun t ht ↦ (hX_pos_on t ht).ne'
    have hYsq_cont : ContinuousOn (fun r ↦ Y r ^ 2) (Icc t0 T) :=
      (hY_cont.mono (Icc_subset_Icc_left ht0_ge0)).pow 2
    have hYsq_deriv : ∀ r ∈ Ioo t0 T,
        HasDerivAt (fun r ↦ Y r ^ 2) (2 * Y r * (roughBessel x0 a sigma B r ω)⁻¹) r := by
      intro r hr
      have hnhds : Icc t0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hr_u : r ∈ uIcc 0 T := by
        rw [uIcc_of_le hT_pos.le]; exact ⟨ht0_ge0.trans hr.1.le, hr.2.le⟩
      have hdY : HasDerivAt Y (roughBessel x0 a sigma B r ω)⁻¹ r :=
        intervalIntegral.integral_hasDerivAt_right
          (hi_T.mono_set (uIcc_subset_uIcc_left hr_u))
          ((hinv_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
          (hinv_cont.continuousAt hnhds)
      convert hdY.pow 2 using 1
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Y r ^ 2) _ ht0_ltT
      hYsq_cont hYsq_deriv
    have hc_mem : c ∈ Icc t0 T := ⟨hc.1.le, hc.2.le⟩
    have hYc_pos : 0 < Y c := hB0_pos.trans_le (hY_ge_B0 c hc_mem)
    have hXc_pos : 0 < roughBessel x0 a sigma B c ω := hX_pos_on c hc_mem
    have hderiv_le : 2 * Y c * (roughBessel x0 a sigma B c ω)⁻¹ ≤ 4 / a := by
      have hlow_c := hX_low c hc_mem
      rw [← div_eq_mul_inv, div_le_div_iff₀ hXc_pos ha]
      nlinarith
    have hYt0_eq : Y t0 = B0 := le_antisymm ht0_le_B0 (hY_ge_B0 t0 ⟨le_rfl, ht0_leT⟩)
    have hYT_sq : Y T ^ 2 ≤ (B_coeff ^ 2 + 4 / a) * T := by
      have hdiff_sub : 0 < T - t0 := sub_pos.mpr ht0_ltT
      have hsub_le : Y T ^ 2 - Y t0 ^ 2 ≤ (4 / a) * (T - t0) := by
        rw [← div_le_iff₀ hdiff_sub, ← hslope]
        exact hderiv_le
      have hB0_sq_le : B0 ^ 2 ≤ B_coeff ^ 2 * T := by
        calc B0 ^ 2 ≤ (B_coeff * Real.sqrt T) ^ 2 :=
              pow_le_pow_left₀ hB0_pos.le hB0_le 2
          _ = B_coeff ^ 2 * (Real.sqrt T ^ 2) := by ring
          _ = B_coeff ^ 2 * T := by rw [Real.sq_sqrt hT_pos.le]
      rw [hYt0_eq] at hsub_le
      nlinarith [show 0 ≤ 4 / a by positivity]
    have hYT_nn : 0 ≤ Y T :=
      intervalIntegral.integral_nonneg hT_pos.le fun s hs ↦
        inv_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB hB0 hs.1)
    have hYT_le_sqrt : Y T ≤ Real.sqrt (B_coeff ^ 2 + 4 / a) * Real.sqrt T := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hYT_sq
    exact hYT_le_sqrt.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- **Positive `liminf` of `(√T)⁻¹ ∫_0^T (X^H(t))⁻¹ dt`**: for `0 < H < 1/2`, `x₀ > 0`, `a > 0`,
and `σ ≥ 0`, almost surely the normalized reciprocal integral is bounded below and above and
satisfies `0 < liminf_{T → ∞} (√T)⁻¹ ∫_0^T (X^H(t))⁻¹ dt`. -/
theorem ae_liminf_inv_sqrt_mul_integral_inv_roughBessel_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹) ∧
      0 < Filter.liminf
        (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹)
        Filter.atTop := by
  let delta : ℝ := (1 / 2 - H) / 2
  have hdelta : 0 < delta := by dsimp only [delta]; linarith
  filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
    ae_continuousOn_roughBessel hB hH₀ hx0 ha hsigma,
    ae_eventually_sqrt_le_integral_inv_roughBessel hB hH₀ hH_half hx0 ha hsigma,
    ae_eventually_sup_abs_le_rpow hB hH₀ hdelta]
    with ω hB_cont hB0 hX_cont ⟨c, hc, tau, htau, hlow⟩
      ⟨tau_d, _htau_d, xi, hxi, hB_env⟩
  have hB_cont' : Continuous (fun s : ℝ ↦ B s.toNNReal ω) :=
    hB_cont.comp continuous_real_toNNReal
  have hnn : ∀ᶠ T : ℝ in atTop,
      0 ≤ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹ := by
    refine eventually_atTop.mpr ⟨0, fun T hT ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_⟩
    exact intervalIntegral.integral_nonneg hT fun t ht ↦
      inv_nonneg.mpr (roughBessel_nonneg hx0 ha hsigma hB_cont' hB0 ht.1)
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹) :=
    ⟨0, hnn⟩
  obtain ⟨C, _, hup⟩ := eventual_integral_inv_roughBessel_le_sqrt hH₀ hH_half hx0 ha hsigma rfl
    hxi hB_cont' hB0 hX_cont hB_env
  have hbdd_up : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹) := by
    refine ⟨C, eventually_atTop.mpr ⟨max (tau_d + 1) 1, fun T hT ↦ ?_⟩⟩
    have hsq_pos : 0 < Real.sqrt T :=
      Real.sqrt_pos.mpr (by linarith [le_max_right (tau_d + 1) 1])
    calc (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹
        ≤ (Real.sqrt T)⁻¹ * (C * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (hup T hT) (inv_nonneg.mpr hsq_pos.le)
      _ = C := by field_simp [hsq_pos.ne']
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹) :=
    hbdd_up.isCoboundedUnder_ge
  have hev_c : ∀ᶠ T : ℝ in atTop,
      c ≤ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹ := by
    refine eventually_atTop.mpr ⟨tau, fun T hT ↦ ?_⟩
    have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (htau.trans_le hT)
    calc c = (Real.sqrt T)⁻¹ * (c * Real.sqrt T) := by field_simp [hsq_pos.ne']
      _ ≤ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel x0 a sigma B t ω)⁻¹ :=
          mul_le_mul_of_nonneg_left (hlow T hT) (inv_nonneg.mpr hsq_pos.le)
  exact ⟨hbdd, hbdd_up, hc.trans_le (le_liminf_of_le hcobdd hev_c)⟩

/-- **Strong consistency of the continuous-time drift estimator `\widehat{a}(T)`**: for
`0 < H < 1/2`, `x₀ > 0`, `a > 0`, and `σ ≥ 0`, almost surely `\widehat{a}(T) → a` as `T → ∞`
without prior knowledge of `H` or `σ`. -/
theorem ae_tendsto_driftEstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 ≤ sigma) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℝ ↦ driftEstimator (fun t ↦ roughBessel x0 a sigma B t ω) T)
      Filter.atTop (𝓝 a) := by
  let delta : ℝ := (1 / 2 - H) / 2
  have hdelta : 0 < delta := by dsimp only [delta]; linarith
  filter_upwards [ae_eventually_sqrt_le_integral_inv_roughBessel hB hH₀ hH_half hx0 ha hsigma,
    ae_eventually_roughBesselRemainder_const hB hH₀ hH_half hx0 ha hsigma,
    ae_eventually_sup_abs_le_rpow hB hH₀ hdelta]
    with ω ⟨c, hc, tau1, htau1, hI_low⟩ ⟨tau2, htau2, hR_const⟩ ⟨tau3, htau3, xi, hxi, hB_env⟩
  let X : ℝ → ℝ := fun t ↦ roughBessel x0 a sigma B t ω
  let R : ℝ → ℝ := fun t ↦ roughBesselRemainder x0 a sigma B t ω
  let I : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, (X t)⁻¹
  have hI_atTop : Tendsto I atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨tau1, hI_low⟩) ?_
    exact tendsto_sqrt_atTop'.const_mul_atTop hc
  have hlim1 : Tendsto (fun T : ℝ ↦ x0 / I T) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := x0)).div_atTop hI_atTop
  have hlim2 : Tendsto (fun T : ℝ ↦ (sigma * B T.toNNReal ω) / I T) atTop (𝓝 0) := by
    have hlim2_rhs : Tendsto (fun T : ℝ ↦ ((sigma * xi) / c) * T ^ (H + delta - 1 / 2))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (sigma * xi) / c)).mul
        (tendsto_rpow_neg_atTop (show 0 < -(H + delta - 1 / 2) by dsimp only [delta]; linarith))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim2_rhs)
    refine eventually_atTop.mpr ⟨max tau1 (tau3 + 1), fun T hT ↦ ?_⟩
    have hT1 : tau1 ≤ T := (le_max_left _ _).trans hT
    have hT3 : tau3 < T := by linarith [le_max_right tau1 (tau3 + 1)]
    have hTp : 0 < T := htau1.trans_le hT1
    have hsq_p : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTp
    have hIp : 0 < I T := (mul_pos hc hsq_p).trans_le (hI_low T hT1)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hsigma, abs_of_pos hIp]
    have hB_le : |B T.toNNReal ω| ≤ xi * T ^ (H + delta) := hB_env T hT3 T ⟨hTp.le, le_rfl⟩
    have hpow : T ^ (H + delta) / Real.sqrt T = T ^ (H + delta - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hTp, Real.rpow_add hTp]
    calc sigma * |B T.toNNReal ω| / I T
        ≤ (sigma * (xi * T ^ (H + delta))) / (c * Real.sqrt T) := by
          gcongr; exact hI_low T hT1
      _ = ((sigma * xi) / c) * (T ^ (H + delta) / Real.sqrt T) := by ring
      _ = ((sigma * xi) / c) * T ^ (H + delta - 1 / 2) := by rw [hpow]
  have hlim3 : Tendsto (fun T : ℝ ↦ (a * R T) / I T) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := a * R tau2)).div_atTop hI_atTop
    refine h0.congr' (eventually_atTop.mpr ⟨tau2 + 1, fun T hT ↦ ?_⟩)
    dsimp only [R]
    rw [(hR_const tau2 T le_rfl (by linarith)).1]
  have hev_eq : (fun T : ℝ ↦ driftEstimator X T) =ᶠ[atTop]
      fun T : ℝ ↦ a + x0 / I T + (sigma * B T.toNNReal ω) / I T + (a * R T) / I T := by
    refine eventually_atTop.mpr ⟨tau1, fun T hT ↦ ?_⟩
    have hTp : 0 < T := htau1.trans_le hT
    have hIp : 0 < I T := (mul_pos hc (Real.sqrt_pos.mpr hTp)).trans_le (hI_low T hT)
    dsimp only [driftEstimator, I, X, R]
    rw [roughBessel_eq_integral_add_remainder x0 ha.ne' sigma B T ω]
    have hI_ne : (∫ (s : ℝ) in (0 : ℝ)..T, (roughBessel x0 a sigma B s ω)⁻¹) ≠ 0 := hIp.ne'
    field_simp [hI_ne]
    ring
  refine Tendsto.congr' hev_eq.symm ?_
  simpa using (((tendsto_const_nhds (x := a)).add hlim1).add hlim2).add hlim3

/-- **Intended-domain joint non-vacuity witness**: on canonical path space `Ω = ℝ≥0 → ℝ` with
parameters `H = 3/10`, `x₀ = 1`, `a = 2`, `σ = 1`, and `T = 1`, there exists a probability
measure `P` and a fractional Brownian motion `B` jointly satisfying every standing hypothesis so
that path continuity of `X^H` and `L^H`, Dini uniform convergence on `[0, T]`, eventual strict
positivity of `X^H`, eventual constancy of `R^H`, strong consistency of `driftEstimator`,
pointwise pre-limit convergence `X^H_ε(t) → X^H(t)`, and positive `liminf` of
`(√T)⁻¹ ∫_0^T (X^H(t))⁻¹ dt` all hold simultaneously `P`-almost surely. -/
theorem exists_roughBessel_joint_witness :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (3 / 10 : ℝ) B P ∧
      (∀ᵐ ω ∂P,
        ContinuousOn (fun t : ℝ ↦ roughBessel 1 2 1 B t ω) (Ici 0) ∧
        ContinuousOn (fun t : ℝ ↦ roughBesselLocalTime 1 2 1 B t ω) (Ici 0) ∧
        Tendsto (fun eps : ℝ ↦
            sSup ((fun t : ℝ ↦ |roughBessel 1 2 1 B t ω -
              roughBesselPreLimit 1 2 1 B eps t ω|) '' Icc 0 1))
          (𝓝[>] 0) (𝓝 0) ∧
        (∃ tau : ℝ, 0 < tau ∧ ∀ t : ℝ, tau ≤ t → 0 < roughBessel 1 2 1 B t ω) ∧
        (∃ tau : ℝ, 0 < tau ∧ ∀ t₁ t₂ : ℝ, tau ≤ t₁ → t₁ < t₂ →
          roughBesselRemainder 1 2 1 B t₁ ω = roughBesselRemainder 1 2 1 B t₂ ω) ∧
        Tendsto (fun T : ℝ ↦ driftEstimator (fun t ↦ roughBessel 1 2 1 B t ω) T)
          Filter.atTop (𝓝 2) ∧
        (∀ t : ℝ, 0 ≤ t →
          Tendsto (fun eps : ℝ ↦ roughBesselPreLimit 1 2 1 B eps t ω)
            (𝓝[>] 0) (𝓝 (roughBessel 1 2 1 B t ω))) ∧
        0 < Filter.liminf
          (fun T : ℝ ↦ (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, (roughBessel 1 2 1 B t ω)⁻¹)
          Filter.atTop) := by
  obtain ⟨P, hP, B, hB, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨P, hP, B, hB, ?_⟩
  filter_upwards [ae_continuousOn_roughBessel hB (by norm_num) zero_lt_one two_pos zero_le_one,
    ae_continuousOn_roughBesselLocalTime hB (by norm_num) zero_lt_one two_pos zero_le_one,
    ae_tendsto_sup_abs_roughBessel_sub_preLimit hB (by norm_num) zero_lt_one two_pos
      zero_le_one zero_lt_one,
    ae_eventually_roughBessel_pos hB (by norm_num) (by norm_num) zero_lt_one two_pos zero_le_one,
    ae_eventually_roughBesselRemainder_const hB (by norm_num) (by norm_num) zero_lt_one two_pos
      zero_le_one,
    ae_tendsto_driftEstimator hB (by norm_num) (by norm_num) zero_lt_one two_pos zero_le_one,
    ae_tendsto_roughBesselPreLimit_nhdsGT (by norm_num) zero_lt_one two_pos zero_le_one hB,
    ae_liminf_inv_sqrt_mul_integral_inv_roughBessel_pos hB (by norm_num) (by norm_num)
      zero_lt_one two_pos zero_le_one]
    with ω h1 h2 h3 h4 ⟨tau, htau, hR⟩ h6 h7 ⟨_, _, h8⟩
  exact ⟨h1, h2, h3, h4, ⟨tau, htau, fun t₁ t₂ ht₁ ht₁₂ ↦ (hR t₁ t₂ ht₁ ht₁₂).1⟩, h6, h7, h8⟩

end Papers.arxiv_2305_15205
