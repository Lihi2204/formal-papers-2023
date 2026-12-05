module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "On Delay-Doppler
   Plane Orthogonal Pulse", arXiv:2301.06721 (v1), https://arxiv.org/abs/2301.06721, DOI:
   https://doi.org/10.1109/GLOBECOM48099.2022.10001406. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06721.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Frequency-Resolution and Time-Resolution Orthogonality Conditions

This module formalizes the sufficient and uniqueness conditions for orthogonality with respect
to the frequency resolution $\mathcal{F}$ (Section IV-B) and the time resolution $\mathcal{T}$
(Section IV-C) from Hai Lin and Jinhong Yuan, *"On Delay-Doppler Plane Orthogonal Pulse"*
(`arXiv:2301.06721v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.06721».memLp_rectPulse`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_rectPulse_zero_delay`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_zero_delay_of_subperiod_periodic_factor`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_zero_delay_of_subperiod_periodic`,
  `Papers.«arxiv-2301.06721».ae_eq_zero_of_forall_crossAmbiguity_zero_delay_eq_zero`,
  `Papers.«arxiv-2301.06721».norm_ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay`,
  `Papers.«arxiv-2301.06721».ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay`,
  `Papers.«arxiv-2301.06721».exists_infinitely_many_subperiod_periodic_pulses`,
  `Papers.«arxiv-2301.06721».l2Inner_whShift_same_time_rectPulse`,
  `Papers.«arxiv-2301.06721».l2Inner_whShift_same_time_of_subperiod_periodic`:
  zero-delay frequency orthogonality, sub-period periodic pulse factorization and orthogonality,
  Fourier and real-nonnegative uniqueness, infinite family of sub-period periodic pulses, and
  fixed-symbol `whShift` frequency-domain orthogonality.
- `Papers.«arxiv-2301.06721».crossAmbiguity_zero_doppler_of_isolated`,
  `Papers.«arxiv-2301.06721».l2Inner_whShift_same_freq_of_isolated`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_zero_doppler_of_isolated_subpulses`,
  `Papers.«arxiv-2301.06721».l2Inner_whShift_same_freq_of_isolated_subpulses`,
  `Papers.«arxiv-2301.06721».IsSrnPulse.crossAmbiguity_zero_doppler`,
  `Papers.«arxiv-2301.06721».IsSrnPulse.l2Inner_whShift_same_freq`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_zero_doppler_of_scaled_srn_subpulses`,
  `Papers.«arxiv-2301.06721».l2Inner_whShift_same_freq_of_scaled_srn_subpulses`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_ddop_zero_doppler`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_ddop_zero_doppler_div`,
  `Papers.«arxiv-2301.06721».l2Inner_whShift_same_freq_ddop`,
  `Papers.«arxiv-2301.06721».ddop_subpulse_train_periodizes_on_subperiod`:
  zero-Doppler temporal orthogonality and fixed-subcarrier `whShift` orthogonality for isolated
  pulses, isolated sub-pulse trains, single SRN pulses, and overlapped SRN sub-pulse trains /
  DDOPs of arbitrary duration, together with the `(T4)`-to-`(F2)` periodization bridge.

## Source correspondence

- Section IV-B, Conditions (F1)–(F2), Lemma 1 `\label{l1}`, Eq. (16) `\label{northo}`:
  `memLp_rectPulse`, `crossAmbiguity_rectPulse_zero_delay`,
  `crossAmbiguity_zero_delay_of_subperiod_periodic_factor`,
  `crossAmbiguity_zero_delay_of_subperiod_periodic`,
  `ae_eq_zero_of_forall_crossAmbiguity_zero_delay_eq_zero`,
  `norm_ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay`,
  `ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay`,
  `exists_infinitely_many_subperiod_periodic_pulses`,
  `l2Inner_whShift_same_time_rectPulse`,
  `l2Inner_whShift_same_time_of_subperiod_periodic`.
- Section IV-C, Conditions (T1)–(T4), Section IV-C `(T4)`-to-`(F2)` periodization bridge, and
  Section V opening `(T4)` specialization:
  `crossAmbiguity_zero_doppler_of_isolated`, `l2Inner_whShift_same_freq_of_isolated`,
  `crossAmbiguity_zero_doppler_of_isolated_subpulses`,
  `l2Inner_whShift_same_freq_of_isolated_subpulses`,
  `IsSrnPulse.crossAmbiguity_zero_doppler`, `IsSrnPulse.l2Inner_whShift_same_freq`,
  `crossAmbiguity_zero_doppler_of_scaled_srn_subpulses`,
  `l2Inner_whShift_same_freq_of_scaled_srn_subpulses`,
  `crossAmbiguity_ddop_zero_doppler`, `crossAmbiguity_ddop_zero_doppler_div`,
  `l2Inner_whShift_same_freq_ddop`, `ddop_subpulse_train_periodizes_on_subperiod`.
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2301_06721

/-! ### Section IV-B: Orthogonality with Respect to Frequency Resolution $\mathcal{F}$ -/

private lemma rectPulse_eq_indicator (T_sym : ℝ) :
    rectPulse T_sym =
      (Set.Icc 0 T_sym).indicator (fun _ ↦ ((1 / Real.sqrt T_sym : ℝ) : ℂ)) := by
  ext t; rw [rectPulse_def, Set.indicator_apply]

private lemma rectPulse_mul_conj_self {T_sym : ℝ} (hT : 0 < T_sym) (t : ℝ) :
    rectPulse T_sym t * starRingEnd ℂ (rectPulse T_sym t) =
      if t ∈ Set.Icc 0 T_sym then ((1 / T_sym : ℝ) : ℂ) else 0 := by
  by_cases ht : t ∈ Set.Icc 0 T_sym
  · rw [rectPulse_of_mem ht, Complex.conj_ofReal, ← Complex.ofReal_mul]
    simp only [ht, ↓reduceIte]
    congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hT.le]
  · rw [rectPulse_of_not_mem ht, zero_mul]; simp [ht]

private lemma integral_Ico_exp_two_pi_I_scaled {T : ℝ} (hT : 0 < T) (m : ℤ) :
    (∫ x in Set.Ico 0 T,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (T : ℂ))) =
      if m = 0 then (T : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [Real.volume_real_Ico_of_le hT.le, Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (T : ℂ)
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hm)) (Complex.ofReal_ne_zero.mpr hT.ne')
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        have hsmul : HasDerivAt (fun x : ℝ ↦ x • c) ((1 : ℝ) • c) t :=
          (hasDerivAt_id t).smul_const c
        rwa [show (fun x : ℝ ↦ x • c) = fun x : ℝ ↦ c * (x : ℂ) by
          ext x; rw [Complex.real_smul, mul_comm], one_smul] at hsmul
      convert h1.cexp.div_const c using 1
      exact (mul_div_cancel_right₀ _ hc).symm
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 T :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [show (∫ x in (0 : ℝ)..T,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (T : ℂ))) =
        ∫ x in (0 : ℝ)..T, Complex.exp (c * (x : ℂ)) from
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp [c]; ring_nf,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (c * (T : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; dsimp [c]
      have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      field_simp [hTc]
    rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Square-integrability of the rectangular pulse $\Pi_{\mathfrak{T}}$ on $\mathbb{R}$. -/
theorem memLp_rectPulse (T_sym : ℝ) :
    MemLp (rectPulse T_sym) 2 (volume : Measure ℝ) := by
  rw [rectPulse_eq_indicator]
  refine memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet _ (Or.inr ?_)
  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

/-- For $\mathcal{F} > 0$, the rectangular pulse $\Pi_{1/\mathcal{F}}$ satisfies
$\mathcal{A}_{\Pi_{1/\mathcal{F}}, \Pi_{1/\mathcal{F}}}(0, n\mathcal{F}) = \delta(n)$ for every
integer $n \in \mathbb{Z}$. -/
theorem crossAmbiguity_rectPulse_zero_delay {F_res : ℝ} (hF : 0 < F_res) (n : ℤ) :
    crossAmbiguity (rectPulse (1 / F_res)) (rectPulse (1 / F_res)) 0 ((n : ℝ) * F_res) =
      kroneckerDelta n := by
  have hT : 0 < 1 / F_res := one_div_pos.mpr hF
  have hFc : (F_res : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.ne'
  rw [crossAmbiguity_def]
  have hcongr :
      (∫ t : ℝ, rectPulse (1 / F_res) t * starRingEnd ℂ (rectPulse (1 / F_res) (t - 0)) *
        Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * F_res : ℝ) : ℂ) *
          ((t : ℂ) - ((0 : ℝ) : ℂ)))) =
      (F_res : ℂ) * ∫ t in Set.Ico 0 (1 / F_res),
        Complex.exp
          (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / ((1 / F_res : ℝ) : ℂ)) := by
    rw [← integral_Icc_eq_integral_Ico, ← integral_const_mul,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [sub_zero, rectPulse_mul_conj_self hT, Set.indicator_apply]
    split_ifs
    · rw [one_div_one_div]; congr 1; congr 1; push_cast; field_simp [hFc]; ring
    · rw [zero_mul]
  rw [hcongr, integral_Ico_exp_two_pi_I_scaled hT (-n), kroneckerDelta_def]
  by_cases hn : n = 0 <;> simp [hn, hFc]

/-- For a pulse $g$ supported on $[0, 1/\mathcal{F}]$ that is periodic with sub-period
$(1/\mathcal{F})/N$ across the $N$ sub-intervals, the zero-delay ambiguity function
$\mathcal{A}_{g,g}(0, n\mathcal{F})$ factors into the finite geometric sum
$\sum_{\dot{n}=0}^{N-1} e^{-j 2\pi n \dot{n}/N}$ times the integral over
$[0, (1/\mathcal{F})/N)$. -/
theorem crossAmbiguity_zero_delay_of_subperiod_periodic_factor
    {g : ℝ → ℂ} {F_res : ℝ} {N : ℕ} (hF : 0 < F_res) (hN : 1 ≤ N)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0)
    (hper : ∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
      g (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = g t)
    (hint : Integrable (fun t : ℝ ↦ g t * starRingEnd ℂ (g t)) volume)
    (n : ℤ) :
    crossAmbiguity g g 0 ((n : ℝ) * F_res) =
      (∑ n' ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ))) *
      (∫ t in Set.Ico 0 ((1 / F_res) / (N : ℝ)),
        g t * starRingEnd ℂ (g t) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * F_res * t)) := by
  let Δ : ℝ := (1 / F_res) / (N : ℝ)
  have hT : 0 < 1 / F_res := one_div_pos.mpr hF
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ : 0 < Δ := div_pos hT hN_pos
  let f : ℝ → ℂ := fun t ↦
    g t * starRingEnd ℂ (g t) *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (F_res : ℂ) * (t : ℂ))
  have hf_int : Integrable f volume := by
    have h1 : Integrable (fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (F_res : ℂ) * (t : ℂ)) *
          (g t * starRingEnd ℂ (g t))) volume :=
      hint.bdd_mul (c := 1) (by
        fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (F_res : ℂ) *
            (t : ℂ))).aestronglyMeasurable
        (.of_forall fun t ↦ by
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (F_res : ℂ) * (t : ℂ) =
            ((-2 * Real.pi * (n : ℝ) * F_res * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
    exact h1.congr (.of_forall fun _ ↦ mul_comm _ _)
  have hca : crossAmbiguity g g 0 ((n : ℝ) * F_res) = ∫ t in (0 : ℝ)..(1 / F_res), f t := by
    rw [crossAmbiguity_def, intervalIntegral.integral_of_le hT.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [sub_zero, Complex.ofReal_zero, Set.indicator_apply]
    split_ifs with ht
    · dsimp [f]; push_cast; ring_nf
    · rw [hsupp t ht, zero_mul, zero_mul]
  have hsum_adj :
      (∑ n' ∈ Finset.range N,
        ∫ t in ((n' : ℝ) * Δ)..(((n' + 1 : ℕ) : ℝ) * Δ), f t) =
      ∫ t in (0 : ℝ)..(1 / F_res), f t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * Δ) (n := N) (μ := volume) (f := f)
      (fun _ _ ↦ hf_int.intervalIntegrable)
    rw [Nat.cast_zero, zero_mul, mul_div_cancel₀ (1 / F_res) hN_pos.ne'] at h1
    exact h1
  rw [hca, ← hsum_adj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n' hn' ↦ ?_
  have hshift :
      (∫ t in ((n' : ℝ) * Δ)..(((n' + 1 : ℕ) : ℝ) * Δ), f t) =
      ∫ t in (0 : ℝ)..Δ, f (t + (n' : ℝ) * Δ) := by
    have h1 := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Δ) f ((n' : ℝ) * Δ)
    rw [zero_add, show Δ + (n' : ℝ) * Δ = ((n' + 1 : ℕ) : ℝ) * Δ by push_cast; ring] at h1
    exact h1.symm
  rw [hshift, intervalIntegral.integral_of_le hΔ.le,
    ← integral_Ico_eq_integral_Ioc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
  dsimp [f]
  rw [hper n' hn' t ht]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (F_res : ℂ) *
          ((t + (n' : ℝ) * Δ : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (n' : ℂ) / (N : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (F_res : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [Δ]
    have hFc : (F_res : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.ne'
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hFc, hNc]; ring
  rw [hexp]; ring

/-- When a unit-energy pulse $g$ supported on $[0, 1/\mathcal{F}]$ is periodic with sub-period
$(1/\mathcal{F})/N$ across the $N$ sub-intervals, it satisfies
$\mathcal{A}_{g,g}(0, n\mathcal{F}) = \delta(n)$ for all $|n| \le N - 1$. -/
theorem crossAmbiguity_zero_delay_of_subperiod_periodic
    {g : ℝ → ℂ} {F_res : ℝ} {N : ℕ} (hF : 0 < F_res) (hN : 1 ≤ N)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0)
    (hper : ∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
      g (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = g t)
    (hint : Integrable (fun t : ℝ ↦ g t * starRingEnd ℂ (g t)) volume)
    (henergy : l2Inner g g = 1)
    {n : ℤ} (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity g g 0 ((n : ℝ) * F_res) = kroneckerDelta n := by
  by_cases hn0 : n = 0
  · subst hn0; simpa using henergy
  · rw [crossAmbiguity_zero_delay_of_subperiod_periodic_factor hF hN hsupp hper hint n,
      sum_range_exp_neg_two_pi_div hN hn, kroneckerDelta_of_ne hn0, mul_zero, zero_mul]

private lemma ae_eq_zero_of_forall_fourierCoeffOn_eq_zero_integrable {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hf : Integrable f (volume.restrict (Set.Ioc 0 T)))
    (h : ∀ n : ℤ, fourierCoeffOn hT f n = 0) :
    f =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 := by
  let _ : Fact (0 < T) := ⟨hT⟩
  have hf_add : MemLp f 1 (volume.restrict (Set.Ioc 0 (0 + T))) := by
    rwa [zero_add, memLp_one_iff_integrable]
  have hlift_int : Integrable (AddCircle.liftIoc T 0 f) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp hf_add.memLp_liftIoc.haarAddCircle
  have hfc : ∀ n : ℤ, fourierCoeff (AddCircle.liftIoc T 0 f) n = 0 := fun n ↦ by
    rw [fourierCoeff_liftIoc_eq]
    convert h n using 2
    exact zero_add T
  have hae_haar := hlift_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc
  have hae_vol : AddCircle.liftIoc T 0 f =ᵐ[volume] 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    rw [Filter.EventuallyEq, ae_iff] at hae_haar ⊢
    rw [smul_apply, hae_haar, smul_zero]
  have hae_pull :=
    (AddCircle.measurePreserving_mk T 0).quasiMeasurePreserving.ae_eq_comp hae_vol
  have hae_zero : f =ᵐ[volume.restrict (Set.Ioc 0 (0 + T))] 0 := by
    filter_upwards [hae_pull, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    simp only [Function.comp_apply, Pi.zero_apply] at hx ⊢
    rwa [AddCircle.liftIoc_coe_apply hmem] at hx
  simpa only [zero_add] using hae_zero

private lemma crossAmbiguity_zero_delay_eq_fourierCoeffOn {g γ : ℝ → ℂ} {F_res : ℝ}
    (hF : 0 < F_res) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0) (n : ℤ) :
    crossAmbiguity g γ 0 ((n : ℝ) * F_res) =
      ((1 / F_res : ℝ) : ℂ) *
        fourierCoeffOn (one_div_pos.mpr hF) (fun t ↦ g t * starRingEnd ℂ (γ t)) n := by
  have hT : 0 < 1 / F_res := one_div_pos.mpr hF
  have hFc : (F_res : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.ne'
  rw [crossAmbiguity_def, fourierCoeffOn_eq_integral,
    intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, sub_zero,
    mul_one_div_cancel hT.ne', Complex.ofReal_one, one_mul,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [Set.indicator_apply, sub_zero, Complex.ofReal_zero]
  by_cases ht : t ∈ Set.Icc 0 (1 / F_res)
  · simp only [ht, ↓reduceIte, smul_eq_mul, fourier_coe_apply]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) /
            ((1 / F_res : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * F_res : ℝ) : ℂ) * (t : ℂ)) := by
      congr 1; push_cast; field_simp [hFc]
    rw [hexp, mul_comm]
  · simp only [ht, ↓reduceIte, hsupp t ht, zero_mul]

private lemma ae_eq_zero_volume_of_ae_eq_zero_Ioc_of_supp {T : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T → f t = 0)
    (hIoc : f =ᵐ[volume.restrict (Set.Ioc 0 T)] 0) :
    f =ᵐ[volume] 0 := by
  have hIcc : f =ᵐ[volume.restrict (Set.Icc 0 T)] 0 := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hIcc
  filter_upwards [hIcc] with t ht
  exact if hm : t ∈ Set.Icc 0 T then ht hm else hsupp t hm

/-- If $\mathcal{F} > 0$ and $g \in L^2(\mathbb{R})$ is supported on $[0, 1/\mathcal{F}]$ with
$\mathcal{A}_{g, \Pi_{1/\mathcal{F}}}(0, n\mathcal{F}) = 0$ for every $n \in \mathbb{Z}$, then
$g = 0$ almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_forall_crossAmbiguity_zero_delay_eq_zero
    {g : ℝ → ℂ} {F_res : ℝ} (hF : 0 < F_res)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0)
    (hg : MemLp g 2 (volume : Measure ℝ))
    (hca : ∀ n : ℤ, crossAmbiguity g (rectPulse (1 / F_res)) 0 ((n : ℝ) * F_res) = 0) :
    g =ᵐ[volume] 0 := by
  have hT : 0 < 1 / F_res := one_div_pos.mpr hF
  have hfc : ∀ n : ℤ, fourierCoeffOn hT g n = 0 := fun n ↦ by
    have hn := hca n
    rw [crossAmbiguity_zero_delay_eq_fourierCoeffOn hF hsupp n] at hn
    have hcongr : fourierCoeffOn hT (fun t ↦ g t * starRingEnd ℂ (rectPulse (1 / F_res) t)) =
        fourierCoeffOn hT (fun t ↦ ((1 / Real.sqrt (1 / F_res) : ℝ) : ℂ) * g t) :=
      fourierCoeffOn_congr_ae hT ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        dsimp only
        rw [rectPulse_of_mem ⟨ht.1.le, ht.2⟩, Complex.conj_ofReal, mul_comm])
    rw [congrFun hcongr n, fourierCoeffOn.const_mul, ← mul_assoc, mul_eq_zero] at hn
    have hc_ne : ((1 / F_res : ℝ) : ℂ) * ((1 / Real.sqrt (1 / F_res) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne')
        (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr hT).ne'))
    exact hn.resolve_left hc_ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (1 / F_res))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact ae_eq_zero_volume_of_ae_eq_zero_Ioc_of_supp hsupp
    (ae_eq_zero_of_forall_fourierCoeffOn_eq_zero_integrable hT
      ((hg.restrict _).integrable (by norm_num)) hfc)

/-- Uniqueness of the rectangular pulse envelope: if $\mathcal{F} > 0$ and $g \in L^2(\mathbb{R})$
is supported on $[0, 1/\mathcal{F}]$ with $\mathcal{A}_{g,g}(0, n\mathcal{F}) = \delta(n)$ for all
$n \in \mathbb{Z}$, then $\|g(t)\| = \|\Pi_{1/\mathcal{F}}(t)\|$ almost everywhere on
$\mathbb{R}$. -/
theorem norm_ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay
    {g : ℝ → ℂ} {F_res : ℝ} (hF : 0 < F_res)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0)
    (hg : MemLp g 2 (volume : Measure ℝ))
    (hca : ∀ n : ℤ, crossAmbiguity g g 0 ((n : ℝ) * F_res) = kroneckerDelta n) :
    (fun t : ℝ ↦ ‖g t‖) =ᵐ[volume] (fun t : ℝ ↦ ‖rectPulse (1 / F_res) t‖) := by
  let T_sym : ℝ := 1 / F_res
  have hT : 0 < T_sym := one_div_pos.mpr hF
  let g₂ : ℝ → ℂ := fun t ↦ g t * starRingEnd ℂ (g t)
  let r₂ : ℝ → ℂ := fun t ↦ rectPulse T_sym t * starRingEnd ℂ (rectPulse T_sym t)
  have hg₂_int : Integrable g₂ volume := integrable_mul_conj_of_memLp hg hg
  have hr₂_int : Integrable r₂ volume :=
    integrable_mul_conj_of_memLp (memLp_rectPulse T_sym) (memLp_rectPulse T_sym)
  have hd_supp : ∀ t : ℝ, t ∉ Set.Icc 0 T_sym → (g₂ t - r₂ t) = 0 := fun t ht ↦ by
    dsimp [g₂, r₂]; rw [hsupp t ht, rectPulse_of_not_mem ht, zero_mul, sub_zero]
  have hfc : ∀ n : ℤ, fourierCoeffOn hT (fun t ↦ g₂ t - r₂ t) n = 0 := fun n ↦ by
    have heq : crossAmbiguity g g 0 ((n : ℝ) * F_res) =
        crossAmbiguity (rectPulse T_sym) (rectPulse T_sym) 0 ((n : ℝ) * F_res) := by
      rw [hca n, crossAmbiguity_rectPulse_zero_delay hF n]
    rw [crossAmbiguity_zero_delay_eq_fourierCoeffOn hF hsupp n,
      crossAmbiguity_zero_delay_eq_fourierCoeffOn hF (fun _ ht ↦ rectPulse_of_not_mem ht) n] at heq
    have hfc_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne') heq
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral] at hfc_eq
    have hint_eq := smul_right_injective ℂ (one_div_ne_zero (by linarith : T_sym - 0 ≠ 0)) hfc_eq
    rw [fourierCoeffOn_eq_integral]
    have hsub :
        (∫ x in (0 : ℝ)..T_sym,
          fourier (-n) (x : AddCircle (T_sym - 0)) • (g₂ x - r₂ x)) =
        (∫ x in (0 : ℝ)..T_sym, fourier (-n) (x : AddCircle (T_sym - 0)) • g₂ x) -
          ∫ x in (0 : ℝ)..T_sym, fourier (-n) (x : AddCircle (T_sym - 0)) • r₂ x := by
      simp_rw [smul_sub]
      have hcont : Continuous (fun x : ℝ ↦ fourier (-n) (x : AddCircle (T_sym - 0))) :=
        (fourier (-n)).continuous.comp (AddCircle.continuous_mk' (T_sym - 0))
      have hb1 : Integrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle (T_sym - 0)) • g₂ x) volume :=
        hg₂_int.bdd_smul 1 hcont.aestronglyMeasurable
          (.of_forall fun x ↦ (Circle.norm_coe _).le)
      have hb2 : Integrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle (T_sym - 0)) • r₂ x) volume :=
        hr₂_int.bdd_smul 1 hcont.aestronglyMeasurable
          (.of_forall fun x ↦ (Circle.norm_coe _).le)
      exact intervalIntegral.integral_sub hb1.intervalIntegrable hb2.intervalIntegrable
    rw [hsub, hint_eq, sub_self, smul_zero]
  have hd_zero := ae_eq_zero_volume_of_ae_eq_zero_Ioc_of_supp hd_supp
    (ae_eq_zero_of_forall_fourierCoeffOn_eq_zero_integrable hT (hg₂_int.sub hr₂_int).restrict hfc)
  filter_upwards [hd_zero] with t ht
  dsimp [g₂, r₂] at ht
  rw [sub_eq_zero, Complex.mul_conj', Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_pow] at ht
  have hsq : ‖g t‖ ^ 2 = ‖rectPulse T_sym t‖ ^ 2 := Complex.ofReal_injective ht
  nlinarith [norm_nonneg (g t), norm_nonneg (rectPulse T_sym t)]

/-- Uniqueness of the rectangular pulse under nonnegativity: if $\mathcal{F} > 0$ and
$g \in L^2(\mathbb{R})$ is real-nonnegative and supported on $[0, 1/\mathcal{F}]$ with
$\mathcal{A}_{g,g}(0, n\mathcal{F}) = \delta(n)$ for all $n \in \mathbb{Z}$, then
$g = \Pi_{1/\mathcal{F}}$ almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay
    {g : ℝ → ℂ} {F_res : ℝ} (hF : 0 < F_res)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0)
    (hnonneg : ∀ t : ℝ, (g t).im = 0 ∧ 0 ≤ (g t).re)
    (hg : MemLp g 2 (volume : Measure ℝ))
    (hca : ∀ n : ℤ, crossAmbiguity g g 0 ((n : ℝ) * F_res) = kroneckerDelta n) :
    g =ᵐ[volume] rectPulse (1 / F_res) := by
  have hofReal_norm : ∀ z : ℂ, z.im = 0 ∧ 0 ≤ z.re → z = ((‖z‖ : ℝ) : ℂ) := by
    intro z ⟨him, hre⟩
    have hz : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz, Complex.norm_real, Real.norm_of_nonneg hre]
  have hrect_nonneg : ∀ t : ℝ,
      (rectPulse (1 / F_res) t).im = 0 ∧ 0 ≤ (rectPulse (1 / F_res) t).re := fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 (1 / F_res)
    · rw [rectPulse_of_mem ht]
      exact ⟨Complex.ofReal_im _, div_nonneg zero_le_one (Real.sqrt_nonneg _)⟩
    · rw [rectPulse_of_not_mem ht]; simp
  filter_upwards [norm_ae_eq_rectPulse_of_forall_crossAmbiguity_zero_delay hF hsupp hg hca]
    with t ht
  rw [hofReal_norm (g t) (hnonneg t),
    hofReal_norm (rectPulse (1 / F_res) t) (hrect_nonneg t), ht]

/-- For $\mathcal{F} > 0$ and $N \ge 1$, there exists an uncountably infinite family
$c : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ of pairwise a.e.-distinct unit-energy
square-integrable pulses supported on $[0, 1/\mathcal{F}]$ and periodic with sub-period
$(1/\mathcal{F})/N$ across the $N$ sub-intervals, each satisfying
$\mathcal{A}_{c_\alpha, c_\alpha}(0, n\mathcal{F}) = \delta(n)$ for all $|n| \le N - 1$. -/
theorem exists_infinitely_many_subperiod_periodic_pulses
    {F_res : ℝ} {N : ℕ} (hF : 0 < F_res) (hN : 1 ≤ N) :
    ∃ c : ℝ → ℝ → ℂ,
      (∀ α β : ℝ, α ≠ β → ¬ (c α =ᵐ[volume] c β)) ∧
      Function.Injective c ∧
      ∀ α : ℝ,
        (∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → c α t = 0) ∧
        (∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
          c α (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = c α t) ∧
        MemLp (c α) 2 (volume : Measure ℝ) ∧
        l2Inner (c α) (c α) = 1 ∧
        ∀ n : ℤ, |n| ≤ (N : ℤ) - 1 →
          crossAmbiguity (c α) (c α) 0 ((n : ℝ) * F_res) = kroneckerDelta n := by
  let T_sym : ℝ := 1 / F_res
  let Δ : ℝ := T_sym / (N : ℝ)
  have hT : 0 < T_sym := one_div_pos.mpr hF
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ : 0 < Δ := div_pos hT hN_pos
  let φ : ℝ → ℝ → ℂ := fun α x ↦
    ((Real.sqrt F_res : ℝ) : ℂ) *
      Complex.exp (((α * Real.sin (2 * Real.pi * (N : ℝ) * F_res * x) : ℝ) : ℂ) * Complex.I)
  let c : ℝ → ℝ → ℂ := fun α t ↦ (Set.Ico 0 T_sym).indicator (φ α) t
  have hφ_cont : ∀ α : ℝ, Continuous (φ α) := fun α ↦ by dsimp [φ]; fun_prop
  have hc_supp : ∀ (α : ℝ) (t : ℝ), t ∉ Set.Icc 0 T_sym → c α t = 0 := fun α t ht ↦
    Set.indicator_of_notMem (fun hm ↦ ht (Set.Ico_subset_Icc_self hm)) _
  have hc_per : ∀ (α : ℝ), ∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 Δ,
      c α (t + (n' : ℝ) * Δ) = c α t := fun α n' hn' t ht ↦ by
    rw [Finset.mem_range] at hn'
    have ht_mem : t ∈ Set.Ico 0 T_sym :=
      ⟨ht.1, ht.2.trans_le (div_le_self hT.le (by exact_mod_cast hN))⟩
    have hshift_mem : t + (n' : ℝ) * Δ ∈ Set.Ico 0 T_sym := by
      refine ⟨add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg _) hΔ.le), ?_⟩
      have h1 : ((n' : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hn'
      calc
        t + (n' : ℝ) * Δ < Δ + (n' : ℝ) * Δ := by linarith [ht.2]
        _ = ((n' : ℝ) + 1) * Δ := by ring
        _ ≤ (N : ℝ) * Δ := mul_le_mul_of_nonneg_right h1 hΔ.le
        _ = T_sym := mul_div_cancel₀ T_sym hN_pos.ne'
    dsimp [c, φ]
    rw [Set.indicator_of_mem hshift_mem, Set.indicator_of_mem ht_mem]
    have harg : 2 * Real.pi * (N : ℝ) * F_res * (t + (n' : ℝ) * Δ) =
        2 * Real.pi * (N : ℝ) * F_res * t + (n' : ℝ) * (2 * Real.pi) := by
      dsimp [Δ, T_sym]; field_simp [hF.ne', hN_pos.ne']
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hc_memLp : ∀ α : ℝ, MemLp (c α) 2 (volume : Measure ℝ) := fun α ↦ by
    have hdom : MemLp ((Set.Ico 0 T_sym).indicator (fun _ : ℝ ↦ Real.sqrt F_res)) 2 volume :=
      memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet _ (Or.inr (by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
    refine hdom.mono ((hφ_cont α).measurable.indicator measurableSet_Ico).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    dsimp [c, φ]
    by_cases ht : t ∈ Set.Ico 0 T_sym
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact le_abs_self _
    · simp [Set.indicator_of_notMem ht]
  have hc_energy : ∀ α : ℝ, l2Inner (c α) (c α) = 1 := fun α ↦ by
    rw [l2Inner_def]
    have hfun : (fun t : ℝ ↦ c α t * starRingEnd ℂ (c α t)) =
        (Set.Ico 0 T_sym).indicator (fun _ ↦ (F_res : ℂ)) := by
      ext t; dsimp [c, φ]
      by_cases ht : t ∈ Set.Ico 0 T_sym
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Complex.mul_conj', norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, Real.sq_sqrt hF.le]
      · simp [Set.indicator_of_notMem ht]
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const,
      Real.volume_real_Ico_of_le hT.le, sub_zero, Complex.real_smul, ← Complex.ofReal_mul]
    dsimp [T_sym]
    rw [one_div_mul_cancel hF.ne', Complex.ofReal_one]
  have hc_distinct : ∀ α β : ℝ, α ≠ β → ¬ (c α =ᵐ[volume] c β) := fun α β hne hae ↦ by
    have hae_Ioo : φ α =ᵐ[volume.restrict (Set.Ioo 0 T_sym)] φ β := by
      filter_upwards [ae_restrict_of_ae hae,
        ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T_sym))] with t ht hm
      have hIco : t ∈ Set.Ico 0 T_sym := ⟨hm.1.le, hm.2⟩
      simpa only [c, Set.indicator_of_mem hIco] using ht
    have hopen : Set.Ioo 0 T_sym ⊆ closure (interior (Set.Ioo 0 T_sym)) := by
      rw [isOpen_Ioo.interior_eq]; exact subset_closure
    have heqOn := Measure.eqOn_of_ae_eq hae_Ioo (hφ_cont α).continuousOn
      (hφ_cont β).continuousOn hopen
    let s₀ : ℝ := min (1 / 2) (1 / (|α - β| + 1))
    have hs₀_pos : 0 < s₀ :=
      lt_min (by norm_num) (one_div_pos.mpr (by linarith [abs_nonneg (α - β)]))
    have hs₀_le_half : s₀ ≤ 1 / 2 := min_le_left _ _
    let ω : ℝ := 2 * Real.pi * (N : ℝ) * F_res
    have hω_pos : 0 < ω :=
      mul_pos (mul_pos (by linarith [Real.two_le_pi]) hN_pos) hF
    let t₀ : ℝ := Real.arcsin s₀ / ω
    have ht₀_pos : 0 < t₀ := div_pos (Real.arcsin_pos.mpr hs₀_pos) hω_pos
    have ht₀_lt : t₀ < T_sym := by
      have harc : Real.arcsin s₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s₀
      have h1 : Real.arcsin s₀ < 2 * Real.pi * (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [Real.two_le_pi]
      rw [div_lt_iff₀ hω_pos]
      calc
        Real.arcsin s₀ < 2 * Real.pi * (N : ℝ) := h1
        _ = T_sym * ω := by dsimp [T_sym, ω]; field_simp [hF.ne']
    have hval := heqOn ⟨ht₀_pos, ht₀_lt⟩
    dsimp [φ] at hval
    have hsin : Real.sin (2 * Real.pi * (N : ℝ) * F_res * t₀) = s₀ := by
      rw [show 2 * Real.pi * (N : ℝ) * F_res * t₀ = Real.arcsin s₀ by
        dsimp [t₀, ω]; exact mul_div_cancel₀ _ hω_pos.ne']
      exact Real.sin_arcsin (by linarith) (by linarith)
    rw [hsin] at hval
    have hexp_eq := mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hF).ne') hval
    have hdiv : Complex.exp ((((α - β) * s₀ : ℝ) : ℂ) * Complex.I) = 1 := by
      have hsplit : Complex.exp (((α * s₀ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((((α - β) * s₀ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((β * s₀ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsub :
          (Complex.exp ((((α - β) * s₀ : ℝ) : ℂ) * Complex.I) - 1) *
            Complex.exp (((β * s₀ : ℝ) : ℂ) * Complex.I) = 0 := by
        rw [sub_mul, one_mul, ← hsplit, hexp_eq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (Complex.exp_ne_zero _))
    rcases Complex.exp_eq_one_iff.mp hdiv with ⟨k, hk⟩
    have hreal : (α - β) * s₀ = (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using congrArg Complex.im hk
    have habs_lt : |(α - β) * s₀| < 1 := by
      rw [abs_mul, abs_of_pos hs₀_pos]
      have hpos : 0 < |α - β| + 1 := by linarith [abs_nonneg (α - β)]
      calc
        |α - β| * s₀ ≤ |α - β| * (1 / (|α - β| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ < (|α - β| + 1) * (1 / (|α - β| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (one_div_pos.mpr hpos)
        _ = 1 := mul_one_div_cancel hpos.ne'
    by_cases hk0 : k = 0
    · subst hk0; simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hreal
      exact hne (sub_eq_zero.mp (hreal.resolve_right hs₀_pos.ne'))
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hge : 1 < |(α - β) * s₀| := by
        rw [hreal, abs_mul, abs_of_pos (by linarith [Real.two_le_pi] : 0 < 2 * Real.pi)]
        nlinarith [Real.two_le_pi]
      linarith
  refine ⟨c, hc_distinct, fun α β h ↦ by by_contra hne; exact hc_distinct α β hne (by rw [h]),
    fun α ↦ ⟨hc_supp α, hc_per α, hc_memLp α, hc_energy α, fun n hn ↦ ?_⟩⟩
  exact crossAmbiguity_zero_delay_of_subperiod_periodic hF hN (hc_supp α) (hc_per α)
    (integrable_mul_conj_of_memLp (hc_memLp α) (hc_memLp α)) (hc_energy α) hn

/-- For $\mathcal{F} > 0$, the rectangular pulse $\Pi_{1/\mathcal{F}}$ achieves frequency-domain
orthogonality $\langle g_{m,n}, g_{m,n'} \rangle = \delta(n - n')$ at any fixed symbol index
$m \in \mathbb{Z}$ across all subcarriers $n, n' \in \mathbb{Z}$. -/
theorem l2Inner_whShift_same_time_rectPulse
    {F_res : ℝ} (hF : 0 < F_res) (T_res : ℝ) (m n n' : ℤ) :
    l2Inner (whShift (rectPulse (1 / F_res)) T_res F_res m n)
        (whShift (rectPulse (1 / F_res)) T_res F_res m n') =
      kroneckerDelta (n - n') := by
  rw [l2Inner_whShift_self_eq_crossAmbiguity]
  simp only [sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, crossAmbiguity_rectPulse_zero_delay hF,
    kroneckerDelta_sub_comm n n']

/-- When a unit-energy pulse $g$ supported on $[0, 1/\mathcal{F}]$ is periodic with sub-period
$(1/\mathcal{F})/N$ across the $N$ sub-intervals, it achieves frequency-domain orthogonality
$\langle g_{m,n}, g_{m,n'} \rangle = \delta(n - n')$ at any fixed symbol index $m \in \mathbb{Z}$
for all subcarriers $n, n' \in \mathbb{Z}_N$. -/
theorem l2Inner_whShift_same_time_of_subperiod_periodic
    {g : ℝ → ℂ} {F_res : ℝ} {N : ℕ} (hF : 0 < F_res) (hN : 1 ≤ N)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g t = 0)
    (hper : ∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
      g (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = g t)
    (hint : Integrable (fun t : ℝ ↦ g t * starRingEnd ℂ (g t)) volume)
    (henergy : l2Inner g g = 1)
    (T_res : ℝ) (m : ℤ) {n n' : ℤ} (hn : n ∈ indexSet N) (hn' : n' ∈ indexSet N) :
    l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m n') =
      kroneckerDelta (n - n') := by
  rw [mem_indexSet] at hn hn'
  have hdiff : |n' - n| ≤ (N : ℤ) - 1 := by rw [abs_le]; omega
  rw [l2Inner_whShift_self_eq_crossAmbiguity]
  simp only [sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]
  rw [crossAmbiguity_zero_delay_of_subperiod_periodic hF hN hsupp hper hint henergy hdiff,
    kroneckerDelta_sub_comm n n']

/-! ### Section IV-C: Orthogonality with Respect to Time Resolution $\mathcal{T}$ -/

/-- Any unit-energy pulse $g$ supported in $[0, T_g]$ with $T_g \le \mathcal{T}$ satisfies
$\mathcal{A}_{g,g}(m\mathcal{T}, 0) = \delta(m)$ for all $m \in \mathbb{Z}$. -/
theorem crossAmbiguity_zero_doppler_of_isolated
    {g : ℝ → ℂ} {T_g T_res : ℝ} (hle : T_g ≤ T_res)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_g → g t = 0)
    (henergy : l2Inner g g = 1) (m : ℤ) :
    crossAmbiguity g g ((m : ℝ) * T_res) 0 = kroneckerDelta m := by
  by_cases hm : m = 0
  · subst hm; simpa using henergy
  · rw [kroneckerDelta_of_ne hm, crossAmbiguity_zero_doppler_eq_l2Inner, l2Inner_def]
    have hsub : {t : ℝ | g t * starRingEnd ℂ (g (t - (m : ℝ) * T_res)) ≠ 0} ⊆ {0, T_g} :=
      fun t ht ↦ by
        change g t * starRingEnd ℂ (g (t - (m : ℝ) * T_res)) ≠ 0 at ht
        by_cases ht1 : t ∈ Set.Icc 0 T_g
        · by_cases ht2 : t - (m : ℝ) * T_res ∈ Set.Icc 0 T_g
          · rw [Set.mem_Icc] at ht1 ht2
            have hTg_nonneg : 0 ≤ T_g := ht1.1.trans ht1.2
            have hT_nonneg : 0 ≤ T_res := hTg_nonneg.trans hle
            rcases lt_or_gt_of_ne hm with hlt | hgt
            · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              have h1 : T_res ≤ -(m : ℝ) * T_res := by nlinarith
              exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
            · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
              have h1 : T_res ≤ (m : ℝ) * T_res := by nlinarith
              exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))
          · exact (ht (by rw [hsupp _ ht2, map_zero, mul_zero])).elim
        · exact (ht (by rw [hsupp t ht1, zero_mul])).elim
    have hmeas0 : volume ({0, T_g} : Set ℝ) = 0 :=
      ((Set.finite_singleton T_g).insert 0).measure_zero volume
    refine integral_eq_zero_of_ae (Filter.eventually_iff_exists_mem.mpr
      ⟨({0, T_g} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simpa using hmeas0), fun t ht ↦ ?_⟩)
    by_contra hne; exact ht (hsub hne)

/-- Any unit-energy pulse $g$ supported in $[0, T_g]$ with $T_g \le \mathcal{T}$ achieves temporal
orthogonality $\langle g_{m,n}, g_{m',n} \rangle = \delta(m - m')$ on any fixed subcarrier
$n \in \mathbb{Z}$ across all $m, m' \in \mathbb{Z}$. -/
theorem l2Inner_whShift_same_freq_of_isolated
    {g : ℝ → ℂ} {T_g T_res F_res : ℝ} (hle : T_g ≤ T_res)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_g → g t = 0)
    (henergy : l2Inner g g = 1) (m m' n : ℤ) :
    l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n) =
      kroneckerDelta (m - m') := by
  rw [l2Inner_whShift_self_eq_crossAmbiguity]
  simp only [sub_self, Int.cast_zero, zero_mul]
  rw [crossAmbiguity_zero_doppler_of_isolated hle hsupp henergy (m' - m),
    kroneckerDelta_sub_comm m m']
  by_cases h : m' - m = 0
  · rw [h, kroneckerDelta_zero]; simp
  · rw [kroneckerDelta_of_ne h, zero_mul]

private lemma l2Inner_whShift_same_freq_of_crossAmbiguity
    {g : ℝ → ℂ} {T_res F_res : ℝ} {m m' n : ℤ}
    (hca : crossAmbiguity g g (((m' - m : ℤ) : ℝ) * T_res) 0 = kroneckerDelta (m' - m)) :
    l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n) =
      kroneckerDelta (m - m') := by
  rw [l2Inner_whShift_self_eq_crossAmbiguity]
  simp only [sub_self, Int.cast_zero, zero_mul, hca, kroneckerDelta_sub_comm m m']
  by_cases h : m' - m = 0
  · rw [h, kroneckerDelta_zero]; simp
  · rw [kroneckerDelta_of_ne h, zero_mul]

private lemma subpulse_shift_index_ne_zero {M : ℕ} (hM : 1 ≤ M) {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂ ∨ m ≠ 0) :
    m + ((n₂ : ℤ) - (n₁ : ℤ)) * (M : ℤ) ≠ 0 := by
  rw [abs_le] at hm
  have hM_int : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  rcases eq_or_ne n₁ n₂ with rfl | h12
  · rcases hne with h12 | hm0
    · exact (h12 rfl).elim
    · simpa using hm0
  · rcases lt_or_gt_of_ne h12 with hlt | hgt
    · have hge : (M : ℤ) ≤ ((n₂ : ℤ) - (n₁ : ℤ)) * (M : ℤ) :=
        le_mul_of_one_le_left (by omega) (by omega)
      omega
    · have hle : ((n₂ : ℤ) - (n₁ : ℤ)) * (M : ℤ) ≤ -(M : ℤ) := by
        have : (n₂ : ℤ) - (n₁ : ℤ) ≤ -1 := by omega
        nlinarith
      omega

private lemma subpulse_mul_shift_ae_eq_zero_of_ne
    {N_sub M : ℕ} {b : ℕ → ℝ → ℂ} {T_res : ℝ} (hM : 1 ≤ M) (hT : 0 < T_res)
    (hsupp : ∀ n' ∈ Finset.range N_sub, ∀ t : ℝ, t ∉ Set.Icc 0 T_res → b n' t = 0)
    {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1)
    {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Finset.range N_sub) (hn₂ : n₂ ∈ Finset.range N_sub)
    (hne : n₁ ≠ n₂ ∨ m ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
      starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res)) = 0 := by
  set a₀ : ℝ := (n₁ : ℝ) * (M : ℝ) * T_res
  set a₁ : ℝ := (n₁ : ℝ) * (M : ℝ) * T_res + T_res
  have hsub : {t : ℝ | b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
      starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res)) ≠ 0} ⊆ {a₀, a₁} :=
    fun t ht ↦ by
      change b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
        starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res)) ≠ 0 at ht
      by_cases ht1 : t - (n₁ : ℝ) * (M : ℝ) * T_res ∈ Set.Icc 0 T_res
      · by_cases ht2 : t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res ∈ Set.Icc 0 T_res
        · rw [Set.mem_Icc] at ht1 ht2
          let k : ℤ := m + ((n₂ : ℤ) - (n₁ : ℤ)) * (M : ℤ)
          have hknz : k ≠ 0 := subpulse_shift_index_ne_zero hM hm hne
          have hdiff : (t - (n₁ : ℝ) * (M : ℝ) * T_res) -
              (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res) = (k : ℝ) * T_res := by
            dsimp [k]; push_cast; ring
          rcases lt_or_gt_of_ne hknz with hlt | hgt
          · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            have h1 : T_res ≤ -(k : ℝ) * T_res := by nlinarith
            exact Set.mem_insert_iff.mpr (Or.inl (by dsimp [a₀]; linarith))
          · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
            have h1 : T_res ≤ (k : ℝ) * T_res := by nlinarith
            exact Set.mem_insert_iff.mpr
              (Or.inr (Set.mem_singleton_iff.mpr (by dsimp [a₁]; linarith)))
        · exact (ht (by rw [hsupp n₂ hn₂ _ ht2, map_zero, mul_zero])).elim
      · exact (ht (by rw [hsupp n₁ hn₁ _ ht1, zero_mul])).elim
  have hmeas0 : volume ({a₀, a₁} : Set ℝ) = 0 :=
    ((Set.finite_singleton a₁).insert a₀).measure_zero volume
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨({a₀, a₁} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simpa using hmeas0), fun t ht ↦ ?_⟩
  by_contra hnz; exact ht (hsub hnz)

private lemma ae_finset_sum_eq_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, ∀ᵐ t : ℝ ∂volume, f i t = 0) :
    ∀ᵐ t : ℝ ∂volume, ∑ i ∈ s, f i t = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ ↦ by simp
  | @insert a s ha ih =>
    filter_upwards [hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with t h1 h2
    rw [Finset.sum_insert ha, h1, h2, add_zero]

/-- A pulse formed by $N_{\mathrm{sub}}$ sub-pulses $b_{\dot{n}}$ temporally spaced by
$M\mathcal{T}$, each supported in $[0, \mathcal{T}]$ with total energy
$\sum_{\dot{n}=0}^{N_{\mathrm{sub}}-1} \langle b_{\dot{n}}, b_{\dot{n}} \rangle = 1$, satisfies
$\mathcal{A}_{g,g}(m\mathcal{T}, 0) = \delta(m)$ for all $|m| \le M - 1$. -/
theorem crossAmbiguity_zero_doppler_of_isolated_subpulses
    {N_sub M : ℕ} {b : ℕ → ℝ → ℂ} {T_res : ℝ} (hM : 1 ≤ M) (hT : 0 < T_res)
    (hsupp : ∀ n' ∈ Finset.range N_sub, ∀ t : ℝ, t ∉ Set.Icc 0 T_res → b n' t = 0)
    (hint : ∀ n' ∈ Finset.range N_sub,
      Integrable (fun t : ℝ ↦ b n' t * starRingEnd ℂ (b n' t)) volume)
    (henergy : (∑ n' ∈ Finset.range N_sub, l2Inner (b n') (b n')) = 1)
    {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1) :
    crossAmbiguity
      (fun t ↦ ∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res))
      (fun t ↦ ∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res))
      ((m : ℝ) * T_res) 0 = kroneckerDelta m := by
  rw [crossAmbiguity_zero_doppler_eq_l2Inner, l2Inner_def]
  by_cases hm0 : m = 0
  · subst hm0
    have hdiag_ae :
        (fun t : ℝ ↦
          (∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res)) *
            starRingEnd ℂ
              (∑ n' ∈ Finset.range N_sub,
                b n' (t - ((0 : ℤ) : ℝ) * T_res - (n' : ℝ) * (M : ℝ) * T_res))) =ᵐ[volume]
        fun t : ℝ ↦ ∑ n' ∈ Finset.range N_sub,
          b n' (t - (n' : ℝ) * (M : ℝ) * T_res) *
            starRingEnd ℂ (b n' (t - (n' : ℝ) * (M : ℝ) * T_res)) := by
      have hdiff_zero := ae_finset_sum_eq_zero (Finset.range N_sub) fun n₁ hn₁ ↦
        ae_finset_sum_eq_zero ((Finset.range N_sub).erase n₁) fun n₂ hn₂ ↦
          subpulse_mul_shift_ae_eq_zero_of_ne hM hT hsupp hm hn₁
            (Finset.mem_of_mem_erase hn₂) (Or.inl (Finset.ne_of_mem_erase hn₂).symm)
      filter_upwards [hdiff_zero] with t ht
      have hsplit :
          (∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res)) *
              starRingEnd ℂ (∑ n' ∈ Finset.range N_sub,
                b n' (t - ((0 : ℤ) : ℝ) * T_res - (n' : ℝ) * (M : ℝ) * T_res)) =
            (∑ n₁ ∈ Finset.range N_sub,
              b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
                starRingEnd ℂ (b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res))) +
            (∑ n₁ ∈ Finset.range N_sub, ∑ n₂ ∈ (Finset.range N_sub).erase n₁,
              b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
                starRingEnd ℂ
                  (b n₂ (t - ((0 : ℤ) : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res))) := by
        rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hn₁]; simp
      rw [hsplit, ht, add_zero]
    rw [integral_congr_ae hdiag_ae, integral_finsetSum _ (fun n' hn' ↦
      (hint n' hn').comp_sub_right ((n' : ℝ) * (M : ℝ) * T_res))]
    have hshift : ∀ n' ∈ Finset.range N_sub,
        (∫ t : ℝ, b n' (t - (n' : ℝ) * (M : ℝ) * T_res) *
          starRingEnd ℂ (b n' (t - (n' : ℝ) * (M : ℝ) * T_res))) =
        l2Inner (b n') (b n') := fun n' _ ↦ by
      rw [l2Inner_def]
      exact integral_sub_right_eq_self
        (fun t : ℝ ↦ b n' t * starRingEnd ℂ (b n' t)) ((n' : ℝ) * (M : ℝ) * T_res)
    rw [Finset.sum_congr rfl hshift, henergy, kroneckerDelta_zero]
  · rw [kroneckerDelta_of_ne hm0]
    have hzero_ae :
        (fun t : ℝ ↦
          (∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res)) *
            starRingEnd ℂ (∑ n' ∈ Finset.range N_sub,
              b n' (t - (m : ℝ) * T_res - (n' : ℝ) * (M : ℝ) * T_res))) =ᵐ[volume] 0 := by
      have hsum := ae_finset_sum_eq_zero (Finset.range N_sub) fun n₁ hn₁ ↦
        ae_finset_sum_eq_zero (Finset.range N_sub) fun n₂ hn₂ ↦
          subpulse_mul_shift_ae_eq_zero_of_ne hM hT hsupp hm hn₁ hn₂ (Or.inr hm0)
      filter_upwards [hsum] with t ht
      change (∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res)) *
          starRingEnd ℂ (∑ n' ∈ Finset.range N_sub,
            b n' (t - (m : ℝ) * T_res - (n' : ℝ) * (M : ℝ) * T_res)) = 0
      rw [map_sum, Finset.sum_mul]
      simpa only [Finset.mul_sum] using ht
    exact integral_eq_zero_of_ae hzero_ae

/-- A pulse formed by $N_{\mathrm{sub}}$ sub-pulses $b_{\dot{n}}$ temporally spaced by
$M\mathcal{T}$, each supported in $[0, \mathcal{T}]$ with total energy
$\sum_{\dot{n}=0}^{N_{\mathrm{sub}}-1} \langle b_{\dot{n}}, b_{\dot{n}} \rangle = 1$,
achieves temporal orthogonality $\langle g_{m,n}, g_{m',n} \rangle = \delta(m - m')$ on any
fixed subcarrier $n \in \mathbb{Z}$ for all $m, m' \in \mathbb{Z}_M$. -/
theorem l2Inner_whShift_same_freq_of_isolated_subpulses
    {N_sub M : ℕ} {b : ℕ → ℝ → ℂ} {T_res : ℝ} (hM : 1 ≤ M) (hT : 0 < T_res)
    (hsupp : ∀ n' ∈ Finset.range N_sub, ∀ t : ℝ, t ∉ Set.Icc 0 T_res → b n' t = 0)
    (hint : ∀ n' ∈ Finset.range N_sub,
      Integrable (fun t : ℝ ↦ b n' t * starRingEnd ℂ (b n' t)) volume)
    (henergy : (∑ n' ∈ Finset.range N_sub, l2Inner (b n') (b n')) = 1)
    (F_res : ℝ) {m m' : ℤ} (hm : m ∈ indexSet M) (hm' : m' ∈ indexSet M) (n : ℤ) :
    l2Inner
      (whShift (fun t ↦ ∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res))
        T_res F_res m n)
      (whShift (fun t ↦ ∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res))
        T_res F_res m' n) =
      kroneckerDelta (m - m') := by
  rw [mem_indexSet] at hm hm'
  exact l2Inner_whShift_same_freq_of_crossAmbiguity
    (crossAmbiguity_zero_doppler_of_isolated_subpulses hM hT hsupp hint henergy
      (by rw [abs_le]; omega))

/-- Any unit-energy square-root Nyquist pulse $a$ for symbol interval $\mathcal{T}$ satisfies
$\mathcal{A}_{a,a}(m\mathcal{T}, 0) = \delta(m)$ for all $m \in \mathbb{Z}$. -/
theorem IsSrnPulse.crossAmbiguity_zero_doppler
    {a : ℝ → ℂ} {T_res : ℝ} (ha : IsSrnPulse a T_res 1) (m : ℤ) :
    crossAmbiguity a a ((m : ℝ) * T_res) 0 = kroneckerDelta m := by
  rw [isSrnPulse_def] at ha
  rw [crossAmbiguity_zero_doppler_eq_l2Inner, ha m, one_mul]

/-- Any unit-energy square-root Nyquist pulse $a$ for symbol interval $\mathcal{T}$ achieves
temporal orthogonality $\langle a_{m,n}, a_{m',n} \rangle = \delta(m - m')$ on any fixed
subcarrier $n \in \mathbb{Z}$ across all $m, m' \in \mathbb{Z}$. -/
theorem IsSrnPulse.l2Inner_whShift_same_freq
    {a : ℝ → ℂ} {T_res : ℝ} (ha : IsSrnPulse a T_res 1) (F_res : ℝ) (m m' n : ℤ) :
    l2Inner (whShift a T_res F_res m n) (whShift a T_res F_res m' n) =
      kroneckerDelta (m - m') :=
  l2Inner_whShift_same_freq_of_crossAmbiguity (ha.crossAmbiguity_zero_doppler (m' - m))

private theorem crossAmbiguity_zero_doppler_of_srn_subpulses
    {N_sub M : ℕ} {b : ℕ → ℝ → ℂ} {E : ℕ → ℂ} {T_res : ℝ} (hM : 1 ≤ M)
    (hb : ∀ n' ∈ Finset.range N_sub, MemLp (b n') 2 (volume : Measure ℝ))
    (hsrn : ∀ n' ∈ Finset.range N_sub, IsSrnPulse (b n') T_res (E n'))
    (horth : ∀ n₁ ∈ Finset.range N_sub, ∀ n₂ ∈ Finset.range N_sub, n₁ ≠ n₂ →
      ∀ k : ℤ, k ≠ 0 → l2Inner (b n₁) (fun t ↦ b n₂ (t - (k : ℝ) * T_res)) = 0)
    (henergy : (∑ n' ∈ Finset.range N_sub, E n') = 1)
    {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1) :
    crossAmbiguity
      (fun t ↦ ∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res))
      (fun t ↦ ∑ n' ∈ Finset.range N_sub, b n' (t - (n' : ℝ) * (M : ℝ) * T_res))
      ((m : ℝ) * T_res) 0 = kroneckerDelta m := by
  rw [crossAmbiguity_zero_doppler_eq_l2Inner, l2Inner_def]
  have hshift_memLp : ∀ n' ∈ Finset.range N_sub, ∀ s : ℝ,
      MemLp (fun t : ℝ ↦ b n' (t - s)) 2 (volume : Measure ℝ) := fun n' hn' s ↦
    (hb n' hn').comp_measurePreserving (measurePreserving_sub_right volume s)
  have hpair_int : ∀ n₁ ∈ Finset.range N_sub, ∀ n₂ ∈ Finset.range N_sub,
      Integrable (fun t : ℝ ↦
        b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
          starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res))) volume :=
    fun n₁ hn₁ n₂ hn₂ ↦
      (integrable_mul_conj_of_memLp
        (hshift_memLp n₁ hn₁ ((n₁ : ℝ) * (M : ℝ) * T_res))
        (hshift_memLp n₂ hn₂ ((m : ℝ) * T_res + (n₂ : ℝ) * (M : ℝ) * T_res))).congr
        (.of_forall fun t ↦ by dsimp only; rw [sub_sub])
  have hexpand : ∀ t : ℝ,
      (∑ n₁ ∈ Finset.range N_sub, b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res)) *
        starRingEnd ℂ
          (∑ n₂ ∈ Finset.range N_sub,
            b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res)) =
      ∑ n₁ ∈ Finset.range N_sub, ∑ n₂ ∈ Finset.range N_sub,
        b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
          starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res)) := fun t ↦ by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun n₁ hn₁ ↦
    integrable_finsetSum _ (fun n₂ hn₂ ↦ hpair_int n₁ hn₁ n₂ hn₂))]
  have hrow : ∀ n₁ ∈ Finset.range N_sub,
      (∫ t : ℝ, ∑ n₂ ∈ Finset.range N_sub,
        b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
          starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res))) =
      E n₁ * kroneckerDelta m := fun n₁ hn₁ ↦ by
    rw [integral_finsetSum _ (fun n₂ hn₂ ↦ hpair_int n₁ hn₁ n₂ hn₂), Finset.sum_eq_single n₁]
    · rw [← integral_add_right_eq_self
        (fun t : ℝ ↦ b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
          starRingEnd ℂ (b n₁ (t - (m : ℝ) * T_res - (n₁ : ℝ) * (M : ℝ) * T_res)))
        ((n₁ : ℝ) * (M : ℝ) * T_res)]
      have hcongr :
          (∫ t : ℝ,
            b n₁ (t + (n₁ : ℝ) * (M : ℝ) * T_res - (n₁ : ℝ) * (M : ℝ) * T_res) *
               starRingEnd ℂ
                (b n₁ (t + (n₁ : ℝ) * (M : ℝ) * T_res - (m : ℝ) * T_res -
                  (n₁ : ℝ) * (M : ℝ) * T_res))) =
          l2Inner (b n₁) (fun t ↦ b n₁ (t - (m : ℝ) * T_res)) := by
        rw [l2Inner_def]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        congr 1
        · rw [add_sub_cancel_right]
        · congr 2; ring
      have hsrn1 := hsrn n₁ hn₁
      rw [isSrnPulse_def] at hsrn1
      rw [hcongr, hsrn1 m]
    · intro n₂ hn₂ hne
      let k : ℤ := m + ((n₂ : ℤ) - (n₁ : ℤ)) * (M : ℤ)
      have hk_ne : k ≠ 0 := subpulse_shift_index_ne_zero hM hm (Or.inl hne.symm)
      rw [← integral_add_right_eq_self
        (fun t : ℝ ↦ b n₁ (t - (n₁ : ℝ) * (M : ℝ) * T_res) *
          starRingEnd ℂ (b n₂ (t - (m : ℝ) * T_res - (n₂ : ℝ) * (M : ℝ) * T_res)))
        ((n₁ : ℝ) * (M : ℝ) * T_res)]
      have hcongr :
          (∫ t : ℝ,
            b n₁ (t + (n₁ : ℝ) * (M : ℝ) * T_res - (n₁ : ℝ) * (M : ℝ) * T_res) *
              starRingEnd ℂ
                (b n₂ (t + (n₁ : ℝ) * (M : ℝ) * T_res - (m : ℝ) * T_res -
                  (n₂ : ℝ) * (M : ℝ) * T_res))) =
          l2Inner (b n₁) (fun t ↦ b n₂ (t - (k : ℝ) * T_res)) := by
        rw [l2Inner_def]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        congr 1
        · rw [add_sub_cancel_right]
        · congr 2; dsimp [k]; push_cast; ring
      rw [hcongr, horth n₁ hn₁ n₂ hn₂ hne.symm k hk_ne]
    · intro hn₁_not; exact (hn₁_not hn₁).elim
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, henergy, one_mul]

/-- A pulse formed by $N_{\mathrm{sub}}$ scaled translates $c_{\dot{n}} a(t - \dot{n} M\mathcal{T})$
of a single unit-energy square-integrable SRN pulse $a$ of arbitrary duration with
$\sum_{\dot{n}=0}^{N_{\mathrm{sub}}-1} \|c_{\dot{n}}\|^2 = 1$ satisfies
$\mathcal{A}_{g,g}(m\mathcal{T}, 0) = \delta(m)$ for all $|m| \le M - 1$. -/
theorem crossAmbiguity_zero_doppler_of_scaled_srn_subpulses
    {N_sub M : ℕ} {a : ℝ → ℂ} {c : ℕ → ℂ} {T_res : ℝ} (hM : 1 ≤ M)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a T_res 1)
    (hc_norm : (∑ n' ∈ Finset.range N_sub, ‖c n'‖ ^ 2) = 1)
    {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1) :
    crossAmbiguity
      (fun t ↦ ∑ n' ∈ Finset.range N_sub, c n' * a (t - (n' : ℝ) * (M : ℝ) * T_res))
      (fun t ↦ ∑ n' ∈ Finset.range N_sub, c n' * a (t - (n' : ℝ) * (M : ℝ) * T_res))
      ((m : ℝ) * T_res) 0 = kroneckerDelta m := by
  rw [isSrnPulse_def] at ha_srn
  have hscaled_inner : ∀ (n₁ n₂ : ℕ) (k : ℤ),
      l2Inner (fun t ↦ c n₁ * a t) (fun t ↦ c n₂ * a (t - (k : ℝ) * T_res)) =
        (c n₁ * starRingEnd ℂ (c n₂)) * l2Inner a (fun t ↦ a (t - (k : ℝ) * T_res)) :=
    fun n₁ n₂ k ↦ by
      rw [l2Inner_def, l2Inner_def, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp only [map_mul]; ring)
  refine crossAmbiguity_zero_doppler_of_srn_subpulses
    (b := fun n' t ↦ c n' * a t) (E := fun n' ↦ ((‖c n'‖ ^ 2 : ℝ) : ℂ)) hM
    (fun n' _ ↦ ha_lp.const_mul (c n'))
    (fun n' _ ↦ (isSrnPulse_def _ _ _).mpr fun k ↦ by
      rw [hscaled_inner, ha_srn k, one_mul, Complex.mul_conj', ← Complex.ofReal_pow])
    (fun n₁ _ n₂ _ _ k hk ↦ by
      rw [hscaled_inner, ha_srn k, kroneckerDelta_of_ne hk, mul_zero, mul_zero])
    ?_ hm
  rw [← Complex.ofReal_sum, hc_norm, Complex.ofReal_one]

/-- A pulse formed by $N_{\mathrm{sub}}$ scaled translates $c_{\dot{n}} a(t - \dot{n} M\mathcal{T})$
of a single unit-energy square-integrable SRN pulse $a$ of arbitrary duration with
$\sum_{\dot{n}=0}^{N_{\mathrm{sub}}-1} \|c_{\dot{n}}\|^2 = 1$ achieves temporal orthogonality
$\langle g_{m,n}, g_{m',n} \rangle = \delta(m - m')$ on any fixed subcarrier $n \in \mathbb{Z}$
for all $m, m' \in \mathbb{Z}_M$. -/
theorem l2Inner_whShift_same_freq_of_scaled_srn_subpulses
    {N_sub M : ℕ} {a : ℝ → ℂ} {c : ℕ → ℂ} {T_res : ℝ} (hM : 1 ≤ M)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a T_res 1)
    (hc_norm : (∑ n' ∈ Finset.range N_sub, ‖c n'‖ ^ 2) = 1)
    (F_res : ℝ) {m m' : ℤ} (hm : m ∈ indexSet M) (hm' : m' ∈ indexSet M) (n : ℤ) :
    l2Inner
      (whShift (fun t ↦ ∑ n' ∈ Finset.range N_sub, c n' * a (t - (n' : ℝ) * (M : ℝ) * T_res))
        T_res F_res m n)
      (whShift (fun t ↦ ∑ n' ∈ Finset.range N_sub, c n' * a (t - (n' : ℝ) * (M : ℝ) * T_res))
        T_res F_res m' n) =
      kroneckerDelta (m - m') := by
  rw [mem_indexSet] at hm hm'
  exact l2Inner_whShift_same_freq_of_crossAmbiguity
    (crossAmbiguity_zero_doppler_of_scaled_srn_subpulses hM ha_lp ha_srn hc_norm
      (by rw [abs_le]; omega))

/-- A pulse $u(t) = \sum_{\dot{n}=0}^{N-1} a(t - \dot{n} M\mathcal{T})$ formed by $N$ identical
square-integrable SRN sub-pulses $a$ of energy $1/N$ and unrestricted duration for symbol interval
$\mathcal{T}$ satisfies $\mathcal{A}_{u,u}(m\mathcal{T}, 0) = \delta(m)$ for all $|m| \le M - 1$. -/
theorem crossAmbiguity_ddop_zero_doppler
    {M N : ℕ} {a : ℝ → ℂ} {T_res : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a T_res (1 / (N : ℂ)))
    {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1) :
    crossAmbiguity (ddop a ((M : ℝ) * T_res) N) (ddop a ((M : ℝ) * T_res) N)
      ((m : ℝ) * T_res) 0 = kroneckerDelta m := by
  have hddop : ddop a ((M : ℝ) * T_res) N =
      fun t ↦ ∑ n' ∈ Finset.range N, a (t - (n' : ℝ) * (M : ℝ) * T_res) := by
    ext t; rw [ddop_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg a (by ring)
  rw [hddop]
  have hsrn_iff := (isSrnPulse_def _ _ _).mp ha_srn
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine crossAmbiguity_zero_doppler_of_srn_subpulses
    (b := fun _ ↦ a) (E := fun _ ↦ 1 / (N : ℂ)) hM
    (fun _ _ ↦ ha_lp) (fun _ _ ↦ ha_srn)
    (fun _ _ _ _ _ k hk ↦ by rw [hsrn_iff k, kroneckerDelta_of_ne hk, mul_zero])
    ?_ hm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hN_ne]

/-- Specialization of zero-Doppler SRN sub-pulse orthogonality to the DDOP
$u(t) = \sum_{\dot{n}=0}^{N-1} a(t - \dot{n}T)$ at $\mathcal{T} = T / M$ for an SRN sub-pulse $a$
of energy $1 / N$ and arbitrary duration: $\mathcal{A}_{u,u}(m\frac{T}{M}, 0) = \delta(m)$ for all
$|m| \le M - 1$. -/
theorem crossAmbiguity_ddop_zero_doppler_div
    {M N : ℕ} {a : ℝ → ℂ} {T : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1) :
    crossAmbiguity (ddop a T N) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) 0 = kroneckerDelta m := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_eq : (M : ℝ) * (T / (M : ℝ)) = T := mul_div_cancel₀ T hM_ne
  simpa only [hT_eq] using crossAmbiguity_ddop_zero_doppler hM hN ha_lp ha_srn hm

/-- A pulse $u(t) = \sum_{\dot{n}=0}^{N-1} a(t - \dot{n} M\mathcal{T})$ formed by $N$ identical
square-integrable SRN sub-pulses $a$ of energy $1/N$ and unrestricted duration achieves temporal
orthogonality $\langle u_{m,n}, u_{m',n} \rangle = \delta(m - m')$ on any fixed subcarrier
$n \in \mathbb{Z}$ for all $m, m' \in \mathbb{Z}_M$. -/
theorem l2Inner_whShift_same_freq_ddop
    {M N : ℕ} {a : ℝ → ℂ} {T_res : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a T_res (1 / (N : ℂ)))
    (F_res : ℝ) {m m' : ℤ} (hm : m ∈ indexSet M) (hm' : m' ∈ indexSet M) (n : ℤ) :
    l2Inner
      (whShift (ddop a ((M : ℝ) * T_res) N) T_res F_res m n)
      (whShift (ddop a ((M : ℝ) * T_res) N) T_res F_res m' n) =
      kroneckerDelta (m - m') := by
  rw [mem_indexSet] at hm hm'
  exact l2Inner_whShift_same_freq_of_crossAmbiguity
    (crossAmbiguity_ddop_zero_doppler hM hN ha_lp ha_srn (by rw [abs_le]; omega))

private lemma ddop_add_shift_eq_subperiod_cell
    {a : ℝ → ℂ} {T T_a : ℝ} {N D N_sub : ℕ}
    (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T) (hN_sub : N + D ≤ N_sub)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {n' : ℕ} (hn' : n' ∈ Finset.range N) {s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    ddop a T N_sub (s + (n' : ℝ) * T + (D : ℝ) * T) =
      ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, a (s - (r : ℝ) * T) := by
  rw [Finset.mem_range] at hn'
  rw [ddop_apply]
  have hbij :
      (∑ k ∈ Finset.range N_sub, a (s + (n' : ℝ) * T + (D : ℝ) * T - (k : ℝ) * T)) =
        ∑ r ∈ Finset.Icc (-(D : ℤ) - (n' : ℤ)) ((N_sub : ℤ) - 1 - (D : ℤ) - (n' : ℤ)),
          a (s - (r : ℝ) * T) := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - (D : ℤ) - (n' : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      refine ⟨(r + (D : ℤ) + (n' : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; refine congrArg a ?_; push_cast; ring
  rw [hbij]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr hr_not
    rw [Finset.mem_Icc] at hr hr_not
    refine hsupp _ fun hmem ↦ ?_
    have hcases : r ≤ -(D : ℤ) - 1 ∨ 1 ≤ r := by omega
    rcases hcases with hr_lo | hr_hi
    · have hr_real : (r : ℝ) ≤ -(D : ℝ) - 1 := by exact_mod_cast hr_lo
      have hmul : (r : ℝ) * T ≤ (-(D : ℝ) - 1) * T := mul_le_mul_of_nonneg_right hr_real hT.le
      linarith [hs.1, hmem.2, hD, hT, hmul]
    · have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_hi
      have hmul : T ≤ (r : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hr_real hT.le
      linarith [hs.2, hmem.1, hmul]

private lemma l2Inner_subperiod_cell
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    let u_cell : ℝ → ℂ := fun s ↦ ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, a (s - (r : ℝ) * T)
    (∫ s in Set.Ico 0 T, u_cell s * starRingEnd ℂ (u_cell s)) = 1 / (N : ℂ) := by
  intro u_cell
  let u_ext : ℝ → ℂ := fun x ↦ ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), a (x - (m : ℝ) * T)
  have hu_cell_lp : MemLp u_cell 2 (volume : Measure ℝ) := by
    have hdef : u_cell = ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, fun s : ℝ ↦ a (s - (r : ℝ) * T) := by
      ext s; simp [u_cell]
    rw [hdef]
    exact memLp_finsetSum' _ fun r _ ↦
      ha_lp.comp_measurePreserving (measurePreserving_sub_right volume ((r : ℝ) * T))
  have hu_ext_lp : MemLp u_ext 2 (volume : Measure ℝ) := by
    have hdef : u_ext = ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), fun x : ℝ ↦ a (x - (m : ℝ) * T) := by
      ext x; simp [u_ext]
    rw [hdef]
    exact memLp_finsetSum' _ fun m _ ↦
      ha_lp.comp_measurePreserving (measurePreserving_sub_right volume ((m : ℝ) * T))
  have hexpand :
      (fun s : ℝ ↦ u_cell s * starRingEnd ℂ (u_cell s)) =
        fun s : ℝ ↦ ∑ r ∈ Finset.Icc (-(D : ℤ)) 0,
          u_cell s * starRingEnd ℂ (a (s - (r : ℝ) * T)) := by
    ext s; dsimp [u_cell]; rw [map_sum, Finset.mul_sum]
  have hint_r : ∀ r : ℤ,
      Integrable (fun s : ℝ ↦ u_cell s * starRingEnd ℂ (a (s - (r : ℝ) * T)))
        (volume.restrict (Set.Ico 0 T)) := fun r ↦
    (integrable_mul_conj_of_memLp hu_cell_lp
      (ha_lp.comp_measurePreserving (measurePreserving_sub_right volume ((r : ℝ) * T)))).restrict
  rw [integral_congr_ae (.of_forall fun s ↦ congrFun hexpand s),
    integral_finsetSum _ fun r _ ↦ hint_r r]
  have hcell_shift : ∀ r ∈ Finset.Icc (-(D : ℤ)) 0,
      (∫ s in Set.Ico 0 T, u_cell s * starRingEnd ℂ (a (s - (r : ℝ) * T))) =
      ∫ x in ((-r : ℤ) : ℝ) * T..(((-r + 1 : ℤ) : ℝ) * T),
        u_ext x * starRingEnd ℂ (a x) := by
    intro r hr
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    have hcomp :
        (∫ s in (0 : ℝ)..T, u_cell s * starRingEnd ℂ (a (s - (r : ℝ) * T))) =
        ∫ s in (0 : ℝ)..T,
          u_cell ((s - (r : ℝ) * T) + (r : ℝ) * T) * starRingEnd ℂ (a (s - (r : ℝ) * T)) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [sub_add_cancel]
    rw [hcomp, intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ u_cell (x + (r : ℝ) * T) * starRingEnd ℂ (a x)) ((r : ℝ) * T)]
    have hlo_le : 0 - (r : ℝ) * T ≤ T - (r : ℝ) * T := by linarith
    rw [intervalIntegral.integral_of_le hlo_le, ← integral_Ico_eq_integral_Ioc]
    have hcongr :
        (∫ x in Set.Ico (0 - (r : ℝ) * T) (T - (r : ℝ) * T),
          u_cell (x + (r : ℝ) * T) * starRingEnd ℂ (a x)) =
        ∫ x in Set.Ico (0 - (r : ℝ) * T) (T - (r : ℝ) * T),
          u_ext x * starRingEnd ℂ (a x) := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      refine congrArg (· * starRingEnd ℂ (a x)) ?_
      dsimp [u_cell, u_ext]
      have hbij :
          (∑ q ∈ Finset.Icc (-(D : ℤ)) 0, a (x + (r : ℝ) * T - (q : ℝ) * T)) =
            ∑ m ∈ Finset.Icc (-(D : ℤ) - r) (-r), a (x - (m : ℝ) * T) := by
        refine Finset.sum_bij (fun q _ ↦ q - r) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_Icc] at hq ⊢; omega
        · intro _ _ _ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m + r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro q _; refine congrArg a ?_; push_cast; ring
      rw [hbij]
      refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hm_not ↦ ?_)
      · rw [Finset.mem_Icc] at hr hm ⊢; omega
      · rw [Finset.mem_Icc] at hr hm hm_not
        refine hsupp _ fun hmem ↦ ?_
        have hcases : m ≤ -(D : ℤ) - r - 1 ∨ -r + 1 ≤ m := by omega
        rcases hcases with hm_lo | hm_hi
        · have hm_real : (m : ℝ) ≤ -(D : ℝ) - (r : ℝ) - 1 := by exact_mod_cast hm_lo
          have hmul : (m : ℝ) * T ≤ (-(D : ℝ) - (r : ℝ) - 1) * T :=
            mul_le_mul_of_nonneg_right hm_real hT.le
          linarith [hx.1, hmem.2, hD, hT, hmul]
        · have hm_real : -(r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_hi
          have hmul : (-(r : ℝ) + 1) * T ≤ (m : ℝ) * T :=
            mul_le_mul_of_nonneg_right hm_real hT.le
          linarith [hx.2, hmem.1, hmul]
    rw [hcongr, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlo_le]
    have hlo_eq : 0 - (r : ℝ) * T = ((-r : ℤ) : ℝ) * T := by push_cast; ring
    have hhi_eq : T - (r : ℝ) * T = ((-r + 1 : ℤ) : ℝ) * T := by push_cast; ring
    rw [hlo_eq, hhi_eq]
  rw [Finset.sum_congr rfl hcell_shift]
  have hsum_range :
      (∑ r ∈ Finset.Icc (-(D : ℤ)) 0,
        ∫ x in ((-r : ℤ) : ℝ) * T..(((-r + 1 : ℤ) : ℝ) * T),
          u_ext x * starRingEnd ℂ (a x)) =
      ∑ k ∈ Finset.range (D + 1),
        ∫ x in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T),
          u_ext x * starRingEnd ℂ (a x) := by
    refine Finset.sum_bij (fun (r : ℤ) _ ↦ (-r).toNat) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨-(k : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have h1 : (((-r).toNat : ℕ) : ℝ) = ((-r : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h2 : ((((-r).toNat + 1 : ℕ) : ℝ)) = ((-r + 1 : ℤ) : ℝ) := by
        have : (((-r).toNat + 1 : ℕ) : ℤ) = -r + 1 := by omega
        exact_mod_cast this
      rw [h1, h2]
  have hu_ext_a_int : Integrable (fun x : ℝ ↦ u_ext x * starRingEnd ℂ (a x)) volume :=
    integrable_mul_conj_of_memLp hu_ext_lp ha_lp
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) * T) (n := D + 1) (μ := volume)
    (f := fun x ↦ u_ext x * starRingEnd ℂ (a x))
    (fun _ _ ↦ hu_ext_a_int.intervalIntegrable)
  rw [Nat.cast_zero, zero_mul] at hsum_adj
  have hD1_nonneg : 0 ≤ (((D + 1 : ℕ) : ℝ) * T) := mul_nonneg (Nat.cast_nonneg _) hT.le
  rw [hsum_range, hsum_adj, intervalIntegral.integral_of_le hD1_nonneg,
    ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
  have hind_eq :
      (Set.Ico 0 (((D + 1 : ℕ) : ℝ) * T)).indicator (fun x ↦ u_ext x * starRingEnd ℂ (a x)) =
        fun x ↦ u_ext x * starRingEnd ℂ (a x) := by
    ext x
    by_cases hx : x ∈ Set.Ico 0 (((D + 1 : ℕ) : ℝ) * T)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hx_not : x ∉ Set.Icc 0 T_a := fun hm ↦ hx <| by
        have hlt : T_a < (((D + 1 : ℕ) : ℝ) * T) := by
          have h1 : (((D + 1 : ℕ) : ℝ) * T) = (D : ℝ) * T + T := by push_cast; ring
          linarith
        exact ⟨hm.1, hm.2.trans_lt hlt⟩
      rw [hsupp x hx_not, map_zero, mul_zero]
  rw [hind_eq]
  have hu_ext_int : ∀ m : ℤ,
      Integrable (fun x : ℝ ↦ a (x - (m : ℝ) * T) * starRingEnd ℂ (a x)) volume := fun m ↦
    integrable_mul_conj_of_memLp
      (ha_lp.comp_measurePreserving (measurePreserving_sub_right volume ((m : ℝ) * T))) ha_lp
  have hexp_ext :
      (fun x : ℝ ↦ u_ext x * starRingEnd ℂ (a x)) =
      fun x : ℝ ↦ ∑ m ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        a (x - (m : ℝ) * T) * starRingEnd ℂ (a x) := by
    ext x; dsimp [u_ext]; rw [Finset.sum_mul]
  rw [integral_congr_ae (.of_forall fun x ↦ congrFun hexp_ext x),
    integral_finsetSum _ fun m _ ↦ hu_ext_int m]
  have hterm : ∀ m : ℤ,
      (∫ x : ℝ, a (x - (m : ℝ) * T) * starRingEnd ℂ (a x)) =
      (1 / (N : ℂ)) * kroneckerDelta (-m * (M : ℤ)) := fun m ↦ by
    rw [← integral_add_right_eq_self _ ((m : ℝ) * T)]
    have hcongr :
        (fun x : ℝ ↦ a (x + (m : ℝ) * T - (m : ℝ) * T) *
          starRingEnd ℂ (a (x + (m : ℝ) * T))) =
        fun x : ℝ ↦ a x *
          starRingEnd ℂ (a (x - (((-m * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ))))) := by
      ext x; rw [add_sub_cancel_right]; congr 3
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hM_ne]; ring
    rw [integral_congr_ae (.of_forall fun x ↦ congrFun hcongr x), ← l2Inner_def]
    exact (isSrnPulse_def _ _ _).mp ha_srn (-m * (M : ℤ))
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro m _ hm0
    have hk_ne : -m * (M : ℤ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hm0) (by omega)
    rw [kroneckerDelta_of_ne hk_ne, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim

private lemma ddop_subpulse_train_periodizes_on_subperiod_aux
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D N_sub : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hN_sub : N + D ≤ N_sub)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    let F_res : ℝ := 1 / ((N : ℝ) * T)
    let g_per : ℝ → ℂ :=
      (Set.Ico 0 ((N : ℝ) * T)).indicator
        (fun t ↦ ddop a T N_sub (t + (D : ℝ) * T))
    (∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g_per t = 0) ∧
    (∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
      g_per (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = g_per t) ∧
    MemLp g_per 2 (volume : Measure ℝ) ∧
    Integrable (fun t : ℝ ↦ g_per t * starRingEnd ℂ (g_per t)) volume ∧
    l2Inner g_per g_per = 1 ∧
    (∀ n : ℤ, |n| ≤ (N : ℤ) - 1 →
      crossAmbiguity g_per g_per 0 ((n : ℝ) * F_res) = kroneckerDelta n) := by
  intro F_res g_per
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF : 0 < F_res := one_div_pos.mpr (mul_pos hN_pos hT)
  have hinvF : 1 / F_res = (N : ℝ) * T := one_div_one_div ((N : ℝ) * T)
  have hΔ : (1 / F_res) / (N : ℝ) = T := by
    rw [hinvF, mul_div_cancel_left₀ T hN_pos.ne']
  have hsupp_per : ∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g_per t = 0 := fun t ht ↦ by
    refine Set.indicator_of_notMem (fun hmem ↦ ht ?_) _
    rw [hinvF]; exact Set.Ico_subset_Icc_self hmem
  let u_cell : ℝ → ℂ := fun s ↦ ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, a (s - (r : ℝ) * T)
  have hg_cell : ∀ n' ∈ Finset.range N, ∀ s ∈ Set.Ico 0 T,
      g_per (s + (n' : ℝ) * T) = u_cell s := fun n' hn' s hs ↦ by
    have hn'_lt : n' < N := Finset.mem_range.mp hn'
    have hmem : s + (n' : ℝ) * T ∈ Set.Ico 0 ((N : ℝ) * T) := by
      refine ⟨add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg _) hT.le), ?_⟩
      have h1 : (n' : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn'_lt
      calc s + (n' : ℝ) * T < T + (n' : ℝ) * T := by linarith [hs.2]
        _ = ((n' : ℝ) + 1) * T := by ring
        _ ≤ (N : ℝ) * T := mul_le_mul_of_nonneg_right h1 hT.le
    dsimp [g_per]
    rw [Set.indicator_of_mem hmem]
    exact ddop_add_shift_eq_subperiod_cell hT hD hN_sub hsupp hn' hs
  have hper : ∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
      g_per (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = g_per t := fun n' hn' t ht ↦ by
    rw [hΔ] at ht ⊢
    rw [hg_cell n' hn' t ht]
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have ht0 := hg_cell 0 h0_mem t ht
    simpa using ht0.symm
  have hddop_lp : MemLp (ddop a T N_sub) 2 (volume : Measure ℝ) := by
    have hdef : ddop a T N_sub = ∑ k ∈ Finset.range N_sub, fun t : ℝ ↦ a (t - (k : ℝ) * T) := by
      ext t; simp [ddop_apply]
    rw [hdef]
    exact memLp_finsetSum' _ fun k _ ↦
      ha_lp.comp_measurePreserving (measurePreserving_sub_right volume ((k : ℝ) * T))
  have hg_lp : MemLp g_per 2 (volume : Measure ℝ) :=
    (hddop_lp.comp_measurePreserving (measurePreserving_add_right volume ((D : ℝ) * T))).indicator
      measurableSet_Ico.nullMeasurableSet
  have hg_int : Integrable (fun t : ℝ ↦ g_per t * starRingEnd ℂ (g_per t)) volume :=
    integrable_mul_conj_of_memLp hg_lp hg_lp
  have henergy : l2Inner g_per g_per = 1 := by
    rw [l2Inner_def]
    have hind : (fun t : ℝ ↦ g_per t * starRingEnd ℂ (g_per t)) =
        (Set.Ico 0 ((N : ℝ) * T)).indicator
          (fun t ↦ g_per t * starRingEnd ℂ (g_per t)) := by
      ext t
      by_cases ht : t ∈ Set.Ico 0 ((N : ℝ) * T)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; dsimp [g_per]; rw [Set.indicator_of_notMem ht, zero_mul]
    have hNT_nonneg : 0 ≤ (N : ℝ) * T := mul_nonneg (Nat.cast_nonneg N) hT.le
    rw [hind, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hNT_nonneg]
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * T) (n := N) (μ := volume)
      (f := fun t ↦ g_per t * starRingEnd ℂ (g_per t))
      (fun _ _ ↦ hg_int.intervalIntegrable)
    rw [Nat.cast_zero, zero_mul] at hsum_adj
    rw [← hsum_adj]
    have hperiod : ∀ n' ∈ Finset.range N,
        (∫ t in ((n' : ℝ) * T)..(((n' + 1 : ℕ) : ℝ) * T),
          g_per t * starRingEnd ℂ (g_per t)) =
        ∫ s in Set.Ico 0 T, u_cell s * starRingEnd ℂ (u_cell s) := by
      intro n' hn'
      have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := T)
        (fun t ↦ g_per t * starRingEnd ℂ (g_per t)) ((n' : ℝ) * T)
      rw [zero_add, show T + (n' : ℝ) * T = ((n' + 1 : ℕ) : ℝ) * T by push_cast; ring] at hshift
      rw [← hshift, intervalIntegral.integral_of_le hT.le, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
      rw [hg_cell n' hn' s hs]
    rw [Finset.sum_congr rfl hperiod, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      l2Inner_subperiod_cell hM hT hD hsupp ha_lp ha_srn,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
  refine ⟨hsupp_per, hper, hg_lp, hg_int, henergy, fun n hn ↦ ?_⟩
  exact crossAmbiguity_zero_delay_of_subperiod_periodic hF hN hsupp_per hper hg_int henergy hn

/-- Periodization bridge from overlapped SRN sub-pulse trains to sub-period periodic pulses:
for an $L^2(\mathbb{R})$ SRN sub-pulse $a$ of energy $1/N$ for interval $T/M$ supported in
$[0, T_a]$ and $D = \lceil T_a / T \rceil_+$, whenever $N_{\mathrm{sub}} \ge N + D$, restricting
the shifted train $t \mapsto \mathrm{ddop}\,a\,T\,N_{\mathrm{sub}}(t + DT)$ to $[0, NT)$ produces
a unit-energy pulse $g_{\mathrm{per}} \in L^2(\mathbb{R})$ supported in $[0, 1/\mathcal{F}]$
($\mathcal{F} = 1/(NT)$) that is periodic with sub-period $T = (1/\mathcal{F})/N$ across the $N$
sub-intervals and satisfies $\mathcal{A}_{g_{\mathrm{per}}, g_{\mathrm{per}}}(0, n\mathcal{F}) =
\delta(n)$ for all $|n| \le N - 1$. -/
theorem ddop_subpulse_train_periodizes_on_subperiod
    {a : ℝ → ℂ} {T T_a : ℝ} {M N N_sub : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hN_sub : N + ⌈T_a / T⌉₊ ≤ N_sub)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha_srn : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    let F_res : ℝ := 1 / ((N : ℝ) * T)
    let g_per : ℝ → ℂ :=
      (Set.Ico 0 ((N : ℝ) * T)).indicator
        (fun t ↦ ddop a T N_sub (t + (⌈T_a / T⌉₊ : ℝ) * T))
    (∀ t : ℝ, t ∉ Set.Icc 0 (1 / F_res) → g_per t = 0) ∧
    (∀ n' ∈ Finset.range N, ∀ t ∈ Set.Ico 0 ((1 / F_res) / (N : ℝ)),
      g_per (t + (n' : ℝ) * ((1 / F_res) / (N : ℝ))) = g_per t) ∧
    MemLp g_per 2 (volume : Measure ℝ) ∧
    Integrable (fun t : ℝ ↦ g_per t * starRingEnd ℂ (g_per t)) volume ∧
    l2Inner g_per g_per = 1 ∧
    (∀ n : ℤ, |n| ≤ (N : ℤ) - 1 →
      crossAmbiguity g_per g_per 0 ((n : ℝ) * F_res) = kroneckerDelta n) :=
  ddop_subpulse_train_periodizes_on_subperiod_aux hM hN hT
    ((div_le_iff₀ hT).mp (Nat.le_ceil (T_a / T))) hN_sub hsupp ha_lp ha_srn

end Papers.arxiv_2301_06721
