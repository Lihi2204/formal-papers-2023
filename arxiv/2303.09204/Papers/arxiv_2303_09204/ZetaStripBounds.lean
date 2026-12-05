module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne
import Mathlib.Tactic

/-!
# Euler–Maclaurin Strip Bounds and Zero-Free Region for `riemannZeta`

This file provides analytic strip bounds, Cauchy derivative bounds, a polynomial-log zero-free
region, and logarithmic derivative bounds for `riemannZeta` used to establish the Strong Prime
Number Theorem (Theorem 1, `thm:pnt`) in `StrongPNT.lean`.

## Main results

- `Papers.arxiv_2303_09204.exists_norm_neg_logDeriv_riemannZeta_re_gt_one`
- `Papers.arxiv_2303_09204.riemannZeta_zeroFree_and_logDeriv_bound`
-/

namespace Papers.arxiv_2303_09204

open scoped ArithmeticFunction.vonMangoldt
open Complex Filter MeasureTheory Set Topology

public section

private lemma norm_ofReal_cpow_of_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

private lemma norm_natCast_cpow_of_pos {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

private lemma eulerMaclaurin_integral_integrable {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Ioi (N : ℝ)) volume := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmeas : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    refine Measurable.mul ?_ (Complex.continuous_ofReal.measurable.pow_const _)
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) hNpos).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := lt_trans hNpos ht
  have hfrac_nn : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le htpos.le)
  have hfrac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfrac_nn, norm_ofReal_cpow_of_pos htpos]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  calc (t - (⌊t⌋₊ : ℝ)) * t ^ (-(s.re + 1))
      ≤ 1 * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_nonneg htpos.le _)
    _ = t ^ (-(s.re + 1)) := one_mul _

private lemma eulerMaclaurin_integral_differentiableOn {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  set ε : ℝ := s₀.re / 2
  have hε_pos : 0 < ε := half_pos hs₀_pos
  set F : ℂ → ℝ → ℂ := fun s t ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  set F' : ℂ → ℝ → ℂ := fun s t ↦
    -((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * ((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  set bound : ℝ → ℝ := fun t ↦ (2 / ε) * t ^ (-(ε / 2 + 1))
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ioi (N : ℝ))) := fun s ↦ by
    refine (Measurable.mul ?_
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
  have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (N : ℝ))) := by
    refine (Measurable.mul (Measurable.mul ?_ ?_)
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable
    · exact (Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))).neg
    · exact Complex.continuous_ofReal.measurable.comp Real.measurable_log
  have hbound_int : Integrable bound (volume.restrict (Ioi (N : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(ε / 2 + 1) < -1) hNpos).const_mul _
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (N : ℝ))), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htpos : 0 < t := lt_trans hNpos ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    have hpow : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-(z + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      ((hasDerivAt_id s).add_const 1).neg.const_cpow (Or.inl ht_ne)
    have hmul := hpow.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
    have hlog : Complex.log (t : ℂ) = ((Real.log t : ℝ) : ℂ) := (Complex.ofReal_log htpos.le).symm
    convert hmul using 1
    simp only [F', hlog]
    ring
  have hbound_le : ∀ᵐ t ∂(volume.restrict (Ioi (N : ℝ))), ∀ s ∈ Metric.ball s₀ ε,
      ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := lt_of_le_of_lt hN1 ht
    have htpos : 0 < t := lt_trans zero_lt_one ht1
    have hs_re : ε ≤ s.re := by
      have hdist : ‖s - s₀‖ < ε := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa using Complex.abs_re_le_norm (s - s₀)
      have hε_eq : ε = s₀.re / 2 := rfl
      linarith [(abs_le.mp (le_trans hre hdist.le)).1]
    have hfrac_nn : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le htpos.le)
    have hfrac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlog_le : Real.log t ≤ (2 / ε) * t ^ (ε / 2) := by
      have h1 : Real.log (t ^ (ε / 2)) ≤ t ^ (ε / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos _)
      rw [Real.log_rpow htpos] at h1
      have h2 : (ε / 2) * Real.log t ≤ t ^ (ε / 2) := by linarith
      have h3 := (le_div_iff₀' (half_pos hε_pos)).mpr h2
      have heq : t ^ (ε / 2) / (ε / 2) = (2 / ε) * t ^ (ε / 2) := by field_simp [hε_pos.ne']
      linarith
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hfrac_nn,
      Real.norm_of_nonneg hlog_nn, norm_ofReal_cpow_of_pos htpos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hpow_le : t ^ (-(s.re + 1)) ≤ t ^ (-(ε + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    calc (t - (⌊t⌋₊ : ℝ)) * Real.log t * t ^ (-(s.re + 1))
        ≤ 1 * ((2 / ε) * t ^ (ε / 2)) * t ^ (-(ε + 1)) := by
          refine mul_le_mul (mul_le_mul hfrac_le hlog_le hlog_nn zero_le_one) hpow_le
            (Real.rpow_nonneg htpos.le _) (by positivity)
      _ = (2 / ε) * (t ^ (ε / 2) * t ^ (-(ε + 1))) := by ring
      _ = (2 / ε) * t ^ (-(ε / 2 + 1)) := by
          rw [← Real.rpow_add htpos]; congr 2; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε_pos)
    (Eventually.of_forall hmeas_F) (eulerMaclaurin_integral_integrable hN hs₀_pos)
    hmeas_F' hbound_le hbound_int hdiff
  exact hres.2.differentiableAt.differentiableWithinAt

private lemma eulerMaclaurin_unit_step {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    -s * ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), ((t - (m : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ((m + 1 : ℕ) : ℂ) ^ (-s) +
        (((m + 1 : ℕ) : ℂ) ^ (1 - s) - (m : ℂ) ^ (1 - s)) / (s - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  rw [← intervalIntegral.integral_of_le hle]
  set G : ℝ → ℂ := fun t ↦
    -(((t - (m : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s) / s) +
      (t : ℂ) ^ (1 - s) / (s * (1 - s))
  have hderiv : ∀ t ∈ uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt G (((t - (m : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    have htpos : 0 < t := lt_of_lt_of_le hm_pos ht.1
    have h1 : HasDerivAt (fun u : ℝ ↦ ((u - (m : ℝ) : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const (m : ℝ)).ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t :=
      hasDerivAt_ofReal_cpow_const htpos.ne' (neg_ne_zero.mpr hs0)
    have h3 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s)) ((1 - s) * (t : ℂ) ^ (1 - s - 1)) t :=
      hasDerivAt_ofReal_cpow_const htpos.ne' (sub_ne_zero.mpr hs1.symm)
    have hcomb := (((h1.mul h2).div_const s).neg).add (h3.div_const (s * (1 - s)))
    convert hcomb using 1
    have h1ms : (1 - s) ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hexp1 : -s - 1 = -(s + 1) := by ring
    have hexp2 : 1 - s - 1 = -s := by ring
    rw [hexp1, hexp2]
    field_simp [hs0, h1ms]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ ((t - (m : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
    · refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_
      left; exact lt_of_lt_of_le hm_pos ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  rw [hftc]
  simp only [G, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self, Complex.ofReal_one,
    Complex.ofReal_zero, zero_mul, zero_div, neg_zero, zero_add]
  have h1ms : (1 - s) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hsm1 : (s - 1) ≠ 0 := sub_ne_zero.mpr hs1
  push_cast
  field_simp [hs0, h1ms, hsm1]
  ring

private lemma eulerMaclaurin_eq_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hs_pos : 0 < s.re := by linarith
  set g : ℝ → ℂ := fun t ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hint : IntegrableOn g (Ioi (N : ℝ)) volume := eulerMaclaurin_integral_integrable hN hs_pos
  have hstep_M : ∀ M : ℕ, N ≤ M →
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioc (N : ℝ) (M : ℝ), g t =
      (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1) := by
    intro M hNM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hNm : N = m + 1
      · subst hNm; simp
      · have hNlem : N ≤ m := by omega
        have hm1 : 1 ≤ m := le_trans hN hNlem
        have hunion : Ioc (N : ℝ) ((m + 1 : ℕ) : ℝ) =
            Ioc (N : ℝ) (m : ℝ) ∪ Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hNlem)
            (by exact_mod_cast Nat.le_succ m)).symm
        have hdisj : Disjoint (Ioc (N : ℝ) (m : ℝ)) (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hint1 : IntegrableOn g (Ioc (N : ℝ) (m : ℝ)) volume :=
          hint.mono_set Set.Ioc_subset_Ioi_self
        have hint2 : IntegrableOn g (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) volume :=
          hint.mono_set (Set.Ioc_subset_Ioi_self.trans
            (Set.Ioi_subset_Ioi (by exact_mod_cast hNlem)))
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2, mul_add]
        have hae_m : ∀ᵐ t ∂(volume.restrict (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))),
            g t = ((t - (m : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := ((m + 1 : ℕ) : ℝ)))]
            with t ht hmem
          have hlt : t < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 ht
          have hfl : ⌊t⌋₊ = m := by
            rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hmem.1.le)]
            exact ⟨hmem.1.le, by simpa using hlt⟩
          simp only [g, hfl]
        have hseg : -s * ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), g t =
            ((m + 1 : ℕ) : ℂ) ^ (-s) +
              (((m + 1 : ℕ) : ℂ) ^ (1 - s) - (m : ℂ) ^ (1 - s)) / (s - 1) := by
          rw [setIntegral_congr_ae measurableSet_Ioc (by
            filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp hae_m] with t ht; exact ht)]
          exact eulerMaclaurin_unit_step hm1 hs0 hs1
        have hih := ih hNlem
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
        linear_combination hih + hseg
  have htend_int : Tendsto (fun M : ℕ ↦ ∫ t in Ioc (N : ℝ) (M : ℝ), g t) atTop
      (𝓝 (∫ t in Ioi (N : ℝ), g t)) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (a := (N : ℝ)) hint
      tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact intervalIntegral.integral_of_le (by exact_mod_cast hM)
  have htend_lhs : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioc (N : ℝ) (M : ℝ), g t) atTop
      (𝓝 ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioi (N : ℝ), g t)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_int)
  have htend_pow : Tendsto (fun M : ℕ ↦ (M : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℕ ↦ (M : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 - s.re)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
          tendsto_natCast_atTop_atTop).congr
          (fun M ↦ by simp [show -(s.re - 1) = 1 - s.re by ring])
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [norm_natCast_cpow_of_pos hM]
      simp
    simpa using h0.div_const (s - 1)
  have htend_sum : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) := by
      refine Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr hs) fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [Complex.zero_cpow hs0, Real.rpow_nonneg le_rfl]
      · rw [norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have h1 := hsumm.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), 1 / (n : ℂ) ^ s) atTop
        (𝓝 (∑' n : ℕ, 1 / (n : ℂ) ^ s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M _
    have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hs0, div_zero,
      zero_add]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.cpow_neg, one_div]
  have htend_rhs : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (1 - s) / (s - 1)) atTop
      (𝓝 (riemannZeta s)) := by
    simpa using htend_sum.add htend_pow
  have htend_lhs' : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioc (N : ℝ) (M : ℝ), g t) atTop (𝓝 (riemannZeta s)) :=
    htend_rhs.congr' (by
      filter_upwards [eventually_ge_atTop N] with M hM; exact (hstep_M M hM).symm)
  exact tendsto_nhds_unique htend_lhs' htend_lhs

private lemma isPreconnected_re_pos_diff_one : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {1}
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ≠ 1) →
      JoinedIn U a b := by
    intro a b ha hb hne
    refine ⟨⟨⟨fun t ↦ (1 - (t : ℂ)) * a + (t : ℂ) * b, by fun_prop⟩, by simp, by simp⟩,
      fun t ↦ ⟨?_, hne t t.2⟩⟩
    have hre : ((1 - (t : ℂ)) * a + (t : ℂ) * b).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by
      simp
    change 0 < ((1 - (t : ℂ)) * a + (t : ℂ) * b).re
    rw [hre]
    rcases eq_or_lt_of_le t.2.1 with h0 | hpos
    · rw [← h0]; simpa using ha.1
    · have h1 : 0 ≤ (1 - (t : ℝ)) * a.re := mul_nonneg (sub_nonneg.mpr t.2.2) ha.1.le
      have h2 : 0 < (t : ℝ) * b.re := mul_pos hpos hb.1
      linarith
  have hjoin : ∀ z ∈ U, JoinedIn U z 2 := by
    intro z hz
    by_cases him : z.im ≠ 0
    · have hmid : (2 : ℝ) + z.im * I ∈ U := ⟨by simp, fun h ↦ him (by
        have h0 := congr_arg Complex.im h
        simp only [add_im, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
          one_im] at h0
        exact h0)⟩
      have hj1 : JoinedIn U z ((2 : ℝ) + z.im * I) := hseg z _ hz hmid fun t _ h1 ↦ him <| by
        have := congr_arg Complex.im h1
        simp at this; linarith
      have hj2 : JoinedIn U ((2 : ℝ) + z.im * I) 2 := hseg _ 2 hmid h2U fun t _ h1 ↦ by
        have := congr_arg Complex.re h1
        simp at this; linarith
      exact hj1.trans hj2
    · push Not at him
      have hre_ne : z.re ≠ 1 := fun h1 ↦ hz.2 (Complex.ext h1 (by simp [him]))
      rcases lt_or_gt_of_ne hre_ne with hlt | hgt
      · have hup : (z.re : ℂ) + I ∈ U := ⟨by simpa using hz.1, fun h ↦ by
          have := congr_arg Complex.im h; simp at this⟩
        have hmid : (2 : ℝ) + I ∈ U := ⟨by norm_num, fun h ↦ by
          have := congr_arg Complex.im h; simp at this⟩
        have hj1 : JoinedIn U z ((z.re : ℂ) + I) := hseg z _ hz hup fun t _ h1 ↦ by
          have := congr_arg Complex.re h1; simp at this; linarith
        have hj2 : JoinedIn U ((z.re : ℂ) + I) ((2 : ℝ) + I) := hseg _ _ hup hmid fun t _ h1 ↦ by
          have := congr_arg Complex.im h1; simp at this
        have hj3 : JoinedIn U ((2 : ℝ) + I) 2 := hseg _ 2 hmid h2U fun t _ h1 ↦ by
          have := congr_arg Complex.re h1; simp at this; linarith
        exact (hj1.trans hj2).trans hj3
      · exact hseg z 2 hz h2U fun t ht h1 ↦ by
          have hre := congr_arg Complex.re h1
          simp only [add_re, mul_re, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, sub_self,
            zero_mul, sub_zero, re_ofNat, im_ofNat] at hre
          rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.2, hgt]
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz ↦ (hjoin z hz).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma riemannZeta_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  set rhs : ℂ → ℂ := fun z ↦
    (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) / (z - 1) -
      z * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hdiff_lhs : DifferentiableOn ℂ riemannZeta U :=
    differentiableOn_riemannZeta.mono fun z hz ↦ hz.2
  have hdiff_rhs : DifferentiableOn ℂ rhs U := by
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : DifferentiableOn ℂ (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) U := by
      refine DifferentiableOn.fun_sum fun n hn ↦ ?_
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact (Differentiable.const_cpow differentiable_neg (Or.inl hn_ne)).differentiableOn
    have hpow : DifferentiableOn ℂ (fun z : ℂ ↦ (N : ℂ) ^ (1 - z) / (z - 1)) U := by
      refine DifferentiableOn.div
        ((Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl hN_ne)).differentiableOn)
        (differentiable_id.sub_const 1).differentiableOn fun z hz ↦ sub_ne_zero.mpr hz.2
    have hint : DifferentiableOn ℂ (fun z : ℂ ↦
        z * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) U :=
      differentiableOn_id.mul
        ((eulerMaclaurin_integral_differentiableOn hN).mono fun z hz ↦ hz.1)
    exact (hsum.add hpow).sub hint
  have hana_lhs : AnalyticOnNhd ℂ riemannZeta U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hdiff_lhs
  have hana_rhs : AnalyticOnNhd ℂ rhs U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hdiff_rhs
  have heq_near : riemannZeta =ᶠ[𝓝 (2 : ℂ)] rhs := by
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact eulerMaclaurin_eq_of_one_lt_re hN hz
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs isPreconnected_re_pos_diff_one
    ⟨by norm_num, by norm_num⟩ heq_near ⟨hs, hs1⟩

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
        have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith [ih hm1]

private lemma norm_riemannZeta_le_of_log_strip {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖riemannZeta s‖ ≤ 40 * Real.log |s.im| := by
  have hlog_ge1 : 1 ≤ Real.log |s.im| := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he.le ht)
  have hs_ge_half : (1 / 2 : ℝ) ≤ s.re := by
    have h1 : 1 / (2 * Real.log |s.im|) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at ht; linarith
  set N : ℕ := ⌊|s.im|⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_le : (N : ℝ) ≤ |s.im| := Nat.floor_le (abs_nonneg _)
  have hN_ge_half : |s.im| / 2 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one |s.im|
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hpow_bound : ∀ u : ℝ, 1 ≤ u → u ≤ |s.im| → u ^ (1 - s.re) ≤ 2 := by
    intro u hu1 hule
    have h1 : (1 - s.re) * Real.log u ≤ 1 / 2 := by
      have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
      have hlog_u_le : Real.log u ≤ Real.log |s.im| := Real.log_le_log (by linarith) hule
      by_cases hre1 : s.re ≤ 1
      · have h1m_le : 1 - s.re ≤ 1 / (2 * Real.log |s.im|) := by linarith
        calc (1 - s.re) * Real.log u
            ≤ (1 / (2 * Real.log |s.im|)) * Real.log |s.im| :=
              mul_le_mul h1m_le hlog_u_le hlog_u_nn (by positivity)
          _ = 1 / 2 := by field_simp [(by linarith : Real.log |s.im| ≠ 0)]
      · push Not at hre1
        have : (1 - s.re) * Real.log u ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog_u_nn
        linarith
    rw [Real.rpow_def_of_pos (by linarith : 0 < u), mul_comm]
    exact le_trans (Real.exp_le_exp.mpr h1) hexp_half
  rw [riemannZeta_eulerMaclaurin hN1 hs_pos hs1]
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 4 * Real.log |s.im| := by
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [norm_natCast_cpow_of_pos hn1, neg_re]
          have hsplit : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * ((1 : ℝ) / (n : ℝ)) := by
            rw [show (1 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div],
              ← Real.rpow_add hn_pos]
            congr 1; ring
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right
            (hpow_bound (n : ℝ) (by exact_mod_cast hn1) (le_trans (by exact_mod_cast hnN) hN_le))
            (by positivity)
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hN1) (by norm_num)
      _ ≤ 2 * (1 + Real.log |s.im|) := by
          have := Real.log_le_log hN_pos hN_le; linarith
      _ ≤ 4 * Real.log |s.im| := by linarith
  have hterm2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_natCast_cpow_of_pos hN1]
    have hnum : (N : ℝ) ^ (1 - s).re ≤ 2 := by
      simpa using hpow_bound (N : ℝ) (by exact_mod_cast hN1) hN_le
    have hden : 3 ≤ ‖s - 1‖ := by
      have h1 : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
      linarith
    rw [div_le_one (by linarith)]
    linarith
  have hterm3 : ‖s * ∫ t in Ioi (N : ℝ),
      ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 32 := by
    rw [norm_mul]
    have hsnorm : ‖s‖ ≤ 2 * |s.im| := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hs_pos] at h1
      linarith
    have hint_bound : ‖∫ t in Ioi (N : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 16 / |s.im| := by
      have hint_g := eulerMaclaurin_integral_integrable hN1 hs_pos
      have hint_r := integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) hN_pos
      calc ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
          ≤ ∫ t in Ioi (N : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (N : ℝ), t ^ (-(s.re + 1)) := by
            refine setIntegral_mono_on hint_g.norm hint_r measurableSet_Ioi fun t ht ↦ ?_
            have htpos : 0 < t := lt_trans hN_pos ht
            have hfrac_nn : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le htpos.le)
            have hfrac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfrac_nn,
              norm_ofReal_cpow_of_pos htpos]
            have hre : (-(s + 1)).re = -(s.re + 1) := by simp
            rw [hre]
            calc (t - (⌊t⌋₊ : ℝ)) * t ^ (-(s.re + 1))
                ≤ 1 * t ^ (-(s.re + 1)) :=
                  mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_nonneg htpos.le _)
              _ = t ^ (-(s.re + 1)) := one_mul _
        _ = -(N : ℝ) ^ (-(s.re + 1) + 1) / (-(s.re + 1) + 1) :=
            integral_Ioi_rpow_of_lt (by linarith) hN_pos
        _ = (N : ℝ) ^ (-s.re) / s.re := by
            have heq : -(s.re + 1) + 1 = -s.re := by ring
            rw [heq]; ring
        _ ≤ 16 / |s.im| := by
            have hN_pow : (N : ℝ) ^ (-s.re) ≤ 2 / (N : ℝ) := by
              have hsplit : (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) / (N : ℝ) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
                congr 1; ring
              rw [hsplit]
              exact div_le_div_of_nonneg_right
                (hpow_bound (N : ℝ) (by exact_mod_cast hN1) hN_le) hN_pos.le
            have h1 : (N : ℝ) ^ (-s.re) / s.re ≤ (2 / (N : ℝ)) / (1 / 2) :=
              div_le_div₀ (by positivity) hN_pow (by norm_num) hs_ge_half
            have h2 : (2 / (N : ℝ)) / (1 / 2) = 4 / (N : ℝ) := by ring
            have h3 : 4 / (N : ℝ) ≤ 16 / |s.im| := by
              rw [div_le_div_iff₀ hN_pos (by linarith)]; linarith
            linarith
    calc ‖s‖ * ‖∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ (2 * |s.im|) * (16 / |s.im|) :=
          mul_le_mul hsnorm hint_bound (norm_nonneg _) (by positivity)
      _ = 32 := by field_simp [(by linarith : |s.im| ≠ 0)]; ring
  calc ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∫ t in Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖) + 32 :=
        add_le_add (norm_add_le _ _) hterm3
    _ ≤ (4 * Real.log |s.im| + 1) + 32 := by linarith
    _ ≤ 40 * Real.log |s.im| := by linarith

private lemma norm_deriv_riemannZeta_le_of_log_strip {s : ℂ} (ht : 4 ≤ |s.im|)
    (hlo : 1 - 1 / (8 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 3 / 2) :
    ‖deriv riemannZeta s‖ ≤ 1280 * (Real.log |s.im|) ^ 2 := by
  have hlog_ge1 : 1 ≤ Real.log |s.im| := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he.le ht)
  set r : ℝ := 1 / (16 * Real.log |s.im|)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 16 := by
    simp only [r]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hball_diff : DifferentiableOn ℂ riemannZeta (Metric.closedBall s r) := by
    refine differentiableOn_riemannZeta.mono fun z hz ↦ ?_
    intro h1; subst h1
    have hdist : ‖(1 : ℂ) - s‖ ≤ r := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    have him : |s.im| ≤ ‖(1 : ℂ) - s‖ := by simpa using Complex.abs_im_le_norm ((1 : ℂ) - s)
    linarith
  have hball_bound : ∀ z ∈ Metric.sphere s r, ‖riemannZeta z‖ ≤ 80 * Real.log |s.im| := by
    intro z hz
    have hdist : ‖z - s‖ = r := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
    have him_diff : |z.im - s.im| ≤ r := by simpa [hdist] using Complex.abs_im_le_norm (z - s)
    have hre_diff : |z.re - s.re| ≤ r := by simpa [hdist] using Complex.abs_re_le_norm (z - s)
    have hzim_ge3 : 3 ≤ |z.im| := by
      have h1 : |s.im| - |z.im| ≤ |z.im - s.im| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub s.im z.im
      linarith
    have hzim_le : |z.im| ≤ 2 * |s.im| := by
      have h1 : |z.im| - |s.im| ≤ |z.im - s.im| := abs_sub_abs_le_abs_sub z.im s.im
      linarith
    have hlog_z_le : Real.log |z.im| ≤ 2 * Real.log |s.im| := by
      have h1 : Real.log |z.im| ≤ Real.log (2 * |s.im|) := Real.log_le_log (by linarith) hzim_le
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hlog_z_pos : 0 < Real.log |z.im| := Real.log_pos (by linarith)
    have hz_lo : 1 - 1 / (2 * Real.log |z.im|) ≤ z.re := by
      have h1 : 1 / (8 * Real.log |s.im|) + r = 3 / (16 * Real.log |s.im|) := by
        simp only [r]; ring
      have h2 : 3 / (16 * Real.log |s.im|) ≤ 1 / (2 * Real.log |z.im|) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      linarith [(abs_le.mp hre_diff).1]
    have hz_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_diff).2]
    linarith [norm_riemannZeta_le_of_log_strip hzim_ge3 hz_lo hz_hi]
  have hcauchy := hball_diff.deriv_eq_smul_circleIntegral hr_pos
  have hnorm_eq : ‖(2 * Real.pi * I) • deriv riemannZeta s‖ =
      2 * Real.pi * ‖deriv riemannZeta s‖ := by
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hint_le : ‖∮ z in C(s, r), (1 / (z - s) ^ 2) • riemannZeta z‖ ≤
      2 * Real.pi * r * (80 * Real.log |s.im| / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le fun z hz ↦ ?_
    have hdist : ‖z - s‖ = r := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hdist, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hball_bound z hz) (sq_nonneg r)
  rw [hcauchy, hnorm_eq] at hint_le
  have hdiv : ‖deriv riemannZeta s‖ ≤ r * (80 * Real.log |s.im| / r ^ 2) :=
    le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hsimp : r * (80 * Real.log |s.im| / r ^ 2) = 1280 * (Real.log |s.im|) ^ 2 := by
    simp only [r]; field_simp [(by linarith : Real.log |s.im| ≠ 0)]; ring
  linarith

private lemma norm_riemannZeta_one_add_real_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖riemannZeta (1 + (δ : ℂ))‖ ≤ 2 / δ := by
  have hre : 0 < (1 + (δ : ℂ)).re := by simp; linarith
  have hne : (1 + (δ : ℂ)) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  have hcast_int : ∫ t in Ioi (1 : ℝ),
      ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((1 + (δ : ℂ)) + 1)) =
      ((∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) : ℝ) : ℂ) := by
    have hcoe : (∫ t in Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) : ℝ) : ℂ)) =
        ((∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [← hcoe]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := lt_trans one_pos ht
    rw [show -((1 + (δ : ℂ)) + 1) = ((-(2 + δ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow htpos.le, Complex.ofReal_mul]
  have hzeta_eq : riemannZeta (1 + (δ : ℂ)) =
      ((1 + 1 / δ - (1 + δ) *
        ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) : ℝ) : ℂ) := by
    rw [riemannZeta_eulerMaclaurin le_rfl hre hne]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
      add_sub_cancel_left, hcast_int]
    push_cast; ring
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (Nat.floor_le (lt_trans one_pos ht).le))
      (Real.rpow_nonneg (lt_trans one_pos ht).le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) ≤ 1 / (1 + δ) := by
    have hint_r := integrableOn_Ioi_rpow_of_lt (by linarith : -(2 + δ) < -1) one_pos
    have hint_f : IntegrableOn (fun t : ℝ ↦ (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)))
        (Ioi (1 : ℝ)) volume := by
      have hm : Measurable (fun t : ℝ ↦ (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ))) :=
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)).mul
          (measurable_id.pow_const _)
      refine hint_r.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := lt_trans one_pos ht
      have hfrac_nn : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le htpos.le)
      have hfrac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
      rw [Real.norm_of_nonneg (mul_nonneg hfrac_nn (Real.rpow_nonneg htpos.le _))]
      calc (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) ≤ 1 * t ^ (-(2 + δ)) :=
            mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_nonneg htpos.le _)
        _ = t ^ (-(2 + δ)) := one_mul _
    calc ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ))
        ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(2 + δ)) := by
          refine setIntegral_mono_on hint_f hint_r measurableSet_Ioi fun t ht ↦ ?_
          have htpos : 0 < t := lt_trans one_pos ht
          have hfrac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
          calc (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) ≤ 1 * t ^ (-(2 + δ)) :=
                mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_nonneg htpos.le _)
            _ = t ^ (-(2 + δ)) := one_mul _
      _ = 1 / (1 + δ) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
            show -(2 + δ) + 1 = -(1 + δ) by ring]
          field_simp [(by linarith : 1 + δ ≠ 0)]
  have hmul_le : (1 + δ) * ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hint_le (by linarith : 0 ≤ 1 + δ)
    have heq : (1 + δ) * (1 / (1 + δ)) = 1 := by field_simp [(by linarith : 1 + δ ≠ 0)]
    linarith
  have hval_nn : 0 ≤ 1 + 1 / δ -
      (1 + δ) * ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-(2 + δ)) := by
    have : 0 ≤ 1 / δ := by positivity
    linarith
  rw [hzeta_eq, Complex.norm_real, Real.norm_of_nonneg hval_nn]
  have h1le : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
  have h2δ : 1 + 1 / δ ≤ 2 / δ := by
    have : 1 / δ + 1 / δ = 2 / δ := by ring
    linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + δ) hint_nn]

/-- Uniform bound `‖-ζ'(s)/ζ(s)‖ ≤ 1 / (Re(s) - 1) + C` on the vertical strip `1 < Re(s) ≤ 2`. -/
theorem exists_norm_neg_logDeriv_riemannZeta_re_gt_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + C := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨max 0 C₀, le_max_left 0 C₀, fun s hs1 hs2 ↦ ?_⟩
  have hL : -deriv riemannZeta s / riemannZeta s = LSeries (fun n ↦ (Λ n : ℂ)) s :=
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1).symm
  rw [hL]
  have hsr : 1 < ((s.re : ℂ)).re := by simpa using hs1
  have hsumm_r : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hsr
  have hsumm : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := hsumm_r.of_re_le_re (by simp)
  have hle_tsum : ‖LSeries (fun n ↦ (Λ n : ℂ)) s‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsumm.norm
  have hterm_eq : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖ =
      (LSeries.term (fun k ↦ (Λ k : ℂ)) (s.re : ℂ) n).re := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      rw [show ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)],
        ← Complex.ofReal_div, Complex.ofReal_re]
  have htsum_eq : (∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖) =
      (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsr |>.symm,
      LSeries, Complex.re_tsum hsumm_r]
    exact tsum_congr hterm_eq
  have hre_le : (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re ≤
      ‖-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ := Complex.re_le_norm _
  set η : ℝ := s.re - 1
  have hη0 : 0 < η := by linarith
  have hη1 : η ≤ 1 := by linarith
  have h1η : (s.re : ℂ) = 1 + (η : ℂ) := by
    simp only [η]; push_cast; ring
  have hnear := hC₀ η hη0 hη1
  have hlogd : -logDeriv riemannZeta (1 + (η : ℂ)) =
      -deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) := by
    rw [logDeriv_apply, h1η]; ring
  rw [hlogd] at hnear
  have htri : ‖-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ ≤
      ‖((η : ℂ)⁻¹)‖ + C₀ := by
    have h1 := norm_sub_norm_le
      (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)) ((η : ℂ)⁻¹)
    linarith
  have hinv : ‖((η : ℂ)⁻¹)‖ = 1 / η := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hη0.le, one_div]
  have hC_le : C₀ ≤ max 0 C₀ := le_max_right 0 C₀
  linarith

/-- Polynomial-log zero-free region and logarithmic derivative bounds for `riemannZeta` across
both the large-height region `|Im(s)| ≥ 4` and the compact region `|Im(s)| ≤ 4`. -/
theorem riemannZeta_zeroFree_and_logDeriv_bound :
    ∃ (c₀ δ₀ C₀ : ℝ), 0 < c₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < C₀ ∧
      (∀ s : ℂ, 4 ≤ |s.im| → 1 - c₀ / (Real.log |s.im|) ^ 12 ≤ s.re → s.re ≤ 2 →
        riemannZeta s ≠ 0 ∧
          ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₀ * (Real.log |s.im|) ^ 12) ∧
      (∀ s : ℂ, |s.im| ≤ 4 → 1 - δ₀ ≤ s.re → s.re ≤ 2 → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖-deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹‖ ≤ C₀) := by
  obtain ⟨C_near, hC_near_nn, hC_near⟩ := exists_norm_neg_logDeriv_riemannZeta_re_gt_one
  set K : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-4 : ℝ) 4
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hopen_nz : IsOpen {z : ℂ | riemannZeta₁ z ≠ 0} :=
    isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have hK_sub : K ⊆ {z : ℂ | riemannZeta₁ z ≠ 0} := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1; simp [riemannZeta₁_one]
    · intro h0
      have hz_nz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz.1.1
      rw [riemannZeta_eq_inv_sub_mul h1, h0, mul_zero] at hz_nz
      exact hz_nz rfl
  obtain ⟨δ₁, hδ₁_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hopen_nz hK_sub
  set δ₀ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ₁_pos)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  set K' : Set ℂ := Icc (1 - δ₀) 2 ×ℂ Icc (-4 : ℝ) 4
  have hK'_comp : IsCompact K' := isCompact_Icc.reProdIm isCompact_Icc
  have hK'_nz : ∀ z ∈ K', riemannZeta₁ z ≠ 0 := by
    intro z hz
    have hmem : z ∈ Metric.thickening δ₁ K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨((max (1 : ℝ) z.re : ℝ) : ℂ) + z.im * I,
        ⟨⟨by simp,
          by simpa using max_le (by norm_num : (1 : ℝ) ≤ 2) hz.1.2⟩,
        by simpa using hz.2⟩, ?_⟩
      rw [Complex.dist_eq]
      have hsub : z - (((max (1 : ℝ) z.re : ℝ) : ℂ) + z.im * I) =
          ((z.re - max (1 : ℝ) z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |z.re - max (1 : ℝ) z.re| ≤ δ₀ := by
        rcases le_total (1 : ℝ) z.re with hge | hle
        · rw [max_eq_right hge, sub_self, abs_zero]; exact hδ₀_pos.le
        · rw [max_eq_left hle, abs_of_nonpos (by linarith)]
          linarith [hz.1.1]
      have hδ_lt : δ₀ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
      linarith
    exact hthick hmem
  have hcont_K' : ContinuousOn (fun z : ℂ ↦ -(deriv riemannZeta₁ z / riemannZeta₁ z)) K' := by
    have hd_cont : Continuous (deriv riemannZeta₁) :=
      (differentiable_riemannZeta₁.contDiff (n := 2)).continuous_deriv (by norm_num)
    exact (hd_cont.continuousOn.div differentiable_riemannZeta₁.continuous.continuousOn
      hK'_nz).neg
  obtain ⟨M₀, hM₀⟩ := hK'_comp.exists_bound_of_continuousOn hcont_K'
  set c₀ : ℝ := 1 / (40000 : ℝ) ^ 4
  have hc₀_pos : 0 < c₀ := by positivity
  set C₀ : ℝ := max (max 1 M₀) (max (1280 * 12 * (40000 : ℝ) ^ 3) ((40000 : ℝ) ^ 4 + C_near))
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 M₀) (le_max_left _ _))
  refine ⟨c₀, δ₀, C₀, hc₀_pos, hδ₀_pos, hδ₀_le, hC₀_pos, ?_, ?_⟩
  · intro s ht hre_lo hre_hi
    set t : ℝ := s.im
    have ht4 : 4 ≤ |t| := ht
    have hlog_ge1 : 1 ≤ Real.log |t| := by
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_trans he.le ht4)
    have hlog_pos : 0 < Real.log |t| := lt_of_lt_of_le zero_lt_one hlog_ge1
    set u : ℝ := 1 / (40000 * (Real.log |t|) ^ 3)
    have hu_pos : 0 < u := by positivity
    set δ : ℝ := u ^ 4
    have hδ_pos : 0 < δ := pow_pos hu_pos 4
    have hδ_eq : δ = c₀ / (Real.log |t|) ^ 12 := by
      simp only [δ, u, c₀]; ring
    have hδ_le_quarter : δ ≤ 1 / 4 := by
      rw [hδ_eq]; simp only [c₀]
      have h1 : 1 ≤ (Real.log |t|) ^ 12 := one_le_pow₀ hlog_ge1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (4 : ℝ) ≤ (40000 : ℝ) ^ 4 := by norm_num
      nlinarith
    by_cases hright : 1 + δ ≤ s.re
    · have hs1 : 1 < s.re := by linarith
      refine ⟨riemannZeta_ne_zero_of_one_le_re hs1.le, ?_⟩
      have hbd := hC_near s hs1 hre_hi
      have hinv : 1 / (s.re - 1) ≤ 1 / δ :=
        one_div_le_one_div_of_le hδ_pos (by linarith)
      have h1δ : 1 / δ = (40000 : ℝ) ^ 4 * (Real.log |t|) ^ 12 := by
        rw [hδ_eq]; simp only [c₀]; field_simp [hlog_pos.ne']
      have hpow12 : 1 ≤ (Real.log |t|) ^ 12 := one_le_pow₀ hlog_ge1
      have hC_ge : (40000 : ℝ) ^ 4 + C_near ≤ C₀ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc ‖-deriv riemannZeta s / riemannZeta s‖
          ≤ 1 / (s.re - 1) + C_near := hbd
        _ ≤ (40000 : ℝ) ^ 4 * (Real.log |t|) ^ 12 + C_near * (Real.log |t|) ^ 12 := by
            nlinarith
        _ = ((40000 : ℝ) ^ 4 + C_near) * (Real.log |t|) ^ 12 := by ring
        _ ≤ C₀ * (Real.log |t|) ^ 12 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    · push Not at hright
      have h341 := DirichletCharacter.norm_LFunction_product_ge_one
        (χ := (1 : DirichletCharacter ℂ 1)) hδ_pos t
      simp only [DirichletCharacter.LFunctionTrivChar, one_pow,
        DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_pow] at h341
      have hz1 : ‖riemannZeta (1 + (δ : ℂ))‖ ≤ 2 / δ :=
        norm_riemannZeta_one_add_real_le hδ_pos (by linarith)
      have hz2 : ‖riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖ ≤ 80 * Real.log |t| := by
        set w : ℂ := 1 + (δ : ℂ) + 2 * I * (t : ℂ)
        have hw_im : |w.im| = 2 * |t| := by
          have : w.im = 2 * t := by simp [w]
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hw_ge3 : 3 ≤ |w.im| := by linarith
        have hw_re_lo : 1 - 1 / (2 * Real.log |w.im|) ≤ w.re := by
          have : w.re = 1 + δ := by simp [w]
          have hlog_w : 0 < Real.log |w.im| := Real.log_pos (by linarith)
          rw [this]; linarith [show 0 ≤ 1 / (2 * Real.log |w.im|) by positivity]
        have hw_re_hi : w.re ≤ 2 := by
          have : w.re = 1 + δ := by simp [w]
          linarith
        have hstrip := norm_riemannZeta_le_of_log_strip hw_ge3 hw_re_lo hw_re_hi
        rw [hw_im, Real.log_mul (by norm_num) (by linarith)] at hstrip
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith
      have hz_at_delta : u ^ 3 / (6 * Real.log |t|) ≤
          ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ := by
        have hpow4 : (u ^ 3 / (6 * Real.log |t|)) ^ 4 ≤
            ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 := by
          have hprod_le : ‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 *
              ‖riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖ ≤
              (2 / δ) ^ 3 * (80 * Real.log |t|) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz1 3) hz2
              (norm_nonneg _) (by positivity)
          have hmul : 1 ≤ ((2 / δ) ^ 3 * (80 * Real.log |t|)) *
              ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 := by
            calc 1 ≤ ‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 *
                  ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 *
                  ‖riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖ := h341
              _ = (‖riemannZeta (1 + (δ : ℂ))‖ ^ 3 *
                  ‖riemannZeta (1 + (δ : ℂ) + 2 * I * (t : ℂ))‖) *
                  ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 := by ring
              _ ≤ ((2 / δ) ^ 3 * (80 * Real.log |t|)) *
                  ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 :=
                  mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (norm_nonneg _) 4)
          have hcoef_pos : 0 < (2 / δ) ^ 3 * (80 * Real.log |t|) := by positivity
          have hlb : 1 / ((2 / δ) ^ 3 * (80 * Real.log |t|)) ≤
              ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 :=
            (div_le_iff₀' hcoef_pos).mpr (by linarith)
          have hcmp : (u ^ 3 / (6 * Real.log |t|)) ^ 4 ≤
              1 / ((2 / δ) ^ 3 * (80 * Real.log |t|)) := by
            have heq1 : (u ^ 3 / (6 * Real.log |t|)) ^ 4 =
                u ^ 12 / (1296 * (Real.log |t|) ^ 4) := by ring
            have heq2 : 1 / ((2 / δ) ^ 3 * (80 * Real.log |t|)) =
                u ^ 12 / (640 * Real.log |t|) := by
              simp only [δ]; field_simp [hu_pos.ne', hlog_pos.ne']; ring
            rw [heq1, heq2]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have hpow3 : 1 ≤ (Real.log |t|) ^ 3 := one_le_pow₀ hlog_ge1
            have : (Real.log |t|) ^ 4 = Real.log |t| * (Real.log |t|) ^ 3 := by ring
            nlinarith
          linarith
        by_contra hlt
        push Not at hlt
        have hlt4 : ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))‖ ^ 4 <
            (u ^ 3 / (6 * Real.log |t|)) ^ 4 :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
        linarith
      have hseg_diff : ‖riemannZeta (1 + (δ : ℂ) + I * (t : ℂ)) - riemannZeta s‖ ≤
          2560 * δ * (Real.log |t|) ^ 2 := by
        set γ : ℝ → ℂ := fun x ↦ riemannZeta ((x : ℂ) + I * (t : ℂ))
        have hs_eq : s = ((s.re : ℂ) + I * (t : ℂ)) := by
          apply Complex.ext <;> simp [t]
        have hγ_s : γ s.re = riemannZeta s := by simp only [γ, ← hs_eq]
        have hγ_d : γ (1 + δ) = riemannZeta (1 + (δ : ℂ) + I * (t : ℂ)) := by
          simp only [γ]; push_cast; rfl
        rw [← hγ_d, ← hγ_s]
        have hdiff_on : ∀ x ∈ Icc s.re (1 + δ),
            HasDerivAt γ (deriv riemannZeta ((x : ℂ) + I * (t : ℂ))) x := by
          intro x _
          have hne1 : ((x : ℂ) + I * (t : ℂ)) ≠ 1 := fun h ↦ by
            have h0 := congr_arg Complex.im h; simp at h0; simp [h0] at ht4; linarith
          have h1 : HasDerivAt (fun z : ℂ ↦ riemannZeta (z + I * (t : ℂ)))
              (deriv riemannZeta ((x : ℂ) + I * (t : ℂ))) (x : ℂ) :=
            (differentiableAt_riemannZeta hne1).hasDerivAt.comp_add_const (x : ℂ) (I * (t : ℂ))
          exact h1.comp_ofReal
        have hbd_deriv : ∀ x ∈ Icc s.re (1 + δ),
            ‖deriv γ x‖ ≤ 1280 * (Real.log |t|) ^ 2 := by
          intro x hx
          rw [(hdiff_on x hx).deriv]
          have hxim : |((x : ℂ) + I * (t : ℂ)).im| = |t| := by simp
          have hxre_lo : 1 - 1 / (8 * Real.log |((x : ℂ) + I * (t : ℂ)).im|) ≤
              ((x : ℂ) + I * (t : ℂ)).re := by
            rw [hxim]; simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
              mul_zero, sub_self, add_zero]
            have hcmp : c₀ / (Real.log |t|) ^ 12 ≤ 1 / (8 * Real.log |t|) := by
              simp only [c₀]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hpow11 : 1 ≤ (Real.log |t|) ^ 11 := one_le_pow₀ hlog_ge1
              have h12 : (Real.log |t|) ^ 12 = Real.log |t| * (Real.log |t|) ^ 11 := by ring
              have : (8 : ℝ) ≤ (40000 : ℝ) ^ 4 := by norm_num
              nlinarith
            linarith [hx.1]
          have hxre_hi : ((x : ℂ) + I * (t : ℂ)).re ≤ 3 / 2 := by
            simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
              sub_self, add_zero]
            linarith [hx.2]
          simpa [hxim] using norm_deriv_riemannZeta_le_of_log_strip (by rwa [hxim]) hxre_lo hxre_hi
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun x hx ↦ (hdiff_on x hx).differentiableAt) hbd_deriv (convex_Icc s.re (1 + δ))
          (left_mem_Icc.mpr hright.le) (right_mem_Icc.mpr hright.le)
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hright.le)] at hmvt
        have hlen : 1 + δ - s.re ≤ 2 * δ := by linarith [hδ_eq]
        calc ‖γ (1 + δ) - γ s.re‖ ≤ 1280 * (Real.log |t|) ^ 2 * (1 + δ - s.re) := hmvt
          _ ≤ 1280 * (Real.log |t|) ^ 2 * (2 * δ) :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = 2560 * δ * (Real.log |t|) ^ 2 := by ring
      have hdiff_small : 2560 * δ * (Real.log |t|) ^ 2 ≤ (1 / 12) * (u ^ 3 / Real.log |t|) := by
        have hid : 2560 * δ * (Real.log |t|) ^ 2 = (2560 / 40000) * (u ^ 3 / Real.log |t|) := by
          simp only [δ, u]; field_simp [hlog_pos.ne']
        rw [hid]
        have : (2560 : ℝ) / 40000 ≤ 1 / 12 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have hz_lb : (1 / 12) * (u ^ 3 / Real.log |t|) ≤ ‖riemannZeta s‖ := by
        have htri := norm_sub_norm_le
          (riemannZeta (1 + (δ : ℂ) + I * (t : ℂ))) (riemannZeta s)
        have hsixth : u ^ 3 / (6 * Real.log |t|) = (1 / 6) * (u ^ 3 / Real.log |t|) := by ring
        linarith
      have hz_pos : 0 < ‖riemannZeta s‖ := lt_of_lt_of_le (by positivity) hz_lb
      have hz_ne : riemannZeta s ≠ 0 := norm_pos_iff.mp hz_pos
      refine ⟨hz_ne, ?_⟩
      have hs_lo8 : 1 - 1 / (8 * Real.log |s.im|) ≤ s.re := by
        have hcmp : c₀ / (Real.log |t|) ^ 12 ≤ 1 / (8 * Real.log |t|) := by
          simp only [c₀]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow11 : 1 ≤ (Real.log |t|) ^ 11 := one_le_pow₀ hlog_ge1
          have h12 : (Real.log |t|) ^ 12 = Real.log |t| * (Real.log |t|) ^ 11 := by ring
          have : (8 : ℝ) ≤ (40000 : ℝ) ^ 4 := by norm_num
          nlinarith
        linarith
      have hderiv_s := norm_deriv_riemannZeta_le_of_log_strip ht hs_lo8 (by linarith)
      rw [norm_div, norm_neg]
      have hlb_eq : (1 / 12) * (u ^ 3 / Real.log |t|) =
          1 / (12 * (40000 : ℝ) ^ 3 * (Real.log |t|) ^ 10) := by
        simp only [u]; field_simp [hlog_pos.ne']
      have hC_ge : 1280 * 12 * (40000 : ℝ) ^ 3 ≤ C₀ :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
          ≤ (1280 * (Real.log |t|) ^ 2) / (1 / (12 * (40000 : ℝ) ^ 3 * (Real.log |t|) ^ 10)) :=
            div_le_div₀ (by positivity) hderiv_s (by positivity) (by linarith)
        _ = (1280 * 12 * (40000 : ℝ) ^ 3) * (Real.log |t|) ^ 12 := by
            field_simp [hlog_pos.ne']
        _ ≤ C₀ * (Real.log |t|) ^ 12 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · intro s ht hre_lo hre_hi hs1
    have hsK' : s ∈ K' := ⟨⟨hre_lo, hre_hi⟩, abs_le.mp ht⟩
    have hz1_nz : riemannZeta₁ s ≠ 0 := hK'_nz s hsK'
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hz_nz : riemannZeta s ≠ 0 := by
      rw [riemannZeta_eq_inv_sub_mul hs1]
      exact mul_ne_zero (inv_ne_zero hsm1) hz1_nz
    refine ⟨hz_nz, ?_⟩
    have hderiv_rel : deriv riemannZeta s =
        -((s - 1)⁻¹) ^ 2 * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s :=
      deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1
    have hEq : -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹ =
        -(deriv riemannZeta₁ s / riemannZeta₁ s) := by
      rw [hderiv_rel, riemannZeta_eq_inv_sub_mul hs1]
      field_simp [hsm1, hz1_nz]
      ring
    rw [hEq]
    have hM_le : M₀ ≤ C₀ := le_trans (le_max_right 1 M₀) (le_max_left _ _)
    exact le_trans (hM₀ s hsK') hM_le

end

end Papers.arxiv_2303_09204
