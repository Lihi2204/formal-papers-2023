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

public import Papers.arxiv_2302_09623.IntegralRepAndMain
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# KMM Integral Inequality, Pointwise Partial Derivative Bounds, and Hölder Continuity

This module proves the KMM integral inequality (`main.tex:694-696`), Proposition 3.3
(`main.tex:675-699`), Gehring--Martio's Proposition 3.5 (`main.tex:707-711`), and Proposition 3.4
(`main.tex:702-704`) from Section 3 of Adel Khalfallah and Miodrag Mateljević, *Estimates of
partial derivatives for harmonic functions on the unit disc* (`arXiv:2302.09623v1`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Nat

namespace Papers.arxiv_2302_09623

local instance instProbUnitCirclePH :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

local instance instFactOnePosPH : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### KMM Integral Inequality and Proposition 3.3 (`main.tex:675-699`) -/

private lemma binom_gamma_eq {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Ring.choose (s + (n : ℝ) - 1) n = Real.Gamma (s + n) / ((n ! : ℝ) * Real.Gamma s) := by
  induction n with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos hs).ne']
  | succ n ih =>
    have hrec := Ring.choose_smul_choose (s + ((n + 1 : ℕ) : ℝ) - 1) (k := 1) (Nat.succ_pos n)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.succ_sub_one,
      Nat.succ_eq_add_one, Nat.cast_one] at hrec
    have h1 : s + ((n + 1 : ℕ) : ℝ) - 1 - 1 = s + (n : ℝ) - 1 := by push_cast; ring
    have h2 : s + ((n + 1 : ℕ) : ℝ) - 1 = s + (n : ℝ) := by push_cast; ring
    rw [h1, h2] at hrec
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hchoose : Ring.choose (s + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
        (s + n) / (n + 1 : ℕ) * Ring.choose (s + n - 1) n := by
      rw [h2]
      field_simp [hn1_pos.ne']
      linarith [hrec]
    have hgam : Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) = (s + n) * Real.Gamma (s + n) := by
      rw [show s + ((n + 1 : ℕ) : ℝ) = (s + (n : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    rw [hchoose, ih, hgam, Nat.factorial_succ, Nat.cast_mul]
    field_simp [(Real.Gamma_pos_of_pos hs).ne', hn1_pos.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma binom_nonneg_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 ≤ Ring.choose (s + (n : ℝ) - 1) n := by
  rw [binom_gamma_eq hs n]
  exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos hs).le)

private lemma gamma_mul_prod_range_eq {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma s * (∏ j ∈ Finset.range (n + 1), (s + (j : ℝ))) =
      Real.Gamma (s + ((n + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero,
      Nat.cast_one, Real.Gamma_add_one hs.ne', mul_comm]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih,
      show s + ((n + 1 + 1 : ℕ) : ℝ) = (s + ((n + 1 : ℕ) : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), mul_comm]

private lemma binom_sq_le_gamma_mul_binom {a : ℝ} (ha : 0 < a) (n : ℕ) :
    let b : ℝ := (a + 1) / 2
    Ring.choose (b + (n : ℝ) - 1) n ^ 2 ≤
      (Real.Gamma a / Real.Gamma b ^ 2) * Ring.choose (a + (n : ℝ) - 1) n := by
  intro b
  have hb : 0 < b := by dsimp only [b]; positivity
  let g : ℕ → ℝ := fun m ↦ Real.Gamma (b + m) ^ 2 / ((m ! : ℝ) * Real.Gamma (a + m))
  have hg_mono : Monotone g := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    have hgb : Real.Gamma (b + ((m + 1 : ℕ) : ℝ)) = (b + m) * Real.Gamma (b + m) := by
      rw [show b + ((m + 1 : ℕ) : ℝ) = (b + (m : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hga : Real.Gamma (a + ((m + 1 : ℕ) : ℝ)) = (a + m) * Real.Gamma (a + m) := by
      rw [show a + ((m + 1 : ℕ) : ℝ) = (a + (m : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    have hstep : g (m + 1) = g m * ((b + m) ^ 2 / (((m + 1 : ℕ) : ℝ) * (a + m))) := by
      dsimp only [g]
      rw [hgb, hga, Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm]
      congr 1 <;> ring
    have hgm_pos : 0 ≤ g m := div_nonneg (sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
    have hge1 : 1 ≤ (b + m) ^ 2 / (((m + 1 : ℕ) : ℝ) * (a + m)) := by
      rw [one_le_div (by positivity)]
      have hsq : 0 ≤ ((a - 1) / 2) ^ 2 := sq_nonneg _
      dsimp only [b]
      push_cast
      nlinarith
    rw [hstep]
    exact le_mul_of_one_le_right hgm_pos hge1
  have hgam_seq : ∀ {s : ℝ} (hs : 0 < s) (m : ℕ), 0 < m →
      Real.Gamma (s + ((m + 1 : ℕ) : ℝ)) =
        (m : ℝ) ^ s * (m ! : ℝ) * (Real.Gamma s / Real.GammaSeq s m) := by
    intro s hs m hm
    have hprod_pos : 0 < ∏ j ∈ Finset.range (m + 1), (s + (j : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by positivity
    have hseq_pos : 0 < Real.GammaSeq s m := by
      rw [Real.GammaSeq]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _) (by positivity))
        hprod_pos
    rw [ ← gamma_mul_prod_range_eq hs m, Real.GammaSeq]
    field_simp [hprod_pos.ne', hseq_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) s).ne']
  have hg_tendsto : Tendsto g atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hratio : Tendsto (fun m : ℕ ↦
        ((m : ℝ) / ((m : ℝ) + 1)) *
          ((Real.Gamma b / Real.GammaSeq b m) ^ 2 / (Real.Gamma a / Real.GammaSeq a m)))
        atTop (𝓝 1) := by
      have hm_div : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards with m
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hm1]
        ring
      have hgb_lim : Tendsto (fun m : ℕ ↦ Real.Gamma b / Real.GammaSeq b m) atTop (𝓝 1) := by
        rw [← div_self (Real.Gamma_pos_of_pos hb).ne']
        exact tendsto_const_nhds.div (Real.GammaSeq_tendsto_Gamma b)
          (Real.Gamma_pos_of_pos hb).ne'
      have hga_lim : Tendsto (fun m : ℕ ↦ Real.Gamma a / Real.GammaSeq a m) atTop (𝓝 1) := by
        rw [← div_self (Real.Gamma_pos_of_pos ha).ne']
        exact tendsto_const_nhds.div (Real.GammaSeq_tendsto_Gamma a)
          (Real.Gamma_pos_of_pos ha).ne'
      simpa using hm_div.mul ((hgb_lim.pow 2).div hga_lim one_ne_zero)
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpow_2b : ((m : ℝ) ^ b) ^ 2 = (m : ℝ) * (m : ℝ) ^ a := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ b) 2, ← Real.rpow_mul hm_pos.le]
      have h2b : b * ((2 : ℕ) : ℝ) = 1 + a := by dsimp only [b]; push_cast; ring
      rw [h2b, Real.rpow_add hm_pos, Real.rpow_one]
    dsimp only [g]
    rw [hgam_seq hb m hm, hgam_seq ha m hm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hma_ne : (m : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hm_pos a).ne'
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    calc
      ((m : ℝ) / ((m : ℝ) + 1)) *
          ((Real.Gamma b / Real.GammaSeq b m) ^ 2 / (Real.Gamma a / Real.GammaSeq a m))
          = ((m : ℝ) * (m : ℝ) ^ a * (m ! : ℝ) ^ 2 *
              (Real.Gamma b / Real.GammaSeq b m) ^ 2) /
            ((((m : ℝ) + 1) * (m ! : ℝ)) *
              ((m : ℝ) ^ a * (m ! : ℝ) * (Real.Gamma a / Real.GammaSeq a m))) := by
            field_simp [hfac_ne, hma_ne, hm1_ne]
      _ = (((m : ℝ) ^ b * (m ! : ℝ) * (Real.Gamma b / Real.GammaSeq b m)) ^ 2) /
            ((((m : ℝ) + 1) * (m ! : ℝ)) *
              ((m : ℝ) ^ a * (m ! : ℝ) * (Real.Gamma a / Real.GammaSeq a m))) := by
            rw [← hpow_2b]; ring
  have hg_le_one : g n ≤ 1 :=
    ge_of_tendsto hg_tendsto (eventually_atTop.mpr ⟨n, fun m hm ↦ hg_mono hm⟩)
  have hga_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hgb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hgan_pos : 0 < Real.Gamma (a + n) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [binom_gamma_eq hb n, binom_gamma_eq ha n]
  have h1 : Real.Gamma (b + n) ^ 2 ≤ (n ! : ℝ) * Real.Gamma (a + n) :=
    (div_le_one (mul_pos hfac_pos hgan_pos)).mp hg_le_one
  calc
    (Real.Gamma (b + n) / ((n ! : ℝ) * Real.Gamma b)) ^ 2
        = Real.Gamma (b + n) ^ 2 / ((n ! : ℝ) ^ 2 * Real.Gamma b ^ 2) := by ring
    _ ≤ ((n ! : ℝ) * Real.Gamma (a + n)) / ((n ! : ℝ) ^ 2 * Real.Gamma b ^ 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
    _ = (Real.Gamma a / Real.Gamma b ^ 2) *
          (Real.Gamma (a + n) / ((n ! : ℝ) * Real.Gamma a)) := by
          field_simp [hga_pos.ne', hgb_pos.ne', hfac_pos.ne']

private lemma integral_fourier_unitAddCircle (k : ℤ) :
    ∫ s : UnitAddCircle, (fourier k s : ℂ) = if k = 0 then 1 else 0 := by
  have hmk : ∫ s : UnitAddCircle, (fourier k s : ℂ) =
      ∫ t in (0 : ℝ)..1, (fourier k (t : UnitAddCircle) : ℂ) := by
    have hmap : Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) =
        (volume : Measure UnitAddCircle) := by
      simpa using (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq
    rw [intervalIntegral.integral_of_le zero_le_one, ← hmap,
      integral_map AddCircle.measurable_mk'.aemeasurable
        (fourier k).continuous.aestronglyMeasurable]
  rw [hmk]
  split_ifs with hk
  · subst hk; simp
  · have hderiv : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)))
        (fourier k (t : UnitAddCircle) : ℂ) t := by
      intro t
      have hc_ne : 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hl : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * w)
          (2 * Real.pi * Complex.I * (k : ℂ)) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul _
      have he := (((Complex.hasDerivAt_exp _).comp (t : ℂ) hl).const_mul
        (2 * Real.pi * Complex.I * (k : ℂ))⁻¹).comp_ofReal
      refine he.congr_deriv ?_
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]
      field_simp [hc_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (((fourier k).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).intervalIntegrable 0 1)]
    have hper : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_comm _ (k : ℂ), Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hper, sub_self]

/-- **KMM integral inequality** (`main.tex:694-696`, citing Khalfallah--Mateljević--Mhamdi,
Proposition 1.1): for every $a > 0$ and every $z \in \mathbb{D}$,
$$\int_{\mathbb{T}} \frac{d\mu(w)}{\|1 - z \bar{w}\|^{a + 1}} \le
\frac{\Gamma(a)}{\Gamma((a + 1) / 2)^2} \cdot \frac{1}{(1 - \|z\|^2)^a}.$$ -/
theorem kmm_integral_bound {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ w, ‖1 - z * conj w‖ ^ (-(a + 1)) ∂Complex.unitCircleMeasure ≤
      (Real.Gamma a / Real.Gamma ((a + 1) / 2) ^ 2) / (1 - ‖z‖ ^ 2) ^ a := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set b : ℝ := (a + 1) / 2
  have hb : 0 < b := by dsimp only [b]; positivity
  rw [integral_unitCircleMeasure_eq_unitAddCircle]
  let c : ℕ → ℝ := fun n ↦ Ring.choose (b + (n : ℝ) - 1) n
  let S : ℕ → UnitAddCircle → ℂ := fun N s ↦
    ∑ n ∈ Finset.range N, (c n : ℂ) * z ^ n * (conj (toUnitCircle s)) ^ n
  let ψ : UnitAddCircle → ℂ := fun s ↦ 1 / (1 - z * conj (toUnitCircle s)) ^ (b : ℂ)
  have hψ_norm_sq : ∀ s : UnitAddCircle, ‖ψ s‖ ^ 2 =
      ‖1 - z * conj (toUnitCircle s)‖ ^ (-(a + 1)) := by
    intro s
    have hpos : 0 < ‖1 - z * conj (toUnitCircle s)‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h1 : ‖z * conj (toUnitCircle s)‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, RCLike.norm_conj, norm_toUnitCircle, mul_one] at h1
      exact hnorm.ne h1
    dsimp only [ψ]
    rw [norm_div, norm_one, Complex.norm_cpow_real, div_pow, one_pow,
      ← Real.rpow_natCast (_ ^ b) 2, ← Real.rpow_mul hpos.le,
      show b * ((2 : ℕ) : ℝ) = a + 1 by dsimp only [b]; push_cast; ring,
      Real.rpow_neg hpos.le, one_div]
  simp_rw [← hψ_norm_sq]
  have hS_tendsto : ∀ s : UnitAddCircle, Tendsto (fun N ↦ ‖S N s‖ ^ 2) atTop (𝓝 (‖ψ s‖ ^ 2)) := by
    intro s
    refine ((continuous_pow 2).continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp ?_))
    have hw_eball : z * conj (toUnitCircle s) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_mul, RCLike.norm_conj,
        norm_toUnitCircle, mul_one, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hnorm
    have hfp := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (b : ℂ)).hasSum hw_eball
    rw [zero_add] at hfp
    have hfp' : HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n * (conj (toUnitCircle s)) ^ n) (ψ s) := by
      refine hfp.congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow, ← mul_assoc]
      congr 2
      dsimp only [c]
      simpa using Complex.ofReal_choose (b + (n : ℝ) - 1) n
    exact hfp'.tendsto_sum_nat
  have hreal_b : HasSum (fun n : ℕ ↦ c n * ‖z‖ ^ n) (1 / (1 - ‖z‖) ^ b) := by
    have hz_eball : ‖z‖ ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg z),
        ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hnorm
    have hr := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum hz_eball
    rw [zero_add] at hr
    exact hr.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  set M : ℝ := 1 / (1 - ‖z‖) ^ b
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; exact div_nonneg zero_le_one (Real.rpow_pos_of_pos (sub_pos.mpr hnorm) b).le
  have hS_bound : ∀ N : ℕ, ∀ s : UnitAddCircle, ‖‖S N s‖ ^ 2‖ ≤ M ^ 2 := by
    intro N s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖S N s‖ ≤ M := by
      calc
        ‖S N s‖ ≤ ∑ n ∈ Finset.range N, ‖(c n : ℂ) * z ^ n * (conj (toUnitCircle s)) ^ n‖ :=
          norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, c n * ‖z‖ ^ n := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_of_nonneg (binom_nonneg_of_pos hb n),
                norm_pow, norm_pow, RCLike.norm_conj, norm_toUnitCircle, one_pow, mul_one]
        _ ≤ M := sum_le_hasSum (Finset.range N)
              (fun n _ ↦ mul_nonneg (binom_nonneg_of_pos hb n) (pow_nonneg (norm_nonneg z) n))
              hreal_b
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hS_cont : ∀ N : ℕ, Continuous (S N) := by
    intro N
    dsimp only [S]
    refine Finset.induction_on (Finset.range N) continuous_const fun k u hk ih ↦ ?_
    simp_rw [Finset.sum_insert hk]
    exact (continuous_const.mul
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp continuous_toUnitCircle).pow k)).add ih
  have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (fun s ↦ ‖S N s‖ ^ 2) volume := fun N ↦
    ((continuous_pow 2).comp (continuous_norm.comp (hS_cont N))).aestronglyMeasurable
  have hint_lim : Tendsto (fun N ↦ ∫ s : UnitAddCircle, ‖S N s‖ ^ 2) atTop
      (𝓝 (∫ s : UnitAddCircle, ‖ψ s‖ ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2) hS_meas (integrable_const _)
      (fun N ↦ Eventually.of_forall (hS_bound N)) (Eventually.of_forall hS_tendsto)
  have hparseval_N : ∀ N : ℕ, ∫ s : UnitAddCircle, ‖S N s‖ ^ 2 =
      ∑ n ∈ Finset.range N, c n ^ 2 * (‖z‖ ^ 2) ^ n := by
    intro N
    have hre_eq : ∀ s : UnitAddCircle, (‖S N s‖ ^ 2 : ℝ) = (S N s * conj (S N s)).re := by
      intro s
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hre_eq]
    have hprod_cont : Continuous (fun s : UnitAddCircle ↦ S N s * conj (S N s)) :=
      (hS_cont N).mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp (hS_cont N))
    have hre_int := ((Complex.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm
      (hprod_cont.integrable_of_hasCompactSupport (μ := (volume : Measure UnitAddCircle))
        (HasCompactSupport.of_compactSpace _))).symm
    dsimp only [Function.comp_def, Complex.reCLM_apply] at hre_int
    rw [← hre_int]
    have hexp_sum : ∀ s : UnitAddCircle, S N s * conj (S N s) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ((c m : ℂ) * (c n : ℂ) * z ^ m * conj z ^ n) *
            (fourier ((n : ℤ) - (m : ℤ)) s : ℂ) := by
      intro s
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hfour : (conj (toUnitCircle s)) ^ m * (toUnitCircle s) ^ n =
          (fourier ((n : ℤ) - (m : ℤ)) s : ℂ) := by
        have ht : toUnitCircle s = (fourier 1 s : ℂ) := by
          rw [toUnitCircle_def, fourier_apply, one_smul]
        have htc : conj (toUnitCircle s) = (fourier (-1) s : ℂ) := by
          rw [toUnitCircle_def, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, fourier_apply,
            neg_one_smul]
        have hpow_f : ∀ (k : ℤ) (j : ℕ), (fourier k s : ℂ) ^ j = (fourier ((j : ℤ) * k) s : ℂ) := by
          intro k j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, ih, ← fourier_add]
            congr 2; push_cast; ring
        rw [htc, ht, hpow_f (-1) m, hpow_f 1 n, ← fourier_add]
        congr 2; ring
      simp only [map_mul, map_pow, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      calc
        (c m : ℂ) * z ^ m * conj (toUnitCircle s) ^ m *
            ((c n : ℂ) * conj z ^ n * toUnitCircle s ^ n)
            = ((c m : ℂ) * (c n : ℂ) * z ^ m * conj z ^ n) *
                (conj (toUnitCircle s) ^ m * toUnitCircle s ^ n) := by ring
        _ = ((c m : ℂ) * (c n : ℂ) * z ^ m * conj z ^ n) *
              (fourier ((n : ℤ) - (m : ℤ)) s : ℂ) := by rw [hfour]
    have hint_sum : ∀ (t : Finset ℕ) (F₀ : ℕ → UnitAddCircle → ℂ),
        (∀ i ∈ t, Integrable (F₀ i) (volume : Measure UnitAddCircle)) →
        Integrable (fun s ↦ ∑ i ∈ t, F₀ i s) (volume : Measure UnitAddCircle) ∧
          (∫ s : UnitAddCircle, ∑ i ∈ t, F₀ i s) = ∑ i ∈ t, ∫ s : UnitAddCircle, F₀ i s := by
      intro t F₀ hF₀
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a u ha ih =>
        obtain ⟨hint_u, heq_u⟩ := ih (fun i hi ↦ hF₀ i (Finset.mem_cons_of_mem hi))
        have hint_a := hF₀ a (Finset.mem_cons_self a u)
        simp_rw [Finset.sum_cons]
        exact ⟨hint_a.add hint_u, by rw [integral_add hint_a hint_u, heq_u]⟩
    have hint_term : ∀ (m n : ℕ), Integrable
        (fun s : UnitAddCircle ↦ ((c m : ℂ) * (c n : ℂ) * z ^ m * conj z ^ n) *
          (fourier ((n : ℤ) - (m : ℤ)) s : ℂ))
        (volume : Measure UnitAddCircle) := fun m n ↦
      (continuous_const.mul
        (fourier ((n : ℤ) - (m : ℤ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [hexp_sum]
    rw [(hint_sum (Finset.range N) _ fun m _ ↦
      (hint_sum (Finset.range N) _ fun n _ ↦ hint_term m n).1).2]
    have hinner : ∀ m ∈ Finset.range N,
        ∫ s : UnitAddCircle, ∑ n ∈ Finset.range N,
            ((c m : ℂ) * (c n : ℂ) * z ^ m * conj z ^ n) *
              (fourier ((n : ℤ) - (m : ℤ)) s : ℂ) =
          (((c m ^ 2 * (‖z‖ ^ 2) ^ m) : ℝ) : ℂ) := by
      intro m hm
      rw [(hint_sum (Finset.range N) _ fun n _ ↦ hint_term m n).2]
      simp_rw [integral_const_mul, integral_fourier_unitAddCircle]
      have hsingle : ∀ n ∈ Finset.range N, n ≠ m →
          ((c m : ℂ) * (c n : ℂ) * z ^ m * conj z ^ n) *
            (if (n : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
        intro n _ hnm
        have hne : (n : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hnm)
        simp [hne]
      rw [Finset.sum_eq_single m hsingle (fun hnot ↦ (hnot hm).elim), sub_self]
      simp only [↓reduceIte, mul_one]
      have hzz : z ^ m * conj z ^ m = (((‖z‖ ^ 2) ^ m : ℝ) : ℂ) := by
        rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [show (c m : ℂ) * (c m : ℂ) * z ^ m * conj z ^ m =
        ((c m : ℂ) * (c m : ℂ)) * (z ^ m * conj z ^ m) by ring, hzz]
      push_cast; ring
    rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hreal_a : HasSum (fun n : ℕ ↦ Ring.choose (a + (n : ℝ) - 1) n * (‖z‖ ^ 2) ^ n)
      (1 / (1 - ‖z‖ ^ 2) ^ a) := by
    have hz2_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hz2_eball : ‖z‖ ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
        ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz2_lt
    have hr := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hz2_eball
    rw [zero_add] at hr
    exact hr.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ (Real.Gamma a / Real.Gamma b ^ 2) *
        ∑ n ∈ Finset.range N, Ring.choose (a + (n : ℝ) - 1) n * (‖z‖ ^ 2) ^ n)
      atTop (𝓝 ((Real.Gamma a / Real.Gamma b ^ 2) / (1 - ‖z‖ ^ 2) ^ a)) := by
    have hr := hreal_a.tendsto_sum_nat.const_mul (Real.Gamma a / Real.Gamma b ^ 2)
    rwa [mul_one_div] at hr
  refine le_of_tendsto_of_tendsto hint_lim hrhs_lim (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [hparseval_N N, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hcoef := binom_sq_le_gamma_mul_binom ha n
  have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (sq_nonneg ‖z‖) n)
  simpa only [c, b, mul_assoc] using hmul

/-- **Proposition 3.3** (`main.tex:675-684`): let $p \in (1, \infty)$ with Hölder conjugate $q$,
and set $C_p = (\Gamma(q - 1) / \Gamma(q / 2)^2)^{1 / q} > 0$. For every absolutely continuous
$F$ on $\mathbb{T}$ with $\dot{F} \in L^p(\mathbb{T})$, $f = P[F]$, and $z \in \mathbb{D}$:
1. $\max(\|f_z(z)\|, \|f_{\bar{z}}(z)\|) \le \frac{C_p \|\dot{F}\|_{L^p}}{(1 - \|z\|^2)^{1/p}}$, and
2. $\|Df(z)\| \le \frac{2 C_p \|\dot{F}\|_{L^p}}{(1 - \|z\|^2)^{1/p}}$. -/
theorem prop_pointwise_partials_bound {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) {q : ℝ}
    (hpq : p.toReal.HolderConjugate q) {F : ℂ → ℂ} (hF : IsBoundaryAC F)
    (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let C_p : ℝ := (Real.Gamma (q - 1) / Real.Gamma (q / 2) ^ 2) ^ (1 / q)
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    0 < C_p ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        max ‖Complex.planarWirtingerDeriv f z‖ ‖Complex.planarWirtingerDerivBar f z‖ ≤
            C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) ∧
          ‖fderiv ℝ f z‖ ≤
            2 * C_p * circleLpNorm p (boundaryAngularDeriv F) /
              (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by
  intro C_p f
  have hq_pos : 0 < q := hpq.right_pos
  have hp_pos : 0 < p.toReal := hpq.left_pos
  have hq1 : 1 < q := by
    have hinv := hpq.inv_add_inv_eq_inv
    rw [inv_one] at hinv
    have hlt1 : q⁻¹ < 1 := by linarith [inv_pos.mpr hp_pos]
    have hm := mul_lt_mul_of_pos_right hlt1 hq_pos
    rwa [inv_mul_cancel₀ hq_pos.ne', one_mul] at hm
  have hqm1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hCp_pos : 0 < C_p := by
    dsimp only [C_p]
    exact Real.rpow_pos_of_pos
      (div_pos (Real.Gamma_pos_of_pos hqm1_pos) (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)) _
  refine ⟨hCp_pos, fun z hz ↦ ?_⟩
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  obtain ⟨hfz_int, hfzb_int, _, _⟩ := prop_integral_rep_partials hF hz
  have hker_eq : ∀ᵐ w ∂Complex.unitCircleMeasure,
      ‖w - z‖ = ‖1 - z * conj w‖ ∧ ‖conj w - conj z‖ = ‖1 - z * conj w‖ := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [Complex.unitCircleSet_def, mem_sphere_zero_iff_norm] at hw
    have hw_conj : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
    have h1 : w - z = w * (1 - z * conj w) := by
      calc
        w - z = w - z * (w * conj w) := by rw [hw_conj, mul_one]
        _ = w * (1 - z * conj w) := by ring
    have h2 : ‖conj w - conj z‖ = ‖w - z‖ := by
      rw [← map_sub, RCLike.norm_conj]
    rw [h2, h1, norm_mul, hw, one_mul]
    exact ⟨rfl, rfl⟩
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop.ne
  have hF'_real : MemLp (fun w ↦ ‖boundaryAngularDeriv F w‖) (ENNReal.ofReal p.toReal)
      Complex.unitCircleMeasure := by
    rw [hp_ofReal]; exact hF'.norm
  let K : ℂ → ℝ := fun w ↦ ‖1 - z * conj w‖⁻¹
  have hK_cont : ContinuousOn K Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    refine ContinuousOn.inv₀ ((continuousOn_const.sub (continuousOn_const.mul
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.continuousOn)).norm) fun w hw h0 ↦ ?_
    have h1 : 1 - z * conj w = 0 := norm_eq_zero.mp h0
    have hn : ‖z * conj w‖ = 1 := by rw [(sub_eq_zero.mp h1).symm, norm_one]
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at hn
    exact hnorm.ne hn
  obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  have hK_mem : MemLp K (ENNReal.ofReal q) Complex.unitCircleMeasure := by
    refine MemLp.of_bound
      (Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
        (hK_cont.comp_continuous Complex.continuous_unitCircleParam
          Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable) MK ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    exact hMK w hw
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
    hF'_real hK_mem
  have hLp_eq : (∫ w, ‖boundaryAngularDeriv F w‖ ^ p.toReal ∂Complex.unitCircleMeasure) ^
        (1 / p.toReal) = circleLpNorm p (boundaryAngularDeriv F) := by
    rw [circleLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hptop.ne
        hF'.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
        ((hF'.aestronglyMeasurable.norm.aemeasurable.pow
          aemeasurable_const).aestronglyMeasurable),
      ENNReal.toReal_rpow]
    congr 2
    refine lintegral_congr fun w ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hLq_le : (∫ w, K w ^ q ∂Complex.unitCircleMeasure) ^ (1 / q) ≤
      C_p / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by
    have hK_rpow : (∫ w, K w ^ q ∂Complex.unitCircleMeasure) =
        ∫ w, ‖1 - z * conj w‖ ^ (-((q - 1) + 1)) ∂Complex.unitCircleMeasure := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only [K]
      rw [Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
      congr 1; ring
    have hkmm := kmm_integral_bound hqm1_pos hz
    rw [show ((q - 1) + 1) / 2 = q / 2 by ring] at hkmm
    rw [hK_rpow]
    have hint_nn : 0 ≤ ∫ w, ‖1 - z * conj w‖ ^ (-((q - 1) + 1)) ∂Complex.unitCircleMeasure :=
      integral_nonneg fun w ↦ Real.rpow_nonneg (norm_nonneg _) _
    refine (Real.rpow_le_rpow hint_nn hkmm (by positivity)).trans_eq ?_
    rw [Real.div_rpow (div_pos (Real.Gamma_pos_of_pos hqm1_pos)
      (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)).le
      (Real.rpow_pos_of_pos h1mz2_pos _).le, ← Real.rpow_mul h1mz2_pos.le]
    have hexp : (q - 1) * (1 / q) = 1 / p.toReal := by
      have hinv := hpq.inv_add_inv_eq_inv
      rw [inv_one] at hinv
      field_simp [hp_pos.ne', hq_pos.ne'] at hinv ⊢
      linarith
    rw [hexp]
  have hfz_le : ‖Complex.planarWirtingerDeriv f z‖ ≤
      C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by
    rw [hfz_int, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have heq_int : ∫ w, ‖boundaryAngularDeriv F w / (w - z)‖ ∂Complex.unitCircleMeasure =
        ∫ w, ‖boundaryAngularDeriv F w‖ * K w ∂Complex.unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hker_eq] with w hw
      rw [norm_div, hw.1, div_eq_mul_inv]
    rw [heq_int]
    refine hholder.trans ?_
    rw [hLp_eq]
    calc
      circleLpNorm p (boundaryAngularDeriv F) *
          (∫ w, K w ^ q ∂Complex.unitCircleMeasure) ^ (1 / q)
          ≤ circleLpNorm p (boundaryAngularDeriv F) *
              (C_p / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal)) :=
            mul_le_mul_of_nonneg_left hLq_le (by rw [circleLpNorm_def]; exact ENNReal.toReal_nonneg)
      _ = C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by
            ring
  have hfzb_le : ‖Complex.planarWirtingerDerivBar f z‖ ≤
      C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by
    rw [hfzb_int, norm_neg, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have heq_int : ∫ w, ‖boundaryAngularDeriv F w / (conj w - conj z)‖
          ∂Complex.unitCircleMeasure =
        ∫ w, ‖boundaryAngularDeriv F w‖ * K w ∂Complex.unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hker_eq] with w hw
      rw [norm_div, hw.2, div_eq_mul_inv]
    rw [heq_int]
    refine hholder.trans ?_
    rw [hLp_eq]
    calc
      circleLpNorm p (boundaryAngularDeriv F) *
          (∫ w, K w ^ q ∂Complex.unitCircleMeasure) ^ (1 / q)
          ≤ circleLpNorm p (boundaryAngularDeriv F) *
              (C_p / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal)) :=
            mul_le_mul_of_nonneg_left hLq_le (by rw [circleLpNorm_def]; exact ENNReal.toReal_nonneg)
      _ = C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by
            ring
  have hmax : max ‖Complex.planarWirtingerDeriv f z‖ ‖Complex.planarWirtingerDerivBar f z‖ ≤
      C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) :=
    max_le hfz_le hfzb_le
  refine ⟨hmax, ?_⟩
  rw [Complex.norm_fderiv_eq_maxDirectionalStretch, Complex.maxDirectionalStretch_apply]
  calc
    ‖Complex.planarWirtingerDeriv f z‖ + ‖Complex.planarWirtingerDerivBar f z‖
        ≤ C_p * circleLpNorm p (boundaryAngularDeriv F) / (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) +
            C_p * circleLpNorm p (boundaryAngularDeriv F) /
              (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := add_le_add hfz_le hfzb_le
    _ = 2 * C_p * circleLpNorm p (boundaryAngularDeriv F) /
          (1 - ‖z‖ ^ 2) ^ (1 / p.toReal) := by ring

/-! ### Proposition 3.5 (Gehring--Martio, `main.tex:707-711`) and Proposition 3.4 -/

private lemma gehring_martio_norm_sub_le {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hdf : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ C / (1 - ‖z‖ ^ 2) ^ (1 - α)) :
    ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      ‖f z₁ - f z₂‖ ≤ ((2 / α + 1) * C) * ‖z₁ - z₂‖ ^ α := by
  have hdf_lin : ∀ ζ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f ζ‖ ≤ C / (1 - ‖ζ‖) ^ (1 - α) := by
    intro ζ hζ
    have hn : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have h1 : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hpos1 : 0 < 1 - ‖ζ‖ := sub_pos.mpr hn
    refine (hdf ζ hζ).trans ?_
    exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hpos1 _)
      (Real.rpow_le_rpow hpos1.le h1 (sub_nonneg.mpr hα1))
  intro z₁ hz₁ z₂ hz₂
  set δ : ℝ := ‖z₁ - z₂‖
  rcases eq_or_lt_of_le (norm_nonneg (z₁ - z₂)) with hδ0 | hδ_pos
  · have heq : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp hδ0.symm)
    rw [heq, sub_self, norm_zero, show δ = 0 from hδ0.symm, Real.zero_rpow hα0.ne', mul_zero]
  · set ρ : ℝ := max 0 (1 - δ)
    have hρ0 : 0 ≤ ρ := le_max_left _ _
    have hρ1 : ρ < 1 := max_lt zero_lt_one (by linarith)
    have h1mρ_le : 1 - ρ ≤ δ := by linarith [le_max_right 0 (1 - δ)]
    have hradial : ∀ z ∈ ball (0 : ℂ) 1,
        ‖f z - f ((ρ : ℂ) * z)‖ ≤ (C / α) * δ ^ α := by
      intro z hz
      have hnz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      let g : ℝ → ℂ := fun t ↦ f ((t : ℂ) * z) - f ((ρ : ℂ) * z)
      let g' : ℝ → ℂ := fun t ↦ fderiv ℝ f ((t : ℂ) * z) z
      let B : ℝ → ℝ := fun t ↦ (C / α) * ((1 - ρ) ^ α - (1 - t) ^ α)
      let B' : ℝ → ℝ := fun t ↦ C * (1 - t) ^ (α - 1)
      have htz_mem : ∀ t ∈ Icc ρ 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        intro t ht
        have ht0 : 0 ≤ t := hρ0.trans ht.1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht0]
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hnz
      have hg_cont : ContinuousOn g (Icc ρ 1) :=
        (hf.continuousOn.comp
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) htz_mem).sub
          continuousOn_const
      have hg_deriv : ∀ t ∈ Ico ρ 1, HasDerivWithinAt g (g' t) (Ici t) t := by
        intro t ht
        have hmem := htz_mem t ⟨ht.1, ht.2.le⟩
        have hdf_at : DifferentiableAt ℝ f ((t : ℂ) * z) :=
          ((hf _ hmem).contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt one_ne_zero
        have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
          simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const z)
        exact ((hdf_at.hasFDerivAt.comp_hasDerivAt t hlin).sub_const _).hasDerivWithinAt
      have hB_cont : ContinuousOn B (Icc ρ 1) :=
        continuousOn_const.mul (continuousOn_const.sub
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα0.le).continuousOn)
      have hB_deriv : ∀ t ∈ Ico ρ 1, HasDerivWithinAt B (B' t) (Ici t) t := by
        intro t ht
        have h1mt : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
        have hrp : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ α) (-1 * α * (1 - t) ^ (α - 1)) t :=
          ((hasDerivAt_id t).const_sub 1).rpow_const (Or.inl h1mt)
        have hBd : HasDerivAt B (B' t) t := by
          refine ((hrp.const_sub ((1 - ρ) ^ α)).const_mul (C / α)).congr_deriv ?_
          dsimp only [B']
          field_simp [hα0.ne']
        exact hBd.hasDerivWithinAt
      have hg_bound : ∀ t ∈ Ico ρ 1, ‖g' t‖ ≤ B' t := by
        intro t ht
        have ht0 : 0 ≤ t := hρ0.trans ht.1
        have hmem := htz_mem t ⟨ht.1, ht.2.le⟩
        have hle1 : ‖g' t‖ ≤ ‖fderiv ℝ f ((t : ℂ) * z)‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have hle2 : ‖fderiv ℝ f ((t : ℂ) * z)‖ * ‖z‖ ≤ ‖fderiv ℝ f ((t : ℂ) * z)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hnz.le
        have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
        have h1mtz : 1 - t ≤ 1 - ‖(t : ℂ) * z‖ := by
          rw [norm_mul, Complex.norm_of_nonneg ht0]
          nlinarith [norm_nonneg z, hnz.le]
        have hle3 : C / (1 - ‖(t : ℂ) * z‖) ^ (1 - α) ≤ C * (1 - t) ^ (α - 1) := by
          have hd := div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos h1mt_pos _)
            (Real.rpow_le_rpow h1mt_pos.le h1mtz (sub_nonneg.mpr hα1))
          refine hd.trans_eq ?_
          rw [div_eq_mul_inv, ← Real.rpow_neg h1mt_pos.le]
          congr 2; ring
        exact (hle1.trans hle2).trans ((hdf_lin _ hmem).trans hle3)
      have hfenc := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hg_cont hg_deriv
        (by simp [g, B]) hB_cont hB_deriv hg_bound ⟨hρ1.le, le_rfl⟩
      dsimp only [g, B] at hfenc
      rw [Complex.ofReal_one, one_mul, sub_self, Real.zero_rpow hα0.ne', sub_zero] at hfenc
      exact hfenc.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hρ1.le) h1mρ_le hα0.le) (div_nonneg hC hα0.le))
    have hchord : ‖f ((ρ : ℂ) * z₁) - f ((ρ : ℂ) * z₂)‖ ≤ C * δ ^ α := by
      rcases eq_or_lt_of_le hρ0 with hρ_zero | hρ_pos
      · rw [← hρ_zero, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, norm_zero]
        exact mul_nonneg hC (Real.rpow_nonneg hδ_pos.le α)
      · have hρ_eq : ρ = 1 - δ := by
          dsimp only [ρ] at hρ_pos ⊢
          rcases le_or_gt (1 - δ) 0 with hle | hgt
          · rw [max_eq_left hle] at hρ_pos; exact (lt_irrefl 0 hρ_pos).elim
          · exact max_eq_right hgt.le
        have hdiff_on : ∀ ζ ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℝ f ζ := fun ζ hζ ↦ by
          have hmem := closedBall_subset_ball hρ1 hζ
          exact ((hf _ hmem).contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt one_ne_zero
        have hbound_ball : ∀ ζ ∈ closedBall (0 : ℂ) ρ,
            ‖fderiv ℝ f ζ‖ ≤ C / δ ^ (1 - α) := by
          intro ζ hζ
          have hmem := closedBall_subset_ball hρ1 hζ
          have hn_le : ‖ζ‖ ≤ ρ := mem_closedBall_zero_iff.mp hζ
          have hδ_le : δ ≤ 1 - ‖ζ‖ := by linarith
          exact (hdf_lin ζ hmem).trans (div_le_div_of_nonneg_left hC
            (Real.rpow_pos_of_pos hδ_pos _) (Real.rpow_le_rpow hδ_pos.le hδ_le
              (sub_nonneg.mpr hα1)))
        have hz1_cb : (ρ : ℂ) * z₁ ∈ closedBall (0 : ℂ) ρ := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0]
          exact mul_le_of_le_one_right hρ0 (mem_ball_zero_iff.mp hz₁).le
        have hz2_cb : (ρ : ℂ) * z₂ ∈ closedBall (0 : ℂ) ρ := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0]
          exact mul_le_of_le_one_right hρ0 (mem_ball_zero_iff.mp hz₂).le
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_on hbound_ball
          (convex_closedBall 0 ρ) hz2_cb hz1_cb
        refine hmvt.trans ?_
        rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hρ0]
        have hρδ : ρ * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hρ1.le
        calc
          (C / δ ^ (1 - α)) * (ρ * δ)
              ≤ (C / δ ^ (1 - α)) * δ :=
                mul_le_mul_of_nonneg_left hρδ (div_nonneg hC (Real.rpow_pos_of_pos hδ_pos _).le)
          _ = C * (δ / δ ^ (1 - α)) := by ring
          _ = C * δ ^ α := by
                congr 1
                nth_rw 1 [← Real.rpow_one δ]
                rw [← Real.rpow_sub hδ_pos]
                congr 1; ring
    have h1 := hradial z₁ hz₁
    have h2 := hradial z₂ hz₂
    rw [norm_sub_rev (f z₂) (f ((ρ : ℂ) * z₂))] at h2
    calc
      ‖f z₁ - f z₂‖
          = ‖(f z₁ - f ((ρ : ℂ) * z₁)) +
              (f ((ρ : ℂ) * z₁) - f ((ρ : ℂ) * z₂)) +
              (f ((ρ : ℂ) * z₂) - f z₂)‖ := by congr 1; ring
      _ ≤ ‖f z₁ - f ((ρ : ℂ) * z₁)‖ + ‖f ((ρ : ℂ) * z₁) - f ((ρ : ℂ) * z₂)‖ +
            ‖f ((ρ : ℂ) * z₂) - f z₂‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (C / α) * δ ^ α + C * δ ^ α + (C / α) * δ ^ α :=
          add_le_add (add_le_add h1 hchord) h2
      _ = ((2 / α + 1) * C) * δ ^ α := by ring

/-- **Proposition 3.5** (`main.tex:707-711`, citing Gehring and Martio): if $f \in C^1(\mathbb{D})$
satisfies $\|Df(z)\| \le \frac{C}{(1 - \|z\|^2)^{1 - \alpha}}$ for all $z \in \mathbb{D}$ with
$0 < \alpha \le 1$ and $C > 0$, then $f$ is $\alpha$-Hölder continuous on $\mathbb{D}$ (with
explicit Hölder constant $M = (2 / \alpha + 1) C > 0$). -/
theorem gehring_martio_holder {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1))
    {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hdf : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ C / (1 - ‖z‖ ^ 2) ^ (1 - α)) :
    ∃ M : ℝ≥0, 0 < M ∧ HolderOnWith M (Real.toNNReal α) f (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ‖f z - f w‖ ≤ (M : ℝ) * ‖z - w‖ ^ α := by
  have hM_pos : 0 < (2 / α + 1) * C := mul_pos (by positivity) hC
  let M : ℝ≥0 := Real.toNNReal ((2 / α + 1) * C)
  have hM_coe : (M : ℝ) = (2 / α + 1) * C := Real.coe_toNNReal _ hM_pos.le
  have hnorm_le := gehring_martio_norm_sub_le hf hα0 hα1 hC.le hdf
  refine ⟨M, Real.toNNReal_pos.mpr hM_pos, ?_, fun z hz w hw ↦ by
    rw [hM_coe]; exact hnorm_le z hz w hw⟩
  intro z hz w hw
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α hα0.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul M.coe_nonneg, hM_coe]
  exact ENNReal.ofReal_le_ofReal (hnorm_le z hz w hw)

/-- **Proposition 3.4** (`main.tex:702-704`): for every $p \in (1, \infty)$ with Hölder conjugate
$q$, if $F$ is absolutely continuous on $\mathbb{T}$ with $\dot{F} \in L^p(\mathbb{T})$, then
$f = P[F]$ is $\frac{1}{q}$-Hölder continuous on $\mathbb{D}$. -/
theorem prop_poisson_holder {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ⊤) {q : ℝ}
    (hpq : p.toReal.HolderConjugate q) {F : ℂ → ℂ} (hF : IsBoundaryAC F)
    (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    ∃ M : ℝ≥0, HolderOnWith M (Real.toNNReal (1 / q)) f (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
        ‖f z - f w‖ ≤ (M : ℝ) * ‖z - w‖ ^ (1 / q) := by
  intro f
  have hq_pos : 0 < q := hpq.right_pos
  have hp_pos : 0 < p.toReal := hpq.left_pos
  have hq1 : 1 < q := by
    have hinv := hpq.inv_add_inv_eq_inv
    rw [inv_one] at hinv
    have hlt1 : q⁻¹ < 1 := by linarith [inv_pos.mpr hp_pos]
    have hm := mul_lt_mul_of_pos_right hlt1 hq_pos
    rwa [inv_mul_cancel₀ hq_pos.ne', one_mul] at hm
  have hα0 : 0 < 1 / q := one_div_pos.mpr hq_pos
  have hα1 : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq1.le
  have hexp : 1 - 1 / q = 1 / p.toReal := by
    have hinv := hpq.inv_add_inv_eq_inv
    rw [inv_one] at hinv
    field_simp [hp_pos.ne', hq_pos.ne'] at hinv ⊢
    linarith
  have hf_harm := harmonicOnNhd_complexPoissonIntegral_of_integrable hF.integrable_self
  have hf_c1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hf_harm z hz).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  obtain ⟨hCp_pos, hpt⟩ := prop_pointwise_partials_bound hp1 hptop hpq hF hF'
  set C₀ : ℝ := 2 * (Real.Gamma (q - 1) / Real.Gamma (q / 2) ^ 2) ^ (1 / q) *
    circleLpNorm p (boundaryAngularDeriv F)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by positivity)
    (by rw [circleLpNorm_def]; exact ENNReal.toReal_nonneg)
  have hdf : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ C₀ / (1 - ‖z‖ ^ 2) ^ (1 - 1 / q) := by
    intro z hz
    rw [hexp]
    exact (hpt z hz).2
  let M : ℝ≥0 := Real.toNNReal ((2 / (1 / q) + 1) * C₀)
  have hM_coe : (M : ℝ) = (2 / (1 / q) + 1) * C₀ :=
    Real.coe_toNNReal _ (mul_nonneg (by positivity) hC₀_nn)
  have hnorm_le := gehring_martio_norm_sub_le hf_c1 hα0 hα1 hC₀_nn hdf
  refine ⟨M, ?_, fun z hz w hw ↦ by rw [hM_coe]; exact hnorm_le z hz w hw⟩
  intro z hz w hw
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 / q) hα0.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul M.coe_nonneg, hM_coe]
  exact ENNReal.ofReal_le_ofReal (hnorm_le z hz w hw)

/-- Unconditional non-degenerate joint-hypothesis witness for `zhu_cpw_theoremC`, `main1_part1`,
`main1_part2` (at $p = \infty$), `zhu_cpw_theoremB_part1`, `prop_pointwise_partials_bound`, and
`prop_poisson_holder`, realized by a non-holomorphic $(3, 0)$-elliptic harmonic affine Beltrami
map on $\mathbb{D}$ with $p = q = 2$, $K = 3 > 1$, and $K' = 0$. -/
theorem joint_elliptic_boundaryAC_witness :
    ∃ (F : ℂ → ℂ) (p : ℝ≥0∞) (q K K' : ℝ),
      (1 : ℝ≥0∞) < p ∧ p < ⊤ ∧ p.toReal.HolderConjugate q ∧ 1 ≤ K ∧ 0 ≤ K' ∧
        IsBoundaryAC F ∧
        MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure ∧
        MemLp (boundaryAngularDeriv F) ⊤ Complex.unitCircleMeasure ∧
        Complex.IsEllipticOn K K' (Complex.complexPoissonIntegral F) (ball (0 : ℂ) 1) ∧
        MemLp (circleHilbertTransform (boundaryAngularDeriv F)) ⊤ Complex.unitCircleMeasure ∧
        1 < K ∧
        ∃ z ∈ ball (0 : ℂ) 1,
          Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral F) z ≠ 0 ∧
          Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) z ≠ 0 := by
  let c : ℂ := 1 / 2
  let F : ℂ → ℂ := Complex.affineBeltramiMap c
  have hc_norm : ‖c‖ = 1 / 2 := by dsimp [c]; norm_num
  have hc : ‖c‖ < 1 := by rw [hc_norm]; norm_num
  have hK_eq : Complex.maximalDilatation ‖c‖ = 3 := by
    rw [Complex.maximalDilatation_def, hc_norm]
    norm_num
  have hell_F : Complex.IsEllipticHarmonicOn 3 0 F (ball (0 : ℂ) 1) := by
    simpa only [hK_eq] using Complex.isEllipticHarmonicOn_affineBeltramiMap hc isOpen_ball
  have hF_cont : Continuous F := (Complex.contDiff_affineBeltramiMap c).continuous
  have heq_ball : EqOn (Complex.complexPoissonIntegral F) F (ball (0 : ℂ) 1) := fun z hz ↦
    (eq_complexPoissonIntegral_of_harmonicOnNhd_of_continuousOn hell_F.2.1
      hF_cont.continuousOn (ball_subset_closedBall hz)).symm
  have heq_nhds : ∀ z ∈ ball (0 : ℂ) 1, Complex.complexPoissonIntegral F =ᶠ[𝓝 z] F := fun z hz ↦
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ h ↦ heq_ball h
  have hAC : IsBoundaryAC F := by
    rw [isBoundaryAC_iff]
    have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ F (Complex.exp (Complex.I * (t : ℂ)))) :=
      (Complex.contDiff_affineBeltramiMap c).comp
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hderiv_F : ∀ w : ℂ, boundaryAngularDeriv F w =
      (w * Complex.I + c * conj (w * Complex.I)) / (1 + c) := by
    intro w
    rw [boundaryAngularDeriv_def]
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) Complex.I 0 := by
      have hl : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
      have he := (Complex.hasDerivAt_exp (Complex.I * (0 : ℂ))).comp (0 : ℂ) hl
      simpa using he.comp_ofReal
    have hw_exp : HasDerivAt (fun s : ℝ ↦ w * Complex.exp (Complex.I * (s : ℂ)))
        (w * Complex.I) 0 := hexp.const_mul w
    have hw_conj : HasDerivAt (fun s : ℝ ↦ conj (w * Complex.exp (Complex.I * (s : ℂ))))
        (conj (w * Complex.I)) 0 :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hw_exp
    have hF_eq : (fun s : ℝ ↦ F (w * Complex.exp (Complex.I * (s : ℂ)))) =
        fun s : ℝ ↦ (w * Complex.exp (Complex.I * (s : ℂ)) +
          c * conj (w * Complex.exp (Complex.I * (s : ℂ)))) / (1 + c) := by
      ext s; exact Complex.affineBeltramiMap_apply c _
    rw [hF_eq]
    exact (((hw_exp.add (hw_conj.const_mul c)).div_const (1 + c))).deriv
  have hderiv_cont : Continuous (boundaryAngularDeriv F) := by
    have heq : boundaryAngularDeriv F =
        fun w : ℂ ↦ (w * Complex.I + c * conj (w * Complex.I)) / (1 + c) :=
      funext hderiv_F
    rw [heq]
    exact ((continuous_id.mul continuous_const).add
      (continuous_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp
        (continuous_id.mul continuous_const)))).div_const _
  obtain ⟨M, hM⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  have hLtop : MemLp (boundaryAngularDeriv F) ⊤ Complex.unitCircleMeasure := by
    refine MemLp.of_bound
      (Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
        (hderiv_cont.comp Complex.continuous_unitCircleParam).aestronglyMeasurable)
      M ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    exact hM w hw
  have hL2 : MemLp (boundaryAngularDeriv F) 2 Complex.unitCircleMeasure :=
    hLtop.mono_exponent le_top
  have hfz_eq : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral F) z = (1 + c)⁻¹ := by
    intro z hz
    rw [(heq_nhds z hz).planarWirtingerDeriv, Complex.planarWirtingerDeriv_affineBeltramiMap]
  have hfzb_eq : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) z = c / (1 + c) := by
    intro z hz
    rw [(heq_nhds z hz).planarWirtingerDerivBar, Complex.planarWirtingerDerivBar_affineBeltramiMap]
  have hsense_P : Complex.IsSensePreservingOn (Complex.complexPoissonIntegral F)
      (ball (0 : ℂ) 1) := by
    intro z hz
    rw [hfz_eq z hz, hfzb_eq z hz, ← Complex.planarWirtingerDeriv_affineBeltramiMap c z,
      ← Complex.planarWirtingerDerivBar_affineBeltramiMap c z]
    exact hell_F.1 z hz
  have hharm_P : InnerProductSpace.HarmonicOnNhd (Complex.complexPoissonIntegral F)
      (ball (0 : ℂ) 1) :=
    harmonicOnNhd_complexPoissonIntegral_of_integrable hAC.integrable_self
  have hle_P : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.maxDirectionalStretch (Complex.complexPoissonIntegral F) z ^ 2 ≤
        3 * Complex.complexJacobian (Complex.complexPoissonIntegral F) z + 0 := by
    intro z hz
    have hmax : Complex.maxDirectionalStretch (Complex.complexPoissonIntegral F) z =
        Complex.maxDirectionalStretch F z := by
      rw [Complex.maxDirectionalStretch_apply, Complex.maxDirectionalStretch_apply,
        hfz_eq z hz, hfzb_eq z hz, Complex.planarWirtingerDeriv_affineBeltramiMap,
        Complex.planarWirtingerDerivBar_affineBeltramiMap]
    have hjac : Complex.complexJacobian (Complex.complexPoissonIntegral F) z =
        Complex.complexJacobian F z := by
      rw [Complex.complexJacobian_apply, Complex.complexJacobian_apply,
        hfz_eq z hz, hfzb_eq z hz, Complex.planarWirtingerDeriv_affineBeltramiMap,
        Complex.planarWirtingerDerivBar_affineBeltramiMap]
    rw [hmax, hjac]
    exact hell_F.maxDirectionalStretch_sq_le isOpen_ball z hz
  have hell_P : Complex.IsEllipticOn 3 0 (Complex.complexPoissonIntegral F) (ball (0 : ℂ) 1) :=
    (Complex.isEllipticHarmonicOn_of_harmonicOnNhd isOpen_ball (by norm_num) le_rfl
      hsense_P hharm_P hle_P).2.2
  have hconst_mem : ∀ α : ℂ, MemAnalyticHardy ⊤ (fun _ : ℂ ↦ α) := fun α ↦ by
    rw [memAnalyticHardy_iff]
    refine ⟨le_top, differentiableOn_const _, ?_⟩
    rw [hardyENorm_top]
    exact lt_of_le_of_lt (iSup_le fun _ ↦ le_rfl) ENNReal.coe_lt_top
  have hfz_mem : MemAnalyticHardy ⊤
      (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral F)) :=
    (memAnalyticHardy_congr_ball (fun z hz ↦ hfz_eq z hz)).mpr (hconst_mem (1 + c)⁻¹)
  have hfzb_mem : MemAnalyticHardy ⊤
      (fun z ↦ conj (Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) z)) :=
    (memAnalyticHardy_congr_ball (fun z hz ↦ by rw [hfzb_eq z hz])).mpr
      (hconst_mem (conj (c / (1 + c))))
  have hHtop : MemLp (circleHilbertTransform (boundaryAngularDeriv F)) ⊤
      Complex.unitCircleMeasure :=
    (main1_part2 (Or.inr rfl) hAC hLtop).1.mp ⟨hfz_mem, hfzb_mem⟩
  refine ⟨F, 2, 2, 3, 0, by norm_num, by norm_num, ?_, by norm_num, le_rfl,
    hAC, hL2, hLtop, hell_P, hHtop, by norm_num, 0, mem_ball_self zero_lt_one, ?_, ?_⟩
  · rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]
    norm_num
  · rw [hfz_eq 0 (mem_ball_self zero_lt_one)]
    dsimp [c]
    norm_num
  · rw [hfzb_eq 0 (mem_ball_self zero_lt_one)]
    dsimp [c]
    norm_num

end Papers.arxiv_2302_09623
