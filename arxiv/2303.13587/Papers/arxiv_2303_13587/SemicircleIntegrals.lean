module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Semicircle and Logarithmic Marchenko–Pastur Integrals (`arXiv:2303.13587v5`, Secs. 4–5)

Formalizes the closed-form integral identities used in Ruge Lin's *Entanglement Trajectory and its
Boundary* (`arXiv:2303.13587v5`) under standard Lean axioms in `Papers.«arxiv-2303.13587»`:

* `eq_A1` (`L405`): `∫ x in a..b, √((b - x) * (x - a)) = (π / 8) * (b - a) ^ 2`.
* `eq_A2` (`L381`): closed-form integral `∫ x in a..b, ln x * √((b - x) * (x - a))` for
  `0 ≤ a ≤ b`.
* `eq_A4` (`L756`): boundary specialization `∫ x in 0..b, ln x * √(x * (b - x))` for `0 ≤ b`.
* `Table theory` (`L791–794`): Catalan/Beta moment evaluation
  `∫ x in 0..t, x ^ (d - 1) * √((t - x) * x) = π * t ^ (d + 1) * C_d / 2 ^ (2 * d + 1)`
  for `1 ≤ d` and `0 ≤ t`, plus explicit specializations for `d = 2, 3, 4, 5, 6`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Section 1: Semicircle Mass Integral (`eq_A1`) -/

/-- Semicircle area identity `eq_A1` (`arXiv:2303.13587v5`, Sec. 4.2):
`∫ x in a..b, √((b - x) * (x - a)) = (π / 8) * (b - a) ^ 2` for `a ≤ b`. -/
theorem integral_sqrt_mul_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, Real.sqrt ((b - x) * (x - a)) = (Real.pi / 8) * (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set c : ℝ := (b - a) / 2
  set d : ℝ := (a + b) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have ha : c * (-1) + d = a := by dsimp [c, d]; ring
  have hb : c * 1 + d = b := by dsimp [c, d]; ring
  have hsub := intervalIntegral.mul_integral_comp_mul_add
    (f := fun x ↦ Real.sqrt ((b - x) * (x - a))) (a := -1) (b := 1) (c := c) (d := d)
  rw [ha, hb] at hsub
  rw [← hsub]
  have hfun (u : ℝ) :
      Real.sqrt ((b - (c * u + d)) * ((c * u + d) - a)) = c * Real.sqrt (1 - u ^ 2) := by
    have hid : (b - (c * u + d)) * ((c * u + d) - a) = c ^ 2 * (1 - u ^ 2) := by
      dsimp [c, d]; ring
    rw [hid, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  simp_rw [hfun, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  dsimp [c]; ring

/-! ### Section 2: Logarithmic Semicircle Integral (`eq_A2` & `eq_A4`) -/

private noncomputable def logWeightKernel (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 + r * Real.cos θ) * Real.sin θ ^ 2

private noncomputable def logWeightClosed (r : ℝ) : ℝ :=
  (Real.pi / 2) *
    (Real.log ((1 + Real.sqrt (1 - r ^ 2)) / 2) + (1 + Real.sqrt (1 - r ^ 2))⁻¹ - 1 / 2)

private lemma logWeightClosed_zero : logWeightClosed 0 = 0 := by
  simp [logWeightClosed]; norm_num

private lemma logWeightKernel_zero : logWeightKernel 0 = 0 := by
  simp [logWeightKernel]

private lemma one_add_mul_cos_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 + r * Real.cos θ := by
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hmul : |r * Real.cos θ| < 1 := by
    rw [abs_mul]
    calc |r| * |Real.cos θ| ≤ |r| * 1 := mul_le_mul_of_nonneg_left hcos (abs_nonneg r)
      _ = |r| := mul_one _
      _ < 1 := hr
  linarith [(abs_lt.mp hmul).1]

private lemma hasDerivAt_logWeightClosed {r : ℝ} (hr : |r| < 1) :
    HasDerivAt logWeightClosed
      ((Real.pi / 2) * (-r / (1 + Real.sqrt (1 - r ^ 2)) ^ 2)) r := by
  have hsq : 0 < 1 - r ^ 2 := by nlinarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2]
  set s : ℝ := Real.sqrt (1 - r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq
  have hw_pos : 0 < 1 + s := by linarith
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
  have hs_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (-r / s) r := by
    refine (HasDerivAt.sqrt hinner hsq.ne').congr_deriv ?_
    change -2 * r / (2 * s) = -r / s
    field_simp [hs_pos.ne']
  have hw_d : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (1 - t ^ 2)) (-r / s) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_add hs_d
  have hlog_d : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + Real.sqrt (1 - t ^ 2)) / 2))
      ((-r / s / 2) / ((1 + s) / 2)) r :=
    (hw_d.div_const 2).log (div_pos hw_pos zero_lt_two).ne'
  have hinv_d : HasDerivAt (fun t : ℝ ↦ (1 + Real.sqrt (1 - t ^ 2))⁻¹)
      (-(-r / s) / (1 + s) ^ 2) r := hw_d.inv hw_pos.ne'
  have hsum := (((hlog_d.fun_add hinv_d).sub_const (1 / 2 : ℝ)).const_mul (Real.pi / 2))
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · dsimp [logWeightClosed]
  · field_simp [hs_pos.ne', hw_pos.ne']; ring

private lemma hasDerivAt_logWeightKernel {r₀ : ℝ} (hr₀ : |r₀| < 1) :
    HasDerivAt logWeightKernel
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ 2 / (1 + r₀ * Real.cos θ)) r₀ := by
  set δ : ℝ := (1 - |r₀|) / 2
  set m : ℝ := (1 + |r₀|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hm1 : m < 1 := by dsimp [m]; linarith
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  let F : ℝ → ℝ → ℝ := fun r θ ↦ Real.log (1 + r * Real.cos θ) * Real.sin θ ^ 2
  let F' : ℝ → ℝ → ℝ := fun r θ ↦ Real.cos θ * Real.sin θ ^ 2 / (1 + r * Real.cos θ)
  have hr_ball {r : ℝ} (hr : r ∈ Metric.ball r₀ δ) : |r| < m := by
    have h1 := Metric.mem_ball.mp hr
    rw [Real.dist_eq] at h1
    calc |r| = |(r - r₀) + r₀| := by ring_nf
      _ ≤ |r - r₀| + |r₀| := abs_add_le _ _
      _ < δ + |r₀| := by linarith
      _ = m := by dsimp [δ, m]; ring
  have hF_meas : ∀ᶠ r in 𝓝 r₀,
      AEStronglyMeasurable (F r) (volume.restrict (Set.uIoc 0 Real.pi)) := by
    filter_upwards [Metric.ball_mem_nhds r₀ hδ] with r hr
    have hcont : Continuous (F r) :=
      (Continuous.log (by fun_prop)
        fun θ ↦ (one_add_mul_cos_pos ((hr_ball hr).trans hm1) θ).ne').mul (by fun_prop)
    exact hcont.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F r₀) volume 0 Real.pi := by
    have hcont : Continuous (F r₀) :=
      (Continuous.log (by fun_prop) fun θ ↦ (one_add_mul_cos_pos hr₀ θ).ne').mul (by fun_prop)
    exact hcont.intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' r₀) (volume.restrict (Set.uIoc 0 Real.pi)) := by
    have hcont : Continuous (F' r₀) :=
      (by fun_prop : Continuous fun θ ↦ Real.cos θ * Real.sin θ ^ 2).div (by fun_prop)
        fun θ ↦ (one_add_mul_cos_pos hr₀ θ).ne'
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi →
      ∀ r ∈ Metric.ball r₀ δ, ‖F' r θ‖ ≤ (1 - m)⁻¹ := by
    refine ae_of_all volume fun θ _ r hr ↦ ?_
    have hmul_le : |r * Real.cos θ| ≤ m := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)).trans
        (by linarith [mul_one |r|, hr_ball hr])
    have hden : 1 - m ≤ 1 + r * Real.cos θ := by linarith [(abs_le.mp hmul_le).1]
    have hnum : |Real.cos θ * Real.sin θ ^ 2| ≤ 1 := by
      rw [abs_mul, abs_pow]
      calc |Real.cos θ| * |Real.sin θ| ^ 2 ≤ 1 * 1 ^ 2 :=
            mul_le_mul (Real.abs_cos_le_one θ)
              (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one θ) 2)
              (sq_nonneg _) zero_le_one
        _ = 1 := by norm_num
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le h1m hden)]
    exact ((div_le_div_of_nonneg_right hnum (lt_of_lt_of_le h1m hden).le).trans
      (div_le_div_of_nonneg_left zero_le_one h1m hden)).trans_eq (one_div _)
  have hderiv : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi →
      ∀ r ∈ Metric.ball r₀ δ, HasDerivAt (fun t ↦ F t θ) (F' r θ) r := by
    refine ae_of_all volume fun θ _ r hr ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * Real.cos θ) (Real.cos θ) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id r).mul_const (Real.cos θ))
    have hlog := hlin.log (one_add_mul_cos_pos ((hr_ball hr).trans hm1) θ).ne'
    convert hlog.mul_const (Real.sin θ ^ 2) using 1
    dsimp [F']; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ hδ) hF_meas hF_int hF'_meas hbound
    intervalIntegrable_const hderiv).2

private lemma logWeightKernel_deriv_eq {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ 2 / (1 + r * Real.cos θ) =
      (Real.pi / 2) * (-r / (1 + Real.sqrt (1 - r ^ 2)) ^ 2) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [zero_mul, add_zero, div_one, neg_zero, zero_div, mul_zero]
    rw [show (fun θ : ℝ ↦ Real.cos θ * Real.sin θ ^ 2) = fun θ ↦ Real.sin θ ^ 2 * Real.cos θ from
      funext fun θ ↦ mul_comm _ _, integral_sin_sq_mul_cos]
    simp
  have hcont_div : ContinuousOn (fun θ ↦ Real.sin θ ^ 2 / (1 + r * Real.cos θ))
      (Set.uIcc 0 Real.pi) :=
    ((by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).div (by fun_prop)
      fun θ ↦ (one_add_mul_cos_pos hr θ).ne').continuousOn
  have hcont_sq : ContinuousOn (fun θ ↦ Real.sin θ ^ 2) (Set.uIcc 0 Real.pi) :=
    (by fun_prop : Continuous fun θ ↦ Real.sin θ ^ 2).continuousOn
  have hid : (fun θ ↦ r * (Real.cos θ * Real.sin θ ^ 2 / (1 + r * Real.cos θ))) =
      fun θ ↦ Real.sin θ ^ 2 - Real.sin θ ^ 2 / (1 + r * Real.cos θ) := by
    funext θ
    have hpos := (one_add_mul_cos_pos hr θ).ne'
    field_simp [hpos]; ring
  have hmul : r * ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos θ * Real.sin θ ^ 2 / (1 + r * Real.cos θ) =
      Real.pi / 2 - Real.pi / (1 + Real.sqrt (1 - r ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul, hid,
      intervalIntegral.integral_sub hcont_sq.intervalIntegrable hcont_div.intervalIntegrable,
      integral_sin_sq]
    have hsin0 : Real.sin 0 = 0 := Real.sin_zero
    have hsinp : Real.sin Real.pi = 0 := Real.sin_pi
    rw [hsin0, hsinp]
    have hmp := two_div_pi_mul_integral_sin_sq_div_add_mul_cos (A := 1) (B := r) (by simpa)
    have heval : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (1 + r * Real.cos θ) =
        Real.pi / (1 + Real.sqrt (1 - r ^ 2)) := by
      calc ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (1 + r * Real.cos θ)
          = (Real.pi / 2) *
              ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (1 + r * Real.cos θ)) := by
            field_simp [Real.pi_ne_zero]
        _ = (Real.pi / 2) * (2 / (1 + Real.sqrt (1 ^ 2 - r ^ 2))) := by
            rw [hmp]
        _ = Real.pi / (1 + Real.sqrt (1 - r ^ 2)) := by norm_num; ring
    rw [heval]
    ring
  have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
    Real.sq_sqrt (by nlinarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2])
  have hw_pos : 0 < 1 + Real.sqrt (1 - r ^ 2) := by positivity
  have hmul' : r * ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos θ * Real.sin θ ^ 2 / (1 + r * Real.cos θ) =
      r * ((Real.pi / 2) * (-r / (1 + Real.sqrt (1 - r ^ 2)) ^ 2)) := by
    rw [hmul]
    calc Real.pi / 2 - Real.pi / (1 + Real.sqrt (1 - r ^ 2))
        = (Real.pi / 2) * ((Real.sqrt (1 - r ^ 2) ^ 2 - 1) / (1 + Real.sqrt (1 - r ^ 2)) ^ 2) := by
          field_simp [hw_pos.ne']; ring
      _ = r * ((Real.pi / 2) * (-r / (1 + Real.sqrt (1 - r ^ 2)) ^ 2)) := by
          rw [hsq]; ring
  exact mul_left_cancel₀ hr0 hmul'

private lemma logWeightKernel_eq_closed {r : ℝ} (hr : |r| < 1) :
    logWeightKernel r = logWeightClosed r := by
  let g : ℝ → ℝ := fun t ↦ logWeightKernel t - logWeightClosed t
  have hg_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ht
    have h1 := hasDerivAt_logWeightKernel ht_abs
    rw [logWeightKernel_deriv_eq ht_abs] at h1
    simpa [g] using h1.fun_sub (hasDerivAt_logWeightClosed ht_abs)
  have hg0 : g 0 = 0 := by simp [g, logWeightKernel_zero, logWeightClosed_zero]
  suffices h : g r = 0 by exact sub_eq_zero.mp h
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hcont : ContinuousOn g (Set.Icc r 0) := fun t ht ↦
      (hg_deriv t ⟨(abs_lt.mp hr).1.trans_le ht.1, ht.2.trans_lt one_pos⟩).continuousAt
        |>.continuousWithinAt
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hr_neg hcont
      (fun t ht ↦ hg_deriv t ⟨(abs_lt.mp hr).1.trans ht.1, ht.2.trans one_pos⟩)
    have hzero : (g 0 - g r) / (0 - r) = 0 := hslope.symm
    rw [hg0, zero_sub, zero_sub, div_eq_zero_iff] at hzero
    rcases hzero with h | h
    · exact neg_eq_zero.mp h
    · exact absurd (neg_eq_zero.mp h) hr_neg.ne
  · exact hg0
  · have hcont : ContinuousOn g (Set.Icc 0 r) := fun t ht ↦
      (hg_deriv t ⟨(by linarith [ht.1] : -1 < t), ht.2.trans_lt (abs_lt.mp hr).2⟩).continuousAt
        |>.continuousWithinAt
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hr_pos hcont
      (fun t ht ↦ hg_deriv t ⟨(by linarith [ht.1] : -1 < t), ht.2.trans (abs_lt.mp hr).2⟩)
    have hzero : (g r - g 0) / (r - 0) = 0 := hslope.symm
    rw [hg0, sub_zero, sub_zero, div_eq_zero_iff] at hzero
    rcases hzero with h | h
    · exact h
    · exact absurd h hr_pos.ne'

private lemma integral_log_mul_sqrt_mul_sub_of_pos_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in a..b, Real.log x * Real.sqrt ((b - x) * (x - a)) =
      (Real.pi / 16) * (a ^ 2 + 6 * a * b + b ^ 2 - 4 * Real.sqrt (a * b) * (a + b) -
        4 * (a - b) ^ 2 * Real.log 2 +
        2 * (a - b) ^ 2 * Real.log (a + b + 2 * Real.sqrt (a * b))) := by
  let f : ℝ → ℝ := fun θ ↦ (a + b) / 2 - ((b - a) / 2) * Real.cos θ
  let f' : ℝ → ℝ := fun θ ↦ ((b - a) / 2) * Real.sin θ
  have hf_deriv (θ : ℝ) : HasDerivAt f (f' θ) θ := by
    have h := (hasDerivAt_const θ ((a + b) / 2)).fun_sub
      ((Real.hasDerivAt_cos θ).const_mul ((b - a) / 2))
    convert h using 1
    dsimp [f']; ring
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 Real.pi) :=
    (by fun_prop : Continuous f').continuousOn
  have hf_range : ∀ θ ∈ Set.uIcc 0 Real.pi, f θ ∈ Set.Icc a b := by
    intro θ _
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    have hba : 0 ≤ (b - a) / 2 := by linarith
    dsimp [f]
    exact ⟨by nlinarith, by nlinarith⟩
  have hg_cont : ContinuousOn (fun x ↦ Real.log x * Real.sqrt ((b - x) * (x - a)))
      (Set.Icc a b) := by
    refine ContinuousOn.mul (ContinuousOn.log continuousOn_id fun x hx ↦ (ha.trans_le hx.1).ne') ?_
    exact (by fun_prop : Continuous fun x ↦ Real.sqrt ((b - x) * (x - a))).continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (fun θ _ ↦ hf_deriv θ) hf'_cont
    (hg_cont.mono (Set.image_subset_iff.mpr hf_range))
  simp only [Function.comp_apply] at hcomp
  rw [show f 0 = a by dsimp [f]; simp; ring, show f Real.pi = b by dsimp [f]; simp; ring] at hcomp
  rw [← hcomp]
  set r : ℝ := -(b - a) / (a + b)
  have hr_abs : |r| < 1 := by
    rw [abs_lt]
    have hsum_pos : 0 < a + b := by linarith
    exact ⟨by rw [lt_div_iff₀ hsum_pos]; linarith, by rw [div_lt_iff₀ hsum_pos]; linarith⟩
  have hf_eq (θ : ℝ) : f θ = ((a + b) / 2) * (1 + r * Real.cos θ) := by
    have hsum_ne : a + b ≠ 0 := by linarith
    dsimp [f, r]; field_simp [hsum_ne]; ring
  have hsq_eq (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 Real.pi) :
      Real.sqrt ((b - f θ) * (f θ - a)) * f' θ = ((b - a) / 2) ^ 2 * Real.sin θ ^ 2 := by
    have hid : (b - f θ) * (f θ - a) = ((b - a) / 2) ^ 2 * Real.sin θ ^ 2 := by
      have hsc : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      dsimp [f]
      calc (b - ((a + b) / 2 - (b - a) / 2 * Real.cos θ)) *
            (((a + b) / 2 - (b - a) / 2 * Real.cos θ) - a)
          = ((b - a) / 2) ^ 2 * (1 - Real.cos θ ^ 2) := by ring
        _ = ((b - a) / 2) ^ 2 * Real.sin θ ^ 2 := by rw [hsc]
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
      Real.sqrt_sq hsin_nn]
    dsimp [f']; ring
  have hlog_eq (θ : ℝ) :
      Real.log (f θ) = Real.log ((a + b) / 2) + Real.log (1 + r * Real.cos θ) := by
    rw [hf_eq, Real.log_mul (by linarith) (one_add_mul_cos_pos hr_abs θ).ne']
  have hcong : ∫ θ in (0 : ℝ)..Real.pi,
      (Real.log (f θ) * Real.sqrt ((b - f θ) * (f θ - a))) * f' θ =
      ((b - a) / 2) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.log ((a + b) / 2) * Real.sin θ ^ 2 +
          Real.log (1 + r * Real.cos θ) * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    refine ae_of_all _ fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le hpi] at hθ
    rw [mul_assoc, hsq_eq θ hθ, hlog_eq θ]; ring
  rw [hcong]
  have hi1 : IntervalIntegrable (fun θ ↦ Real.log ((a + b) / 2) * Real.sin θ ^ 2)
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ ↦ Real.log ((a + b) / 2) * Real.sin θ ^ 2).intervalIntegrable
      _ _
  have hi2 : IntervalIntegrable (fun θ ↦ Real.log (1 + r * Real.cos θ) * Real.sin θ ^ 2) volume
      0 Real.pi := by
    have hcont : Continuous (fun θ ↦ Real.log (1 + r * Real.cos θ) * Real.sin θ ^ 2) :=
      (Continuous.log (by fun_prop) fun θ ↦ (one_add_mul_cos_pos hr_abs θ).ne').mul (by fun_prop)
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, zero_add]
  change ((b - a) / 2) ^ 2 * (Real.log ((a + b) / 2) * (Real.pi / 2) + logWeightKernel r) = _
  rw [logWeightKernel_eq_closed hr_abs]
  dsimp [logWeightClosed]
  have hsum_pos : 0 < a + b := by linarith
  have hsqrt_ab : Real.sqrt (1 - r ^ 2) = 2 * Real.sqrt (a * b) / (a + b) := by
    have hid : 1 - r ^ 2 = (4 * (a * b)) / (a + b) ^ 2 := by
      dsimp [r]; field_simp [hsum_pos.ne']; ring
    rw [hid, Real.sqrt_div (mul_nonneg (by norm_num) (mul_pos ha (ha.trans hab)).le),
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq hsum_pos.le]
  have hw_eq : 1 + Real.sqrt (1 - r ^ 2) = (a + b + 2 * Real.sqrt (a * b)) / (a + b) := by
    rw [hsqrt_ab]; field_simp [hsum_pos.ne']
  have hsqrt_sq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha (ha.trans hab)).le
  have hdiff_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
  have hcomb_pos : 0 < a + b + 2 * Real.sqrt (a * b) := by positivity
  have hinv_eq : (1 + Real.sqrt (1 - r ^ 2))⁻¹ =
      (a + b) * (a + b - 2 * Real.sqrt (a * b)) / (a - b) ^ 2 := by
    rw [hw_eq, inv_div]
    have hprod : (a + b + 2 * Real.sqrt (a * b)) * (a + b - 2 * Real.sqrt (a * b)) =
        (a - b) ^ 2 := by
      calc (a + b + 2 * Real.sqrt (a * b)) * (a + b - 2 * Real.sqrt (a * b))
          = (a + b) ^ 2 - 4 * Real.sqrt (a * b) ^ 2 := by ring
        _ = (a + b) ^ 2 - 4 * (a * b) := by rw [hsqrt_sq]
        _ = (a - b) ^ 2 := by ring
    field_simp [hcomb_pos.ne', hdiff_ne]
    nlinarith [hprod]
  have hlog_comb : Real.log ((a + b) / 2) + Real.log ((1 + Real.sqrt (1 - r ^ 2)) / 2) =
      Real.log (a + b + 2 * Real.sqrt (a * b)) - 2 * Real.log 2 := by
    rw [← Real.log_mul (div_pos hsum_pos zero_lt_two).ne'
      (div_pos (by positivity : 0 < 1 + Real.sqrt (1 - r ^ 2)) zero_lt_two).ne', hw_eq]
    have hsimp : ((a + b) / 2) * (((a + b + 2 * Real.sqrt (a * b)) / (a + b)) / 2) =
        (a + b + 2 * Real.sqrt (a * b)) / 4 := by
      field_simp [hsum_pos.ne']; ring
    rw [hsimp, Real.log_div hcomb_pos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    ring
  calc ((b - a) / 2) ^ 2 * (Real.log ((a + b) / 2) * (Real.pi / 2) +
        (Real.pi / 2) * (Real.log ((1 + Real.sqrt (1 - r ^ 2)) / 2) +
          (1 + Real.sqrt (1 - r ^ 2))⁻¹ - 1 / 2))
      = ((b - a) / 2) ^ 2 * (Real.pi / 2) *
          ((Real.log ((a + b) / 2) + Real.log ((1 + Real.sqrt (1 - r ^ 2)) / 2)) +
            ((1 + Real.sqrt (1 - r ^ 2))⁻¹ - 1 / 2)) := by ring
    _ = ((b - a) / 2) ^ 2 * (Real.pi / 2) *
          ((Real.log (a + b + 2 * Real.sqrt (a * b)) - 2 * Real.log 2) +
            ((a + b) * (a + b - 2 * Real.sqrt (a * b)) / (a - b) ^ 2 - 1 / 2)) := by
          rw [hlog_comb, hinv_eq]
    _ = _ := by
          field_simp [hdiff_ne]; ring

/-- Boundary logarithmic semicircle integral `eq_A4` (`arXiv:2303.13587v5`, Sec. 5.3):
`∫ x in 0..b, ln x * √(x * (b - x)) = (π / 16) * (2 * b ^ 2 * ln b - b ^ 2 * (4 * ln 2 - 1))`
for `0 ≤ b`. -/
theorem integral_log_mul_sqrt_mul_zero {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, Real.log x * Real.sqrt (x * (b - x)) =
      (Real.pi / 16) * (2 * b ^ 2 * Real.log b - b ^ 2 * (4 * Real.log 2 - 1)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  let a : ℕ → ℝ := fun k ↦ b / ((k : ℝ) + 2)
  have ha_pos (k : ℕ) : 0 < a k := div_pos hb_pos (by positivity)
  have ha_lt (k : ℕ) : a k < b := by
    dsimp [a]; rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 b)
  let F : ℕ → ℝ → ℝ := fun k x ↦
    Set.indicator (Set.Ioc (a k) b) (fun y ↦ Real.log y * Real.sqrt ((b - y) * (y - a k))) x
  let Flim : ℝ → ℝ := fun x ↦ Real.log x * Real.sqrt (x * (b - x))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    ((Real.measurable_log.mul (by fun_prop)).indicator measurableSet_Ioc).aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ b * |Real.log x|) μ := by
    have hlog := intervalIntegral.intervalIntegrable_log' (a := 0) (b := b)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le] at hlog
    exact (hlog.abs).const_mul b
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ b * |Real.log x| := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
    by_cases hxk : x ∈ Set.Ioc (a k) b
    · simp only [F, Set.indicator_of_mem hxk, Real.norm_eq_abs, abs_mul]
      have hsqrt_le : |Real.sqrt ((b - x) * (x - a k))| ≤ b := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_iff.mpr ⟨hb_pos.le, ?_⟩
        exact mul_le_mul (by linarith [hx.1]) (by linarith [hx.2, ha_pos k])
          (by linarith [hxk.1]) hb_pos.le |>.trans_eq (sq b).symm
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg _)
    · simp only [F, Set.indicator_of_notMem hxk, norm_zero]
      exact mul_nonneg hb_pos.le (abs_nonneg _)
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun k ↦ F k x) atTop (𝓝 (Flim x)) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
    have hev : ∀ᶠ k in atTop, F k x = Real.log x * Real.sqrt ((b - x) * (x - a k)) := by
      filter_upwards [ha_lim.eventually (Iio_mem_nhds hx.1)] with k hk
      dsimp only [F]
      exact Set.indicator_of_mem (s := Set.Ioc (a k) b) ⟨hk, hx.2⟩ _
    have hcont : Tendsto (fun t ↦ Real.log x * Real.sqrt ((b - x) * (x - t))) (𝓝 0)
        (𝓝 (Real.log x * Real.sqrt ((b - x) * (x - 0)))) :=
      Continuous.tendsto (by fun_prop) 0
    refine (hcont.comp ha_lim).congr' (hev.mono fun _ hk ↦ hk.symm) |>.trans_eq ?_
    simp [Flim, mul_comm x (b - x)]
  have htend_int := tendsto_integral_of_dominated_convergence (fun x ↦ b * |Real.log x|)
    hF_meas hbound_int hbound hpt
  have hint_eq (k : ℕ) : ∫ x, F k x ∂μ =
      (Real.pi / 16) * (a k ^ 2 + 6 * a k * b + b ^ 2 - 4 * Real.sqrt (a k * b) * (a k + b) -
        4 * (a k - b) ^ 2 * Real.log 2 +
        2 * (a k - b) ^ 2 * Real.log (a k + b + 2 * Real.sqrt (a k * b))) := by
    have hsub : Set.Ioc (a k) b ⊆ Set.Ioc 0 b := Set.Ioc_subset_Ioc_left (ha_pos k).le
    rw [show ∫ x, F k x ∂μ = ∫ x in Set.Ioc (a k) b, Real.log x * Real.sqrt ((b - x) * (x - a k)) by
        dsimp [F, μ]
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left hsub],
      ← intervalIntegral.integral_of_le (ha_lt k).le]
    exact integral_log_mul_sqrt_mul_sub_of_pos_lt (ha_pos k) (ha_lt k)
  have htend_rhs : Tendsto (fun k : ℕ ↦ (Real.pi / 16) *
      (a k ^ 2 + 6 * a k * b + b ^ 2 - 4 * Real.sqrt (a k * b) * (a k + b) -
        4 * (a k - b) ^ 2 * Real.log 2 +
        2 * (a k - b) ^ 2 * Real.log (a k + b + 2 * Real.sqrt (a k * b)))) atTop
      (𝓝 ((Real.pi / 16) * (2 * b ^ 2 * Real.log b - b ^ 2 * (4 * Real.log 2 - 1)))) := by
    let G : ℝ → ℝ := fun u ↦ (Real.pi / 16) *
      (u ^ 2 + 6 * u * b + b ^ 2 - 4 * Real.sqrt (u * b) * (u + b) -
        4 * (u - b) ^ 2 * Real.log 2 +
        2 * (u - b) ^ 2 * Real.log (u + b + 2 * Real.sqrt (u * b)))
    have hG_cont : ContinuousAt G 0 := by
      have hlog : ContinuousAt (fun u ↦ Real.log (u + b + 2 * Real.sqrt (u * b))) 0 :=
        ContinuousAt.log (by fun_prop) (by simp [hb_pos.ne'])
      exact ContinuousAt.const_mul (ContinuousAt.add (ContinuousAt.sub (ContinuousAt.sub
        (ContinuousAt.add (ContinuousAt.add (by fun_prop) (by fun_prop)) (by fun_prop))
        (by fun_prop)) (by fun_prop)) ((by fun_prop : ContinuousAt (fun u ↦ 2 * (u - b) ^ 2) 0).mul
        hlog)) _
    have hval : G 0 = (Real.pi / 16) * (2 * b ^ 2 * Real.log b - b ^ 2 * (4 * Real.log 2 - 1)) := by
      dsimp [G]; simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add, add_zero]; ring
    exact hval ▸ hG_cont.tendsto.comp ha_lim
  have heq := tendsto_nhds_unique (htend_int.congr fun k ↦ hint_eq k) htend_rhs
  rwa [show ∫ x, Flim x ∂μ = ∫ x in (0 : ℝ)..b, Real.log x * Real.sqrt (x * (b - x)) from
    (intervalIntegral.integral_of_le hb_pos.le).symm] at heq

/-- Closed-form logarithmic semicircle integral `eq_A2` (`arXiv:2303.13587v5`, Sec. 4.1) for
`0 ≤ a ≤ b`. -/
theorem integral_log_mul_sqrt_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x * Real.sqrt ((b - x) * (x - a)) =
      (Real.pi / 16) * (a ^ 2 + 6 * a * b + b ^ 2 - 4 * Real.sqrt (a * b) * (a + b) -
        4 * (a - b) ^ 2 * Real.log 2 +
        2 * (a - b) ^ 2 * Real.log (a + b + 2 * Real.sqrt (a * b))) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hA4 := integral_log_mul_sqrt_mul_zero hab
    simp_rw [sub_zero, mul_comm (b - _) _] at hA4 ⊢
    rw [hA4]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero, zero_add, zero_sub, even_two, Even.neg_pow, sub_zero, Real.sqrt_zero]
    ring
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp [← sq, Real.sqrt_sq ha_pos.le]; ring
    · exact integral_log_mul_sqrt_mul_sub_of_pos_lt ha_pos hab_lt

/-! ### Section 3: Beta/Catalan Semicircle Moments (`Table theory`) -/

private lemma succ_succ_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h0 : (n + 1) * catalan n = n.centralBinom := succ_mul_catalan_eq_centralBinom n
  have h1 : (n + 2) * catalan (n + 1) = (n + 1).centralBinom :=
    succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom :=
    Nat.succ_mul_centralBinom_succ n
  nlinarith

private lemma beta_nat_add_half_three_halves (d : ℕ) :
    ProbabilityTheory.beta ((d : ℝ) + 1 / 2) (3 / 2) =
      Real.pi * (catalan d : ℝ) / 2 ^ (2 * d + 1) := by
  induction d with
  | zero =>
    have hb := ProbabilityTheory.beta_add_one_left (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ))
      (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      ProbabilityTheory.beta_three_halves_three_halves] at hb
    rw [Nat.cast_zero, zero_add, catalan_zero, Nat.cast_one, mul_one, mul_zero, zero_add, pow_one]
    linarith
  | succ k ih =>
    have hb := ProbabilityTheory.beta_add_one_left (a := (k : ℝ) + 1 / 2) (b := (3 / 2 : ℝ))
      (by positivity) (by positivity)
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring, hb, ih]
    have hrec : ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ) := by
      exact_mod_cast succ_succ_mul_catalan_succ k
    have hpow : (2 : ℝ) ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]; norm_num; ring
    rw [hpow]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    calc ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2 + 3 / 2) *
          (Real.pi * (catalan k : ℝ) / 2 ^ (2 * k + 1))
        = Real.pi * (2 * (2 * (k : ℝ) + 1) * (catalan k : ℝ)) /
            (((k : ℝ) + 2) * (4 * 2 ^ (2 * k + 1))) := by
          have h2 : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
          field_simp [hk2, h2]; ring
      _ = Real.pi * (((k : ℝ) + 2) * (catalan (k + 1) : ℝ)) /
            (((k : ℝ) + 2) * (4 * 2 ^ (2 * k + 1))) := by rw [hrec]
      _ = Real.pi * (catalan (k + 1) : ℝ) / (4 * 2 ^ (2 * k + 1)) := by
          have h2 : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
          field_simp [hk2, h2]

/-- General Table 1 integral (`arXiv:2303.13587v5`, Sec. 5.3):
`∫ x in 0..t, x ^ (d - 1) * √((t - x) * x) = π * t ^ (d + 1) * C_d / 2 ^ (2 * d + 1)`
for all `1 ≤ d` and `0 ≤ t`. -/
theorem integral_pow_sub_one_mul_sqrt_sub_mul {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x ^ (d - 1) * Real.sqrt ((t - x) * x) =
      Real.pi * t ^ (d + 1) * (catalan d : ℝ) / 2 ^ (2 * d + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hsub := intervalIntegral.mul_integral_comp_mul_add
    (f := fun x ↦ x ^ (d - 1) * Real.sqrt ((t - x) * x)) (a := 0) (b := 1) (c := t) (d := 0)
  simp only [mul_zero, add_zero, mul_one] at hsub
  rw [← hsub]
  have hid (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      t * ((t * u) ^ (d - 1) * Real.sqrt ((t - t * u) * (t * u))) =
        t ^ (d + 1) * (u ^ (((d : ℝ) + 1 / 2) - 1) * (1 - u) ^ ((3 / 2 : ℝ) - 1)) := by
    have hu0 : 0 ≤ u := hu.1
    rw [show (t - t * u) * (t * u) = t ^ 2 * (u * (1 - u)) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le,
      Real.sqrt_mul hu0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      show ((d : ℝ) + 1 / 2) - 1 = (d - 1 : ℕ) + (1 / 2 : ℝ) by
        rw [Nat.cast_sub hd, Nat.cast_one]; ring,
      Real.rpow_add' hu0 (by positivity),
      Real.rpow_natCast u (d - 1), show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, mul_pow]
    have hpow : t * (t ^ (d - 1) * t) = t ^ (d + 1) := by
      calc t * (t ^ (d - 1) * t) = t ^ ((d - 1) + 2) := by ring
        _ = t ^ (d + 1) := by rw [show d - 1 + 2 = d + 1 by omega]
    calc t * (t ^ (d - 1) * u ^ (d - 1) * (t * (u ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ))))
        = (t * (t ^ (d - 1) * t)) * (u ^ (d - 1) * u ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) := by
          ring
      _ = t ^ (d + 1) * (u ^ (d - 1) * u ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) := by rw [hpow]
  have hcong : t * ∫ u in (0 : ℝ)..1, (t * u) ^ (d - 1) * Real.sqrt ((t - t * u) * (t * u)) =
      t ^ (d + 1) * ∫ u in (0 : ℝ)..1,
        u ^ (((d : ℝ) + 1 / 2) - 1) * (1 - u) ^ ((3 / 2 : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    refine ae_of_all _ fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact hid u ⟨hu.1.le, hu.2⟩
  rw [hcong, TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by norm_num),
    beta_nat_add_half_three_halves d]
  ring

private lemma catalan_four : catalan 4 = 14 := by
  have h := succ_succ_mul_catalan_succ 3
  rw [catalan_three] at h; norm_num at h; linarith

private lemma catalan_five : catalan 5 = 42 := by
  have h := succ_succ_mul_catalan_succ 4
  rw [catalan_four] at h; norm_num at h; linarith

private lemma catalan_six : catalan 6 = 132 := by
  have h := succ_succ_mul_catalan_succ 5
  rw [catalan_five] at h; norm_num at h; linarith

/-- `Table theory` (`d = 2`, L793): `∫ x in 0..t, x * √((t - x) * x) = (1 / 16) * π * t ^ 3`. -/
theorem integral_one_mul_sqrt_sub_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x * Real.sqrt ((t - x) * x) = (1 / 16 : ℝ) * Real.pi * t ^ 3 := by
  have h := integral_pow_sub_one_mul_sqrt_sub_mul (d := 2) (by decide) ht
  rw [catalan_two] at h
  simpa using h.trans (by ring)

/-- `Table theory` (`d = 3`, L793):
`∫ x in 0..t, x ^ 2 * √((t - x) * x) = (5 / 128) * π * t ^ 4`. -/
theorem integral_sq_mul_sqrt_sub_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x ^ 2 * Real.sqrt ((t - x) * x) = (5 / 128 : ℝ) * Real.pi * t ^ 4 := by
  have h := integral_pow_sub_one_mul_sqrt_sub_mul (d := 3) (by decide) ht
  rw [catalan_three] at h
  simpa using h.trans (by ring)

/-- `Table theory` (`d = 4`, L793):
`∫ x in 0..t, x ^ 3 * √((t - x) * x) = (7 / 256) * π * t ^ 5`. -/
theorem integral_pow_three_mul_sqrt_sub_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x ^ 3 * Real.sqrt ((t - x) * x) = (7 / 256 : ℝ) * Real.pi * t ^ 5 := by
  have h := integral_pow_sub_one_mul_sqrt_sub_mul (d := 4) (by decide) ht
  rw [catalan_four] at h
  simpa using h.trans (by ring)

/-- `Table theory` (`d = 5`, L794):
`∫ x in 0..t, x ^ 4 * √((t - x) * x) = (21 / 1024) * π * t ^ 6`. -/
theorem integral_pow_four_mul_sqrt_sub_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x ^ 4 * Real.sqrt ((t - x) * x) = (21 / 1024 : ℝ) * Real.pi * t ^ 6 := by
  have h := integral_pow_sub_one_mul_sqrt_sub_mul (d := 5) (by decide) ht
  rw [catalan_five] at h
  simpa using h.trans (by ring)

/-- `Table theory` (`d = 6`, L794):
`∫ x in 0..t, x ^ 5 * √((t - x) * x) = (33 / 2048) * π * t ^ 7`. -/
theorem integral_pow_five_mul_sqrt_sub_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, x ^ 5 * Real.sqrt ((t - x) * x) = (33 / 2048 : ℝ) * Real.pi * t ^ 7 := by
  have h := integral_pow_sub_one_mul_sqrt_sub_mul (d := 6) (by decide) ht
  rw [catalan_six] at h
  simpa using h.trans (by ring)

end Papers.arxiv_2303_13587
