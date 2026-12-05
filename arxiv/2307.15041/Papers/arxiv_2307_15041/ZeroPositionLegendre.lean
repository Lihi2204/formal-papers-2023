module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2307_15041.ContinuumDerivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Zero-Position Continuum Rate Functions, Strict Convexity, and Table I

This module extends `Papers.«arxiv-2307.15041».ContinuumDerivatives` to formalize the
zero-position (`ξ = 0`) rate functions, strict concavity/convexity, and Legendre inversion from
Section III.E (Eqs. (35)–(36) at `ξ = 0`, Table I) and Section III.B (Eq. (14)) of
`arXiv:2307.15041v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».integrableOn_log_one_add_sq_div_sq`,
  `Papers.«arxiv-2307.15041».integral_log_one_add_sq_div_sq_eq_pi`: sharp integral
  `∫ u in Ioi 0, log(1 + u²) / u² = π`.
* `Papers.«arxiv-2307.15041».deriv_psiMainBranch_zero_eq_sub`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_zero_neg_add`,
  `Papers.«arxiv-2307.15041».psiMainBranch_zero_neg`: scaled positive-half-line derivative formula
  and reflection identities `Ψ_0'(-z) + Ψ_0'(z) = 1` and `Ψ_0(-z) = Ψ_0(z) - z`.
* `Papers.«arxiv-2307.15041».deriv_psiMainBranch_zero_mem_Ioo`,
  `Papers.«arxiv-2307.15041».strictAnti_deriv_psiMainBranch_zero`,
  `Papers.«arxiv-2307.15041».continuous_deriv_psiMainBranch_zero`,
  `Papers.«arxiv-2307.15041».tendsto_deriv_psiMainBranch_zero_atTop`,
  `Papers.«arxiv-2307.15041».tendsto_deriv_psiMainBranch_zero_atBot`,
  `Papers.«arxiv-2307.15041».strictConcaveOn_psiMainBranch_zero`: analytic properties of `Ψ_0`.
* `Papers.«arxiv-2307.15041».phiHatZero`, `Papers.«arxiv-2307.15041».phiZero`,
  `Papers.«arxiv-2307.15041».rwPhiHatZero`, `Papers.«arxiv-2307.15041».rwPhiZero`,
  `Papers.«arxiv-2307.15041».table1_bijection`, `Papers.«arxiv-2307.15041».phiHatZero_deriv_eq`,
  `Papers.«arxiv-2307.15041».phiZero_eq_parametric`,
  `Papers.«arxiv-2307.15041».psiMainBranch_zero_eq_inf_legendre`,
  `Papers.«arxiv-2307.15041».rwCumulant_zero_eq_inf_legendre`,
  `Papers.«arxiv-2307.15041».strictConvexOn_phiHatZero`: Legendre transform, Table I, and Beta RW
  scaling.

## Source correspondence

* Section III.E, L531–573 (Eqs. (35)–(36) at `ξ = 0`, Table I) and L251–254 (Legendre duality):
  all continuum declarations.
* Section III.B, L268–270 (Eq. (14)): `rwPhiHatZero`, `rwPhiZero`, `rwPhiZero_eq_parametric`,
  `rwCumulant_zero_eq_inf_legendre`, `strictConvexOn_rwPhiHatZero`.

## Formalization notes

Inherits the Sokhotski–Plemelj `+z / 2` correction in `psiMainBranch 0` from
`Papers.«arxiv-2307.15041».ContinuumCumulant`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Sharp reference integral `∫ u in Ioi 0, log(1 + u²) / u² = π` -/

private lemma log_one_add_sq_div_sq_le_one {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u ^ 2) / u ^ 2 ≤ 1 := by
  have hlog : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2)]
  exact (div_le_one (sq_pos_of_pos hu)).mpr hlog

private lemma log_one_add_sq_le_eight_rpow_half {u : ℝ} (hu : 1 ≤ u) :
    Real.log (1 + u ^ 2) ≤ 8 * u ^ (1 / 2 : ℝ) := by
  have h1 : Real.log (1 + u ^ 2) ≤ (1 + u ^ 2) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h2 : (1 + u ^ 2) ^ (1 / 4 : ℝ) ≤ (2 * u ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  have h3 : (2 * u ^ 2) ^ (1 / 4 : ℝ) ≤ 2 * u ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg u), ← Real.rpow_natCast u 2,
      ← Real.rpow_mul (by linarith)]
    have h2r : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
    rw [show (2 : ℕ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg (by linarith) _)
  linarith

private lemma continuousOn_log_one_add_sq_div_sq {s : Set ℝ} (hs : ∀ u ∈ s, 0 < u) :
    ContinuousOn (fun u : ℝ ↦ Real.log (1 + u ^ 2) / u ^ 2) s := fun u hu ↦ by
  have hu_pos : 0 < u := hs u hu
  have h1 : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) u :=
    ContinuousAt.log (by fun_prop) (by positivity)
  exact (h1.div (continuous_pow 2).continuousAt (pow_ne_zero 2 hu_pos.ne')).continuousWithinAt

/-- Integrability of `u ↦ log(1 + u²) / u²` on `(0, ∞)`. -/
theorem integrableOn_log_one_add_sq_div_sq :
    IntegrableOn (fun u : ℝ ↦ Real.log (1 + u ^ 2) / u ^ 2) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((continuousOn_log_one_add_sq_div_sq fun _ hu ↦
        (Set.mem_Ioc.mp hu).1).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u]))
      (sq_nonneg u))]
    exact log_one_add_sq_div_sq_le_one hu.1
  · have hdom : IntegrableOn (fun u : ℝ ↦ 8 * u ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 8
    refine hdom.mono' ((continuousOn_log_one_add_sq_div_sq fun _ hu ↦
        zero_lt_one.trans (Set.mem_Ioi.mp hu)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u]))
      (sq_nonneg u))]
    calc Real.log (1 + u ^ 2) / u ^ 2
        ≤ (8 * u ^ (1 / 2 : ℝ)) / u ^ 2 :=
          div_le_div_of_nonneg_right (log_one_add_sq_le_eight_rpow_half hu.le) (sq_nonneg u)
      _ = 8 * u ^ (-(3 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast u 2, ← Real.rpow_sub hu_pos]; norm_num

/-- **Sharp reference integral**: `∫ u in Ioi 0, log(1 + u²) / u² = π`. -/
theorem integral_log_one_add_sq_div_sq_eq_pi :
    ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + u ^ 2) / u ^ 2 = Real.pi := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u ^ 2) / u ^ 2
  let g : ℝ → ℝ := fun u ↦ 2 / (1 + u ^ 2)
  let h : ℝ → ℝ := fun u ↦ f u - g u
  have hg_rew : g = fun u : ℝ ↦ 2 * (1 + u ^ 2)⁻¹ := funext fun u ↦ div_eq_mul_inv _ _
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    hg_rew ▸ (integrable_inv_one_add_sq.integrableOn).const_mul 2
  have hg_val : ∫ u in Set.Ioi (0 : ℝ), g u = Real.pi := by
    rw [hg_rew, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]; ring
  have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_log_one_add_sq_div_sq
  have hh_int : IntegrableOn h (Set.Ioi 0) := hf_int.sub hg_int
  have hh_tail : ∀ a : ℝ, 0 < a → ∫ u in Set.Ioi a, h u = Real.log (1 + a ^ 2) / a := by
    intro a ha
    have hlim_int := intervalIntegral_tendsto_integral_Ioi a
      (hh_int.mono_set (Set.Ioi_subset_Ioi ha.le)) tendsto_id
    have hftc : ∀ᶠ b : ℝ in atTop,
        ∫ u in a..b, h u = Real.log (1 + a ^ 2) / a - Real.log (1 + b ^ 2) / b := by
      filter_upwards [eventually_ge_atTop (max a 1)] with b hb
      have hab : a ≤ b := (le_max_left a 1).trans hb
      have hderiv : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun x : ℝ ↦ -Real.log (1 + x ^ 2) / x) (h u) u := fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha (Set.mem_Icc.mp hu).1
        have harg : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u).const_add 1
        refine ((harg.log (by positivity)).fun_neg.div (hasDerivAt_id' u)
          hu_pos.ne').congr_deriv ?_
        dsimp only [h, f, g]
        have hden : 1 + u ^ 2 ≠ 0 := by positivity
        field_simp [hu_pos.ne', hden]; ring
      have hint : IntervalIntegrable h volume a b :=
        (hh_int.mono_set fun u hu ↦ by
          rw [Set.uIcc_of_le hab] at hu
          exact lt_of_lt_of_le ha (Set.mem_Icc.mp hu).1).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
    have hbound_lim : Tendsto (fun b : ℝ ↦ Real.log (1 + b ^ 2) / b) atTop (𝓝 0) :=
      squeeze_zero'
        ((eventually_ge_atTop (1 : ℝ)).mono fun b hb1 ↦
          div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg b])) (by linarith))
        ((eventually_ge_atTop (1 : ℝ)).mono fun b hb1 ↦ by
          have hb_pos : 0 < b := zero_lt_one.trans_le hb1
          calc Real.log (1 + b ^ 2) / b
              ≤ (8 * b ^ (1 / 2 : ℝ)) / b :=
                div_le_div_of_nonneg_right (log_one_add_sq_le_eight_rpow_half hb1) hb_pos.le
            _ = 8 * b ^ (-(1 / 2 : ℝ)) := by
                rw [mul_div_assoc]; nth_rw 2 [← Real.rpow_one b]
                rw [← Real.rpow_sub hb_pos]; norm_num)
        (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 8)
    have hlim_val : Tendsto (fun b : ℝ ↦ ∫ u in a..b, h u) atTop
        (𝓝 (Real.log (1 + a ^ 2) / a - 0)) :=
      (tendsto_const_nhds.sub hbound_lim).congr' (hftc.mono fun _ h ↦ h.symm)
    rw [sub_zero] at hlim_val
    exact tendsto_nhds_unique hlim_int hlim_val
  let F : ℕ → ℝ → ℝ := fun n u ↦ Set.indicator (Set.Ioi (1 / (n + 1 : ℝ))) h u
  have hF_lim : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), F n u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), h u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖h u‖)
      (fun n ↦ hh_int.aestronglyMeasurable.indicator measurableSet_Ioi) hh_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun u ↦ ?_) ?_
    · dsimp only [F]; rw [Set.indicator_apply]; split_ifs <;> simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu_pos : 0 < u)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hu_pos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      dsimp only [F]; rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (hn_le.trans_lt hN))]
  have hF_eq : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), F n u =
      Real.log (1 + (1 / (n + 1 : ℝ)) ^ 2) / (1 / (n + 1 : ℝ)) := fun n ↦ by
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      max_eq_right (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))]
    exact hh_tail (1 / (n + 1 : ℝ)) (by positivity)
  have hF_zero : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), F n u) atTop (𝓝 0) := by
    simp_rw [hF_eq]
    refine squeeze_zero
      (f := fun n : ℕ ↦ Real.log (1 + (1 / (n + 1 : ℝ)) ^ 2) / (1 / (n + 1 : ℝ)))
      (fun n ↦ div_nonneg (Real.log_nonneg (by linarith [sq_nonneg (1 / ((n : ℝ) + 1))]))
        (by positivity))
      (fun n ↦ ?_) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have han : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlog : Real.log (1 + (1 / ((n : ℝ) + 1)) ^ 2) ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (1 / ((n : ℝ) + 1)) ^ 2)]
    calc Real.log (1 + (1 / ((n : ℝ) + 1)) ^ 2) / (1 / ((n : ℝ) + 1))
        ≤ (1 / ((n : ℝ) + 1)) ^ 2 / (1 / ((n : ℝ) + 1)) := div_le_div_of_nonneg_right hlog han.le
      _ = ((n : ℝ) + 1)⁻¹ := by rw [← one_div]; field_simp [han.ne']
  have hh_zero : ∫ u in Set.Ioi (0 : ℝ), h u = 0 := tendsto_nhds_unique hF_lim hF_zero
  linarith [integral_sub hf_int hg_int]

/-! ### 2. Scaled integral representation and reflection symmetry at `ξ = 0` -/

private noncomputable def zeroPosIntegrand (z u : ℝ) : ℝ :=
  Real.log (1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2)) / u ^ 2

private lemma zeroPosIntegrand_pos {z u : ℝ} (hu : 0 < u) :
    0 < zeroPosIntegrand z u := by
  dsimp only [zeroPosIntegrand]
  have harg : 1 < 1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2) := by
    linarith [show 0 < u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2) by positivity]
  exact div_pos (Real.log_pos harg) (sq_pos_of_pos hu)

private lemma zeroPosIntegrand_lt_ref {z u : ℝ} (hz : z ≠ 0) (hu : 0 < u) :
    zeroPosIntegrand z u < Real.log (1 + u ^ 2) / u ^ 2 := by
  dsimp only [zeroPosIntegrand]
  have hexp_lt : Real.exp (-2 * u ^ 2 / z ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hu]) (sq_pos_iff.mpr hz)
  have harg_lt : 1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2) < 1 + u ^ 2 := by
    linarith [mul_lt_mul_of_pos_left hexp_lt (sq_pos_of_pos hu)]
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) harg_lt) (sq_pos_of_pos hu)

private lemma continuousOn_zeroPosIntegrand_Ioi (z : ℝ) :
    ContinuousOn (zeroPosIntegrand z) (Set.Ioi 0) := by
  intro u hu
  have hu_pos : 0 < u := hu
  have h1 : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x ^ 2 * Real.exp (-2 * x ^ 2 / z ^ 2))) u :=
    (ContinuousAt.log (by fun_prop) (by positivity))
  exact (h1.div (continuous_pow 2).continuousAt (pow_ne_zero 2 hu_pos.ne')).continuousWithinAt

private lemma integrableOn_zeroPosIntegrand {z : ℝ} (hz : z ≠ 0) :
    IntegrableOn (zeroPosIntegrand z) (Set.Ioi 0) := by
  refine integrableOn_log_one_add_sq_div_sq.mono'
    ((continuousOn_zeroPosIntegrand_Ioi z).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (zeroPosIntegrand_pos hu)]
  exact (zeroPosIntegrand_lt_ref hz hu).le

/-- **Scaled positive-half-line integral formula** for `Ψ_0'(z)` (`z ≠ 0`):
`Ψ_0'(z) = 1 / 2 - (sgn(z) / (2π)) ∫ u in Ioi 0, log(1 + u² exp(-2 u² / z²)) / u²`. -/
theorem deriv_psiMainBranch_zero_eq_sub {z : ℝ} (hz : z ≠ 0) :
    deriv (psiMainBranch 0) z =
      1 / 2 - (if 0 < z then (1 : ℝ) else -1) / (2 * Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.log (1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2)) / u ^ 2 := by
  rw [deriv_psiMainBranch_zero_param]
  have hadd := integral_add_compl (measurableSet_Iic (a := (0 : ℝ)))
    (integrable_psiMainDerivIntegrand_zero z)
  have hneg_iic : ∫ q in Set.Iic (0 : ℝ), psiMainDerivIntegrand 0 z q =
      ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand 0 z q := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (psiMainDerivIntegrand 0 z)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Iic fun q _ ↦
      (psiMainDerivIntegrand_neg_q 0 z q).symm
  rw [Set.compl_Iic, hneg_iic] at hadd
  have hsplit : ∫ q : ℝ, psiMainDerivIntegrand 0 z q =
      2 * ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand 0 z q := by linarith
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ psiMainDerivIntegrand 0 z (u / |z|)) 0 (abs_pos.mpr hz)
  rw [mul_zero, smul_eq_mul] at hsub
  have habs_ne : |z| ≠ 0 := abs_ne_zero.mpr hz
  have hcomp_eq : (fun q : ℝ ↦ psiMainDerivIntegrand 0 z ((|z| * q) / |z|)) =
      psiMainDerivIntegrand 0 z := by funext q; congr 1; field_simp [habs_ne]
  rw [hcomp_eq] at hsub
  have hsgn_div : z / |z| = if 0 < z then (1 : ℝ) else -1 := by
    split_ifs with hpos
    · rw [abs_of_pos hpos, div_self hpos.ne']
    · push Not at hpos; have hneg := lt_of_le_of_ne hpos hz
      rw [abs_of_neg hneg, div_neg_eq_neg_div, div_self hneg.ne]
  have hint_congr : ∫ u in Set.Ioi (0 : ℝ), psiMainDerivIntegrand 0 z (u / |z|) =
      ∫ u in Set.Ioi (0 : ℝ),
        -((if 0 < z then (1 : ℝ) else -1) * |z| / (4 * Real.pi)) *
          (Real.log (1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2)) / u ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu_pos : 0 < u) ↦ ?_
    rw [psiMainDerivIntegrand_xi_zero_of_ne_zero hz (div_ne_zero hu_pos.ne' habs_ne)]
    have hz2_q2 : z ^ 2 * (u / |z|) ^ 2 = u ^ 2 := by rw [div_pow, sq_abs]; field_simp [hz]
    have hexp_arg : -2 * (u / |z|) ^ 2 = -2 * u ^ 2 / z ^ 2 := by rw [div_pow, sq_abs]; ring
    rw [hz2_q2, hexp_arg, div_pow, sq_abs, ← hsgn_div]
    field_simp [hz, habs_ne, Real.pi_ne_zero, hu_pos.ne']
  rw [hsplit, hsub, hint_congr, integral_const_mul]
  field_simp [habs_ne, Real.pi_ne_zero]; ring

/-- **Reflection symmetry of `Ψ_0'`**: `Ψ_0'(-z) + Ψ_0'(z) = 1` for all `z : ℝ`. -/
theorem deriv_psiMainBranch_zero_neg_add (z : ℝ) :
    deriv (psiMainBranch 0) (-z) + deriv (psiMainBranch 0) z = 1 := by
  by_cases hz : z = 0
  · subst hz
    have h0 : deriv (psiMainBranch 0) 0 = 1 / 2 := by
      simpa [TauCeti.Real.erfc_zero] using deriv_psiMainBranch_zero le_rfl
    rw [neg_zero, h0]; norm_num
  · rw [deriv_psiMainBranch_zero_eq_sub (neg_ne_zero.mpr hz), deriv_psiMainBranch_zero_eq_sub hz,
      neg_sq]
    have hsgn : (if 0 < -z then (1 : ℝ) else -1) = -(if 0 < z then (1 : ℝ) else -1) := by
      rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
      · have h1 : 0 < -z := neg_pos.mpr hz_neg
        have h2 : ¬ (0 < z) := not_lt.mpr hz_neg.le
        simp [h1, h2]
      · have h1 : ¬ (0 < -z) := by linarith
        simp [h1, hz_pos]
    rw [hsgn]; ring

/-- **Reflection identity for `Ψ_0`**: `Ψ_0(-z) = Ψ_0(z) - z` for all `z : ℝ`. -/
theorem psiMainBranch_zero_neg (z : ℝ) :
    psiMainBranch 0 (-z) = psiMainBranch 0 z - z := by
  rw [psiMainBranch_zero_param, psiMainBranch_zero_param]
  have hint : ∫ q : ℝ, psiMainIntegrand 0 (-z) q = ∫ q : ℝ, psiMainIntegrand 0 z q := by
    congr 1; funext q; exact psiMainIntegrand_zero_neg z q
  rw [hint]; ring

/-! ### 3. Bounds, strict monotonicity, continuity, limits, and strict concavity -/

private lemma setIntegral_Ioi_pos_of_continuousOn {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f u)
    (hf_cont : ContinuousOn f (Set.Icc 1 2)) (hf_pos : ∀ u ∈ Set.Icc (1 : ℝ) 2, 0 < f u) :
    0 < ∫ u in Set.Ioi (0 : ℝ), f u := by
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) hf_cont
  have hset_ge : f u₀ ≤ ∫ u in Set.Icc (1 : ℝ) 2, f u := by
    have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, f u₀ = f u₀ := by simp; norm_num
    rw [← hconst]
    exact setIntegral_mono_on continuousOn_const.integrableOn_Icc
      (hf_int.mono_set fun u hu ↦ Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1]))
      measurableSet_Icc fun u hu ↦ hu₀_min hu
  have hmono : ∫ u in Set.Icc (1 : ℝ) 2, f u ≤ ∫ u in Set.Ioi (0 : ℝ), f u :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
      (Filter.Eventually.of_forall fun u hu ↦
        Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1]))
  linarith [hf_pos u₀ hu₀_mem]

private lemma setIntegral_Ioi_lt_of_lt {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hg_int : IntegrableOn g (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Icc 1 2)) (hg_cont : ContinuousOn g (Set.Icc 1 2))
    (hlt : ∀ u ∈ Set.Ioi (0 : ℝ), f u < g u) :
    ∫ u in Set.Ioi (0 : ℝ), f u < ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), (g u - f u) :=
    setIntegral_Ioi_pos_of_continuousOn (hg_int.sub hf_int)
      (fun u hu ↦ (sub_pos.mpr (hlt u hu)).le) (hg_cont.sub hf_cont)
      fun u hu ↦ sub_pos.mpr (hlt u (Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])))
  have hsub := integral_sub hg_int hf_int
  change ∫ u in Set.Ioi (0 : ℝ), (g u - f u) = _ at hsub
  linarith

private lemma zeroPosIntegrand_integral_mem_Ioo {z : ℝ} (hz : z ≠ 0) :
    ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hcc : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hu ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u :=
    setIntegral_Ioi_pos_of_continuousOn (integrableOn_zeroPosIntegrand hz)
      (fun _ hu ↦ (zeroPosIntegrand_pos hu).le)
      ((continuousOn_zeroPosIntegrand_Ioi z).mono hcc)
      fun _ hu ↦ zeroPosIntegrand_pos (hcc hu)
  have hlt : ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u < Real.pi := by
    rw [← integral_log_one_add_sq_div_sq_eq_pi]
    exact setIntegral_Ioi_lt_of_lt (integrableOn_zeroPosIntegrand hz)
      integrableOn_log_one_add_sq_div_sq ((continuousOn_zeroPosIntegrand_Ioi z).mono hcc)
      (continuousOn_log_one_add_sq_div_sq fun _ hu ↦ hcc hu) fun _ hu ↦
        zeroPosIntegrand_lt_ref hz hu
  exact ⟨hpos, hlt⟩

private lemma deriv_psiMainBranch_zero_mem_Ioo_pos {z : ℝ} (hz : 0 < z) :
    deriv (psiMainBranch 0) z ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hmem := zeroPosIntegrand_integral_mem_Ioo hz.ne'
  have hdiv : (1 / (2 * Real.pi)) * ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u ∈
      Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨mul_pos (by positivity) hmem.1, ?_⟩
    calc (1 / (2 * Real.pi)) * ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u
        < (1 / (2 * Real.pi)) * Real.pi := mul_lt_mul_of_pos_left hmem.2 (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [deriv_psiMainBranch_zero_eq_sub hz.ne']
  simp only [hz, ↓reduceIte]
  change 1 / 2 - 1 / (2 * Real.pi) * ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u ∈
    Set.Ioo (0 : ℝ) (1 / 2)
  exact ⟨by linarith [hdiv.2], by linarith [hdiv.1]⟩

/-- **Strict unit-interval range of `Ψ_0'`**: `Ψ_0'(z) ∈ (0, 1)` for all `z : ℝ`. -/
theorem deriv_psiMainBranch_zero_mem_Ioo (z : ℝ) :
    deriv (psiMainBranch 0) z ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hpos := deriv_psiMainBranch_zero_mem_Ioo_pos (neg_pos.mpr hz_neg)
    have hsym := deriv_psiMainBranch_zero_neg_add z
    exact ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
  · have h0 : deriv (psiMainBranch 0) 0 = 1 / 2 := by
      simpa [TauCeti.Real.erfc_zero] using deriv_psiMainBranch_zero le_rfl
    rw [h0]; exact ⟨by norm_num, by norm_num⟩
  · have hpos := deriv_psiMainBranch_zero_mem_Ioo_pos hz_pos
    exact ⟨hpos.1, by linarith [hpos.2]⟩

/-- Strict positivity `0 < Ψ_0'(z)` for all `z : ℝ`. -/
theorem deriv_psiMainBranch_zero_pos (z : ℝ) :
    0 < deriv (psiMainBranch 0) z :=
  (deriv_psiMainBranch_zero_mem_Ioo z).1

/-- Strict upper bound `Ψ_0'(z) < 1` for all `z : ℝ`. -/
theorem deriv_psiMainBranch_zero_lt_one (z : ℝ) :
    deriv (psiMainBranch 0) z < 1 :=
  (deriv_psiMainBranch_zero_mem_Ioo z).2

private lemma deriv_psiMainBranch_zero_strictAnti_pos {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz : z₁ < z₂) :
    deriv (psiMainBranch 0) z₂ < deriv (psiMainBranch 0) z₁ := by
  have hz₂ : 0 < z₂ := hz₁.trans hz
  rw [deriv_psiMainBranch_zero_eq_sub hz₁.ne', deriv_psiMainBranch_zero_eq_sub hz₂.ne']
  simp only [hz₁, hz₂, ↓reduceIte]
  have hcc : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hu ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have hint_lt : ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z₁ u <
      ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z₂ u := by
    refine setIntegral_Ioi_lt_of_lt (integrableOn_zeroPosIntegrand hz₁.ne')
      (integrableOn_zeroPosIntegrand hz₂.ne') ((continuousOn_zeroPosIntegrand_Ioi z₁).mono hcc)
      ((continuousOn_zeroPosIntegrand_Ioi z₂).mono hcc) fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have hexp_lt : Real.exp (-2 * u ^ 2 / z₁ ^ 2) < Real.exp (-2 * u ^ 2 / z₂ ^ 2) := by
      rw [Real.exp_lt_exp, show -2 * u ^ 2 / z₁ ^ 2 = -(2 * u ^ 2 / z₁ ^ 2) by ring,
        show -2 * u ^ 2 / z₂ ^ 2 = -(2 * u ^ 2 / z₂ ^ 2) by ring]
      exact neg_lt_neg (div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hz₁) (by nlinarith))
    have hlog_lt : Real.log (1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z₁ ^ 2)) <
        Real.log (1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z₂ ^ 2)) :=
      Real.log_lt_log (by positivity)
        (by linarith [mul_lt_mul_of_pos_left hexp_lt (sq_pos_of_pos hu_pos)])
    exact div_lt_div_of_pos_right hlog_lt (sq_pos_of_pos hu_pos)
  have hmul := mul_lt_mul_of_pos_left hint_lt (by positivity : 0 < 1 / (2 * Real.pi))
  change 1 / 2 - 1 / (2 * Real.pi) * ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z₂ u <
      1 / 2 - 1 / (2 * Real.pi) * ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z₁ u
  linarith

/-- **Strict monotonicity of `Ψ_0'`**: `deriv (psiMainBranch 0)` is strictly decreasing on `ℝ`. -/
theorem strictAnti_deriv_psiMainBranch_zero :
    StrictAnti (deriv (psiMainBranch 0)) := by
  intro z₁ z₂ hz
  have hhalf : deriv (psiMainBranch 0) 0 = 1 / 2 := by
    simpa [TauCeti.Real.erfc_zero] using deriv_psiMainBranch_zero le_rfl
  rcases lt_trichotomy z₁ 0 with hz₁_neg | rfl | hz₁_pos
  · have hz₁_gt : 1 / 2 < deriv (psiMainBranch 0) z₁ := by
      have := (deriv_psiMainBranch_zero_mem_Ioo_pos (neg_pos.mpr hz₁_neg)).2
      linarith [deriv_psiMainBranch_zero_neg_add z₁]
    rcases lt_trichotomy z₂ 0 with hz₂_neg | rfl | hz₂_pos
    · have hpos := deriv_psiMainBranch_zero_strictAnti_pos (neg_pos.mpr hz₂_neg)
        (neg_lt_neg hz : -z₂ < -z₁)
      linarith [deriv_psiMainBranch_zero_neg_add z₁, deriv_psiMainBranch_zero_neg_add z₂]
    · linarith
    · exact (deriv_psiMainBranch_zero_mem_Ioo_pos hz₂_pos).2.trans hz₁_gt
  · rw [hhalf]; exact (deriv_psiMainBranch_zero_mem_Ioo_pos hz).2
  · exact deriv_psiMainBranch_zero_strictAnti_pos hz₁_pos hz

private lemma norm_psiMainDerivIntegrand_zero_le {z q : ℝ} (hq : q ≠ 0) :
    ‖psiMainDerivIntegrand 0 z q‖ ≤ |z| / (4 * Real.pi) * Real.exp (-2 * q ^ 2) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [Real.norm_eq_abs, psiMainDerivIntegrand_xi_zero_z, abs_zero]; positivity
  · rw [Real.norm_eq_abs, psiMainDerivIntegrand_xi_zero_of_ne_zero hz0 hq, abs_div, abs_neg]
    have hlog_nn : 0 ≤ Real.log (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) :=
      Real.log_nonneg (by linarith [show 0 ≤ z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) by positivity])
    have hlog_le : Real.log (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) ≤
        z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos
        (by positivity : 0 < 1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2))]
    rw [abs_of_nonneg hlog_nn]
    have hden_pos : 0 < 4 * Real.pi * |z| * q ^ 2 := by
      have := Real.pi_pos; have := abs_pos.mpr hz0; have := sq_pos_iff.mpr hq; positivity
    have hden_abs : |4 * Real.pi * z * q ^ 2| = 4 * Real.pi * |z| * q ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg q)]
    rw [hden_abs]
    calc Real.log (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * |z| * q ^ 2)
        ≤ (z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * |z| * q ^ 2) :=
          div_le_div_of_nonneg_right hlog_le hden_pos.le
      _ = |z| / (4 * Real.pi) * Real.exp (-2 * q ^ 2) := by
          rw [← sq_abs z]; field_simp [abs_ne_zero.mpr hz0, hq, Real.pi_ne_zero]

/-- **Continuity of `Ψ_0'`**: `deriv (psiMainBranch 0)` is continuous on `ℝ`. -/
theorem continuous_deriv_psiMainBranch_zero :
    Continuous (deriv (psiMainBranch 0)) := by
  have hfun : deriv (psiMainBranch 0) =
      fun z : ℝ ↦ (∫ q : ℝ, psiMainDerivIntegrand 0 z q) + 1 / 2 :=
    funext deriv_psiMainBranch_zero_param
  rw [hfun, continuous_iff_continuousAt]
  refine fun z₀ ↦ ContinuousAt.add ?_ continuousAt_const
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  let C : ℝ := (|z₀| + 1) / (4 * Real.pi)
  refine continuousAt_of_dominated (F := fun z q : ℝ ↦ psiMainDerivIntegrand 0 z q)
    (Filter.Eventually.of_forall fun z ↦
      (integrable_psiMainDerivIntegrand_zero z).aestronglyMeasurable)
    ?_ ((integrable_exp_neg_mul_sq two_pos).const_mul C) ?_
  · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    have hz_dist : |z - z₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have hz_le : |z| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub z z₀]
    refine hae.mono fun q hq0 ↦ (norm_psiMainDerivIntegrand_zero_le hq0).trans ?_
    dsimp only [C]; gcongr
  · refine hae.mono fun q hq0 ↦ ?_
    by_cases hz₀0 : z₀ = 0
    · subst hz₀0
      rw [ContinuousAt, psiMainDerivIntegrand_xi_zero_z]
      let K : ℝ := Real.exp (-2 * q ^ 2) / (4 * Real.pi)
      have hlim : Tendsto (fun z : ℝ ↦ K * |z|) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul continuous_abs.continuousAt :
          Tendsto (fun z : ℝ ↦ K * |z|) (𝓝 0) (𝓝 (K * |(0 : ℝ)|)))
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun z ↦ ?_) hlim
      calc ‖psiMainDerivIntegrand 0 z q‖
          ≤ |z| / (4 * Real.pi) * Real.exp (-2 * q ^ 2) := norm_psiMainDerivIntegrand_zero_le hq0
        _ = K * |z| := by dsimp only [K]; ring
    · have hev : (fun z : ℝ ↦ psiMainDerivIntegrand 0 z q) =ᶠ[𝓝 z₀] fun z : ℝ ↦
          -Real.log (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2)) / (4 * Real.pi * z * q ^ 2) := by
        filter_upwards [isOpen_ne.mem_nhds hz₀0] with z hz
        exact psiMainDerivIntegrand_xi_zero_of_ne_zero hz hq0
      rw [continuousAt_congr hev]
      have hden_ne : 4 * Real.pi * z₀ * q ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz₀0)
          (pow_ne_zero 2 hq0)
      have hlog : ContinuousAt
          (fun z : ℝ ↦ -Real.log (1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2))) z₀ := by
        have hc : Continuous fun z : ℝ ↦ 1 + z ^ 2 * q ^ 2 * Real.exp (-2 * q ^ 2) := by fun_prop
        exact (hc.continuousAt.log (by positivity)).neg
      exact hlog.div (by fun_prop) hden_ne

/-- **Asymptotic limit at `+∞`**: `Ψ_0'(z) → 0` as `z → +∞`. -/
theorem tendsto_deriv_psiMainBranch_zero_atTop :
    Tendsto (deriv (psiMainBranch 0)) atTop (𝓝 0) := by
  have heq : deriv (psiMainBranch 0) =ᶠ[atTop] fun z : ℝ ↦
      1 / 2 - (1 / (2 * Real.pi)) * ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [deriv_psiMainBranch_zero_eq_sub hz.ne']
    simp only [hz, ↓reduceIte, one_div]; rfl
  rw [tendsto_congr' heq]
  have hint_lim : Tendsto (fun z : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u) atTop
      (𝓝 Real.pi) := by
    rw [← integral_log_one_add_sq_div_sq_eq_pi]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.log (1 + u ^ 2) / u ^ 2) ?_ ?_
      integrableOn_log_one_add_sq_div_sq ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _
      exact (continuousOn_zeroPosIntegrand_Ioi z).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (zeroPosIntegrand_pos hu)]
      exact (zeroPosIntegrand_lt_ref hz.ne' hu).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have hpow : Tendsto (fun z : ℝ ↦ -2 * u ^ 2 / z ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_id)
      have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-2 * u ^ 2 / z ^ 2)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hpow
      have harg : Tendsto (fun z : ℝ ↦ 1 + u ^ 2 * Real.exp (-2 * u ^ 2 / z ^ 2)) atTop
          (𝓝 (1 + u ^ 2)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
      exact ((Real.continuousAt_log (by positivity : 1 + u ^ 2 ≠ 0)).tendsto.comp harg).div_const
        (u ^ 2)
  have hlim : Tendsto (fun z : ℝ ↦ 1 / 2 - (1 / (2 * Real.pi)) *
      ∫ u in Set.Ioi (0 : ℝ), zeroPosIntegrand z u) atTop
      (𝓝 (1 / 2 - (1 / (2 * Real.pi)) * Real.pi)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hint_lim)
  have hzero : 1 / 2 - (1 / (2 * Real.pi)) * Real.pi = 0 := by field_simp [Real.pi_ne_zero]; ring
  rwa [hzero] at hlim

/-- **Asymptotic limit at `-∞`**: `Ψ_0'(z) → 1` as `z → -∞`. -/
theorem tendsto_deriv_psiMainBranch_zero_atBot :
    Tendsto (deriv (psiMainBranch 0)) atBot (𝓝 1) := by
  have heq : deriv (psiMainBranch 0) = fun z : ℝ ↦ 1 - deriv (psiMainBranch 0) (-z) := by
    funext z; linarith [deriv_psiMainBranch_zero_neg_add z]
  rw [heq]
  simpa using tendsto_const_nhds.sub
    (tendsto_deriv_psiMainBranch_zero_atTop.comp tendsto_neg_atBot_atTop)

/-- **Strict concavity of `Ψ_0`** on `ℝ`. -/
theorem strictConcaveOn_psiMainBranch_zero :
    StrictConcaveOn ℝ Set.univ (psiMainBranch 0) :=
  strictAnti_deriv_psiMainBranch_zero.strictConcaveOn_univ_of_deriv
    (Differentiable.continuous fun z ↦ (hasDerivAt_psiMainBranch_zero_param z).differentiableAt)

/-! ### 4. Legendre transform, Table I, and Beta RW rescaling -/

/-- Zero-position Legendre-transform rate function `Φ̂_0(Z) = sup_{z ∈ ℝ} (Ψ_0(z) - z Z)`
for `Z ∈ (0, 1)`. -/
def phiHatZero (Z : ℝ) : ℝ := sSup (Set.range fun z : ℝ ↦ psiMainBranch 0 z - z * Z)

/-- Definitional unfolding of `phiHatZero`. -/
theorem phiHatZero_def (Z : ℝ) :
    phiHatZero Z = sSup (Set.range fun z : ℝ ↦ psiMainBranch 0 z - z * Z) := by
  unfold phiHatZero; rfl

/-- Zero-position logarithmic rate function `Φ_0(H) = Φ̂_0(exp H)`. -/
def phiZero (H : ℝ) : ℝ := phiHatZero (Real.exp H)

/-- Definitional unfolding of `phiZero`. -/
theorem phiZero_def (H : ℝ) : phiZero H = phiHatZero (Real.exp H) := by
  unfold phiZero; rfl

/-- Beta random-walk rescaled zero-position rate function `Φ̂_0^RW(Z) = (α / √2) Φ̂_0(Z)`. -/
def rwPhiHatZero (α Z : ℝ) : ℝ := rwRateZOfContinuum α phiHatZero Z

/-- Definitional unfolding of `rwPhiHatZero`. -/
theorem rwPhiHatZero_def (α Z : ℝ) :
    rwPhiHatZero α Z = (α / Real.sqrt 2) * phiHatZero Z := by
  unfold rwPhiHatZero; rw [rwRateZOfContinuum_def]

/-- Characterization of `rwPhiHatZero` via `rwRateZOfContinuum`. -/
theorem rwPhiHatZero_eq_rwRateZOfContinuum (α Z : ℝ) :
    rwPhiHatZero α Z = rwRateZOfContinuum α phiHatZero Z := by
  unfold rwPhiHatZero; rfl

/-- Beta random-walk rescaled zero-position logarithmic rate function
`Φ_0^RW(H) = (α / √2) Φ_0(H)`. -/
def rwPhiZero (α H : ℝ) : ℝ := rwRateHOfContinuum α phiZero H

/-- Definitional unfolding of `rwPhiZero`. -/
theorem rwPhiZero_def (α H : ℝ) :
    rwPhiZero α H = (α / Real.sqrt 2) * phiZero H := by
  unfold rwPhiZero; rw [rwRateHOfContinuum_def]

/-- Characterization of `rwPhiZero` via `rwRateHOfContinuum`. -/
theorem rwPhiZero_eq_rwRateHOfContinuum (α H : ℝ) :
    rwPhiZero α H = rwRateHOfContinuum α phiZero H := by
  unfold rwPhiZero; rfl

/-- Exponential change of variables `Φ_0^RW(H) = Φ̂_0^RW(exp H)`. -/
theorem rwPhiZero_eq_rwPhiHatZero_exp (α H : ℝ) :
    rwPhiZero α H = rwPhiHatZero α (Real.exp H) := by
  rw [rwPhiZero_def, rwPhiHatZero_def, phiZero_def]

private lemma psiMainBranch_zero_strict_tangent_lt {z z₀ : ℝ} (hz : z ≠ z₀) :
    psiMainBranch 0 z - z * deriv (psiMainBranch 0) z₀ <
      psiMainBranch 0 z₀ - z₀ * deriv (psiMainBranch 0) z₀ := by
  let g : ℝ → ℝ := fun x ↦ psiMainBranch 0 x - x * deriv (psiMainBranch 0) z₀
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (deriv (psiMainBranch 0) x - deriv (psiMainBranch 0) z₀) x := fun x ↦ by
    have h1 := hasDerivAt_psiMainBranch_zero_param x
    rw [← deriv_psiMainBranch_zero_param x] at h1
    exact (h1.sub ((hasDerivAt_id' x).mul_const (deriv (psiMainBranch 0) z₀))).congr_deriv
      (by ring)
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ hlt
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
    have hc_deriv : 0 < deriv (psiMainBranch 0) c - deriv (psiMainBranch 0) z₀ :=
      sub_pos.mpr (strictAnti_deriv_psiMainBranch_zero hc_mem.2)
    have hdiff : 0 < g z₀ - g z :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp (hc_eq ▸ hc_deriv)
    dsimp only [g] at hdiff; linarith
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ hgt
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
    have hc_deriv : deriv (psiMainBranch 0) c - deriv (psiMainBranch 0) z₀ < 0 :=
      sub_neg.mpr (strictAnti_deriv_psiMainBranch_zero hc_mem.1)
    have hdiff : g z - g z₀ < 0 :=
      (div_neg_iff.mp (hc_eq ▸ hc_deriv)).elim
        (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hgt).le)) (fun h ↦ h.1)
    dsimp only [g] at hdiff; linarith

private lemma psiMainBranch_zero_tangent_le (z z₀ : ℝ) :
    psiMainBranch 0 z - z * deriv (psiMainBranch 0) z₀ ≤
      psiMainBranch 0 z₀ - z₀ * deriv (psiMainBranch 0) z₀ := by
  rcases eq_or_ne z z₀ with rfl | hne
  · exact le_rfl
  · exact (psiMainBranch_zero_strict_tangent_lt hne).le

/-- Strict negativity of `log Ψ_0'(z)` for all `z : ℝ` (`H < 0`). -/
theorem log_deriv_psiMainBranch_zero_neg (z : ℝ) :
    Real.log (deriv (psiMainBranch 0) z) < 0 :=
  Real.log_neg (deriv_psiMainBranch_zero_pos z) (deriv_psiMainBranch_zero_lt_one z)

/-- Bijection of `Ψ_0' : ℝ → (0, 1)`: every `Z ∈ (0, 1)` is attained at a unique `z : ℝ`. -/
theorem existsUnique_deriv_psiMainBranch_zero {Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! z : ℝ, deriv (psiMainBranch 0) z = Z := by
  obtain ⟨b, hb⟩ :=
    (tendsto_deriv_psiMainBranch_zero_atTop.eventually (gt_mem_nhds hZ.1)).exists
  obtain ⟨a, ha⟩ :=
    (tendsto_deriv_psiMainBranch_zero_atBot.eventually (lt_mem_nhds hZ.2)).exists
  have hab : a < b := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [hZ.1, hZ.2]
    · linarith [strictAnti_deriv_psiMainBranch_zero hlt]
  have hivt := intermediate_value_Ioo' hab.le continuous_deriv_psiMainBranch_zero.continuousOn
  obtain ⟨z, _, hz⟩ := hivt ⟨hb, ha⟩
  exact ⟨z, hz, fun y hy ↦ strictAnti_deriv_psiMainBranch_zero.injective (hy.trans hz.symm)⟩

/-- Unique logarithmic derivative preimage: for every `H < 0`, there is a unique `z : ℝ` such that
`H = log Ψ_0'(z)`. -/
theorem existsUnique_log_deriv_psiMainBranch_zero {H : ℝ} (hH : H < 0) :
    ∃! z : ℝ, H = Real.log (deriv (psiMainBranch 0) z) := by
  have hexp : Real.exp H ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos H, Real.exp_lt_one_iff.mpr hH⟩
  obtain ⟨z, hz, huniq⟩ := existsUnique_deriv_psiMainBranch_zero hexp
  refine ⟨z, ?_, fun y hy ↦ huniq y ?_⟩
  · dsimp only; rw [hz, Real.log_exp]
  · dsimp only at hy ⊢; rw [← Real.exp_log (deriv_psiMainBranch_zero_pos y), ← hy]

/-- **Bijection of `z ↦ log Ψ_0'(z)` onto `(-∞, 0)`**: every real `z` maps into `(-∞, 0)` and
every `H < 0` has a unique preimage `z`. -/
theorem table1_bijection :
    (∀ z : ℝ, Real.log (deriv (psiMainBranch 0) z) < 0) ∧
      ∀ {H : ℝ}, H < 0 → ∃! z : ℝ, H = Real.log (deriv (psiMainBranch 0) z) :=
  ⟨log_deriv_psiMainBranch_zero_neg, fun hH ↦ existsUnique_log_deriv_psiMainBranch_zero hH⟩

/-- **Parametric evaluation of `Φ̂_0`**: for all `z : ℝ`,
`Φ̂_0(Ψ_0'(z)) = Ψ_0(z) - z Ψ_0'(z)`. -/
theorem phiHatZero_deriv_eq (z : ℝ) :
    phiHatZero (deriv (psiMainBranch 0) z) =
      psiMainBranch 0 z - z * deriv (psiMainBranch 0) z := by
  rw [phiHatZero_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; exact psiMainBranch_zero_tangent_le x z
  · refine le_csSup ?_ ⟨z, rfl⟩
    exact ⟨psiMainBranch 0 z - z * deriv (psiMainBranch 0) z,
      by rintro _ ⟨x, rfl⟩; exact psiMainBranch_zero_tangent_le x z⟩

private lemma bddAbove_phiHatZero_range {Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove (Set.range fun z : ℝ ↦ psiMainBranch 0 z - z * Z) := by
  obtain ⟨z₀, hz₀, _⟩ := existsUnique_deriv_psiMainBranch_zero hZ
  refine ⟨psiMainBranch 0 z₀ - z₀ * Z, ?_⟩
  rintro _ ⟨x, rfl⟩; simpa [hz₀] using psiMainBranch_zero_tangent_le x z₀

/-- **Parametric evaluation of `Φ_0`**: if `H = log Ψ_0'(z)`,
then `Φ_0(H) = Ψ_0(z) - z Ψ_0'(z)`. -/
theorem phiZero_eq_parametric {H z : ℝ} (hHz : H = Real.log (deriv (psiMainBranch 0) z)) :
    phiZero H = psiMainBranch 0 z - z * deriv (psiMainBranch 0) z := by
  rw [phiZero_def, hHz, Real.exp_log (deriv_psiMainBranch_zero_pos z)]
  exact phiHatZero_deriv_eq z

/-- **Parametric evaluation of `Φ_0^RW`**: if `H = log Ψ_0'(z)`, then
`Φ_0^RW(H) = (α / √2) (Ψ_0(z) - z Ψ_0'(z))`. -/
theorem rwPhiZero_eq_parametric (α : ℝ) {H z : ℝ}
    (hHz : H = Real.log (deriv (psiMainBranch 0) z)) :
    rwPhiZero α H = (α / Real.sqrt 2) * (psiMainBranch 0 z - z * deriv (psiMainBranch 0) z) := by
  rw [rwPhiZero_def, phiZero_eq_parametric hHz]

/-- **Legendre duality at `ξ = 0`**: for all `z : ℝ`,
`Ψ_0(z) = inf_{Z ∈ (0, 1)} (Φ̂_0(Z) + z Z)`. -/
theorem psiMainBranch_zero_eq_inf_legendre (z : ℝ) :
    psiMainBranch 0 z = sInf {phiHatZero Z + z * Z | Z ∈ Set.Ioo (0 : ℝ) 1} := by
  have hlb : ∀ y ∈ {phiHatZero Z + z * Z | Z ∈ Set.Ioo (0 : ℝ) 1}, psiMainBranch 0 z ≤ y := by
    rintro y ⟨Z, hZ, rfl⟩
    have hle : psiMainBranch 0 z - z * Z ≤ phiHatZero Z := by
      rw [phiHatZero_def]; exact le_csSup (bddAbove_phiHatZero_range hZ) ⟨z, rfl⟩
    linarith
  refine le_antisymm
    (le_csInf ⟨_, deriv (psiMainBranch 0) z, deriv_psiMainBranch_zero_mem_Ioo z, rfl⟩ hlb)
    (csInf_le ⟨psiMainBranch 0 z, hlb⟩
      ⟨deriv (psiMainBranch 0) z, deriv_psiMainBranch_zero_mem_Ioo z,
        by rw [phiHatZero_deriv_eq z]; ring⟩)

/-- **Beta RW Legendre duality at `ξ = 0`**: for `α > 0` and `z : ℝ`,
`Ψ_0^RW(z) = inf_{Z ∈ (0, 1)} (Φ̂_0^RW(Z) + z Z)`. -/
theorem rwCumulant_zero_eq_inf_legendre {α : ℝ} (hα : 0 < α) (z : ℝ) :
    rwCumulantOfContinuum α (psiMainBranch 0) z =
      sInf {rwPhiHatZero α Z + z * Z | Z ∈ Set.Ioo (0 : ℝ) 1} := by
  let c : ℝ := α / Real.sqrt 2
  have hc_pos : 0 < c := div_pos hα (Real.sqrt_pos.mpr zero_lt_two)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpt : ∀ Z : ℝ,
      rwPhiHatZero α Z + z * Z = c * (phiHatZero Z + (z * Real.sqrt 2 / α) * Z) := fun Z ↦ by
    rw [rwPhiHatZero_def]; dsimp only [c]; field_simp [hα.ne', hsq2_ne]
  have hset : {rwPhiHatZero α Z + z * Z | Z ∈ Set.Ioo (0 : ℝ) 1} =
      (fun y ↦ c * y) '' {phiHatZero Z + (z * Real.sqrt 2 / α) * Z | Z ∈ Set.Ioo (0 : ℝ) 1} := by
    ext y; constructor
    · rintro ⟨Z, hZ, rfl⟩; exact ⟨_, ⟨Z, hZ, rfl⟩, (hpt Z).symm⟩
    · rintro ⟨w, ⟨Z, hZ, rfl⟩, rfl⟩; exact ⟨Z, hZ, hpt Z⟩
  have hne : {phiHatZero Z + (z * Real.sqrt 2 / α) * Z | Z ∈ Set.Ioo (0 : ℝ) 1}.Nonempty :=
    ⟨_, deriv (psiMainBranch 0) (z * Real.sqrt 2 / α), deriv_psiMainBranch_zero_mem_Ioo _, rfl⟩
  have hbdd : BddBelow {phiHatZero Z + (z * Real.sqrt 2 / α) * Z | Z ∈ Set.Ioo (0 : ℝ) 1} := by
    refine ⟨psiMainBranch 0 (z * Real.sqrt 2 / α), ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩; rw [phiHatZero_def]
    linarith [le_csSup (bddAbove_phiHatZero_range hZ) ⟨z * Real.sqrt 2 / α, rfl⟩]
  rw [rwCumulantOfContinuum_def, psiMainBranch_zero_eq_inf_legendre (z * Real.sqrt 2 / α), hset]
  exact Monotone.map_csInf_of_continuousAt
    (f := fun y ↦ c * y) (continuous_const.mul continuous_id).continuousAt
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc_pos.le) hne hbdd

/-- Nonnegativity of `Φ̂_0(Z)` for `Z ∈ (0, 1)`. -/
theorem phiHatZero_nonneg {Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ phiHatZero Z := by
  rw [phiHatZero_def]
  calc (0 : ℝ) = psiMainBranch 0 0 - 0 * Z := by simp
    _ ≤ sSup (Set.range fun z : ℝ ↦ psiMainBranch 0 z - z * Z) :=
        le_csSup (bddAbove_phiHatZero_range hZ) ⟨0, rfl⟩

/-- Vanishing of `Φ̂_0` at the typical value `Z_typ = 1 / 2`. -/
theorem phiHatZero_half : phiHatZero (1 / 2) = 0 := by
  have h0 : deriv (psiMainBranch 0) 0 = 1 / 2 := by
    simpa [TauCeti.Real.erfc_zero] using deriv_psiMainBranch_zero le_rfl
  rw [← h0, phiHatZero_deriv_eq 0, psiMainBranch_zero, zero_mul, sub_zero]

/-- Strict positivity of `Φ̂_0(Z)` for `Z ∈ (0, 1) \ {1 / 2}`. -/
theorem phiHatZero_pos {Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) (hZ_ne : Z ≠ 1 / 2) :
    0 < phiHatZero Z := by
  obtain ⟨z, hz, _⟩ := existsUnique_deriv_psiMainBranch_zero hZ
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0
    have : deriv (psiMainBranch 0) 0 = 1 / 2 := by
      simpa [TauCeti.Real.erfc_zero] using deriv_psiMainBranch_zero le_rfl
    exact hZ_ne (hz.symm.trans this)
  have hstrict := psiMainBranch_zero_strict_tangent_lt hz_ne.symm
  rw [psiMainBranch_zero, zero_mul, sub_zero, hz] at hstrict
  rwa [← hz, phiHatZero_deriv_eq z, hz]

/-- Characterization of the zero locus of `Φ̂_0` on `(0, 1)`: `Φ̂_0(Z) = 0 ↔ Z = 1 / 2`. -/
theorem phiHatZero_eq_zero_iff {Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) :
    phiHatZero Z = 0 ↔ Z = 1 / 2 :=
  ⟨fun h ↦ by by_contra hne; linarith [phiHatZero_pos hZ hne], fun h ↦ h ▸ phiHatZero_half⟩

/-- Reflection symmetry `Φ̂_0(1 - Z) = Φ̂_0(Z)` for `Z ∈ (0, 1)`. -/
theorem phiHatZero_one_sub {Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) :
    phiHatZero (1 - Z) = phiHatZero Z := by
  have h1Z : 1 - Z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hZ.2], by linarith [hZ.1]⟩
  rw [phiHatZero_def, phiHatZero_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    have hpt : psiMainBranch 0 z - z * (1 - Z) = psiMainBranch 0 (-z) - (-z) * Z := by
      rw [psiMainBranch_zero_neg]; ring
    calc psiMainBranch 0 z - z * (1 - Z)
        = psiMainBranch 0 (-z) - (-z) * Z := hpt
      _ ≤ sSup (Set.range fun z : ℝ ↦ psiMainBranch 0 z - z * Z) :=
          le_csSup (bddAbove_phiHatZero_range hZ) ⟨-z, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    have hpt : psiMainBranch 0 z - z * Z = psiMainBranch 0 (-z) - (-z) * (1 - Z) := by
      rw [psiMainBranch_zero_neg]; ring
    calc psiMainBranch 0 z - z * Z
        = psiMainBranch 0 (-z) - (-z) * (1 - Z) := hpt
      _ ≤ sSup (Set.range fun z : ℝ ↦ psiMainBranch 0 z - z * (1 - Z)) :=
          le_csSup (bddAbove_phiHatZero_range h1Z) ⟨-z, rfl⟩

/-- Nonnegativity of `Φ_0(H)` for `H < 0`. -/
theorem phiZero_nonneg {H : ℝ} (hH : H < 0) : 0 ≤ phiZero H := by
  rw [phiZero_def]; exact phiHatZero_nonneg ⟨Real.exp_pos H, Real.exp_lt_one_iff.mpr hH⟩

/-- Vanishing of `Φ_0` at the typical log-value `H_typ = -log 2`. -/
theorem phiZero_log_half : phiZero (-Real.log 2) = 0 := by
  rw [phiZero_def, Real.exp_neg, Real.exp_log two_pos, ← one_div, phiHatZero_half]

/-- Characterization of the zero locus of `Φ_0` on `(-∞, 0)`: `Φ_0(H) = 0 ↔ H = -log 2`. -/
theorem phiZero_eq_zero_iff {H : ℝ} (hH : H < 0) :
    phiZero H = 0 ↔ H = -Real.log 2 := by
  rw [phiZero_def, phiHatZero_eq_zero_iff ⟨Real.exp_pos H, Real.exp_lt_one_iff.mpr hH⟩]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.exp_neg, Real.exp_log two_pos, one_div]⟩
  have hlog := congrArg Real.log h
  rwa [Real.log_exp, one_div, Real.log_inv] at hlog

/-- Vanishing of `rwPhiHatZero` at `α = 0`. -/
@[simp]
theorem rwPhiHatZero_zero (Z : ℝ) : rwPhiHatZero 0 Z = 0 := by simp [rwPhiHatZero_def]

/-- Vanishing of `rwPhiHatZero` at `Z_typ = 1 / 2`. -/
theorem rwPhiHatZero_half (α : ℝ) : rwPhiHatZero α (1 / 2) = 0 := by
  rw [rwPhiHatZero_def, phiHatZero_half, mul_zero]

/-- Vanishing of `rwPhiZero` at `α = 0`. -/
@[simp]
theorem rwPhiZero_zero (H : ℝ) : rwPhiZero 0 H = 0 := by simp [rwPhiZero_def]

/-- Vanishing of `rwPhiZero` at `H_typ = -log 2`. -/
theorem rwPhiZero_log_half (α : ℝ) : rwPhiZero α (-Real.log 2) = 0 := by
  rw [rwPhiZero_def, phiZero_log_half, mul_zero]

/-- **Strict convexity of `Φ̂_0` on `(0, 1)`**. -/
theorem strictConvexOn_phiHatZero :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) phiHatZero := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro Z₁ hZ₁ Z₂ hZ₂ hne a b ha hb hab
  have hZ : a • Z₁ + b • Z₂ ∈ Set.Ioo (0 : ℝ) 1 := (convex_Ioo 0 1) hZ₁ hZ₂ ha.le hb.le hab
  obtain ⟨z₁, hz₁, _⟩ := existsUnique_deriv_psiMainBranch_zero hZ₁
  obtain ⟨z₂, hz₂, _⟩ := existsUnique_deriv_psiMainBranch_zero hZ₂
  obtain ⟨z, hz, _⟩ := existsUnique_deriv_psiMainBranch_zero hZ
  have hZ_ne1 : a • Z₁ + b • Z₂ ≠ Z₁ := fun heq ↦ by
    rw [smul_eq_mul, smul_eq_mul] at heq
    have hd : b * (Z₂ - Z₁) = 0 := by linear_combination heq - Z₁ * hab
    exact (mul_eq_zero.mp hd).elim (fun h ↦ by linarith) fun h ↦ hne (sub_eq_zero.mp h).symm
  have hZ_ne2 : a • Z₁ + b • Z₂ ≠ Z₂ := fun heq ↦ by
    rw [smul_eq_mul, smul_eq_mul] at heq
    have hd : a * (Z₁ - Z₂) = 0 := by linear_combination heq - Z₂ * hab
    exact (mul_eq_zero.mp hd).elim (fun h ↦ by linarith) fun h ↦ hne (sub_eq_zero.mp h)
  have hlt1 : psiMainBranch 0 z - z * Z₁ < phiHatZero Z₁ := by
    rw [← hz₁, phiHatZero_deriv_eq z₁]
    exact psiMainBranch_zero_strict_tangent_lt (fun h ↦ hZ_ne1 (by rw [← hz, ← hz₁, h]))
  have hlt2 : psiMainBranch 0 z - z * Z₂ < phiHatZero Z₂ := by
    rw [← hz₂, phiHatZero_deriv_eq z₂]
    exact psiMainBranch_zero_strict_tangent_lt (fun h ↦ hZ_ne2 (by rw [← hz, ← hz₂, h]))
  have hcomb : a * (psiMainBranch 0 z - z * Z₁) + b * (psiMainBranch 0 z - z * Z₂) <
      a * phiHatZero Z₁ + b * phiHatZero Z₂ :=
    add_lt_add (mul_lt_mul_of_pos_left hlt1 ha) (mul_lt_mul_of_pos_left hlt2 hb)
  have hlhs : a * (psiMainBranch 0 z - z * Z₁) + b * (psiMainBranch 0 z - z * Z₂) =
      phiHatZero (a • Z₁ + b • Z₂) := by
    rw [← hz, phiHatZero_deriv_eq z, hz, smul_eq_mul, smul_eq_mul]
    linear_combination (psiMainBranch 0 z) * hab
  simpa only [hlhs, smul_eq_mul] using hcomb

/-- **Strict convexity of `Φ̂_0^RW` on `(0, 1)`** for `α > 0`. -/
theorem strictConvexOn_rwPhiHatZero {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (rwPhiHatZero α) := by
  refine ⟨convex_Ioo 0 1, fun Z₁ hZ₁ Z₂ hZ₂ hne a b ha hb hab ↦ ?_⟩
  have hc : 0 < α / Real.sqrt 2 := div_pos hα (Real.sqrt_pos.mpr zero_lt_two)
  have hstrict := strictConvexOn_phiHatZero.2 hZ₁ hZ₂ hne ha hb hab
  rw [rwPhiHatZero_def, rwPhiHatZero_def, rwPhiHatZero_def]
  simp only [smul_eq_mul] at hstrict ⊢
  nlinarith

end Papers.arxiv_2307_15041
end
