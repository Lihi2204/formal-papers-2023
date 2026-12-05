module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2311_16088.LimitingConstants

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# Special-Function Evaluations and Gamma-Maximum Representations of `R(d, p, α)`

This module formalizes in Lean with standard Lean axioms the special-function evaluations and
probabilistic representations in Appendix A (`sec:app`) of Remco van der Hofstad and Bas Lodewijks,
*Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:
the two-dimensional Gauss hypergeometric closed form `R(2, q, α)`, the `q → ∞` limit to
`R(2, ∞, α)`, the general-`d` Gamma-maximum moment representation, the repaired Gamma-comparison
identity on the positive-shape regime `d - 1 < α < d`, and explicit counterexamples on genuine
carriers for the two Appendix A errata items.

## Main declarations

* `Papers.«arxiv-2311.16088».limitingConstant_two_eq_hypergeometric`,
  `tendsto_limitingConstant_two_atTop`
* `Papers.«arxiv-2311.16088».limitingConstant_eq_gammaMax_moment`,
  `gammaMax_moment_eq_prob_gt_max`
* `Papers.«arxiv-2311.16088».transposedHypergeomSeries`, `transposedHypergeomSeries_def`,
  `transposedHypergeomSeries_counterexample`, `gammaMax_moment_comparison_counterexample`

## Source correspondence

* Appendix A (`eq:intpart`, `eq:Rp`): `limitingConstant_two_eq_hypergeometric`,
  `tendsto_limitingConstant_two_atTop`.
* Appendix A (`eq:Rexp` and Gamma-comparison display): `limitingConstant_eq_gammaMax_moment`,
  `gammaMax_moment_eq_prob_gt_max`.

## Formalization notes

* Appendix A, hypergeometric series display (`_2F_1(a, b, c, z)`): in `arXiv:2311.16088`, the
  inline Gamma-ratio series display writes `Γ(c + n) Γ(b) / (Γ(c) Γ(b + n))` instead of the
  standard Gauss hypergeometric coefficient `Γ(b + n) Γ(c) / (Γ(b) Γ(c + n))`.
  `limitingConstant_two_eq_hypergeometric` proves the formula with `ordinaryHypergeometric`, and
  `transposedHypergeomSeries_counterexample` exhibits the discrepancy at `(d, q, α) = (2, 1, 1)`
  (`R(2, 1, 1) = 4 log 2` vs `8`).
* Appendix A, Gamma-comparison display (`E[M_{d,p}^{(α - d)/p}]` vs `P(Γ' > max_i Γ_i)`): in
  `arXiv:2311.16088`, writing the integral against `Γ' ~ Gamma((α - (d - 1))/p, 1)` requires
  positive shape `d - 1 < α < d` rather than all `0 < α < d`. `gammaMax_moment_eq_prob_gt_max`
  proves the identity on `d - 1 < α < d`, and `gammaMax_moment_comparison_counterexample`
  exhibits the breakdown at `(d, q, α) = (2, 1, 1/2)`.
-/

public section

open scoped ENNReal NNReal Topology
open Filter Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_16088

/-! ### 1. Two-Dimensional Gauss Hypergeometric Closed Form and `p → ∞` Limit -/

private theorem limitingConstant_two_eq_intervalIntegral {q : ℝ} (hq : 1 ≤ q) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    limitingConstant 2 (ENNReal.ofReal q) α = ((2 : ℝ) ^ (1 + α) / ((2 - α) * q)) *
      ∫ s in (0 : ℝ)..1, s ^ (1 / q - 1) * (1 + s) ^ (-(α / q)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hα₂_cast : α < ((2 : ℕ) : ℝ) := by simpa using hα₂
  rw [limitingConstant_ofReal_eq_incompleteGamma_integral (by decide) hq hα₀ hα₂_cast,
    integral_Ioi_rpow_mul_lowerIncompleteGamma_pow (by decide) hq hα₀ hα₂_cast]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, (by norm_num : (2 : ℝ) - 1 = 1)]
  have hlow_scale : ∀ x > 0, TauCeti.lowerIncompleteGamma (1 / q) x =
      x ^ (1 / q) * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (1 / q - 1) * Real.exp (-(x * s)) := fun x hx ↦ by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ u ^ (1 / q - 1) * Real.exp (-u)) (a := (0 : ℝ)) (b := 1) hx.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hmul_eq : ∫ s in (0 : ℝ)..1, (x * s) ^ (1 / q - 1) * Real.exp (-(x * s)) =
        x ^ (1 / q - 1) * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (1 / q - 1) * Real.exp (-(x * s)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [Real.mul_rpow hx.le hs.1.le, mul_assoc]
    rw [((eq_inv_mul_iff_mul_eq₀ hx.ne').mp (hmul_eq.symm.trans hcomp)).symm, ← mul_assoc]; congr 1
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring
  let H : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ (1 / q - 1) * (p.2 ^ (α / q - 1) * Real.exp (-((1 + p.1) * p.2)))
  have hH_meas : Measurable H := (measurable_fst.pow_const _).mul ((measurable_snd.pow_const _).mul
    (Real.measurable_exp.comp (((measurable_const.add measurable_fst).mul measurable_snd).neg)))
  have hH_eval : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioi (0 : ℝ), H (s, x) =
      Real.Gamma (α / q) * s ^ (1 / q - 1) * (1 + s) ^ (-(α / q)) := fun s hs ↦ by
    have h1s : 0 < 1 + s := by linarith [hs.1]
    rw [show ∫ x in Set.Ioi (0 : ℝ), H (s, x) = s ^ (1 / q - 1) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (α / q - 1) * Real.exp (-((1 + s) * x)) by
      dsimp [H]; exact integral_const_mul _ _,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (div_pos hα₀ hq_pos) h1s,
      one_div (1 + s), Real.inv_rpow h1s.le, ← Real.rpow_neg h1s.le]; ring
  have hs_base : IntegrableOn (fun s : ℝ ↦ s ^ (1 / q - 1)) (Set.Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith [div_pos zero_lt_one hq_pos]))).mono_set Set.Ioo_subset_Ioc_self
  have hH_int :
      Integrable H ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioi 0))) := by
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (div_pos hα₀ hq_pos)
        (by linarith [hs.1] : 0 < 1 + s)).const_mul (s ^ (1 / q - 1))
    · have hnorm_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioi (0 : ℝ), ‖H (s, x)‖ =
          Real.Gamma (α / q) * s ^ (1 / q - 1) * (1 + s) ^ (-(α / q)) := fun s hs ↦ by
        rw [← hH_eval s hs]; exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
          dsimp [H]; have := hs.1; exact Real.norm_of_nonneg (by positivity)
      have hm_rhs : Measurable (fun s : ℝ ↦
          Real.Gamma (α / q) * s ^ (1 / q - 1) * (1 + s) ^ (-(α / q))) :=
        (measurable_const.mul (measurable_id.pow_const (1 / q - 1))).mul
          ((measurable_const.add measurable_id).pow_const (-(α / q)))
      refine (hs_base.const_mul (Real.Gamma (α / q))).mono'
        (hm_rhs.aestronglyMeasurable.congr ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hnorm_eq s hs).symm
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq s hs]
        have hGamma_nn : 0 ≤ Real.Gamma (α / q) := (Real.Gamma_pos_of_pos (div_pos hα₀ hq_pos)).le
        have h1s_le : (1 : ℝ) ≤ 1 + s := by linarith [hs.1]
        have hpow_le : (1 + s) ^ (-(α / q)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1s_le
            (neg_nonpos.mpr (div_pos hα₀ hq_pos).le)
        exact mul_le_of_le_one_right (mul_nonneg hGamma_nn (Real.rpow_nonneg hs.1.le _)) hpow_le
  have hLHS : ∫ x in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1, H (s, x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((α - 1) / q - 1) *
        TauCeti.lowerIncompleteGamma (1 / q) x * Real.exp (-x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [hlow_scale x hx]
      have hx_pow : x ^ ((α - 1) / q - 1) * x ^ (1 / q) = x ^ (α / q - 1) := by
        rw [← Real.rpow_add hx]; congr 1; field_simp; ring
      rw [show x ^ ((α - 1) / q - 1) *
            (x ^ (1 / q) * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (1 / q - 1) * Real.exp (-(x * s))) *
              Real.exp (-x) = (x ^ (α / q - 1) * Real.exp (-x)) *
            ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (1 / q - 1) * Real.exp (-(x * s)) by
          rw [← hx_pow]; ring, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        dsimp [H]; rw [show Real.exp (-((1 + s) * x)) = Real.exp (-x) * Real.exp (-(x * s)) by
          rw [← Real.exp_add]; congr 1; ring]; ring
  have hRHS : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ x in Set.Ioi (0 : ℝ), H (s, x) =
      Real.Gamma (α / q) * ∫ s in (0 : ℝ)..1, s ^ (1 / q - 1) * (1 + s) ^ (-(α / q)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hH_eval s hs]; ring
  rw [← hLHS, (integral_integral_swap (f := fun s x ↦ H (s, x)) hH_int).symm, hRHS]
  have hGamma_ne : Real.Gamma (α / q) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hα₀ hq_pos)).ne'
  have h2α_ne : (2 : ℝ) - α ≠ 0 := (sub_pos.mpr hα₂).ne'
  have hq2 : q ^ (-2 : ℝ) * q * q = 1 := by
    rw [Real.rpow_neg hq_pos.le, (by norm_num : (2 : ℝ) = ((2 : ℕ) : ℝ)), Real.rpow_natCast]
    field_simp
  rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  calc (2 : ℝ) ^ α * q ^ (-2 : ℝ) / Real.Gamma (α / q) *
        (q * 2 / (2 - α) * (Real.Gamma (α / q) *
          ∫ s in (0 : ℝ)..1, s ^ (1 / q - 1) * (1 + s) ^ (-(α / q))))
      = (2 * (2 : ℝ) ^ α / ((2 - α) * q)) * (q ^ (-2 : ℝ) * q * q) *
          (Real.Gamma (α / q) / Real.Gamma (α / q)) *
            ∫ s in (0 : ℝ)..1, s ^ (1 / q - 1) * (1 + s) ^ (-(α / q)) := by field_simp
    _ = _ := by rw [hq2, div_self hGamma_ne]; ring

/-- **Two-dimensional Gauss hypergeometric closed form** (`1 ≤ q`, `0 < α < 2`):
`R(2, q, α) = (2^{1 + α(1 - 1/q)} / (2 - α)) ₂F₁(1, α/q; 1 + 1/q; 1/2)`. -/
theorem limitingConstant_two_eq_hypergeometric {q : ℝ} (hq : 1 ≤ q) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    limitingConstant 2 (ENNReal.ofReal q) α = ((2 : ℝ) ^ (1 + α * (1 - 1 / q)) / (2 - α)) *
      ordinaryHypergeometric (1 : ℝ) (α / q) (1 + 1 / q) (1 / 2 : ℝ) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have ha_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  rw [limitingConstant_two_eq_intervalIntegral hq hα₀ hα₂]
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (a := 1) (b := α / q)
    (c := 1 + 1 / q) (x := 1 / 2) zero_lt_one (by linarith) (by norm_num)
  have hsub_u := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ s ^ (1 / q - 1) * (1 - (1 / 2 : ℝ) * (1 - s)) ^ (-(α / q))) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub_u
  have heuler_int : (∫ u in (0 : ℝ)..1,
      u ^ ((1 : ℝ) - 1) * (1 - u) ^ (1 + 1 / q - 1 - 1) * (1 - 1 / 2 * u) ^ (-(α / q))) =
      (2 : ℝ) ^ (α / q) * ∫ s in (0 : ℝ)..1, s ^ (1 / q - 1) * (1 + s) ^ (-(α / q)) := by
    have h1 : (∫ u in (0 : ℝ)..1,
        u ^ ((1 : ℝ) - 1) * (1 - u) ^ (1 + 1 / q - 1 - 1) * (1 - 1 / 2 * u) ^ (-(α / q))) =
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (1 / q - 1) *
          (1 - (1 / 2 : ℝ) * (1 - (1 - u))) ^ (-(α / q)) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [sub_self, Real.rpow_zero, one_mul, (by ring : (1 : ℝ) + 1 / q - 1 - 1 = 1 / q - 1),
          sub_sub_cancel]
    rw [h1, hsub_u, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hs).1
    rw [(by ring : 1 - (1 / 2 : ℝ) * (1 - s) = (1 + s) / 2),
      Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]; ring
  rw [heuler, show Real.Gamma (1 + 1 / q) / (Real.Gamma 1 * Real.Gamma (1 + 1 / q - 1)) = 1 / q by
    rw [(by ring : (1 : ℝ) + 1 / q - 1 = 1 / q), (by ring : (1 : ℝ) + 1 / q = 1 / q + 1),
      Real.Gamma_one, one_mul, Real.Gamma_add_one ha_pos.ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha_pos).ne'], heuler_int]
  have h2α_ne : (2 : ℝ) - α ≠ 0 := (sub_pos.mpr hα₂).ne'
  rw [← show (2 : ℝ) ^ (1 + α * (1 - 1 / q)) * (2 : ℝ) ^ (α / q) = (2 : ℝ) ^ (1 + α) by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring]; field_simp

/-- As `q → ∞`, the two-dimensional `ℓ_q` limiting constant `R(2, q, α)` converges to
`R(2, ∞, α)`. -/
theorem tendsto_limitingConstant_two_atTop {α : ℝ} (hα₀ : 0 ≤ α) (hα₂ : α < 2) :
    Filter.Tendsto (fun q : ℝ ↦ limitingConstant 2 (ENNReal.ofReal q) α)
      Filter.atTop (nhds (limitingConstant 2 ⊤ α)) := by
  let Q : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) 1
  have h0_null : (volume.restrict Q) ({0} : Set (Fin 2 → ℝ)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le Q {0}).trans (measure_singleton 0).le)
  have hnorm_le : ∀ {q : ℝ}, 1 ≤ q → ∀ y : Fin 2 → ℝ,
      ‖y‖ ≤ ‖WithLp.toLp (ENNReal.ofReal q) y‖ := fun {q} hq y ↦ by
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp (ENNReal.ofReal q) y))).mpr
      fun i ↦ PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal q) y) i
  have hmeas : ∀ᶠ q : ℝ in Filter.atTop,
      AEStronglyMeasurable (fun y : Fin 2 → ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α))
        (volume.restrict Q) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    exact ((PiLp.continuous_toLp (ENNReal.ofReal q)
      (fun _ : Fin 2 ↦ ℝ)).norm.measurable.pow_const (-α)).aestronglyMeasurable
  have hbound : ∀ᶠ q : ℝ in Filter.atTop, ∀ᵐ y : Fin 2 → ℝ ∂(volume.restrict Q),
      ‖‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α)‖ ≤ ‖y‖ ^ (-α) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; by_cases hy : y = 0
      exacts [by subst hy; simp, Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy)
        (hnorm_le hq y) (neg_nonpos.mpr hα₀)]
  have hdom : Integrable (fun y : Fin 2 → ℝ ↦ ‖y‖ ^ (-α)) (volume.restrict Q) := by
    obtain ⟨R, hR⟩ := isCompact_Icc.isBounded.subset_ball (0 : Fin 2 → ℝ)
    exact (TauCeti.integrableOn_norm_rpow_ball (E := Fin 2 → ℝ) (mu := volume)
      (by simpa [Module.finrank_fin_fun] using neg_lt_neg hα₂)).mono_set hR
  have hae_lim : ∀ᵐ y : Fin 2 → ℝ ∂(volume.restrict Q),
      Filter.Tendsto (fun q : ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal q) y‖ ^ (-α))
        Filter.atTop (nhds (‖WithLp.toLp ⊤ y‖ ^ (-α))) := by
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with y hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hy0)
    have hnorm_lim : Filter.Tendsto (fun q : ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal q) y‖)
        Filter.atTop (nhds ‖y‖) := by
      have hlo : ∀ᶠ q : ℝ in Filter.atTop, ‖y‖ ≤ ‖WithLp.toLp (ENNReal.ofReal q) y‖ := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq; exact hnorm_le hq y
      have hhi : ∀ᶠ q : ℝ in Filter.atTop,
          ‖WithLp.toLp (ENNReal.ofReal q) y‖ ≤ (2 : ℝ) ^ (1 / q) * ‖y‖ := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
        have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
        have hlip := (PiLp.lipschitzWith_toLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ ℝ)).dist_le_mul
          y 0
        simpa only [WithLp.toLp_zero, dist_zero_right, Fintype.card_fin, NNReal.coe_rpow,
          NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_ofNat, ENNReal.toReal_div,
          ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_lt_one.trans_le hq).le] using hlip
      have h2lim : Filter.Tendsto (fun q : ℝ ↦ (2 : ℝ) ^ (1 / q)) Filter.atTop (nhds 1) := by
        simpa [one_div, Real.rpow_zero, Function.comp_def] using
          (Real.continuousAt_const_rpow zero_lt_two.ne' (b := 0)).tendsto.comp
            tendsto_inv_atTop_zero
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h2lim.mul (tendsto_const_nhds (x := ‖y‖))) hlo hhi
    have htop : ‖WithLp.toLp ⊤ y‖ = ‖y‖ := by
      rw [PiLp.norm_eq_ciSup, Pi.norm_def]
      exact le_antisymm (ciSup_le fun i ↦ norm_le_pi_norm y i)
        ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i ↦ norm_nonneg (y i))).mpr fun i ↦
          le_ciSup (f := fun j : Fin 2 ↦ ‖y j‖) (Finite.bddAbove_range _) i)
    rw [htop]
    exact (Real.continuousAt_rpow_const ‖y‖ (-α) (Or.inl hy_pos.ne')).tendsto.comp hnorm_lim
  rw [limitingConstant_def 2 ⊤ α]
  exact ((tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hdom hae_lim).const_mul
    ((2 : ℝ) ^ α)).congr fun q ↦ (limitingConstant_def 2 (ENNReal.ofReal q) α).symm

/-! ### 2. Gamma-Maximum Moment Representation and Repaired Gamma-Comparison Identity -/

private theorem measurable_iSup_fin (n : ℕ) : Measurable (fun x : Fin n → ℝ ↦ ⨆ i : Fin n, x i) :=
  Measurable.iSup fun i ↦ measurable_pi_apply i

private theorem pi_gammaMeasure_real_Iic (n : ℕ) {q : ℝ} (ha : 0 < 1 / q) (t : ℝ) :
    (Measure.pi fun _ : Fin n ↦ gammaMeasure (1 / q) 1).real
      (Set.univ.pi fun _ : Fin n ↦ Set.Iic t) = (TauCeti.regularizedGamma (1 / q) t) ^ n := by
  let _ : IsProbabilityMeasure (gammaMeasure (1 / q) 1) :=
    isProbabilityMeasure_gammaMeasure ha zero_lt_one
  rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def,
    TauCeti.Probability.measureReal_Iic_gammaMeasure ha zero_lt_one t, one_mul]

private theorem integral_pi_gammaMeasure_sup_rpow {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {α : ℝ} (hα₀ : 0 < α) (hαd : α < (d : ℝ)) :
    (∫ x : Fin d → ℝ, (⨆ i, x i) ^ ((α - (d : ℝ)) / q)
        ∂(Measure.pi fun _ : Fin d ↦ gammaMeasure (1 / q) 1)) =
      (((d : ℝ) - α) / q) * (Real.Gamma (1 / q))⁻¹ ^ d * ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have ha_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _ : IsProbabilityMeasure (gammaMeasure (1 / q) 1) :=
    isProbabilityMeasure_gammaMeasure ha_pos zero_lt_one
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gammaMeasure (1 / q) 1
  have hF : ∀ t > 0,
      Integrable (((fun x : Fin d → ℝ ↦ ⨆ i, x i) ⁻¹' Set.Iic t).indicator fun _ ↦ (1 : ℝ)) μ ∧
        (∫ x, (((fun y : Fin d → ℝ ↦ ⨆ i, y i) ⁻¹' Set.Iic t).indicator fun _ ↦ (1 : ℝ)) x ∂μ) =
          (Real.Gamma (1 / q))⁻¹ ^ d * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d := fun t _ ↦ by
    have hm_le : MeasurableSet ((fun x : Fin d → ℝ ↦ ⨆ i, x i) ⁻¹' Set.Iic t) :=
      measurableSet_le (measurable_iSup_fin d) measurable_const
    refine ⟨(integrable_const (1 : ℝ)).indicator hm_le, ?_⟩
    have hset : (fun x : Fin d → ℝ ↦ ⨆ i, x i) ⁻¹' Set.Iic t = Set.univ.pi fun _ ↦ Set.Iic t := by
      ext x; simp [ciSup_le_iff (Finite.bddAbove_range x), Pi.le_def]
    rw [show (fun _ : Fin d → ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hm_le, hset,
      pi_gammaMeasure_real_Iic d ha_pos t, TauCeti.regularizedGamma_eq_div, div_eq_inv_mul, mul_pow]
  have hm_pos : ∀ᵐ x ∂μ, 0 < ⨆ i, x i := by
    filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure
      (fun _ : Fin d ↦ 1 / q) (fun _ ↦ 1)] with x hx
    exact lt_of_lt_of_le (hx ⟨0, hd⟩) (le_ciSup (Finite.bddAbove_range x) ⟨0, hd⟩)
  have hβ_eq : -(((d : ℝ) - α) / q) = (α - (d : ℝ)) / q := by ring
  have hmain := integral_Ioi_rpow_sub_one_mul (ν := μ) (measurable_iSup_fin d) hm_pos
    measurable_const (fun _ ↦ zero_le_one) hF (div_pos (sub_pos.mpr hαd) hq_pos)
    (((integrableOn_rpow_mul_lowerIncompleteGamma_pow hd hq hα₀ hαd).const_mul
      ((Real.Gamma (1 / q))⁻¹ ^ d)).congr (ae_of_all _ fun t ↦ by dsimp; rw [hβ_eq]; ring))
  simp only [hβ_eq, one_mul, inv_div] at hmain
  have hLHS_pull : ∫ t in Set.Ioi (0 : ℝ), t ^ ((α - (d : ℝ)) / q - 1) *
      ((Real.Gamma (1 / q))⁻¹ ^ d * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d) =
      (Real.Gamma (1 / q))⁻¹ ^ d * ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hLHS_pull] at hmain
  have hq_ne : q ≠ 0 := hq_pos.ne'; have hdα_ne : (d : ℝ) - α ≠ 0 := (sub_pos.mpr hαd).ne'
  exact (eq_inv_mul_iff_mul_eq₀ (div_ne_zero hq_ne hdα_ne)).mpr hmain.symm |>.trans (by field_simp)

/-- **Gamma-maximum moment representation**: for `1 ≤ d`, `1 ≤ q`, `0 < α < d`, and `d`
independent `Gamma(1/q, 1)` random variables `X_i` on `(Ω, P)`,
`R(d, q, α) = (2^α Γ(1/q)^d q^{-(d - 1)}) / (Γ(α/q) (d - α)) * E[(⨆_i X_i)^{(α - d)/q}]`. -/
theorem limitingConstant_eq_gammaMax_moment {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {α : ℝ} (hα₀ : 0 < α) (hαd : α < (d : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin d → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (gammaMeasure (1 / q) 1) P) :
    limitingConstant d (ENNReal.ofReal q) α =
      ((2 : ℝ) ^ α * (Real.Gamma (1 / q)) ^ d * q ^ (-((d : ℝ) - 1)) /
        (Real.Gamma (α / q) * ((d : ℝ) - α))) *
        ∫ ω, (⨆ i : Fin d, X i ω) ^ ((α - (d : ℝ)) / q) ∂P := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have ha_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  have hexp : ∫ ω, (⨆ i : Fin d, X i ω) ^ ((α - (d : ℝ)) / q) ∂P =
      ∫ x : Fin d → ℝ, (⨆ i, x i) ^ ((α - (d : ℝ)) / q)
        ∂(Measure.pi fun _ : Fin d ↦ gammaMeasure (1 / q) 1) :=
    (hX_indep.hasLaw_pi hX_law).integral_comp (f := fun x : Fin d → ℝ ↦
      (⨆ i, x i) ^ ((α - (d : ℝ)) / q))
      (((measurable_iSup_fin d).pow_const _).aestronglyMeasurable)
  rw [hexp, integral_pi_gammaMeasure_sup_rpow hd hq hα₀ hαd,
    limitingConstant_ofReal_eq_incompleteGamma_integral hd hq hα₀ hαd, inv_pow]
  have hG_ne : (Real.Gamma (1 / q)) ^ d ≠ 0 := pow_ne_zero d (Real.Gamma_pos_of_pos ha_pos).ne'
  have hGa_ne : Real.Gamma (α / q) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hα₀ hq_pos)).ne'
  have hdα_ne : (d : ℝ) - α ≠ 0 := (sub_pos.mpr hαd).ne'
  have hq_pow : q ^ (-((d : ℝ) - 1)) / q = q ^ (-(d : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one q, ← Real.rpow_add hq_pos]; congr 1; ring
  calc (2 : ℝ) ^ α * q ^ (-(d : ℝ)) / Real.Gamma (α / q) * ∫ t in Set.Ioi (0 : ℝ),
          t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d
      = ((2 : ℝ) ^ α * (Real.Gamma (1 / q)) ^ d * (q ^ (-((d : ℝ) - 1)) / q) /
          (Real.Gamma (α / q) * ((d : ℝ) - α))) *
            (((d : ℝ) - α) * ((Real.Gamma (1 / q)) ^ d)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
              t ^ ((α - (d : ℝ)) / q - 1) * (TauCeti.lowerIncompleteGamma (1 / q) t) ^ d) := by
          rw [hq_pow]; field_simp
    _ = _ := by field_simp

/-- **Repaired Gamma-comparison identity** on the sharp positive-shape domain `d - 1 < α < d`:
for `1 ≤ d`, `1 ≤ q`, `d - 1 < α < d`, `d` independent `Gamma(1/q, 1)` random variables `X_i`,
and an independent `Gamma((α - (d - 1))/q, 1)` variable `G'` alongside `d - 1` independent
`Gamma(1/q, 1)` variables `G_i`,
`E[(⨆_i X_i)^{(α - d)/q}] = (d Γ((α - (d - 1))/q) / Γ(1/q)) * P'(⨆_i G_i < G')`. -/
theorem gammaMax_moment_eq_prob_gt_max {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {α : ℝ} (hα_lo : (d : ℝ) - 1 < α) (hα_hi : α < (d : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin d → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (gammaMeasure (1 / q) 1) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {G' : Ω' → ℝ} {G : Fin (d - 1) → Ω' → ℝ}
    (hG'_law : HasLaw G' (gammaMeasure ((α - ((d : ℝ) - 1)) / q) 1) P')
    (hG_indep : iIndepFun G P') (hG_law : ∀ i, HasLaw (G i) (gammaMeasure (1 / q) 1) P')
    (hG'_indep : G' ⟂ᵢ[P'] (fun ω' i ↦ G i ω')) :
    (∫ ω, (⨆ i : Fin d, X i ω) ^ ((α - (d : ℝ)) / q) ∂P) =
      ((d : ℝ) * Real.Gamma ((α - ((d : ℝ) - 1)) / q) / Real.Gamma (1 / q)) *
        P'.real {ω' | (⨆ i : Fin (d - 1), G i ω') < G' ω'} := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have ha_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα₀ : 0 < α := by linarith
  let a' : ℝ := (α - ((d : ℝ) - 1)) / q
  have ha'_pos : 0 < a' := div_pos (sub_pos.mpr hα_lo) hq_pos
  let _ : IsProbabilityMeasure (gammaMeasure a' 1) :=
    isProbabilityMeasure_gammaMeasure ha'_pos zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure (1 / q) 1) :=
    isProbabilityMeasure_gammaMeasure ha_pos zero_lt_one
  let _ : IsProbabilityMeasure P' := hG'_law.isProbabilityMeasure
  let ν : Measure (Fin (d - 1) → ℝ) := Measure.pi fun _ : Fin (d - 1) ↦ gammaMeasure (1 / q) 1
  have hexp : ∫ ω, (⨆ i : Fin d, X i ω) ^ ((α - (d : ℝ)) / q) ∂P =
      ∫ x : Fin d → ℝ, (⨆ i, x i) ^ ((α - (d : ℝ)) / q)
        ∂(Measure.pi fun _ : Fin d ↦ gammaMeasure (1 / q) 1) :=
    (hX_indep.hasLaw_pi hX_law).integral_comp (f := fun x : Fin d → ℝ ↦
      (⨆ i, x i) ^ ((α - (d : ℝ)) / q))
      (((measurable_iSup_fin d).pow_const _).aestronglyMeasurable)
  rw [hexp, integral_pi_gammaMeasure_sup_rpow hd hq hα₀ hα_hi,
    integral_Ioi_rpow_mul_lowerIncompleteGamma_pow hd hq hα₀ hα_hi]
  have hPair : HasLaw (fun ω' ↦ (G' ω', fun i ↦ G i ω')) ((gammaMeasure a' 1).prod ν) P' :=
    hG'_indep.hasLaw_prod hG'_law (hG_indep.hasLaw_pi hG_law)
  let E : Set (ℝ × (Fin (d - 1) → ℝ)) := {p | (⨆ i, p.2 i) < p.1}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt ((measurable_iSup_fin (d - 1)).comp measurable_snd) measurable_fst
  have hprob_eq : P'.real {ω' | (⨆ i : Fin (d - 1), G i ω') < G' ω'} =
      ∫ x, ν.real {y : Fin (d - 1) → ℝ | (⨆ i, y i) < x} ∂(gammaMeasure a' 1) := by
    rw [hPair.measureReal_eq hE_meas, ← integral_indicator_one hE_meas,
      show (1 : ℝ × (Fin (d - 1) → ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      integral_prod (E.indicator fun _ ↦ (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hE_meas)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [show (fun y : Fin (d - 1) → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
        ({y : Fin (d - 1) → ℝ | (⨆ i, y i) < x}).indicator 1 by
          ext y; by_cases hy : (⨆ i, y i) < x <;> simp [E, hy],
      integral_indicator_one (measurableSet_lt (measurable_iSup_fin (d - 1)) measurable_const)]
  have hslice_prob : ∀ x > 0, ν.real {y : Fin (d - 1) → ℝ | (⨆ i, y i) < x} =
      (TauCeti.regularizedGamma (1 / q) x) ^ (d - 1) := fun x hx ↦ by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simp [hx]
    · have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
      have hlt_eq : {y : Fin (d - 1) → ℝ | (⨆ i, y i) < x} = Set.univ.pi fun _ ↦ Set.Iio x := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iio]
        exact ⟨fun h i ↦ (le_ciSup (Finite.bddAbove_range y) i).trans_lt h,
          fun h ↦ by obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := y); exact hi ▸ h i⟩
      have hIio : gammaMeasure (1 / q) 1 (Set.Iio x) = gammaMeasure (1 / q) 1 (Set.Iic x) := by
        rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
          (measurableSet_singleton x), measure_singleton, add_zero]
      rw [hlt_eq, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hIio, ENNReal.toReal_pow, ← measureReal_def,
        TauCeti.Probability.measureReal_Iic_gammaMeasure ha_pos zero_lt_one x, one_mul]
  rw [hprob_eq, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha'_pos zero_lt_one]
  simp only [Real.one_rpow, one_mul, smul_eq_mul]
  have hG1_ne : Real.Gamma (1 / q) ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  have hGa'_ne : Real.Gamma a' ≠ 0 := (Real.Gamma_pos_of_pos ha'_pos).ne'
  have hdα_ne : (d : ℝ) - α ≠ 0 := (sub_pos.mpr hα_hi).ne'
  have hG_split : (Real.Gamma (1 / q))⁻¹ ^ d =
      (Real.Gamma (1 / q))⁻¹ * (Real.Gamma (1 / q))⁻¹ ^ (d - 1) := by
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  have hint_eq : (∫ x in Set.Ioi (0 : ℝ), 1 / Real.Gamma a' * x ^ (a' - 1) * Real.exp (-x) *
      ν.real {y : Fin (d - 1) → ℝ | (⨆ i, y i) < x}) =
      ((Real.Gamma a')⁻¹ * (Real.Gamma (1 / q))⁻¹ ^ (d - 1)) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ (a' - 1) * (TauCeti.lowerIncompleteGamma (1 / q) x) ^ (d - 1) * Real.exp (-x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [hslice_prob x hx, TauCeti.regularizedGamma_eq_div, div_pow, inv_pow]; field_simp
  rw [hint_eq, hG_split]; dsimp [a'] at hGa'_ne ⊢; field_simp

/-! ### 3. Counterexamples to Transposed `₂F₁` Series and Unconditional Gamma Comparison -/

/-- The literal power series in the Appendix hypergeometric display (`arXiv:2311.16088`),
where the Gamma parameters `b` and `c` of `₂F₁(a, b; c; z)` are transposed:
`∑' n : ℕ, (Γ(a + n) Γ(c + n) Γ(b)) / (Γ(a) Γ(c) Γ(b + n)) * z^n / n!`. -/
noncomputable def transposedHypergeomSeries (a b c z : ℝ) : ℝ :=
  ∑' n : ℕ, (Real.Gamma (a + n) * Real.Gamma (c + n) * Real.Gamma b) /
    (Real.Gamma a * Real.Gamma c * Real.Gamma (b + n)) * (z ^ n / (n.factorial : ℝ))

theorem transposedHypergeomSeries_def (a b c z : ℝ) :
    transposedHypergeomSeries a b c z = ∑' n : ℕ,
      (Real.Gamma (a + n) * Real.Gamma (c + n) * Real.Gamma b) /
        (Real.Gamma a * Real.Gamma c * Real.Gamma (b + n)) * (z ^ n / (n.factorial : ℝ)) := by rfl

/-- **Counterexample to the transposed hypergeometric series display** at `(d, q, α) = (2, 1, 1)`
(`1 ≤ q`, `0 < α < 2`): `R(2, 1, 1) = 4 log 2`, whereas substituting `transposedHypergeomSeries`
into the `(2, q, α)` prefactor yields `8 ≠ 4 log 2`. -/
theorem transposedHypergeomSeries_counterexample :
    limitingConstant 2 (ENNReal.ofReal 1) 1 = 4 * Real.log 2 ∧
    ((2 : ℝ) ^ (1 + (1 : ℝ) * (1 - 1 / (1 : ℝ))) / (2 - 1)) *
      transposedHypergeomSeries 1 (1 / 1) (1 + 1 / 1) (1 / 2) = 8 ∧
    limitingConstant 2 (ENNReal.ofReal 1) 1 ≠
      ((2 : ℝ) ^ (1 + (1 : ℝ) * (1 - 1 / (1 : ℝ))) / (2 - 1)) *
        transposedHypergeomSeries 1 (1 / 1) (1 + 1 / 1) (1 / 2) := by
  have hR : limitingConstant 2 (ENNReal.ofReal 1) 1 = 4 * Real.log 2 := by
    have hftc : (∫ s in (0 : ℝ)..1, (1 + s)⁻¹) = Real.log (1 + 1) - Real.log (1 + 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s : ℝ ↦ Real.log (1 + s)) (f' := fun s : ℝ ↦ (1 + s)⁻¹) zero_le_one
        (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun s hs ↦ by
          dsimp; linarith [hs.1])
        (fun s hs ↦ (((hasDerivAt_id s).const_add 1).log (by dsimp; linarith [hs.1])).congr_deriv
          (by dsimp; ring))
        ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun s hs ↦ by
          dsimp; linarith [hs.1]).intervalIntegrable_of_Icc zero_le_one)
    rw [limitingConstant_two_eq_intervalIntegral le_rfl zero_lt_one one_lt_two,
      show (∫ s in (0 : ℝ)..1, s ^ ((1 : ℝ) / 1 - 1) * (1 + s) ^ (-((1 : ℝ) / 1))) =
        ∫ s in (0 : ℝ)..1, (1 + s)⁻¹ from intervalIntegral.integral_congr fun s hs ↦ by
          have hs0 : 0 ≤ s := (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hs).1
          rw [div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one], hftc]; norm_num
  have hT : ((2 : ℝ) ^ (1 + (1 : ℝ) * (1 - 1 / (1 : ℝ))) / (2 - 1)) *
      transposedHypergeomSeries 1 (1 / 1) (1 + 1 / 1) (1 / 2) = 8 := by
    rw [(by norm_num : (2 : ℝ) ^ (1 + (1 : ℝ) * (1 - 1 / (1 : ℝ))) / (2 - 1) = 2), div_one,
      (by norm_num : (1 : ℝ) + 1 = 2), transposedHypergeomSeries_def]
    have hterm : (fun n : ℕ ↦ (Real.Gamma (1 + n) * Real.Gamma (2 + n) * Real.Gamma 1) /
        (Real.Gamma 1 * Real.Gamma 2 * Real.Gamma (1 + n)) *
          ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ))) =
        fun n : ℕ ↦ ((n + 1).choose 1 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n
      have hG1 : Real.Gamma (1 + (n : ℝ)) = (n.factorial : ℝ) := by
        rw [add_comm, Real.Gamma_nat_eq_factorial]
      have hG2 : Real.Gamma (2 + (n : ℝ)) = ((n + 1 : ℝ) * (n.factorial : ℝ)) := by
        rw [(by ring : (2 : ℝ) + n = (n + 1) + 1), Real.Gamma_add_one (by positivity),
          add_comm (n : ℝ) 1, hG1]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [hG1, hG2, Real.Gamma_one, Real.Gamma_two, Nat.choose_one_right, Nat.cast_add,
        Nat.cast_one]; field_simp
    rw [hterm, tsum_choose_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    norm_num
  refine ⟨hR, hT, ?_⟩; rw [hR, hT]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp one_ne_zero])
  linarith

/-- **Counterexample to the unconditional Gamma-comparison display** at `(d, q, α) = (2, 1, 1/2)`
(`1 ≤ d`, `1 ≤ q`, `0 < α < d`, with `α ≤ d - 1`): on the canonical product space of two
independent `Gamma(1, 1)` variables, `E[(max(X_0, X_1))^{-3/2}] > 0`, whereas the shape parameter
`(α - (d - 1))/q = -1/2 ≤ 0` admits no random variable with law `gammaMeasure (-1/2) 1` on any
probability space, and `2 Γ(-1/2) / Γ(1) * p_prob ≤ 0` disagrees with the positive moment for
every `p_prob ∈ [0, 1]`. -/
theorem gammaMax_moment_comparison_counterexample :
    let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gammaMeasure (1 / (1 : ℝ)) 1
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    iIndepFun X μ₂ ∧
    (∀ i : Fin 2, HasLaw (X i) (gammaMeasure (1 / (1 : ℝ)) 1) μ₂) ∧
    0 < (∫ x : Fin 2 → ℝ, (⨆ i : Fin 2, X i x) ^ (((1 / 2 : ℝ) - (2 : ℝ)) / (1 : ℝ)) ∂μ₂) ∧
    (∀ (Ω' : Type*) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (G' : Ω' → ℝ),
      ¬ HasLaw G' (gammaMeasure (((1 / 2 : ℝ) - ((2 : ℝ) - 1)) / (1 : ℝ)) 1) P') ∧
    (∀ p_prob : ℝ, 0 ≤ p_prob → p_prob ≤ 1 →
      (∫ x : Fin 2 → ℝ, (⨆ i : Fin 2, X i x) ^ (((1 / 2 : ℝ) - (2 : ℝ)) / (1 : ℝ)) ∂μ₂) ≠
        ((2 : ℝ) * Real.Gamma (((1 / 2 : ℝ) - ((2 : ℝ) - 1)) / (1 : ℝ)) /
          Real.Gamma (1 / (1 : ℝ))) * p_prob) := by
  intro μ₂ X
  let _ : IsProbabilityMeasure (gammaMeasure (1 / (1 : ℝ)) 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have hindep : iIndepFun X μ₂ := iIndepFun_pi (μ := fun _ : Fin 2 ↦ gammaMeasure (1 / (1 : ℝ)) 1)
    (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 2, HasLaw (X i) (gammaMeasure (1 / (1 : ℝ)) 1) μ₂ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ gammaMeasure (1 / (1 : ℝ)) 1) i).hasLaw
  have hmom_pos : 0 < ∫ x : Fin 2 → ℝ,
      (⨆ i : Fin 2, X i x) ^ (((1 / 2 : ℝ) - (2 : ℝ)) / (1 : ℝ)) ∂μ₂ := by
    have hR_pos := limitingConstant_pos (d := 2) (p := ENNReal.ofReal 1) (α := 1 / 2)
      (by decide) (by simp) (by norm_num) (by norm_num)
    rw [limitingConstant_eq_gammaMax_moment (by decide) le_rfl (by norm_num) (by norm_num)
      hindep hlaw] at hR_pos
    exact pos_of_mul_pos_right hR_pos (by
      have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 1)
      have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < (1 / 2) / 1); positivity)
  have hG_neg : Real.Gamma (-1 / 2 : ℝ) < 0 := by
    have hrec := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    rw [(by norm_num : (-1 / 2 : ℝ) + 1 = 1 / 2)] at hrec
    nlinarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hmeas_zero : gammaMeasure (-1 / 2 : ℝ) 1 = 0 := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, show (fun x : ℝ ↦
        ENNReal.ofReal (gammaPDFReal (-1 / 2 : ℝ) 1 x)) = 0 by
      ext x; simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
      rcases le_or_gt 0 x with hx | hx
      · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonneg_of_nonpos (by positivity) hG_neg.le) (Real.rpow_nonneg hx _))
          (Real.exp_pos _).le
      · rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)], withDensity_zero]
  refine ⟨hindep, hlaw, hmom_pos, fun Ω' _ P' _ G' hG' ↦ ?_, fun p_prob hp0 _ ↦ ?_⟩
  · have hprob0 :
        IsProbabilityMeasure (gammaMeasure (((1 / 2 : ℝ) - ((2 : ℝ) - 1)) / (1 : ℝ)) 1) :=
      hG'.isProbabilityMeasure_iff.mp inferInstance
    rw [(by norm_num : ((1 / 2 : ℝ) - ((2 : ℝ) - 1)) / (1 : ℝ) = -1 / 2), hmeas_zero] at hprob0
    exact zero_ne_one (α := ℝ≥0∞) (by simpa using hprob0.measure_univ)
  · rw [(by norm_num : ((1 / 2 : ℝ) - ((2 : ℝ) - 1)) / (1 : ℝ) = -1 / 2), div_one, div_one,
      Real.Gamma_one]
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : (2 : ℝ) * Real.Gamma (-1 / 2) / 1 ≤ 0)
      hp0]

end Papers.arxiv_2311_16088
