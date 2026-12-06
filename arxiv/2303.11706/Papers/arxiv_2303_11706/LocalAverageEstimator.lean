module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11706.GaussianWhiteNoiseTradeoff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Local-Average Estimator Witness for the Pointwise Bias–MAD Lower Bound (`arXiv:2303.11706`)

This module defines the local-average path-increment estimator `localAvgEst` on
`C(unitInterval, ℝ)`, proves its continuity and Borel measurability, derives its exact univariate
Gaussian law under `ProbabilityTheory.gwnLaw (Real.sqrt n)⁻¹ f`, and verifies that at
$\beta = 1, R = 1, C = 1, x_0 = 1/2$ it jointly satisfies all hypotheses of the mean- and
median-centered pointwise bias–MAD lower bounds (`gwn_mad_lower_bound_mean`,
`gwn_mad_lower_bound_median`).

## Main declarations

* `localAvgEst`, `localAvgEst_def`: local-average increment estimator
  `(γ (projIcc (x₀ + h)) - γ (projIcc (x₀ - h))) / (2 * h)` on `C(unitInterval, ℝ)`.
* `continuous_localAvgEst`, `measurable_localAvgEst`: continuity and Borel measurability of
  `localAvgEst x₀ h`.
* `exists_localAvgEst_gwn_mad_lower_bound`: intended-domain joint non-vacuity witness showing that
  `localAvgEst (1 / 2) ((1 / 2) * n ^ (-(1 / 3)))` satisfies uniform integrability, Gaussian
  mean-median coincidence (`HasMedian`), uniform bias `< (1 / n) ^ (1 / 3)`, boundedness of MADs,
  and the `sSup` MAD lower bound over `holderBall 1 1` for all `n ≥ gwnMadThreshold 1 1 1`.

## Source correspondence

* `main_StatsAndProbLetters.tex` (Section 4,
  Theorem 4.1, lines 584–596): concrete rate-optimal estimator witness `localAvgEst`
  and `exists_localAvgEst_gwn_mad_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11706

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.ProbabilityTheory (gwnLaw)
open scoped ENNReal NNReal

/-! ### Joint intended-domain non-vacuity witness on the Gaussian white noise model -/

section NonVacuityWitness

/-- Local-average increment estimator `(γ (projIcc (x₀ + h)) - γ (projIcc (x₀ - h))) / (2 * h)` on
`C(unitInterval, ℝ)`. -/
@[nolint defsWithUnderscore]
def localAvgEst (x₀ h : ℝ) (γ : C(unitInterval, ℝ)) : ℝ :=
  (γ (Set.projIcc (0 : ℝ) 1 zero_le_one (x₀ + h)) -
    γ (Set.projIcc (0 : ℝ) 1 zero_le_one (x₀ - h))) / (2 * h)

/-- Definitional unfolding of `localAvgEst`. -/
theorem localAvgEst_def (x₀ h : ℝ) (γ : C(unitInterval, ℝ)) :
    localAvgEst x₀ h γ =
      (γ (Set.projIcc (0 : ℝ) 1 zero_le_one (x₀ + h)) -
        γ (Set.projIcc (0 : ℝ) 1 zero_le_one (x₀ - h))) / (2 * h) := by rfl

/-- `localAvgEst x₀ h` is continuous on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem continuous_localAvgEst (x₀ h : ℝ) : Continuous (localAvgEst x₀ h) :=
  ((continuous_eval_const _).sub (continuous_eval_const _)).div_const (2 * h)

/-- `localAvgEst x₀ h` is Borel measurable on `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_localAvgEst (x₀ h : ℝ) : Measurable (localAvgEst x₀ h) :=
  (continuous_localAvgEst x₀ h).measurable

private lemma hasLaw_localAvgEst {n : ℕ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) {x₀ h : ℝ} (hh : 0 < h)
    (hlo : 0 ≤ x₀ - h) (hhi : x₀ + h ≤ 1) :
    HasLaw (localAvgEst x₀ h)
      (gaussianReal ((2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), f u)
        (NNReal.mk ((2 * h)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * (2 * h))) (by positivity)))
      (gwnLaw (Real.sqrt n)⁻¹ f) := by
  have hle_lo : x₀ - h ≤ x₀ + h := by linarith
  have hlo_mem : x₀ - h ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo, hle_lo.trans hhi⟩
  have hhi_mem : x₀ + h ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo.trans hle_lo, hhi⟩
  let s : unitInterval := ⟨x₀ - h, hlo_mem⟩
  let t : unitInterval := ⟨x₀ + h, hhi_mem⟩
  have hst : s ≤ t := Subtype.coe_le_coe.mp hle_lo
  have hinc := gwnLaw.hasLaw_sub_eval (σ := (Real.sqrt n)⁻¹) hf_int hst
  have hscaled := gaussianReal_const_mul hinc (2 * h)⁻¹
  have hfn_eq : (fun ω : C(unitInterval, ℝ) ↦ (2 * h)⁻¹ * (ω t - ω s)) = localAvgEst x₀ h := by
    ext ω
    have hs_proj : Set.projIcc (0 : ℝ) 1 zero_le_one (x₀ - h) = s :=
      Set.projIcc_of_mem zero_le_one hlo_mem
    have ht_proj : Set.projIcc (0 : ℝ) 1 zero_le_one (x₀ + h) = t :=
      Set.projIcc_of_mem zero_le_one hhi_mem
    simp only [localAvgEst_def, div_eq_inv_mul, hs_proj, ht_proj]
  rw [hfn_eq] at hscaled
  refine ⟨hscaled.aemeasurable, hscaled.map_eq.trans ?_⟩
  congr 1
  apply NNReal.eq
  have hvar_coe :
      ((⟨((Real.sqrt n)⁻¹) ^ 2 * ((t : ℝ) - (s : ℝ)),
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))⟩ : ℝ≥0) : ℝ) =
        (n : ℝ)⁻¹ * (2 * h) := by
    change ((Real.sqrt n)⁻¹) ^ 2 * ((x₀ + h) - (x₀ - h)) = (n : ℝ)⁻¹ * (2 * h)
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  change (((2 * h)⁻¹) ^ 2) *
      ((⟨((Real.sqrt n)⁻¹) ^ 2 * ((t : ℝ) - (s : ℝ)), _⟩ : ℝ≥0) : ℝ) =
    (2 * h)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * (2 * h))
  rw [hvar_coe]

/-- **Joint intended-domain non-vacuity witness for the pointwise bias–MAD lower bound**:
at `β = 1`, `R = 1`, `C = 1`, and `x₀ = 1 / 2`, for every `n ≥ gwnMadThreshold 1 1 1`, the concrete
local-average path-increment estimator `localAvgEst (1 / 2) (1 / 2 * n ^ (-(1 / 3 : ℝ)))` on
`C(unitInterval, ℝ)` is integrable under `gwnLaw (Real.sqrt n)⁻¹ f` for all `f ∈ holderBall 1 1`,
has mean equal to a median (`HasMedian`), satisfies the uniform bias bound `< (1 / n) ^ (1 / 3)`,
has `BddAbove` MAD over `holderBall 1 1`, and satisfies
`gwnMadConst 1 1 1 * n ^ (-(1 / 3)) ≤ sSup ...`. -/
theorem exists_localAvgEst_gwn_mad_lower_bound :
    let β : ℝ := 1
    let R : ℝ := 1
    let C : ℝ := 1
    let x₀ : ℝ := 1 / 2
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        let estimator : C(unitInterval, ℝ) → ℝ :=
          localAvgEst x₀ ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)))
        (∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f)) ∧
        (∀ f ∈ holderBall β R,
          HasMedian (gwnLaw (Real.sqrt n)⁻¹ f) estimator
            (∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f)) ∧
        (∀ f ∈ holderBall β R,
          |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀| <
            (C / (n : ℝ)) ^ (β / (2 * β + 1))) ∧
        (BddAbove ((fun f ↦ ∫ γ, |estimator γ -
          ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
          holderBall β R)) ∧
        gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) ≤
          sSup ((fun f ↦ ∫ γ, |estimator γ -
            ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
            holderBall β R) := by
  intro β R C x₀
  obtain ⟨hc_pos, hN_pos, hmean⟩ :=
    gwn_mad_lower_bound_mean (β := 1) (R := 1) (C := 1) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2)
  refine ⟨hc_pos, hN_pos, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le hN_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos_nat
  let h : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hh_pos : 0 < h := by
    dsimp [h]
    positivity
  have hpow_le_one : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge_one (by norm_num)
  have hh_le : h ≤ 1 / 2 := by
    dsimp [h]
    linarith
  have hlo : 0 ≤ x₀ - h := by dsimp [x₀]; linarith
  have hhi : x₀ + h ≤ 1 := by dsimp [x₀]; linarith
  have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [x₀]; norm_num, by dsimp [x₀]; norm_num⟩
  let estimator := localAvgEst x₀ h
  let v : ℝ≥0 := NNReal.mk ((2 * h)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * (2 * h))) (by positivity)
  have hlaw : ∀ f ∈ holderBall β R,
      HasLaw estimator
        (gaussianReal ((2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), f u) v)
        (gwnLaw (Real.sqrt n)⁻¹ f) := fun f hf ↦ by
    simpa [estimator, v] using
      hasLaw_localAvgEst (integrableOn_of_mem_holderBall hf) hh_pos hlo hhi
  have hint : ∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f) := by
    intro f hf
    have hid : Integrable (fun x : ℝ ↦ x)
        (gaussianReal ((2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), f u) v) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [← (hlaw f hf).map_eq] at hid
    exact (integrable_map_measure continuous_id.aestronglyMeasurable (hlaw f hf).aemeasurable).mp
      hid
  have hmean_val : ∀ f ∈ holderBall β R,
      ∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f =
        (2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), f u := by
    intro f hf
    let μf : ℝ := (2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), f u
    calc
      ∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f
          = ∫ x : ℝ, x ∂((gwnLaw (Real.sqrt n)⁻¹ f).map estimator) :=
              (integral_map (hlaw f hf).aemeasurable
                continuous_id.aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ∂(gaussianReal μf v) := by rw [(hlaw f hf).map_eq]
      _ = μf := integral_id_gaussianReal
  have hmed : ∀ f ∈ holderBall β R,
      HasMedian (gwnLaw (Real.sqrt n)⁻¹ f) estimator
        (∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f) := by
    intro f hf
    rw [hmean_val f hf]
    exact hasMedian_gaussianReal (hlaw f hf)
  have hbias : ∀ f ∈ holderBall β R,
      |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀| <
        (C / (n : ℝ)) ^ (β / (2 * β + 1)) := by
    intro f hf
    rw [hmean_val f hf]
    have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_mem_holderBall hf
    have hf_ii : IntervalIntegrable f volume (x₀ - h) (x₀ + h) := by
      rw [intervalIntegrable_iff]
      refine hf_int.mono_set (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ?_ ?_))
      · exact ⟨hlo, (by linarith : x₀ - h ≤ x₀ + h).trans hhi⟩
      · exact ⟨hlo.trans (by linarith : x₀ - h ≤ x₀ + h), hhi⟩
    have hc_ii : IntervalIntegrable (fun _ : ℝ ↦ f x₀) volume (x₀ - h) (x₀ + h) :=
      intervalIntegrable_const
    have hconst : (2 * h)⁻¹ * ∫ _ in (x₀ - h)..(x₀ + h), f x₀ = f x₀ := by
      rw [intervalIntegral.integral_const, show x₀ + h - (x₀ - h) = 2 * h by ring, smul_eq_mul,
        inv_mul_cancel_left₀ (by linarith)]
    have hdiff_eq :
        (2 * h)⁻¹ * (∫ u in (x₀ - h)..(x₀ + h), f u) - f x₀ =
          (2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), (f u - f x₀) := by
      conv_lhs => rw [← hconst, ← mul_sub]
      congr 1
      exact (intervalIntegral.integral_sub hf_ii hc_ii).symm
    have hle_ab : x₀ - h ≤ x₀ + h := by linarith
    have habs_int :
        |∫ u in (x₀ - h)..(x₀ + h), (f u - f x₀)| ≤
          ∫ u in (x₀ - h)..(x₀ + h), h := by
      calc
        |∫ u in (x₀ - h)..(x₀ + h), (f u - f x₀)|
            ≤ ∫ u in (x₀ - h)..(x₀ + h), |f u - f x₀| :=
              intervalIntegral.abs_integral_le_integral_abs hle_ab
        _ ≤ ∫ u in (x₀ - h)..(x₀ + h), h := by
              refine intervalIntegral.integral_mono_on hle_ab (hf_ii.sub hc_ii).abs
                intervalIntegrable_const fun u hu ↦ ?_
              have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo.trans hu.1, hu.2.trans hhi⟩
              have hlip := abs_sub_le_of_mem_holderBall_one_one hf hu_mem hx₀_mem
              exact hlip.trans (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have h_const_h : ∫ _ in (x₀ - h)..(x₀ + h), h = (2 * h) * h := by
      rw [intervalIntegral.integral_const, show x₀ + h - (x₀ - h) = 2 * h by ring, smul_eq_mul]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    have hle_h :
        (2 * h)⁻¹ * |∫ u in (x₀ - h)..(x₀ + h), (f u - f x₀)| ≤ h := by
      calc
        (2 * h)⁻¹ * |∫ u in (x₀ - h)..(x₀ + h), (f u - f x₀)|
            ≤ (2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), h :=
              mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr (by linarith))
        _ = (2 * h)⁻¹ * ((2 * h) * h) := by rw [h_const_h]
        _ = h := inv_mul_cancel_left₀ (by linarith) h
    have hexp_eq :
        (C / (n : ℝ)) ^ (β / (2 * β + 1)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp [β, C]
      rw [one_div, Real.inv_rpow hn_pos.le,
        show (1 : ℝ) / (2 * 1 + 1) = 1 / 3 by norm_num, ← Real.rpow_neg hn_pos.le]
    have hh_lt : h < (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp [h]
      have hpos : 0 < (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      linarith
    exact hle_h.trans_lt (hh_lt.trans_eq hexp_eq.symm)
  have hbdd_mad : BddAbove ((fun f ↦ ∫ γ, |estimator γ -
      ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
      holderBall β R) := by
    refine ⟨∫ y : ℝ, |y| ∂(gaussianReal 0 v), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [hmean_val f hf]
    let μf : ℝ := (2 * h)⁻¹ * ∫ u in (x₀ - h)..(x₀ + h), f u
    have hsub_law :
        HasLaw (fun γ ↦ estimator γ - μf) (gaussianReal 0 v) (gwnLaw (Real.sqrt n)⁻¹ f) := by
      have h0 := gaussianReal_sub_const (hlaw f hf) μf
      simpa only [μf, sub_self] using h0
    have heq_abs :
        ∫ γ, |estimator γ - μf| ∂(gwnLaw (Real.sqrt n)⁻¹ f) =
          ∫ y : ℝ, |y| ∂(gaussianReal 0 v) := by
      rw [← hsub_law.map_eq, integral_map hsub_law.aemeasurable continuous_abs.aestronglyMeasurable]
    exact heq_abs.le
  exact ⟨hint, hmed, hbias, hbdd_mad, hmean n hn estimator hint hbias hbdd_mad⟩

end NonVacuityWitness

end Papers.arxiv_2303_11706
