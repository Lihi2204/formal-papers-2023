module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Yaremko, Andrey Yachmenev, "Fractional
   integration and differentiation", arXiv:2309.03207 (v1), https://arxiv.org/abs/2309.03207.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2309_03207.Defs
public import Papers.arxiv_2309_03207.FractionalSeries
public import Papers.arxiv_2309_03207.SeriesIntegration

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Compiled Source Discrepancies and Counterexamples for `arXiv:2309.03207v1`

Formalizes compiling counterexamples and sharp repairs for the statement discrepancies in
`main.tex` (`arXiv:2309.03207v1`), corresponding to `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2309.03207».counterexample_eq_1_1_lower_limit`: Note 1 (`\eqref{1.1}`, lower
  integration limit `α` instead of `0`).
- `Papers.«arxiv-2309.03207».smoothCompactBump`,
  `Papers.«arxiv-2309.03207».counterexample_smooth_bump_eq_1_7`,
  `Papers.«arxiv-2309.03207».counterexample_smooth_bump_eq_1_13`: Note 2 (smoothness `C^∞` and
  pointwise term decay do not imply `\eqref{1.7}` or `\eqref{1.13}`).
- `Papers.«arxiv-2309.03207».counterexample_induction_step_denom_k_add_one`: Auxiliary
  arithmetic check confirming `n!(k + 1) ≠ n!(k + 1)!` (matching the `n!(k + 1)!` denominator
  written in the Section 3 induction step).
- `Papers.«arxiv-2309.03207».counterexample_growthExponentSet_eq_univ`,
  `Papers.«arxiv-2309.03207».counterexample_one_sided_bound_diverges`: Note 3
  (`growthExponentSet` equals `Set.univ` and one-sided `≤` fails to ensure convergence).
- `Papers.«arxiv-2309.03207».counterexample_eq_1_16_exponent_sign`: Note 4 (exponent sign
  `x^{k + α}` vs `x^{k - α}` in `\eqref{1.16}`).
- `Papers.«arxiv-2309.03207».counterexample_eq_1_17_coefficients_and_exponents`: Note 5
  (dropped scalars `a, b` and exponents `x^α, x^β` vs `x^{-α}, x^{-β}` in `\eqref{1.17}`).
- `Papers.«arxiv-2309.03207».counterexample_example5_additive_constant`,
  `Papers.«arxiv-2309.03207».repair_example5_exact_additive_constant`: Note 6 (Example 5
  additive constant `0.170874` vs exact `Real.log 4 - 7 / 6`).

## Source correspondence

* `main.tex` (`arXiv:2309.03207v1`):
  - Line 37 (`\eqref{1.1}`): `counterexample_eq_1_1_lower_limit`.
  - Lines 73 & 148 (`\eqref{1.7}`, `\eqref{1.13}`): `smoothCompactBump`,
    `counterexample_smooth_bump_eq_1_7`, `counterexample_smooth_bump_eq_1_13`.
  - Line 124 (Section 3 induction step): `counterexample_induction_step_denom_k_add_one`.
  - Lines 152–154 (Section 4 growth-exponent criterion):
    `counterexample_growthExponentSet_eq_univ`, `counterexample_one_sided_bound_diverges`.
  - Line 174 (`\eqref{1.16}`): `counterexample_eq_1_16_exponent_sign`.
  - Lines 180–181 (`\eqref{1.17}`): `counterexample_eq_1_17_coefficients_and_exponents`.
  - Line 265 (Example 5): `counterexample_example5_additive_constant`,
    `repair_example5_exact_additive_constant`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2309_03207

/-! ### Erratum 1: Lower Integration Limit in `\eqref{1.1}` (`main.tex` line 37) -/

/-- **Erratum 1 (`main.tex` line 37, `\eqref{1.1}`)**: Writing the lower integration limit of
the Riemann–Liouville fractional integral as `α` instead of `0` (or basepoint `a`) evaluates
`I^{1/2}_{1/2}(1)(1/2) = 0`, contradicting `I^{1/2}_0(1)(1/2) = (1/2)^{1/2} / Γ(3/2) ≠ 0`
and `\eqref{1.11}`. -/
theorem counterexample_eq_1_1_lower_limit :
    riemannLiouvilleIntegral (1 / 2 : ℝ) (1 / 2 : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2 : ℝ) = 0 ∧
      riemannLiouvilleIntegral (1 / 2 : ℝ) 0 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ) ∧
      riemannLiouvilleIntegral (1 / 2 : ℝ) 0 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2 : ℝ) ≠ 0 := by
  have h0 : riemannLiouvilleIntegral (1 / 2 : ℝ) 0 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2 : ℝ) =
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ) := by
    rw [riemannLiouvilleIntegral_const (by norm_num) (by norm_num)]
    norm_num
  have hpos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  exact ⟨riemannLiouvilleIntegral_same _ _ _, h0, by rw [h0]; exact hpos.ne'⟩

/-! ### Erratum 2: Smoothness and Pointwise Term Decay in `\eqref{1.7}` and `\eqref{1.13}` -/

/-- Smooth compactly supported bump function centered at `1 / 2` with inner radius `1 / 4` and
outer radius `3 / 8`, so `support smoothCompactBump = Metric.ball (1 / 2) (3 / 8) ⊆ Ioo (1 / 8)
(7 / 8)`. It is `C^∞` and identically zero near `0` and `1`, while
`smoothCompactBump (1 / 2) = 1`. -/
noncomputable def smoothCompactBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 3 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma smoothCompactBump_rIn : smoothCompactBump.rIn = 1 / 4 := rfl

private lemma smoothCompactBump_rOut : smoothCompactBump.rOut = 3 / 8 := rfl

private lemma smoothCompactBump_center : (⇑smoothCompactBump : ℝ → ℝ) (1 / 2) = 1 :=
  smoothCompactBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self smoothCompactBump.rIn_pos.le)

private lemma smoothCompactBump_eq_zero_of_le_one_eighth {t : ℝ} (ht : t ≤ 1 / 8) :
    (⇑smoothCompactBump : ℝ → ℝ) t = 0 := by
  refine smoothCompactBump.zero_of_le_dist ?_
  rw [smoothCompactBump_rOut, Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

private lemma smoothCompactBump_eq_zero_of_seven_eighths_le {t : ℝ} (ht : 7 / 8 ≤ t) :
    (⇑smoothCompactBump : ℝ → ℝ) t = 0 := by
  refine smoothCompactBump.zero_of_le_dist ?_
  rw [smoothCompactBump_rOut, Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

private lemma smoothCompactBump_eventuallyEq_zero_one :
    (⇑smoothCompactBump : ℝ → ℝ) =ᶠ[𝓝 (1 : ℝ)] 0 := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1)] with t ht
  exact smoothCompactBump_eq_zero_of_seven_eighths_le (mem_Ioi.mp ht).le

private lemma iteratedDeriv_smoothCompactBump_one (n : ℕ) :
    iteratedDeriv n (⇑smoothCompactBump : ℝ → ℝ) 1 = 0 := by
  rw [smoothCompactBump_eventuallyEq_zero_one.iteratedDeriv_eq n, iteratedDeriv_const_zero]

/-- **Erratum 2a (`main.tex` line 73, `\eqref{1.7}`)**: Smoothness (`C^∞`) together with
`f^(n)(x) / n! → 0` does not imply `\eqref{1.7}`: at `x = 1`, `smoothCompactBump` is `C^∞` and
every term `ibpIntTerm smoothCompactBump 1 k` vanishes
(`∑' k, ibpIntTerm smoothCompactBump 1 k = 0`), yet
`0 < ∫ t in (0 : ℝ)..1, smoothCompactBump t`. -/
theorem counterexample_smooth_bump_eq_1_7 :
    ContDiff ℝ ∞ (⇑smoothCompactBump : ℝ → ℝ) ∧
      Tendsto (fun n : ℕ ↦ iteratedDeriv n (⇑smoothCompactBump : ℝ → ℝ) 1 / (n.factorial : ℝ))
        atTop (𝓝 (0 : ℝ)) ∧
      (∑' k : ℕ, ibpIntTerm (⇑smoothCompactBump : ℝ → ℝ) 1 k) = 0 ∧
      (∑' k : ℕ, ibpIntTerm (⇑smoothCompactBump : ℝ → ℝ) 1 k) ≠
        ∫ t in (0 : ℝ)..1, (⇑smoothCompactBump : ℝ → ℝ) t := by
  have hterm0 : ∀ k : ℕ, ibpIntTerm (⇑smoothCompactBump : ℝ → ℝ) 1 k = 0 := fun k ↦ by
    rw [ibpIntTerm_def, iteratedDeriv_smoothCompactBump_one]
    simp
  have hsum0 : (∑' k : ℕ, ibpIntTerm (⇑smoothCompactBump : ℝ → ℝ) 1 k) = 0 := by
    simp only [hterm0, tsum_zero]
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, (⇑smoothCompactBump : ℝ → ℝ) t :=
    intervalIntegral.integral_pos (by norm_num) smoothCompactBump.continuous.continuousOn
      (fun _ _ ↦ smoothCompactBump.nonneg)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by linarith [smoothCompactBump_center]⟩
  refine ⟨smoothCompactBump.contDiff, ?_, hsum0, ?_⟩
  · simp [iteratedDeriv_smoothCompactBump_one]
  · rw [hsum0]
    exact hint_pos.ne

private lemma riemannLiouvilleIntegral_smoothCompactBump_eq_Ioo {y : ℝ}
    (hy : y ∈ Ioo (15 / 16 : ℝ) (17 / 16 : ℝ)) :
    riemannLiouvilleIntegral (1 / 2 : ℝ) 0 (⇑smoothCompactBump : ℝ → ℝ) y =
      (Real.Gamma (1 / 2 : ℝ))⁻¹ *
        ∫ t in Ioo (1 / 8 : ℝ) (7 / 8 : ℝ),
          (y - t) ^ (-(1 / 2 : ℝ)) * (⇑smoothCompactBump : ℝ → ℝ) t := by
  rw [riemannLiouvilleIntegral_def]
  conv_lhs => rw [← integral_indicator measurableSet_Ioo]
  have hind : (Ioo (0 : ℝ) y).indicator
      (fun t ↦ ((y - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) •
        (⇑smoothCompactBump : ℝ → ℝ) t) =
      (Ioo (1 / 8 : ℝ) (7 / 8 : ℝ)).indicator
        (fun t ↦ ((y - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2 : ℝ)) •
          (⇑smoothCompactBump : ℝ → ℝ) t) := by
    ext t
    by_cases ht : t ∈ Ioo (1 / 8 : ℝ) (7 / 8 : ℝ)
    · have ht0 : t ∈ Ioo (0 : ℝ) y := ⟨by linarith [ht.1], by linarith [ht.2, hy.1]⟩
      rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hzero_t : (⇑smoothCompactBump : ℝ → ℝ) t = 0 := by
        rcases le_or_gt t (1 / 8) with hle | hgt
        · exact smoothCompactBump_eq_zero_of_le_one_eighth hle
        · exact smoothCompactBump_eq_zero_of_seven_eighths_le (not_lt.mp fun h ↦ ht ⟨hgt, h⟩)
      by_cases ht0 : t ∈ Ioo (0 : ℝ) y
      · rw [Set.indicator_of_mem ht0]
        simp [hzero_t]
      · rw [Set.indicator_of_notMem ht0]
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_eq_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  ring

private lemma hasDerivAt_riemannLiouvilleIntegral_smoothCompactBump :
    HasDerivAt (riemannLiouvilleIntegral (1 / 2 : ℝ) 0 (⇑smoothCompactBump : ℝ → ℝ))
      ((Real.Gamma (1 / 2 : ℝ))⁻¹ *
        ∫ t in Ioo (1 / 8 : ℝ) (7 / 8 : ℝ),
          (-(1 / 2 : ℝ) * (1 - t) ^ (-(3 / 2 : ℝ))) * (⇑smoothCompactBump : ℝ → ℝ) t) 1 := by
  let μ : Measure ℝ := volume.restrict (Ioo (1 / 8 : ℝ) (7 / 8 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t ↦ (y - t) ^ (-(1 / 2 : ℝ)) * (⇑smoothCompactBump : ℝ → ℝ) t
  let F' : ℝ → ℝ → ℝ := fun y t ↦
    (-(1 / 2 : ℝ) * (y - t) ^ (-(3 / 2 : ℝ))) * (⇑smoothCompactBump : ℝ → ℝ) t
  let C : ℝ := (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (-(3 / 2 : ℝ))
  have hs : Ioo (15 / 16 : ℝ) (17 / 16 : ℝ) ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ y in 𝓝 (1 : ℝ), AEStronglyMeasurable (F y) μ := by
    filter_upwards [hs] with y hy
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_).mul
      smoothCompactBump.continuous.continuousOn
    intro t ht
    refine Or.inl ?_
    change y - t ≠ 0
    linarith [hy.1, ht.2]
  have hF_int : Integrable (F 1) μ := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
    refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_).mul
      smoothCompactBump.continuous.continuousOn
    intro t ht
    refine Or.inl ?_
    change (1 : ℝ) - t ≠ 0
    linarith [ht.2]
  have hF'_meas : AEStronglyMeasurable (F' 1) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) ?_)).mul
      smoothCompactBump.continuous.continuousOn
    intro t ht
    refine Or.inl ?_
    change (1 : ℝ) - t ≠ 0
    linarith [ht.2]
  have h_bound : ∀ᵐ t ∂μ, ∀ y ∈ Ioo (15 / 16 : ℝ) (17 / 16 : ℝ), ‖F' y t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht y hy
    have hyt : 1 / 16 ≤ y - t := by linarith [hy.1, ht.2]
    have hpow : (y - t) ^ (-(3 / 2 : ℝ)) ≤ (1 / 16 : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hyt (by norm_num)
    have hf0 : 0 ≤ (⇑smoothCompactBump : ℝ → ℝ) t := smoothCompactBump.nonneg
    have hf1 : (⇑smoothCompactBump : ℝ → ℝ) t ≤ 1 := smoothCompactBump.le_one
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0),
      neg_neg, abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < y - t) _), abs_of_nonneg hf0]
    calc (1 / 2 : ℝ) * (y - t) ^ (-(3 / 2 : ℝ)) * (⇑smoothCompactBump : ℝ → ℝ) t
        ≤ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
      _ = C := mul_one _
  have h_bound_int : Integrable (fun _ : ℝ ↦ C) μ := by
    have : Fact (volume (Ioo (1 / 8 : ℝ) (7 / 8 : ℝ)) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact integrable_const C
  have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ Ioo (15 / 16 : ℝ) (17 / 16 : ℝ),
      HasDerivAt (F · t) (F' y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht y hy
    have hsub : HasDerivAt (fun z : ℝ ↦ z - t) 1 y := (hasDerivAt_id y).sub_const t
    have hrpow := hsub.rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by linarith [hy.1, ht.2] : y - t ≠ 0))
    convert hrpow.mul_const ((⇑smoothCompactBump : ℝ → ℝ) t) using 1
    dsimp only [F']
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2.const_mul (Real.Gamma (1 / 2 : ℝ))⁻¹
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact riemannLiouvilleIntegral_smoothCompactBump_eq_Ioo hy

/-- **Erratum 2b (`main.tex` line 148, `\eqref{1.13}`)**: Smoothness (`C^∞`) together with
`Ring.choose α n * f^(n)(x) / Γ(n + 1 - α) → 0` does not imply `\eqref{1.13}`: at `α = 1 / 2`
and `x = 1`, `smoothCompactBump` is `C^∞` and
`∑' k, rlDerivSeriesTerm (1 / 2) smoothCompactBump 1 k = 0`, yet
`riemannLiouvilleDeriv (1 / 2) 0 smoothCompactBump 1 ≠ 0`. -/
theorem counterexample_smooth_bump_eq_1_13 :
    ContDiff ℝ ∞ (⇑smoothCompactBump : ℝ → ℝ) ∧
      Tendsto (fun n : ℕ ↦ Ring.choose (1 / 2 : ℝ) n *
        iteratedDeriv n (⇑smoothCompactBump : ℝ → ℝ) 1 /
          Real.Gamma ((n : ℝ) + 1 - 1 / 2)) atTop (𝓝 (0 : ℝ)) ∧
      (∑' k : ℕ, rlDerivSeriesTerm (1 / 2 : ℝ) (⇑smoothCompactBump : ℝ → ℝ) 1 k) = 0 ∧
      riemannLiouvilleDeriv (1 / 2 : ℝ) 0 (⇑smoothCompactBump : ℝ → ℝ) 1 ≠ 0 := by
  have hterm0 : ∀ k : ℕ, rlDerivSeriesTerm (1 / 2 : ℝ) (⇑smoothCompactBump : ℝ → ℝ) 1 k = 0 :=
    fun k ↦ by
      rw [rlDerivSeriesTerm_def, iteratedDeriv_smoothCompactBump_one]
      simp
  have hsum0 :
      (∑' k : ℕ, rlDerivSeriesTerm (1 / 2 : ℝ) (⇑smoothCompactBump : ℝ → ℝ) 1 k) = 0 := by
    simp only [hterm0, tsum_zero]
  have hderiv : riemannLiouvilleDeriv (1 / 2 : ℝ) 0 (⇑smoothCompactBump : ℝ → ℝ) 1 =
      (Real.Gamma (1 / 2 : ℝ))⁻¹ *
        ∫ t in Ioo (1 / 8 : ℝ) (7 / 8 : ℝ),
          (-(1 / 2 : ℝ) * (1 - t) ^ (-(3 / 2 : ℝ))) * (⇑smoothCompactBump : ℝ → ℝ) t := by
    rw [riemannLiouvilleDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact hasDerivAt_riemannLiouvilleIntegral_smoothCompactBump.deriv
  have hint_pos : 0 < ∫ t in (1 / 8 : ℝ)..(7 / 8 : ℝ),
      (1 / 2 : ℝ) * (1 - t) ^ (-(3 / 2 : ℝ)) * (⇑smoothCompactBump : ℝ → ℝ) t := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
    · refine (continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) ?_)).mul
        smoothCompactBump.continuous.continuousOn
      intro t ht
      refine Or.inl ?_
      change (1 : ℝ) - t ≠ 0
      linarith [ht.2]
    · intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hf0 : 0 ≤ (⇑smoothCompactBump : ℝ → ℝ) t := smoothCompactBump.nonneg
      positivity
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [smoothCompactBump_center, mul_one]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hint_neg : ∫ t in Ioo (1 / 8 : ℝ) (7 / 8 : ℝ),
      (-(1 / 2 : ℝ) * (1 - t) ^ (-(3 / 2 : ℝ))) * (⇑smoothCompactBump : ℝ → ℝ) t < 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have heq : (∫ t in (1 / 8 : ℝ)..(7 / 8 : ℝ),
        (-(1 / 2 : ℝ) * (1 - t) ^ (-(3 / 2 : ℝ))) * (⇑smoothCompactBump : ℝ → ℝ) t) =
        -∫ t in (1 / 8 : ℝ)..(7 / 8 : ℝ),
          (1 / 2 : ℝ) * (1 - t) ^ (-(3 / 2 : ℝ)) * (⇑smoothCompactBump : ℝ → ℝ) t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [heq]
    linarith
  have hrl_neg : riemannLiouvilleDeriv (1 / 2 : ℝ) 0 (⇑smoothCompactBump : ℝ → ℝ) 1 < 0 := by
    rw [hderiv]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))) hint_neg
  refine ⟨smoothCompactBump.contDiff, ?_, hsum0, hrl_neg.ne⟩
  simp [iteratedDeriv_smoothCompactBump_one]

/-! ### Arithmetic Check for Section 3 Induction Step Denominator (`main.tex` line 124) -/

/-- Auxiliary arithmetic check for the Section 3 induction step of `\eqref{1.10}`: substituting
`\eqref{1.7}` into `(x^n / n!) * F(x)` requires `(k + 1)!` rather than `k + 1` in the
denominator (matching `n!(k + 1)!` as written in `main.tex` line 124). At `n = 1`, `x = 1`,
`k = 2`, and `f = Real.exp`, these expressions differ by a factor of `2! = 2`. -/
theorem counterexample_induction_step_denom_k_add_one :
    (-1 : ℝ) ^ 2 * (1 : ℝ) ^ (2 + 1 + 1) / ((1 : ℝ) * ((2 : ℝ) + 1)) *
        iteratedDeriv 2 Real.exp 1 ≠
      (-1 : ℝ) ^ 2 * (1 : ℝ) ^ (2 + 1 + 1) / ((1 : ℝ) * (((2 + 1).factorial : ℕ) : ℝ)) *
        iteratedDeriv 2 Real.exp 1 := by
  have hexp : iteratedDeriv 2 Real.exp 1 = Real.exp 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  rw [hexp]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  norm_num [Nat.factorial_succ]

/-! ### Erratum 4: Section 4 Growth-Exponent Criterion (`main.tex` lines 152–154) -/

/-- **Erratum 4a (`main.tex` lines 152–154, Section 4)**: Because `growthExponentSet` quantifies
`∃ h ∈ ℝ` with a one-sided `≤`, for every `α`, `f`, `0 < z`, and `n`, `growthExponentSet α f z n`
equals `Set.univ` (since `0 < z ^ ω`, choosing `h := c / z ^ ω` satisfies `c ≤ h * z ^ ω` for
every `ω : ℝ`). Thus `growthExponentSet α f z n` is never bounded below and has no minimum. -/
theorem counterexample_growthExponentSet_eq_univ
    (α : ℝ) (f : ℝ → ℝ) {z : ℝ} (hz : 0 < z) (n : ℕ) :
    growthExponentSet α f z n = Set.univ ∧ ¬ BddBelow (growthExponentSet α f z n) := by
  have huniv : growthExponentSet α f z n = Set.univ := by
    refine Set.eq_univ_of_forall fun u ↦ ?_
    rw [mem_growthExponentSet_iff]
    have hpow : (z ^ u) ≠ 0 := (Real.rpow_pos_of_pos hz u).ne'
    refine ⟨(Ring.choose α n * iteratedDeriv n f z / Real.Gamma ((n : ℝ) + 1 - α)) / z ^ u, ?_⟩
    rw [div_mul_cancel₀ _ hpow]
  refine ⟨huniv, ?_⟩
  rw [huniv]
  exact not_bddBelow_univ

private lemma iteratedDeriv_inv_four_sub_one :
    ∀ (n : ℕ) {t : ℝ}, (1 / 4 : ℝ) < t →
      iteratedDeriv n (fun s : ℝ ↦ (4 * s - 1)⁻¹) t =
        (-1 : ℝ) ^ n * (n.factorial : ℝ) * 4 ^ n * ((4 * t - 1) ^ (n + 1))⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro t _
    simp
  | succ n ih =>
    intro t ht
    have hev : iteratedDeriv n (fun s : ℝ ↦ (4 * s - 1)⁻¹) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * 4 ^ n * ((4 * s - 1) ^ (n + 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih (mem_Ioi.mp hs)
    have h4t : 4 * t - 1 ≠ 0 := by linarith
    have hpow : HasDerivAt (fun s : ℝ ↦ (4 * s - 1) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (4 * t - 1) ^ n * 4) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s - 1) 4 t := by
        simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (1 : ℝ)
      exact hlin.pow (n + 1)
    have hinv : HasDerivAt (fun s : ℝ ↦ ((4 * s - 1) ^ (n + 1))⁻¹)
        (-(((n + 1 : ℕ) : ℝ) * (4 * t - 1) ^ n * 4) / ((4 * t - 1) ^ (n + 1)) ^ 2) t :=
      hpow.inv (pow_ne_zero (n + 1) h4t)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hinv.const_mul _).deriv]
    have hsimp : -(((n + 1 : ℕ) : ℝ) * (4 * t - 1) ^ n * 4) / ((4 * t - 1) ^ (n + 1)) ^ 2 =
        (-1 : ℝ) * ((n + 1 : ℕ) : ℝ) * 4 * ((4 * t - 1) ^ (n + 2))⁻¹ := by
      have hp : ((4 * t - 1) ^ (n + 1)) ^ 2 = (4 * t - 1) ^ n * (4 * t - 1) ^ (n + 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [hp]
      field_simp [h4t]
    rw [hsimp, pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma ring_choose_neg_one (n : ℕ) : Ring.choose (-1 : ℝ) n = (-1 : ℝ) ^ n := by
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfact
  rw [← fallingFactorial_eq_factorial_mul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    have hfact_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [fallingFactorial_succ, ih hfact_n, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma two_mul_add_one_le_two_pow : ∀ m : ℕ, 3 ≤ m → 2 * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_add_one, pow_succ]
    linarith

/-- **Erratum 4b (`main.tex` lines 152–154, Section 4)**: Even with a fixed constant `h = 0` and
linear exponents `ω_n = n`, a one-sided inequality `≤ h * z ^ ω_n` fails to control negative
terms: for `α = -1`, `z = 1 / 2`, and `f(t) = -(4 * t - 1)⁻¹`, every coefficient satisfies
`Ring.choose (-1) n * iteratedDeriv n f (1 / 2) / Γ(n + 2) ≤ 0 * (1 / 2) ^ (n : ℝ)`, yet
`rlDerivSeriesTerm (-1) f (1 / 2) n = -((2 : ℝ) ^ n / (2 * (n + 1 : ℝ)))` diverges. -/
theorem counterexample_one_sided_bound_diverges :
    let f : ℝ → ℝ := fun t ↦ -(4 * t - 1)⁻¹
    (∀ n : ℕ, Ring.choose (-1 : ℝ) n * iteratedDeriv n f (1 / 2) /
        Real.Gamma ((n : ℝ) + 1 - (-1 : ℝ)) ≤ (0 : ℝ) * (1 / 2 : ℝ) ^ (n : ℝ)) ∧
      ¬ Summable (rlDerivSeriesTerm (-1 : ℝ) f (1 / 2)) := by
  intro f
  have hiter : ∀ n : ℕ, iteratedDeriv n f (1 / 2) =
      -((-1 : ℝ) ^ n * (n.factorial : ℝ) * 4 ^ n) := fun n ↦ by
    have hneg : f = -(fun s : ℝ ↦ (4 * s - 1)⁻¹) := rfl
    rw [hneg, iteratedDeriv_neg, iteratedDeriv_inv_four_sub_one n (by norm_num)]
    norm_num
  have hgamma : ∀ n : ℕ,
      Real.Gamma ((n : ℝ) + 1 - (-1 : ℝ)) = ((n + 1).factorial : ℝ) := fun n ↦ by
    have harg : (n : ℝ) + 1 - (-1 : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [harg, Real.Gamma_nat_eq_factorial]
  have hcoeff : ∀ n : ℕ, Ring.choose (-1 : ℝ) n * iteratedDeriv n f (1 / 2) /
      Real.Gamma ((n : ℝ) + 1 - (-1 : ℝ)) = -(4 ^ n / ((n : ℝ) + 1)) := fun n ↦ by
    rw [ring_choose_neg_one, hiter, hgamma, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc (-1 : ℝ) ^ n * -((-1 : ℝ) ^ n * (n.factorial : ℝ) * 4 ^ n) /
            (((n : ℝ) + 1) * (n.factorial : ℝ))
        = -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (n.factorial : ℝ) * 4 ^ n) /
            (((n : ℝ) + 1) * (n.factorial : ℝ)) := by ring
      _ = -(4 ^ n / ((n : ℝ) + 1)) := by
            rw [hsign, one_mul]
            field_simp [hfact]
  refine ⟨fun n ↦ ?_, fun hsum ↦ ?_⟩
  · rw [hcoeff, zero_mul]
    have hpos : 0 ≤ (4 : ℝ) ^ n / ((n : ℝ) + 1) := by positivity
    linarith
  · have hterm : ∀ n : ℕ, rlDerivSeriesTerm (-1 : ℝ) f (1 / 2) n =
        -((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) := fun n ↦ by
      have hexp : (n : ℝ) - (-1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hrearr : rlDerivSeriesTerm (-1 : ℝ) f (1 / 2) n =
          (Ring.choose (-1 : ℝ) n * iteratedDeriv n f (1 / 2) /
            Real.Gamma ((n : ℝ) + 1 - (-1 : ℝ))) * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [rlDerivSeriesTerm_def, hexp, Real.rpow_natCast]
        have harg : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 - (-1 : ℝ) := by
          push_cast
          ring
        rw [harg]
        ring
      have h4 : (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
        ring
      rw [hrearr, hcoeff]
      calc -(4 ^ n / ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (n + 1)
          = -((4 ^ n * (1 / 2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)) := by ring
        _ = -((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) := by
          rw [h4]
          field_simp
    have hlim := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
    let m : ℕ := max N 3
    have hdist := hN m (le_max_left N 3)
    rw [Real.dist_eq, sub_zero, hterm, abs_neg,
      abs_of_pos (by positivity : 0 < (2 : ℝ) ^ m / (2 * ((m : ℝ) + 1)))] at hdist
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m / (2 * ((m : ℝ) + 1)) :=
      (one_le_div (by positivity)).mpr (two_mul_add_one_le_two_pow m (le_max_right N 3))
    linarith

/-! ### Erratum 5: Exponent Sign in `\eqref{1.16}` (`main.tex` line 174) -/

/-- **Erratum 5 (`main.tex` line 174, `\eqref{1.16}`)**: Lines 3–4 of `\eqref{1.16}` replace
`x^{k-\alpha}` from lines 1–2 with `x^{k+\alpha}`. At `α = 1 / 2`, `x = 2`, `k = 0`, and
`f = g = fun _ ↦ 1`, the true `k = 0` term equals `2 ^ (-(1 / 2 : ℝ)) / Γ(1 / 2)`, whereas
the displayed formula with `x^{k+\alpha}` gives `2 ^ (1 / 2 : ℝ) / Γ(1 / 2)`. -/
theorem counterexample_eq_1_16_exponent_sign :
    rlDerivSeriesTerm (1 / 2 : ℝ) ((fun _ : ℝ ↦ (1 : ℝ)) * (fun _ : ℝ ↦ (1 : ℝ))) 2 0 =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ) ∧
      rlDerivSeriesTerm (1 / 2 : ℝ) ((fun _ : ℝ ↦ (1 : ℝ)) * (fun _ : ℝ ↦ (1 : ℝ))) 2 0 ≠
        fallingFactorial (1 / 2 : ℝ) 0 * (2 : ℝ) ^ ((0 : ℝ) + (1 / 2 : ℝ)) /
          Real.Gamma (1 / 2 : ℝ) := by
  have hval : rlDerivSeriesTerm (1 / 2 : ℝ)
      ((fun _ : ℝ ↦ (1 : ℝ)) * (fun _ : ℝ ↦ (1 : ℝ))) 2 0 =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ) := by
    rw [rlDerivSeriesTerm_def]
    simp only [Nat.cast_zero, zero_sub, Ring.choose_zero_right, one_mul, iteratedDeriv_zero,
      Pi.mul_apply, mul_one]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  refine ⟨hval, ?_⟩
  rw [hval, fallingFactorial_zero, one_mul, zero_add]
  intro heq
  have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) :=
    div_left_inj₀ hG |>.mp heq
  have hexp := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow
  linarith

/-! ### Erratum 6: Dropped Scalars and Exponent Signs in `\eqref{1.17}` (`main.tex` lines 180–181)
-/

/-- **Erratum 6 (`main.tex` lines 180–181, `\eqref{1.17}`)**: Line 2 of `\eqref{1.17}` drops the
scalar multipliers `a, b` from `a {}_0 D_x^\alpha f(x) + b {}_0 D_x^\beta f(x)`, and line 3 writes
`x^\alpha` and `x^\beta` in place of `x^{-\alpha}` and `x^{-\beta}`. At `a = 2`, `b = 3`,
`α = 1 / 2`, `β = 1 / 3`, `x = 2`, `k = 0`, and `f = fun _ ↦ 1`, the true left-hand `k = 0`
term differs from the displayed right-hand `k = 0` term. -/
theorem counterexample_eq_1_17_coefficients_and_exponents :
    let f : ℝ → ℝ := fun _ ↦ 1
    (2 : ℝ) * rlDerivSeriesTerm (1 / 2 : ℝ) f 2 0 +
        (3 : ℝ) * rlDerivSeriesTerm (1 / 3 : ℝ) f 2 0 ≠
      ((2 : ℝ) ^ (0 : ℕ) / ((0 : ℕ).factorial : ℝ)) *
        (fallingFactorial (1 / 2 : ℝ) 0 * (2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) +
          fallingFactorial (1 / 3 : ℝ) 0 * (2 : ℝ) ^ (1 / 3 : ℝ) /
            Real.Gamma (2 / 3 : ℝ)) *
        f 2 := by
  intro f
  have h12 : rlDerivSeriesTerm (1 / 2 : ℝ) f 2 0 =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ) := by
    rw [rlDerivSeriesTerm_def]
    simp only [f, Nat.cast_zero, zero_sub, Ring.choose_zero_right, one_mul, iteratedDeriv_zero,
      mul_one]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have h13 : rlDerivSeriesTerm (1 / 3 : ℝ) f 2 0 =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) / Real.Gamma (2 / 3 : ℝ) := by
    rw [rlDerivSeriesTerm_def]
    simp only [f, Nat.cast_zero, zero_sub, Ring.choose_zero_right, one_mul, iteratedDeriv_zero,
      mul_one]
    rw [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
  rw [h12, h13, fallingFactorial_zero, fallingFactorial_zero]
  simp only [f, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  have hcancel : (2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2 : ℝ)) =
      (2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) := by
    have hp : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-(1 / 2 : ℝ))).symm
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    rw [← mul_div_assoc, hp]
  intro heq
  rw [hcancel] at heq
  have hG : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hdiv : 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) / Real.Gamma (2 / 3 : ℝ) =
      (2 : ℝ) ^ (1 / 3 : ℝ) / Real.Gamma (2 / 3 : ℝ) := by
    rw [mul_div_assoc]
    exact add_left_cancel heq
  have hpow : 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) :=
    div_left_inj₀ hG |>.mp hdiv
  have hcube := congrArg (fun u : ℝ ↦ u ^ (3 : ℕ)) hpow
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))),
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hcube
  norm_num at hcube

/-! ### Erratum 7: Particular-Solution Additive Constant in Example 5 (`main.tex` line 265) -/

private lemma fractDiffTrunc_two_half_add_log {c x : ℝ} (hx : 0 < x) :
    fractDiffTrunc 2 (1 / 2 : ℝ) (fun t : ℝ ↦ c + Real.log t) x +
        x ^ (1 / 2 : ℝ) * deriv (fun t : ℝ ↦ c + Real.log t) x =
      (c + 7 / 6 + Real.log x) / Real.sqrt (Real.pi * x) + 1 / Real.sqrt x := by
  let u : ℝ → ℝ := fun t ↦ c + Real.log t
  have hderiv_ev : deriv u =ᶠ[𝓝 x] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hd : HasDerivAt u (0 + t⁻¹) t :=
      (hasDerivAt_const t c).add (Real.hasDerivAt_log (mem_Ioi.mp ht).ne')
    simpa only [zero_add] using hd.deriv
  have hd0 : deriv u x = x⁻¹ := hderiv_ev.self_of_nhds
  have hd1 : iteratedDeriv 1 u x = x⁻¹ := by
    rw [iteratedDeriv_one]
    exact hd0
  have hd2 : iteratedDeriv 2 u x = -(x ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq]
    exact (hasDerivAt_inv hx.ne').deriv
  have hG12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG32 : Real.Gamma ((1 : ℝ) - 1 / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (1 : ℝ) - 1 / 2 + 1 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
  have hG52 : Real.Gamma ((2 : ℝ) - 1 / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) - 1 / 2 + 1 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
    ring
  have hc1 : Ring.choose (1 / 2 : ℝ) 1 = 1 / 2 := Ring.choose_one_right (1 / 2 : ℝ)
  have hc2 : Ring.choose (1 / 2 : ℝ) 2 = -1 / 8 := by
    have hff := fallingFactorial_eq_factorial_mul_choose (1 / 2 : ℝ) 2
    rw [fallingFactorial_succ, fallingFactorial_succ, fallingFactorial_zero] at hff
    norm_num [Nat.factorial_succ] at hff
    linarith
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx_sqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsqrt_mul : Real.sqrt (Real.pi * x) = Real.sqrt Real.pi * Real.sqrt x :=
    Real.sqrt_mul Real.pi_pos.le x
  have hpow_neg : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]
  have hpow_half : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have hpow_three_half : x ^ (3 / 2 : ℝ) = x ^ 2 * (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    norm_num
  change fractDiffTrunc 2 (1 / 2 : ℝ) u x + x ^ (1 / 2 : ℝ) * deriv u x = _
  rw [fractDiffTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [rlDerivSeriesTerm_def, rlDerivSeriesTerm_def, rlDerivSeriesTerm_def]
  simp only [Nat.cast_zero, zero_sub, Ring.choose_zero_right, one_mul,
    iteratedDeriv_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hG12, hG32, hG52, hc1, hc2, hd0, hd1, hd2,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    hpow_neg, hpow_half, hpow_three_half, hsqrt_mul]
  dsimp only [u]
  field_simp [hpi, hx_sqrt, hx.ne']
  rw [Real.sq_sqrt hx.le]
  ring

/-- **Erratum 7a (`main.tex` line 265, Example 5)**: For `u_paper(x) = 0.170874 + Real.log x`,
the truncated fractional differential equation `fractDiffTrunc 2 (1 / 2) u x + x^(1/2) u'(x) =
Real.log (4 * x) / Real.sqrt (Real.pi * x) + 1 / Real.sqrt x` fails at `x = 1` because
`0.170874 ≠ Real.log 4 - 7 / 6`. -/
theorem counterexample_example5_additive_constant :
    let uPaper : ℝ → ℝ := fun x ↦ (0.170874 : ℝ) + Real.log x
    fractDiffTrunc 2 (1 / 2 : ℝ) uPaper 1 + (1 : ℝ) ^ (1 / 2 : ℝ) * deriv uPaper 1 ≠
      Real.log (4 * 1) / Real.sqrt (Real.pi * 1) + 1 / Real.sqrt 1 := by
  intro uPaper
  rw [fractDiffTrunc_two_half_add_log zero_lt_one]
  simp only [Real.log_one, add_zero, mul_one, one_div]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_gt_d9
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  intro heq
  have hnum : (0.170874 : ℝ) + 7 / 6 = Real.log 4 :=
    div_left_inj₀ hpi.ne' |>.mp (by linarith)
  linarith

/-- **Erratum 7b (sharp repair of `main.tex` line 265, Example 5)**: Replacing `0.170874` by the
exact constant `Real.log 4 - 7 / 6` solves the truncated differential equation
`fractDiffTrunc 2 (1 / 2) u x + x^(1/2) u'(x) = Real.log (4 * x) / Real.sqrt (Real.pi * x) +
1 / Real.sqrt x` identically for all `0 < x`. -/
theorem repair_example5_exact_additive_constant {x : ℝ} (hx : 0 < x) :
    let uExact : ℝ → ℝ := fun t ↦ (Real.log 4 - 7 / 6) + Real.log t
    fractDiffTrunc 2 (1 / 2 : ℝ) uExact x + x ^ (1 / 2 : ℝ) * deriv uExact x =
      Real.log (4 * x) / Real.sqrt (Real.pi * x) + 1 / Real.sqrt x := by
  intro uExact
  rw [fractDiffTrunc_two_half_add_log hx]
  have hlog : Real.log 4 + Real.log x = Real.log (4 * x) :=
    (Real.log_mul (by norm_num) hx.ne').symm
  have hnum : Real.log 4 - 7 / 6 + 7 / 6 + Real.log x = Real.log (4 * x) := by
    linarith [hlog]
  rw [hnum]

end Papers.arxiv_2309_03207
