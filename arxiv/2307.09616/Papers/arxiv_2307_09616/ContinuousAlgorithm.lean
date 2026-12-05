module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengminjie Chen, Donglei Du, Wenguo Yang,
   Dachuan Xu, Suixiang Gao, "Continuous Non-monotone DR-submodular Maximization with
   Down-closed Convex Constraint", arXiv:2307.09616 (v1), https://arxiv.org/abs/2307.09616.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09616.LyapunovContinuous
public import PaperLib.Optimization.Combinatorial.DRSubmodular
public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Optimality and Continuous-Time Algorithm 1 Guarantee

Subsection 4.2 variational analysis (Eqs. (29)--(34)), Eq. (29) zero-denominator domain
singularity analysis at the threshold control, piecewise-differentiable continuous Algorithm 1
(`0.385` approximation ratio), and a joint intended-domain non-vacuity witness for
`arXiv:2307.09616v1`, proved under standard Lean axioms.

## Main declarations

- **Variational problem and threshold optimality**: `variation_constraint_holds`,
  `variation_simplified_le_aidedApproxRatio`, `variation_simplified_thresholdPiA_eq`,
  `variation_full_le_simplified`, `variation_eq25_of_piAc_eq_one`,
  `counterexample_eq25_thresholdPiA_div_zero`.
- **Continuous Algorithm 1 guarantees**: `continuous_alg1_expected_approx`,
  `continuous_alg1_expected_approx_0385`, `continuous_alg1_expected_approx_gt_0385`.
- **Joint intended-domain non-vacuity witness**: `exists_continuous_alg1_0385_witness`.

## Source correspondence

- `sample.tex`, Subsection 4.2, Eqs. (29)--(33) (`\label{variation problem}`, `\label{pi2}`,
  `\label{pi1}`, lines 697--740): `variation_constraint_holds`,
  `variation_simplified_le_aidedApproxRatio`, `variation_simplified_thresholdPiA_eq`,
  `variation_full_le_simplified`, `variation_eq25_of_piAc_eq_one`,
  `counterexample_eq25_thresholdPiA_div_zero`.
- `sample.tex`, Algorithm `\label{algorithm 1}` and Eq. (34) (lines 613--631, 756--762):
  `continuous_alg1_expected_approx`, `continuous_alg1_expected_approx_0385`,
  `continuous_alg1_expected_approx_gt_0385`, `exists_continuous_alg1_0385_witness`.

## Formalization notes

In `sample.tex`, Eqs. (27)--(29) (lines 672, 690, 699, and 701) divide `(1 - π_A(t))` by
`‖π(t)‖_{-∞} = min (π_A(t)) (π_{Aᶜ}(t))`. At the threshold control `π_A = thresholdPiA θ`
(`0 < θ ≤ 1`) and `π_{Aᶜ} = 1`, `‖π(t)‖_{-∞} = 0` on the positive-length interval `[0, θ]` while
`1 - π_A(t) = 1 ≠ 0` (and `(1 - π_A(t)) g_A(t) = exp t ≠ 0`), giving a genuine `1 / 0` domain
singularity whose positive regularizations diverge to `+∞`
(`counterexample_eq25_thresholdPiA_div_zero`). When `0 < π_A ≤ 1` and `0 < π_{Aᶜ} ≤ 1`, the
Eq. (29) objective and integral constraint are well-defined and hold with explicit
`min (π_A) (π_{Aᶜ})` (`variation_full_le_simplified`, `variation_eq25_of_piAc_eq_one`), while
after reducing to `π_{Aᶜ} = 1` the simplified formulation Eq. (32) avoids division by
`‖π(t)‖_{-∞}` directly (`variation_constraint_holds`).
-/

public section

namespace Papers.arxiv_2307_09616

open scoped BigOperators Topology

/-! ### Variational optimality and Eq. (29) zero-denominator analysis -/

private noncomputable def clamp01 (π : ℝ → ℝ) (s : ℝ) : ℝ := π (max 0 (min 1 s))

private lemma continuous_clamp01 {π : ℝ → ℝ} (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) :
    Continuous (clamp01 π) := hπ.comp_continuous (continuous_const.max
  (continuous_const.min continuous_id)) fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq {π : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clamp01 π s = π s := by simp only [clamp01, min_eq_right hs.2, max_eq_right hs.1]

private lemma integral_clamp01_eq {π : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, clamp01 π s) = ∫ s in (0 : ℝ)..t, π s :=
  intervalIntegral.integral_congr fun _ hs ↦
    clamp01_eq (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht hs)

private lemma continuous_exp_sub_clampIntegral {π : ℝ → ℝ}
    (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) :
    Continuous fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, clamp01 π s) :=
  (continuous_id.sub (continuous_iff_continuousAt.mpr fun t ↦
    ((continuous_clamp01 hπ).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)).rexp

private lemma intervalIntegrable_exp_sub_integral {π : ℝ → ℝ}
    (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, π s)) MeasureTheory.volume 0 1 :=
  ((continuous_exp_sub_clampIntegral hπ).continuousOn.congr fun _ ht ↦
    by rw [integral_clamp01_eq ht]).intervalIntegrable_of_Icc zero_le_one

private lemma hasDerivAt_exp_sub_clampIntegral {π : ℝ → ℝ}
    (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (s - ∫ u in (0 : ℝ)..s, clamp01 π u))
      ((1 - clamp01 π t) * Real.exp (t - ∫ u in (0 : ℝ)..t, clamp01 π u)) t := by
  simpa [mul_comm] using
    ((hasDerivAt_id t).sub ((continuous_clamp01 hπ).integral_hasStrictDerivAt 0 t).hasDerivAt).exp

private lemma integral_one_sub_mul_exp_eq {π : ℝ → ℝ} (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..1, (1 - π t) * Real.exp (t - ∫ s in (0 : ℝ)..t, π s) =
      Real.exp (1 - ∫ s in (0 : ℝ)..1, π s) - 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_exp_sub_clampIntegral hπ).continuousOn
    (fun t _ ↦ hasDerivAt_exp_sub_clampIntegral hπ t) (((continuous_const.sub
      (continuous_clamp01 hπ)).mul (continuous_exp_sub_clampIntegral hπ)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_congr (g := fun t ↦ (1 - clamp01 π t) *
    Real.exp (t - ∫ u in (0 : ℝ)..t, clamp01 π u)) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; simp only [clamp01_eq ht, integral_clamp01_eq ht],
    hftc]; simp [integral_clamp01_eq (Set.right_mem_Icc.mpr zero_le_one)]

private lemma integral_one_sub_mul_one_sub_mul_exp_eq {π : ℝ → ℝ}
    (hπ : ContinuousOn π (Set.Icc (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..1, (1 - t) * ((1 - π t) * Real.exp (t - ∫ s in (0 : ℝ)..t, π s)) =
      ∫ t in (0 : ℝ)..1, (Real.exp (t - ∫ s in (0 : ℝ)..t, π s) - 1) := by
  let gExt : ℝ → ℝ := fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, clamp01 π s)
  have hgExt_c := continuous_exp_sub_clampIntegral hπ
  have hint_w : IntervalIntegrable (fun t ↦ (-1) * (gExt t - 1)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hgExt_c.sub continuous_const)).intervalIntegrable 0 1
  have hint_r : IntervalIntegrable (fun t ↦ (1 - t) * ((1 - clamp01 π t) * gExt t))
      MeasureTheory.volume 0 1 := ((continuous_const.sub continuous_id).mul
    ((continuous_const.sub (continuous_clamp01 hπ)).mul hgExt_c)).intervalIntegrable 0 1
  have hftc0 : (∫ t in (0 : ℝ)..1, (-1) * (gExt t - 1) +
      (1 - t) * ((1 - clamp01 π t) * gExt t)) = 0 := by
    simpa [gExt] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuous_const.sub continuous_id).mul (hgExt_c.sub continuous_const)).continuousOn
      (fun t _ ↦ ((hasDerivAt_id t).const_sub 1).mul
        ((hasDerivAt_exp_sub_clampIntegral hπ t).sub_const 1)) (hint_w.add hint_r)
  rw [intervalIntegral.integral_add hint_w hint_r, intervalIntegral.integral_const_mul] at hftc0
  have hcongr1 : ∫ t in (0 : ℝ)..1, (1 - t) * ((1 - π t) * Real.exp (t - ∫ s in (0 : ℝ)..t, π s))
      = ∫ t in (0 : ℝ)..1, (1 - t) * ((1 - clamp01 π t) * gExt t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [gExt, clamp01_eq ht, integral_clamp01_eq ht]
  have hcongr2 : ∫ t in (0 : ℝ)..1, (gExt t - 1) =
      ∫ t in (0 : ℝ)..1, (Real.exp (t - ∫ s in (0 : ℝ)..t, π s) - 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; simp only [gExt, integral_clamp01_eq ht]
  rw [hcongr1, ← hcongr2]; linarith

private lemma integral_le_sub_of_le_one {π : ℝ → ℝ} (hπ_cont : ContinuousOn π (Set.Icc (0 : ℝ) 1))
    (hπ_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, π s ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : ∫ s in a..b, π s ≤ b - a :=
  (intervalIntegral.integral_mono_on hab ((hπ_cont.mono (Set.Icc_subset_Icc ha
    hb)).intervalIntegrable_of_Icc hab) intervalIntegrable_const fun s hs ↦
      hπ_le s (Set.Icc_subset_Icc ha hb hs)).trans_eq (by simp)

/-- Automatic verification of the reduced variational integral constraint in Eq. (32) (line 725):
for any continuous `piA : ℝ → ℝ` with `piA s ∈ [0, 1]` on `[0, 1]`, setting
`θA t = 1 - exp (- ∫_0^t piA)`, we have
`∫_0^1 (1 - exp (-t) - θA t) / (1 - θA t) dt ≤ ∫_0^1 (1 - piA t) dt`. -/
theorem variation_constraint_holds {piA : ℝ → ℝ}
    (hpiA_cont : ContinuousOn piA (Set.Icc (0 : ℝ) 1))
    (hpiA_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, piA s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t) - (1 - Real.exp (- ∫ s in (0 : ℝ)..t, piA s))) /
        Real.exp (- ∫ s in (0 : ℝ)..t, piA s)) ≤ ∫ t in (0 : ℝ)..1, (1 - piA t) := by
  let gA : ℝ → ℝ := fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, piA s)
  have hcongr : (fun t ↦ (1 - Real.exp (-t) - (1 - Real.exp (- ∫ s in (0 : ℝ)..t, piA s))) /
        Real.exp (- ∫ s in (0 : ℝ)..t, piA s)) = fun t ↦ 1 - (gA t)⁻¹ := funext fun t ↦ by
    simp only [gA, Real.exp_neg, Real.exp_sub]
    field_simp [(Real.exp_pos t).ne', (Real.exp_pos (∫ s in (0 : ℝ)..t, piA s)).ne']; ring
  have hgA_c : ContinuousOn gA (Set.Icc (0 : ℝ) 1) := (continuous_exp_sub_clampIntegral
    hpiA_cont).continuousOn.congr fun _ ht ↦ by simp only [gA, integral_clamp01_eq ht]
  have hlhs_le : (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t) -
        (1 - Real.exp (- ∫ s in (0 : ℝ)..t, piA s))) / Real.exp (- ∫ s in (0 : ℝ)..t, piA s)) ≤
      ∫ t in (0 : ℝ)..1, (gA t - 1) := by
    rw [hcongr]; refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_const.sub (hgA_c.inv₀ fun _ _ ↦
        (Real.exp_pos _).ne')).intervalIntegrable_of_Icc zero_le_one)
      ((intervalIntegrable_exp_sub_integral hpiA_cont).sub intervalIntegrable_const)
      fun t ht ↦ ?_
    have hI_le : ∫ s in (0 : ℝ)..t, piA s ≤ t := by
      simpa only [sub_zero] using
        integral_le_sub_of_le_one hpiA_cont (fun s hs ↦ (hpiA_mem s hs).2) le_rfl ht.1 ht.2
    have hge1 : 1 ≤ gA t := Real.one_le_exp (sub_nonneg.mpr hI_le)
    have hpos : 0 < gA t := Real.exp_pos _; refine le_of_mul_le_mul_right ?_ hpos
    rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]; nlinarith [sq_nonneg (gA t - 1)]
  refine hlhs_le.trans ?_; rw [← integral_one_sub_mul_one_sub_mul_exp_eq hpiA_cont]
  refine intervalIntegral.integral_mono_on zero_le_one (((continuousOn_const.sub
      continuousOn_id).mul ((continuousOn_const.sub hpiA_cont).mul
      hgA_c)).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_const.sub hpiA_cont).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  have hI_ge : 0 ≤ ∫ s in (0 : ℝ)..t, piA s := intervalIntegral.integral_nonneg ht.1
    fun s hs ↦ (hpiA_mem s (Set.Icc_subset_Icc_right ht.2 hs)).1
  have hprod_le : (1 - t) * gA t ≤ 1 := by
    by_cases ht1 : t < 1
    · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc (1 - t) * gA t ≤ (1 - t) * Real.exp t :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h1t
        _ ≤ (1 - t) * (1 / (1 - t)) :=
            mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval ht.1 ht1) h1t
        _ = 1 := mul_one_div_cancel (sub_pos.mpr ht1).ne'
    · rw [le_antisymm ht.2 (not_lt.mp ht1)]; norm_num
  nlinarith [sub_nonneg.mpr (hpiA_mem t ht).2]

private lemma integral_min_exp_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ q in (0 : ℝ)..1, min (Real.exp q) (Real.exp θ) = (2 - θ) * Real.exp θ - 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((Real.continuous_exp.min continuous_const).intervalIntegrable 0 θ)
    ((Real.continuous_exp.min continuous_const).intervalIntegrable θ 1),
    intervalIntegral.integral_congr (f := fun q ↦ min (Real.exp q) (Real.exp θ)) (g := Real.exp)
      fun q hq ↦ by rw [Set.uIcc_of_le hθ.1] at hq; exact min_eq_left (Real.exp_le_exp.mpr hq.2),
    intervalIntegral.integral_congr (f := fun q ↦ min (Real.exp q) (Real.exp θ))
      (g := fun _ ↦ Real.exp θ) fun q hq ↦ by
        rw [Set.uIcc_of_le hθ.2] at hq; exact min_eq_right (Real.exp_le_exp.mpr hq.1)]
  simp [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 Real.continuous_exp.continuousOn
    (fun q _ ↦ Real.hasDerivAt_exp q) (Real.continuous_exp.intervalIntegrable 0 θ)]; ring

/-- Variational optimality of the threshold control `thresholdPiA θ` for the simplified
variational problem Eq. (32): for any continuous `piA` with `piA s ∈ [0, 1]` on `[0, 1]`, setting
`gA t = exp (t - ∫_0^t piA)` and `θ = 1 - ∫_0^1 piA`, we have `θ ∈ [0, 1]`,
`gA t ≤ min (exp t) (exp θ)` for all `t ∈ [0, 1]`, and the simplified objective is bounded
above by `aidedApproxRatio θ`. -/
theorem variation_simplified_le_aidedApproxRatio {piA : ℝ → ℝ}
    (hpiA_cont : ContinuousOn piA (Set.Icc (0 : ℝ) 1))
    (hpiA_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, piA s ∈ Set.Icc (0 : ℝ) 1) :
    let gA : ℝ → ℝ := fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, piA s)
    let θ : ℝ := 1 - ∫ s in (0 : ℝ)..1, piA s
    θ ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, gA t ≤ min (Real.exp t) (Real.exp θ)) ∧
      (∫ q in (0 : ℝ)..1, gA q) / (Real.exp 1 + gA 1 - 1 + ∫ q in (0 : ℝ)..1, (gA q - 1)) ≤
        aidedApproxRatio θ := by
  intro gA θ
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    have hle : (∫ s in (0 : ℝ)..1, piA s) ≤ 1 := by
      simpa only [sub_zero] using integral_le_sub_of_le_one hpiA_cont
        (fun s hs ↦ (hpiA_mem s hs).2) le_rfl zero_le_one le_rfl
    have hge : 0 ≤ ∫ s in (0 : ℝ)..1, piA s :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ (hpiA_mem s hs).1
    exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have hgA_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, gA t ≤ min (Real.exp t) (Real.exp θ) := fun t ht ↦ by
    have hI0 : 0 ≤ ∫ s in (0 : ℝ)..t, piA s := intervalIntegral.integral_nonneg ht.1
      fun s hs ↦ (hpiA_mem s (Set.Icc_subset_Icc_right ht.2 hs)).1
    have hIt1 :=
      integral_le_sub_of_le_one hpiA_cont (fun s hs ↦ (hpiA_mem s hs).2) ht.1 ht.2 le_rfl
    have hsp : (∫ s in (0 : ℝ)..t, piA s) + ∫ s in t..1, piA s = ∫ s in (0 : ℝ)..1, piA s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hpiA_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        ((hpiA_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    exact le_min (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (by dsimp only [θ]; linarith))
  have hint_g := intervalIntegrable_exp_sub_integral hpiA_cont
  have hJ_le : ∫ q in (0 : ℝ)..1, gA q ≤ (2 - θ) * Real.exp θ - 1 :=
    (integral_min_exp_eq hθ_mem).symm ▸ intervalIntegral.integral_mono_on zero_le_one hint_g
      ((Real.continuous_exp.min continuous_const).intervalIntegrable 0 1) hgA_bd
  have hJ0 : 0 ≤ ∫ q in (0 : ℝ)..1, gA q :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le
  have hC : 0 < Real.exp 1 + Real.exp θ - 2 := by
    linarith [Real.exp_one_gt_d9, Real.one_le_exp hθ_mem.1]
  have hden : Real.exp 1 + gA 1 - 1 + ∫ q in (0 : ℝ)..1, (gA q - 1) =
      (Real.exp 1 + Real.exp θ - 2) + ∫ q in (0 : ℝ)..1, gA q := by
    rw [show gA 1 = Real.exp θ by simp only [gA, θ],
      intervalIntegral.integral_sub hint_g intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  refine ⟨hθ_mem, hgA_bd, ?_⟩; rw [hden, aidedApproxRatio_def,
    div_le_div_iff₀ (by linarith) (aidedApproxRatio_denom_pos hθ_mem)]; nlinarith

/-- Exact evaluation at `thresholdPiA θ`: Eq. (32) attains `aidedApproxRatio θ`. -/
theorem variation_simplified_thresholdPiA_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let gA : ℝ → ℝ := fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, thresholdPiA θ s)
    gA 1 = Real.exp θ ∧ (∫ q in (0 : ℝ)..1, gA q) = (2 - θ) * Real.exp θ - 1 ∧
      (∫ q in (0 : ℝ)..1, gA q) / (Real.exp 1 + gA 1 - 1 + ∫ q in (0 : ℝ)..1, (gA q - 1)) =
        aidedApproxRatio θ := by
  intro gA
  have hgA_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, gA t = min (Real.exp t) (Real.exp θ) := fun t ht ↦ by
    have hth : Real.exp (- ∫ s in (0 : ℝ)..t, thresholdPiA θ s) = 1 - table3_thetaA θ t := by
      linarith [table3_thetaA_eq_one_sub_exp_neg_integral hθ.1 ht.1]
    rw [show gA t = Real.exp t * (1 - table3_thetaA θ t) by
      simp only [gA, sub_eq_add_neg, Real.exp_add, hth]]; by_cases hle : t ≤ θ
    · rw [table3_thetaA_of_le hle, sub_zero, mul_one, min_eq_left (Real.exp_le_exp.mpr hle)]
    · have hgt := not_le.mp hle
      rw [table3_thetaA_of_gt hgt, show Real.exp t * (1 - (1 - Real.exp (-(t - θ)))) = Real.exp θ
          by rw [sub_sub_cancel, ← Real.exp_add]; congr 1; ring,
        min_eq_right (Real.exp_le_exp.mpr hgt.le)]
  have hgA1 : gA 1 = Real.exp θ := by
    rw [hgA_eq 1 (Set.right_mem_Icc.mpr zero_le_one), min_eq_right (Real.exp_le_exp.mpr hθ.2)]
  have hint_eq : ∫ q in (0 : ℝ)..1, gA q = (2 - θ) * Real.exp θ - 1 := by
    rw [intervalIntegral.integral_congr (f := gA) (g := fun q ↦ min (Real.exp q) (Real.exp θ))
        fun q hq ↦ by rw [Set.uIcc_of_le zero_le_one] at hq; exact hgA_eq q hq,
      integral_min_exp_eq hθ]
  have hint_sub : ∫ q in (0 : ℝ)..1, (gA q - 1) = (2 - θ) * Real.exp θ - 2 := by
    rw [intervalIntegral.integral_congr (f := fun q ↦ gA q - 1)
        (g := fun q ↦ min (Real.exp q) (Real.exp θ) - 1) fun q hq ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hq; simp only [hgA_eq q hq],
      intervalIntegral.integral_sub ((Real.continuous_exp.min continuous_const).intervalIntegrable
        0 1) intervalIntegrable_const, integral_min_exp_eq hθ]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
  refine ⟨hgA1, hint_eq, ?_⟩; rw [hgA1, hint_eq, hint_sub, aidedApproxRatio_def]; congr 1; ring

/-- Optimality of `piAc = 1` for the full variational problem Eq. (29) (`sample.tex:699`) with
explicit `‖π(q)‖_{-∞} = min (piA q) (piAc q)`: under `0 < piA ≤ 1`, `0 < piAc ≤ 1`, and
`∫_0^t piA ≤ ∫_0^t piAc` on `[0, 1]`, setting `gA t = exp (t - ∫_0^t piA)` and
`gAc t = exp (t - ∫_0^t piAc)`, the Eq. (29) objective is bounded above by Eq. (32). -/
theorem variation_full_le_simplified {piA piAc : ℝ → ℝ}
    (hpiA_cont : ContinuousOn piA (Set.Icc (0 : ℝ) 1))
    (hpiAc_cont : ContinuousOn piAc (Set.Icc (0 : ℝ) 1))
    (hpiA_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < piA s)
    (hpiA_le1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, piA s ≤ 1)
    (hpiAc_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < piAc s)
    (hpiAc_le1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, piAc s ≤ 1)
    (hle_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..t, piA s) ≤ ∫ s in (0 : ℝ)..t, piAc s) :
    let gA : ℝ → ℝ := fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, piA s)
    let gAc : ℝ → ℝ := fun t ↦ Real.exp (t - ∫ s in (0 : ℝ)..t, piAc s)
    (∫ q in (0 : ℝ)..1, piAc q * gA q) /
        (Real.exp 1 + ∫ q in (0 : ℝ)..1,
          (gA q - gAc q + (1 - piA q) * gA q / min (piA q) (piAc q))) ≤
      (∫ q in (0 : ℝ)..1, gA q) / (Real.exp 1 + gA 1 - 1 + ∫ q in (0 : ℝ)..1, (gA q - 1)) := by
  intro gA gAc; have hint_gA := intervalIntegrable_exp_sub_integral hpiA_cont
  have hint_gAc := intervalIntegrable_exp_sub_integral hpiAc_cont
  have hgA_c : ContinuousOn gA (Set.Icc (0 : ℝ) 1) := (continuous_exp_sub_clampIntegral
    hpiA_cont).continuousOn.congr fun _ hq ↦ by simp only [gA, integral_clamp01_eq hq]
  have hgAc_c : ContinuousOn gAc (Set.Icc (0 : ℝ) 1) := (continuous_exp_sub_clampIntegral
    hpiAc_cont).continuousOn.congr fun _ hq ↦ by simp only [gAc, integral_clamp01_eq hq]
  have hgAc_le : ∀ q ∈ Set.Icc (0 : ℝ) 1, gAc q ≤ gA q := fun q hq ↦
    Real.exp_le_exp.mpr (by linarith [hle_int q hq])
  have hgAc_ge1 : ∀ q ∈ Set.Icc (0 : ℝ) 1, 1 ≤ gAc q := fun q hq ↦ Real.one_le_exp (sub_nonneg.mpr
    (by simpa only [sub_zero] using
      integral_le_sub_of_le_one hpiAc_cont hpiAc_le1 le_rfl hq.1 hq.2))
  have hgAc_sub_le : ∫ q in (0 : ℝ)..1, (gAc q - 1) ≤ ∫ q in (0 : ℝ)..1, (1 - piAc q) * gA q := by
    rw [← integral_one_sub_mul_one_sub_mul_exp_eq hpiAc_cont]
    refine intervalIntegral.integral_mono_on zero_le_one (((continuousOn_const.sub
        continuousOn_id).mul ((continuousOn_const.sub hpiAc_cont).mul
        hgAc_c)).intervalIntegrable_of_Icc zero_le_one)
      (((continuousOn_const.sub hpiAc_cont).mul hgA_c).intervalIntegrable_of_Icc zero_le_one)
      fun q hq ↦ ?_
    have h1pi : 0 ≤ 1 - piAc q := sub_nonneg.mpr (hpiAc_le1 q hq)
    calc (1 - q) * ((1 - piAc q) * gAc q) ≤ 1 * ((1 - piAc q) * gAc q) :=
          mul_le_mul_of_nonneg_right (by linarith [hq.1]) (mul_nonneg h1pi (Real.exp_pos _).le)
      _ ≤ (1 - piAc q) * gA q := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hgAc_le q hq) h1pi
  let N1 := ∫ q in (0 : ℝ)..1, piAc q * gA q; let N2 := ∫ q in (0 : ℝ)..1, gA q
  let Dfull := Real.exp 1 + ∫ q in (0 : ℝ)..1,
    (gA q - gAc q + (1 - piA q) * gA q / min (piA q) (piAc q))
  let D1 := Real.exp 1 + ∫ q in (0 : ℝ)..1, (gA q - gAc q + (1 - piA q) * gA q)
  let D2 := Real.exp 1 + gA 1 - 1 + ∫ q in (0 : ℝ)..1, (gA q - 1)
  have hD1_le_Dfull : D1 ≤ Dfull := by
    have hcont_div : ContinuousOn
        (fun q ↦ gA q - gAc q + (1 - piA q) * gA q / min (piA q) (piAc q))
        (Set.Icc (0 : ℝ) 1) :=
      (hgA_c.sub hgAc_c).add (((continuousOn_const.sub hpiA_cont).mul hgA_c).div
        (fun q hq ↦ (hpiA_cont q hq).min (hpiAc_cont q hq))
        fun q hq ↦ (lt_min (hpiA_pos q hq) (hpiAc_pos q hq)).ne')
    have hcont_1 : ContinuousOn (fun q ↦ gA q - gAc q + (1 - piA q) * gA q) (Set.Icc (0 : ℝ) 1) :=
      (hgA_c.sub hgAc_c).add ((continuousOn_const.sub hpiA_cont).mul hgA_c)
    dsimp only [D1, Dfull]; gcongr
    exact intervalIntegral.integral_mono_on zero_le_one
      (hcont_1.intervalIntegrable_of_Icc zero_le_one)
      (hcont_div.intervalIntegrable_of_Icc zero_le_one) fun q hq ↦ by
      have hmin_pos : 0 < min (piA q) (piAc q) := lt_min (hpiA_pos q hq) (hpiAc_pos q hq)
      have hmin_le1 : min (piA q) (piAc q) ≤ 1 := min_le_of_left_le (hpiA_le1 q hq)
      have hnum0 : 0 ≤ (1 - piA q) * gA q :=
        mul_nonneg (sub_nonneg.mpr (hpiA_le1 q hq)) (Real.exp_pos _).le
      gcongr
      exact (le_div_iff₀ hmin_pos).mpr ((mul_le_mul_of_nonneg_left hmin_le1 hnum0).trans_eq
        (mul_one _))
  have hD1_eq : D1 = Real.exp 1 + gA 1 - 1 + ∫ q in (0 : ℝ)..1, (gA q - gAc q) := by
    have hint_p : IntervalIntegrable (fun q ↦ (1 - piA q) * gA q) MeasureTheory.volume 0 1 :=
      ((continuousOn_const.sub hpiA_cont).mul hgA_c).intervalIntegrable_of_Icc zero_le_one
    have hadd := intervalIntegral.integral_add (hint_gA.sub hint_gAc) hint_p
    dsimp only [D1]; rw [hadd, integral_one_sub_mul_exp_eq hpiA_cont]; ring
  have hD2_eq : D2 = Real.exp 1 + gA 1 - 1 + (∫ q in (0 : ℝ)..1, (gA q - gAc q)) +
      ∫ q in (0 : ℝ)..1, (gAc q - 1) := by
    dsimp only [D2]; rw [show (fun q ↦ gA q - 1) = fun q ↦ (gA q - gAc q) + (gAc q - 1) by
      ext; ring, intervalIntegral.integral_add (hint_gA.sub hint_gAc)
      (hint_gAc.sub intervalIntegrable_const)]; ring
  have hN_diff : N2 - N1 = ∫ q in (0 : ℝ)..1, (1 - piAc q) * gA q := by
    have hsub : N2 - N1 = ∫ q in (0 : ℝ)..1, (gA q - piAc q * gA q) := by
      simpa only [N2, N1, Pi.sub_apply, Pi.mul_apply] using (intervalIntegral.integral_sub hint_gA
        ((hpiAc_cont.mul hgA_c).intervalIntegrable_of_Icc zero_le_one)).symm
    rw [hsub]; exact intervalIntegral.integral_congr fun q _ ↦ by ring
  have hD_diff : D2 - D1 = ∫ q in (0 : ℝ)..1, (gAc q - 1) := by rw [hD1_eq, hD2_eq]; ring
  have hN1_0 : 0 ≤ N1 := intervalIntegral.integral_nonneg zero_le_one fun q hq ↦
    mul_nonneg (hpiAc_pos q hq).le (Real.exp_pos _).le
  have hδD0 : 0 ≤ D2 - D1 := hD_diff ▸ intervalIntegral.integral_nonneg zero_le_one
    fun q hq ↦ sub_nonneg.mpr (hgAc_ge1 q hq)
  have hgA1 : 1 ≤ gA 1 := (hgAc_ge1 1 (Set.right_mem_Icc.mpr zero_le_one)).trans
    (hgAc_le 1 (Set.right_mem_Icc.mpr zero_le_one))
  have hgap : 0 < D1 - N1 := by
    have hD2_N2 : D2 - N2 = Real.exp 1 + gA 1 - 2 := by
      dsimp only [D2, N2]; rw [intervalIntegral.integral_sub hint_gA intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring
    linarith [Real.exp_one_gt_d9]
  have hD1_pos : 0 < D1 := by linarith
  have hstep1 : N1 / Dfull ≤ N1 / D1 :=
    div_le_div_of_nonneg_left hN1_0 hD1_pos hD1_le_Dfull
  have hstep2 : N1 / D1 ≤ N2 / D2 := by
    rw [div_le_div_iff₀ hD1_pos (by linarith)]
    nlinarith [mul_nonneg hN1_0 (sub_nonneg.mpr (hD_diff.symm ▸ hN_diff.symm ▸ hgAc_sub_le)),
      mul_nonneg hδD0 hgap.le]
  exact hstep1.trans hstep2

/-- Integral constraint of Eq. (29) (`sample.tex:701`) when `0 < piA ≤ 1` and `piAc = 1`:
keeping `‖π(t)‖_{-∞} = min (piA t) (piAc t)` explicitly in the denominator. -/
theorem variation_eq25_of_piAc_eq_one {piA : ℝ → ℝ}
    (hpiA_cont : ContinuousOn piA (Set.Icc (0 : ℝ) 1))
    (hpiA_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < piA s)
    (hpiA_le1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, piA s ≤ 1) :
    let piAc : ℝ → ℝ := fun _ ↦ 1
    let θA : ℝ → ℝ := fun t ↦ 1 - Real.exp (- ∫ s in (0 : ℝ)..t, piA s)
    let θAc : ℝ → ℝ := fun t ↦ 1 - Real.exp (- ∫ s in (0 : ℝ)..t, piAc s)
    (∫ t in (0 : ℝ)..1, (θAc t - θA t) / ((1 - θA t) * piAc t)) ≤
      ∫ t in (0 : ℝ)..1, (1 - piA t) / (piAc t * min (piA t) (piAc t)) := by
  intro piAc θA θAc
  have hvar := variation_constraint_holds hpiA_cont fun s hs ↦ ⟨(hpiA_pos s hs).le, hpiA_le1 s hs⟩
  have hlhs : (∫ t in (0 : ℝ)..1, (θAc t - θA t) / ((1 - θA t) * piAc t)) =
      ∫ t in (0 : ℝ)..1, (1 - Real.exp (-t) - (1 - Real.exp (- ∫ s in (0 : ℝ)..t, piA s))) /
        Real.exp (- ∫ s in (0 : ℝ)..t, piA s) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp [θAc, θA, piAc]
  have hrhs : ∫ t in (0 : ℝ)..1, (1 - piA t) ≤
      ∫ t in (0 : ℝ)..1, (1 - piA t) / (piAc t * min (piA t) (piAc t)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_const.sub hpiA_cont).intervalIntegrable_of_Icc zero_le_one)
      (((continuousOn_const.sub hpiA_cont).div (continuousOn_const.mul
        (fun t ht ↦ (hpiA_cont t ht).min continuousWithinAt_const)) fun t ht ↦ by
          change piAc t * min (piA t) (piAc t) ≠ 0
          simp only [piAc, one_mul, min_eq_left (hpiA_le1 t ht)]
          exact (hpiA_pos t ht).ne').intervalIntegrable_of_Icc zero_le_one)
      fun t ht ↦ ?_
    simp only [piAc, one_mul, min_eq_left (hpiA_le1 t ht)]
    exact (le_div_iff₀ (hpiA_pos t ht)).mpr (mul_le_of_le_one_right
      (sub_nonneg.mpr (hpiA_le1 t ht)) (hpiA_le1 t ht))
  exact hlhs ▸ hvar.trans hrhs

/-- Zero-denominator domain singularity in Eqs. (27)--(29) (`sample.tex`, lines 672, 690, 699, 701)
at the paper's threshold control `piA = thresholdPiA θ`, `piAc = fun _ ↦ 1` (`0 < θ ≤ 1`):
on the positive-length interval `[0, θ]`, the denominator factor
`‖π(t)‖_{-∞} = min (piA t) (piAc t)` vanishes identically while the numerator `1 - piA t = 1 ≠ 0`
(and `(1 - piA t) * exp (t - ∫_0^t piA) = exp t ≠ 0`), so the quotients in Eqs. (27)--(29) have a
genuine `1 / 0` domain singularity. Moreover, along positive regularizations
`piAε t = if t ≤ θ then ε else 1` (`ε ∈ (0, 1)`), the Eq. (29) right-hand-side integral is
well-defined and equals `θ * (1 - ε) / ε`, which diverges to `+∞` as `ε → 0⁺`, motivating the
`‖π(t)‖_{-∞}`-free reduced formulation Eq. (32) used for `thresholdPiA θ`. -/
theorem counterexample_eq25_thresholdPiA_div_zero :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      let piA := thresholdPiA θ
      let piAc : ℝ → ℝ := fun _ ↦ 1
      (∀ t ∈ Set.Icc (0 : ℝ) θ,
        min (piA t) (piAc t) = 0 ∧ 1 - piA t ≠ 0 ∧
        (1 - piA t) * Real.exp (t - ∫ s in (0 : ℝ)..t, piA s) ≠ 0) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        let piAε : ℝ → ℝ := fun t ↦ if t ≤ θ then ε else 1
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < piAc t * min (piAε t) (piAc t)) ∧
        (∫ t in (0 : ℝ)..1, (1 - piAε t) / (piAc t * min (piAε t) (piAc t))) =
          θ * (1 - ε) / ε) ∧
      Filter.Tendsto
        (fun ε : ℝ ↦
          let piAε : ℝ → ℝ := fun t ↦ if t ≤ θ then ε else 1
          ∫ t in (0 : ℝ)..1, (1 - piAε t) / (piAc t * min (piAε t) (piAc t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) Filter.atTop := by
  intro θ hθ piA piAc
  have hsing : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      min (piA t) (piAc t) = 0 ∧ 1 - piA t ≠ 0 ∧
      (1 - piA t) * Real.exp (t - ∫ s in (0 : ℝ)..t, piA s) ≠ 0 := fun t ht ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simp [piA, piAc, ht.2]
    · simp [piA, ht.2]
    · simp [piA, ht.2, Real.exp_ne_zero]
  have hreg : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      let piAε : ℝ → ℝ := fun t ↦ if t ≤ θ then ε else 1
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < piAc t * min (piAε t) (piAc t)) ∧
      (∫ t in (0 : ℝ)..1, (1 - piAε t) / (piAc t * min (piAε t) (piAc t))) =
        θ * (1 - ε) / ε := by
    intro ε hε piAε
    have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < piAc t * min (piAε t) (piAc t) := fun t _ ↦ by
      by_cases hle : t ≤ θ
      · simp [piAc, piAε, hle, min_eq_left hε.2.le, hε.1]
      · simp [piAc, piAε, hle]
    refine ⟨hden_pos, ?_⟩
    let g : ℝ → ℝ := fun t ↦ (1 - piAε t) / (piAc t * min (piAε t) (piAc t))
    have hg1 : ∀ t, t ≤ θ → g t = (1 - ε) / ε := fun t hle ↦ by
      simp [g, piAc, piAε, hle, min_eq_left hε.2.le]
    have hg2 : ∀ t, θ < t → g t = 0 := fun t hgt ↦ by
      simp [g, piAc, piAε, not_le.mpr hgt]
    have hint1 : IntervalIntegrable g MeasureTheory.volume 0 θ :=
      (intervalIntegrable_const (c := (1 - ε) / ε)).congr fun t ht ↦ by
        rw [Set.uIoc_of_le hθ.1.le] at ht; exact (hg1 t ht.2).symm
    have hint2 : IntervalIntegrable g MeasureTheory.volume θ 1 :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
        rw [Set.uIoc_of_le hθ.2] at ht; exact (hg2 t ht.1).symm
    have h1 : ∫ t in (0 : ℝ)..θ, g t = θ * (1 - ε) / ε := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 - ε) / ε) fun t ht ↦ by
            rw [Set.uIcc_of_le hθ.1.le] at ht; exact hg1 t ht.2,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have h2 : ∫ t in θ..1, g t = 0 := by
      rw [intervalIntegral.integral_of_le hθ.2,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hg2 t ht.1,
          ← intervalIntegral.integral_of_le hθ.2, intervalIntegral.integral_zero]
    change ∫ t in (0 : ℝ)..1, g t = θ * (1 - ε) / ε
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2, add_zero]
  refine ⟨hsing, hreg, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  let δ : ℝ := min (1 / 2) (θ / (2 * (max B 0 + 1)))
  have hden_pos : 0 < 2 * (max B 0 + 1) := by linarith [le_max_right B 0]
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hθ.1 hden_pos)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦ ?_
  have hε_half : ε ≤ 1 / 2 := hε.2.le.trans (min_le_left _ _)
  have hε_lt1 : ε < 1 := hε_half.trans_lt (by norm_num)
  have hε_bd : ε ≤ θ / (2 * (max B 0 + 1)) := hε.2.le.trans (min_le_right _ _)
  have hmul : ε * (2 * (max B 0 + 1)) ≤ θ := (le_div_iff₀ hden_pos).mp hε_bd
  have hval := (hreg ε ⟨hε.1, hε_lt1⟩).2
  dsimp only at hval ⊢
  rw [hval, le_div_iff₀ hε.1]
  nlinarith [le_max_left B 0, hθ.1, hε.1, hε_half, hmul]

/-! ### Continuous-time Algorithm 1 guarantee (piecewise differentiable) -/

private lemma hasDerivAt_comp_gradVec {n : ℕ} {F : (Fin n → ℝ) → ℝ} {x : ℝ → (Fin n → ℝ)}
    {x' : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) (hF : DifferentiableAt ℝ F (x t)) :
    HasDerivAt (fun s ↦ F (x s)) (dotProduct (gradVec F (x t)) x') t := by
  rw [dotProduct_gradVec_eq_fderiv]; exact hF.hasFDerivAt.comp_hasDerivAt t hx

private lemma continuous_if_eq {θ : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (heq : f θ = g θ) : Continuous (fun t ↦ if t ≤ θ then f t else g t) :=
  Continuous.if (fun a ha ↦ by rw [show a = θ from by
    change a ∈ frontier (Set.Iic θ) at ha; rwa [frontier_Iic, Set.mem_singleton_iff] at ha, heq])
    hf hg

private lemma hasDerivAt_if_le_left {θ t f' : ℝ} {f g : ℝ → ℝ} (ht : t < θ)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ if s ≤ θ then f s else g s) f' t :=
  hf.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦ by simp [hs.le])

private lemma hasDerivAt_if_le_right {θ t g' : ℝ} {f g : ℝ → ℝ} (ht : θ < t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ if s ≤ θ then f s else g s) g' t :=
  hg.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ by
    simp [not_le.mpr hs])

private lemma antitoneOn_exp_shift {g v : ℝ → ℝ} (S : Finset ℝ) {θ a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hd : ∀ s ∈ Set.Ioo a b, s ∉ S → HasDerivAt g (v s) s)
    (hb : ∀ s ∈ Set.Ioo a b, s ∉ S → v s ≤ 1 - g s) :
    AntitoneOn (fun s ↦ (g s - 1) * Real.exp (s - θ)) (Set.Icc a b) :=
  antitoneOn_of_hasDerivAt_nonpos_diff_finset S
    ((hg.sub continuousOn_const).mul (continuous_id.sub continuous_const).rexp.continuousOn)
    (f' := fun s ↦ (v s - (1 - g s)) * Real.exp (s - θ))
    (fun s hs hsS ↦ (((hd s hs hsS).sub_const 1).mul (by simpa using
      ((hasDerivAt_id s).sub_const θ).exp)).congr_deriv (by ring))
    (fun s hs hsS ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb s hs hsS))
      (Real.exp_pos _).le)

private lemma alg1_coord_bound {n : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {A : Finset (Fin n)}
    {x v : ℝ → (Fin n → ℝ)} (S : Finset ℝ) (hx0 : x 0 = 0)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → HasDerivAt x (v t) t)
    (hv_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S →
      v t ≤ (1 - x t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    (i ∈ A → x t i ≤ table3_thetaA θ t) ∧ (i ∈ Aᶜ → x t i ≤ table3_thetaAc t) := by
  have hcont_i : ContinuousOn (fun s ↦ x s i) (Set.Icc (0 : ℝ) 1) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hderiv_i : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ S → HasDerivAt (fun u ↦ x u i) (v s i) s :=
    fun s hs hsS ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt s (hx_deriv s hs hsS)
  have hx0_i : x 0 i ≤ 0 := by rw [hx0]; simp
  refine ⟨fun hiA ↦ ?_, fun hiAc ↦ ?_⟩
  · have hanti_0θ : AntitoneOn (fun s ↦ x s i) (Set.Icc 0 θ) :=
      antitoneOn_of_hasDerivAt_nonpos_diff_finset S (hcont_i.mono (Set.Icc_subset_Icc_right hθ.2))
        (f' := fun s ↦ v s i) (fun s hs hsS ↦ hderiv_i s ⟨hs.1, hs.2.trans_le hθ.2⟩ hsS)
        fun s hs hsS ↦ by
          have h := hv_le s ⟨hs.1, hs.2.trans_le hθ.2⟩ hsS i
          simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, piControlVec_apply, hiA,
            ↓reduceIte, thresholdPiA_of_le hs.2.le, mul_zero] at h; exact h
    by_cases htθ : t ≤ θ
    · have hle := hanti_0θ (Set.left_mem_Icc.mpr hθ.1) ⟨ht.1, htθ⟩ ht.1
      rw [table3_thetaA_of_le htθ]; linarith
    have hθt := not_le.mp htθ
    have hle_θ : x θ i ≤ 0 :=
      (hanti_0θ (Set.left_mem_Icc.mpr hθ.1) (Set.right_mem_Icc.mpr hθ.1) hθ.1).trans hx0_i
    have hφ_anti := antitoneOn_exp_shift S (θ := θ)
      (hcont_i.mono (Set.Icc_subset_Icc_left hθ.1))
      (fun s hs hsS ↦ hderiv_i s ⟨hθ.1.trans_lt hs.1, hs.2⟩ hsS) fun s hs hsS ↦ by
        have h := hv_le s ⟨hθ.1.trans_lt hs.1, hs.2⟩ hsS i
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, piControlVec_apply, hiA, ↓reduceIte,
          thresholdPiA_of_gt hs.1, mul_one] at h; exact h
    have hφt : (x t i - 1) * Real.exp (t - θ) ≤ x θ i - 1 := by
      simpa using hφ_anti (Set.left_mem_Icc.mpr (hθt.le.trans ht.2)) ⟨hθt.le, ht.2⟩ hθt.le
    have hmul := mul_le_mul_of_nonneg_right hφt (Real.exp_pos (-(t - θ))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, sub_mul] at hmul
    rw [table3_thetaA_of_gt hθt]
    linarith [mul_nonpos_of_nonpos_of_nonneg hle_θ (Real.exp_pos (-(t - θ))).le]
  · simpa [table3_thetaAc_apply] using coord_ode_le_one_sub_exp_neg_integral_piecewise S hx0_i
      hcont_i (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1)) hderiv_i
      (fun s hs hsS ↦ by simpa [Finset.mem_compl.mp hiAc] using hv_le s hs hsS i) ht

private lemma alg1_pointwise_grad_bound {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hdiff : ∀ w ∈ unitCube n, DifferentiableAt ℝ F w)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {xStar : Fin n → ℝ} (hxStar : xStar ∈ P) {θ t : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) {A : Finset (Fin n)}
    {xt vt : Fin n → ℝ} (hxt : xt ∈ P)
    (hbound : ∀ i, (i ∈ A → xt i ≤ table3_thetaA θ t) ∧ (i ∈ Aᶜ → xt i ≤ table3_thetaAc t))
    (hopt : ∀ w ∈ P, w ≤ (1 - xt) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t →
      dotProduct (gradVec F xt) w ≤ dotProduct (gradVec F xt) vt) :
    (1 - table3_thetaA θ t) * F xStar - (1 - thresholdPiA θ t) * (1 - table3_thetaA θ t) *
        F (xStar ⊓ charVec A) - (table3_thetaAc t - table3_thetaA θ t) * F (xStar ⊔ charVec A) ≤
      F xt + dotProduct (gradVec F xt) vt := by
  have hx_c := hP.isDownClosed.subset_unitCube hxt
  have hxStar_c := hP.isDownClosed.subset_unitCube hxStar
  have hcont_F : ContinuousOn F (unitCube n) :=
    fun w hw ↦ (hdiff w hw).continuousAt.continuousWithinAt
  have hlow := aided_sup_inf_lower_bound_of_piAc_eq_one hf hcont_F hnonneg hx_c hxStar_c A
    (table3_thetaA_nonneg θ t) (table3_thetaA_le_thetaAc hθ.1 ht.1.le)
    (table3_thetaAc_le_one t) (fun i hi ↦ (hbound i).1 hi) (fun i hi ↦ (hbound i).2 hi)
    (piAc := fun _ ↦ 1) (thresholdPiA_mem_Icc θ t) rfl
  let π := piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t; let w := xt ⊔ (π ⊓ xStar) - xt
  have hπ' := mem_unitCube_iff.mp (piControlVec_mem_unitCube A (piAc := fun _ ↦ 1)
    (thresholdPiA_mem_Icc θ t) ⟨zero_le_one, le_rfl⟩)
  have hw_le_xStar : w ≤ π ⊓ xStar := fun i ↦ by
    simp only [w, Pi.sub_apply, Pi.sup_apply]; by_cases hle : xt i ≤ (π ⊓ xStar) i
    · rw [max_eq_right hle]; exact sub_le_self _ ((mem_unitCube_iff.mp hx_c).1 i)
    · rw [max_eq_left (le_of_not_ge hle), sub_self]
      exact le_min (hπ'.1 i) ((mem_unitCube_iff.mp hxStar_c).1 i)
  have hw_le : w ≤ (1 - xt) * π := fun i ↦ by
    simp only [w, Pi.sub_apply, Pi.sup_apply, Pi.mul_apply, Pi.one_apply]
    by_cases hle : xt i ≤ (π ⊓ xStar) i
    · rw [max_eq_right hle]; have hx0i : 0 ≤ xt i := (mem_unitCube_iff.mp hx_c).1 i
      have hmin : (π ⊓ xStar) i ≤ π i := inf_le_left
      have hx1i : (π ⊓ xStar) i ≤ 1 := inf_le_right.trans ((mem_unitCube_iff.mp hxStar_c).2 i)
      by_cases hi : i ∈ A <;> by_cases htθ : t ≤ θ <;> simp only [π, piControlVec_apply, hi,
        ↓reduceIte, thresholdPiA_apply, htθ] at hmin ⊢ <;> nlinarith
    · rw [max_eq_left (le_of_not_ge hle), sub_self]
      exact mul_nonneg (sub_nonneg.mpr ((mem_unitCube_iff.mp hx_c).2 i)) (hπ'.1 i)
  have hz_c : xt ⊔ (π ⊓ xStar) ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨(mem_unitCube_iff.mp hx_c).1.trans le_sup_left,
      sup_le (mem_unitCube_iff.mp hx_c).2 (inf_le_of_left_le hπ'.2)⟩
  have htan := drSubmodular_sub_le_dotProduct_gradVec_of_le (hf.mono (by rw [unitCube_def]))
    (hcont_F.mono (by rw [unitCube_def])) (mem_unitCube_iff.mp hx_c) hz_c le_sup_left
    (hdiff xt hx_c)
  have hoptw := hopt w (hP.isDownClosed.mem_of_le (fun _ ↦ sub_nonneg.mpr le_sup_left)
    (hw_le_xStar.trans inf_le_right) hxStar) hw_le; linarith

private lemma continuous_alg1_psi_mono {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hdiff : ∀ w ∈ unitCube n, DifferentiableAt ℝ F w)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {y xStar : Fin n → ℝ} (hy_cube : y ∈ unitCube n)
    (hxStar : xStar ∈ P) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {x v : Finset (Fin n) → ℝ → (Fin n → ℝ)} {S_ex : Finset ℝ} (hx0 : ∀ A, x A 0 = 0)
    (hx_cont : ∀ A, ContinuousOn (x A) (Set.Icc (0 : ℝ) 1))
    (hx_mem : ∀ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, x A t ∈ P)
    (hx_deriv : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S_ex → HasDerivAt (x A) (v A t) t)
    (hv_le : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S_ex →
      v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t)
    (hv_opt : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S_ex → ∀ w ∈ P,
      w ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t →
        dotProduct (gradVec F (x A t)) w ≤ dotProduct (gradVec F (x A t)) (v A t)) :
    ((2 - θ) * Real.exp θ - 1) * F xStar ≤
      Real.exp 1 * (∑ A, Optimization.bernoulliSetDist y A * F (x A 1)) +
        ((2 - θ) * Real.exp θ - 2) * (∑ A, Optimization.bernoulliSetDist y A *
          F (xStar ⊔ charVec A)) + (Real.exp θ - 1) *
          (∑ A, Optimization.bernoulliSetDist y A * F (xStar ⊓ charVec A)) := by
  let S : ℝ → ℝ := fun t ↦ ∑ A, Optimization.bernoulliSetDist y A * F (x A t)
  let Sd : ℝ → ℝ := fun t ↦
    ∑ A, Optimization.bernoulliSetDist y A * dotProduct (gradVec F (x A t)) (v A t)
  let Fsup := ∑ A, Optimization.bernoulliSetDist y A * F (xStar ⊔ charVec A)
  let Finf := ∑ A, Optimization.bernoulliSetDist y A * F (xStar ⊓ charVec A)
  have hsum_bd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S_ex → (1 - table3_thetaA θ t) * F xStar ≤
      S t + Sd t + (1 - thresholdPiA θ t) * (1 - table3_thetaA θ t) * Finf +
        (table3_thetaAc t - table3_thetaA θ t) * Fsup := fun t ht htS ↦ by
    have hle_sum : ∑ A, Optimization.bernoulliSetDist y A * ((1 - table3_thetaA θ t) * F xStar -
          (1 - thresholdPiA θ t) * (1 - table3_thetaA θ t) * F (xStar ⊓ charVec A) -
          (table3_thetaAc t - table3_thetaA θ t) * F (xStar ⊔ charVec A)) ≤ S t + Sd t := by
      dsimp only [S, Sd]; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun A _ ↦ by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (alg1_pointwise_grad_bound hP hf hdiff
          hnonneg hxStar hθ ht (hx_mem A t ⟨ht.1.le, ht.2.le⟩) (alg1_coord_bound hθ S_ex (hx0 A)
            (hx_cont A) (hx_deriv A) (hv_le A) ⟨ht.1.le, ht.2.le⟩) (hv_opt A t ht htS))
          (Optimization.bernoulliSetDist_nonneg (mem_unitCube_iff.mp hy_cube) A)
    have hs : ∀ c : ℝ, ∀ f : Finset (Fin n) → ℝ, ∑ A, Optimization.bernoulliSetDist y A *
        (c * f A) = c * ∑ A, Optimization.bernoulliSetDist y A * f A := fun c f ↦ by
      simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Optimization.sum_bernoulliSetDist, one_mul, hs] at hle_sum
    change (1 - table3_thetaA θ t) * F xStar - ((1 - thresholdPiA θ t) * 1 -
      (1 - thresholdPiA θ t) * table3_thetaA θ t) * Finf -
      (table3_thetaAc t - table3_thetaA θ t) * Fsup ≤ S t + Sd t at hle_sum; linarith
  let Csup : ℝ → ℝ := fun t ↦ if t ≤ θ then Real.exp t - 1 - t
    else Real.exp θ - 1 - θ + (Real.exp θ - 1) * (t - θ)
  let Cinf : ℝ → ℝ := fun t ↦ if t ≤ θ then Real.exp t - 1 else Real.exp θ - 1
  let Ψ : ℝ → ℝ :=
    fun t ↦ Real.exp t * S t + Csup t * Fsup + Cinf t * Finf - table3_d θ t * F xStar
  have hcont_F : ContinuousOn F (unitCube n) :=
    fun w hw ↦ (hdiff w hw).continuousAt.continuousWithinAt
  have hΨ_cont : ContinuousOn Ψ (Set.Icc (0 : ℝ) 1) := by
    have hd_c : Continuous (table3_d θ) := by
      rw [table3_d_def]; exact continuous_if_eq Real.continuous_exp (continuous_const.mul
        ((continuous_id.add continuous_const).sub continuous_const)) (by ring)
    have hCsup_c : Continuous Csup := continuous_if_eq
      ((Real.continuous_exp.sub continuous_const).sub continuous_id)
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))) (by ring)
    exact (((Real.continuous_exp.continuousOn.mul (continuousOn_finsetSum Finset.univ
        fun A _ ↦ continuousOn_const.mul (hcont_F.comp (hx_cont A) fun t ht ↦
          hP.isDownClosed.subset_unitCube (hx_mem A t ht)))).add
      (hCsup_c.continuousOn.mul continuousOn_const)).add ((continuous_if_eq
        (Real.continuous_exp.sub continuous_const) continuous_const rfl).continuousOn.mul
          continuousOn_const)).sub (hd_c.continuousOn.mul continuousOn_const)
  let Ψ' : ℝ → ℝ := fun t ↦
    Real.exp t * (S t + Sd t) + (if t ≤ θ then Real.exp t - 1 else Real.exp θ - 1) * Fsup +
      (if t ≤ θ then Real.exp t else 0) * Finf -
      (if t ≤ θ then Real.exp t else Real.exp θ) * F xStar
  have hΨ_mono : MonotoneOn Ψ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivAt_nonneg_diff_finset (f' := Ψ') (insert θ S_ex) hΨ_cont
      (fun t ht htS ↦ by
        simp only [Finset.mem_insert, not_or] at htS
        have hSd : HasDerivAt S (Sd t) t := HasDerivAt.fun_sum fun A _ ↦
          (hasDerivAt_comp_gradVec (hx_deriv A t ht htS.2)
            (hdiff (x A t) (hP.isDownClosed.subset_unitCube (hx_mem A t ⟨ht.1.le, ht.2.le⟩))))
            |>.const_mul _
        have hS_d : HasDerivAt (fun s ↦ Real.exp s * S s) (Real.exp t * (S t + Sd t)) t := by
          convert (Real.hasDerivAt_exp t).fun_mul hSd using 1; ring
        have h3 : HasDerivAt (table3_d θ) (if t ≤ θ then Real.exp t else Real.exp θ) t :=
          hasDerivAt_table3_d htS.1
        rcases lt_or_gt_of_ne htS.1 with hlt | hgt
        · have h1 : HasDerivAt Csup (Real.exp t - 1) t := hasDerivAt_if_le_left hlt
            (((Real.hasDerivAt_exp t).sub_const 1).fun_sub (hasDerivAt_id t))
          have h2 : HasDerivAt Cinf (Real.exp t) t := hasDerivAt_if_le_left hlt
            ((Real.hasDerivAt_exp t).sub_const 1)
          have hd := ((hS_d.fun_add (h1.mul_const Fsup)).fun_add (h2.mul_const Finf)).fun_sub
            (h3.mul_const (F xStar))
          simpa only [Ψ', hlt.le, ↓reduceIte] using hd
        · have h1 : HasDerivAt Csup (Real.exp θ - 1) t := hasDerivAt_if_le_right hgt
            (((hasDerivAt_const t (Real.exp θ - 1 - θ)).add (((hasDerivAt_id t).sub_const
              θ).const_mul (Real.exp θ - 1))).congr_deriv (by ring))
          have h2 : HasDerivAt Cinf 0 t := hasDerivAt_if_le_right hgt
            (hasDerivAt_const t (Real.exp θ - 1))
          have hd := ((hS_d.fun_add (h1.mul_const Fsup)).fun_add (h2.mul_const Finf)).fun_sub
            (h3.mul_const (F xStar))
          simpa only [Ψ', not_le.mpr hgt, ↓reduceIte] using hd)
      (fun t ht htS ↦ by
        simp only [Finset.mem_insert, not_or] at htS
        have hmul := mul_le_mul_of_nonneg_left (hsum_bd t ht htS.2) (Real.exp_pos t).le
        rcases lt_or_gt_of_ne htS.1 with hlt | hgt
        · rw [table3_thetaA_of_le hlt.le, thresholdPiA_of_le hlt.le, table3_thetaAc_apply] at hmul
          have hexp_t : Real.exp t * ((1 - Real.exp (-t) - 0) * Fsup) =
              (Real.exp t - 1) * Fsup := by
            rw [sub_zero, ← mul_assoc, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero]
          rw [mul_add, mul_add, hexp_t] at hmul
          dsimp only [Ψ']; simp only [hlt.le, ↓reduceIte] at hmul ⊢; linarith
        · rw [table3_thetaA_of_gt hgt, thresholdPiA_of_gt hgt, table3_thetaAc_apply] at hmul
          have he1 : Real.exp t * ((1 - (1 - Real.exp (-(t - θ)))) * F xStar) =
              Real.exp θ * F xStar := by
            rw [sub_sub_cancel, ← mul_assoc, ← Real.exp_add]; congr 2; ring
          have he2 : Real.exp t * ((1 - Real.exp (-t) - (1 - Real.exp (-(t - θ)))) * Fsup) =
              (Real.exp θ - 1) * Fsup := by
            rw [← mul_assoc, show Real.exp t * (1 - Real.exp (-t) - (1 - Real.exp (-(t - θ)))) =
              Real.exp t * Real.exp (-(t - θ)) - Real.exp t * Real.exp (-t) by ring,
              ← Real.exp_add, ← Real.exp_add]; simp [sub_eq_add_neg]
          rw [mul_add, mul_add, he1, he2, show (1 - (1 : ℝ)) = 0 by norm_num] at hmul
          simp only [zero_mul, mul_zero, add_zero] at hmul
          dsimp only [Ψ']; simp only [not_le.mpr hgt, ↓reduceIte]; linarith)
  have hΨ_le : Ψ 0 ≤ Ψ 1 :=
    hΨ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hΨ0 : -F xStar ≤ Ψ 0 := by
    have hS0 : S 0 = F 0 := by
      simp_rw [S, hx0, ← Finset.sum_mul, Optimization.sum_bernoulliSetDist, one_mul]
    have hF0 := hnonneg 0 (mem_unitCube_iff.mpr ⟨le_rfl, fun _ ↦ zero_le_one⟩)
    simp only [Ψ, Csup, Cinf, hθ.1, ↓reduceIte, Real.exp_zero, sub_self, zero_mul, add_zero,
      one_mul, table3_d_zero hθ.1, hS0]; linarith
  have hCsup1 : Csup 1 = (2 - θ) * Real.exp θ - 2 := by
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt <;> [simp [Csup]; simp [Csup, not_le.mpr hlt]] <;>
      ring
  have hCinf1 : Cinf 1 = Real.exp θ - 1 := by
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt <;> [simp [Cinf]; simp [Cinf, not_le.mpr hlt]]
  have hle1 := hΨ0.trans hΨ_le; simp only [Ψ, hCsup1, hCinf1, table3_d_one hθ.2] at hle1; linarith

/-- Continuous-time Algorithm 1 expected approximation theorem: for any nonnegative
DR-submodular function `F` differentiable on `unitCube n`, down-closed convex domain `P`,
stationary point `y ∈ P`, global point `xStar ∈ P`, parameter `θ ∈ [0, 1]`, and continuous
trajectories `x A` starting at `0` whose piecewise velocities `v A t ∈ P` (defined outside a
finite exceptional set `S : Finset ℝ`, in particular avoiding the jump at `t = θ`) maximize
`⟨∇F(x A t), v⟩` over `{v ∈ P | v ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t}`,
the Table 3 convex combination of `𝔼_{A ~ Bern(y)}[F (x A 1)]` and `F y` is
`≥ aidedApproxRatio θ * F xStar`. -/
theorem continuous_alg1_expected_approx {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hdiff : ∀ w ∈ unitCube n, DifferentiableAt ℝ F w)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {y xStar : Fin n → ℝ}
    (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {x v : Finset (Fin n) → ℝ → (Fin n → ℝ)} {S : Finset ℝ} (hx0 : ∀ A, x A 0 = 0)
    (hx_cont : ∀ A, ContinuousOn (x A) (Set.Icc (0 : ℝ) 1))
    (hx_mem : ∀ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, x A t ∈ P)
    (hx_deriv : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → HasDerivAt (x A) (v A t) t)
    (hv_le : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S →
      v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t)
    (hv_opt : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → ∀ w ∈ P,
      w ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t →
        dotProduct (gradVec F (x A t)) w ≤ dotProduct (gradVec F (x A t)) (v A t)) :
    aidedApproxRatio θ * F xStar ≤
      (Real.exp 1 / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)) *
          (∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A * F (x A 1)) +
        (((3 - θ) * Real.exp θ - 3) / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)) * F y := by
  have hy_c := hP.isDownClosed.subset_unitCube hy_stat.mem
  have hxStar_c := hP.isDownClosed.subset_unitCube hxStar
  have hcont_F : ContinuousOn F (unitCube n) :=
    fun w hw ↦ (hdiff w hw).continuousAt.continuousWithinAt
  let Fsup := ∑ A, Optimization.bernoulliSetDist y A * F (xStar ⊔ charVec A)
  let Finf := ∑ A, Optimization.bernoulliSetDist y A * F (xStar ⊓ charVec A)
  have hΨ1 := continuous_alg1_psi_mono hP hf hdiff hnonneg hy_c hxStar hθ hx0 hx_cont hx_mem
    hx_deriv hv_le hv_opt
  have hinf_had : Finf ≤ F (y * xStar) := (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Optimization.bernoulliSetDist_apply]; ring)).trans
      (drSubmodular_sum_bernoulli_inf_charVec_le hf hcont_F hy_c hxStar_c)
  have hsup_had : Fsup ≤ F (xStar + y * (1 - xStar)) := (le_of_eq (Finset.sum_congr rfl fun _ _ ↦
    by rw [Optimization.bernoulliSetDist_apply]; ring)).trans
      (drSubmodular_sum_bernoulli_sup_charVec_le hf hcont_F hy_c hxStar_c)
  have hstat_had := stationary_two_mul_ge_hadamard hP.isDownClosed.subset_unitCube hf hcont_F
    hy_stat (hdiff y hy_c) hxStar
  have hhad_inf := stationary_hadamard_mul_le hP.isDownClosed hf hcont_F hy_stat
    (hdiff y hy_c) hxStar_c
  have hcsup_nonneg : 0 ≤ (2 - θ) * Real.exp θ - 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp θ] :
      1 + θ ≤ Real.exp θ) (by linarith [hθ.2] : 0 ≤ 2 - θ), hθ.1, hθ.2]
  have hcdiff_nonneg : 0 ≤ (Real.exp θ - 1) - ((2 - θ) * Real.exp θ - 2) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-θ)] : 1 - θ ≤ Real.exp (-θ)) (Real.exp_pos θ).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos θ).ne'] at h1; linarith
  have hcomb_had : ((2 - θ) * Real.exp θ - 2) * Fsup + (Real.exp θ - 1) * Finf ≤
      ((3 - θ) * Real.exp θ - 3) * F y := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : Fsup + Finf ≤ 2 * F y) hcsup_nonneg,
      mul_le_mul_of_nonneg_left (hinf_had.trans hhad_inf) hcdiff_nonneg]
  have hdiv := div_le_div_of_nonneg_right (by dsimp only [Fsup, Finf] at *; linarith :
    ((2 - θ) * Real.exp θ - 1) * F xStar ≤
      Real.exp 1 * (∑ A, Optimization.bernoulliSetDist y A * F (x A 1)) +
        ((3 - θ) * Real.exp θ - 3) * F y) (aidedApproxRatio_denom_pos hθ).le
  rw [aidedApproxRatio_def, div_mul_eq_mul_div]; exact hdiv.trans_eq (by ring)

/-- Non-strict `0.385` approximation guarantee for continuous-time Algorithm 1 on `[0.35, 0.40]`
when `0 ≤ F xStar`. -/
theorem continuous_alg1_expected_approx_0385 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hdiff : ∀ w ∈ unitCube n, DifferentiableAt ℝ F w)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {y xStar : Fin n → ℝ}
    (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P) (hFxStar : 0 ≤ F xStar) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (35 / 100 : ℝ) (40 / 100)) {x v : Finset (Fin n) → ℝ → (Fin n → ℝ)}
    {S : Finset ℝ} (hx0 : ∀ A, x A 0 = 0)
    (hx_cont : ∀ A, ContinuousOn (x A) (Set.Icc (0 : ℝ) 1))
    (hx_mem : ∀ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, x A t ∈ P)
    (hx_deriv : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → HasDerivAt (x A) (v A t) t)
    (hv_le : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S →
      v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t)
    (hv_opt : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → ∀ w ∈ P,
      w ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t →
        dotProduct (gradVec F (x A t)) w ≤ dotProduct (gradVec F (x A t)) (v A t)) :
    (385 / 1000 : ℝ) * F xStar ≤
      (Real.exp 1 / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)) *
          (∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A * F (x A 1)) +
        (((3 - θ) * Real.exp θ - 3) / (Real.exp 1 + (3 - θ) * Real.exp θ - 3)) * F y :=
  (mul_le_mul_of_nonneg_right (aidedApproxRatio_ge_0385_on_Icc hθ) hFxStar).trans
    (continuous_alg1_expected_approx hP hf hdiff hnonneg hy_stat hxStar
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hx0 hx_cont hx_mem hx_deriv hv_le hv_opt)

/-- Strict `> 0.385` approximation guarantee for continuous-time Algorithm 1 at `θ = 0.372`
whenever `0 < F xStar`. -/
theorem continuous_alg1_expected_approx_gt_0385 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hdiff : ∀ w ∈ unitCube n, DifferentiableAt ℝ F w)
    (hnonneg : ∀ w ∈ unitCube n, 0 ≤ F w) {y xStar : Fin n → ℝ}
    (hy_stat : IsStationaryPoint P F y) (hxStar : xStar ∈ P) (hFxStar : 0 < F xStar)
    {x v : Finset (Fin n) → ℝ → (Fin n → ℝ)} {S : Finset ℝ} (hx0 : ∀ A, x A 0 = 0)
    (hx_cont : ∀ A, ContinuousOn (x A) (Set.Icc (0 : ℝ) 1))
    (hx_mem : ∀ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, x A t ∈ P)
    (hx_deriv : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → HasDerivAt (x A) (v A t) t)
    (hv_le : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S →
      v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA (372 / 1000)) (fun _ ↦ 1) t)
    (hv_opt : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S → ∀ w ∈ P,
      w ≤ (1 - x A t) * piControlVec A (thresholdPiA (372 / 1000)) (fun _ ↦ 1) t →
        dotProduct (gradVec F (x A t)) w ≤ dotProduct (gradVec F (x A t)) (v A t)) :
    (385 / 1000 : ℝ) * F xStar <
      (Real.exp 1 / (Real.exp 1 + (3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3)) *
          (∑ A : Finset (Fin n), Optimization.bernoulliSetDist y A * F (x A 1)) +
        (((3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3) /
          (Real.exp 1 + (3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3)) * F y :=
  (mul_lt_mul_of_pos_right aidedApproxRatio_0372_gt_0385 hFxStar).trans_le
    (continuous_alg1_expected_approx hP hf hdiff hnonneg hy_stat hxStar
      ⟨by norm_num, by norm_num⟩ hx0 hx_cont hx_mem hx_deriv hv_le hv_opt)

/-! ### Joint intended-domain non-vacuity witness for continuous Algorithm 1 -/

private lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have hex : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hu_pos : 0 < 1 + u := by linarith
  have h1 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ hu_pos hex
  have h2 : 1 / (1 + u) ≤ 1 - u / 2 := by
    rw [div_le_iff₀ hu_pos]; nlinarith
  exact h1.trans h2

private lemma two_thirds_le_exp_neg_0372 : (2 / 3 : ℝ) ≤ Real.exp (-(372 / 1000 : ℝ)) := by
  have hb := Real.exp_bound (x := (372 / 1000 : ℝ)) (n := 4) (by norm_num) (by positivity)
  have hlt : Real.exp (372 / 1000 : ℝ) ≤ 3 / 2 := by
    rw [abs_le] at hb; norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  rw [Real.exp_neg, ← one_div]
  exact (div_le_div_iff₀ (by norm_num) (Real.exp_pos _)).mpr (by nlinarith)

private lemma hasDerivAt_fin_two {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![f₀', f₁'] t := by
  have heq : ∀ (a b : ℝ), ![a, b] = a • Pi.single 0 1 + b • Pi.single 1 1 := fun a b ↦ by
    ext i; fin_cases i <;> simp
  simp_rw [heq]; exact (h₀.smul_const _).add (h₁.smul_const _)

/-- Joint intended-domain non-vacuity witness for continuous-time Algorithm 1: on the non-box
linear packing polytope `P = {z ∈ [0, 1]² | z₀ + z₁ ≤ 1}` and non-monotone smooth DR-submodular
objective `F(z) = z₀ (1 - z₁) + (2 / 3) z₁`, explicit piecewise-`C¹` ODE trajectories
`(x A, v A)` differentiable on `(0, θ) ∪ (θ, 1)` for `θ = 372 / 1000` satisfy every continuous
Algorithm 1 hypothesis simultaneously and strictly exceed `0.385 * F xStar`. -/
theorem exists_continuous_alg1_0385_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (y xStar : Fin 2 → ℝ)
      (x v : Finset (Fin 2) → ℝ → (Fin 2 → ℝ)),
      IsDownClosedConvexDomain P ∧ P ≠ unitCube 2 ∧ 0 < domainDiamSq P ∧
      IsLSmoothOn 1 (unitCube 2) F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧
      (∀ w ∈ unitCube 2, 0 ≤ F w) ∧ ¬ MonotoneOn F P ∧
      IsStationaryPoint P F y ∧ xStar ∈ P ∧ IsMaxOn F P xStar ∧
      0 < F xStar ∧ F y < F xStar ∧
      (∀ A, x A 0 = 0) ∧ (∀ A, ContinuousOn (x A) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, x A t ∈ P) ∧
      (∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ 372 / 1000 → HasDerivAt (x A) (v A t) t) ∧
      (∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, v A t ∈ P ∧
        v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA (372 / 1000)) (fun _ ↦ 1) t) ∧
      (∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ P,
        w ≤ (1 - x A t) * piControlVec A (thresholdPiA (372 / 1000)) (fun _ ↦ 1) t →
          dotProduct (gradVec F (x A t)) w ≤ dotProduct (gradVec F (x A t)) (v A t)) ∧
      let denom := Real.exp 1 + (3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3
      (385 / 1000 : ℝ) * F xStar <
        (Real.exp 1 / denom) *
            (∑ A : Finset (Fin 2), Optimization.bernoulliSetDist y A * F (x A 1)) +
          (((3 - (372 / 1000 : ℝ)) * Real.exp (372 / 1000) - 3) / denom) * F y := by
  let θ : ℝ := 372 / 1000
  have hθ0 : 0 ≤ θ := by norm_num [θ]
  have hθ1 : θ ≤ 1 := by norm_num [θ]
  have hθ_exp : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
  let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]; let b : Fin 1 → ℝ := ![1]
  let P : Set (Fin 2 → ℝ) := {z ∈ unitCube 2 | M.mulVec z ≤ b}
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![-1, 0]]
  let h : Fin 2 → ℝ := ![1, 2 / 3]; let F : (Fin 2 → ℝ) → ℝ := nqpObjective H h 0
  let y : Fin 2 → ℝ := ![0, 1]; let xStar : Fin 2 → ℝ := ![1, 0]
  have hP_dom : IsDownClosedConvexDomain P := isDownClosedConvexDomain_linearPacking M b
    (fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [M]) (fun i ↦ by fin_cases i; norm_num [b])
  have hP_ne : P ≠ unitCube 2 := fun heq ↦ by
    have hle := (heq.symm ▸ one_mem_unitCube).2 0
    simp [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hle; linarith
  have hF_eval : ∀ z : Fin 2 → ℝ, F z = z 0 * (1 - z 1) + (2 / 3 : ℝ) * z 1 := fun z ↦ by
    simp only [F, nqpObjective_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, H, h,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  have hgrad : ∀ z : Fin 2 → ℝ, gradVec F z = ![1 - z 1, 2 / 3 - z 0] := fun z ↦ by
    rw [gradVec_nqpObjective (by ext i j; fin_cases i <;> fin_cases j <;> rfl : H.IsSymm) h 0 z]
    ext i; fin_cases i <;> (simp [H, h, dotProduct, Fin.sum_univ_two]; ring)
  have hF_diff : Differentiable ℝ F := differentiable_nqpObjective H h 0
  have hF_smooth : IsLSmoothOn 1 (unitCube 2) F := by
    rw [isLSmoothOn_iff]; refine ⟨zero_le_one, fun _ _ ↦ hF_diff.differentiableAt, fun u _ v _ ↦ ?_⟩
    rw [hF_eval u, hF_eval v, hgrad u, dotProduct, Fin.sum_univ_two, euclidNormSq_eq_sum_sq,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
    nlinarith [sq_nonneg ((v 0 - u 0) - (v 1 - u 1))]
  have hF_dr : Optimization.IsDRSubmodularOn (unitCube 2) F := isDRSubmodularOn_nqpObjective
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [H]) h 0 (unitCube 2)
  have hF_nonneg : ∀ w ∈ unitCube 2, 0 ≤ F w := fun w hw ↦ by
    rw [mem_unitCube_iff] at hw; have : 0 ≤ w 0 := hw.1 0; have : 0 ≤ w 1 := hw.1 1
    have : w 1 ≤ 1 := hw.2 1; rw [hF_eval w]; nlinarith
  have hmemP : ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₀ ≤ 1 → 0 ≤ x₁ → x₁ ≤ 1 → x₀ + x₁ ≤ 1 →
      ![x₀, x₁] ∈ P := fun x₀ x₁ _ _ _ _ _ ↦
    ⟨mem_unitCube_iff.mpr ⟨fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption⟩, fun i ↦ by
      fin_cases i; norm_num [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith⟩
  have hnot_mono : ¬ MonotoneOn F P := fun hmono ↦ by
    have hle := hmono (hmemP (3 / 4) 0 (by norm_num) (by norm_num) le_rfl zero_le_one (by norm_num))
      (hmemP (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [hF_eval, hF_eval] at hle; norm_num at hle
  have hy_mem : y ∈ P := hmemP 0 1 le_rfl zero_le_one zero_le_one le_rfl (by norm_num)
  have hy_stat : IsStationaryPoint P F y := by
    rw [isStationaryPoint_iff]; refine ⟨hy_mem, fun w hw ↦ ?_⟩
    have : w 1 ≤ 1 := (mem_unitCube_iff.mp hw.1).2 1
    rw [hgrad y, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, y]; linarith
  have hxStar_mem : xStar ∈ P := hmemP 1 0 zero_le_one le_rfl le_rfl zero_le_one (by norm_num)
  have hdiam : 0 < domainDiamSq P := by linarith [euclidNormSq_le_domainDiamSq hP_dom hxStar_mem,
    (show euclidNormSq xStar = 1 by simp [euclidNormSq_eq_sum_sq, Fin.sum_univ_two, xStar])]
  have hFxStar : F xStar = 1 := by rw [hF_eval xStar]; norm_num [xStar]
  have hFy : F y = 2 / 3 := by rw [hF_eval y]; norm_num [y]
  have hopt : IsMaxOn F P xStar := fun z hz ↦ by
    have hzc := mem_unitCube_iff.mp hz.1; have : 0 ≤ z 1 := hzc.1 1; have : z 1 ≤ 1 := hzc.2 1
    have hsum : z 0 + z 1 ≤ 1 := by
      have hz0 := hz.2 0; simpa [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz0
    change F z ≤ F xStar; rw [hF_eval z, hFxStar]
    have : z 0 * (1 - z 1) ≤ (1 - z 1) * (1 - z 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  let x₀ : Finset (Fin 2) → ℝ → ℝ := fun A t ↦
    if (0 : Fin 2) ∈ A then (if t ≤ θ then 0 else 1 - Real.exp (-(t - θ)))
    else 1 - Real.exp (-t)
  let x₁ : Finset (Fin 2) → ℝ → ℝ := fun A t ↦
    if (1 : Fin 2) ∈ A then
      (if t ≤ θ then 0
       else if (0 : Fin 2) ∈ A then (t - θ) - (1 - Real.exp (-(t - θ)))
       else (t - θ) - (Real.exp (-θ) - Real.exp (-t)))
    else
      (if (0 : Fin 2) ∈ A then
        (if t ≤ θ then 1 - Real.exp (-t)
         else (1 - Real.exp (-θ)) + (t - θ) - (1 - Real.exp (-(t - θ))))
       else t - (1 - Real.exp (-t)))
  let v₀ : Finset (Fin 2) → ℝ → ℝ := fun A t ↦
    if (0 : Fin 2) ∈ A then (if t ≤ θ then 0 else Real.exp (-(t - θ))) else Real.exp (-t)
  let v₁ : Finset (Fin 2) → ℝ → ℝ := fun A t ↦
    if (1 : Fin 2) ∈ A then (if t ≤ θ then 0 else 1 - v₀ A t)
    else (if (0 : Fin 2) ∈ A ∧ t ≤ θ then Real.exp (-t) else 1 - v₀ A t)
  let x : Finset (Fin 2) → ℝ → (Fin 2 → ℝ) := fun A t ↦ ![x₀ A t, x₁ A t]
  let v : Finset (Fin 2) → ℝ → (Fin 2 → ℝ) := fun A t ↦ ![v₀ A t, v₁ A t]
  have hx0 : ∀ A, x A 0 = 0 := fun A ↦ by
    ext i; fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
      simp [x, x₀, x₁, h0, h1, hθ0]
  have hx_cont : ∀ A, ContinuousOn (x A) (Set.Icc (0 : ℝ) 1) := fun A ↦ by
    refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simp only [x, x₀, Fin.isValue]
      by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h0, ↓reduceIte]
        exact continuous_if_eq continuous_const
          (continuous_const.sub (continuous_id.sub continuous_const).neg.rexp) (by simp)
      · simp only [h0, ↓reduceIte]
        exact continuous_const.sub continuous_id.neg.rexp
    · simp only [x, x₁, Fin.isValue]
      by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h1, h0, ↓reduceIte]
        exact continuous_if_eq continuous_const
          ((continuous_id.sub continuous_const).sub
            (continuous_const.sub (continuous_id.sub continuous_const).neg.rexp)) (by simp)
      · simp only [h1, h0, ↓reduceIte]
        exact continuous_if_eq continuous_const
          ((continuous_id.sub continuous_const).sub
            (continuous_const.sub continuous_id.neg.rexp)) (by simp)
      · simp only [h1, h0, ↓reduceIte]
        exact continuous_if_eq (continuous_const.sub continuous_id.neg.rexp)
          (((continuous_const.add (continuous_id.sub continuous_const)).sub
            (continuous_const.sub (continuous_id.sub continuous_const).neg.rexp)))
          (by simp [Real.exp_zero])
      · simp only [h1, h0, ↓reduceIte]
        exact continuous_id.sub (continuous_const.sub continuous_id.neg.rexp)
  have hx_mem : ∀ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, x A t ∈ P := fun A t ht ↦ by
    have hle_sum_bound : ∀ u : ℝ, 0 ≤ u → 1 - Real.exp (-u) ≤ u := fun u _ ↦ by
      linarith [Real.add_one_le_exp (-u)]
    have h0_nn : 0 ≤ x₀ A t := by
      dsimp only [x₀]; by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h0, ↓reduceIte]; split_ifs with hlt
        · exact le_rfl
        · linarith [Real.exp_le_one_iff.mpr (by linarith [not_le.mp hlt] : -(t - θ) ≤ 0)]
      · simp only [h0, ↓reduceIte]
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)]
    have h1_nn : 0 ≤ x₁ A t := by
      dsimp only [x₁]; by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h1, h0, ↓reduceIte]; split_ifs with hlt
        · exact le_rfl
        · linarith [hle_sum_bound (t - θ) (by linarith [not_le.mp hlt])]
      · simp only [h1, h0, ↓reduceIte]; split_ifs with hlt
        · exact le_rfl
        · have hsub := hle_sum_bound (t - θ) (by linarith [not_le.mp hlt])
          have hm : Real.exp (-θ) - Real.exp (-t) = Real.exp (-θ) * (1 - Real.exp (-(t - θ))) :=
            by rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          have hex1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ0)
          nlinarith [mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-θ)).le]
      · simp only [h1, h0, ↓reduceIte]; split_ifs with hlt
        · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)]
        · have h1θ : 0 ≤ 1 - Real.exp (-θ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr hθ0))
          linarith [hle_sum_bound (t - θ) (by linarith [not_le.mp hlt])]
      · simp only [h1, h0, ↓reduceIte]; linarith [hle_sum_bound t ht.1]
    have hsum1 : x₀ A t + x₁ A t ≤ 1 := by
      dsimp only [x₀, x₁]; by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h1, h0, ↓reduceIte]; split_ifs with hlt
        · norm_num
        · linarith [ht.2]
      · simp only [h1, h0, ↓reduceIte]; split_ifs with hlt
        · linarith [Real.exp_pos (-t)]
        · linarith [ht.2]
      · simp only [h1, h0, ↓reduceIte]; split_ifs with hlt
        · linarith [Real.exp_pos (-t)]
        · linarith [ht.2]
      · simp only [h1, h0, ↓reduceIte]; linarith [ht.2]
    exact hmemP _ _ h0_nn (by linarith) h1_nn (by linarith) hsum1
  have hx_deriv : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ θ → HasDerivAt (x A) (v A t) t :=
    fun A t ht hne ↦ by
      refine hasDerivAt_fin_two ?_ ?_
      · dsimp only [x₀, v₀]; by_cases h0 : (0 : Fin 2) ∈ A
        · simp only [h0, ↓reduceIte]; rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt.le, ↓reduceIte]
            exact hasDerivAt_if_le_left hlt (hasDerivAt_const t 0)
          · simp only [not_le.mpr hgt, ↓reduceIte]
            exact hasDerivAt_if_le_right hgt
              (((((hasDerivAt_id' t).sub_const θ).neg.exp).const_sub 1).congr_deriv (by simp))
        · simp only [h0, ↓reduceIte]
          exact (((hasDerivAt_id' t).neg.exp).const_sub 1).congr_deriv (by simp)
      · dsimp only [x₁, v₁, v₀]; by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A
        · simp only [h1, h0, ↓reduceIte]; rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt.le, ↓reduceIte]; exact hasDerivAt_if_le_left hlt (hasDerivAt_const t 0)
          · simp only [not_le.mpr hgt, ↓reduceIte]
            exact hasDerivAt_if_le_right hgt ((((hasDerivAt_id' t).sub_const θ).fun_sub
              ((((hasDerivAt_id' t).sub_const θ).neg.exp).const_sub 1)).congr_deriv (by simp))
        · simp only [h1, h0, ↓reduceIte]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt.le, ↓reduceIte]; exact hasDerivAt_if_le_left hlt (hasDerivAt_const t 0)
          · simp only [not_le.mpr hgt, ↓reduceIte]
            exact hasDerivAt_if_le_right hgt ((((hasDerivAt_id' t).sub_const θ).fun_sub
              (((hasDerivAt_id' t).neg.exp).const_sub (Real.exp (-θ)))).congr_deriv (by simp))
        · simp only [h1, h0, ↓reduceIte, true_and]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt.le, ↓reduceIte]
            exact hasDerivAt_if_le_left hlt
              ((((hasDerivAt_id' t).neg.exp).const_sub 1).congr_deriv (by simp))
          · simp only [not_le.mpr hgt, ↓reduceIte]
            exact hasDerivAt_if_le_right hgt (((((hasDerivAt_id' t).sub_const θ).const_add
              (1 - Real.exp (-θ))).fun_sub
                ((((hasDerivAt_id' t).sub_const θ).neg.exp).const_sub 1)).congr_deriv (by simp))
        · simp only [h1, h0, ↓reduceIte, false_and]
          exact ((hasDerivAt_id' t).fun_sub
            (((hasDerivAt_id' t).neg.exp).const_sub 1)).congr_deriv (by simp)
  have hv_mem_and_le : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, v A t ∈ P ∧
      v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t := fun A t ht ↦ by
    have hv0_nn : 0 ≤ v₀ A t := by
      dsimp only [v₀]; by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h0, ↓reduceIte]; split_ifs with hlt
        · exact le_rfl
        · exact (Real.exp_pos _).le
      · simp only [h0, ↓reduceIte]; exact (Real.exp_pos _).le
    have hv0_le1 : v₀ A t ≤ 1 := by
      dsimp only [v₀]; by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h0, ↓reduceIte]; split_ifs with hlt
        · exact zero_le_one
        · exact Real.exp_le_one_iff.mpr (by linarith [not_le.mp hlt])
      · simp only [h0, ↓reduceIte]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
    have hv1_nn : 0 ≤ v₁ A t := by
      dsimp only [v₁]; split_ifs <;> first | exact le_rfl | exact (Real.exp_pos _).le | linarith
    have hv_sum : v₀ A t + v₁ A t ≤ 1 := by
      dsimp only [v₁]; by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A
      · simp only [h1, ↓reduceIte]; split_ifs with hlt <;> linarith
      · simp only [h1, ↓reduceIte]; split_ifs with hlt <;> linarith
      · simp only [h1, h0, ↓reduceIte, true_and]; split_ifs with hlt
        · have hex : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
          simp [v₀, h0, hlt, hex]
        · linarith
      · simp only [h1, h0, ↓reduceIte, false_and]; linarith
    have hv0_eq : v₀ A t = (1 - x₀ A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t 0 := by
      by_cases h0 : (0 : Fin 2) ∈ A
      · by_cases hlt : t ≤ θ
        · simp [v₀, x₀, h0, hlt, piControlVec_apply, thresholdPiA_apply]
        · simp [v₀, x₀, h0, hlt, piControlVec_apply, thresholdPiA_apply]
      · simp [v₀, x₀, h0, piControlVec_apply]
    have hv_le : v A t ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t := by
      rw [Pi.le_def, Fin.forall_fin_two]; constructor
      · change v₀ A t ≤ (1 - x₀ A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t 0
        exact hv0_eq.le
      · change v₁ A t ≤ (1 - x₁ A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t 1
        dsimp only [v₁, v₀, x₁]; by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A <;>
          by_cases hlt : t ≤ θ <;>
          simp [h1, h0, hlt, piControlVec_apply, thresholdPiA_apply] <;>
          linarith [ht.1, ht.2, hθ_exp]
    exact ⟨hmemP _ _ hv0_nn hv0_le1 hv1_nn (by linarith) hv_sum, hv_le⟩
  have hv_opt : ∀ A, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ P,
      w ≤ (1 - x A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t →
        dotProduct (gradVec F (x A t)) w ≤ dotProduct (gradVec F (x A t)) (v A t) :=
    fun A t ht w hw hw_le ↦ by
      have hg1_nn : 0 ≤ 2 / 3 - x₀ A t := by
        have hlt_e : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]; exact (div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)).mpr
            (by linarith)
        have h_m1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have hx0_le : x₀ A t ≤ 1 - Real.exp (-1) := by
          dsimp only [x₀]; by_cases h0 : (0 : Fin 2) ∈ A
          · simp only [h0, ↓reduceIte]; split_ifs with hlt
            · linarith
            · linarith [Real.exp_le_exp.mpr (by linarith [ht.2] : (-1 : ℝ) ≤ -(t - θ))]
          · simp only [h0, ↓reduceIte]; linarith [Real.exp_le_exp.mpr (by linarith [ht.2] :
              (-1 : ℝ) ≤ -t)]
        linarith
      have h23_θ : (2 / 3 : ℝ) ≤ Real.exp (-θ) := two_thirds_le_exp_neg_0372
      have hgap_nn : 2 / 3 - x₀ A t ≤ 1 - x₁ A t := by
        dsimp only [x₀, x₁]
        by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
        · simp only [h0, h1, ↓reduceIte]; split_ifs with hlt
          · norm_num
          · have hex := exp_neg_le_one_sub_half (by linarith [not_le.mp hlt] : 0 ≤ t - θ)
              (by linarith [ht.2])
            linarith
        · simp only [h0, h1, ↓reduceIte]; split_ifs with hlt
          · have h_exp : (2 / 3 : ℝ) ≤ Real.exp (-t) :=
              h23_θ.trans (Real.exp_le_exp.mpr (by linarith))
            linarith
          · have hex := exp_neg_le_one_sub_half (by linarith [not_le.mp hlt] : 0 ≤ t - θ)
              (by linarith [ht.2])
            linarith
        · simp only [h0, h1, ↓reduceIte]; split_ifs with hlt
          · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)]
          · have hex := exp_neg_le_one_sub_half ht.1.le ht.2.le
            have h_exp_le : Real.exp (-t) ≤ Real.exp (-θ) :=
              Real.exp_le_exp.mpr (by linarith [not_le.mp hlt])
            linarith [ht.2]
        · simp only [h0, h1, ↓reduceIte]; linarith [exp_neg_le_one_sub_half ht.1.le ht.2.le]
      have hw_sum : w 0 + w 1 ≤ 1 := by
        have hw0 := hw.2 0; simpa [M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hw0
      have hw0_le : w 0 ≤ v₀ A t := by
        have hw0 := hw_le 0
        have hv0_eq : v₀ A t = (1 - x₀ A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t 0 := by
          by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases hlt : t ≤ θ <;>
            simp [v₀, x₀, h0, hlt, piControlVec_apply, thresholdPiA_apply]
        simpa [x, Matrix.cons_val_zero] using hw0.trans_eq hv0_eq.symm
      simp only [hgrad, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, x, v]
      have hcase : (w 1 ≤ v₁ A t) ∨ (v₀ A t + v₁ A t = 1) := by
        have hw1 : w 1 ≤ (1 - x₁ A t) * piControlVec A (thresholdPiA θ) (fun _ ↦ 1) t 1 :=
          hw_le 1
        dsimp only [v₁, v₀]; by_cases h1 : (1 : Fin 2) ∈ A <;> by_cases h0 : (0 : Fin 2) ∈ A <;>
          by_cases hlt : t ≤ θ
        · left; simpa [h1, h0, hlt, x₁, piControlVec_apply, thresholdPiA_apply] using hw1
        · right; simp [h1, hlt]
        · left; simpa [h1, h0, hlt, x₁, piControlVec_apply, thresholdPiA_apply] using hw1
        · right; simp [h1, hlt]
        · left; simpa [h1, h0, hlt, x₁, piControlVec_apply, thresholdPiA_apply] using hw1
        · right; simp [h1, h0, hlt]
        · right; simp [h1, h0, hlt]
        · right; simp [h1, h0, hlt]
      rcases hcase with hw1 | hsum1
      · nlinarith
      · have : (1 - x₁ A t) * (w 0 - v₀ A t) + (2 / 3 - x₀ A t) * (w 1 - v₁ A t) ≤
            ((1 - x₁ A t) - (2 / 3 - x₀ A t)) * (w 0 - v₀ A t) := by nlinarith
        nlinarith
  have happrox := continuous_alg1_expected_approx_gt_0385 hP_dom hF_dr
    (fun _ _ ↦ hF_diff.differentiableAt) hF_nonneg hy_stat hxStar_mem (by linarith)
    (S := {θ}) hx0 hx_cont hx_mem (fun A t ht htS ↦ hx_deriv A t ht (by simpa using htS))
    (fun A t ht _ ↦ (hv_mem_and_le A t ht).2) (fun A t ht _ w hw ↦ hv_opt A t ht w hw)
  exact ⟨P, F, y, xStar, x, v, hP_dom, hP_ne, hdiam, hF_smooth, hF_diff, hF_dr, hF_nonneg,
    hnot_mono, hy_stat, hxStar_mem, hopt, by linarith, by linarith, hx0, hx_cont, hx_mem,
    hx_deriv, hv_mem_and_le, hv_opt, happrox⟩

end Papers.arxiv_2307_09616
end
