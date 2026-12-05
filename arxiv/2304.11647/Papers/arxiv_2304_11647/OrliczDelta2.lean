/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Perturbation Method in Orlicz Sequence Spaces", arXiv:2304.11647v1,
   https://arxiv.org/abs/2304.11647, DOI: https://doi.org/10.1007/s11228-024-00715-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11647.OrliczSpaces

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The `Δ₂` Condition at Zero, Well-Posedness of `σ_M`, and Schauder Basis Convergence

This module formalizes the `Δ₂` condition at zero, boundedness and continuity of the modular on
norm balls, Tikhonov well-posedness of `σ_M` at the origin (Lemma 3.1), sublevel diameter decay,
and Schauder basis tail convergence from the second half of Section 3 of H. Topalova and
N. Zlateva, *Perturbation Method in Orlicz Sequence Spaces* (`arXiv:2304.11647v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2304_11647.delta2AtZero_iff_liminf_pos`,
  `Papers.arxiv_2304_11647.exists_ove_t`,
  `Papers.arxiv_2304_11647.exists_delta2_const_on_Icc`,
  `Papers.arxiv_2304_11647.eSigma_two_smul_le_of_norm_le_one`,
  `Papers.arxiv_2304_11647.summable_M_abs_of_delta2AtZero`,
  `Papers.arxiv_2304_11647.bddAbove_sigma_closedBall`,
  `Papers.arxiv_2304_11647.convexOn_sigma_of_delta2AtZero`,
  `Papers.arxiv_2304_11647.continuous_sigma_of_delta2AtZero`,
  `Papers.arxiv_2304_11647.norm_eq_one_iff_sigma_eq_one`: analytic consequences of the `Δ₂`
  condition at zero, boundedness on closed balls, convexity, continuity, and unit-sphere
  characterization.
* `Papers.arxiv_2304_11647.delta2AtZero_iff_tendsto_norm_zero_of_tendsto_eSigma_zero`,
  `Papers.arxiv_2304_11647.delta2AtZero_iff_strong_min_sigma`,
  `Papers.arxiv_2304_11647.nonempty_sigma_sublevel`,
  `Papers.arxiv_2304_11647.isBounded_sigma_sublevel_of_delta2AtZero`,
  `Papers.arxiv_2304_11647.tendsto_diam_sigma_sublevel_zero`: Tikhonov well-posedness
  characterization of `Δ₂` at zero and vanishing sublevel diameter.
* `Papers.arxiv_2304_11647.tendsto_sigma_projComplN_zero`,
  `Papers.arxiv_2304_11647.tendsto_norm_projComplN_zero`,
  `Papers.arxiv_2304_11647.tendsto_partialSum_basisVec`: Schauder basis tail convergence
  under `Δ₂` at zero.

## Source correspondence

Corresponds to the second half of Section 3 (`\label{sec:Orlicz}`, lines 319–416) of
`main.tex` (`arXiv:2304.11647v1`):
* `Δ₂` condition at zero, interval doubling bounds, boundedness on closed
  balls, and unit sphere.
* Lemma 3.1, sublevel diameter limit,
  and Schauder basis tail convergence (lines 410–415).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11647

/-! ### The `Δ₂` Condition at Zero, Ball Bounds, Continuity, and Tikhonov Well-Posedness -/

section Delta2Properties

/-- Liminf characterization of `M.Delta2AtZero`: `M` satisfies `Δ₂` at zero if and only if
`liminf_{t → 0⁺} M(t) / M(2t) > 0`. -/
theorem delta2AtZero_iff_liminf_pos (M : MusielakOrliczSeq.OrliczFun) :
    M.Delta2AtZero ↔
      0 < Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (M t / M (2 * t)))
        (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [MusielakOrliczSeq.OrliczFun.delta2AtZero_iff, Filter.liminf_eq, lt_sSup_iff]
  constructor
  · rintro ⟨η, hη, t₀, ht₀, hbound⟩
    refine ⟨ENNReal.ofReal η⁻¹, ?_, ENNReal.ofReal_pos.2 (inv_pos.2 hη)⟩
    have hmem : Ioo (0 : ℝ) t₀ ∈ nhdsWithin 0 (Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds ht₀)
    filter_upwards [hmem] with t ⟨ht0, htt₀⟩
    have hM2t : 0 < M (2 * t) := M.pos_of_pos (mul_pos two_pos ht0)
    have hle : η⁻¹ ≤ M t / M (2 * t) := by
      rw [le_div_iff₀ hM2t]
      have hmul := mul_le_mul_of_nonneg_left (hbound t ⟨ht0.le, htt₀.le⟩) (inv_nonneg.2 hη.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hmul
    exact ENNReal.ofReal_le_ofReal hle
  · rintro ⟨a, hev, hapos⟩
    set c : ℝ≥0∞ := min a 1
    have hc_pos : 0 < c := lt_min hapos zero_lt_one
    have hc_ne_top : c ≠ ⊤ := (min_le_right a 1).trans_lt ENNReal.one_lt_top |>.ne
    set r : ℝ := c.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨r⁻¹, inv_pos.2 hr_pos, δ / 2, half_pos hδ, fun t ⟨ht0, htle⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
        refine ⟨?_, htpos⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
        exact htle.trans_lt (half_lt_self hδ)
      have hle_enn : ENNReal.ofReal r ≤ ENNReal.ofReal (M t / M (2 * t)) := by
        rw [ENNReal.ofReal_toReal hc_ne_top]
        exact (min_le_left a 1).trans (hsub ht_mem)
      have hM2t : 0 < M (2 * t) := M.pos_of_pos (mul_pos two_pos htpos)
      have hle_div : r ≤ M t / M (2 * t) :=
        (ENNReal.ofReal_le_ofReal_iff (div_nonneg (M.nonneg htpos.le) hM2t.le)).1 hle_enn
      have hmul := (le_div_iff₀ hM2t).1 hle_div
      calc M (2 * t) = r⁻¹ * (r * M (2 * t)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        _ ≤ r⁻¹ * M t := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hr_pos.le)

/-- For every non-degenerate Orlicz function `M`, there exists `t_bar > 1` with `M t_bar > 1`. -/
theorem exists_ove_t (M : MusielakOrliczSeq.OrliczFun) :
    ∃ t_bar : ℝ, 1 < t_bar ∧ 1 < M t_bar := by
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.1 M.tendsto_atTop 2
  refine ⟨max 2 T, by linarith [le_max_left (2 : ℝ) T], ?_⟩
  linarith [hT (max 2 T) (le_max_right 2 T)]

/-- Under `M.Delta2AtZero`, on any interval `[0, t_bar]` (`1 < t_bar` with `1 < M t_bar`), there
exists `C ∈ (0, 1)` such that `C * M (2 * t) ≤ M t` for all `t ∈ [0, t_bar]`. -/
theorem exists_delta2_const_on_Icc {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    {t_bar : ℝ} (ht_bar : 1 < t_bar) (hMt : 1 < M t_bar) :
    ∃ C ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 t_bar, C * M (2 * t) ≤ M t := by
  obtain ⟨η, hη, t₀, ht₀, hbound⟩ := hM
  have ht_pos : 0 < t_bar := zero_lt_one.trans ht_bar
  set s : ℝ := min t₀ t_bar
  have hs_pos : 0 < s := lt_min ht₀ ht_pos
  have hMs_pos : 0 < M s := M.pos_of_pos hs_pos
  have hM2tb_pos : 0 < M (2 * t_bar) :=
    (zero_lt_one.trans hMt).trans_le
      (M.monotoneOn ht_pos.le (mul_nonneg two_pos.le ht_pos.le) (by linarith))
  set C : ℝ := min (1 / 2) (min η⁻¹ (M s / M (2 * t_bar)))
  have hC_pos : 0 < C := lt_min (by norm_num) (lt_min (inv_pos.2 hη) (div_pos hMs_pos hM2tb_pos))
  have hC_lt1 : C < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨C, ⟨hC_pos, hC_lt1⟩, fun t ⟨ht0, htle⟩ ↦ ?_⟩
  rcases le_or_gt t s with hts | hts
  · have ht_t₀ : t ≤ t₀ := hts.trans (min_le_left _ _)
    have hC_le : C ≤ η⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    calc C * M (2 * t) ≤ η⁻¹ * M (2 * t) :=
          mul_le_mul_of_nonneg_right hC_le (M.nonneg (mul_nonneg two_pos.le ht0))
      _ ≤ η⁻¹ * (η * M t) :=
          mul_le_mul_of_nonneg_left (hbound t ⟨ht0, ht_t₀⟩) (inv_nonneg.2 hη.le)
      _ = M t := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
  · have hC_le : C ≤ M s / M (2 * t_bar) := (min_le_right _ _).trans (min_le_right _ _)
    have h2t_le : M (2 * t) ≤ M (2 * t_bar) :=
      M.monotoneOn (mul_nonneg two_pos.le ht0) (mul_nonneg two_pos.le ht_pos.le) (by linarith)
    have hMs_le : M s ≤ M t := M.monotoneOn hs_pos.le ht0 hts.le
    calc C * M (2 * t) ≤ (M s / M (2 * t_bar)) * M (2 * t_bar) :=
          mul_le_mul hC_le h2t_le (M.nonneg (mul_nonneg two_pos.le ht0))
            (div_nonneg hMs_pos.le hM2tb_pos.le)
      _ = M s := div_mul_cancel₀ (M s) hM2tb_pos.ne'
      _ ≤ M t := hMs_le

/-- Unit-ball modular doubling inequality: if `1 < t_bar`, `1 < M t_bar`, and
`C * M (2 * t) ≤ M t` on `[0, t_bar]` with `C ≥ 0`, then for every `x` in the closed unit ball
`‖x‖ ≤ 1`, `ENNReal.ofReal C * eSigma M ((2 : ℝ) • x) ≤ eSigma M x`. -/
theorem eSigma_two_smul_le_of_norm_le_one {M : MusielakOrliczSeq.OrliczFun}
    {t_bar C : ℝ} (ht_bar : 1 < t_bar) (hMt : 1 < M t_bar) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Set.Icc 0 t_bar, C * M (2 * t) ≤ M t)
    {x : OrliczSeqSpace M} (hx : ‖x‖ ≤ 1) :
    ENNReal.ofReal C * eSigma M ((2 : ℝ) • x) ≤ eSigma M x := by
  have he1 : eSigma M x ≤ 1 := (norm_le_one_iff_eSigma_le_one x).1 hx
  rw [eSigma_eq_tsum, eSigma_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  have hterm_le1 : ENNReal.ofReal (M |x n|) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (le_tsum (fun k : ℕ ↦ ENNReal.ofReal (M |x k|)) n).trans
      (by rwa [← eSigma_eq_tsum])
  have hMxn_le1 : M |x n| ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hterm_le1
  have hxn_le_tb : |x n| ≤ t_bar := by
    by_contra hgt
    push Not at hgt
    have hlt := M.strictMonoOn (zero_lt_one.trans ht_bar).le (abs_nonneg _) hgt
    linarith
  have h2 : |((2 : ℝ) • (x : ℕ → ℝ)) n| = 2 * |x n| := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos two_pos]
  rw [h2, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (hC |x n| ⟨abs_nonneg _, hxn_le_tb⟩)

/-- Under `M.Delta2AtZero`, `n ↦ M |x n|` is summable for every `x : OrliczSeqSpace M`. -/
theorem summable_M_abs_of_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (x : OrliczSeqSpace M) :
    Summable fun n : ℕ ↦ M |x n| := by
  have heq := (MusielakOrliczSeq.small_eq_large_const_iff_delta2AtZero (ι := ℕ) (𝕜 := ℝ) M).2 hM
  have hx_large : (x : ℕ → ℝ) ∈ MusielakOrliczSeq.largeModularSeqSubmodule (fun _ : ℕ ↦ M) ℝ :=
    x.memLargeModularSeq
  rw [← heq, MusielakOrliczSeq.mem_smallModularSeqSubmodule_iff] at hx_large
  have hclass := hx_large.mem_modularSeqClass
  rw [MusielakOrliczSeq.mem_modularSeqClass_iff_summable] at hclass
  simpa [Real.norm_eq_abs] using hclass

/-- Under `M.Delta2AtZero`, `eSigma M x = ENNReal.ofReal (sigma M x)` for every
`x : OrliczSeqSpace M`. -/
theorem eSigma_eq_ofReal_sigma_of_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (x : OrliczSeqSpace M) :
    eSigma M x = ENNReal.ofReal (sigma M x) :=
  eSigma_eq_ofReal_sigma (summable_M_abs_of_delta2AtZero hM x)

private lemma iter_delta2_div_two_pow {M : MusielakOrliczSeq.OrliczFun} {t_bar C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Set.Icc 0 t_bar, C * M (2 * t) ≤ M t) :
    ∀ (m : ℕ) {s : ℝ}, s ∈ Set.Icc 0 t_bar → C ^ m * M s ≤ M (s / (2 : ℝ) ^ m) := by
  intro m
  induction m with
  | zero =>
    intro s _
    simp
  | succ m ih =>
    intro s ⟨hs0, hst⟩
    have hs2 : s / 2 ∈ Set.Icc 0 t_bar := ⟨by positivity, by linarith⟩
    have hstep1 : C ^ m * M (s / 2) ≤ M ((s / 2) / (2 : ℝ) ^ m) := ih hs2
    have hstep2 : C * M s ≤ M (s / 2) := by
      simpa [mul_div_cancel₀ s (two_ne_zero' ℝ)] using hC (s / 2) hs2
    calc C ^ (m + 1) * M s = C ^ m * (C * M s) := by rw [pow_succ]; ring
      _ ≤ C ^ m * M (s / 2) := mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hC0 m)
      _ ≤ M ((s / 2) / (2 : ℝ) ^ m) := hstep1
      _ = M (s / (2 : ℝ) ^ (m + 1)) := by rw [div_div, pow_succ']

/-- Under `M.Delta2AtZero`, the real modular `sigma M` is bounded above on every closed ball
`Metric.closedBall 0 K` in `OrliczSeqSpace M`. -/
theorem bddAbove_sigma_closedBall {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (K : ℝ) :
    BddAbove ((fun x : OrliczSeqSpace M ↦ sigma M x) '' Metric.closedBall 0 K) := by
  obtain ⟨t_bar, ht_bar, hMt⟩ := exists_ove_t M
  have ht_pos : 0 < t_bar := zero_lt_one.trans ht_bar
  obtain ⟨C, hC_mem, hC⟩ := exists_delta2_const_on_Icc hM ht_bar hMt
  have hC_pos : 0 < C := hC_mem.1
  obtain ⟨m, hmK⟩ : ∃ m : ℕ, K ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt K
    exact ⟨m, hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hMdiv_pos : 0 < M (t_bar / (2 : ℝ) ^ m) := M.pos_of_pos (div_pos ht_pos hpow_pos)
  set B : ℝ := M ((2 : ℝ) ^ m * t_bar) / M (t_bar / (2 : ℝ) ^ m) + C⁻¹ ^ m
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx_ball, rfl⟩
  have hx_norm : ‖x‖ ≤ (2 : ℝ) ^ m := (mem_closedBall_zero_iff.1 hx_ball).trans hmK
  set y : OrliczSeqSpace M := (((2 : ℝ) ^ m)⁻¹ : ℝ) • x
  have hy_norm : ‖y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpow_pos.le)]
    exact (inv_mul_le_iff₀ hpow_pos).2 (hx_norm.trans_eq (mul_one _).symm)
  have hy_sum : Summable fun n : ℕ ↦ M |y n| := summable_M_abs_of_delta2AtZero hM y
  have hy_sigma : sigma M y ≤ 1 := by
    have he := (norm_le_one_iff_eSigma_le_one y).1 hy_norm
    rw [eSigma_eq_ofReal_sigma hy_sum, ← ENNReal.ofReal_one] at he
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 he
  have hy_coord : ∀ n : ℕ, |y n| = |x n| / (2 : ℝ) ^ m := fun n ↦ by
    rw [MusielakOrliczSeq.LargeModularSeq.coe_smul, abs_mul, abs_inv, abs_of_pos hpow_pos,
      inv_mul_eq_div]
  have hxn_bound : ∀ n : ℕ, |x n| ≤ (2 : ℝ) ^ m * t_bar := fun n ↦ by
    have hMy_le1 : M |y n| ≤ 1 :=
      (hy_sum.le_tsum n fun k _ ↦ M.nonneg (abs_nonneg _)).trans hy_sigma
    have hyn_le : |y n| ≤ t_bar := by
      by_contra hgt
      push Not at hgt
      linarith [M.strictMonoOn ht_pos.le (abs_nonneg _) hgt]
    rw [hy_coord] at hyn_le
    linarith [(div_le_iff₀ hpow_pos).1 hyn_le]
  have hx_sum : Summable fun n : ℕ ↦ M |x n| := summable_M_abs_of_delta2AtZero hM x
  refine hx_sum.tsum_le_of_sum_le fun F ↦ ?_
  rw [← F.sum_filter_add_sum_filter_not (fun n ↦ t_bar ≤ |x n|)]
  set F₁ := F.filter (fun n ↦ t_bar ≤ |x n|)
  set F₂ := F.filter (fun n ↦ ¬ t_bar ≤ |x n|)
  -- Bound on `F₁`: coordinates with `t_bar ≤ |x n|`.
  have hcard_le : (F₁.card : ℝ) * M (t_bar / (2 : ℝ) ^ m) ≤ 1 := by
    calc (F₁.card : ℝ) * M (t_bar / (2 : ℝ) ^ m)
        = ∑ _n ∈ F₁, M (t_bar / (2 : ℝ) ^ m) := by simp
      _ ≤ ∑ n ∈ F₁, M |y n| := Finset.sum_le_sum fun n hn ↦ by
          rw [hy_coord]
          exact M.monotoneOn (div_pos ht_pos hpow_pos).le (div_nonneg (abs_nonneg _) hpow_pos.le)
            (div_le_div_of_nonneg_right (Finset.mem_filter.1 hn).2 hpow_pos.le)
      _ ≤ sigma M y := (hy_sum.sum_le_tsum F₁ fun k _ ↦ M.nonneg (abs_nonneg _))
      _ ≤ 1 := hy_sigma
  have hF₁ : ∑ n ∈ F₁, M |x n| ≤ M ((2 : ℝ) ^ m * t_bar) / M (t_bar / (2 : ℝ) ^ m) := by
    calc ∑ n ∈ F₁, M |x n|
        ≤ ∑ _n ∈ F₁, M ((2 : ℝ) ^ m * t_bar) := Finset.sum_le_sum fun n _ ↦
          M.monotoneOn (abs_nonneg _) (mul_nonneg hpow_pos.le ht_pos.le) (hxn_bound n)
      _ = (F₁.card : ℝ) * M ((2 : ℝ) ^ m * t_bar) := by simp
      _ ≤ (1 / M (t_bar / (2 : ℝ) ^ m)) * M ((2 : ℝ) ^ m * t_bar) :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hMdiv_pos).2 hcard_le)
            (M.nonneg (mul_nonneg hpow_pos.le ht_pos.le))
      _ = M ((2 : ℝ) ^ m * t_bar) / M (t_bar / (2 : ℝ) ^ m) := one_div_mul_eq_div _ _
  -- Bound on `F₂`: coordinates with `|x n| < t_bar`.
  have hF₂_mul : C ^ m * ∑ n ∈ F₂, M |x n| ≤ 1 := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ F₂, C ^ m * M |x n|
        ≤ ∑ n ∈ F₂, M (|x n| / (2 : ℝ) ^ m) := Finset.sum_le_sum fun n hn ↦ by
          have hlt : |x n| < t_bar := not_le.1 (Finset.mem_filter.1 hn).2
          exact iter_delta2_div_two_pow hC_pos.le hC m ⟨abs_nonneg _, hlt.le⟩
      _ = ∑ n ∈ F₂, M |y n| := Finset.sum_congr rfl fun n _ ↦ by rw [hy_coord]
      _ ≤ sigma M y := hy_sum.sum_le_tsum F₂ fun k _ ↦ M.nonneg (abs_nonneg _)
      _ ≤ 1 := hy_sigma
  have hF₂ : ∑ n ∈ F₂, M |x n| ≤ C⁻¹ ^ m := by
    have hCm_pos : 0 < C ^ m := pow_pos hC_pos m
    calc ∑ n ∈ F₂, M |x n| = (C ^ m)⁻¹ * (C ^ m * ∑ n ∈ F₂, M |x n|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hCm_pos.ne', one_mul]
      _ ≤ (C ^ m)⁻¹ * 1 := mul_le_mul_of_nonneg_left hF₂_mul (inv_nonneg.2 hCm_pos.le)
      _ = C⁻¹ ^ m := by rw [mul_one, inv_pow]
  exact add_le_add hF₁ hF₂

/-- Under `M.Delta2AtZero`, the real modular `sigma M` is convex on `OrliczSeqSpace M`. -/
theorem convexOn_sigma_of_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) :
    ConvexOn ℝ Set.univ (fun x : OrliczSeqSpace M ↦ sigma M x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx := summable_M_abs_of_delta2AtZero hM x
  have hy := summable_M_abs_of_delta2AtZero hM y
  have hxy := summable_M_abs_of_delta2AtZero hM (a • x + b • y)
  have hdom : Summable fun n : ℕ ↦ a * M |x n| + b * M |y n| :=
    (hx.mul_left a).add (hy.mul_left b)
  calc sigma M (a • x + b • y)
      ≤ ∑' n : ℕ, (a * M |x n| + b * M |y n|) := by
        refine hxy.tsum_le_tsum (fun n ↦ ?_) hdom
        have htri : |(a • x + b • y) n| ≤ a * |x n| + b * |y n| := by
          simpa [MusielakOrliczSeq.LargeModularSeq.coe_add,
            MusielakOrliczSeq.LargeModularSeq.coe_smul, abs_mul, abs_of_nonneg ha,
            abs_of_nonneg hb] using abs_add_le (a * x n) (b * y n)
        have hnonneg : 0 ≤ a * |x n| + b * |y n| := by positivity
        exact (M.monotoneOn (abs_nonneg _) hnonneg htri).trans
          (M.convex_comb_le ha hb hab (abs_nonneg _) (abs_nonneg _))
    _ = a * sigma M x + b * sigma M y := by
        rw [(hx.mul_left a).tsum_add (hy.mul_left b), tsum_mul_left, tsum_mul_left,
          sigma_def, sigma_def]

/-- Under `M.Delta2AtZero`, the real modular `sigma M` is continuous on `OrliczSeqSpace M`. -/
theorem continuous_sigma_of_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) :
    Continuous (fun x : OrliczSeqSpace M ↦ sigma M x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set K : ℝ := ‖x₀‖ + 1
  obtain ⟨B₀, hB₀⟩ := bddAbove_sigma_closedBall hM (K + 1)
  set B : ℝ := max 1 B₀
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left 1 B₀)
  have hB_bound : ∀ z : OrliczSeqSpace M, ‖z‖ ≤ K + 1 → sigma M z ≤ B := fun z hz ↦
    (hB₀ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩).trans (le_max_right 1 B₀)
  have hconv := convexOn_sigma_of_delta2AtZero hM
  -- One-sided Lipschitz bound on `closedBall 0 K`.
  have hsub_le : ∀ u v : OrliczSeqSpace M, ‖u‖ ≤ K → ‖v‖ ≤ K →
      sigma M v - sigma M u ≤ B * ‖v - u‖ := by
    intro u v hu hv
    set d : ℝ := ‖v - u‖ with hd_def
    rcases eq_or_lt_of_le (norm_nonneg (v - u)) with hd0 | hdpos
    · have hvu : v = u := sub_eq_zero.1 (norm_eq_zero.1 hd0.symm)
      rw [hvu, sub_self]
      exact mul_nonneg hB_pos.le (norm_nonneg _)
    · rcases le_or_gt d 1 with hd1 | hd1
      · set z : OrliczSeqSpace M := u + d⁻¹ • (v - u)
        have hdne : d ≠ 0 := (hd_def ▸ hdpos).ne'
        have hz_norm : ‖z‖ ≤ K + 1 := by
          calc ‖z‖ ≤ ‖u‖ + ‖d⁻¹ • (v - u)‖ := norm_add_le _ _
            _ = ‖u‖ + d⁻¹ * d := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdpos.le), ← hd_def]
            _ = ‖u‖ + 1 := by rw [inv_mul_cancel₀ hdne]
            _ ≤ K + 1 := by linarith
        have hv_eq : (1 - d) • u + d • z = v :=
          DFunLike.ext _ _ fun n ↦ by
            simp only [z, MusielakOrliczSeq.LargeModularSeq.coe_add,
              MusielakOrliczSeq.LargeModularSeq.coe_smul,
              MusielakOrliczSeq.LargeModularSeq.coe_sub]
            field_simp [hdne]
            ring
        have hcomb := hconv.2 (mem_univ u) (mem_univ z) (sub_nonneg.2 hd1) (hd_def ▸ hdpos.le)
          (sub_add_cancel 1 d)
        rw [hv_eq] at hcomb
        simp only [smul_eq_mul] at hcomb
        have hz_le : sigma M z ≤ B := hB_bound z hz_norm
        have hu_nonneg : 0 ≤ sigma M u := sigma_nonneg M u
        calc sigma M v - sigma M u ≤ d * (sigma M z - sigma M u) := by linarith
          _ ≤ d * B := mul_le_mul_of_nonneg_left (by linarith) (hd_def ▸ hdpos.le)
          _ = B * d := mul_comm d B
      · have hv_le : sigma M v ≤ B := hB_bound v (by linarith)
        have hu_nonneg : 0 ≤ sigma M u := sigma_nonneg M u
        calc sigma M v - sigma M u ≤ B := by linarith
          _ ≤ B * d := le_mul_of_one_le_right hB_pos.le hd1.le
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (2 * B)), lt_min zero_lt_one (div_pos hε (by positivity)), fun x hx ↦ ?_⟩
  have hx_lt1 : dist x x₀ < 1 := hx.trans_le (min_le_left _ _)
  have hx_ltB : dist x x₀ < ε / (2 * B) := hx.trans_le (min_le_right _ _)
  have hx_K : ‖x‖ ≤ K := by
    have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      simpa using norm_add_le x₀ (x - x₀)
    rw [dist_eq_norm] at hx_lt1
    linarith
  have hx₀_K : ‖x₀‖ ≤ K := by linarith
  have habs : |sigma M x - sigma M x₀| ≤ B * ‖x - x₀‖ := by
    rw [abs_sub_le_iff]
    exact ⟨hsub_le x₀ x hx₀_K hx_K,
      (hsub_le x x₀ hx_K hx₀_K).trans_eq (by rw [norm_sub_rev])⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hx_ltB
  calc |sigma M x - sigma M x₀| ≤ B * ‖x - x₀‖ := habs
    _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hx_ltB hB_pos
    _ = ε / 2 := by field_simp [hB_pos.ne']
    _ < ε := half_lt_self hε

/-- Unit-sphere characterization under `M.Delta2AtZero`: `‖x‖ = 1 ↔ sigma M x = 1`. -/
theorem norm_eq_one_iff_sigma_eq_one {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (x : OrliczSeqSpace M) :
    ‖x‖ = 1 ↔ sigma M x = 1 := by
  constructor
  · intro hx
    have hle1 : sigma M x ≤ 1 := by
      have he := eSigma_le_norm_of_norm_le_one hx.le
      rw [eSigma_eq_ofReal_sigma_of_delta2AtZero hM x, hx] at he
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 he
    refine le_antisymm hle1 ?_
    by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun s : ℝ ↦ sigma M ((s • x : OrliczSeqSpace M))) :=
      (continuous_sigma_of_delta2AtZero hM).comp (continuous_id.smul continuous_const)
    have hev : ∀ᶠ s : ℝ in nhds 1, sigma M ((s • x : OrliczSeqSpace M)) < 1 :=
      hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using hlt))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set t : ℝ := 1 + δ / 2 with ht_def
    have ht_gt1 : 1 < t := by linarith
    have ht_dist : dist t 1 < δ := by
      rw [Real.dist_eq, show t - 1 = δ / 2 by linarith, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hst : sigma M ((t • x : OrliczSeqSpace M)) ≤ 1 := (hball ht_dist).le
    have het : eSigma M ((t • x : OrliczSeqSpace M)) ≤ 1 := by
      rw [eSigma_eq_ofReal_sigma_of_delta2AtZero hM (t • x), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hst
    have hnorm_t : ‖t • x‖ ≤ 1 := (norm_le_one_iff_eSigma_le_one (t • x)).2 het
    rw [norm_smul, Real.norm_of_nonneg (zero_lt_one.trans ht_gt1).le, hx, mul_one] at hnorm_t
    linarith
  · intro hs
    have he1 : eSigma M x = 1 := by
      rw [eSigma_eq_ofReal_sigma_of_delta2AtZero hM x, hs, ENNReal.ofReal_one]
    have hle1 : ‖x‖ ≤ 1 := (norm_le_one_iff_eSigma_le_one x).2 he1.le
    have hge1 : 1 ≤ ‖x‖ := by
      have he := eSigma_le_norm_of_norm_le_one hle1
      rw [he1, ← ENNReal.ofReal_one] at he
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)).1 he
    exact le_antisymm hle1 hge1

/-- For every `t ≥ 0`, the sublevel set `{x : OrliczSeqSpace M | sigma M x ≤ t}` is nonempty. -/
theorem nonempty_sigma_sublevel {M : MusielakOrliczSeq.OrliczFun} {t : ℝ} (ht : 0 ≤ t) :
    {x : OrliczSeqSpace M | sigma M x ≤ t}.Nonempty := by
  refine ⟨0, ?_⟩
  have h0 : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl
  simp [h0, ht]

/-- Under `M.Delta2AtZero`, every sublevel set `{x : OrliczSeqSpace M | sigma M x ≤ t}` is
bounded in `OrliczSeqSpace M`. -/
theorem isBounded_sigma_sublevel_of_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (t : ℝ) :
    Bornology.IsBounded {x : OrliczSeqSpace M | sigma M x ≤ t} := by
  refine (Metric.isBounded_closedBall (x := (0 : OrliczSeqSpace M)) (r := max 1 t)).subset ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  rcases le_or_gt ‖x‖ 1 with hle1 | hgt1
  · exact hle1.trans (le_max_left 1 t)
  · have he := norm_le_eSigma_of_one_lt_norm hgt1
    rw [eSigma_eq_ofReal_sigma_of_delta2AtZero hM x] at he
    have hle_sig : ‖x‖ ≤ sigma M x :=
      (ENNReal.ofReal_le_ofReal_iff (sigma_nonneg M x)).1 he
    exact (hle_sig.trans hx).trans (le_max_right 1 t)

private lemma exists_sublevel_ball_bound_of_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) :
    ∃ C ∈ Set.Ioo (0 : ℝ) 1, ∀ (m : ℕ) (y : OrliczSeqSpace M),
      sigma M y < C ^ m → ‖y‖ ≤ (2 : ℝ)⁻¹ ^ m := by
  obtain ⟨t_bar, ht_bar, hMt⟩ := exists_ove_t M
  obtain ⟨C, hC_mem, hC⟩ := exists_delta2_const_on_Icc hM ht_bar hMt
  have hC_pos : 0 < C := hC_mem.1
  have hball_step : ∀ z : OrliczSeqSpace M, ‖z‖ ≤ 1 →
      C * sigma M (((2 : ℝ) • z : OrliczSeqSpace M)) ≤ sigma M z := by
    intro z hz
    have he := eSigma_two_smul_le_of_norm_le_one ht_bar hMt hC_pos.le hC hz
    have hcoe : (((2 : ℝ) • z : OrliczSeqSpace M) : ℕ → ℝ) = (2 : ℝ) • (z : ℕ → ℝ) := rfl
    rw [← hcoe, eSigma_eq_ofReal_sigma_of_delta2AtZero hM ((2 : ℝ) • z),
      eSigma_eq_ofReal_sigma_of_delta2AtZero hM z, ← ENNReal.ofReal_mul hC_pos.le] at he
    exact (ENNReal.ofReal_le_ofReal_iff (sigma_nonneg M z)).1 he
  have hiter : ∀ (m : ℕ) (w : OrliczSeqSpace M), ‖w‖ ≤ 1 →
      C ^ m * sigma M w ≤ sigma M (((((2 : ℝ) ^ m)⁻¹ : ℝ) • w : OrliczSeqSpace M)) := by
    intro m
    induction m with
    | zero =>
      intro w _
      simp
    | succ m ih =>
      intro w hw
      set z : OrliczSeqSpace M := (((2 : ℝ) ^ (m + 1))⁻¹ : ℝ) • w
      have hz_norm : ‖z‖ ≤ 1 := by
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast Nat.one_le_two_pow
        have hinv_le1 : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge1
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ((2 : ℝ) ^ (m + 1))⁻¹ * ‖w‖ ≤ 1 * 1 :=
              mul_le_mul hinv_le1 hw (norm_nonneg w) zero_le_one
          _ = 1 := one_mul 1
      have h2z : ((2 : ℝ) • z : OrliczSeqSpace M) = (((2 : ℝ) ^ m)⁻¹ : ℝ) • w := by
        simp only [z, smul_smul, pow_succ', mul_inv]
        congr 1
        field_simp
      calc C ^ (m + 1) * sigma M w = C * (C ^ m * sigma M w) := by rw [pow_succ']; ring
        _ ≤ C * sigma M (((((2 : ℝ) ^ m)⁻¹ : ℝ) • w : OrliczSeqSpace M)) :=
            mul_le_mul_of_nonneg_left (ih w hw) hC_pos.le
        _ = C * sigma M (((2 : ℝ) • z : OrliczSeqSpace M)) := by rw [h2z]
        _ ≤ sigma M z := hball_step z hz_norm
  refine ⟨C, hC_mem, fun m y hy_lt ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hy_pos : 0 < ‖y‖ := (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m).trans hgt
  set w : OrliczSeqSpace M := (‖y‖⁻¹ : ℝ) • y
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hw_sig : sigma M w = 1 := (norm_eq_one_iff_sigma_eq_one hM w).1 hw_norm
  have hstep := hiter m w hw_norm.le
  rw [hw_sig, mul_one] at hstep
  have hscale_lt1 : ((2 : ℝ) ^ m * ‖y‖)⁻¹ < 1 := by
    have hmul_gt1 : 1 < (2 : ℝ) ^ m * ‖y‖ := by
      have hmul := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
      rwa [← mul_pow, mul_inv_cancel₀ (two_ne_zero' ℝ), one_pow] at hmul
    exact inv_lt_one_of_one_lt₀ hmul_gt1
  set u : OrliczSeqSpace M := (((2 : ℝ) ^ m)⁻¹ : ℝ) • w
  have hmono : sigma M u ≤ sigma M y := by
    refine (summable_M_abs_of_delta2AtZero hM u).tsum_le_tsum (fun n ↦ ?_)
      (summable_M_abs_of_delta2AtZero hM y)
    have hpos : 0 < ((2 : ℝ) ^ m * ‖y‖)⁻¹ := inv_pos.2 (mul_pos (by positivity) hy_pos)
    have hcoord : |u n| = ((2 : ℝ) ^ m * ‖y‖)⁻¹ * |y n| := by
      simp only [u, w, smul_smul, ← mul_inv, MusielakOrliczSeq.LargeModularSeq.coe_smul,
        abs_mul, abs_of_pos hpos]
    rw [hcoord]
    exact M.monotoneOn (mul_nonneg hpos.le (abs_nonneg _)) (abs_nonneg _)
      (mul_le_of_le_one_left (abs_nonneg _) hscale_lt1.le)
  linarith [hstep.trans hmono]

/-- Under `M.Delta2AtZero`, the diameter of `{x : OrliczSeqSpace M | sigma M x ≤ t}`
tends to `0` as `t → 0⁺`. -/
theorem tendsto_diam_sigma_sublevel_zero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) :
    Filter.Tendsto (fun t : ℝ ↦ Metric.diam {x : OrliczSeqSpace M | sigma M x ≤ t})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC_mem, hbound⟩ := exists_sublevel_ball_bound_of_delta2AtZero hM
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hgeom : Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hgeom ε hε
  have hm_lt : 2 * (2 : ℝ)⁻¹ ^ m < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ m)]
      using hm m le_rfl
  refine ⟨C ^ m, pow_pos hC_mem.1 m, fun t ht_pos ht_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have hsub : {x : OrliczSeqSpace M | sigma M x ≤ t} ⊆
      Metric.closedBall (0 : OrliczSeqSpace M) ((2 : ℝ)⁻¹ ^ m) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact hbound m x (hx.trans_lt ht_dist)
  have hdiam_le : Metric.diam {x : OrliczSeqSpace M | sigma M x ≤ t} ≤ 2 * (2 : ℝ)⁻¹ ^ m :=
    (Metric.diam_mono hsub Metric.isBounded_closedBall).trans
      (Metric.diam_closedBall (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  exact hdiam_le.trans_lt hm_lt

private lemma exists_seq_counterexample_of_not_delta2AtZero {M : MusielakOrliczSeq.OrliczFun}
    (hnot : ¬ M.Delta2AtZero) :
    ∃ x : ℕ → OrliczSeqSpace M,
      (∀ k, eSigma M (x k) < ⊤) ∧
      Filter.Tendsto (fun k ↦ sigma M (x k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ eSigma M (x k)) Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun k ↦ ‖x k‖) Filter.atTop (nhds 0) := by
  rw [MusielakOrliczSeq.OrliczFun.delta2AtZero_iff] at hnot
  push Not at hnot
  have hinv_pos : 0 < M.inv (1 / 2) := M.inv_pos_of_pos (by norm_num)
  have hpick : ∀ k : ℕ, ∃ t ∈ Icc (0 : ℝ) (min (1 / ((k : ℝ) + 2)) (M.inv (1 / 2) / 2)),
      ((k : ℝ) + 1) * M t < M (2 * t) := fun k ↦
    hnot ((k : ℝ) + 1) (by positivity) _ (lt_min (by positivity) (half_pos hinv_pos))
  choose t ht_mem ht_gt using hpick
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by
    refine lt_of_le_of_ne (ht_mem k).1 fun h0 ↦ ?_
    have hgt := ht_gt k
    simp [← h0] at hgt
  have hM2t_pos : ∀ k, 0 < M (2 * t k) := fun k ↦ M.pos_of_pos (mul_pos two_pos (ht_pos k))
  have hM2t_le_half : ∀ k, M (2 * t k) ≤ 1 / 2 := fun k ↦ by
    have h2t : 2 * t k ≤ M.inv (1 / 2) := by
      linarith [(ht_mem k).2.trans (min_le_right _ _)]
    exact (M.le_inv_iff (by norm_num) (mul_nonneg two_pos.le (ht_pos k).le)).1 h2t
  let ik : ℕ → ℕ := fun k ↦ ⌊(M (2 * t k))⁻¹⌋₊
  let x : ℕ → OrliczSeqSpace M := fun k ↦ ∑ i ∈ Finset.range (ik k), t k • basisVec M i
  have hx_coord : ∀ k n, x k n = if n < ik k then t k else 0 := fun k n ↦ by
    simp [x, MusielakOrliczSeq.LargeModularSeq.coe_sum, Finset.mem_range]
  have hx_sum : ∀ k, Summable fun n : ℕ ↦ M |x k n| := fun k ↦ by
    refine summable_of_ne_finset_zero (s := Finset.range (ik k)) fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    simp [hx_coord, hn]
  have hx_sig : ∀ k, sigma M (x k) = (ik k : ℝ) * M (t k) := fun k ↦ by
    rw [sigma_def, tsum_eq_sum (s := Finset.range (ik k))]
    · simp_rw [hx_coord]
      have hcongr : ∑ n ∈ Finset.range (ik k), M |(if n < ik k then t k else 0)| =
          ∑ _n ∈ Finset.range (ik k), M (t k) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [ite_eq_left (Finset.mem_range.1 hn), abs_of_pos (ht_pos k)]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [hx_coord, hn]
  have hsig_tend : Tendsto (fun k ↦ sigma M (x k)) atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ sigma_nonneg M (x k)) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hx_sig k]
    have hik_le : (ik k : ℝ) ≤ (M (2 * t k))⁻¹ :=
      Nat.floor_le (inv_nonneg.2 (hM2t_pos k).le)
    have hMt_le : M (t k) ≤ M (2 * t k) / ((k : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).2 (by linarith [ht_gt k])
    calc (ik k : ℝ) * M (t k)
        ≤ (M (2 * t k))⁻¹ * (M (2 * t k) / ((k : ℝ) + 1)) :=
          mul_le_mul hik_le hMt_le (M.nonneg (ht_pos k).le) (inv_nonneg.2 (hM2t_pos k).le)
      _ = 1 / ((k : ℝ) + 1) := by field_simp [(hM2t_pos k).ne']
  have hesig_tend : Tendsto (fun k ↦ eSigma M (x k)) atTop (nhds 0) := by
    have hcont : Tendsto (fun k ↦ ENNReal.ofReal (sigma M (x k))) atTop
        (nhds (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsig_tend
    rw [ENNReal.ofReal_zero] at hcont
    exact hcont.congr fun k ↦ (eSigma_eq_ofReal_sigma (hx_sum k)).symm
  have hnorm_lb : ∀ k, (1 / 4 : ℝ) ≤ ‖x k‖ := fun k ↦ by
    set x2 : OrliczSeqSpace M := (2 : ℝ) • x k
    have h2_sum : Summable fun n : ℕ ↦ M |x2 n| := by
      refine summable_of_ne_finset_zero (s := Finset.range (ik k)) fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      simp [x2, hx_coord, hn]
    have h2_sig : sigma M x2 = (ik k : ℝ) * M (2 * t k) := by
      rw [sigma_def, tsum_eq_sum (s := Finset.range (ik k))]
      · have hcongr : ∑ n ∈ Finset.range (ik k), M |x2 n| =
            ∑ _n ∈ Finset.range (ik k), M (2 * t k) :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [MusielakOrliczSeq.LargeModularSeq.coe_smul, hx_coord,
              ite_eq_left (Finset.mem_range.1 hn), abs_mul, abs_of_pos two_pos,
              abs_of_pos (ht_pos k)]
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro n hn
        rw [Finset.mem_range] at hn
        simp [x2, hx_coord, hn]
    have h2_le1 : sigma M x2 ≤ 1 := by
      rw [h2_sig]
      calc (ik k : ℝ) * M (2 * t k) ≤ (M (2 * t k))⁻¹ * M (2 * t k) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.2 (hM2t_pos k).le))
              (hM2t_pos k).le
        _ = 1 := inv_mul_cancel₀ (hM2t_pos k).ne'
    have h2_norm_le1 : ‖x2‖ ≤ 1 := by
      rw [norm_le_one_iff_eSigma_le_one, eSigma_eq_ofReal_sigma h2_sum, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h2_le1
    have h2_sig_le_norm : sigma M x2 ≤ 2 * ‖x k‖ := by
      have he := eSigma_le_norm_of_norm_le_one h2_norm_le1
      rw [eSigma_eq_ofReal_sigma h2_sum, show ‖x2‖ = 2 * ‖x k‖ by
        rw [norm_smul, Real.norm_of_nonneg two_pos.le]] at he
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he
    have h2_sig_gt : 1 / 2 ≤ sigma M x2 := by
      rw [h2_sig]
      have hlt : (M (2 * t k))⁻¹ - 1 < (ik k : ℝ) := by
        linarith [Nat.lt_floor_add_one ((M (2 * t k))⁻¹)]
      have hmul := mul_lt_mul_of_pos_right hlt (hM2t_pos k)
      rw [sub_mul, inv_mul_cancel₀ (hM2t_pos k).ne', one_mul] at hmul
      linarith [hM2t_le_half k]
    linarith
  refine ⟨x, fun k ↦ eSigma_lt_top_iff.2 (hx_sum k), hsig_tend, hesig_tend, fun hnorm0 ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hnorm0 (1 / 4) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [hnorm_lb N]

/-- Tikhonov well-posedness characterization of `Δ₂` at zero via `sigma M`: a non-degenerate
Orlicz function `M` satisfies `M.Delta2AtZero` if and only if every sequence in `OrliczSeqSpace M`
with finite modulars and `sigma M (x k) → 0` satisfies `‖x k‖ → 0`. -/
theorem delta2AtZero_iff_strong_min_sigma (M : MusielakOrliczSeq.OrliczFun) :
    M.Delta2AtZero ↔
      ∀ x : ℕ → OrliczSeqSpace M,
        (∀ k, eSigma M (x k) < ⊤) →
          Filter.Tendsto (fun k ↦ sigma M (x k)) Filter.atTop (nhds 0) →
            Filter.Tendsto (fun k ↦ ‖x k‖) Filter.atTop (nhds 0) := by
  constructor
  · intro hM x _ hsig
    obtain ⟨C, hC_mem, hbound⟩ := exists_sublevel_ball_bound_of_delta2AtZero hM
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hgeom ε hε
    have hm_lt : (2 : ℝ)⁻¹ ^ m < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)]
        using hm m le_rfl
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hsig (Iio_mem_nhds (pow_pos hC_mem.1 m)))
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hbound m (x k) (hK k hk)).trans_lt hm_lt
  · intro hstrong
    by_contra hnot
    obtain ⟨x, hfin, hsig, _, hnot_norm⟩ := exists_seq_counterexample_of_not_delta2AtZero hnot
    exact hnot_norm (hstrong x hfin hsig)

/-- Extended-modular formulation of Tikhonov well-posedness: `M` satisfies `M.Delta2AtZero` if and
only if `eSigma M (x k) → 0` implies `‖x k‖ → 0` for every sequence `x : ℕ → OrliczSeqSpace M`. -/
theorem delta2AtZero_iff_tendsto_norm_zero_of_tendsto_eSigma_zero
    (M : MusielakOrliczSeq.OrliczFun) :
    M.Delta2AtZero ↔
      ∀ x : ℕ → OrliczSeqSpace M,
        Filter.Tendsto (fun k ↦ eSigma M (x k)) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun k ↦ ‖x k‖) Filter.atTop (nhds 0) := by
  constructor
  · intro hM x hesig
    have htoReal : Tendsto (fun k ↦ (eSigma M (x k)).toReal) atTop (nhds (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hesig
    rw [ENNReal.toReal_zero] at htoReal
    have hsig : Tendsto (fun k ↦ sigma M (x k)) atTop (nhds 0) :=
      htoReal.congr fun k ↦ by
        rw [eSigma_eq_ofReal_sigma_of_delta2AtZero hM (x k),
          ENNReal.toReal_ofReal (sigma_nonneg M (x k))]
    exact (delta2AtZero_iff_strong_min_sigma M).1 hM x
      (fun k ↦ eSigma_lt_top_iff.2 (summable_M_abs_of_delta2AtZero hM (x k))) hsig
  · intro hstrong
    by_contra hnot
    obtain ⟨x, _, _, hesig, hnot_norm⟩ := exists_seq_counterexample_of_not_delta2AtZero hnot
    exact hnot_norm (hstrong x hesig)

/-! ### Schauder Basis Tail Convergence -/

/-- Under `M.Delta2AtZero`, the tail modular `sigma M (projComplN M N x)` tends to `0` as
`N → ∞` for every `x : OrliczSeqSpace M`. -/
theorem tendsto_sigma_projComplN_zero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (x : OrliczSeqSpace M) :
    Filter.Tendsto (fun N : ℕ ↦ sigma M (projComplN M N x)) Filter.atTop (nhds 0) := by
  have hx : Summable fun n : ℕ ↦ M |x n| := summable_M_abs_of_delta2AtZero hM x
  have hprojN_eq : ∀ N : ℕ, sigma M (projN M N x) = ∑ i ∈ Finset.range N, M |x i| := fun N ↦ by
    rw [sigma_def, tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [projN_apply, ite_eq_left (Finset.mem_range.1 hi)]
    · intro i hi
      rw [Finset.mem_range] at hi
      simp [projN_apply, hi]
  have hcompl_eq : ∀ N : ℕ, sigma M (projComplN M N x) =
      sigma M x - ∑ i ∈ Finset.range N, M |x i| := fun N ↦ by
    have hadd := sigma_eq_add_proj N hx
    rw [hprojN_eq N] at hadd
    linarith
  have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, M |x i|) atTop (nhds (sigma M x)) :=
    sigma_def M x ▸ hx.hasSum.tendsto_sum_nat
  have hsub_tend : Tendsto (fun N : ℕ ↦ sigma M x - ∑ i ∈ Finset.range N, M |x i|)
      atTop (nhds (sigma M x - sigma M x)) := tendsto_const_nhds.sub hsum_tend
  rw [sub_self] at hsub_tend
  exact hsub_tend.congr fun N ↦ (hcompl_eq N).symm

/-- Under `M.Delta2AtZero`, the tail projection norm `‖projComplN M N x‖` tends to `0` as `N → ∞`
for every `x : OrliczSeqSpace M`. -/
theorem tendsto_norm_projComplN_zero {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (x : OrliczSeqSpace M) :
    Filter.Tendsto (fun N : ℕ ↦ ‖projComplN M N x‖) Filter.atTop (nhds 0) :=
  (delta2AtZero_iff_strong_min_sigma M).1 hM (fun N ↦ projComplN M N x)
    (fun N ↦ eSigma_lt_top_iff.2 (summable_M_abs_of_delta2AtZero hM (projComplN M N x)))
    (tendsto_sigma_projComplN_zero hM x)

/-- Under `M.Delta2AtZero`, the canonical unit vectors `(basisVec M i)` form a Schauder basis of
`OrliczSeqSpace M`: `‖x - ∑ i ∈ Finset.range N, x i • basisVec M i‖ → 0` as `N → ∞`. -/
theorem tendsto_partialSum_basisVec {M : MusielakOrliczSeq.OrliczFun}
    (hM : M.Delta2AtZero) (x : OrliczSeqSpace M) :
    Filter.Tendsto (fun N : ℕ ↦ ‖x - ∑ i ∈ Finset.range N, x i • basisVec M i‖)
      Filter.atTop (nhds 0) := by
  have heq : ∀ N : ℕ, x - ∑ i ∈ Finset.range N, x i • basisVec M i = projComplN M N x := fun N ↦ by
    rw [← projN_eq_sum_basisVec]
    rfl
  simpa only [heq] using tendsto_norm_projComplN_zero hM x

end Delta2Properties

end Papers.arxiv_2304_11647
