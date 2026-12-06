/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12488.SeriesConvergence

/-!
# Threshold Coordinate `x_\varepsilon^N` and Guaranteed-Accuracy Region

This module formalizes the threshold coordinate `x_\varepsilon^N`,
the guaranteed-accuracy region `\lvert x \rvert \ge x_\varepsilon^N`, and the large-`N`
asymptotics of `x_\varepsilon^N` across
`\alpha < 1`, `\alpha = 1`, and `\alpha > 1`.

## Main declarations

* `Papers.arxiv_2303_12488.cdfThresholdCoord`,
  `Papers.arxiv_2303_12488.stableFormCCDFRemainderBound_cdfThresholdCoord`,
  `Papers.arxiv_2303_12488.cdfThresholdCoord_unique`: unique positive threshold coordinate
  `x_\varepsilon^N` solving Eq. (27).
* `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_of_lt_one_threshold`,
  `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_one_threshold`,
  `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_of_max_le_threshold`,
  `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_of_small_eps_threshold`,
  `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_eventually_threshold`:
  explicit error bounds `\le \varepsilon` in `\lvert x \rvert \ge x_\varepsilon^N`.
* `Papers.arxiv_2303_12488.not_abs_stableFormCCDF_sub_approx_le_of_cdfThresholdCoord`:
  counterexample showing the unguarded global `\lvert x \rvert \ge x_\varepsilon^N` error bound
  fails at `(\alpha, \theta, N, \varepsilon) = (1, 99/100, 2, 3/(2\pi))` with
  `x = x_\varepsilon^N = 1`.
* `Papers.arxiv_2303_12488.tendsto_cdfThresholdCoord_of_lt_one`,
  `Papers.arxiv_2303_12488.tendsto_cdfThresholdCoord_one`,
  `Papers.arxiv_2303_12488.tendsto_cdfThresholdCoord_of_one_lt`: large-`N` limit of
  `x_\varepsilon^N` (`0`, `1`, and `+\infty`).

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * Section 2, Eqs. (27)–(29):
    `Papers.arxiv_2303_12488.cdfThresholdCoord`,
    `Papers.arxiv_2303_12488.stableFormCCDFRemainderBound_cdfThresholdCoord`,
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_of_lt_one_threshold`,
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_one_threshold`,
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_of_max_le_threshold`,
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_of_small_eps_threshold`,
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_sub_approx_le_eventually_threshold`,
    `Papers.arxiv_2303_12488.not_abs_stableFormCCDF_sub_approx_le_of_cdfThresholdCoord`.
  * Section 2, Eq. (30):
    `Papers.arxiv_2303_12488.tendsto_cdfThresholdCoord_of_lt_one`,
    `Papers.arxiv_2303_12488.tendsto_cdfThresholdCoord_one`,
    `Papers.arxiv_2303_12488.tendsto_cdfThresholdCoord_of_one_lt`.

## Formalization Notes

* In Eq. (27) (`arXiv:2303.12488v1`, line 385), the denominator prints `\alpha N!`
  in place of `\pi N!` from Eq. (6) (line 81); `cdfThresholdCoord` uses the exact
  `\pi N!` remainder bound `stableFormCCDFRemainderBound`.
* Because the remainder bound Eq. (6) only holds asymptotically as
  `\lvert x \rvert \to \infty` (and fails near `x = 1`), the unguarded global claim
  `\lvert G - G_N \rvert \le \varepsilon` for `\lvert x \rvert \ge x_\varepsilon^N` fails at
  `x = x_\varepsilon^N = 1` (`not_abs_stableFormCCDF_sub_approx_le_of_cdfThresholdCoord`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_12488

private lemma remainderBound_constants_pos {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (0 : ℝ) < (N : ℝ) ∧
      0 < Real.Gamma (α * (N : ℝ)) ∧
      0 < Real.Gamma (α * ((N : ℝ) + 1)) ∧
      0 < Real.pi * (N.factorial : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact ⟨hN_pos, Real.Gamma_pos_of_pos (mul_pos hα hN_pos),
    Real.Gamma_pos_of_pos (by positivity),
    mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))⟩

private lemma strictAntiOn_stableFormCCDFRemainderBound {α : ℝ} (hα : 0 < α) {N : ℕ}
    (hN : 1 ≤ N) :
    StrictAntiOn (fun r : ℝ ↦ stableFormCCDFRemainderBound r α N) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  obtain ⟨hN_pos, hG1, hG2, hden⟩ := remainderBound_constants_pos hα hN
  simp only [stableFormCCDFRemainderBound_def]
  have h1 : r₂ ^ (-(α * (N : ℝ))) < r₁ ^ (-(α * (N : ℝ))) :=
    Real.rpow_lt_rpow_of_neg hr₁ hlt (by linarith [mul_pos hα hN_pos])
  have h2 : r₂ ^ (-α) < r₁ ^ (-α) :=
    Real.rpow_lt_rpow_of_neg hr₁ hlt (by linarith)
  have hsum_lt : Real.Gamma (α * (N : ℝ)) + r₂ ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) <
      Real.Gamma (α * (N : ℝ)) + r₁ ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) := by
    nlinarith
  have hsum_pos : 0 < Real.Gamma (α * (N : ℝ)) + r₂ ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) := by
    have : 0 < r₂ ^ (-α) := Real.rpow_pos_of_pos hr₂ _
    positivity
  exact mul_lt_mul' (div_le_div_of_nonneg_right h1.le hden.le) hsum_lt hsum_pos.le
    (div_pos (Real.rpow_pos_of_pos hr₁ _) hden)

private lemma exists_cdfThresholdCoord {α eps : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    (heps : 0 < eps) :
    ∃ r : ℝ, 0 < r ∧ stableFormCCDFRemainderBound r α N = eps := by
  obtain ⟨hN_pos, hG1, hG2, hden⟩ := remainderBound_constants_pos hα hN
  have hlim_zero : Tendsto (fun r : ℝ ↦ stableFormCCDFRemainderBound r α N) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (-(α * (N : ℝ)))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (mul_pos hα hN_pos))
    have h2 : Tendsto (fun r : ℝ ↦ r ^ (-(α * (N : ℝ))) * (Real.Gamma (α * (N : ℝ)) /
        (Real.pi * (N.factorial : ℝ)))) (𝓝[>] 0) atTop :=
      h1.atTop_mul_const (div_pos hG1 hden)
    refine tendsto_atTop_mono' (𝓝[>] 0) (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_) h2
    dsimp only
    rw [stableFormCCDFRemainderBound_def]
    have hpos2 : 0 ≤ r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) :=
      mul_nonneg (Real.rpow_pos_of_pos hr _).le hG2.le
    have hmul : r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
          Real.Gamma (α * (N : ℝ)) ≤
        r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
          (Real.Gamma (α * (N : ℝ)) + r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show r ^ (-(α * (N : ℝ))) * (Real.Gamma (α * (N : ℝ)) /
        (Real.pi * (N.factorial : ℝ))) =
      r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) * Real.Gamma (α * (N : ℝ)) by ring]
  have hlim_top : Tendsto (fun r : ℝ ↦ stableFormCCDFRemainderBound r α N) atTop (𝓝 0) := by
    simp_rw [stableFormCCDFRemainderBound_def]
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (-(α * (N : ℝ)))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (mul_pos hα hN_pos)
    have h2 : Tendsto (fun r : ℝ ↦ r ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα
    simpa using (h1.div_const _).mul
      (tendsto_const_nhds.add (h2.mul_const _))
  obtain ⟨r₁, hr₁_pos, hr₁_gt⟩ : ∃ r₁ > 0, eps < stableFormCCDFRemainderBound r₁ α N := by
    have hev_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → eps < stableFormCCDFRemainderBound r α N :=
      eventually_nhdsWithin_iff.mp (hlim_zero.eventually (eventually_gt_atTop eps))
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp hev_nhds
    refine ⟨δ / 2, half_pos hδ, hmem (y := δ / 2) ?_ (half_pos hδ)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ : ∃ r₂ > r₁, stableFormCCDFRemainderBound r₂ α N < eps := by
    have hev := (eventually_gt_atTop r₁).and (hlim_top.eventually (gt_mem_nhds heps))
    obtain ⟨r₂, hr₂_1, hr₂_2⟩ := hev.exists
    exact ⟨r₂, hr₂_1, hr₂_2⟩
  have hcont : ContinuousOn (fun r : ℝ ↦ stableFormCCDFRemainderBound r α N) (Icc r₁ r₂) := by
    simp_rw [stableFormCCDFRemainderBound_def]
    refine ((ContinuousOn.rpow_const continuousOn_id
        fun (r : ℝ) (hr : r ∈ Icc r₁ r₂) ↦ Or.inl (hr₁_pos.trans_le hr.1).ne').div_const _).mul
      (continuousOn_const.add
        ((ContinuousOn.rpow_const continuousOn_id
          fun (r : ℝ) (hr : r ∈ Icc r₁ r₂) ↦ Or.inl (hr₁_pos.trans_le hr.1).ne').mul
            continuousOn_const))
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hr₂_gt.le hcont ⟨hr₂_lt.le, hr₁_gt.le⟩
  exact ⟨r, hr₁_pos.trans_le hr_mem.1, hr_eq⟩

/-- Threshold coordinate `x_\varepsilon^N > 0` defined as the unique
positive solution to `stableFormCCDFRemainderBound x α N = eps` for `α > 0`, `1 ≤ N`, `eps > 0`
(and `0` outside that domain). -/
def cdfThresholdCoord (α eps : ℝ) (N : ℕ) : ℝ :=
  if h : 0 < α ∧ 1 ≤ N ∧ 0 < eps then
    Classical.choose (exists_cdfThresholdCoord h.1 h.2.1 h.2.2)
  else 0

theorem cdfThresholdCoord_pos {α eps : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps) :
    0 < cdfThresholdCoord α eps N := by
  simp only [cdfThresholdCoord, hα, hN, heps, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_cdfThresholdCoord hα hN heps)).1

/-- Defining equation (Eq. (27)): at `x = cdfThresholdCoord α eps N`, the
CDF remainder upper bound equals `eps`. -/
theorem stableFormCCDFRemainderBound_cdfThresholdCoord {α eps : ℝ} (hα : 0 < α) {N : ℕ}
    (hN : 1 ≤ N) (heps : 0 < eps) :
    stableFormCCDFRemainderBound (cdfThresholdCoord α eps N) α N = eps := by
  simp only [cdfThresholdCoord, hα, hN, heps, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_cdfThresholdCoord hα hN heps)).2

/-- Uniqueness of the positive threshold coordinate `x_\varepsilon^N` solving Eq. (27). -/
theorem cdfThresholdCoord_unique {α eps r : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    (heps : 0 < eps) (hr : 0 < r) (heq : stableFormCCDFRemainderBound r α N = eps) :
    r = cdfThresholdCoord α eps N :=
  (strictAntiOn_stableFormCCDFRemainderBound hα hN).injOn hr
    (cdfThresholdCoord_pos hα hN heps)
    (heq.trans (stableFormCCDFRemainderBound_cdfThresholdCoord hα hN heps).symm)

/-- Monotonicity of the remainder upper bound above the threshold coordinate `x_\varepsilon^N`. -/
theorem stableFormCCDFRemainderBound_le_of_cdfThresholdCoord_le {α eps r : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps) (hr : cdfThresholdCoord α eps N ≤ r) :
    stableFormCCDFRemainderBound r α N ≤ eps := by
  have hpos0 := cdfThresholdCoord_pos hα hN heps
  have hle := (strictAntiOn_stableFormCCDFRemainderBound hα hN).antitoneOn
    hpos0 (hpos0.trans_le hr) hr
  rwa [stableFormCCDFRemainderBound_cdfThresholdCoord hα hN heps] at hle

/-- Guaranteed-accuracy approximation (Eqs. (28)–(29)) for
`0 < α < 1` and `|θ| < 1`: for all `|x| ≥ cdfThresholdCoord α (eps * cos(π|θ|/2)^{α N + 1}) N`,
the absolute error `|G(x, α, θ) - G_N(x, α, θ)|` is at most `eps`. -/
theorem abs_stableFormCCDF_sub_approx_le_of_lt_one_threshold {α θ eps x : ℝ}
    (hα : α ∈ Ioo 0 1) (hθ : |θ| < 1) {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps)
    (hx : cdfThresholdCoord α
        (eps * Real.cos (Real.pi * |θ| / 2) ^ (α * (N : ℝ) + 1)) N ≤ |x|) :
    |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤ eps := by
  have hc_pos : 0 < Real.cos (Real.pi * |θ| / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, abs_nonneg θ, abs_lt.mp hθ]
  have hcpow_pos : 0 < Real.cos (Real.pi * |θ| / 2) ^ (α * (N : ℝ) + 1) :=
    Real.rpow_pos_of_pos hc_pos _
  have heps' : 0 < eps * Real.cos (Real.pi * |θ| / 2) ^ (α * (N : ℝ) + 1) :=
    mul_pos heps hcpow_pos
  have hx_pos : 0 < |x| := (cdfThresholdCoord_pos hα.1 hN heps').trans_le hx
  have hx0 : x ≠ 0 := abs_pos.mp hx_pos
  have hbd := abs_stableFormCCDF_sub_seriesSum_le_of_lt_one hα hθ hx0 hN
  have hthr := stableFormCCDFRemainderBound_le_of_cdfThresholdCoord_le hα.1 hN heps' hx
  have hα0 : 0 < α := hα.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hG1 : 0 < Real.Gamma (α * (N : ℝ)) := Real.Gamma_pos_of_pos (mul_pos hα0 hN_pos)
  have hG2 : 0 < Real.Gamma (α * ((N : ℝ) + 1)) := Real.Gamma_pos_of_pos (by positivity)
  have hden : 0 < Real.pi * (N.factorial : ℝ) :=
    mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hxp : 0 < |x| ^ (-(α * (N : ℝ))) := Real.rpow_pos_of_pos hx_pos _
  have hrem_le : Real.Gamma (α * (N : ℝ)) / (Real.pi * (N.factorial : ℝ)) * |x| ^ (-(α * (N : ℝ))) ≤
      stableFormCCDFRemainderBound |x| α N := by
    rw [stableFormCCDFRemainderBound_def]
    have h2 : 0 ≤ |x| ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) :=
      mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le hG2.le
    calc Real.Gamma (α * (N : ℝ)) / (Real.pi * (N.factorial : ℝ)) * |x| ^ (-(α * (N : ℝ)))
        = |x| ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) * Real.Gamma (α * (N : ℝ)) := by
          ring
      _ ≤ |x| ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
            (Real.Gamma (α * (N : ℝ)) + |x| ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcos_neg : Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) =
      (Real.cos (Real.pi * |θ| / 2) ^ (α * (N : ℝ) + 1))⁻¹ :=
    Real.rpow_neg hc_pos.le _
  have hmul_le : Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) *
      (Real.Gamma (α * (N : ℝ)) / (Real.pi * (N.factorial : ℝ)) *
        |x| ^ (-(α * (N : ℝ)))) ≤ eps := by
    rw [hcos_neg, inv_mul_le_iff₀ hcpow_pos, mul_comm _ eps]
    exact hrem_le.trans hthr
  refine hbd.trans (hmul_le.trans' (le_of_eq ?_))
  ring

/-- Guaranteed-accuracy approximation (Eqs. (28)–(29)) at
`α = 1`: for all `|θ| ≤ 1`, `1 ≤ N`, `eps > 0`, and
`max (1 + N⁻¹) (cdfThresholdCoord 1 eps N) ≤ |x|`, the absolute error
`|G(x, 1, θ) - G_N(x, 1, θ)|` is at most `eps`. -/
theorem abs_stableFormCCDF_sub_approx_le_one_threshold {θ eps x : ℝ} (hθ : |θ| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps)
    (hx : max (1 + (N : ℝ)⁻¹) (cdfThresholdCoord 1 eps N) ≤ |x|) :
    |stableFormCCDF 1 θ 1 x - stableFormCCDFApprox x 1 θ N| ≤ eps := by
  have h1 : 1 + (N : ℝ)⁻¹ ≤ |x| := (le_max_left _ _).trans hx
  have h2 : cdfThresholdCoord 1 eps N ≤ |x| := (le_max_right _ _).trans hx
  rcases eq_or_lt_of_le hθ with h1_eq | hlt
  · have hx_gt1 : 1 < |x| := by
      have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN)
      linarith
    have hne0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hx_gt1)
    have hsign_abs : |Real.sign x| = 1 := by
      rcases hne0.lt_or_gt with hx' | hx' <;> simp [Real.sign_of_neg, Real.sign_of_pos, hx']
    have hsum_zero : stableFormCCDFSeriesSum |x| 1 (θ * Real.sign x) N = 0 := by
      rw [stableFormCCDFSeriesSum_def]
      suffices h : ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
          Real.Gamma (1 * (n : ℝ)) * Real.sin (Real.pi / 2 * 1 * (n : ℝ) *
            (1 + θ * Real.sign x)) * |x| ^ (-(1 * (n : ℝ))) = 0 by
        rw [h, mul_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have habs_prod : |θ * Real.sign x| = 1 := by
        rw [abs_mul, h1_eq, hsign_abs, mul_one]
      rcases abs_eq zero_le_one |>.mp habs_prod with hpos1 | hneg1
      · have hsin : Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) = 0 := by
          rw [hpos1]
          convert Real.sin_nat_mul_pi n using 2
          ring
        rw [hsin]; simp
      · have hsin : Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) = 0 := by
          rw [hneg1]; simp
        rw [hsin]; simp
    have hcdf_eq : stableFormCCDF 1 θ 1 x = 1 / 2 * (1 + Real.sign x) := by
      have hhas := hasSum_stableFormCCDF_one_eq_tsum hθ hx_gt1
      have hterm0 : ∀ n : ℕ, -Real.sign x *
          stableFormCCDFSeriesTerm |x| 1 (θ * Real.sign x) n = 0 := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have habs_prod : |θ * Real.sign x| = 1 := by
            rw [abs_mul, h1_eq, hsign_abs, mul_one]
          rw [stableFormCCDFSeriesTerm_def]
          rcases abs_eq zero_le_one |>.mp habs_prod with hpos1 | hneg1
          · have hsin : Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) = 0 := by
              rw [hpos1]; convert Real.sin_nat_mul_pi n using 2; ring
            rw [hsin]; simp
          · have hsin : Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) = 0 := by
              rw [hneg1]; simp
            rw [hsin]; simp
      simp_rw [hterm0] at hhas
      linarith [hhas.unique hasSum_zero]
    rw [stableFormCCDFApprox_def, hsum_zero, hcdf_eq, mul_zero, sub_zero, sub_self, abs_zero]
    exact heps.le
  · have hbd := abs_stableFormCCDF_one_sub_series_le hlt hN h1
    rw [stableFormCCDFApprox_def, stableFormCCDFSeriesSum_def]
    have hsum_eq : ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
        Real.Gamma (1 * (n : ℝ)) * Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) *
        |x| ^ (-(1 * (n : ℝ))) =
      ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
        Real.sin (Real.pi / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-(n : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
      have hGn : Real.Gamma (1 * (n : ℝ)) = ((n - 1).factorial : ℝ) := by
        rw [one_mul]
        conv_lhs => rw [← Nat.sub_add_cancel hn1, Nat.cast_add, Nat.cast_one]
        exact Real.Gamma_nat_eq_factorial (n - 1)
      have hfacn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        have hnat : n.factorial = n * (n - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, Nat.factorial_succ, Nat.sub_add_cancel hn1]
        exact_mod_cast hnat
      have hG : Real.Gamma (1 * (n : ℝ)) / (n.factorial : ℝ) = 1 / (n : ℝ) := by
        rw [hGn, hfacn]
        field_simp [hn_pos.ne', hfac_pos.ne']
      calc (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) * Real.Gamma (1 * (n : ℝ)) *
            Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) *
            |x| ^ (-(1 * (n : ℝ)))
          = (-1 : ℝ) ^ (n + 1) * (Real.Gamma (1 * (n : ℝ)) / (n.factorial : ℝ)) *
              Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) *
              |x| ^ (-(1 * (n : ℝ))) := by ring
        _ = (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
              Real.sin (Real.pi / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-(n : ℝ)) := by
            rw [hG, mul_one, one_mul]; ring
    have hrem_eq : |x| ^ (-(N : ℝ)) / (Real.pi * (N.factorial : ℝ)) *
        (Real.Gamma (N : ℝ) + |x|⁻¹ * Real.Gamma ((N : ℝ) + 1)) =
      stableFormCCDFRemainderBound |x| 1 N := by
      rw [stableFormCCDFRemainderBound_def]
      have hx0 : 0 < |x| := by linarith [show (0 : ℝ) < 1 + (N : ℝ)⁻¹ by positivity]
      have hrpow : |x| ^ (-(1 : ℝ)) = |x|⁻¹ := Real.rpow_neg_one |x|
      simp only [one_mul, hrpow]
    have hrew : stableFormCCDF 1 θ 1 x -
        (1 / 2 * (1 + Real.sign x) - Real.sign x * (Real.pi⁻¹ *
          ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
            Real.Gamma (1 * (n : ℝ)) *
            Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ * Real.sign x)) *
            |x| ^ (-(1 * (n : ℝ))))) =
      stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) +
        Real.sign x * (Real.pi⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
          Real.sin (Real.pi / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-(n : ℝ))) := by
      rw [hsum_eq]; ring
    rw [hrew]
    refine hbd.trans ?_
    rw [hrem_eq]
    exact stableFormCCDFRemainderBound_le_of_cdfThresholdCoord_le zero_lt_one hN heps h2

/-- Fixed-`eps` asymptotic guarantee (Eqs. (28)–(29)) for all
`0 < α ≤ 2`, `|θ| ≤ min 1 (2 / α - 1)`, `θ ≠ ±1`, `1 ≤ N`, and `eps > 0`: eventually as
`|x| → ∞`, both `cdfThresholdCoord α eps N ≤ |x|` and
`|G(x, α, θ) - G_N(x, α, θ)| ≤ eps` hold. See
`abs_stableFormCCDF_sub_approx_le_of_max_le_threshold` and
`abs_stableFormCCDF_sub_approx_le_of_small_eps_threshold` for the uniform-cutoff and small-`eps`
threshold statements where `cdfThresholdCoord α eps N` is load-bearing. -/
theorem abs_stableFormCCDF_sub_approx_le_eventually_threshold {α θ eps : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps) :
    ∀ᶠ x : ℝ in Filter.cocompact ℝ,
      cdfThresholdCoord α eps N ≤ |x| ∧
        |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤ eps := by
  let r₀ : ℝ := cdfThresholdCoord α eps N
  have hev_ge : ∀ᶠ x : ℝ in Filter.cocompact ℝ, r₀ ≤ |x| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨(eventually_le_atBot (-r₀)).mono fun x hx ↦ by
        rw [abs_of_nonpos (by linarith [cdfThresholdCoord_pos hα.1 hN heps])]; linarith,
      (eventually_ge_atTop r₀).mono fun x hx ↦ by
        rw [abs_of_nonneg (by linarith [cdfThresholdCoord_pos hα.1 hN heps])]; exact hx⟩
  filter_upwards [hev_ge, abs_stableFormCCDF_sub_seriesSum_le_eventually hα hθ hθ_ne hN] with
    x hxr hxbd
  exact ⟨hxr, hxbd.trans (stableFormCCDFRemainderBound_le_of_cdfThresholdCoord_le hα.1 hN heps hxr)⟩

/-- Uniform-cutoff threshold guarantee (Eqs. (28)–(29)) for all `0 < α ≤ 2`,
`|θ| ≤ min 1 (2 / α - 1)`, `θ ≠ ±1`, and `1 ≤ N`: there exists a cutoff `X₀` independent of
`eps` such that for all `eps > 0` and all `x` with `max X₀ (cdfThresholdCoord α eps N) ≤ |x|`,
the approximation error `|G(x, α, θ) - G_N(x, α, θ)|` is at most `eps`. -/
theorem abs_stableFormCCDF_sub_approx_le_of_max_le_threshold {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ X₀ : ℝ, ∀ eps > 0, ∀ x : ℝ,
      max X₀ (cdfThresholdCoord α eps N) ≤ |x| →
        |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤ eps := by
  have hev := abs_stableFormCCDF_sub_seriesSum_le_eventually hα hθ hθ_ne hN
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, eventually_atBot, eventually_atTop] at hev
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hev
  refine ⟨max (-A) B, fun eps heps x hx ↦ ?_⟩
  have hX0 : max (-A) B ≤ |x| := (le_max_left _ _).trans hx
  have hthr : cdfThresholdCoord α eps N ≤ |x| := (le_max_right _ _).trans hx
  have hrem : |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤
      stableFormCCDFRemainderBound |x| α N := by
    rcases le_total x 0 with hx0 | hx0
    · rw [abs_of_nonpos hx0] at hX0
      exact hA x (by linarith [le_max_left (-A) B])
    · rw [abs_of_nonneg hx0] at hX0
      exact hB x (by linarith [le_max_right (-A) B])
  exact hrem.trans (stableFormCCDFRemainderBound_le_of_cdfThresholdCoord_le hα.1 hN heps hthr)

/-- Small-`ε` exact threshold guarantee (Eqs. (28)–(29)) for all `0 < α ≤ 2`,
`|θ| ≤ min 1 (2 / α - 1)`, `θ ≠ ±1`, and `1 ≤ N`: there exists `eps₀ > 0` such that for all
`eps ∈ Ioo 0 eps₀` and all `x` with `cdfThresholdCoord α eps N ≤ |x|`, the approximation error
`|G(x, α, θ) - G_N(x, α, θ)|` is at most `eps`. -/
theorem abs_stableFormCCDF_sub_approx_le_of_small_eps_threshold {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hθ_ne : |θ| ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ eps₀ > 0, ∀ eps ∈ Ioo 0 eps₀, ∀ x : ℝ,
      cdfThresholdCoord α eps N ≤ |x| →
        |stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N| ≤ eps := by
  obtain ⟨X₀, hX₀⟩ := abs_stableFormCCDF_sub_approx_le_of_max_le_threshold hα hθ hθ_ne hN
  let X₁ : ℝ := max X₀ 1
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right X₀ 1)
  obtain ⟨_, hG1, hG2, hden⟩ := remainderBound_constants_pos hα.1 hN
  have heps₀_pos : 0 < stableFormCCDFRemainderBound X₁ α N := by
    rw [stableFormCCDFRemainderBound_def]
    have hp1 : 0 < X₁ ^ (-(α * (N : ℝ))) := Real.rpow_pos_of_pos hX₁_pos _
    have hp2 : 0 < X₁ ^ (-α) := Real.rpow_pos_of_pos hX₁_pos _
    positivity
  refine ⟨stableFormCCDFRemainderBound X₁ α N, heps₀_pos, fun eps heps x hx ↦ ?_⟩
  have hX₁_le : X₁ ≤ cdfThresholdCoord α eps N := by
    by_contra! hlt
    have hanti := strictAntiOn_stableFormCCDFRemainderBound hα.1 hN
      (cdfThresholdCoord_pos hα.1 hN heps.1) hX₁_pos hlt
    dsimp only at hanti
    rw [stableFormCCDFRemainderBound_cdfThresholdCoord hα.1 hN heps.1] at hanti
    exact not_lt_of_ge heps.2.le hanti
  exact hX₀ eps heps.1 x (max_le ((le_max_left X₀ 1).trans (hX₁_le.trans hx)) hx)

/-- Counterexample refuting the unguarded global threshold claim (Eq. (28)):
at `α = 1`, `θ = 99 / 100`, `N = 2`, and `eps = 3 / (2 * π)`, we have
`cdfThresholdCoord 1 eps 2 = 1 ≤ |1|`, yet `|G(1, 1, 99 / 100) - G_2(1, 1, 99 / 100)| > eps`. -/
theorem not_abs_stableFormCCDF_sub_approx_le_of_cdfThresholdCoord :
    cdfThresholdCoord 1 (3 / (2 * Real.pi)) 2 ≤ |(1 : ℝ)| ∧
      3 / (2 * Real.pi) <
        |stableFormCCDF 1 (99 / 100) 1 1 - stableFormCCDFApprox 1 1 (99 / 100) 2| := by
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG3 : Real.Gamma 3 = 2 := by simp
  have hrem_eq : stableFormCCDFRemainderBound 1 1 2 = 3 / (2 * Real.pi) := by
    rw [stableFormCCDFRemainderBound_def]
    simp only [one_mul, Nat.cast_ofNat, Real.one_rpow, Nat.factorial_two, hG2,
      show (2 : ℝ) + 1 = 3 by norm_num, hG3]
    norm_num; ring
  have hthr : cdfThresholdCoord 1 (3 / (2 * Real.pi)) 2 = 1 :=
    (cdfThresholdCoord_unique zero_lt_one (by norm_num) (by positivity) one_pos hrem_eq).symm
  refine ⟨by rw [hthr, abs_one], ?_⟩
  have happrox : stableFormCCDFApprox 1 1 (99 / 100) 2 =
      1 - Real.pi⁻¹ * ((-1 : ℝ) ^ 2 / 1 *
        Real.sin (Real.pi / 2 * 1 * (1 + 99 / 100)) * 1 ^ (-1 : ℝ)) := by
    rw [stableFormCCDFApprox_def, stableFormCCDFSeriesSum_def, abs_one, Real.sign_one, mul_one,
      show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    norm_num
  have hrhs : 1 ^ (-2 : ℝ) / (Real.pi * (Nat.factorial 2 : ℝ)) *
      (Real.Gamma 2 + 1⁻¹ * Real.Gamma 3) = 3 / (2 * Real.pi) := by
    rw [hG2, hG3]; norm_num; ring
  rw [happrox]
  have hrew : stableFormCCDF 1 (99 / 100) 1 1 -
      (1 - Real.pi⁻¹ * ((-1 : ℝ) ^ 2 / 1 *
        Real.sin (Real.pi / 2 * 1 * (1 + 99 / 100)) * 1 ^ (-1 : ℝ))) =
      -(1 - stableFormCCDF 1 (99 / 100) 1 1 -
        Real.pi⁻¹ * ((-1 : ℝ) ^ 2 / 1 *
          Real.sin (Real.pi / 2 * 1 * (1 + 99 / 100)) * 1 ^ (-1 : ℝ))) := by
    ring
  rw [hrew, abs_neg, ← hrhs]
  exact not_cdfRemainderBound_one_near_one

private lemma cdfThresholdCoord_lower_bound {α eps : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    (heps : 0 < eps) :
    (Real.Gamma (α * (N : ℝ)) / (Real.pi * eps * (N.factorial : ℝ))) ^ ((α * (N : ℝ))⁻¹) ≤
      cdfThresholdCoord α eps N := by
  set r := cdfThresholdCoord α eps N
  have hr : 0 < r := cdfThresholdCoord_pos hα hN heps
  have heq := stableFormCCDFRemainderBound_cdfThresholdCoord hα hN heps
  rw [stableFormCCDFRemainderBound_def] at heq
  obtain ⟨hN_pos, hG1, hG2, hden⟩ := remainderBound_constants_pos hα hN
  have h1 : r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
      Real.Gamma (α * (N : ℝ)) ≤ eps := by
    have h2 : 0 ≤ r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) :=
      mul_nonneg (Real.rpow_pos_of_pos hr _).le hG2.le
    nlinarith [show 0 < r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) by positivity]
  have h2 : Real.Gamma (α * (N : ℝ)) / (Real.pi * eps * (N.factorial : ℝ)) ≤ r ^ (α * (N : ℝ)) := by
    rw [Real.rpow_neg hr.le] at h1
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right h1
      (mul_nonneg hden.le (Real.rpow_pos_of_pos hr (α * (N : ℝ))).le)
    have hlhs : (r ^ (α * (N : ℝ)))⁻¹ / (Real.pi * (N.factorial : ℝ)) * Real.Gamma (α * (N : ℝ)) *
        (Real.pi * (N.factorial : ℝ) * r ^ (α * (N : ℝ))) = Real.Gamma (α * (N : ℝ)) := by
      field_simp [hden.ne', (Real.rpow_pos_of_pos hr (α * (N : ℝ))).ne']
    rw [hlhs] at hm
    exact hm.trans_eq (by ring)
  have hpow := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.mpr (mul_nonneg hα.le hN_pos.le))
  rwa [← Real.rpow_mul hr.le, mul_inv_cancel₀ (mul_pos hα hN_pos).ne', Real.rpow_one] at hpow

private lemma cdfThresholdCoord_upper_bound {α eps : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N)
    (heps : 0 < eps) :
    cdfThresholdCoord α eps N ≤
      max
        (((Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
            (Real.pi * eps * (N.factorial : ℝ))) ^ ((α * (N : ℝ))⁻¹))
        (((Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
            (Real.pi * eps * (N.factorial : ℝ))) ^ ((α * ((N : ℝ) + 1))⁻¹)) := by
  set r := cdfThresholdCoord α eps N
  set C := (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
    (Real.pi * eps * (N.factorial : ℝ))
  have hr : 0 < r := cdfThresholdCoord_pos hα hN heps
  have heq := stableFormCCDFRemainderBound_cdfThresholdCoord hα hN heps
  rw [stableFormCCDFRemainderBound_def] at heq
  obtain ⟨hN_pos, hG1, hG2, hden⟩ := remainderBound_constants_pos hα hN
  rcases le_or_gt 1 r with hr1 | hr1
  · refine le_max_of_le_left ?_
    have hr_neg : r ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr hα.le)
    have hsum_le : Real.Gamma (α * (N : ℝ)) + r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) ≤
        Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)) := by nlinarith
    have h1 : eps ≤ r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
        (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) := by
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h2 : r ^ (α * (N : ℝ)) ≤ C := by
      dsimp only [C]
      rw [Real.rpow_neg hr.le] at h1
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hden.le (Real.rpow_pos_of_pos hr (α * (N : ℝ))).le)
      have hrhs : Real.pi * (N.factorial : ℝ) * r ^ (α * (N : ℝ)) *
          ((r ^ (α * (N : ℝ)))⁻¹ / (Real.pi * (N.factorial : ℝ)) *
            (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)))) =
          Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)) := by
        field_simp [hden.ne', (Real.rpow_pos_of_pos hr (α * (N : ℝ))).ne']
      rw [hrhs] at hm
      exact hm.trans_eq' (by ring)
    have hαN_pos : 0 < α * (N : ℝ) := mul_pos hα hN_pos
    have hpow := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.mpr hαN_pos.le)
    rwa [← Real.rpow_mul hr.le, mul_inv_cancel₀ hαN_pos.ne', Real.rpow_one] at hpow
  · refine le_max_of_le_right ?_
    have hr_pos : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1.le hα.le
    have hsum_le : Real.Gamma (α * (N : ℝ)) + r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) ≤
        r ^ (-α) * (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) := by
      have hmul_id : r ^ (-α) * (r ^ α * Real.Gamma (α * (N : ℝ))) = Real.Gamma (α * (N : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      have hle_G1 : r ^ α * Real.Gamma (α * (N : ℝ)) ≤ Real.Gamma (α * (N : ℝ)) := by nlinarith
      calc Real.Gamma (α * (N : ℝ)) + r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1))
          = r ^ (-α) * (r ^ α * Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) := by
            conv_rhs => rw [mul_add, hmul_id]
        _ ≤ r ^ (-α) * (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hr _).le
    have h1 : eps ≤ r ^ (-(α * ((N : ℝ) + 1))) / (Real.pi * (N.factorial : ℝ)) *
        (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) := by
      have hpow_eq : r ^ (-(α * (N : ℝ))) * r ^ (-α) = r ^ (-(α * ((N : ℝ) + 1))) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      calc eps = r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
            (Real.Gamma (α * (N : ℝ)) + r ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1))) := heq.symm
        _ ≤ r ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
              (r ^ (-α) * (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = r ^ (-(α * ((N : ℝ) + 1))) / (Real.pi * (N.factorial : ℝ)) *
              (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) := by
            rw [div_mul_eq_mul_div, ← mul_assoc, hpow_eq]; ring
    have h2 : r ^ (α * ((N : ℝ) + 1)) ≤ C := by
      dsimp only [C]
      rw [Real.rpow_neg hr.le] at h1
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hden.le (Real.rpow_pos_of_pos hr (α * ((N : ℝ) + 1))).le)
      have hrhs : Real.pi * (N.factorial : ℝ) * r ^ (α * ((N : ℝ) + 1)) *
          ((r ^ (α * ((N : ℝ) + 1)))⁻¹ / (Real.pi * (N.factorial : ℝ)) *
            (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)))) =
          Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)) := by
        field_simp [hden.ne', (Real.rpow_pos_of_pos hr (α * ((N : ℝ) + 1))).ne']
      rw [hrhs] at hm
      exact hm.trans_eq' (by ring)
    have hαN1_pos : 0 < α * ((N : ℝ) + 1) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.mpr hαN1_pos.le)
    rwa [← Real.rpow_mul hr.le, mul_inv_cancel₀ hαN1_pos.ne', Real.rpow_one] at hpow

private lemma tendsto_const_rpow_inv_atTop_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ c ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ Real.log c * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log c)
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
  rw [Real.exp_zero] at h2
  refine h2.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hc]

private lemma tendsto_nat_rpow_inv_atTop_one :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦ (2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2))⁻¹) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
      rw [mul_zero] at h
      refine h.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.rpow_neg (Nat.cast_nonneg N)]
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact div_nonneg (Real.log_nonneg hN1) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hhalf_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
      have hlog_le : Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) - 1 :=
          Real.log_le_sub_one_of_pos hhalf_pos
        rw [Real.log_rpow hN_pos] at h1
        linarith
      have hsq : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      calc Real.log (N : ℝ) / (N : ℝ)
          ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hN_pos.le
        _ = (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) /
              ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [← hsq]
        _ = 2 * ((N : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
            rw [mul_div_assoc, div_mul_cancel_left₀ hhalf_pos.ne']
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp hlog_div
  rw [Real.exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by exact_mod_cast hN), div_eq_mul_inv]

private lemma gamma_sum_div_le_of_lt_one {α eps : ℝ} (hα : α ∈ Ioo 0 1) (heps : 0 < eps)
    {N : ℕ} (hN2 : 2 ≤ N) (hαN : 1 ≤ α * (N : ℝ)) :
    (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
      (Real.pi * eps * (N.factorial : ℝ)) ≤
      ((N + 1 : ℕ) : ℝ) * (2 * (Real.pi * eps)⁻¹) * ((N + 1).factorial : ℝ) ^ (α - 1) := by
  have hpi_eps : 0 < Real.pi * eps := mul_pos Real.pi_pos heps
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hfac_n1_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hαN1 : 1 ≤ α * ((N + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    nlinarith [hα.1]
  have hbd_N := gamma_div_factorial_le_rpow_factorial hα.1 hα.2.le hN2 hαN
  have hbd_N1 := gamma_div_factorial_le_rpow_factorial hα.1 hα.2.le (by omega : 2 ≤ N + 1) hαN1
  have hfac_succ : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have h1 : Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) ^ (α - 1) := by
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    have hrpow1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ α := Real.one_le_rpow hN1_ge1 hα.1.le
    have hid : ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) ^ (α - 1) =
        ((N + 1 : ℕ) : ℝ) ^ α * (N.factorial : ℝ) ^ (α - 1) := by
      rw [hfac_succ, Real.mul_rpow hN1_pos.le hfac_pos.le, ← mul_assoc,
        ← Real.rpow_one_add' hN1_pos.le (by linarith [hα.1] : (1 : ℝ) + (α - 1) ≠ 0)]
      ring_nf
    rw [hid]
    nlinarith [Real.rpow_pos_of_pos hfac_pos (α - 1)]
  have h2 : Real.Gamma (α * ((N : ℝ) + 1)) / (N.factorial : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) ^ (α - 1) := by
    have h2a : Real.Gamma (α * ((N : ℝ) + 1)) / (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) ≤
        ((N + 1).factorial : ℝ) ^ (α - 1) := by
      simpa [Nat.cast_add_one, hfac_succ] using hbd_N1
    rw [← div_div, div_right_comm] at h2a
    have h2b := (div_le_iff₀ hN1_pos).mp h2a
    linarith [show ((N + 1).factorial : ℝ) ^ (α - 1) * ((N + 1 : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) ^ (α - 1) by ring]
  calc (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
          (Real.pi * eps * (N.factorial : ℝ))
      = (Real.pi * eps)⁻¹ *
          (Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) +
            Real.Gamma (α * ((N : ℝ) + 1)) / (N.factorial : ℝ)) := by
        field_simp [hpi_eps.ne', hfac_pos.ne']
    _ ≤ (Real.pi * eps)⁻¹ *
          (((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) ^ (α - 1) +
            ((N + 1 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr hpi_eps.le)
    _ = ((N + 1 : ℕ) : ℝ) * (2 * (Real.pi * eps)⁻¹) * ((N + 1).factorial : ℝ) ^ (α - 1) := by
        ring

/-- **Threshold limit (Eq. (30), case `0 < α < 1`)**: as `N → ∞`, the threshold
coordinate `x_\varepsilon^N` tends to `0`. -/
theorem tendsto_cdfThresholdCoord_of_lt_one {α eps : ℝ} (hα : α ∈ Ioo 0 1) (heps : 0 < eps) :
    Tendsto (fun N : ℕ ↦ cdfThresholdCoord α eps N) atTop (𝓝 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hpi_eps : 0 < Real.pi * eps := mul_pos Real.pi_pos heps
  have hroot_shift : Tendsto (fun N : ℕ ↦
      ((N + 1).factorial : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) atTop atTop :=
    tendsto_rpow_factorial_root_atTop.comp (tendsto_add_atTop_nat 1)
  have hpow_neg : Tendsto (fun N : ℕ ↦
      (((N + 1).factorial : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / α)) atTop (𝓝 0) := by
    have hpos : 0 < (1 - α) / α := div_pos h1α hα.1
    have h := (tendsto_rpow_neg_atTop hpos).comp hroot_shift
    have hexp : (α - 1) / α = -((1 - α) / α) := by ring
    rw [hexp]
    exact h
  have hnat_shift : Tendsto (fun N : ℕ ↦
      (((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ α⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦
        (((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ α⁻¹) atTop (𝓝 ((1 : ℝ) ^ α⁻¹)) :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hα.1.le)).continuousAt.tendsto.comp
        (tendsto_nat_rpow_inv_atTop_one.comp (tendsto_add_atTop_nat 1))
    rwa [Real.one_rpow] at h1
  have hconst_shift : Tendsto (fun N : ℕ ↦
      ((2 * (Real.pi * eps)⁻¹) ^ α⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) :=
    (tendsto_const_rpow_inv_atTop_one
        (Real.rpow_pos_of_pos (mul_pos zero_lt_two (inv_pos.mpr hpi_eps)) _)).comp
      (tendsto_add_atTop_nat 1)
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      (((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ α⁻¹ *
        ((2 * (Real.pi * eps)⁻¹) ^ α⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹) *
        (((N + 1).factorial : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / α)) atTop (𝓝 0) := by
    simpa using (hnat_shift.mul hconst_shift).mul hpow_neg
  have hpow_base : Tendsto (fun N : ℕ ↦
      ((((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ α⁻¹ *
        ((2 * (Real.pi * eps)⁻¹) ^ α⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹) *
        (((N + 1).factorial : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / α)) ^ α) atTop
      (𝓝 ((0 : ℝ) ^ α)) :=
    (Real.continuous_rpow_const hα.1.le).continuousAt.tendsto.comp hlim_rhs
  rw [Real.zero_rpow hα.1.ne'] at hpow_base
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by
      by_cases hN : 1 ≤ N
      · exact (cdfThresholdCoord_pos hα.1 hN heps).le
      · simp [cdfThresholdCoord, hN]) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil α⁻¹ + 1)),
    hpow_base.eventually (gt_mem_nhds zero_lt_one)] with N hN hlt1
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hfac_n1_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
  have hαN : 1 ≤ α * (N : ℝ) := by
    have hgt_nat : Nat.ceil α⁻¹ ≤ N := by
      have : Nat.ceil α⁻¹ + 1 ≤ N := (le_max_right 2 _).trans hN
      omega
    have hgt : α⁻¹ ≤ (N : ℝ) := (Nat.le_ceil α⁻¹).trans (by exact_mod_cast hgt_nat)
    exact (inv_le_iff_one_le_mul₀' hα.1).mp hgt
  have hdiv_le := gamma_sum_div_le_of_lt_one hα heps hN2 hαN
  have heq_base : ((((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ α⁻¹ *
        ((2 * (Real.pi * eps)⁻¹) ^ α⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹) *
        (((N + 1).factorial : ℝ) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / α)) ^ α =
      (((N + 1 : ℕ) : ℝ) * (2 * (Real.pi * eps)⁻¹) * ((N + 1).factorial : ℝ) ^ (α - 1)) ^
        (((N + 1 : ℕ) : ℝ)⁻¹) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    symm
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    symm
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    · congr 1
      · congr 1; rw [inv_mul_cancel₀ hα.1.ne', mul_one]
      · congr 1; rw [mul_left_comm, inv_mul_cancel₀ hα.1.ne', mul_one]
    · rw [← Real.rpow_mul (by positivity)]
      congr 1
      rw [div_mul_cancel₀ _ hα.1.ne', mul_comm]
  have hC_le_one : (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
      (Real.pi * eps * (N.factorial : ℝ)) ≤ 1 := by
    have hpow_le_one : (((N + 1 : ℕ) : ℝ) * (2 * (Real.pi * eps)⁻¹) *
          ((N + 1).factorial : ℝ) ^ (α - 1)) ^ (((N + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      rw [← heq_base]; exact hlt1.le
    have hbase_le_one : ((N + 1 : ℕ) : ℝ) * (2 * (Real.pi * eps)⁻¹) *
        ((N + 1).factorial : ℝ) ^ (α - 1) ≤ 1 := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow_le_one hN1_pos.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hN1_pos.ne', Real.rpow_one,
        Real.one_rpow] at h1
    exact hdiv_le.trans hbase_le_one
  set C := (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
    (Real.pi * eps * (N.factorial : ℝ))
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hα0 : 0 < α := hα.1
    have hG1 : 0 < Real.Gamma (α * (N : ℝ)) := Real.Gamma_pos_of_pos (mul_pos hα0 hN_pos)
    have hG2 : 0 < Real.Gamma (α * ((N : ℝ) + 1)) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (add_pos hG1 hG2) (mul_pos hpi_eps hfac_pos)
  have hmax_le : max (C ^ ((α * (N : ℝ))⁻¹)) (C ^ ((α * ((N : ℝ) + 1))⁻¹)) ≤
      C ^ ((α * ((N : ℝ) + 1))⁻¹) := by
    refine max_le ?_ le_rfl
    refine Real.rpow_le_rpow_of_exponent_ge hC_pos hC_le_one ?_
    exact inv_anti₀ (mul_pos hα.1 hN_pos) (by nlinarith [hα.1])
  have hub := (cdfThresholdCoord_upper_bound hα.1 hN1 heps).trans hmax_le
  have hpow_le : C ^ ((α * ((N : ℝ) + 1))⁻¹) ≤
      (((N + 1 : ℕ) : ℝ) * (2 * (Real.pi * eps)⁻¹) * ((N + 1).factorial : ℝ) ^ (α - 1)) ^
        ((α * ((N : ℝ) + 1))⁻¹) :=
    Real.rpow_le_rpow hC_pos.le hdiv_le
      (inv_nonneg.mpr (mul_nonneg hα.1.le (by positivity)))
  refine hub.trans (hpow_le.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  have hexp1 : ((N + 1 : ℕ) : ℝ)⁻¹ * α⁻¹ = (α * ((N : ℝ) + 1))⁻¹ := by
    push_cast; field_simp [hα.1.ne', hN1_pos.ne']
  have hexp2 : α⁻¹ * ((N + 1 : ℕ) : ℝ)⁻¹ = (α * ((N : ℝ) + 1))⁻¹ := by
    push_cast; field_simp [hα.1.ne', hN1_pos.ne']
  have hexp3 : ((N + 1 : ℕ) : ℝ)⁻¹ * ((α - 1) / α) = (α - 1) * (α * ((N : ℝ) + 1))⁻¹ := by
    push_cast; field_simp [hα.1.ne', hN1_pos.ne']
  rw [hexp1, hexp2, hexp3]

/-- **Threshold limit (Eq. (30), case `α = 1`)**: as `N → ∞`, the threshold
coordinate `x_\varepsilon^N` at `α = 1` tends to `1`. -/
theorem tendsto_cdfThresholdCoord_one {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun N : ℕ ↦ cdfThresholdCoord 1 eps N) atTop (𝓝 1) := by
  have hpi_eps : 0 < Real.pi * eps := mul_pos Real.pi_pos heps
  have hlow_lim : Tendsto (fun N : ℕ ↦
      ((Real.pi * eps)⁻¹) ^ ((N : ℝ)⁻¹) * ((N : ℝ) ^ ((N : ℝ)⁻¹))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_rpow_inv_atTop_one (inv_pos.mpr hpi_eps)).mul
      (tendsto_nat_rpow_inv_atTop_one.inv₀ one_ne_zero)
  have hhigh_left : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi * eps)⁻¹) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) :=
    tendsto_const_rpow_inv_atTop_one (mul_pos zero_lt_two (inv_pos.mpr hpi_eps))
  have hhigh_right : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi * eps)⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) :=
    (tendsto_const_rpow_inv_atTop_one (mul_pos zero_lt_two (inv_pos.mpr hpi_eps))).comp
      (tendsto_add_atTop_nat 1)
  have hhigh_lim : Tendsto (fun N : ℕ ↦
      max ((2 * (Real.pi * eps)⁻¹) ^ ((N : ℝ)⁻¹))
        ((2 * (Real.pi * eps)⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 1) := by
    simpa using hhigh_left.max hhigh_right
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hfac_pos : (0 : ℝ) < ((N - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
    have hG : Real.Gamma (1 * (N : ℝ)) / (Real.pi * eps * (N.factorial : ℝ)) =
        (Real.pi * eps)⁻¹ * (N : ℝ)⁻¹ := by
      have hGn : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.cast_add_one]
        exact Real.Gamma_nat_eq_factorial (N - 1)
      have hfacn : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
        have hnat : N.factorial = N * (N - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.factorial_succ, Nat.sub_add_cancel hN]
        exact_mod_cast hnat
      rw [one_mul, hGn, hfacn]
      field_simp [hpi_eps.ne', hN_pos.ne', hfac_pos.ne']
    have hlb := cdfThresholdCoord_lower_bound zero_lt_one hN heps
    rw [hG, one_mul, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hN_pos.le] at hlb
    exact hlb
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hG_le : (Real.Gamma (1 * (N : ℝ)) + Real.Gamma (1 * ((N : ℝ) + 1))) /
        (Real.pi * eps * (N.factorial : ℝ)) ≤ 2 * (Real.pi * eps)⁻¹ := by
      have hGn : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.cast_add_one]
        exact Real.Gamma_nat_eq_factorial (N - 1)
      have hfacn : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
        have hnat : N.factorial = N * (N - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.factorial_succ, Nat.sub_add_cancel hN]
        exact_mod_cast hnat
      rw [one_mul, one_mul, Real.Gamma_nat_eq_factorial, hGn]
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hfac_m1_nonneg : (0 : ℝ) ≤ ((N - 1).factorial : ℝ) := Nat.cast_nonneg _
      have hle_fac : ((N - 1).factorial : ℝ) ≤ (N.factorial : ℝ) := by
        rw [hfacn]; nlinarith
      calc (((N - 1).factorial : ℝ) + (N.factorial : ℝ)) / (Real.pi * eps * (N.factorial : ℝ))
          ≤ (2 * (N.factorial : ℝ)) / (Real.pi * eps * (N.factorial : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (Real.pi * eps)⁻¹ := by field_simp [hpi_eps.ne', hfac_pos.ne']
    have hub := cdfThresholdCoord_upper_bound zero_lt_one hN heps
    simp only [one_mul, ← Nat.cast_add_one] at hub hG_le
    exact hub.trans (max_le_max
      (Real.rpow_le_rpow (by positivity) hG_le (inv_nonneg.mpr hN_pos.le))
      (Real.rpow_le_rpow (by positivity) hG_le (inv_nonneg.mpr hN1_pos.le)))

/-- **Threshold limit (Eq. (30), case `α > 1`)**: as `N → ∞`, the threshold
coordinate `x_\varepsilon^N` diverges to `+\infty`. -/
theorem tendsto_cdfThresholdCoord_of_one_lt {α eps : ℝ} (hα : 1 < α) (heps : 0 < eps) :
    Tendsto (fun N : ℕ ↦ cdfThresholdCoord α eps N) atTop atTop := by
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpi_eps : 0 < Real.pi * eps := mul_pos Real.pi_pos heps
  have hsub_root : Tendsto (fun N : ℕ ↦
      ((N - 1).factorial : ℝ) ^ (((N - 1 : ℕ) : ℝ)⁻¹)) atTop atTop :=
    tendsto_rpow_factorial_root_atTop.comp (tendsto_sub_atTop_nat 1)
  have hsub_pow : Tendsto (fun N : ℕ ↦
      (((N - 1).factorial : ℝ) ^ (((N - 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / (2 * α))) atTop atTop :=
    (tendsto_rpow_atTop (div_pos hα1 (by positivity))).comp hsub_root
  have hconst_lim : Tendsto (fun N : ℕ ↦
      ((Real.pi * eps)⁻¹ ^ α⁻¹) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) :=
    tendsto_const_rpow_inv_atTop_one (Real.rpow_pos_of_pos (inv_pos.mpr hpi_eps) _)
  have hnat_lim : Tendsto (fun N : ℕ ↦ (((N : ℝ) ^ ((N : ℝ)⁻¹)) ^ α⁻¹)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((N : ℝ)⁻¹)) ^ α⁻¹) atTop (𝓝 ((1 : ℝ) ^ α⁻¹)) :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hα_pos.le)).continuousAt.tendsto.comp
        tendsto_nat_rpow_inv_atTop_one
    rw [Real.one_rpow] at h1
    simpa using h1.inv₀ one_ne_zero
  have hprod_lim : Tendsto (fun N : ℕ ↦
      ((Real.pi * eps)⁻¹ ^ α⁻¹) ^ ((N : ℝ)⁻¹) * (((N : ℝ) ^ ((N : ℝ)⁻¹)) ^ α⁻¹)⁻¹)
      atTop (𝓝 1) := by
    simpa using hconst_lim.mul hnat_lim
  have hlim_lb : Tendsto (fun N : ℕ ↦
      ((Real.pi * eps)⁻¹ ^ α⁻¹) ^ ((N : ℝ)⁻¹) * (((N : ℝ) ^ ((N : ℝ)⁻¹)) ^ α⁻¹)⁻¹ *
        (((N - 1).factorial : ℝ) ^ (((N - 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / (2 * α))) atTop atTop :=
    Tendsto.pos_mul_atTop zero_lt_one hprod_lim hsub_pow
  refine tendsto_atTop_mono' atTop ?_ hlim_lb
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hfac_m1_pos : (0 : ℝ) < ((N - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  have hfac_ge_one : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (N - 1)
  have hbd_G := rpow_factorial_sub_one_div_le_gamma_div_factorial hα hN
  have hdiv_ge : (Real.pi * eps)⁻¹ * (N : ℝ)⁻¹ * ((N - 1).factorial : ℝ) ^ (α - 1) ≤
      Real.Gamma (α * (N : ℝ)) / (Real.pi * eps * (N.factorial : ℝ)) := by
    calc (Real.pi * eps)⁻¹ * (N : ℝ)⁻¹ * ((N - 1).factorial : ℝ) ^ (α - 1)
        = (Real.pi * eps)⁻¹ * (((N - 1).factorial : ℝ) ^ (α - 1) / (N : ℝ)) := by ring
      _ ≤ (Real.pi * eps)⁻¹ * (Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd_G (inv_nonneg.mpr hpi_eps.le)
      _ = Real.Gamma (α * (N : ℝ)) / (Real.pi * eps * (N.factorial : ℝ)) := by
          field_simp [hpi_eps.ne', hfac_pos.ne']
  have hpow_ge : ((Real.pi * eps)⁻¹ * (N : ℝ)⁻¹ * ((N - 1).factorial : ℝ) ^ (α - 1)) ^
      ((α * (N : ℝ))⁻¹) ≤
      (Real.Gamma (α * (N : ℝ)) / (Real.pi * eps * (N.factorial : ℝ))) ^ ((α * (N : ℝ))⁻¹) :=
    Real.rpow_le_rpow (by positivity) hdiv_ge
      (inv_nonneg.mpr (mul_nonneg hα_pos.le hN_pos.le))
  have hhalf_exp : (((N - 1).factorial : ℝ) ^ (((N - 1 : ℕ) : ℝ)⁻¹)) ^ ((α - 1) / (2 * α)) ≤
      (((N - 1).factorial : ℝ) ^ (α - 1)) ^ ((α * (N : ℝ))⁻¹) := by
    rw [← Real.rpow_mul hfac_m1_pos.le, ← Real.rpow_mul hfac_m1_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hfac_ge_one ?_
    have hN_le_two_sub : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2 * (N - 1) by omega)
    have h1 : (α - 1) / (2 * α) ≤ ((N - 1 : ℕ) : ℝ) * ((α - 1) * (α * (N : ℝ))⁻¹) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : ((N - 1 : ℕ) : ℝ) * ((α - 1) * (α * (N : ℝ))⁻¹) * (2 * α) =
          (α - 1) * (2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
        field_simp [hα_pos.ne', hN_pos.ne']
      rw [hmul]
      have hratio : 1 ≤ 2 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) :=
        (one_le_div hN_pos).mpr hN_le_two_sub
      nlinarith
    calc ((N - 1 : ℕ) : ℝ)⁻¹ * ((α - 1) / (2 * α))
        ≤ ((N - 1 : ℕ) : ℝ)⁻¹ * (((N - 1 : ℕ) : ℝ) * ((α - 1) * (α * (N : ℝ))⁻¹)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNm1_pos.le)
      _ = (α - 1) * (α * (N : ℝ))⁻¹ := by field_simp [hNm1_pos.ne']
  refine (hpow_ge.trans (cdfThresholdCoord_lower_bound hα_pos hN1 heps)).trans' ?_
  have he1 : (Real.pi * eps)⁻¹ ^ ((α * (N : ℝ))⁻¹) =
      ((Real.pi * eps)⁻¹ ^ α⁻¹) ^ ((N : ℝ)⁻¹) := by
    rw [← Real.rpow_mul (inv_nonneg.mpr hpi_eps.le)]; congr 1; ring
  have he2 : ((N : ℝ) ^ ((α * (N : ℝ))⁻¹))⁻¹ = (((N : ℝ) ^ ((N : ℝ)⁻¹)) ^ α⁻¹)⁻¹ := by
    rw [← Real.rpow_mul hN_pos.le]; congr 2; ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow hN_pos.le, he1, he2]
  have hnonneg_prefix : 0 ≤ ((Real.pi * eps)⁻¹ ^ α⁻¹) ^ ((N : ℝ)⁻¹) *
      (((N : ℝ) ^ ((N : ℝ)⁻¹)) ^ α⁻¹)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hpi_eps.le) _) _)
      (inv_nonneg.mpr (Real.rpow_nonneg (Real.rpow_nonneg hN_pos.le _) _))
  exact mul_le_mul_of_nonneg_left hhalf_exp hnonneg_prefix

end Papers.arxiv_2303_12488
