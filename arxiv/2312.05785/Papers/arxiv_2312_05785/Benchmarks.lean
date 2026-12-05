module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05785.InfiniteLimits
public import Papers.arxiv_2312_05785.IntegrationLemmas
public import Papers.arxiv_2312_05785.MomentRecursion
public import Papers.arxiv_2312_05785.PoissonLimit
public import Papers.arxiv_2312_05785.SelectionModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmark Instantiations and Source Discrepancy Counterexamples

Formalizes concrete parameter instantiations and compiling counterexamples for Ottino-Loffler and
Victora, *On Possible Indicators of Negative Selection in Germinal Centers* (`arXiv:2312.05785v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Joint non-vacuity on the numerical parameter regime used in Figures 1–10 (`benchmarkParams`:
  `\alpha_H = 0.196`, `\alpha_L = 0.679`, `\beta_H = 0.504`, `\beta_L = 0.021`, `r_B = 10`,
  `r_D = 5`), including strict positivity of `r_B r_D - 1`, `1 - (\beta_H + \beta_L)`, `\tau`,
  `\mu`, and the linear variance growth rate `C_2[t^1] = \mathrm{varSlope}`,
- Non-trivial asymmetric two-daughter parameter instantiation (`benchmarkTwoDaughter`) projecting
  onto `benchmarkParams`,
- Non-vacuity witness (`ceilingExceedingParams`) exceeding the positive-selection ceiling
  `1 - \beta_H` in the sub-threshold regime `\beta_H + \beta_L < 1` with `r_D > 1`,
- Compiling counterexamples verifying the five typographical and algebraic discrepancies in the
  compiled source (`\label{lem_sumorder}`, the constant
  offset of `\mathcal{M}_1(t)`, and `\eqref{eq_qS0}`/`\eqref{eq_pSk}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_05785

/-! ## Section 1: Joint Non-Vacuity Instantiations -/

/-- Numerical parameter set used across Figures 1–10 of the paper: `\alpha_H = 0.196`,
`\alpha_L = 0.679`, `\beta_H = 0.504`, `\beta_L = 0.021`, `r_B = 10`, `r_D = 5`. -/
@[expose] def benchmarkParams : SelectionParams where
  alphaH := 0.196
  alphaL := 0.679
  betaH := 0.504
  betaL := 0.021
  rB := 10
  rD := 5
  alphaH_nonneg := by norm_num
  alphaL_nonneg := by norm_num
  betaH_pos := by norm_num
  betaL_pos := by norm_num
  betaH_lt_one := by norm_num
  betaL_lt_one := by norm_num
  rhoH_le_one := by norm_num
  rhoL_le_one := by norm_num
  rB_ge_one := by norm_num
  rD_ge_one := by norm_num

/-- Non-neutral selection `1 < r_B r_D` on `benchmarkParams`. -/
theorem benchmarkParams_non_neutral : 1 < benchmarkParams.rB * benchmarkParams.rD := by
  dsimp [benchmarkParams]; norm_num

/-- Sub-threshold switching rate `\beta_H + \beta_L < 1` on `benchmarkParams`. -/
theorem benchmarkParams_sub_threshold : benchmarkParams.betaH + benchmarkParams.betaL < 1 := by
  dsimp [benchmarkParams]; norm_num

/-- Strict positivity `0 < \tau` on `benchmarkParams`. -/
theorem benchmarkParams_tau_pos : 0 < tau benchmarkParams :=
  tau_pos benchmarkParams

/-- Strict positivity `0 < \mu` on `benchmarkParams`. -/
theorem benchmarkParams_mu_pos : 0 < mu benchmarkParams :=
  mu_pos benchmarkParams benchmarkParams_non_neutral

private lemma benchmarkParams_ssG_bounds :
    (0.02 : ℝ) < ssG benchmarkParams ∧ ssG benchmarkParams < (0.022 : ℝ) := by
  rw [ssG_def, gRatio_def, gHat_def]
  dsimp [benchmarkParams]
  have hrad :
      1 + (0.021 : ℝ) ^ 2 + (10 * 5) ^ 2 * (1 + 0.504 ^ 2) + 2 * (10 * 5) * 0.504 * (1 - 10 * 5) +
        2 * 0.021 * (-1 + 10 * 5) - 2 * (10 * 5) * (1 - 0.504 * 0.021) = 569.556841 := by
    norm_num
  rw [hrad]
  have hlo : (23.863 : ℝ) < Real.sqrt 569.556841 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23.863)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 569.556841 < (23.8672 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23.8672)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

private lemma benchmarkParams_ssZB_bounds :
    (0.058 : ℝ) < ssZB benchmarkParams ∧ ssZB benchmarkParams < (0.060 : ℝ) := by
  rcases benchmarkParams_ssG_bounds with ⟨hg_lo, hg_hi⟩
  rw [ssZB_def, normBirth_at_cap zero_lt_one, steadyStateH_def, ← ssG_def]
  set g := ssG benchmarkParams
  have h1 : (0 : ℝ) < 1 + 10 * g := by linarith
  have h2 : (0 : ℝ) < 10 * (1 / (1 + 10 * g)) + (1 - 1 / (1 + 10 * g)) := by
    have heq : 10 * (1 / (1 + 10 * g)) + (1 - 1 / (1 + 10 * g)) = (10 + 10 * g) / (1 + 10 * g) := by
      field_simp; ring
    rw [heq]; positivity
  have h3 : 10 + g * 10 ≠ 0 := by linarith
  have h4 : 1 + g ≠ 0 := by linarith
  have heq :
      (1 / 2 : ℝ) / (10 * (1 / (1 + 10 * g)) + (1 - 1 / (1 + 10 * g))) =
        (1 + 10 * g) / (20 * (1 + g)) := by
    field_simp [h1.ne', h2.ne', h3, h4]
    field_simp [h3]
    ring
  change (0.058 : ℝ) < (1 / 2 : ℝ) / (10 * (1 / (1 + 10 * g)) + (1 - 1 / (1 + 10 * g))) ∧
    (1 / 2 : ℝ) / (10 * (1 / (1 + 10 * g)) + (1 - 1 / (1 + 10 * g))) < (0.060 : ℝ)
  rw [heq]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

private lemma benchmarkParams_coeff_bounds :
    (1 : ℝ) < tau benchmarkParams ∧
    (0 : ℝ) < coeffMM benchmarkParams ∧
    (0.20 : ℝ) < coeffMS benchmarkParams ∧
    (0 : ℝ) < coeffSM benchmarkParams ∧
    mu benchmarkParams < (0.14 : ℝ) := by
  rcases benchmarkParams_ssG_bounds with ⟨hg_lo, hg_hi⟩
  rcases benchmarkParams_ssZB_bounds with ⟨hz_lo, hz_hi⟩
  set g := ssG benchmarkParams
  set z := ssZB benchmarkParams
  have hg_pos : 0 < g := by linarith
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  have htau_gt : (1 : ℝ) < tau benchmarkParams := by
    rw [tau_def]; change (1 : ℝ) < z * (0.504 / g + 0.021 * 10 * g)
    have hdiv : (22.9 : ℝ) < 0.504 / g := by rw [lt_div_iff₀ hg_pos]; linarith
    nlinarith
  have hMM_pos : (0 : ℝ) < coeffMM benchmarkParams := by
    rw [coeffMM_def, SelectionParams.rhoH_def, SelectionParams.rhoL_def]
    change (0 : ℝ) <
      z * (((0.679 + 0.021) * 0.504 - 10 * (0.196 + 0.504) * 0.021 * g) / (0.504 - 0.021 * g))
    exact mul_pos (by linarith) (div_pos (by linarith) (by linarith))
  have hMS_gt : (0.20 : ℝ) < coeffMS benchmarkParams := by
    rw [coeffMS_def, SelectionParams.rhoH_def, SelectionParams.rhoL_def,
      steadyStateH_def, ← ssG_def]
    have h1 : (0 : ℝ) < 1 + 10 * g := by linarith
    have heq :
        (10 * (0.196 + 0.504) - (0.679 + 0.021)) /
          (10 * 0.504 / (1 - 1 / (1 + 10 * g)) - 0.021 / (1 / (1 + 10 * g))) =
          6.3 * g / ((1 + 10 * g) * (0.504 - 0.021 * g)) := by
      have hsub : 1 - 1 / (1 + 10 * g) = 10 * g / (1 + 10 * g) := by field_simp; ring
      rw [hsub]; field_simp; ring
    change (0.20 : ℝ) <
      (10 * (0.196 + 0.504) - (0.679 + 0.021)) /
        (10 * 0.504 / (1 - 1 / (1 + 10 * g)) - 0.021 / (1 / (1 + 10 * g)))
    rw [heq, lt_div_iff₀ (by nlinarith)]
    nlinarith
  have hSM_pos : (0 : ℝ) < coeffSM benchmarkParams := by
    rw [coeffSM_def, steadyStateH_def, ← ssG_def]
    have h1 : (0 : ℝ) < 1 + 10 * g := by linarith
    have hden_eq :
        10 * 0.504 * (1 / (1 + 10 * g)) - 0.021 * (1 - 1 / (1 + 10 * g)) =
          10 * (0.504 - 0.021 * g) / (1 + 10 * g) := by
      field_simp; ring
    have hden_pos :
        0 < 10 * 0.504 * (1 / (1 + 10 * g)) - 0.021 * (1 - 1 / (1 + 10 * g)) := by
      rw [hden_eq]; exact div_pos (by linarith) h1
    have hfac2_pos : 0 < 0.504 / g - 10 * 0.021 * g + 0.679 - 10 * 0.196 := by
      have hdiv : (22.9 : ℝ) < 0.504 / g := by rw [lt_div_iff₀ hg_pos]; linarith
      linarith
    change (0 : ℝ) <
      (10 * z ^ 2 * 0.504 * 0.021 /
        (10 * 0.504 * (1 / (1 + 10 * g)) - 0.021 * (1 - 1 / (1 + 10 * g)))) *
        (0.504 / g - 10 * 0.021 * g + 0.679 - 10 * 0.196)
    exact mul_pos (div_pos (by positivity) hden_pos) hfac2_pos
  have hmu_lt : mu benchmarkParams < (0.14 : ℝ) := by
    rw [mu_eq_explicit benchmarkParams benchmarkParams_non_neutral]
    change 10 * z *
        ((0.196 * 0.504 / g + 0.679 * 0.021 * g + 2 * 0.504 * 0.021) /
          (0.504 / g + 10 * 0.021 * g)) < (0.14 : ℝ)
    have hnum_lt : 0.196 * 0.504 / g + 0.679 * 0.021 * g + 2 * 0.504 * 0.021 < (5.0 : ℝ) := by
      have hdiv : 0.196 * 0.504 / g < (4.94 : ℝ) := by rw [div_lt_iff₀ hg_pos]; linarith
      linarith
    have hden_gt : (22.9 : ℝ) < 0.504 / g + 10 * 0.021 * g := by
      have hdiv : (22.9 : ℝ) < 0.504 / g := by rw [lt_div_iff₀ hg_pos]; linarith
      linarith
    have hquot_lt :
        (0.196 * 0.504 / g + 0.679 * 0.021 * g + 2 * 0.504 * 0.021) /
          (0.504 / g + 10 * 0.021 * g) < (0.22 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hquot_pos :
        0 < (0.196 * 0.504 / g + 0.679 * 0.021 * g + 2 * 0.504 * 0.021) /
          (0.504 / g + 10 * 0.021 * g) := by
      positivity
    nlinarith
  exact ⟨htau_gt, hMM_pos, hMS_gt, hSM_pos, hmu_lt⟩

/-- Strict positivity `0 < C_2[t^1]` of the linear variance growth rate on `benchmarkParams`. -/
theorem benchmarkParams_varSlope_pos : 0 < varSlope benchmarkParams := by
  rcases benchmarkParams_coeff_bounds with ⟨htau_gt, hMM_pos, hMS_gt, hSM_pos, hmu_lt⟩
  have hmu_pos : 0 < mu benchmarkParams := benchmarkParams_mu_pos
  have htau_pos : 0 < tau benchmarkParams := by linarith
  have hmu_div_lt : mu benchmarkParams / tau benchmarkParams < (0.14 : ℝ) := by
    rw [div_lt_iff₀ htau_pos]; linarith
  have hMM_div_pos : 0 < coeffMM benchmarkParams / tau benchmarkParams :=
    div_pos hMM_pos htau_pos
  have hbrack :
      0 < coeffMM benchmarkParams / tau benchmarkParams +
        coeffMS benchmarkParams - mu benchmarkParams / tau benchmarkParams := by
    linarith
  have hSM_div_pos : 0 < 2 * coeffSM benchmarkParams / tau benchmarkParams :=
    div_pos (by linarith) htau_pos
  rw [varSlope_def]
  nlinarith

/-- Non-trivial asymmetric two-daughter parameter set projecting onto `benchmarkParams`. -/
@[expose] def benchmarkTwoDaughter : TwoDaughterParams where
  alphaH1 := 0.120
  betaH1 := 0.304
  alphaH2 := 0.076
  betaH2 := 0.200
  alphaL1 := 0.400
  betaL1 := 0.015
  alphaL2 := 0.279
  betaL2 := 0.006
  rB := 10
  rD := 5
  alphaH1_nonneg := by norm_num
  alphaH2_nonneg := by norm_num
  alphaL1_nonneg := by norm_num
  alphaL2_nonneg := by norm_num
  betaH1_nonneg := by norm_num
  betaH2_nonneg := by norm_num
  betaL1_nonneg := by norm_num
  betaL2_nonneg := by norm_num
  rhoH1_le_one := by norm_num
  rhoH2_le_one := by norm_num
  rhoL1_le_one := by norm_num
  rhoL2_le_one := by norm_num
  barBetaH_pos := by norm_num
  barBetaL_pos := by norm_num
  barBetaH_lt_one := by norm_num
  barBetaL_lt_one := by norm_num
  barRhoH_le_one := by norm_num
  barRhoL_le_one := by norm_num
  rB_ge_one := by norm_num
  rD_ge_one := by norm_num

/-- `benchmarkTwoDaughter` projects to `benchmarkParams` and has asymmetric daughter rates. -/
theorem benchmarkTwoDaughter_toSelectionParams :
    benchmarkTwoDaughter.toSelectionParams = benchmarkParams ∧
      benchmarkTwoDaughter.alphaH1 ≠ benchmarkTwoDaughter.alphaH2 := by
  refine ⟨?_, ?_⟩
  · ext
    · rw [show benchmarkTwoDaughter.toSelectionParams.alphaH = benchmarkTwoDaughter.barAlphaH
          from rfl, TwoDaughterParams.barAlphaH_def]
      dsimp [benchmarkTwoDaughter, benchmarkParams]; norm_num
    · rw [show benchmarkTwoDaughter.toSelectionParams.alphaL = benchmarkTwoDaughter.barAlphaL
          from rfl, TwoDaughterParams.barAlphaL_def]
      dsimp [benchmarkTwoDaughter, benchmarkParams]; norm_num
    · rw [show benchmarkTwoDaughter.toSelectionParams.betaH = benchmarkTwoDaughter.barBetaH
          from rfl, TwoDaughterParams.barBetaH_def]
      dsimp [benchmarkTwoDaughter, benchmarkParams]; norm_num
    · rw [show benchmarkTwoDaughter.toSelectionParams.betaL = benchmarkTwoDaughter.barBetaL
          from rfl, TwoDaughterParams.barBetaL_def]
      dsimp [benchmarkTwoDaughter, benchmarkParams]; norm_num
    · rfl
    · rfl
  · dsimp [benchmarkTwoDaughter]; norm_num

/-- Parameter set in the sub-threshold regime `\beta_H + \beta_L < 1` with negative selection
`r_D = 10 > 1` whose steady-state high-affinity fraction exceeds the positive-selection ceiling
`1 - \beta_H`. -/
@[expose] def ceilingExceedingParams : SelectionParams where
  alphaH := 0.1
  alphaL := 0.6
  betaH := 0.5
  betaL := 0.1
  rB := 2
  rD := 10
  alphaH_nonneg := by norm_num
  alphaL_nonneg := by norm_num
  betaH_pos := by norm_num
  betaL_pos := by norm_num
  betaH_lt_one := by norm_num
  betaL_lt_one := by norm_num
  rhoH_le_one := by norm_num
  rhoL_le_one := by norm_num
  rB_ge_one := by norm_num
  rD_ge_one := by norm_num

/-- Joint non-vacuity witness for `negative_selection_necessary_of_gt_ceiling`: on
`ceilingExceedingParams`, `\beta_H + \beta_L = 0.6 < 1`, `1 - \beta_H = 0.5 < h(2, 10)`, and
`1 < r_D = 10`. -/
theorem ceilingExceedingParams_witness :
    ceilingExceedingParams.betaH + ceilingExceedingParams.betaL < 1 ∧
      1 - ceilingExceedingParams.betaH < steadyStateH ceilingExceedingParams ∧
      1 < ceilingExceedingParams.rD := by
  have hsum : ceilingExceedingParams.betaH + ceilingExceedingParams.betaL < 1 := by
    dsimp [ceilingExceedingParams]; norm_num
  have hgt : 1 - ceilingExceedingParams.betaH < steadyStateH ceilingExceedingParams := by
    rw [steadyStateH_def, gRatio_def, gHat_def]
    dsimp [ceilingExceedingParams]
    have hrad :
        1 + (0.1 : ℝ) ^ 2 + (2 * 10) ^ 2 * (1 + 0.5 ^ 2) + 2 * (2 * 10) * 0.5 * (1 - 2 * 10) +
          2 * 0.1 * (-1 + 2 * 10) - 2 * (2 * 10) * (1 - 0.5 * 0.1) = 86.81 := by
      norm_num
    rw [hrad]
    have hlo : (9.31 : ℝ) < Real.sqrt 86.81 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9.31)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hhi : Real.sqrt 86.81 < (9.32 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9.32)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    set g := (1 - (0.1 : ℝ) + (2 * 10) * (0.5 - 1) + Real.sqrt 86.81) / (2 * 0.1 * (2 * 10))
    have hg_pos : 0 < g := by dsimp [g]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have hg_lt : g < (0.055 : ℝ) := by dsimp [g]; rw [div_lt_iff₀ (by norm_num)]; linarith
    change (1 : ℝ) - 0.5 < 1 / (1 + 2 * g)
    rw [lt_div_iff₀ (by linarith)]
    linarith
  exact ⟨hsum, hgt, negative_selection_necessary_of_gt_ceiling ceilingExceedingParams hsum hgt⟩

/-! ## Section 2: Compiling Counterexamples for Source Discrepancies
(`README.md#formalization-notes`) -/

/-- Counterexample to the printed third summation-order identity in `\label{lem_sumorder}`: at
`m = 2` and `f k w = w`, the left-hand side equals `2`, whereas the unshifted right-hand side
evaluates to `0` (while `sum_swap_lt_two` gives `2`). -/
theorem counterexample_lem_sumorder_third :
    let f : ℕ → ℕ → ℝ := fun w _ ↦ (w : ℝ)
    (∑ k ∈ Finset.range (2 + 1), ∑ w ∈ Finset.range (k - 1), f k w) ≠
      (∑ k ∈ Finset.range (2 - 1), ∑ w ∈ Finset.Icc k (2 - 2), f w k) ∧
    (∑ k ∈ Finset.range (2 + 1), ∑ w ∈ Finset.range (k - 1), f k w) = 2 ∧
    (∑ k ∈ Finset.range (2 - 1), ∑ w ∈ Finset.Icc k (2 - 2), f w k) = 0 := by
  intro f
  have hL : (∑ k ∈ Finset.range (2 + 1), ∑ w ∈ Finset.range (k - 1), f k w) = 2 := by
    simp [f, Finset.sum_range_succ]
  have hR : (∑ k ∈ Finset.range (2 - 1), ∑ w ∈ Finset.Icc k (2 - 2), f w k) = 0 := by
    simp [f]
  refine ⟨?_, hL, hR⟩
  rw [hL, hR]
  norm_num

/-- Counterexample to the printed `p_0` formula in `\label{lem_ind}`: at `\tau = 1`, `m = 1`,
`d_0 = 0`, `d_1 = 1`, `z_0 = 0`, the printed formula evaluates to `2`, differing from the true
`dampedExpCoeff d (fun _ ↦ 0) 1 1 0 0 = 1` needed for `z(0) = 0`. -/
theorem counterexample_lem_ind_p0 :
    let d : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    let printedP0 : ℝ :=
      (0 : ℝ) + ∑ k ∈ Finset.range (1 + 1),
        dampedPolyCoeff d 1 1 k * (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / (1 : ℝ) ^ (k + 1))
    printedP0 = 2 ∧
      dampedExpCoeff d (fun _ ↦ 0) 1 1 0 0 = 1 ∧
      printedP0 ≠ dampedExpCoeff d (fun _ ↦ 0) 1 1 0 0 := by
  intro d printedP0
  have hq0 : dampedPolyCoeff d 1 1 0 = -1 := by
    rw [dampedPolyCoeff_apply]
    have hIcc : Finset.Icc 0 1 = insert 0 {1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [d, Nat.factorial]
  have hq1 : dampedPolyCoeff d 1 1 1 = 1 := by
    rw [dampedPolyCoeff_apply, Finset.Icc_self, Finset.sum_singleton]
    simp [d]
  have hp : printedP0 = 2 := by
    dsimp [printedP0]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hq0, hq1]
    simp [Nat.factorial]
    norm_num
  have htrue : dampedExpCoeff d (fun _ ↦ 0) 1 1 0 0 = 1 := by
    rw [dampedExpCoeff_zero, hq0]
    norm_num
  refine ⟨hp, htrue, ?_⟩
  rw [hp, htrue]
  norm_num

/-- Counterexample to the printed `q_0` formula in `\label{lem_nonind}`: at `\tau = 1`, `m = 0`,
`n = 0`, `d_0 = 1`, `c_0 = 0`, `z_0 = 0`, the printed formula using `d_k` evaluates to `1`,
differing from the true `purePolyCoeff d c 0 1 0 0 = 0` needed for `z(0) = 0`. -/
theorem counterexample_lem_nonind_q0 :
    let d : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun _ ↦ 0
    let printedQ0 : ℝ :=
      (0 : ℝ) + ∑ k ∈ Finset.range (0 + 1), d k * ((Nat.factorial k : ℝ) / (1 : ℝ) ^ (k + 1))
    printedQ0 = 1 ∧
      purePolyCoeff d c 0 1 0 0 = 0 ∧
      printedQ0 ≠ purePolyCoeff d c 0 1 0 0 := by
  intro d c printedQ0
  have hq : printedQ0 = 1 := by
    dsimp [printedQ0]
    simp [d]
  have htrue : purePolyCoeff d c 0 1 0 0 = 0 := by
    rw [purePolyCoeff_zero, pureExpCoeff_apply, Finset.Icc_self, Finset.sum_singleton]
    simp [c]
  refine ⟨hq, htrue, ?_⟩
  rw [hq, htrue]
  norm_num

/-- Printed first-moment expression `\mathcal{M}_1(t)` from Section V and Appendix D, omitting
`- \mu` in the numerator of `(M_M + \tau M_S + \theta_1^S - \mu) / \tau`. -/
@[expose] def printedM1 (tau mu coeffMM coeffMS thetaS1 thetaM1 t : ℝ) : ℝ :=
  mu * t + (coeffMM + tau * coeffMS + thetaS1) / tau +
    (thetaM1 - (coeffMM + tau * coeffMS + thetaS1) / tau) * Real.exp (-tau * t)

/-- Definitional equality for `printedM1`. -/
theorem printedM1_def (tau mu coeffMM coeffMS thetaS1 thetaM1 : ℝ) :
    printedM1 tau mu coeffMM coeffMS thetaS1 thetaM1 = fun t ↦
      mu * t + (coeffMM + tau * coeffMS + thetaS1) / tau +
        (thetaM1 - (coeffMM + tau * coeffMS + thetaS1) / tau) * Real.exp (-tau * t) := rfl

/-- Counterexample showing `printedM1` violates `\partial_t \mathcal{M}_1 = -\tau \mathcal{M}_1 +
\mathcal{S}_1 + M_M + \tau M_S` by an additive discrepancy of `\mu \ne 0` whenever `\tau \ne 0`
and `\mu \ne 0` (and in particular on `benchmarkParams`). -/
theorem counterexample_printedM1_ode {tau mu : ℝ} (htau : tau ≠ 0) (hmu : mu ≠ 0)
    (coeffMM coeffMS thetaS1 thetaM1 t : ℝ) :
    ¬ HasDerivAt (printedM1 tau mu coeffMM coeffMS thetaS1 thetaM1)
      (-tau * printedM1 tau mu coeffMM coeffMS thetaS1 thetaM1 t +
        solS1 tau mu thetaS1 t + coeffMM + tau * coeffMS) t := by
  intro hwrong
  rw [printedM1_def] at hwrong
  set c := (coeffMM + tau * coeffMS + thetaS1) / tau
  have hlin : HasDerivAt (fun s : ℝ ↦ mu * s + c) mu t := by
    simpa using ((hasDerivAt_id t).const_mul mu).add_const c
  have hexp_base : HasDerivAt (fun s : ℝ ↦ Real.exp (-tau * s)) (-tau * Real.exp (-tau * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -tau * s) (-tau) t := by
      simpa using (hasDerivAt_id t).const_mul (-tau)
    exact ((Real.hasDerivAt_exp (-tau * t)).comp t h1).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ (thetaM1 - c) * Real.exp (-tau * s))
      ((thetaM1 - c) * (-tau * Real.exp (-tau * t))) t :=
    hexp_base.const_mul (thetaM1 - c)
  have htrue :
      HasDerivAt (fun s : ℝ ↦ mu * s + c + (thetaM1 - c) * Real.exp (-tau * s))
        (-tau * (mu * t + c + (thetaM1 - c) * Real.exp (-tau * t)) +
          solS1 tau mu thetaS1 t + coeffMM + tau * coeffMS + mu) t := by
    convert hlin.add hexp using 1
    simp only [solS1_apply]
    have hc : tau * c = coeffMM + tau * coeffMS + thetaS1 := by
      dsimp [c]; field_simp [htau]
    calc
      -tau * (mu * t + c + (thetaM1 - c) * Real.exp (-tau * t)) +
          (tau * mu * t + thetaS1) + coeffMM + tau * coeffMS + mu
        = -tau * (mu * t + (thetaM1 - c) * Real.exp (-tau * t)) - tau * c +
            (tau * mu * t + thetaS1) + coeffMM + tau * coeffMS + mu := by ring
      _ = -tau * (mu * t + (thetaM1 - c) * Real.exp (-tau * t)) -
            (coeffMM + tau * coeffMS + thetaS1) +
            (tau * mu * t + thetaS1) + coeffMM + tau * coeffMS + mu := by rw [hc]
      _ = mu + (thetaM1 - c) * (-tau * Real.exp (-tau * t)) := by ring
  have heq := htrue.unique hwrong
  dsimp only at heq
  have hmu0 : mu = 0 := by linear_combination heq
  exact hmu hmu0

/-- Specialization of `counterexample_printedM1_ode` to `benchmarkParams`. -/
theorem counterexample_printedM1_benchmark (thetaS1 thetaM1 t : ℝ) :
    ¬ HasDerivAt
      (printedM1 (tau benchmarkParams) (mu benchmarkParams)
        (coeffMM benchmarkParams) (coeffMS benchmarkParams) thetaS1 thetaM1)
      (-tau benchmarkParams *
          printedM1 (tau benchmarkParams) (mu benchmarkParams)
            (coeffMM benchmarkParams) (coeffMS benchmarkParams) thetaS1 thetaM1 t +
        solS1 (tau benchmarkParams) (mu benchmarkParams) thetaS1 t +
        coeffMM benchmarkParams + tau benchmarkParams * coeffMS benchmarkParams) t :=
  counterexample_printedM1_ode
    (ne_of_gt benchmarkParams_tau_pos) (ne_of_gt benchmarkParams_mu_pos)
    (coeffMM benchmarkParams) (coeffMS benchmarkParams) thetaS1 thetaM1 t

/-- Printed formula `\eqref{eq_qS0}` (line 1140) with free index `c_k^{S(a+1)}` in place of
`c_w^{S(a+1)}`. -/
@[expose] def printedCoeffQS0 (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) : ℝ :=
  thetaS (a + 1) +
    ∑ w ∈ Finset.range a,
      ((Nat.factorial w : ℝ) / tau p ^ (w + 1)) * coeffCS p thetaS thetaM (a + 1) k

/-- Definitional equality for `printedCoeffQS0`. -/
theorem printedCoeffQS0_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    printedCoeffQS0 p thetaS thetaM a k =
      thetaS (a + 1) +
        ∑ w ∈ Finset.range a,
          ((Nat.factorial w : ℝ) / tau p ^ (w + 1)) * coeffCS p thetaS thetaM (a + 1) k := rfl

/-- Printed formula `\eqref{eq_pSk}` (line 1141) with denominator `\tau^{w+1}` and `c_k^{S(a-1)}`
in place of `\tau^{w-k+1}` and `c_w^{S(a+1)}`. -/
@[expose] def printedCoeffPS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) : ℝ :=
  -∑ w ∈ Finset.Ico k a,
    coeffCS p thetaS thetaM (a - 1) k *
      ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau p ^ (w + 1))

/-- Definitional equality for `printedCoeffPS`. -/
theorem printedCoeffPS_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    printedCoeffPS p thetaS thetaM a k =
      -∑ w ∈ Finset.Ico k a,
        coeffCS p thetaS thetaM (a - 1) k *
          ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau p ^ (w + 1)) := rfl

private lemma benchmarkParams_coeffCS_two_zero_ne_zero :
    coeffCS benchmarkParams (fun _ ↦ 0) (fun _ ↦ 0) 2 0 ≠ 0 := by
  rcases benchmarkParams_coeff_bounds with ⟨htau_gt, hMM_pos, hMS_gt, hSM_pos, hmu_lt⟩
  have htau_pos : 0 < tau benchmarkParams := by linarith
  have htau_ne : tau benchmarkParams ≠ 0 := ne_of_gt htau_pos
  have hqM10 :
      coeffQM benchmarkParams (fun _ ↦ 0) (fun _ ↦ 0) 1 0 =
        (coeffMM benchmarkParams + tau benchmarkParams * coeffMS benchmarkParams -
          mu benchmarkParams) / tau benchmarkParams := by
    have h0 := coeffQM_subdiag_succ benchmarkParams (fun _ ↦ 0) (fun _ ↦ 0) 0
    have hqS0 : coeffQS benchmarkParams (fun _ ↦ 0) (fun _ ↦ 0) 1 0 = 0 := by
      rw [coeffQS_succ]; simp
    rw [h0, hqS0]
    simp only [zero_add, pow_zero, Nat.cast_one, mul_one]
    field_simp [htau_ne]
    ring
  have hpM10 : coeffPM benchmarkParams (fun _ ↦ 0) (fun _ ↦ 0) 1 0 < 0 := by
    rw [coeffPM_succ]
    simp only [↓reduceIte, zero_sub, hqM10]
    have hnum_pos :
        0 < coeffMM benchmarkParams + tau benchmarkParams * coeffMS benchmarkParams -
          mu benchmarkParams := by
      nlinarith
    exact neg_lt_zero.mpr (div_pos hnum_pos htau_pos)
  rw [coeffCS_succ]
  simp only [Nat.cast_add, Nat.cast_one, Nat.sub_self, Finset.Ico_self, Finset.sum_empty,
    mul_zero, add_zero]
  have hprod :
      ((1 + 1 : ℝ) * coeffSM benchmarkParams *
        coeffPM benchmarkParams (fun _ ↦ 0) (fun _ ↦ 0) 1 0) < 0 := by
    nlinarith
  exact ne_of_lt hprod

/-- Counterexamples to `\eqref{eq_qS0}` and `\eqref{eq_pSk}` on `benchmarkParams` at `a = 1`:
`printedCoeffQS0 ... 1 1` and `printedCoeffPS ... 1 0` both vanish, whereas the true coefficients
`coeffQS ... 2 0` and `coeffPS ... 2 0` are nonzero (and substituting either printed value
violates `\mathcal{S}_2(0) = \theta_2^S = 0`). -/
theorem counterexample_eq_qS0_and_eq_pSk :
    let thetaS : ℕ → ℝ := fun _ ↦ 0
    let thetaM : ℕ → ℝ := fun _ ↦ 0
    printedCoeffQS0 benchmarkParams thetaS thetaM 1 1 = 0 ∧
      printedCoeffQS0 benchmarkParams thetaS thetaM 1 1 ≠
        coeffQS benchmarkParams thetaS thetaM 2 0 ∧
      printedCoeffPS benchmarkParams thetaS thetaM 1 0 = 0 ∧
      printedCoeffPS benchmarkParams thetaS thetaM 1 0 ≠
        coeffPS benchmarkParams thetaS thetaM 2 0 := by
  intro thetaS thetaM
  have htau_ne : tau benchmarkParams ≠ 0 := ne_of_gt benchmarkParams_tau_pos
  have hcs20 : coeffCS benchmarkParams thetaS thetaM 2 0 ≠ 0 :=
    benchmarkParams_coeffCS_two_zero_ne_zero
  have hqS0_print : printedCoeffQS0 benchmarkParams thetaS thetaM 1 1 = 0 := by
    dsimp [printedCoeffQS0, thetaS]
    simp [coeffCS_succ, coeffPM_eq_zero_of_le]
  have hqS0_true :
      coeffQS benchmarkParams thetaS thetaM 2 0 =
        coeffCS benchmarkParams thetaS thetaM 2 0 / tau benchmarkParams := by
    rw [coeffQS_succ]
    simp [thetaS, div_eq_mul_inv, mul_comm]
  have hpS0_print : printedCoeffPS benchmarkParams thetaS thetaM 1 0 = 0 := by
    dsimp [printedCoeffPS]
    simp
  have hpS0_true :
      coeffPS benchmarkParams thetaS thetaM 2 0 =
        -(coeffCS benchmarkParams thetaS thetaM 2 0 / tau benchmarkParams) := by
    rw [coeffPS_succ, show Finset.Ico 0 1 = {0} by decide, Finset.sum_singleton]
    simp [div_eq_mul_inv]
  refine ⟨hqS0_print, ?_, hpS0_print, ?_⟩
  · rw [hqS0_print, hqS0_true]
    exact Ne.symm (div_ne_zero hcs20 htau_ne)
  · rw [hpS0_print, hpS0_true]
    exact Ne.symm (neg_ne_zero.mpr (div_ne_zero hcs20 htau_ne))

end Papers.arxiv_2312_05785
