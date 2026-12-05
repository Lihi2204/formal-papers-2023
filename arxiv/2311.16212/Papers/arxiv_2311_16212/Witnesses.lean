module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, "Lebesgue's test for general
Dirichlet's integrals", arXiv:2311.16212 (v1), https://arxiv.org/abs/2311.16212v1. Original paper
copyright (c) 2023 N. Areshidze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2311_16212/README.md. -/

public import Papers.arxiv_2311_16212.LebesgueTest

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Non-Degenerate Benchmark Functions Satisfying the Lebesgue Test Hypotheses

Concrete, non-constant, non-periodic functions in Taberski's class $E$ with nontrivial symmetric
second differences that jointly satisfy all hypotheses of the pointwise and uniform Lebesgue
convergence tests for general Dirichlet integrals in N. Areshidze, *Lebesgue's test for general
Dirichlet's integrals* (`arXiv:2311.16212v1`).

## Main declarations

- **Pointwise benchmark `Papers.arxiv_2311_16212.rationalBell` at $x_0 = 0$**:
  - `Papers.arxiv_2311_16212.rationalBell`: the smooth rational bell function
    $t \mapsto 1 + t^2 / (1 + t^2)^2$, with unfolding and symmetry lemmas
    `Papers.arxiv_2311_16212.rationalBell_def`,
    `Papers.arxiv_2311_16212.rationalBell_apply`,
    `Papers.arxiv_2311_16212.rationalBell_zero`, and
    `Papers.arxiv_2311_16212.rationalBell_neg`.
  - `Papers.arxiv_2311_16212.rationalBell_one_ne_zero` and
    `Papers.arxiv_2311_16212.not_periodic_rationalBell`: `rationalBell` is non-constant and admits
    no positive period.
  - `Papers.arxiv_2311_16212.symmetricSecondDiff_rationalBell_zero` and
    `Papers.arxiv_2311_16212.symmetricSecondDiff_rationalBell_zero_pos`: at $x_0 = 0$, the
    symmetric second difference $\phi_0(t) = 2 t^2 / (1 + t^2)^2$ is strictly positive for all
    $t \ne 0$.
  - `Papers.arxiv_2311_16212.isTaberskiClassE_rationalBell`,
    `Papers.arxiv_2311_16212.isLittleO_symmetricSecondDiffIntegral_rationalBell_zero`,
    `Papers.arxiv_2311_16212.isLittleO_symmetricSecondDiffIntegral_rationalBell_atTop`,
    `Papers.arxiv_2311_16212.tendsto_lebesgueDiffIntegral_rationalBell`, and
    `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_rationalBell`: `rationalBell` jointly
    satisfies all hypotheses of the pointwise Lebesgue test at $x_0 = 0$, yielding
    $S_n^l(0; \mathrm{rationalBell}) \to 1$.
- **Uniform benchmark `Papers.arxiv_2311_16212.shiftedQuarticBump` on $[-1, 1]$**:
  - `Papers.arxiv_2311_16212.shiftedQuarticBump`: the compactly supported $C^1$ quartic bump
    function equal to $((t - 3)^2 - 1)^2$ on $[2, 4]$ and $0$ outside $[2, 4]$, with evaluation
    lemmas `Papers.arxiv_2311_16212.shiftedQuarticBump_def`,
    `Papers.arxiv_2311_16212.shiftedQuarticBump_apply`,
    `Papers.arxiv_2311_16212.shiftedQuarticBump_three`,
    `Papers.arxiv_2311_16212.shiftedQuarticBump_of_lt_two`, and
    `Papers.arxiv_2311_16212.shiftedQuarticBump_of_four_le`.
  - `Papers.arxiv_2311_16212.not_periodic_shiftedQuarticBump` and
    `Papers.arxiv_2311_16212.symmetricSecondDiff_shiftedQuarticBump_eval_one`:
    `shiftedQuarticBump` has no positive period and has a nontrivial symmetric second difference
    $\phi_x(3 - x) = 1$ at every point $x \in [-1, 1]$.
  - `Papers.arxiv_2311_16212.abs_shiftedQuarticBump_sub_le` and
    `Papers.arxiv_2311_16212.continuous_shiftedQuarticBump`: global Lipschitz estimate with
    constant $4$ and continuity on $\mathbb{R}$.
  - `Papers.arxiv_2311_16212.isTaberskiClassE_shiftedQuarticBump`,
    `tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_zero`,
    `tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_atTop`,
    `Papers.arxiv_2311_16212.tendstoUniformlyOn_lebesgueDiffIntegral_shiftedQuarticBump`, and
    `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_shiftedQuarticBump`:
    `shiftedQuarticBump` jointly satisfies all hypotheses of the uniform Lebesgue test on
    $[-1, 1]$, yielding uniform convergence of $S_n^l(\cdot; \mathrm{shiftedQuarticBump})$ on
    $[-1, 1]$.

## Source correspondence

- Definition 1 (`main.tex:65-71`): `Papers.arxiv_2311_16212.isTaberskiClassE_rationalBell`,
  `Papers.arxiv_2311_16212.isTaberskiClassE_shiftedQuarticBump`, alongside non-periodicity
  relative to Remark 1 (`main.tex:73-78`) in `Papers.arxiv_2311_16212.not_periodic_rationalBell`
  and `Papers.arxiv_2311_16212.not_periodic_shiftedQuarticBump`.
- Pointwise Lebesgue test hypotheses, Eqs. (7)-(8) (`main.tex:125-138`):
  `Papers.arxiv_2311_16212.isLittleO_symmetricSecondDiffIntegral_rationalBell_zero`,
  `Papers.arxiv_2311_16212.isLittleO_symmetricSecondDiffIntegral_rationalBell_atTop`,
  `Papers.arxiv_2311_16212.tendsto_lebesgueDiffIntegral_rationalBell`.
- Uniform Lebesgue test hypotheses on $[a, b]$, Eqs. (7)-(8) (`main.tex:125-138`):
  `tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_zero`,
  `tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_atTop`,
  `Papers.arxiv_2311_16212.tendstoUniformlyOn_lebesgueDiffIntegral_shiftedQuarticBump`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16212

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-! ### Pointwise Benchmark `rationalBell` at $x_0 = 0$ -/

/-- The smooth rational bell function $t \mapsto 1 + t^2 / (1 + t^2)^2$ on $\mathbb{R}$, serving
as a non-constant, non-periodic benchmark in Taberski's class $E$ for the pointwise Lebesgue test
at $x_0 = 0$. -/
def rationalBell (t : ℝ) : ℝ :=
  1 + t ^ 2 / (1 + t ^ 2) ^ 2

/-- Definitional unfolding of `rationalBell`. -/
theorem rationalBell_def :
    rationalBell = fun t : ℝ ↦ 1 + t ^ 2 / (1 + t ^ 2) ^ 2 := by
  rfl

/-- Pointwise evaluation of `rationalBell`. -/
@[grind =]
theorem rationalBell_apply (t : ℝ) :
    rationalBell t = 1 + t ^ 2 / (1 + t ^ 2) ^ 2 := by
  rfl

/-- At the origin $t = 0$, `rationalBell 0 = 1`. -/
@[simp, grind =]
theorem rationalBell_zero : rationalBell 0 = 1 := by
  rw [rationalBell_apply]
  norm_num

/-- `rationalBell` is an even function on $\mathbb{R}$. -/
@[simp, grind =]
theorem rationalBell_neg (t : ℝ) : rationalBell (-t) = rationalBell t := by
  rw [rationalBell_apply, rationalBell_apply, neg_sq]

/-- `rationalBell` is non-constant: `rationalBell 1 ≠ rationalBell 0`. -/
theorem rationalBell_one_ne_zero : rationalBell 1 ≠ rationalBell 0 := by
  rw [rationalBell_apply, rationalBell_zero]
  norm_num

/-- `rationalBell` has no positive period $m > 0$. -/
theorem not_periodic_rationalBell {m : ℝ} (hm : 0 < m) :
    ¬ Function.Periodic rationalBell m := by
  intro hper
  have heq : rationalBell m = rationalBell 0 := by
    simpa only [zero_add] using hper 0
  rw [rationalBell_apply, rationalBell_zero] at heq
  have hpos : 0 < m ^ 2 / (1 + m ^ 2) ^ 2 := by positivity
  linarith

/-- At $x_0 = 0$, the symmetric second difference of `rationalBell` equals
$2 t^2 / (1 + t^2)^2$. -/
theorem symmetricSecondDiff_rationalBell_zero (t : ℝ) :
    symmetricSecondDiff rationalBell 0 t = 2 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
  rw [symmetricSecondDiff_apply, zero_add, zero_sub, rationalBell_neg, rationalBell_zero,
    rationalBell_apply]
  ring

/-- For every nonzero displacement $t \ne 0$, the symmetric second difference
$\phi_0(t)$ of `rationalBell` at $0$ is strictly positive. -/
theorem symmetricSecondDiff_rationalBell_zero_pos {t : ℝ} (ht : t ≠ 0) :
    0 < symmetricSecondDiff rationalBell 0 t := by
  rw [symmetricSecondDiff_rationalBell_zero]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  positivity

private lemma continuous_rationalBell : Continuous rationalBell := by
  rw [rationalBell_def]
  refine continuous_const.add (Continuous.div (continuous_pow 2) ?_ ?_)
  · exact (continuous_const.add (continuous_pow 2)).pow 2
  · intro t
    positivity

private lemma abs_rationalBell_le_two (t : ℝ) : |rationalBell t| ≤ 2 := by
  rw [rationalBell_apply]
  have hnonneg : 0 ≤ 1 + t ^ 2 / (1 + t ^ 2) ^ 2 := by positivity
  rw [abs_of_nonneg hnonneg]
  have hden : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have hnum : t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hdiv : t ^ 2 / (1 + t ^ 2) ^ 2 ≤ 1 := (div_le_one hden).mpr hnum
  linarith

/-- `rationalBell` belongs to Taberski's class $E$. -/
theorem isTaberskiClassE_rationalBell : IsTaberskiClassE rationalBell :=
  IsTaberskiClassE.of_abs_le continuous_rationalBell.locallyIntegrable abs_rationalBell_le_two

private lemma integral_inv_sq_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (fun t : ℝ ↦ t ^ (-2 : ℤ)) (Set.uIcc a b) := by
    intro t _
    dsimp only
    rw [zpow_neg, zpow_two, sq]
  rw [intervalIntegral.integral_congr hcongr, integral_zpow]
  · have hsub : (-2 : ℤ) + 1 = -1 := by norm_num
    rw [hsub, zpow_neg_one, zpow_neg_one]
    norm_num
    ring
  · right
    refine ⟨by norm_num, fun hmem ↦ ?_⟩
    rw [Set.uIcc_of_le hab] at hmem
    linarith [hmem.1]

private lemma integral_one_div_one_add_sq_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (1 : ℝ) / (1 + t ^ 2) ^ 2) ≤ 2 := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) / (1 + t ^ 2) ^ 2) := by
    refine Continuous.div continuous_const ((continuous_const.add (continuous_pow 2)).pow 2) ?_
    intro t
    positivity
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / (1 + t ^ 2) ^ 2) volume u v :=
    fun u v ↦ hcont.intervalIntegrable u v
  let M : ℝ := max 1 b
  have h1M : 1 ≤ M := le_max_left 1 b
  have hbM : b ≤ M := le_max_right 1 b
  have hmono : (∫ t in a..b, (1 : ℝ) / (1 + t ^ 2) ^ 2) ≤
      ∫ t in (0 : ℝ)..M, (1 : ℝ) / (1 + t ^ 2) ^ 2 :=
    intervalIntegral.integral_mono_interval ha hab hbM
      (Eventually.of_forall fun t ↦ by positivity) (hint 0 M)
  have hsplit : (∫ t in (0 : ℝ)..M, (1 : ℝ) / (1 + t ^ 2) ^ 2) =
      (∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t ^ 2) ^ 2) +
        ∫ t in (1 : ℝ)..M, (1 : ℝ) / (1 + t ^ 2) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 M)).symm
  have hpart1 : (∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t ^ 2) ^ 2) ≤ 1 := by
    calc
      (∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t ^ 2) ^ 2)
          ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on zero_le_one (hint 0 1)
              intervalIntegrable_const fun t _ ↦ ?_
            have hden : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
            exact div_le_one_of_le₀ hden (by positivity)
      _ = 1 := by simp
  have hpart2 : (∫ t in (1 : ℝ)..M, (1 : ℝ) / (1 + t ^ 2) ^ 2) ≤ 1 := by
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹) volume 1 M := by
      refine (ContinuousOn.inv₀ (continuous_pow 2).continuousOn ?_).intervalIntegrable_of_Icc h1M
      intro t ht
      exact pow_ne_zero 2 (by linarith [ht.1])
    calc
      (∫ t in (1 : ℝ)..M, (1 : ℝ) / (1 + t ^ 2) ^ 2)
          ≤ ∫ t in (1 : ℝ)..M, (t ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on h1M (hint 1 M) hint_inv fun t ht ↦ ?_
            rw [one_div]
            have ht2 : 0 < t ^ 2 := by nlinarith [ht.1]
            have hle : t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
            exact inv_anti₀ ht2 hle
      _ = 1⁻¹ - M⁻¹ := integral_inv_sq_Icc zero_lt_one h1M
      _ ≤ 1 := by
        have hM_inv : 0 ≤ M⁻¹ := inv_nonneg.mpr (zero_le_one.trans h1M)
        linarith
  linarith

/-- At $x_0 = 0$, the integrated symmetric second difference of `rationalBell` satisfies
$\Phi_0(h) = o(h)$ as $h \to 0$. -/
theorem isLittleO_symmetricSecondDiffIntegral_rationalBell_zero :
    symmetricSecondDiffIntegral rationalBell 0 =o[𝓝 0] id := by
  rw [isLittleO_symmetricSecondDiffIntegral_nhds_zero_iff]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hbound : ∀ h : ℝ, 0 ≤ h → symmetricSecondDiffIntegral rationalBell 0 h ≤ 2 * h ^ 3 := by
    intro h hh
    rw [symmetricSecondDiffIntegral_apply]
    have hint :=
      intervalIntegrable_abs_symmetricSecondDiff continuous_rationalBell.locallyIntegrable 0 0 h
    calc
      (∫ t in (0 : ℝ)..h, |symmetricSecondDiff rationalBell 0 t|)
          ≤ ∫ _ in (0 : ℝ)..h, 2 * h ^ 2 := by
            refine intervalIntegral.integral_mono_on hh hint intervalIntegrable_const fun t ht ↦ ?_
            rw [symmetricSecondDiff_rationalBell_zero, abs_of_nonneg (by positivity)]
            have hden : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
            have hdiv : 2 * t ^ 2 / (1 + t ^ 2) ^ 2 ≤ 2 * t ^ 2 :=
              div_le_self (by positivity) hden
            have ht_sq : t ^ 2 ≤ h ^ 2 := by nlinarith [ht.1, ht.2]
            linarith
      _ = 2 * h ^ 3 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
  let δ : ℝ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hh0 : 0 ≤ h := hh.1.le
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hhε : h ≤ ε / 2 := hh.2.le.trans (min_le_right _ _)
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (symmetricSecondDiffIntegral_nonneg 0 hh0), abs_of_nonneg hh0]
  have hsq : h ^ 3 ≤ (ε / 2) * h := by
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have hmul : h ^ 3 ≤ h * h := by nlinarith
    nlinarith
  linarith [hbound h hh0]

/-- At $x_0 = 0$, the integrated symmetric second difference of `rationalBell` satisfies
$\Phi_0(h) = o(h)$ as $h \to +\infty$. -/
theorem isLittleO_symmetricSecondDiffIntegral_rationalBell_atTop :
    symmetricSecondDiffIntegral rationalBell 0 =o[atTop] id := by
  have hbound : ∀ h : ℝ, 0 ≤ h → symmetricSecondDiffIntegral rationalBell 0 h ≤ 4 := by
    intro h hh
    let M : ℝ := max 1 h
    have h1M : 1 ≤ M := le_max_left 1 h
    have hhM : h ≤ M := le_max_right 1 h
    have hint : ∀ a b : ℝ,
        IntervalIntegrable (fun t : ℝ ↦ |symmetricSecondDiff rationalBell 0 t|) volume a b :=
      intervalIntegrable_abs_symmetricSecondDiff continuous_rationalBell.locallyIntegrable 0
    have hmono : symmetricSecondDiffIntegral rationalBell 0 h ≤
        symmetricSecondDiffIntegral rationalBell 0 M :=
      symmetricSecondDiffIntegral_mono continuous_rationalBell.locallyIntegrable 0 hh hhM
    rw [symmetricSecondDiffIntegral_apply, symmetricSecondDiffIntegral_apply] at hmono
    have hsplit : (∫ t in (0 : ℝ)..M, |symmetricSecondDiff rationalBell 0 t|) =
        (∫ t in (0 : ℝ)..1, |symmetricSecondDiff rationalBell 0 t|) +
          ∫ t in (1 : ℝ)..M, |symmetricSecondDiff rationalBell 0 t| :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 M)).symm
    have hpart1 : (∫ t in (0 : ℝ)..1, |symmetricSecondDiff rationalBell 0 t|) ≤ 2 := by
      calc
        (∫ t in (0 : ℝ)..1, |symmetricSecondDiff rationalBell 0 t|)
            ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
              refine intervalIntegral.integral_mono_on zero_le_one (hint 0 1)
                intervalIntegrable_const fun t _ ↦ ?_
              rw [symmetricSecondDiff_rationalBell_zero, abs_of_nonneg (by positivity)]
              have hden : 0 < (1 + t ^ 2) ^ 2 := by positivity
              have hnum : t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
              have hdiv : t ^ 2 / (1 + t ^ 2) ^ 2 ≤ 1 := (div_le_one hden).mpr hnum
              have heq : 2 * t ^ 2 / (1 + t ^ 2) ^ 2 = 2 * (t ^ 2 / (1 + t ^ 2) ^ 2) := by ring
              linarith
        _ = 2 := by simp
    have hpart2 : (∫ t in (1 : ℝ)..M, |symmetricSecondDiff rationalBell 0 t|) ≤ 2 := by
      have hint_inv : IntervalIntegrable (fun t : ℝ ↦ 2 * (t ^ 2)⁻¹) volume 1 M := by
        refine ((ContinuousOn.inv₀ (continuous_pow 2).continuousOn ?_).const_smul
          (c := (2 : ℝ))).intervalIntegrable_of_Icc h1M
        intro t ht
        exact pow_ne_zero 2 (by linarith [ht.1])
      calc
        (∫ t in (1 : ℝ)..M, |symmetricSecondDiff rationalBell 0 t|)
            ≤ ∫ t in (1 : ℝ)..M, 2 * (t ^ 2)⁻¹ := by
              refine intervalIntegral.integral_mono_on h1M (hint 1 M) hint_inv fun t ht ↦ ?_
              rw [symmetricSecondDiff_rationalBell_zero, abs_of_nonneg (by positivity)]
              have ht2 : 0 < t ^ 2 := by nlinarith [ht.1]
              have hden : 0 < (1 + t ^ 2) ^ 2 := by positivity
              have ht4 : t ^ 4 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
              rw [← sub_nonneg]
              have hne1 : (1 + t ^ 2) ^ 2 ≠ 0 := hden.ne'
              have hne2 : t ^ 2 ≠ 0 := ht2.ne'
              have hdiff : 2 * (t ^ 2)⁻¹ - 2 * t ^ 2 / (1 + t ^ 2) ^ 2 =
                  2 * ((1 + t ^ 2) ^ 2 - t ^ 4) / (t ^ 2 * (1 + t ^ 2) ^ 2) := by
                field_simp [hne1, hne2]
              rw [hdiff]
              exact div_nonneg (by linarith) (by positivity)
        _ = 2 * (1⁻¹ - M⁻¹) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc zero_lt_one h1M]
        _ ≤ 2 := by
          have hM_inv : 0 ≤ M⁻¹ := inv_nonneg.mpr (zero_le_one.trans h1M)
          linarith
    rw [symmetricSecondDiffIntegral_apply]
    linarith
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (max 0 (4 / ε))] with h hh
  have hh0 : 0 ≤ h := (le_max_left _ _).trans hh
  have hhε : 4 / ε ≤ h := (le_max_right _ _).trans hh
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (symmetricSecondDiffIntegral_nonneg 0 hh0), abs_of_nonneg hh0]
  have h4 : (4 : ℝ) ≤ ε * h := by
    have hmul := (div_le_iff₀ hε).mp hhε
    linarith
  exact (hbound h hh0).trans h4

private lemma abs_symmetricSecondDiff_rationalBell_sub_div_le {t η : ℝ} (hη : 0 < η)
    (ht : η ≤ t) :
    |symmetricSecondDiff rationalBell 0 t - symmetricSecondDiff rationalBell 0 (t + η)| / t ≤
      6 * η * ((1 : ℝ) / (1 + t ^ 2) ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le hη ht
  rw [symmetricSecondDiff_rationalBell_zero, symmetricSecondDiff_rationalBell_zero]
  let A : ℝ := t * (1 + (t + η) ^ 2)
  let B : ℝ := (t + η) * (1 + t ^ 2)
  have hden1 : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have hden2 : 0 < (1 + (t + η) ^ 2) ^ 2 := by positivity
  have hfrac : 2 * t ^ 2 / (1 + t ^ 2) ^ 2 - 2 * (t + η) ^ 2 / (1 + (t + η) ^ 2) ^ 2 =
      2 * (A ^ 2 - B ^ 2) / ((1 + t ^ 2) ^ 2 * (1 + (t + η) ^ 2) ^ 2) := by
    dsimp only [A, B]
    field_simp [hden1.ne', hden2.ne']
  have hAB_sub : |A - B| ≤ η * (1 + (t + η) ^ 2) := by
    have hid : A - B = η * (t * (t + η) - 1) := by
      dsimp only [A, B]
      ring
    rw [hid, abs_mul, abs_of_pos hη]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (t + η)]
    · have hle : t * (t + η) ≤ (t + η) ^ 2 := by nlinarith
      linarith
  have hAB_add_nonneg : 0 ≤ A + B := by
    dsimp only [A, B]
    positivity
  have hAB_add : A + B ≤ 3 * t * (1 + (t + η) ^ 2) := by
    dsimp only [A, B]
    have h1 : 1 + t ^ 2 ≤ 1 + (t + η) ^ 2 := by nlinarith
    have h2 : t + η ≤ 2 * t := by linarith
    nlinarith
  have hsq_diff : |A ^ 2 - B ^ 2| ≤ 3 * η * t * (1 + (t + η) ^ 2) ^ 2 := by
    have hfac : A ^ 2 - B ^ 2 = (A - B) * (A + B) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hAB_add_nonneg]
    calc
      |A - B| * (A + B)
          ≤ (η * (1 + (t + η) ^ 2)) * (3 * t * (1 + (t + η) ^ 2)) :=
            mul_le_mul hAB_sub hAB_add hAB_add_nonneg (by positivity)
      _ = 3 * η * t * (1 + (t + η) ^ 2) ^ 2 := by ring
  rw [hfrac, abs_div, abs_mul, abs_of_pos zero_lt_two,
    abs_of_pos (mul_pos hden1 hden2)]
  calc
    2 * |A ^ 2 - B ^ 2| / ((1 + t ^ 2) ^ 2 * (1 + (t + η) ^ 2) ^ 2) / t
        ≤ 2 * (3 * η * t * (1 + (t + η) ^ 2) ^ 2) /
            ((1 + t ^ 2) ^ 2 * (1 + (t + η) ^ 2) ^ 2) / t := by
          refine div_le_div_of_nonneg_right ?_ ht0.le
          refine div_le_div_of_nonneg_right ?_ (mul_pos hden1 hden2).le
          exact mul_le_mul_of_nonneg_left hsq_diff zero_le_two
    _ = 6 * η * ((1 : ℝ) / (1 + t ^ 2) ^ 2) := by
      field_simp [ht0.ne', hden1.ne', hden2.ne']
      norm_num

/-- Along `dirichletJointFilter`, the Lebesgue difference integral
$\int_\eta^l |\phi_0(t) - \phi_0(t + \eta)| t^{-1}\,dt$ (with $\eta = l / n$) for `rationalBell`
at $x_0 = 0$ converges to $0$. -/
theorem tendsto_lebesgueDiffIntegral_rationalBell :
    Tendsto
      (fun p : ℕ × ℝ ↦
        ∫ t in (p.2 / (p.1 : ℝ))..p.2,
          |symmetricSecondDiff rationalBell 0 t -
            symmetricSecondDiff rationalBell 0 (t + p.2 / (p.1 : ℝ))| / t)
      dirichletJointFilter (𝓝 0) := by
  have hlim : Tendsto (fun p : ℕ × ℝ ↦ 12 * (p.2 / (p.1 : ℝ))) dirichletJointFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_div_dirichletJointFilter
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_pos_dirichletJointFilter] with p hp
    have hn1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr hp.1
    have hη_le : p.2 / (p.1 : ℝ) ≤ p.2 := div_le_self hp.2.le hn1
    have hη_pos : 0 < p.2 / (p.1 : ℝ) := div_pos hp.2 (zero_lt_one.trans_le hn1)
    refine intervalIntegral.integral_nonneg hη_le fun t ht ↦ ?_
    exact div_nonneg (abs_nonneg _) (hη_pos.le.trans ht.1)
  · filter_upwards [eventually_pos_dirichletJointFilter] with p hp
    let η : ℝ := p.2 / (p.1 : ℝ)
    have hn1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr hp.1
    have hη_pos : 0 < η := div_pos hp.2 (zero_lt_one.trans_le hn1)
    have hη_le : η ≤ p.2 := div_le_self hp.2.le hn1
    have hcont_lhs : ContinuousOn
        (fun t : ℝ ↦
          |symmetricSecondDiff rationalBell 0 t -
            symmetricSecondDiff rationalBell 0 (t + η)| / t)
        (Set.Icc η p.2) := by
      have hc0 : Continuous (symmetricSecondDiff rationalBell 0) := by
        rw [symmetricSecondDiff_def]
        exact ((continuous_rationalBell.comp (continuous_const.add continuous_id)).add
          (continuous_rationalBell.comp (continuous_const.sub continuous_id))).sub continuous_const
      refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (lt_of_lt_of_le hη_pos ht.1).ne'
      exact (hc0.sub (hc0.comp (continuous_id.add continuous_const))).abs.continuousOn
    have hint_lhs : IntervalIntegrable
        (fun t : ℝ ↦
          |symmetricSecondDiff rationalBell 0 t -
            symmetricSecondDiff rationalBell 0 (t + η)| / t)
        volume η p.2 := hcont_lhs.intervalIntegrable_of_Icc hη_le
    have hcont_rhs : Continuous (fun t : ℝ ↦ 6 * η * ((1 : ℝ) / (1 + t ^ 2) ^ 2)) := by
      refine continuous_const.mul (Continuous.div continuous_const ?_ fun _ ↦ by positivity)
      exact (continuous_const.add (continuous_pow 2)).pow 2
    calc
      (∫ t in η..p.2,
          |symmetricSecondDiff rationalBell 0 t -
            symmetricSecondDiff rationalBell 0 (t + η)| / t)
          ≤ ∫ t in η..p.2, 6 * η * ((1 : ℝ) / (1 + t ^ 2) ^ 2) :=
            intervalIntegral.integral_mono_on hη_le hint_lhs
              (hcont_rhs.intervalIntegrable η p.2) fun t ht ↦
                abs_symmetricSecondDiff_rationalBell_sub_div_le hη_pos ht.1
      _ = 6 * η * ∫ t in η..p.2, (1 : ℝ) / (1 + t ^ 2) ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ 6 * η * 2 :=
        mul_le_mul_of_nonneg_left (integral_one_div_one_add_sq_sq_le hη_pos.le hη_le)
          (by positivity)
      _ = 12 * η := by ring

/-! ### Uniform Benchmark `shiftedQuarticBump` on $[-1, 1]$ -/

/-- The compactly supported $C^1$ quartic bump function equal to $((t - 3)^2 - 1)^2$ on $[2, 4]$
and $0$ outside $[2, 4]$, serving as a non-constant, non-periodic benchmark in Taberski's class $E$
for the uniform Lebesgue test on $[-1, 1]$. -/
def shiftedQuarticBump (t : ℝ) : ℝ :=
  if t ∈ Set.Icc 2 4 then ((t - 3) ^ 2 - 1) ^ 2 else 0

/-- Definitional unfolding of `shiftedQuarticBump`. -/
theorem shiftedQuarticBump_def :
    shiftedQuarticBump =
      fun t : ℝ ↦ if t ∈ Set.Icc 2 4 then ((t - 3) ^ 2 - 1) ^ 2 else 0 := by
  rfl

/-- Pointwise evaluation of `shiftedQuarticBump`. -/
@[grind =]
theorem shiftedQuarticBump_apply (t : ℝ) :
    shiftedQuarticBump t = if t ∈ Set.Icc 2 4 then ((t - 3) ^ 2 - 1) ^ 2 else 0 := by
  rfl

/-- At the peak $t = 3$, `shiftedQuarticBump 3 = 1`. -/
@[simp]
theorem shiftedQuarticBump_three : shiftedQuarticBump 3 = 1 := by
  rw [shiftedQuarticBump_apply, ite_eq_left ⟨by norm_num, by norm_num⟩]
  norm_num

/-- `shiftedQuarticBump` vanishes for all $t \le 2$. -/
theorem shiftedQuarticBump_of_lt_two {t : ℝ} (ht : t ≤ 2) : shiftedQuarticBump t = 0 := by
  rw [shiftedQuarticBump_apply]
  split_ifs with hmem
  · have ht2 : t = 2 := le_antisymm ht hmem.1
    rw [ht2]
    norm_num
  · rfl

/-- `shiftedQuarticBump` vanishes for all $t \ge 4$. -/
theorem shiftedQuarticBump_of_four_le {t : ℝ} (ht : 4 ≤ t) : shiftedQuarticBump t = 0 := by
  rw [shiftedQuarticBump_apply]
  split_ifs with hmem
  · have ht4 : t = 4 := le_antisymm hmem.2 ht
    rw [ht4]
    norm_num
  · rfl

private lemma shiftedQuarticBump_nonneg (t : ℝ) : 0 ≤ shiftedQuarticBump t := by
  rw [shiftedQuarticBump_apply]
  split_ifs
  · positivity
  · exact le_rfl

private lemma shiftedQuarticBump_le_one (t : ℝ) : shiftedQuarticBump t ≤ 1 := by
  rw [shiftedQuarticBump_apply]
  split_ifs with ht
  · have hsq : (t - 3) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h0 : 0 ≤ (t - 3) ^ 2 := sq_nonneg (t - 3)
    nlinarith
  · norm_num

private lemma abs_shiftedQuarticBump_le_one (t : ℝ) : |shiftedQuarticBump t| ≤ 1 := by
  rw [abs_of_nonneg (shiftedQuarticBump_nonneg t)]
  exact shiftedQuarticBump_le_one t

/-- `shiftedQuarticBump` has no positive period $m > 0$. -/
theorem not_periodic_shiftedQuarticBump {m : ℝ} (hm : 0 < m) :
    ¬ Function.Periodic shiftedQuarticBump m := by
  intro hper
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
  have hkm : 4 ≤ 3 + (k : ℝ) * m := by
    have hmul : 1 < (k : ℝ) * m := (div_lt_iff₀ hm).mp hk
    linarith
  have hiter : shiftedQuarticBump (3 + (k : ℝ) * m) = shiftedQuarticBump 3 := by
    simpa only [nsmul_eq_mul] using hper.nat_mul k 3
  rw [shiftedQuarticBump_of_four_le hkm, shiftedQuarticBump_three] at hiter
  norm_num at hiter

/-- For every $x \in [-1, 1]$, the symmetric second difference of `shiftedQuarticBump` at
displacement $t = 3 - x$ equals $1$. -/
theorem symmetricSecondDiff_shiftedQuarticBump_eval_one {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    symmetricSecondDiff shiftedQuarticBump x (3 - x) = 1 := by
  rw [symmetricSecondDiff_apply]
  have h1 : x + (3 - x) = 3 := by ring
  have h2 : x - (3 - x) ≤ 2 := by linarith [hx.2]
  have h3 : x ≤ 2 := by linarith [hx.2]
  rw [h1, shiftedQuarticBump_three, shiftedQuarticBump_of_lt_two h2,
    shiftedQuarticBump_of_lt_two h3]
  ring

private lemma abs_shiftedQuarticBump_sub_le_on_Icc {u v : ℝ} (hu : u ∈ Set.Icc 2 4)
    (hv : v ∈ Set.Icc 2 4) :
    |shiftedQuarticBump u - shiftedQuarticBump v| ≤ 4 * |u - v| := by
  rw [shiftedQuarticBump_apply, shiftedQuarticBump_apply, ite_eq_left hu, ite_eq_left hv]
  let a : ℝ := u - 3
  let b : ℝ := v - 3
  have ha_sq : a ^ 2 ≤ 1 := by dsimp only [a]; nlinarith [hu.1, hu.2]
  have hb_sq : b ^ 2 ≤ 1 := by dsimp only [b]; nlinarith [hv.1, hv.2]
  have ha_abs : |a| ≤ 1 := abs_le.mpr ⟨by dsimp only [a]; linarith [hu.1],
    by dsimp only [a]; linarith [hu.2]⟩
  have hb_abs : |b| ≤ 1 := abs_le.mpr ⟨by dsimp only [b]; linarith [hv.1],
    by dsimp only [b]; linarith [hv.2]⟩
  have hsum_abs : |a + b| ≤ 2 := by
    calc
      |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ 2 := by linarith
  have hquad_abs : |a ^ 2 + b ^ 2 - 2| ≤ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg a, sq_nonneg b]
    · linarith
  have hfac : ((u - 3) ^ 2 - 1) ^ 2 - ((v - 3) ^ 2 - 1) ^ 2 =
      (u - v) * ((a + b) * (a ^ 2 + b ^ 2 - 2)) := by
    dsimp only [a, b]
    ring
  rw [hfac, abs_mul, abs_mul]
  have hprod : |a + b| * |a ^ 2 + b ^ 2 - 2| ≤ 4 := by
    calc
      |a + b| * |a ^ 2 + b ^ 2 - 2| ≤ 2 * 2 :=
        mul_le_mul hsum_abs hquad_abs (abs_nonneg _) zero_le_two
      _ = 4 := by norm_num
  nlinarith [abs_nonneg (u - v)]

private lemma abs_shiftedQuarticBump_sub_le_of_le {u v : ℝ} (huv : u ≤ v) :
    |shiftedQuarticBump u - shiftedQuarticBump v| ≤ 4 * |u - v| := by
  let c : ℝ → ℝ := fun t ↦ max 2 (min 4 t)
  have hc_mem : ∀ t : ℝ, c t ∈ Set.Icc 2 4 := fun t ↦ by
    dsimp only [c]
    exact ⟨le_max_left 2 _, max_le (by norm_num) (min_le_left 4 t)⟩
  have hc_eq : ∀ t : ℝ, shiftedQuarticBump (c t) = shiftedQuarticBump t := by
    intro t
    dsimp only [c]
    rcases le_or_gt t 2 with ht2 | ht2
    · have hmin : min 4 t = t := min_eq_right (by linarith)
      have hmax : max 2 t = 2 := max_eq_left ht2
      rw [hmin, hmax, shiftedQuarticBump_of_lt_two le_rfl, shiftedQuarticBump_of_lt_two ht2]
    · rcases le_or_gt 4 t with ht4 | ht4
      · have hmin : min 4 t = 4 := min_eq_left ht4
        have hmax : max 2 (4 : ℝ) = 4 := max_eq_right (by norm_num)
        rw [hmin, hmax, shiftedQuarticBump_of_four_le le_rfl, shiftedQuarticBump_of_four_le ht4]
      · rw [min_eq_right ht4.le, max_eq_right ht2.le]
  have hc_mono : c u ≤ c v := by
    dsimp only [c]
    exact max_le_max_left 2 (min_le_min_left 4 huv)
  have hc_diff : c v - c u ≤ v - u := by
    dsimp only [c]
    have h1 : min 4 v - min 4 u ≤ v - u := by
      rcases le_total 4 u with hu4 | hu4
      · rw [min_eq_left (hu4.trans huv), min_eq_left hu4]
        linarith
      · rw [min_eq_right hu4]
        linarith [min_le_right 4 v]
    rcases le_total 2 (min 4 u) with hu2 | hu2
    · have hv2 : 2 ≤ min 4 v := hu2.trans (min_le_min_left 4 huv)
      rw [max_eq_right hv2, max_eq_right hu2]
      exact h1
    · rw [max_eq_left hu2]
      rcases le_total 2 (min 4 v) with hv2 | hv2
      · rw [max_eq_right hv2]
        linarith [min_le_right 4 v]
      · rw [max_eq_left hv2]
        linarith
  rw [← hc_eq u, ← hc_eq v]
  calc
    |shiftedQuarticBump (c u) - shiftedQuarticBump (c v)|
        ≤ 4 * |c u - c v| := abs_shiftedQuarticBump_sub_le_on_Icc (hc_mem u) (hc_mem v)
    _ = 4 * (c v - c u) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc_mono)]
    _ ≤ 4 * (v - u) := by linarith
    _ = 4 * |u - v| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]

/-- Global Lipschitz bound $|f(u) - f(v)| \le 4 |u - v|$ for `shiftedQuarticBump` on
$\mathbb{R}$. -/
theorem abs_shiftedQuarticBump_sub_le (u v : ℝ) :
    |shiftedQuarticBump u - shiftedQuarticBump v| ≤ 4 * |u - v| := by
  rcases le_total u v with huv | hvu
  · exact abs_shiftedQuarticBump_sub_le_of_le huv
  · rw [abs_sub_comm (shiftedQuarticBump u), abs_sub_comm u v]
    exact abs_shiftedQuarticBump_sub_le_of_le hvu

/-- `shiftedQuarticBump` is continuous on $\mathbb{R}$. -/
theorem continuous_shiftedQuarticBump : Continuous shiftedQuarticBump := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / 5, by positivity, fun v hv ↦ ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hlip := abs_shiftedQuarticBump_sub_le v u
  linarith

/-- `shiftedQuarticBump` belongs to Taberski's class $E$. -/
theorem isTaberskiClassE_shiftedQuarticBump : IsTaberskiClassE shiftedQuarticBump :=
  IsTaberskiClassE.of_abs_le continuous_shiftedQuarticBump.locallyIntegrable
    abs_shiftedQuarticBump_le_one

private lemma symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_abs_le_one {x t : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (ht : |t| ≤ 1) :
    symmetricSecondDiff shiftedQuarticBump x t = 0 := by
  have ht_bounds := abs_le.mp ht
  rw [symmetricSecondDiff_apply, shiftedQuarticBump_of_lt_two (by linarith [hx.2, ht_bounds.2]),
    shiftedQuarticBump_of_lt_two (by linarith [hx.2, ht_bounds.1]),
    shiftedQuarticBump_of_lt_two (by linarith [hx.2])]
  ring

private lemma symmetricSecondDiffIntegral_shiftedQuarticBump_eq_zero_of_abs_le_one {x h : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (hh : |h| ≤ 1) :
    symmetricSecondDiffIntegral shiftedQuarticBump x h = 0 := by
  rw [symmetricSecondDiffIntegral_apply]
  have hcongr : Set.EqOn (fun t : ℝ ↦ |symmetricSecondDiff shiftedQuarticBump x t|)
      (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 0 h) := by
    intro t ht
    have ht_abs : |t| ≤ 1 := by
      rcases le_total 0 h with hh0 | hh0
      · rw [Set.uIcc_of_le hh0] at ht
        rw [abs_of_nonneg ht.1]
        exact ht.2.trans ((le_abs_self h).trans hh)
      · rw [Set.uIcc_of_ge hh0] at ht
        rw [abs_of_nonpos ht.2]
        have hneg : -h ≤ 1 := (le_abs.mpr (Or.inr le_rfl)).trans hh
        linarith [ht.1]
    dsimp only
    rw [symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_abs_le_one hx ht_abs, abs_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Uniformly for $x \in [-1, 1]$, the divided symmetric second difference integral
$\Phi_x(h) / h$ of `shiftedQuarticBump` converges to $0$ as $h \to 0$ ($h \ne 0$). -/
theorem tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_zero :
    TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral shiftedQuarticBump x h / h)
      0 (𝓝[≠] 0) (Set.Icc (-1) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hnhds] with h hh x hx
  have hh_abs : |h| ≤ 1 := abs_le.mpr hh
  rw [Pi.zero_apply, symmetricSecondDiffIntegral_shiftedQuarticBump_eq_zero_of_abs_le_one hx hh_abs,
    zero_div, dist_self]
  exact hε

private lemma symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_five_le {x t : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (ht : 5 ≤ t) :
    symmetricSecondDiff shiftedQuarticBump x t = 0 := by
  rw [symmetricSecondDiff_apply, shiftedQuarticBump_of_four_le (by linarith [hx.1]),
    shiftedQuarticBump_of_lt_two (by linarith [hx.2]),
    shiftedQuarticBump_of_lt_two (by linarith [hx.2])]
  ring

private lemma abs_symmetricSecondDiff_shiftedQuarticBump_le_one {x t : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (ht : 0 ≤ t) :
    |symmetricSecondDiff shiftedQuarticBump x t| ≤ 1 := by
  have hxt : x - t ≤ 2 := by linarith [hx.2]
  have hx2 : x ≤ 2 := by linarith [hx.2]
  rw [symmetricSecondDiff_apply, shiftedQuarticBump_of_lt_two hxt,
    shiftedQuarticBump_of_lt_two hx2, add_zero, mul_zero, sub_zero]
  exact abs_shiftedQuarticBump_le_one (x + t)

private lemma symmetricSecondDiffIntegral_shiftedQuarticBump_le_five {x h : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (hh : 0 ≤ h) :
    symmetricSecondDiffIntegral shiftedQuarticBump x h ≤ 5 := by
  let M : ℝ := max 5 h
  have h5M : 5 ≤ M := le_max_left 5 h
  have hhM : h ≤ M := le_max_right 5 h
  have hint :=
    intervalIntegrable_abs_symmetricSecondDiff continuous_shiftedQuarticBump.locallyIntegrable x
  have hmono : symmetricSecondDiffIntegral shiftedQuarticBump x h ≤
      symmetricSecondDiffIntegral shiftedQuarticBump x M :=
    symmetricSecondDiffIntegral_mono continuous_shiftedQuarticBump.locallyIntegrable x hh hhM
  rw [symmetricSecondDiffIntegral_apply, symmetricSecondDiffIntegral_apply] at hmono
  have hsplit : (∫ t in (0 : ℝ)..M, |symmetricSecondDiff shiftedQuarticBump x t|) =
      (∫ t in (0 : ℝ)..5, |symmetricSecondDiff shiftedQuarticBump x t|) +
        ∫ t in (5 : ℝ)..M, |symmetricSecondDiff shiftedQuarticBump x t| :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 5) (hint 5 M)).symm
  have hpart2 : (∫ t in (5 : ℝ)..M, |symmetricSecondDiff shiftedQuarticBump x t|) = 0 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ |symmetricSecondDiff shiftedQuarticBump x t|)
        (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 5 M) := by
      intro t ht
      rw [Set.uIcc_of_le h5M] at ht
      dsimp only
      rw [symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_five_le hx ht.1, abs_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hpart1 : (∫ t in (0 : ℝ)..5, |symmetricSecondDiff shiftedQuarticBump x t|) ≤ 5 := by
    calc
      (∫ t in (0 : ℝ)..5, |symmetricSecondDiff shiftedQuarticBump x t|)
          ≤ ∫ _ in (0 : ℝ)..5, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) (hint 0 5)
              intervalIntegrable_const fun t ht ↦
                abs_symmetricSecondDiff_shiftedQuarticBump_le_one hx ht.1
      _ = 5 := by norm_num
  rw [symmetricSecondDiffIntegral_apply]
  linarith

/-- Uniformly for $x \in [-1, 1]$, the divided symmetric second difference integral
$\Phi_x(h) / h$ of `shiftedQuarticBump` converges to $0$ as $h \to +\infty$. -/
theorem tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_atTop :
    TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral shiftedQuarticBump x h / h)
      0 atTop (Set.Icc (-1) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (5 / ε))] with h hh x hx
  have hh0 : 0 < h := lt_of_le_of_lt (le_max_left _ _) hh
  have hhε : 5 / ε < h := lt_of_le_of_lt (le_max_right _ _) hh
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (symmetricSecondDiffIntegral_nonneg x hh0.le) hh0.le)]
  have hle5 := symmetricSecondDiffIntegral_shiftedQuarticBump_le_five hx hh0.le
  have h5lt : (5 : ℝ) < h * ε := (div_lt_iff₀ hε).mp hhε
  exact (div_lt_iff₀ hh0).mpr (by linarith)

private lemma abs_symmetricSecondDiff_shiftedQuarticBump_sub_le {x t η : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (ht : 0 ≤ t) (hη : 0 ≤ η) :
    |symmetricSecondDiff shiftedQuarticBump x t -
      symmetricSecondDiff shiftedQuarticBump x (t + η)| ≤ 4 * η := by
  have hxt : x - t ≤ 2 := by linarith [hx.2]
  have hxtη : x - (t + η) ≤ 2 := by linarith [hx.2]
  have hx2 : x ≤ 2 := by linarith [hx.2]
  rw [symmetricSecondDiff_apply, symmetricSecondDiff_apply,
    shiftedQuarticBump_of_lt_two hxt, shiftedQuarticBump_of_lt_two hxtη,
    shiftedQuarticBump_of_lt_two hx2]
  have hsimp : shiftedQuarticBump (x + t) + 0 - 2 * 0 -
      (shiftedQuarticBump (x + (t + η)) + 0 - 2 * 0) =
      shiftedQuarticBump (x + t) - shiftedQuarticBump (x + (t + η)) := by ring
  have harg : (x + t) - (x + (t + η)) = -η := by ring
  rw [hsimp]
  calc
    |shiftedQuarticBump (x + t) - shiftedQuarticBump (x + (t + η))|
        ≤ 4 * |(x + t) - (x + (t + η))| := abs_shiftedQuarticBump_sub_le _ _
    _ = 4 * η := by rw [harg, abs_neg, abs_of_nonneg hη]

/-- Uniformly for $x \in [-1, 1]$ along `dirichletJointFilter`, the Lebesgue difference integral
$\int_\eta^l |\phi_x(t) - \phi_x(t + \eta)| t^{-1}\,dt$ (with $\eta = l / n$) of
`shiftedQuarticBump` converges to $0$. -/
theorem tendstoUniformlyOn_lebesgueDiffIntegral_shiftedQuarticBump :
    TendstoUniformlyOn
      (fun (p : ℕ × ℝ) x ↦
        ∫ t in (p.2 / (p.1 : ℝ))..p.2,
          |symmetricSecondDiff shiftedQuarticBump x t -
            symmetricSecondDiff shiftedQuarticBump x (t + p.2 / (p.1 : ℝ))| / t)
      0 dirichletJointFilter (Set.Icc (-1) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev_l : ∀ᶠ p : ℕ × ℝ in dirichletJointFilter, 5 ≤ p.2 :=
    tendsto_snd_dirichletJointFilter.eventually (eventually_ge_atTop 5)
  have hδ : 0 < min (1 / 2) (ε / 40) := lt_min (by norm_num) (by positivity)
  have hev_η : ∀ᶠ p : ℕ × ℝ in dirichletJointFilter,
      p.2 / (p.1 : ℝ) < min (1 / 2) (ε / 40) := by
    have hmem : Set.Iio (min (1 / 2) (ε / 40)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδ
    exact tendsto_div_dirichletJointFilter.eventually hmem
  filter_upwards [eventually_pos_dirichletJointFilter, hev_l, hev_η] with p hp hl5 hη_lt x hx
  let η : ℝ := p.2 / (p.1 : ℝ)
  have hn1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr hp.1
  have hη_pos : 0 < η := div_pos hp.2 (zero_lt_one.trans_le hn1)
  have hη_half : η ≤ 1 / 2 := hη_lt.le.trans (min_le_left _ _)
  have hη_ε : η < ε / 40 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hη_le_l : η ≤ p.2 := by linarith
  have hcont_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable
        (fun t : ℝ ↦
          |symmetricSecondDiff shiftedQuarticBump x t -
            symmetricSecondDiff shiftedQuarticBump x (t + η)| / t)
        volume a b := by
    intro a b ha hab
    have hc : Continuous (symmetricSecondDiff shiftedQuarticBump x) := by
      rw [symmetricSecondDiff_def]
      exact ((continuous_shiftedQuarticBump.comp (continuous_const.add continuous_id)).add
        (continuous_shiftedQuarticBump.comp (continuous_const.sub continuous_id))).sub
        continuous_const
    have hcont_on : ContinuousOn
        (fun t : ℝ ↦
          |symmetricSecondDiff shiftedQuarticBump x t -
            symmetricSecondDiff shiftedQuarticBump x (t + η)| / t)
        (Set.Icc a b) := by
      refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne'
      exact (hc.sub (hc.comp (continuous_id.add continuous_const))).abs.continuousOn
    exact hcont_on.intervalIntegrable_of_Icc hab
  have hnonneg_int : 0 ≤ ∫ t in η..p.2,
      |symmetricSecondDiff shiftedQuarticBump x t -
        symmetricSecondDiff shiftedQuarticBump x (t + η)| / t :=
    intervalIntegral.integral_nonneg hη_le_l fun t ht ↦
      div_nonneg (abs_nonneg _) (hη_pos.le.trans ht.1)
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg_int]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_int η (1 / 2) hη_pos hη_half) (hcont_int (1 / 2) p.2 (by norm_num) (by linarith))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_int (1 / 2) 5 (by norm_num) (by norm_num))
    (hcont_int 5 p.2 (by norm_num) hl5)
  have hzero1 : (∫ t in η..(1 / 2 : ℝ),
      |symmetricSecondDiff shiftedQuarticBump x t -
        symmetricSecondDiff shiftedQuarticBump x (t + η)| / t) = 0 := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦
          |symmetricSecondDiff shiftedQuarticBump x t -
            symmetricSecondDiff shiftedQuarticBump x (t + η)| / t)
        (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc η (1 / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le hη_half] at ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [hη_pos, ht.1], by linarith [ht.2]⟩
      have ht2 : |t + η| ≤ 1 := abs_le.mpr ⟨by linarith [hη_pos, ht.1], by linarith [ht.2, hη_half]⟩
      dsimp only
      rw [symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_abs_le_one hx ht1,
        symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_abs_le_one hx ht2,
        sub_self, abs_zero, zero_div]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hzero3 : (∫ t in (5 : ℝ)..p.2,
      |symmetricSecondDiff shiftedQuarticBump x t -
        symmetricSecondDiff shiftedQuarticBump x (t + η)| / t) = 0 := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦
          |symmetricSecondDiff shiftedQuarticBump x t -
            symmetricSecondDiff shiftedQuarticBump x (t + η)| / t)
        (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIcc 5 p.2) := by
      intro t ht
      rw [Set.uIcc_of_le hl5] at ht
      dsimp only
      rw [symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_five_le hx ht.1,
        symmetricSecondDiff_shiftedQuarticBump_eq_zero_of_five_le hx (by linarith [ht.1, hη_pos]),
        sub_self, abs_zero, zero_div]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hmid : (∫ t in (1 / 2 : ℝ)..5,
      |symmetricSecondDiff shiftedQuarticBump x t -
        symmetricSecondDiff shiftedQuarticBump x (t + η)| / t) ≤ 36 * η := by
    calc
      (∫ t in (1 / 2 : ℝ)..5,
          |symmetricSecondDiff shiftedQuarticBump x t -
            symmetricSecondDiff shiftedQuarticBump x (t + η)| / t)
          ≤ ∫ _ in (1 / 2 : ℝ)..5, 8 * η := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hcont_int (1 / 2) 5 (by norm_num) (by norm_num))
              intervalIntegrable_const fun t ht ↦ ?_
            have ht_pos : 0 < t := by linarith [ht.1]
            have hnum := abs_symmetricSecondDiff_shiftedQuarticBump_sub_le hx ht_pos.le hη_pos.le
            rw [div_le_iff₀ ht_pos]
            nlinarith [ht.1]
      _ = 36 * η := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have htotal : (∫ t in η..p.2,
      |symmetricSecondDiff shiftedQuarticBump x t -
        symmetricSecondDiff shiftedQuarticBump x (t + η)| / t) ≤ 36 * η := by
    linarith
  have h36 : 36 * η < ε := by linarith
  exact htotal.trans_lt h36

/-- End-to-end pointwise specialization of the Lebesgue convergence test to
`rationalBell` at $x_0 = 0$: the scaled Fourier partial sums converge to
$\mathrm{rationalBell}(0) = 1$ along `dirichletJointFilter`. -/
theorem tendsto_scaledFourierPartialSum_rationalBell :
    Tendsto (fun p : ℕ × ℝ ↦ scaledFourierPartialSum rationalBell p.2 p.1 0)
      dirichletJointFilter (𝓝 1) := by
  simpa only [rationalBell_zero] using
    tendsto_scaledFourierPartialSum_of_lebesgueTest isTaberskiClassE_rationalBell
      isLittleO_symmetricSecondDiffIntegral_rationalBell_zero
      isLittleO_symmetricSecondDiffIntegral_rationalBell_atTop
      tendsto_lebesgueDiffIntegral_rationalBell

/-- End-to-end uniform specialization of the Lebesgue convergence test to
`shiftedQuarticBump` on $[-1, 1]$ along `dirichletJointFilter`. -/
theorem tendstoUniformlyOn_scaledFourierPartialSum_shiftedQuarticBump :
    TendstoUniformlyOn
      (fun (p : ℕ × ℝ) x ↦ scaledFourierPartialSum shiftedQuarticBump p.2 p.1 x)
      shiftedQuarticBump dirichletJointFilter (Set.Icc (-1) 1) :=
  tendstoUniformlyOn_scaledFourierPartialSum_of_continuousOn
    isTaberskiClassE_shiftedQuarticBump continuous_shiftedQuarticBump.continuousOn
    (a' := -2) (b' := 2) (by norm_num) (by norm_num) (by norm_num)
    tendstoUniformlyOn_symmetricSecondDiffIntegral_shiftedQuarticBump_atTop
    tendstoUniformlyOn_lebesgueDiffIntegral_shiftedQuarticBump

end

end Papers.arxiv_2311_16212

end
