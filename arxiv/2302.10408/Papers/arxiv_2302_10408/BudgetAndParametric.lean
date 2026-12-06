module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashutosh Shukla, Erhan Kutanoglu, John J.
   Hasenbein, "Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding
   Events", arXiv:2302.10408v1, https://arxiv.org/abs/2302.10408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10408.WaitAndSeeAndTDM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Budget Antitonicity, Zero-Budget Convergence, Zero-Shed Equivalence, and Parametric TDM

Parametric analysis in investment budget `I` and horizon multiplier `ω` (`arXiv:2302.10408v1`,
Section 5):

1. Budget antitonicity of `soOptVal`, `roOptVal`, and `wsOptVal`.
2. Zero-budget collapse (`budget = 0`): under `HasPositiveHardeningCost G Δ`, all bounds
   (`wsOptVal`, `soOptVal`, `gridEevVal`) coincide with `soObjective G Δ p (zeroHardeningPlan I)`,
   `gridEvpi = 0`, `gridVss = 0`, and SO and RO optimal solutions share identical scenario load-shed
   distributions (`results.tex`, Sections 5.1 and 5.4).
3. Minimum zero-shed budget equivalence (`minZeroShedBudget`): equality between the SO, RO, and
   full-demand modified formulations under `∀ k, 0 < p k` (together with the support-only
   characterization for general `IsProbWeights p`), plus high-budget zero load shed
   (`results.tex`, Section 5.1).
4. Parametric `TDM_SO` and `TDM_RO` analysis: `ω`-invariance, monotonicity of optimal load shed
   and optimal hardening investment in `ω`, attainment of `[0, minZeroShedBudget]` endpoints, and
   the quick-rule decomposition `TDM_SO(ω) = min_{b ≥ 0} (ω * L_SO^*(b) + b)` (`results.tex`,
   Section 5.2).

## Main declarations

- `Papers.arxiv_2302_10408.HasPositiveHardeningCost`
- `Papers.arxiv_2302_10408.soOptVal_antitone`, `Papers.arxiv_2302_10408.roOptVal_antitone`,
  `Papers.arxiv_2302_10408.wsOptVal_antitone`
- `Papers.arxiv_2302_10408.zero_budget_convergence`,
  `Papers.arxiv_2302_10408.zero_budget_so_ro_load_shed_coincide`
- `Papers.arxiv_2302_10408.soOptVal_eq_zero_iff_exists_support_zeroShed`,
  `Papers.arxiv_2302_10408.soOptVal_eq_zero_iff_roOptVal_eq_zero`,
  `Papers.arxiv_2302_10408.sInf_zeroShedBudget_so_eq_minZeroShedBudget`,
  `Papers.arxiv_2302_10408.high_budget_zero_load_shed`
- `Papers.arxiv_2302_10408.tdmSO_hardeningCost_mono_of_lt`,
  `Papers.arxiv_2302_10408.tdmRO_hardeningCost_mono_of_lt`,
  `Papers.arxiv_2302_10408.tdmSO_budget_le_minZeroShedBudget`,
  `Papers.arxiv_2302_10408.exists_omega_threshold_minZeroShedBudget`,
  `Papers.arxiv_2302_10408.tdmSOVal_eq_sInf_budget`

## Source correspondence

Corresponds to `results.tex` (Section 5.1, Section 5.2, and Section 5.4). See
`README.md#formalization-notes` for discussion of discrete hardening sets and Section 5.2.
-/

public section

namespace Papers.arxiv_2302_10408

open Optimization
open PaperLib.Optimization (sInf_eq_value_of_isMinOn csInf_le_csInf_of_relaxation)

section BudgetAntitonicityAndZeroConvergence

/-- Strict positivity of at least one cost coefficient (`f_i > 0 ∨ v_i > 0`) on every flooded
substation (`case.tex`: `$25,000` fixed cost and `$100,000/ft` variable cost). -/
def HasPositiveHardeningCost {I J R K : Type*} (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) : Prop :=
  ∀ i ∈ floodedSubstations Δ, 0 < G.fixedCost i ∨ 0 < G.varCost i

@[simp, grind =] lemma hasPositiveHardeningCost_iff {I J R K : Type*} {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} :
    HasPositiveHardeningCost G Δ ↔
      ∀ i ∈ floodedSubstations Δ, 0 < G.fixedCost i ∨ 0 < G.varCost i := by exact Iff.rfl

/-- Budget antitonicity for `soOptVal`: larger budgets do not increase `L_SO^*`. -/
theorem soOptVal_antitone {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hle : b₁ ≤ b₂) :
    soOptVal G Δ b₂ p ≤ soOptVal G Δ b₁ p := by
  rw [soOptVal_def, soOptVal_def]
  exact recourseOptVal_antitone (firstStageFeasibleSet_mono G Δ hle)
    (firstStageFeasibleSet_nonempty G Δ hb₁)
    ((firstStageFeasibleSet_finite G Δ b₂).image _).bddBelow

/-- Budget antitonicity for `roOptVal`: larger budgets do not increase `L_RO^*`. -/
theorem roOptVal_antitone {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hle : b₁ ≤ b₂) :
    roOptVal G Δ b₂ ≤ roOptVal G Δ b₁ := by
  rw [roOptVal_def, roOptVal_def]
  exact csInf_le_csInf_of_relaxation (firstStageFeasibleSet_mono G Δ hle)
    (firstStageFeasibleSet_nonempty G Δ hb₁) (bddBelow_roObjective G Δ b₂)

/-- Budget antitonicity for `wsOptVal`: larger budgets do not increase `L_WS^*`. -/
theorem wsOptVal_antitone {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {p : K → ℝ}
    (hp : ∀ k : K, 0 ≤ p k) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hle : b₁ ≤ b₂) :
    wsOptVal G Δ b₂ p ≤ wsOptVal G Δ b₁ p := by
  rw [wsOptVal_def, wsOptVal_def, waitAndSeeVal_apply, waitAndSeeVal_apply]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hp k)
  exact csInf_le_csInf_of_relaxation (firstStageFeasibleSet_mono G Δ hle)
    (firstStageFeasibleSet_nonempty G Δ hb₁)
    ((firstStageFeasibleSet_finite G Δ b₂).image _).bddBelow

/-- At zero budget under `IsValidGrid` and `HasPositiveHardeningCost`, every feasible plan has
zero hardening height at every substation. -/
theorem height_eq_zero_of_budget_zero {I J R K : Type*} [Fintype I] {G : SubstationGrid I J R}
    (hG : IsValidGrid G) {Δ : I → K → ℕ} (hPos : HasPositiveHardeningCost G Δ)
    {plan : HardeningPlan I} (hp : plan ∈ firstStageFeasibleSet G Δ 0) (i : I) :
    plan.height i = 0 := by
  obtain ⟨hUnbud, hCost⟩ := isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hp)
  by_cases hi : i ∈ floodedSubstations Δ
  · have hSumNonneg : ∀ j ∈ floodedSubstationFinset Δ,
        0 ≤ G.fixedCost j * plan.choose j + G.varCost j * (plan.height j : ℝ) := by
      intro j hj
      have hjF : j ∈ floodedSubstations Δ := mem_floodedSubstationFinset_iff.mp hj
      have hBin := ((isUnbudgetedHardening_iff.mp hUnbud).2 j hjF).1
      have hy0 : 0 ≤ plan.choose j := by rcases hBin with h0 | h1 <;> linarith
      have hC := (isValidGrid_iff.mp hG).2.2.2.2 j
      exact add_nonneg (mul_nonneg hC.1 hy0) (mul_nonneg hC.2 (Nat.cast_nonneg _))
    rw [hardeningCost_def] at hCost
    have hSumNonneg' : 0 ≤ ∑ j ∈ floodedSubstationFinset Δ,
        (G.fixedCost j * plan.choose j + G.varCost j * (plan.height j : ℝ)) :=
      Finset.sum_nonneg hSumNonneg
    have hSumEq : ∑ j ∈ floodedSubstationFinset Δ,
        (G.fixedCost j * plan.choose j + G.varCost j * (plan.height j : ℝ)) = 0 :=
      le_antisymm hCost hSumNonneg'
    have hiMem : i ∈ floodedSubstationFinset Δ := mem_floodedSubstationFinset_iff.mpr hi
    have hiTerm : G.fixedCost i * plan.choose i + G.varCost i * (plan.height i : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hSumNonneg).mp hSumEq i hiMem
    have hBin := ((isUnbudgetedHardening_iff.mp hUnbud).2 i hi).1
    have hy0 : 0 ≤ plan.choose i := by rcases hBin with h0 | h1 <;> linarith
    have hCi := (isValidGrid_iff.mp hG).2.2.2.2 i
    have h1Nonneg : 0 ≤ G.fixedCost i * plan.choose i := mul_nonneg hCi.1 hy0
    have h2Nonneg : 0 ≤ G.varCost i * (plan.height i : ℝ) := mul_nonneg hCi.2 (Nat.cast_nonneg _)
    rcases (hasPositiveHardeningCost_iff.mp hPos) i hi with hf | hv
    · have hfy : G.fixedCost i * plan.choose i = 0 := by linarith
      have hyZero : plan.choose i = 0 := (mul_eq_zero.mp hfy).resolve_left hf.ne'
      exact hUnbud.height_eq_zero_of_choose_eq_zero hyZero
    · have hvx : G.varCost i * (plan.height i : ℝ) = 0 := by linarith
      have hxZero : (plan.height i : ℝ) = 0 := (mul_eq_zero.mp hvx).resolve_left hv.ne'
      exact Nat.cast_eq_zero.mp hxZero
  · exact ((isUnbudgetedHardening_iff.mp hUnbud).1 i hi).2

theorem gridRecourse_eq_zeroHardeningPlan_of_budget_zero {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) {Δ : I → K → ℕ}
    (hPos : HasPositiveHardeningCost G Δ) {plan : HardeningPlan I}
    (hp : plan ∈ firstStageFeasibleSet G Δ 0) (k : K) :
    gridRecourse G Δ k plan = gridRecourse G Δ k (zeroHardeningPlan I) := by
  have hHeight : plan.height = (zeroHardeningPlan I).height := by
    ext i
    rw [height_eq_zero_of_budget_zero hG hPos hp i, zeroHardeningPlan_height]
  rw [gridRecourse_def, gridRecourse_def, hHeight]

theorem soObjective_eq_zeroHardeningPlan_of_budget_zero {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    {Δ : I → K → ℕ} (hPos : HasPositiveHardeningCost G Δ) (p : K → ℝ) {plan : HardeningPlan I}
    (hp : plan ∈ firstStageFeasibleSet G Δ 0) :
    soObjective G Δ p plan = soObjective G Δ p (zeroHardeningPlan I) := by
  rw [soObjective_apply, soObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gridRecourse_eq_zeroHardeningPlan_of_budget_zero hG hPos hp k]

/-- Zero-budget convergence (`results.tex`, Section 5.1): at `budget = 0`, `wsOptVal`, `soOptVal`,
and `gridEevVal` all coincide with the unhardened expected load shed, and `gridEvpi = gridVss = 0`.
-/
theorem zero_budget_convergence {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) {Δ : I → K → ℕ}
    (hPos : HasPositiveHardeningCost G Δ) (p : K → ℝ) {xBar : HardeningPlan I}
    (hxBar : xBar ∈ firstStageFeasibleSet G Δ 0) :
    wsOptVal G Δ 0 p = soObjective G Δ p (zeroHardeningPlan I) ∧
      soOptVal G Δ 0 p = soObjective G Δ p (zeroHardeningPlan I) ∧
      gridEevVal G Δ p xBar = soObjective G Δ p (zeroHardeningPlan I) ∧
      gridEvpi G Δ 0 p = 0 ∧
      gridVss G Δ 0 p xBar = 0 := by
  have hZeroMem : zeroHardeningPlan I ∈ firstStageFeasibleSet G Δ 0 :=
    mem_firstStageFeasibleSet_iff.mpr (zeroHardeningPlan_isFirstStageFeasible G Δ le_rfl)
  have hSO : soOptVal G Δ 0 p = soObjective G Δ p (zeroHardeningPlan I) := by
    rw [soOptVal_apply]
    refine le_antisymm ?_ ?_
    · exact csInf_le ((firstStageFeasibleSet_finite G Δ 0).image _).bddBelow
        ⟨zeroHardeningPlan I, hZeroMem, rfl⟩
    · refine le_csInf ((firstStageFeasibleSet_nonempty G Δ le_rfl).image _) ?_
      rintro _ ⟨plan, hp, rfl⟩
      rw [soObjective_eq_zeroHardeningPlan_of_budget_zero hG hPos p hp]
  have hWS : wsOptVal G Δ 0 p = soObjective G Δ p (zeroHardeningPlan I) := by
    rw [wsOptVal_def, waitAndSeeVal_apply, soObjective_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine le_antisymm ?_ ?_
    · exact csInf_le ((firstStageFeasibleSet_finite G Δ 0).image _).bddBelow
        ⟨zeroHardeningPlan I, hZeroMem, rfl⟩
    · refine le_csInf ((firstStageFeasibleSet_nonempty G Δ le_rfl).image _) ?_
      rintro _ ⟨plan, hp, rfl⟩
      rw [gridRecourse_eq_zeroHardeningPlan_of_budget_zero hG hPos hp k]
  have hEEV : gridEevVal G Δ p xBar = soObjective G Δ p (zeroHardeningPlan I) := by
    rw [gridEevVal_eq_soObjective]
    exact soObjective_eq_zeroHardeningPlan_of_budget_zero hG hPos p hxBar
  have hEVPI : gridEvpi G Δ 0 p = 0 := by rw [gridEvpi_apply, hSO, hWS, sub_self]
  have hVSS : gridVss G Δ 0 p xBar = 0 := by
    rw [gridVss_apply, soObjective_eq_zeroHardeningPlan_of_budget_zero hG hPos p hxBar, hSO,
      sub_self]
  exact ⟨hWS, hSO, hEEV, hEVPI, hVSS⟩

/-- Coincidence of SO and RO scenario load-shed distributions at `budget = 0`
(`results.tex`, Section 5.4). -/
theorem zero_budget_so_ro_load_shed_coincide {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    {Δ : I → K → ℕ} (hPos : HasPositiveHardeningCost G Δ) {xS xR : HardeningPlan I}
    (hxS : xS ∈ firstStageFeasibleSet G Δ 0) (hxR : xR ∈ firstStageFeasibleSet G Δ 0) (k : K) :
    gridRecourse G Δ k xS = gridRecourse G Δ k xR := by
  rw [gridRecourse_eq_zeroHardeningPlan_of_budget_zero hG hPos hxS k,
    gridRecourse_eq_zeroHardeningPlan_of_budget_zero hG hPos hxR k]

end BudgetAntitonicityAndZeroConvergence

section ZeroShedBudgetEquivalence

theorem minZeroShedBudget_nonneg {I J R K : Type*} [Fintype I] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    (hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty) :
    0 ≤ minZeroShedBudget G Δ := by
  rw [minZeroShedBudget_def]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨plan, hZ, rfl⟩
  exact hardeningCost_nonneg hG (isZeroShedPlan_iff.mp hZ).1

theorem exists_optimal_minZeroShedBudget {I J R K : Type*} [Fintype I] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty) :
    ∃ xMin, IsZeroShedPlan G Δ xMin ∧ hardeningCost G Δ xMin = minZeroShedBudget G Δ := by
  have hFin : {plan | IsZeroShedPlan G Δ plan}.Finite :=
    (unbudgetedHardeningSet_finite G Δ).subset fun _ hZ ↦
      mem_unbudgetedHardeningSet_iff.mpr (isZeroShedPlan_iff.mp hZ).1
  obtain ⟨xMin, hxMem, hxMin⟩ := Set.exists_min_image {plan | IsZeroShedPlan G Δ plan}
    (hardeningCost G Δ) hFin hNe
  refine ⟨xMin, hxMem, ?_⟩
  rw [minZeroShedBudget_def]
  exact (sInf_eq_value_of_isMinOn (isMinOn_iff.mpr hxMin) hxMem).symm

private lemma isZeroShedPlan_iff_forall_recourse_zero {I J R K : Type*} [Fintype J] [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) {Δ : I → K → ℕ}
    {plan : HardeningPlan I} :
    IsZeroShedPlan G Δ plan ↔
      IsUnbudgetedHardening G Δ plan ∧ ∀ k : K, gridRecourse G Δ k plan = 0 := by
  rw [isZeroShedPlan_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [gridRecourse_def, recourseIndicatorVal_eq_zero_iff_exists_zeroShed hG]

/-- Exact support characterization of `soOptVal = 0` without assuming strict positivity of `p`:
`soOptVal G Δ budget p = 0` iff some feasible hardening plan achieves zero load shed on every
positive-probability scenario `0 < p k`. -/
theorem soOptVal_eq_zero_iff_exists_support_zeroShed {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : IsProbWeights p) :
    soOptVal G Δ budget p = 0 ↔
      ∃ plan ∈ firstStageFeasibleSet G Δ budget,
        ∀ k : K, 0 < p k → gridRecourse G Δ k plan = 0 := by
  constructor
  · intro hZero
    obtain ⟨xStar, hxStar, _, hxEq⟩ := exists_optimal_so G Δ hB p
    have hObjZero : soObjective G Δ p xStar = 0 := hxEq.trans hZero
    rw [soObjective_apply] at hObjZero
    have hTerm : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ p k * gridRecourse G Δ k xStar := fun k _ ↦
      mul_nonneg (hp.nonneg k) (gridRecourse_nonneg hG Δ k xStar)
    refine ⟨xStar, hxStar, fun k hpk ↦ ?_⟩
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp hObjZero k (Finset.mem_univ k)
    exact (mul_eq_zero.mp hk).resolve_left hpk.ne'
  · rintro ⟨plan, hMem, hPos⟩
    have hObj : soObjective G Δ p plan = 0 := by
      rw [soObjective_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases eq_or_lt_of_le (hp.nonneg k) with hp0 | hpk
      · rw [← hp0, zero_mul]
      · rw [hPos k hpk, mul_zero]
    exact le_antisymm ((soOptVal_le_soObjective G Δ budget p hMem).trans_eq hObj)
      (soOptVal_nonneg hG Δ hB hp.nonneg)

/-- Characterization of `soOptVal = 0` under strictly positive probabilities `∀ k, 0 < p k`. -/
theorem soOptVal_eq_zero_iff_exists_zeroShed {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : IsProbWeights p)
    (hPos : ∀ k : K, 0 < p k) :
    soOptVal G Δ budget p = 0 ↔
      ∃ plan : HardeningPlan I, IsZeroShedPlan G Δ plan ∧ hardeningCost G Δ plan ≤ budget := by
  constructor
  · intro hZero
    obtain ⟨xStar, hxStar, _, hxEq⟩ := exists_optimal_so G Δ hB p
    have hObjZero : soObjective G Δ p xStar = 0 := hxEq.trans hZero
    rw [soObjective_apply] at hObjZero
    have hTerm : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ p k * gridRecourse G Δ k xStar := fun k _ ↦
      mul_nonneg (hp.nonneg k) (gridRecourse_nonneg hG Δ k xStar)
    have hAll : ∀ k : K, gridRecourse G Δ k xStar = 0 := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp hObjZero k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hk).resolve_left (hPos k).ne'
    obtain ⟨hUnbud, hCost⟩ := isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hxStar)
    exact ⟨xStar, (isZeroShedPlan_iff_forall_recourse_zero hG).mpr ⟨hUnbud, hAll⟩, hCost⟩
  · rintro ⟨plan, hZ, hCost⟩
    obtain ⟨hUnbud, hAll⟩ := (isZeroShedPlan_iff_forall_recourse_zero hG).mp hZ
    have hMem : plan ∈ firstStageFeasibleSet G Δ budget :=
      mem_firstStageFeasibleSet_iff.mpr (isFirstStageFeasible_iff.mpr ⟨hUnbud, hCost⟩)
    have hObj : soObjective G Δ p plan = 0 := by
      rw [soObjective_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hAll k, mul_zero]
    exact le_antisymm ((soOptVal_le_soObjective G Δ budget p hMem).trans_eq hObj)
      (soOptVal_nonneg hG Δ hB hp.nonneg)

/-- Characterization of `roOptVal = 0` when `K` is nonempty. -/
theorem roOptVal_eq_zero_iff_exists_zeroShed {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Finite K] [Nonempty K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget) :
    roOptVal G Δ budget = 0 ↔
      ∃ plan : HardeningPlan I, IsZeroShedPlan G Δ plan ∧ hardeningCost G Δ plan ≤ budget := by
  constructor
  · intro hZero
    obtain ⟨xStar, hxStar, _, hxEq⟩ := exists_optimal_ro G Δ hB
    have hObjZero : roObjective G Δ xStar = 0 := hxEq.trans hZero
    have hAll : ∀ k : K, gridRecourse G Δ k xStar = 0 := fun k ↦
      le_antisymm ((le_roObjective G Δ xStar k).trans_eq hObjZero)
        (gridRecourse_nonneg hG Δ k xStar)
    obtain ⟨hUnbud, hCost⟩ := isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hxStar)
    exact ⟨xStar, (isZeroShedPlan_iff_forall_recourse_zero hG).mpr ⟨hUnbud, hAll⟩, hCost⟩
  · rintro ⟨plan, hZ, hCost⟩
    obtain ⟨hUnbud, hAll⟩ := (isZeroShedPlan_iff_forall_recourse_zero hG).mp hZ
    have hMem : plan ∈ firstStageFeasibleSet G Δ budget :=
      mem_firstStageFeasibleSet_iff.mpr (isFirstStageFeasible_iff.mpr ⟨hUnbud, hCost⟩)
    have hObj : roObjective G Δ plan = 0 :=
      le_antisymm (roObjective_le fun k ↦ (hAll k).le) (roObjective_nonneg hG Δ plan)
    exact le_antisymm ((roOptVal_tightest_upper_bound G Δ hMem).trans_eq hObj)
      (roOptVal_nonneg hG Δ hB)

/-- Equivalence of zero-load-shed budgets between SO and RO (`results.tex`, Section 5.1) under
`∀ k, 0 < p k`. -/
theorem soOptVal_eq_zero_iff_roOptVal_eq_zero {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : IsProbWeights p)
    (hPos : ∀ k : K, 0 < p k) :
    soOptVal G Δ budget p = 0 ↔ roOptVal G Δ budget = 0 := by
  have : Nonempty K := hp.nonempty
  rw [soOptVal_eq_zero_iff_exists_zeroShed hG Δ hB hp hPos,
    roOptVal_eq_zero_iff_exists_zeroShed hG Δ hB]

/-- Exact equality between the minimum budget making `soOptVal = 0` and `minZeroShedBudget`
(`results.tex`, Section 5.1). -/
theorem sInf_zeroShedBudget_so_eq_minZeroShedBudget {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    (Δ : I → K → ℕ) {p : K → ℝ} (hp : IsProbWeights p) (hPos : ∀ k : K, 0 < p k) :
    sInf {b : ℝ | 0 ≤ b ∧ soOptVal G Δ b p = 0} = minZeroShedBudget G Δ := by
  by_cases hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty
  · obtain ⟨xMin, hxMinZ, hxMinCost⟩ := exists_optimal_minZeroShedBudget G Δ hNe
    have hNonnegM : 0 ≤ minZeroShedBudget G Δ := minZeroShedBudget_nonneg hG Δ hNe
    have hMem : minZeroShedBudget G Δ ∈ {b : ℝ | 0 ≤ b ∧ soOptVal G Δ b p = 0} :=
      ⟨hNonnegM, (soOptVal_eq_zero_iff_exists_zeroShed hG Δ hNonnegM hp hPos).mpr
        ⟨xMin, hxMinZ, hxMinCost.le⟩⟩
    have hBdd : BddBelow (hardeningCost G Δ '' {plan | IsZeroShedPlan G Δ plan}) :=
      ⟨0, fun _ ⟨_, hq, hEq⟩ ↦ hEq ▸ hardeningCost_nonneg hG (isZeroShedPlan_iff.mp hq).1⟩
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ hb ↦ hb.1⟩ hMem
    · refine le_csInf ⟨minZeroShedBudget G Δ, hMem⟩ ?_
      rintro b ⟨hb0, hbZero⟩
      obtain ⟨plan, hZ, hCost⟩ :=
        (soOptVal_eq_zero_iff_exists_zeroShed hG Δ hb0 hp hPos).mp hbZero
      have hLe : minZeroShedBudget G Δ ≤ hardeningCost G Δ plan := by
        rw [minZeroShedBudget_def]
        exact csInf_le hBdd ⟨plan, hZ, rfl⟩
      exact hLe.trans hCost
  · have hEmpty : {b : ℝ | 0 ≤ b ∧ soOptVal G Δ b p = 0} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hb0 hbZero
      obtain ⟨plan, hZ, _⟩ := (soOptVal_eq_zero_iff_exists_zeroShed hG Δ hb0 hp hPos).mp hbZero
      exact hNe ⟨plan, hZ⟩
    have hEmptyPlan : {plan | IsZeroShedPlan G Δ plan} = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    rw [hEmpty, Real.sInf_empty, minZeroShedBudget_def, hEmptyPlan, Set.image_empty,
      Real.sInf_empty]

/-- Exact equality between the minimum budget making `roOptVal = 0` and `minZeroShedBudget`
(`results.tex`, Section 5.1). -/
theorem sInf_zeroShedBudget_ro_eq_minZeroShedBudget {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Finite K] [Nonempty K] [DecidableEq J] {G : SubstationGrid I J R}
    (hG : IsValidGrid G) (Δ : I → K → ℕ) :
    sInf {b : ℝ | 0 ≤ b ∧ roOptVal G Δ b = 0} = minZeroShedBudget G Δ := by
  by_cases hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty
  · obtain ⟨xMin, hxMinZ, hxMinCost⟩ := exists_optimal_minZeroShedBudget G Δ hNe
    have hNonnegM : 0 ≤ minZeroShedBudget G Δ := minZeroShedBudget_nonneg hG Δ hNe
    have hMem : minZeroShedBudget G Δ ∈ {b : ℝ | 0 ≤ b ∧ roOptVal G Δ b = 0} :=
      ⟨hNonnegM, (roOptVal_eq_zero_iff_exists_zeroShed hG Δ hNonnegM).mpr
        ⟨xMin, hxMinZ, hxMinCost.le⟩⟩
    have hBdd : BddBelow (hardeningCost G Δ '' {plan | IsZeroShedPlan G Δ plan}) :=
      ⟨0, fun _ ⟨_, hq, hEq⟩ ↦ hEq ▸ hardeningCost_nonneg hG (isZeroShedPlan_iff.mp hq).1⟩
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ hb ↦ hb.1⟩ hMem
    · refine le_csInf ⟨minZeroShedBudget G Δ, hMem⟩ ?_
      rintro b ⟨hb0, hbZero⟩
      obtain ⟨plan, hZ, hCost⟩ :=
        (roOptVal_eq_zero_iff_exists_zeroShed hG Δ hb0).mp hbZero
      have hLe : minZeroShedBudget G Δ ≤ hardeningCost G Δ plan := by
        rw [minZeroShedBudget_def]
        exact csInf_le hBdd ⟨plan, hZ, rfl⟩
      exact hLe.trans hCost
  · have hEmpty : {b : ℝ | 0 ≤ b ∧ roOptVal G Δ b = 0} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hb0 hbZero
      obtain ⟨plan, hZ, _⟩ := (roOptVal_eq_zero_iff_exists_zeroShed hG Δ hb0).mp hbZero
      exact hNe ⟨plan, hZ⟩
    have hEmptyPlan : {plan | IsZeroShedPlan G Δ plan} = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    rw [hEmpty, Real.sInf_empty, minZeroShedBudget_def, hEmptyPlan, Set.image_empty,
      Real.sInf_empty]

/-- High-budget convergence to zero (`results.tex`, Section 5.1): once `budget ≥ minZeroShedBudget`,
all of `roOptVal`, `soOptVal`, `wsOptVal`, and `gridEvpi` vanish. -/
theorem high_budget_zero_load_shed {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {p : K → ℝ} (hp : IsProbWeights p) (hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty)
    {budget : ℝ} (hBig : minZeroShedBudget G Δ ≤ budget) :
    roOptVal G Δ budget = 0 ∧ soOptVal G Δ budget p = 0 ∧ wsOptVal G Δ budget p = 0 ∧
      gridEvpi G Δ budget p = 0 := by
  have : Nonempty K := hp.nonempty
  obtain ⟨xMin, hxMinZ, hxMinCost⟩ := exists_optimal_minZeroShedBudget G Δ hNe
  have hB : 0 ≤ budget := (minZeroShedBudget_nonneg hG Δ hNe).trans hBig
  have hRO : roOptVal G Δ budget = 0 :=
    (roOptVal_eq_zero_iff_exists_zeroShed hG Δ hB).mpr ⟨xMin, hxMinZ, hxMinCost.le.trans hBig⟩
  have hSO : soOptVal G Δ budget p = 0 :=
    le_antisymm ((soOptVal_le_roOptVal G Δ hB hp).trans_eq hRO)
      (soOptVal_nonneg hG Δ hB hp.nonneg)
  have hWS : wsOptVal G Δ budget p = 0 := by
    have hNonneg : 0 ≤ wsOptVal G Δ budget p := by
      rw [wsOptVal_def, waitAndSeeVal_apply]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp.nonneg k) ?_
      exact le_csInf ((firstStageFeasibleSet_nonempty G Δ hB).image _)
        (by rintro _ ⟨plan, _, rfl⟩; exact gridRecourse_nonneg hG Δ k plan)
    exact le_antisymm ((wsOptVal_le_soOptVal hG Δ hB hp.nonneg).trans_eq hSO) hNonneg
  have hEVPI : gridEvpi G Δ budget p = 0 := by rw [gridEvpi_apply, hSO, hWS, sub_self]
  exact ⟨hRO, hSO, hWS, hEVPI⟩

/-- Canonical full-flood hardening plan protecting every flooded substation up to its maximum
flood level `maxFloodHeight Δ i`. -/
noncomputable def maxFloodHardeningPlan {I K : Type*} [Fintype K] (Δ : I → K → ℕ) :
    HardeningPlan I where
  choose := fun i ↦ @ite ℝ (i ∈ floodedSubstations Δ) (Classical.propDecidable _) 1 0
  height := fun i ↦ @ite ℕ (i ∈ floodedSubstations Δ) (Classical.propDecidable _)
    (maxFloodHeight Δ i) 0

@[simp, grind =] lemma maxFloodHardeningPlan_choose {I K : Type*} [Fintype K] (Δ : I → K → ℕ)
    (i : I) :
    (maxFloodHardeningPlan Δ).choose i =
      @ite ℝ (i ∈ floodedSubstations Δ) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =] lemma maxFloodHardeningPlan_height {I K : Type*} [Fintype K] (Δ : I → K → ℕ)
    (i : I) :
    (maxFloodHardeningPlan Δ).height i =
      @ite ℕ (i ∈ floodedSubstations Δ) (Classical.propDecidable _) (maxFloodHeight Δ i) 0 := by
  rfl

/-- Sufficient condition ensuring `{plan | IsZeroShedPlan G Δ plan}` is nonempty: if full demand
can be met when every bus is operational (`∀ j, d.busOp j = 1`) and `maxFloodHeight ≤ H_i` on
`I_f`, then `maxFloodHardeningPlan Δ` is a zero-shed plan. -/
theorem maxFloodHardeningPlan_isZeroShedPlan {I J R K : Type*} [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (Δ : I → K → ℕ)
    (hCap : ∀ i ∈ floodedSubstations Δ, maxFloodHeight Δ i ≤ G.maxHardening i)
    (hFull : ∃ d : PowerFlowDispatch J R,
      (∀ j : J, d.busOp j = 1) ∧ IsZeroShedDispatchFeasible G d) :
    IsZeroShedPlan G Δ (maxFloodHardeningPlan Δ) := by
  classical
  obtain ⟨d, hdOne, hdZero⟩ := hFull
  refine isZeroShedPlan_iff.mpr ⟨?_, fun k ↦ ⟨d, fun j ↦ ?_, hdZero⟩⟩
  · refine isUnbudgetedHardening_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp [maxFloodHardeningPlan_choose, maxFloodHardeningPlan_height, hi]
    · simp only [maxFloodHardeningPlan_choose, maxFloodHardeningPlan_height, hi, ↓reduceIte,
        mul_one]
      exact ⟨Or.inr rfl, Nat.cast_le.mpr (hCap i hi)⟩
  · rw [hdOne j]
    symm
    refine exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ)) ?_
    by_cases hi : G.substation j ∈ floodedSubstations Δ
    · simp only [maxFloodHardeningPlan_height, hi, ↓reduceIte]
      exact Nat.cast_le.mpr (le_maxFloodHeight Δ (G.substation j) k)
    · rw [floodHeight_eq_zero_of_notMem hi k, Nat.cast_zero]
      exact Nat.cast_nonneg _

end ZeroShedBudgetEquivalence

section ParametricTDMAndQuickRule

/-- Horizon-parameter invariance (`results.tex`, Section 5.2): equal `ω = γ * h * δ` yield the
same `TDM_SO` objective and optimal value. -/
theorem tdmSO_omega_invariance {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ)
    {γ₁ h₁ δ₁ γ₂ h₂ δ₂ : ℝ} (hEq : γ₁ * h₁ * δ₁ = γ₂ * h₂ * δ₂) :
    tdmSOObjective G Δ p (γ₁ * h₁ * δ₁) = tdmSOObjective G Δ p (γ₂ * h₂ * δ₂) ∧
      tdmSOVal G Δ p (γ₁ * h₁ * δ₁) = tdmSOVal G Δ p (γ₂ * h₂ * δ₂) := by
  rw [hEq]
  exact ⟨rfl, rfl⟩

/-- Parametric monotonicity of `TDM_SO` (`results.tex`, Section 5.2): as `ω` strictly increases
from `ω₁` to `ω₂`, the optimal expected load shed decreases and the optimal substation hardening
investment increases monotonically. -/
theorem tdmSO_hardeningCost_mono_of_lt {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {p : K → ℝ}
    {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hLt : ω₁ < ω₂) {x₁ x₂ : HardeningPlan I}
    (hx₁ : x₁ ∈ unbudgetedHardeningSet G Δ) (hx₂ : x₂ ∈ unbudgetedHardeningSet G Δ)
    (hMin₁ : IsMinOn (tdmSOObjective G Δ p ω₁) (unbudgetedHardeningSet G Δ) x₁)
    (hMin₂ : IsMinOn (tdmSOObjective G Δ p ω₂) (unbudgetedHardeningSet G Δ) x₂) :
    soObjective G Δ p x₂ ≤ soObjective G Δ p x₁ ∧
      hardeningCost G Δ x₁ ≤ hardeningCost G Δ x₂ := by
  have h1 := isMinOn_iff.mp hMin₁ x₂ hx₂
  have h2 := isMinOn_iff.mp hMin₂ x₁ hx₁
  rw [tdmSOObjective_def, tdmSOObjective_def] at h1 h2
  have hPos : 0 < ω₂ - ω₁ := sub_pos.mpr hLt
  have hL : soObjective G Δ p x₂ ≤ soObjective G Δ p x₁ := by
    by_contra hGt
    have hProd : 0 < (ω₂ - ω₁) * (soObjective G Δ p x₂ - soObjective G Δ p x₁) :=
      mul_pos hPos (sub_pos.mpr (not_le.mp hGt))
    linarith
  have hC : hardeningCost G Δ x₁ ≤ hardeningCost G Δ x₂ := by nlinarith
  exact ⟨hL, hC⟩

/-- Parametric monotonicity of `TDM_RO` (`results.tex`, Section 5.2): as `ω` strictly increases
from `ω₁ ≥ 0` to `ω₂`, the optimal worst-case load shed decreases and the optimal hardening
investment increases monotonically. -/
theorem tdmRO_hardeningCost_mono_of_lt {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁)
    (hLt : ω₁ < ω₂) {x₁ x₂ : HardeningPlan I} (hx₁ : x₁ ∈ unbudgetedHardeningSet G Δ)
    (hx₂ : x₂ ∈ unbudgetedHardeningSet G Δ)
    (hMin₁ : IsMinOn (tdmROObjective G Δ ω₁) (unbudgetedHardeningSet G Δ) x₁)
    (hMin₂ : IsMinOn (tdmROObjective G Δ ω₂) (unbudgetedHardeningSet G Δ) x₂) :
    roObjective G Δ x₂ ≤ roObjective G Δ x₁ ∧
      hardeningCost G Δ x₁ ≤ hardeningCost G Δ x₂ := by
  have h1 := isMinOn_iff.mp hMin₁ x₂ hx₂
  have h2 := isMinOn_iff.mp hMin₂ x₁ hx₁
  rw [tdmROObjective_def, tdmROObjective_def] at h1 h2
  have hPos : 0 < ω₂ - ω₁ := sub_pos.mpr hLt
  have hL : roObjective G Δ x₂ ≤ roObjective G Δ x₁ := by
    by_contra hGt
    have hProd : 0 < (ω₂ - ω₁) * (roObjective G Δ x₂ - roObjective G Δ x₁) :=
      mul_pos hPos (sub_pos.mpr (not_le.mp hGt))
    linarith
  have hC : hardeningCost G Δ x₁ ≤ hardeningCost G Δ x₂ := by nlinarith
  exact ⟨hL, hC⟩

/-- At `ω = 0`, any `TDM_SO`-optimal plan has zero hardening expenditure. -/
theorem tdmSO_budget_eq_zero_at_omega_zero {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    (p : K → ℝ) {xStar : HardeningPlan I} (hx : xStar ∈ unbudgetedHardeningSet G Δ)
    (hMin : IsMinOn (tdmSOObjective G Δ p 0) (unbudgetedHardeningSet G Δ) xStar) :
    hardeningCost G Δ xStar = 0 := by
  have hZeroMem : zeroHardeningPlan I ∈ unbudgetedHardeningSet G Δ :=
    mem_unbudgetedHardeningSet_iff.mpr (zeroHardeningPlan_isUnbudgetedHardening G Δ)
  have hLe := isMinOn_iff.mp hMin (zeroHardeningPlan I) hZeroMem
  simp only [tdmSOObjective_def, zero_mul, zero_add, hardeningCost_zeroHardeningPlan] at hLe
  exact le_antisymm hLe (hardeningCost_nonneg hG (mem_unbudgetedHardeningSet_iff.mp hx))

/-- For any `ω ≥ 0`, every `TDM_SO`-optimal plan spends at most `minZeroShedBudget G Δ`. -/
theorem tdmSO_budget_le_minZeroShedBudget {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k) (hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty)
    {ω : ℝ} (hω : 0 ≤ ω) {xStar : HardeningPlan I}
    (hMin : IsMinOn (tdmSOObjective G Δ p ω) (unbudgetedHardeningSet G Δ) xStar) :
    hardeningCost G Δ xStar ≤ minZeroShedBudget G Δ := by
  obtain ⟨xZero, hxZeroZ, hxZeroCost⟩ := exists_optimal_minZeroShedBudget G Δ hNe
  obtain ⟨hUnbud, hAll⟩ := (isZeroShedPlan_iff_forall_recourse_zero hG).mp hxZeroZ
  have hMem : xZero ∈ unbudgetedHardeningSet G Δ := mem_unbudgetedHardeningSet_iff.mpr hUnbud
  have hLe := isMinOn_iff.mp hMin xZero hMem
  have hObjZero : soObjective G Δ p xZero = 0 := by
    rw [soObjective_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hAll k, mul_zero]
  rw [tdmSOObjective_def, tdmSOObjective_def, hObjZero, mul_zero, zero_add, hxZeroCost] at hLe
  have hSO0 : 0 ≤ ω * soObjective G Δ p xStar := mul_nonneg hω (soObjective_nonneg hG Δ hp xStar)
  linarith

/-- High-`ω` saturation (`results.tex`, Section 5.2): above a finite threshold `ω₀`, every
`TDM_SO`-optimal plan eliminates all load shed and invests exactly `minZeroShedBudget G Δ`. -/
theorem exists_omega_threshold_minZeroShedBudget {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G)
    (Δ : I → K → ℕ) {p : K → ℝ} (hp : IsProbWeights p) (hPos : ∀ k : K, 0 < p k)
    (hNe : {plan | IsZeroShedPlan G Δ plan}.Nonempty) :
    ∃ ω₀ : ℝ, 0 ≤ ω₀ ∧ ∀ {ω : ℝ}, ω₀ < ω → ∀ {xStar : HardeningPlan I},
      xStar ∈ unbudgetedHardeningSet G Δ →
      IsMinOn (tdmSOObjective G Δ p ω) (unbudgetedHardeningSet G Δ) xStar →
        soObjective G Δ p xStar = 0 ∧ hardeningCost G Δ xStar = minZeroShedBudget G Δ := by
  have hBddZ : BddBelow (hardeningCost G Δ '' {plan | IsZeroShedPlan G Δ plan}) :=
    ⟨0, fun _ ⟨_, hq, hEq⟩ ↦ hEq ▸ hardeningCost_nonneg hG (isZeroShedPlan_iff.mp hq).1⟩
  let posSet : Set (HardeningPlan I) :=
    {plan ∈ unbudgetedHardeningSet G Δ | 0 < soObjective G Δ p plan}
  by_cases hPosNe : posSet.Nonempty
  · have hPosFin : posSet.Finite := (unbudgetedHardeningSet_finite G Δ).subset fun _ hp ↦ hp.1
    obtain ⟨xEps, hxEpsMem, hxEpsMin⟩ := Set.exists_min_image posSet (soObjective G Δ p)
      hPosFin hPosNe
    have hEpsPos : 0 < soObjective G Δ p xEps := hxEpsMem.2
    have hBudgetNonneg : 0 ≤ minZeroShedBudget G Δ := minZeroShedBudget_nonneg hG Δ hNe
    refine ⟨minZeroShedBudget G Δ / soObjective G Δ p xEps,
      div_nonneg hBudgetNonneg hEpsPos.le, fun {ω} hGt {xStar} hxMem hMin ↦ ?_⟩
    have hω : 0 < ω := lt_of_le_of_lt (div_nonneg hBudgetNonneg hEpsPos.le) hGt
    have hCostLe := tdmSO_budget_le_minZeroShedBudget hG Δ hp.nonneg hNe hω.le hMin
    have hSOZero : soObjective G Δ p xStar = 0 := by
      by_contra hNeZero
      have hGt0 : 0 < soObjective G Δ p xStar :=
        lt_of_le_of_ne (soObjective_nonneg hG Δ hp.nonneg xStar) (Ne.symm hNeZero)
      have hInPos : xStar ∈ posSet := ⟨hxMem, hGt0⟩
      have hEpsLe : soObjective G Δ p xEps ≤ soObjective G Δ p xStar := hxEpsMin xStar hInPos
      obtain ⟨xZero, hxZeroZ, hxZeroCost⟩ := exists_optimal_minZeroShedBudget G Δ hNe
      obtain ⟨hUnbudZ, hAllZ⟩ := (isZeroShedPlan_iff_forall_recourse_zero hG).mp hxZeroZ
      have hObjZero : soObjective G Δ p xZero = 0 := by
        rw [soObjective_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hAllZ k, mul_zero]
      have hCmp := isMinOn_iff.mp hMin xZero (mem_unbudgetedHardeningSet_iff.mpr hUnbudZ)
      rw [tdmSOObjective_def, tdmSOObjective_def, hObjZero, mul_zero, zero_add, hxZeroCost] at hCmp
      have hCostNonneg : 0 ≤ hardeningCost G Δ xStar :=
        hardeningCost_nonneg hG (mem_unbudgetedHardeningSet_iff.mp hxMem)
      have hMulGt : minZeroShedBudget G Δ < ω * soObjective G Δ p xEps :=
        (div_lt_iff₀ hEpsPos).mp hGt
      have hMulLe : ω * soObjective G Δ p xEps ≤ ω * soObjective G Δ p xStar :=
        mul_le_mul_of_nonneg_left hEpsLe hω.le
      linarith
    have hAllZero : ∀ k : K, gridRecourse G Δ k xStar = 0 := by
      rw [soObjective_apply] at hSOZero
      have hTerm : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ p k * gridRecourse G Δ k xStar :=
        fun k _ ↦ mul_nonneg (hp.nonneg k) (gridRecourse_nonneg hG Δ k xStar)
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp hSOZero k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hk).resolve_left (hPos k).ne'
    have hZPlan : IsZeroShedPlan G Δ xStar :=
      (isZeroShedPlan_iff_forall_recourse_zero hG).mpr
        ⟨mem_unbudgetedHardeningSet_iff.mp hxMem, hAllZero⟩
    have hBudgetLe : minZeroShedBudget G Δ ≤ hardeningCost G Δ xStar := by
      rw [minZeroShedBudget_def]
      exact csInf_le hBddZ ⟨xStar, hZPlan, rfl⟩
    exact ⟨hSOZero, le_antisymm hCostLe hBudgetLe⟩
  · refine ⟨0, le_rfl, fun {ω} hGt {xStar} hxMem hMin ↦ ?_⟩
    have hSOZero : soObjective G Δ p xStar = 0 := by
      by_contra hNeZero
      have hGt0 : 0 < soObjective G Δ p xStar :=
        lt_of_le_of_ne (soObjective_nonneg hG Δ hp.nonneg xStar) (Ne.symm hNeZero)
      exact hPosNe ⟨xStar, hxMem, hGt0⟩
    have hCostLe := tdmSO_budget_le_minZeroShedBudget hG Δ hp.nonneg hNe hGt.le hMin
    have hAllZero : ∀ k : K, gridRecourse G Δ k xStar = 0 := by
      rw [soObjective_apply] at hSOZero
      have hTerm : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ p k * gridRecourse G Δ k xStar :=
        fun k _ ↦ mul_nonneg (hp.nonneg k) (gridRecourse_nonneg hG Δ k xStar)
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp hSOZero k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hk).resolve_left (hPos k).ne'
    have hZPlan : IsZeroShedPlan G Δ xStar :=
      (isZeroShedPlan_iff_forall_recourse_zero hG).mpr
        ⟨mem_unbudgetedHardeningSet_iff.mp hxMem, hAllZero⟩
    have hBudgetLe : minZeroShedBudget G Δ ≤ hardeningCost G Δ xStar := by
      rw [minZeroShedBudget_def]
      exact csInf_le hBddZ ⟨xStar, hZPlan, rfl⟩
    exact ⟨hSOZero, le_antisymm hCostLe hBudgetLe⟩

/-- Quick-rule upper bound (`results.tex`, Section 5.2, Fig. 6): for any nonnegative budget `b`,
`TDM_SO(ω) ≤ ω * L_SO^*(b) + b`. -/
theorem tdmSOVal_le_omega_mul_soOptVal_add_budget {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (p : K → ℝ) (ω : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    tdmSOVal G Δ p ω ≤ ω * soOptVal G Δ b p + b := by
  obtain ⟨xB, hxB, _, hxBEq⟩ := exists_optimal_so G Δ hb p
  obtain ⟨hUnbud, hCost⟩ := isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hxB)
  have hBdd : BddBelow (tdmSOObjective G Δ p ω '' unbudgetedHardeningSet G Δ) :=
    ((unbudgetedHardeningSet_finite G Δ).image _).bddBelow
  have hMem : xB ∈ unbudgetedHardeningSet G Δ := mem_unbudgetedHardeningSet_iff.mpr hUnbud
  have hInfLe : tdmSOVal G Δ p ω ≤ tdmSOObjective G Δ p ω xB := by
    rw [tdmSOVal_def]
    exact csInf_le hBdd ⟨xB, hMem, rfl⟩
  have hObjLe : tdmSOObjective G Δ p ω xB ≤ ω * soOptVal G Δ b p + b := by
    rw [tdmSOObjective_def, hxBEq]
    exact add_le_add le_rfl hCost
  exact hInfLe.trans hObjLe

/-- Quick-rule exact budget decomposition (`results.tex`, Section 5.2): minimizing
`ω * L_SO^*(b) + b` over `b ≥ 0` recovers `TDM_SO(ω)`. -/
theorem tdmSOVal_eq_sInf_budget {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    (p : K → ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    tdmSOVal G Δ p ω = sInf ((fun b : ℝ ↦ ω * soOptVal G Δ b p + b) '' Set.Ici (0 : ℝ)) := by
  obtain ⟨xStar, hxStar, _, hxEq⟩ := exists_optimal_tdmSO G Δ p ω
  let bStar := hardeningCost G Δ xStar
  have hbStar : 0 ≤ bStar := hardeningCost_nonneg hG (mem_unbudgetedHardeningSet_iff.mp hxStar)
  have hxFeas : xStar ∈ firstStageFeasibleSet G Δ bStar :=
    mem_firstStageFeasibleSet_iff.mpr
      (isFirstStageFeasible_iff.mpr ⟨mem_unbudgetedHardeningSet_iff.mp hxStar, le_rfl⟩)
  have hBdd : BddBelow ((fun b : ℝ ↦ ω * soOptVal G Δ b p + b) '' Set.Ici (0 : ℝ)) :=
    ⟨tdmSOVal G Δ p ω, by
      rintro _ ⟨b, hb, rfl⟩
      exact tdmSOVal_le_omega_mul_soOptVal_add_budget G Δ p ω hb⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, bStar, hbStar, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact tdmSOVal_le_omega_mul_soOptVal_add_budget G Δ p ω hb
  · have hLe1 := csInf_le hBdd ⟨bStar, hbStar, rfl⟩
    have hLe2 : ω * soOptVal G Δ bStar p + bStar ≤ tdmSOObjective G Δ p ω xStar := by
      rw [tdmSOObjective_def]
      exact add_le_add (mul_le_mul_of_nonneg_left (soOptVal_le_soObjective G Δ bStar p hxFeas) hω)
        le_rfl
    exact hLe1.trans (hLe2.trans_eq hxEq)

/-- Quick-rule exact budget decomposition for `TDM_RO(ω)` over `b ≥ 0`. -/
theorem tdmROVal_eq_sInf_budget {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Finite K]
    [Nonempty K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {ω : ℝ} (hω : 0 ≤ ω) :
    tdmROVal G Δ ω = sInf ((fun b : ℝ ↦ ω * roOptVal G Δ b + b) '' Set.Ici (0 : ℝ)) := by
  rw [tdmROVal_eq_sInf_tdmROObjective G Δ hω]
  obtain ⟨xStar, hxStar, hxMin⟩ := exists_optimal_tdmRO_plan G Δ ω
  have hxEq : tdmROObjective G Δ ω xStar =
      sInf (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ) :=
    (sInf_eq_value_of_isMinOn hxMin hxStar).symm
  let bStar := hardeningCost G Δ xStar
  have hbStar : 0 ≤ bStar := hardeningCost_nonneg hG (mem_unbudgetedHardeningSet_iff.mp hxStar)
  have hLeBudget : ∀ b : ℝ, 0 ≤ b →
      sInf (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ) ≤ ω * roOptVal G Δ b + b := by
    intro b hb
    obtain ⟨xB, hxB, _, hxBEq⟩ := exists_optimal_ro G Δ hb
    obtain ⟨hUnbud, hCost⟩ := isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hxB)
    have hBdd : BddBelow (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ) :=
      ((unbudgetedHardeningSet_finite G Δ).image _).bddBelow
    have hInfLe := csInf_le hBdd ⟨xB, mem_unbudgetedHardeningSet_iff.mpr hUnbud, rfl⟩
    have hObjLe : tdmROObjective G Δ ω xB ≤ ω * roOptVal G Δ b + b := by
      rw [tdmROObjective_def, hxBEq]
      exact add_le_add le_rfl hCost
    exact hInfLe.trans hObjLe
  have hBdd : BddBelow ((fun b : ℝ ↦ ω * roOptVal G Δ b + b) '' Set.Ici (0 : ℝ)) :=
    ⟨sInf (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ), by
      rintro _ ⟨b, hb, rfl⟩; exact hLeBudget b hb⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, bStar, hbStar, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hLeBudget b hb
  · have hLe1 := csInf_le hBdd ⟨bStar, hbStar, rfl⟩
    have hxFeas : xStar ∈ firstStageFeasibleSet G Δ bStar :=
      mem_firstStageFeasibleSet_iff.mpr
        (isFirstStageFeasible_iff.mpr ⟨mem_unbudgetedHardeningSet_iff.mp hxStar, le_rfl⟩)
    have hLe2 : ω * roOptVal G Δ bStar + bStar ≤ tdmROObjective G Δ ω xStar := by
      rw [tdmROObjective_def]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (roOptVal_tightest_upper_bound G Δ hxFeas) hω) le_rfl
    exact hLe1.trans (hLe2.trans_eq hxEq)

end ParametricTDMAndQuickRule

end Papers.arxiv_2302_10408
