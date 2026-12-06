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

public import Papers.arxiv_2302_10408.RecourseAndBigM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic and Robust Substation-Hardening Models, Epigraph, and Upper Bounds

Two-stage stochastic optimization (`SO`), two-stage robust optimization (`RO`) and its epigraph
reformulation, multi-year disaster management (`DM_SO`, `DM_RO`),
scaling invariance, fundamental inequalities Eq. (8b) (`model.tex:243`) and
Eq. (8d) (`model.tex:245`) with exact equality characterizations, and uncertain-probability
hedging (`arXiv:2302.10408v1`, Sections 3.4--3.6 and 5.3).

## Main declarations

- `Papers.arxiv_2302_10408.gridRecourse`, `Papers.arxiv_2302_10408.soObjective`,
  `Papers.arxiv_2302_10408.soOptVal`, `Papers.arxiv_2302_10408.roObjective`,
  `Papers.arxiv_2302_10408.roOptVal`
- `Papers.arxiv_2302_10408.IsROEpigraphFeasible`, `Papers.arxiv_2302_10408.epigraphOptVal`,
  `Papers.arxiv_2302_10408.roOptVal_eq_epigraphOptVal`
- `Papers.arxiv_2302_10408.exists_optimal_so`, `Papers.arxiv_2302_10408.exists_optimal_ro`
- `Papers.arxiv_2302_10408.dmSO`, `Papers.arxiv_2302_10408.dmRO`,
  `Papers.arxiv_2302_10408.isMinOn_smul_soObjective_iff`
- `Papers.arxiv_2302_10408.soOptVal_le_soObjective`,
  `Papers.arxiv_2302_10408.soObjective_le_roObjective`,
  `Papers.arxiv_2302_10408.soObjective_eq_roObjective_iff_forall_pos`,
  `Papers.arxiv_2302_10408.soObjective_eq_roObjective_iff_all_equal`
- `Papers.arxiv_2302_10408.soOptVal_le_roOptVal`,
  `Papers.arxiv_2302_10408.uncertain_prob_expected_shed_le_roOptVal`

## Source correspondence

Corresponds to `model.tex` and `results.tex`.

## Formalization Notes

See `README.md#formalization-notes` for why equality in Eq. (8d) (`model.tex:245, 251`) requires
strictly positive scenario weights `∀ k, 0 < p k`.
-/

public section

namespace Papers.arxiv_2302_10408

open Optimization
open PaperLib.Optimization (sInf_eq_value_of_isMinOn)

section ObjectivesAndOptima

/-- Scenario-indexed exact second-stage recourse load shed `L(x, k)`. -/
noncomputable def gridRecourse {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (k : K) (plan : HardeningPlan I) : ℝ :=
  recourseIndicatorVal G plan.height (fun i ↦ (Δ i k : ℝ))

lemma gridRecourse_def {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (k : K) (plan : HardeningPlan I) :
    gridRecourse G Δ k plan = recourseIndicatorVal G plan.height (fun i ↦ (Δ i k : ℝ)) := by rfl

@[simp, grind =] lemma gridRecourse_apply {I J R K : Type*} [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (k : K) (plan : HardeningPlan I) :
    gridRecourse G Δ k plan = recourseIndicatorVal G plan.height (fun i ↦ (Δ i k : ℝ)) := by rfl

theorem gridRecourse_nonneg {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (k : K)
    (plan : HardeningPlan I) : 0 ≤ gridRecourse G Δ k plan :=
  recourseIndicatorVal_nonneg hG plan.height _

theorem gridRecourse_le_sum_load {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (k : K)
    (plan : HardeningPlan I) : gridRecourse G Δ k plan ≤ ∑ j : J, G.load j :=
  recourseIndicatorVal_le_sum_load hG plan.height _

theorem bddBelow_gridRecourse {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (S : Set (HardeningPlan I))
    (k : K) : BddBelow (gridRecourse G Δ k '' S) :=
  ⟨0, by rintro _ ⟨plan, _, rfl⟩; exact gridRecourse_nonneg hG Δ k plan⟩

theorem gridRecourse_tightenHardeningPlan {I J R K : Type*} [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (k : K)
    (plan : HardeningPlan I) :
    gridRecourse (tightenGrid G Δ) Δ k (tightenHardeningPlan Δ plan) =
      gridRecourse G Δ k plan := by
  rw [gridRecourse_def, gridRecourse_def]
  exact recourseIndicatorVal_tightenHardeningPlan G Δ plan k

/-- Two-stage stochastic optimization objective `L_SO(x) = ∑ k, p_k L(x, k)`, defined directly on
`Optimization.recourseObjective`. -/
noncomputable def soObjective {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ)
    (plan : HardeningPlan I) : ℝ :=
  recourseObjective p (gridRecourse G Δ) plan

lemma soObjective_def {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (plan : HardeningPlan I) :
    soObjective G Δ p plan = recourseObjective p (gridRecourse G Δ) plan := by rfl

@[simp, grind =] lemma soObjective_apply {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ)
    (plan : HardeningPlan I) :
    soObjective G Δ p plan = ∑ k : K, p k * gridRecourse G Δ k plan :=
  recourseObjective_apply p (gridRecourse G Δ) plan

theorem soObjective_nonneg {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) {p : K → ℝ}
    (hp : ∀ k : K, 0 ≤ p k) (plan : HardeningPlan I) :
    0 ≤ soObjective G Δ p plan := by
  rw [soObjective_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (gridRecourse_nonneg hG Δ k plan)

theorem soObjective_tightenHardeningPlan {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ)
    (plan : HardeningPlan I) :
    soObjective (tightenGrid G Δ) Δ p (tightenHardeningPlan Δ plan) =
      soObjective G Δ p plan := by
  simp only [soObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gridRecourse_tightenHardeningPlan G Δ k plan]

/-- Optimal value `L_SO^*` of the two-stage stochastic optimization model,
defined directly on `Optimization.recourseOptVal`. -/
noncomputable def soOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) : ℝ :=
  recourseOptVal (firstStageFeasibleSet G Δ budget) p (gridRecourse G Δ)

lemma soOptVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) :
    soOptVal G Δ budget p =
      recourseOptVal (firstStageFeasibleSet G Δ budget) p (gridRecourse G Δ) := by rfl

@[simp, grind =] lemma soOptVal_apply {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ)
    (p : K → ℝ) :
    soOptVal G Δ budget p = sInf (soObjective G Δ p '' firstStageFeasibleSet G Δ budget) := by
  rw [soOptVal_def, recourseOptVal_apply]
  rfl

theorem soOptVal_nonneg {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k) :
    0 ≤ soOptVal G Δ budget p := by
  rw [soOptVal_def]
  exact le_recourseOptVal (firstStageFeasibleSet_nonempty G Δ hB) fun plan _ ↦
    soObjective_nonneg hG Δ hp plan

/-- Two-stage robust optimization objective `L_RO(x) = sup_{k ∈ K} L(x, k)`. -/
noncomputable def roObjective {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) : ℝ :=
  sSup (Set.range fun k : K ↦ gridRecourse G Δ k plan)

lemma roObjective_def {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) :
    roObjective G Δ plan = sSup (Set.range fun k : K ↦ gridRecourse G Δ k plan) := by rfl

theorem le_roObjective {I J R K : Type*} [Fintype J] [Fintype R] [Finite K] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) (k : K) :
    gridRecourse G Δ k plan ≤ roObjective G Δ plan :=
  le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

theorem roObjective_le {I J R K : Type*} [Fintype J] [Fintype R] [Nonempty K] [DecidableEq J]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {plan : HardeningPlan I} {τ : ℝ}
    (h : ∀ k : K, gridRecourse G Δ k plan ≤ τ) : roObjective G Δ plan ≤ τ :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact h k)

theorem exists_eq_roObjective {I J R K : Type*} [Fintype J] [Fintype R] [Finite K]
    [Nonempty K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (plan : HardeningPlan I) :
    ∃ k : K, gridRecourse G Δ k plan = roObjective G Δ plan := by
  exact Set.Nonempty.csSup_mem (Set.range_nonempty (fun k : K ↦ gridRecourse G Δ k plan))
    (Set.finite_range _)

theorem roObjective_nonneg {I J R K : Type*} [Fintype J] [Fintype R] [Finite K] [Nonempty K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    (plan : HardeningPlan I) : 0 ≤ roObjective G Δ plan := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact (gridRecourse_nonneg hG Δ k plan).trans (le_roObjective G Δ plan k)

theorem roObjective_tightenHardeningPlan {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) :
    roObjective (tightenGrid G Δ) Δ (tightenHardeningPlan Δ plan) = roObjective G Δ plan := by
  rw [roObjective_def, roObjective_def]
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨k, by rw [gridRecourse_tightenHardeningPlan]⟩

/-- Optimal value `L_RO^*` of the two-stage robust optimization model. -/
noncomputable def roOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) : ℝ :=
  sInf (roObjective G Δ '' firstStageFeasibleSet G Δ budget)

lemma roOptVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) :
    roOptVal G Δ budget = sInf (roObjective G Δ '' firstStageFeasibleSet G Δ budget) := by rfl

@[simp, grind =] lemma roOptVal_apply {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) :
    roOptVal G Δ budget = sInf (roObjective G Δ '' firstStageFeasibleSet G Δ budget) := by rfl

theorem bddBelow_roObjective {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) :
    BddBelow (roObjective G Δ '' firstStageFeasibleSet G Δ budget) :=
  ((firstStageFeasibleSet_finite G Δ budget).image (roObjective G Δ)).bddBelow

theorem roOptVal_nonneg {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Finite K]
    [Nonempty K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) : 0 ≤ roOptVal G Δ budget := by
  rw [roOptVal_def]
  refine le_csInf ((firstStageFeasibleSet_nonempty G Δ hB).image _) ?_
  rintro _ ⟨plan, _, rfl⟩
  exact roObjective_nonneg hG Δ plan

/-- Epigraph feasibility predicate for Eq. (5) (`model.tex:204-206`):
`plan ∈ X(I)` and `τ ≥ L(plan, k)` for all `k : K`. -/
def IsROEpigraphFeasible {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (plan : HardeningPlan I)
    (τ : ℝ) : Prop :=
  IsFirstStageFeasible G Δ budget plan ∧ ∀ k : K, gridRecourse G Δ k plan ≤ τ

@[simp, grind =] lemma isROEpigraphFeasible_iff {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {budget : ℝ}
    {plan : HardeningPlan I} {τ : ℝ} :
    IsROEpigraphFeasible G Δ budget plan τ ↔
      IsFirstStageFeasible G Δ budget plan ∧ ∀ k : K, gridRecourse G Δ k plan ≤ τ := by
  exact Iff.rfl

/-- Epigraph optimal value `inf {τ | ∃ x ∈ X(I), ∀ k, L(x, k) ≤ τ}`. -/
noncomputable def epigraphOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) : ℝ :=
  sInf {τ : ℝ | ∃ plan : HardeningPlan I, IsROEpigraphFeasible G Δ budget plan τ}

lemma epigraphOptVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) :
    epigraphOptVal G Δ budget =
      sInf {τ : ℝ | ∃ plan : HardeningPlan I, IsROEpigraphFeasible G Δ budget plan τ} := by rfl

/-- Exact equality between `roOptVal` and the epigraph reformulation `epigraphOptVal`. -/
theorem roOptVal_eq_epigraphOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Finite K] [Nonempty K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) :
    roOptVal G Δ budget = epigraphOptVal G Δ budget := by
  rw [roOptVal_def, epigraphOptVal_def]
  have hNeRO : (roObjective G Δ '' firstStageFeasibleSet G Δ budget).Nonempty :=
    (firstStageFeasibleSet_nonempty G Δ hB).image _
  have hBddEpi : BddBelow {τ : ℝ | ∃ plan, IsROEpigraphFeasible G Δ budget plan τ} := by
    obtain ⟨m, hm⟩ := bddBelow_roObjective G Δ budget
    refine ⟨m, ?_⟩
    rintro τ ⟨plan, hEpi⟩
    have hP := isROEpigraphFeasible_iff.mp hEpi
    exact (hm ⟨plan, mem_firstStageFeasibleSet_iff.mpr hP.1, rfl⟩).trans (roObjective_le hP.2)
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · obtain ⟨plan, hp⟩ := firstStageFeasibleSet_nonempty G Δ hB
      exact ⟨roObjective G Δ plan, plan, isROEpigraphFeasible_iff.mpr
        ⟨mem_firstStageFeasibleSet_iff.mp hp, fun k ↦ le_roObjective G Δ plan k⟩⟩
    · rintro τ ⟨plan, hEpi⟩
      have hP := isROEpigraphFeasible_iff.mp hEpi
      exact (csInf_le (bddBelow_roObjective G Δ budget)
        ⟨plan, mem_firstStageFeasibleSet_iff.mpr hP.1, rfl⟩).trans (roObjective_le hP.2)
  · refine le_csInf hNeRO ?_
    rintro _ ⟨plan, hp, rfl⟩
    exact csInf_le hBddEpi ⟨plan, isROEpigraphFeasible_iff.mpr
      ⟨mem_firstStageFeasibleSet_iff.mp hp, fun k ↦ le_roObjective G Δ plan k⟩⟩

/-- Minimizers of `roObjective` correspond to pairs `(x, roObjective x)` minimizing `τ` over the
epigraph. -/
theorem isMinOn_roObjective_iff_epigraph {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Finite K] [Nonempty K] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ}
    {budget : ℝ} {plan : HardeningPlan I} :
    IsMinOn (roObjective G Δ) (firstStageFeasibleSet G Δ budget) plan ↔
      ∀ plan' τ, IsROEpigraphFeasible G Δ budget plan' τ → roObjective G Δ plan ≤ τ := by
  constructor
  · intro hMin plan' τ hEpi
    have hP' := isROEpigraphFeasible_iff.mp hEpi
    exact (isMinOn_iff.mp hMin plan' (mem_firstStageFeasibleSet_iff.mpr hP'.1)).trans
      (roObjective_le hP'.2)
  · intro hAll
    refine isMinOn_iff.mpr fun plan' hp' ↦ hAll plan' (roObjective G Δ plan') ?_
    exact isROEpigraphFeasible_iff.mpr
      ⟨mem_firstStageFeasibleSet_iff.mp hp', fun k ↦ le_roObjective G Δ plan' k⟩

/-- Attainment of `soOptVal` on finite nonempty `firstStageFeasibleSet`. -/
theorem exists_optimal_so {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget)
    (p : K → ℝ) :
    ∃ xStar ∈ firstStageFeasibleSet G Δ budget,
      IsMinOn (soObjective G Δ p) (firstStageFeasibleSet G Δ budget) xStar ∧
        soObjective G Δ p xStar = soOptVal G Δ budget p := by
  obtain ⟨xStar, hxMem, hxMin⟩ := Set.exists_min_image
    (firstStageFeasibleSet G Δ budget) (soObjective G Δ p)
    (firstStageFeasibleSet_finite G Δ budget) (firstStageFeasibleSet_nonempty G Δ hB)
  have hIsMin : IsMinOn (soObjective G Δ p) (firstStageFeasibleSet G Δ budget) xStar :=
    isMinOn_iff.mpr hxMin
  refine ⟨xStar, hxMem, hIsMin, ?_⟩
  rw [soOptVal_def]
  exact (recourseOptVal_eq_of_isMinOn hIsMin hxMem).symm

/-- Attainment of `roOptVal` on finite nonempty `firstStageFeasibleSet`. -/
theorem exists_optimal_ro {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget) :
    ∃ xStar ∈ firstStageFeasibleSet G Δ budget,
      IsMinOn (roObjective G Δ) (firstStageFeasibleSet G Δ budget) xStar ∧
        roObjective G Δ xStar = roOptVal G Δ budget := by
  obtain ⟨xStar, hxMem, hxMin⟩ := Set.exists_min_image
    (firstStageFeasibleSet G Δ budget) (roObjective G Δ)
    (firstStageFeasibleSet_finite G Δ budget) (firstStageFeasibleSet_nonempty G Δ hB)
  have hIsMin : IsMinOn (roObjective G Δ) (firstStageFeasibleSet G Δ budget) xStar :=
    isMinOn_iff.mpr hxMin
  refine ⟨xStar, hxMem, hIsMin, ?_⟩
  rw [roOptVal_def]
  exact (sInf_eq_value_of_isMinOn hIsMin hxMem).symm

end ObjectivesAndOptima

section MultiYearAndRobustBounds

/-- Expected multi-year disaster management cost `DM_SO = γ * h * δ * L_SO^*`. -/
noncomputable def dmSO {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (γ h δ : ℝ) (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ)
    (p : K → ℝ) : ℝ :=
  γ * h * δ * soOptVal G Δ budget p

lemma dmSO_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    (γ h δ : ℝ) (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) :
    dmSO γ h δ G Δ budget p = γ * h * δ * soOptVal G Δ budget p := by rfl

/-- Worst-case multi-year disaster management cost `DM_RO = γ * h * δ * L_RO^*`. -/
noncomputable def dmRO {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (γ h δ : ℝ) (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) : ℝ :=
  γ * h * δ * roOptVal G Δ budget

lemma dmRO_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (γ h δ : ℝ) (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) :
    dmRO γ h δ G Δ budget = γ * h * δ * roOptVal G Δ budget := by rfl

/-- Multi-year scaling invariance: multiplying `soObjective` by any
positive horizon multiplier `ω > 0` leaves optimal first-stage hardening plans invariant. -/
theorem isMinOn_smul_soObjective_iff {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {budget ω : ℝ}
    (hω : 0 < ω) {p : K → ℝ} {xStar : HardeningPlan I} :
    IsMinOn (fun x ↦ ω * soObjective G Δ p x) (firstStageFeasibleSet G Δ budget) xStar ↔
      IsMinOn (soObjective G Δ p) (firstStageFeasibleSet G Δ budget) xStar := by
  simp only [isMinOn_iff, mul_le_mul_iff_right₀ hω]

/-- Multi-year scaling invariance for RO: multiplying `roObjective` by any
positive horizon multiplier `ω > 0` leaves optimal first-stage hardening plans invariant. -/
theorem isMinOn_smul_roObjective_iff {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {budget ω : ℝ}
    (hω : 0 < ω) {xStar : HardeningPlan I} :
    IsMinOn (fun x ↦ ω * roObjective G Δ x) (firstStageFeasibleSet G Δ budget) xStar ↔
      IsMinOn (roObjective G Δ) (firstStageFeasibleSet G Δ budget) xStar := by
  simp only [isMinOn_iff, mul_le_mul_iff_right₀ hω]

/-- First inequality Eq. (8b) (`model.tex:243`): for any first-stage feasible plan `xR`,
`soOptVal ≤ soObjective G Δ p xR`. -/
theorem soOptVal_le_soObjective {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ)
    {xR : HardeningPlan I} (hx : xR ∈ firstStageFeasibleSet G Δ budget) :
    soOptVal G Δ budget p ≤ soObjective G Δ p xR := by
  rw [soOptVal_def]
  have hBdd : BddBelow (recourseObjective p (gridRecourse G Δ) ''
      firstStageFeasibleSet G Δ budget) :=
    ((firstStageFeasibleSet_finite G Δ budget).image
      (recourseObjective p (gridRecourse G Δ))).bddBelow
  exact recourseOptVal_le hBdd hx

/-- Equality characterization for Eq. (8b) (`model.tex:243, 251`): `soOptVal = soObjective xR` iff
`xR` is optimal for SO. -/
theorem soOptVal_eq_soObjective_iff_isMinOn {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {budget : ℝ}
    {p : K → ℝ} {xR : HardeningPlan I} (hx : xR ∈ firstStageFeasibleSet G Δ budget) :
    soOptVal G Δ budget p = soObjective G Δ p xR ↔
      IsMinOn (soObjective G Δ p) (firstStageFeasibleSet G Δ budget) xR := by
  constructor
  · intro hEq y hy
    rw [← hEq]
    exact soOptVal_le_soObjective G Δ budget p hy
  · intro hMin
    rw [soOptVal_def]
    exact recourseOptVal_eq_of_isMinOn hMin hx

/-- Second inequality Eq. (8d) (`model.tex:245`): for any `IsProbWeights p` and plan `xR`,
`soObjective G Δ p xR ≤ roObjective G Δ xR`. -/
theorem soObjective_le_roObjective {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {p : K → ℝ}
    (hp : IsProbWeights p) (xR : HardeningPlan I) :
    soObjective G Δ p xR ≤ roObjective G Δ xR := by
  rw [soObjective_def, ← recourseObjective_const hp (roObjective G Δ xR) xR]
  exact recourseObjective_mono hp.nonneg fun k ↦ le_roObjective G Δ xR k

/-- Exact support characterization of equality in Eq. (8d) (`model.tex:245, 251`): under
`IsProbWeights p`, `soObjective = roObjective` iff every scenario with positive weight `p k > 0`
attains `roObjective`. -/
theorem soObjective_eq_roObjective_iff_forall_pos {I J R K : Type*} [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {p : K → ℝ}
    (hp : IsProbWeights p) (xR : HardeningPlan I) :
    soObjective G Δ p xR = roObjective G Δ xR ↔
      ∀ k : K, 0 < p k → gridRecourse G Δ k xR = roObjective G Δ xR := by
  have hDiff : roObjective G Δ xR - soObjective G Δ p xR =
      ∑ k : K, p k * (roObjective G Δ xR - gridRecourse G Δ k xR) := by
    rw [soObjective_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hTerm : ∀ k ∈ (Finset.univ : Finset K),
      0 ≤ p k * (roObjective G Δ xR - gridRecourse G Δ k xR) := fun k _ ↦
    mul_nonneg (hp.nonneg k) (sub_nonneg.mpr (le_roObjective G Δ xR k))
  constructor
  · intro hEq k hpk
    have hSumZero : ∑ j : K, p j * (roObjective G Δ xR - gridRecourse G Δ j xR) = 0 := by
      linarith
    have hkj := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp hSumZero k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hkj with hp0 | hsub0
    · linarith
    · linarith
  · intro hPos
    have hSumZero : ∑ k : K, p k * (roObjective G Δ xR - gridRecourse G Δ k xR) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases eq_or_lt_of_le (hp.nonneg k) with hp0 | hpk
      · rw [← hp0, zero_mul]
      · rw [hPos k hpk, sub_self, mul_zero]
    linarith

/-- Under strictly positive scenario probabilities `∀ k, 0 < p k`, equality holds in
Eq. (8d) (`model.tex:245, 251`) iff load shed is equal across all scenarios. -/
theorem soObjective_eq_roObjective_iff_all_equal {I J R K : Type*} [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {p : K → ℝ}
    (hp : IsProbWeights p) (hPos : ∀ k : K, 0 < p k) (xR : HardeningPlan I) :
    soObjective G Δ p xR = roObjective G Δ xR ↔
      ∀ k₁ k₂ : K, gridRecourse G Δ k₁ xR = gridRecourse G Δ k₂ xR := by
  have : Nonempty K := hp.nonempty
  rw [soObjective_eq_roObjective_iff_forall_pos G Δ hp xR]
  constructor
  · intro hAll k₁ k₂
    rw [hAll k₁ (hPos k₁), hAll k₂ (hPos k₂)]
  · intro hEq k _
    obtain ⟨kMax, hkMax⟩ := exists_eq_roObjective G Δ xR
    rw [hEq k kMax, hkMax]

/-- Global upper bound `L_SO^* ≤ L_RO^*` (`model.tex`, line 251). -/
theorem soOptVal_le_roOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget)
    {p : K → ℝ} (hp : IsProbWeights p) :
    soOptVal G Δ budget p ≤ roOptVal G Δ budget := by
  obtain ⟨xR, hxR, _, hxREq⟩ := exists_optimal_ro G Δ hB
  have h1 := soOptVal_le_soObjective G Δ budget p hxR
  have h2 := soObjective_le_roObjective G Δ hp xR
  linarith

/-- Disaster-management upper bound `DM_SO ≤ DM_RO`. -/
theorem dmSO_le_dmRO {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {γ h δ : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget)
    {p : K → ℝ} (hp : IsProbWeights p) :
    dmSO γ h δ G Δ budget p ≤ dmRO γ h δ G Δ budget := by
  rw [dmSO_def, dmRO_def]
  exact mul_le_mul_of_nonneg_left (soOptVal_le_roOptVal G Δ hB hp)
    (mul_nonneg (mul_nonneg hγ hh) hδ)

/-- Among all bounds of the form `roObjective G Δ xR` (`xR ∈ X(I)`), any optimal RO solution
gives the tightest upper bound `roOptVal G Δ budget` (`model.tex`, line 251). -/
theorem roOptVal_tightest_upper_bound {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ}
    {xR : HardeningPlan I} (hx : xR ∈ firstStageFeasibleSet G Δ budget) :
    roOptVal G Δ budget ≤ roObjective G Δ xR := by
  rw [roOptVal_def]
  exact csInf_le (bddBelow_roObjective G Δ budget) ⟨xR, hx, rfl⟩

/-- Worst-case recourse equals the supremum expected recourse over all probability distributions
`IsProbWeights p` (realized by Dirac point-mass weights). -/
theorem roObjective_eq_sSup_soObjective {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [Nonempty K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (plan : HardeningPlan I) :
    roObjective G Δ plan =
      sSup {v : ℝ | ∃ p : K → ℝ, IsProbWeights p ∧ v = soObjective G Δ p plan} := by
  obtain ⟨kMax, hkMax⟩ := exists_eq_roObjective G Δ plan
  have hNe : {v : ℝ | ∃ p : K → ℝ, IsProbWeights p ∧ v = soObjective G Δ p plan}.Nonempty :=
    ⟨soObjective G Δ (diracWeights kMax) plan, diracWeights kMax, isProbWeights_dirac kMax, rfl⟩
  have hBdd : BddAbove {v : ℝ | ∃ p : K → ℝ, IsProbWeights p ∧ v = soObjective G Δ p plan} :=
    ⟨roObjective G Δ plan, by
      rintro v ⟨p, hp, rfl⟩; exact soObjective_le_roObjective G Δ hp plan⟩
  refine le_antisymm ?_ (csSup_le hNe (by
    rintro v ⟨p, hp, rfl⟩; exact soObjective_le_roObjective G Δ hp plan))
  · have hDir : soObjective G Δ (diracWeights kMax) plan = gridRecourse G Δ kMax plan := by
      rw [soObjective_def]
      exact recourseObjective_diracWeights kMax (gridRecourse G Δ) plan
    rw [← hkMax, ← hDir]
    exact le_csSup hBdd ⟨diracWeights kMax, isProbWeights_dirac kMax, rfl⟩

/-- Uncertain-probability hedging (`results.tex`, Section 5.3): for an RO-optimal plan `xR`, the
expected load shed under ANY future probability distribution `p'` is capped by `roOptVal`. -/
theorem uncertain_prob_expected_shed_le_roOptVal {I J R K : Type*} [Fintype I] [Fintype J]
    [Fintype R] [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    {budget : ℝ} {xR : HardeningPlan I} (hOpt : IsMinOn (roObjective G Δ)
      (firstStageFeasibleSet G Δ budget) xR) (hx : xR ∈ firstStageFeasibleSet G Δ budget)
    {p' : K → ℝ} (hp' : IsProbWeights p') :
    soObjective G Δ p' xR ≤ roOptVal G Δ budget := by
  have hEq : roOptVal G Δ budget = roObjective G Δ xR := by
    rw [roOptVal_def]
    exact sInf_eq_value_of_isMinOn hOpt hx
  rw [hEq]
  exact soObjective_le_roObjective G Δ hp' xR

/-- Uncertain-probability disaster cost guarantee (`results.tex`, Section 5.3): under an RO-optimal
plan `xR`, the multi-year expected load-shed cost under ANY distribution `p'` is at most `dmRO`. -/
theorem uncertain_prob_dm_cost_le_dmRO {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {γ h δ : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} {xR : HardeningPlan I}
    (hOpt : IsMinOn (roObjective G Δ) (firstStageFeasibleSet G Δ budget) xR)
    (hx : xR ∈ firstStageFeasibleSet G Δ budget) {p' : K → ℝ} (hp' : IsProbWeights p') :
    γ * h * δ * soObjective G Δ p' xR ≤ dmRO γ h δ G Δ budget := by
  rw [dmRO_def]
  exact mul_le_mul_of_nonneg_left (uncertain_prob_expected_shed_le_roOptVal G Δ hOpt hx hp')
    (mul_nonneg (mul_nonneg hγ hh) hδ)

end MultiYearAndRobustBounds

end Papers.arxiv_2302_10408
