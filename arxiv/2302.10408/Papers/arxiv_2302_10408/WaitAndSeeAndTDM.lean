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

public import Papers.arxiv_2302_10408.StochasticAndRobust

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wait-and-See, EVPI, Expected-Value Problem, VSS, Tightening Invariance, and TDM

Formalization of the Wait-and-See (`L_WS^*`), Expected Value of Perfect Information (`EVPI`),
Expected Value Problem (`L_EV^*`), Value of the Stochastic Solution (`VSS = L_SO(xBar) - L_SO^*`),
tightening invariance (`H_i ↦ min(H_i, W_i)`), and Total Disaster Management formulations (`TDM_SO`,
`TDM_RO`) from `arXiv:2302.10408v1` (Sections 3.6 and 5.1).

## Main declarations

- `Papers.arxiv_2302_10408.floodProfile`, `Papers.arxiv_2302_10408.meanFloodScenario`,
  `Papers.arxiv_2302_10408.gridRecourseProfile`
- `Papers.arxiv_2302_10408.wsOptVal`, `Papers.arxiv_2302_10408.gridEvpi`,
  `Papers.arxiv_2302_10408.evpOptVal`, `Papers.arxiv_2302_10408.gridEevVal`,
  `Papers.arxiv_2302_10408.gridVss`
- `Papers.arxiv_2302_10408.exists_optimal_evp`,
  `Papers.arxiv_2302_10408.evpOptVal_eq_bigM_of_integral`,
  `Papers.arxiv_2302_10408.wsOptVal_le_soOptVal`,
  `Papers.arxiv_2302_10408.soOptVal_le_gridEevVal`,
  `Papers.arxiv_2302_10408.wsOptVal_le_soOptVal_le_gridEevVal`
- `Papers.arxiv_2302_10408.soOptVal_tightenGrid`,
  `Papers.arxiv_2302_10408.roOptVal_tightenGrid`,
  `Papers.arxiv_2302_10408.wsOptVal_tightenGrid`
- `Papers.arxiv_2302_10408.tdmSOObjective`, `Papers.arxiv_2302_10408.tdmSOVal`,
  `Papers.arxiv_2302_10408.tdmROObjective`, `Papers.arxiv_2302_10408.IsTDMROEpigraphFeasible`,
  `Papers.arxiv_2302_10408.tdmROVal`, `Papers.arxiv_2302_10408.tdmSOVal_le_tdmROVal`

## Source correspondence

Corresponds to `model.tex` and
`results.tex`.

## Formalization Notes

See `README.md#formalization-notes` for why Eq. (11) (`results.tex:54-57`) uses exact indicator
recourse `exactBusOp` rather than big-M linking when `meanFloodScenario Δ p` takes non-integral
values.
-/

public section

namespace Papers.arxiv_2302_10408

open Optimization
open PaperLib.Optimization (sInf_eq_value_of_isMinOn)

section WaitAndSeeEVPIAndVSS

/-- Real-valued flood scenario profile `k ↦ (i ↦ (Δ i k : ℝ))`. -/
def floodProfile {I K : Type*} (Δ : I → K → ℕ) : K → (I → ℝ) :=
  fun k i ↦ (Δ i k : ℝ)

@[simp, grind =] lemma floodProfile_apply {I K : Type*} (Δ : I → K → ℕ) (k : K) (i : I) :
    floodProfile Δ k i = (Δ i k : ℝ) := by rfl

/-- Expected flood height profile `meanFloodScenario Δ p` (`\bar{k}` in Eq. (11),
`results.tex:54-57`), reusing `Optimization.scenarioExpectation`. -/
noncomputable def meanFloodScenario {I K : Type*} [Fintype K] (Δ : I → K → ℕ)
    (p : K → ℝ) : I → ℝ :=
  scenarioExpectation p (floodProfile Δ)

lemma meanFloodScenario_def {I K : Type*} [Fintype K] (Δ : I → K → ℕ) (p : K → ℝ) :
    meanFloodScenario Δ p = scenarioExpectation p (floodProfile Δ) := by rfl

@[simp, grind =] lemma meanFloodScenario_apply {I K : Type*} [Fintype K] (Δ : I → K → ℕ)
    (p : K → ℝ) (i : I) :
    meanFloodScenario Δ p i = ∑ k : K, p k * (Δ i k : ℝ) := by
  rw [meanFloodScenario_def, scenarioExpectation_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [smul_eq_mul]

/-- Exact indicator recourse as a function of real flood height profile `δ : I → ℝ`. -/
noncomputable def gridRecourseProfile {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (δ : I → ℝ) (plan : HardeningPlan I) : ℝ :=
  recourseIndicatorVal G plan.height δ

lemma gridRecourseProfile_def {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (δ : I → ℝ) (plan : HardeningPlan I) :
    gridRecourseProfile G δ plan = recourseIndicatorVal G plan.height δ := by rfl

@[simp, grind =] lemma gridRecourseProfile_apply {I J R : Type*} [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (δ : I → ℝ) (plan : HardeningPlan I) :
    gridRecourseProfile G δ plan = recourseIndicatorVal G plan.height δ := by rfl

lemma gridRecourseProfile_floodProfile {I J R K : Type*} [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (k : K) (plan : HardeningPlan I) :
    gridRecourseProfile G (floodProfile Δ k) plan = gridRecourse G Δ k plan := by
  rw [gridRecourseProfile_def G (floodProfile Δ k) plan, gridRecourse_def G Δ k plan]
  rfl

/-- Wait-and-See optimal value `L_WS^*` (`results.tex`, Section 5.1), reusing
`Optimization.waitAndSeeVal`. -/
noncomputable def wsOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) : ℝ :=
  waitAndSeeVal (firstStageFeasibleSet G Δ budget) p (gridRecourse G Δ)

lemma wsOptVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) :
    wsOptVal G Δ budget p =
      waitAndSeeVal (firstStageFeasibleSet G Δ budget) p (gridRecourse G Δ) := by rfl

/-- Expected Value of Perfect Information (`EVPI = L_SO^* - L_WS^*`), reusing
`Optimization.evpi`. -/
noncomputable def gridEvpi {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) : ℝ :=
  evpi (firstStageFeasibleSet G Δ budget) p (gridRecourse G Δ)

lemma gridEvpi_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) :
    gridEvpi G Δ budget p = evpi (firstStageFeasibleSet G Δ budget) p (gridRecourse G Δ) := by rfl

@[simp, grind =] lemma gridEvpi_apply {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ)
    (p : K → ℝ) :
    gridEvpi G Δ budget p = soOptVal G Δ budget p - wsOptVal G Δ budget p := by
  rw [gridEvpi_def, evpi_apply, soOptVal_def, wsOptVal_def]

/-- Expected Value Problem optimal value `L_EV^*`, reusing
`Optimization.expectedValueProblemVal` with exact indicator recourse. -/
noncomputable def evpOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) : ℝ :=
  expectedValueProblemVal (firstStageFeasibleSet G Δ budget) p (floodProfile Δ)
    (gridRecourseProfile G)

lemma evpOptVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ) :
    evpOptVal G Δ budget p = expectedValueProblemVal (firstStageFeasibleSet G Δ budget) p
      (floodProfile Δ) (gridRecourseProfile G) := by rfl

/-- Expected load shed of the mean-value solution `xBar`, `L_SO(xBar)`, reusing
`Optimization.eevVal`. -/
noncomputable def gridEevVal {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ)
    (xBar : HardeningPlan I) : ℝ :=
  eevVal p (floodProfile Δ) (gridRecourseProfile G) xBar

lemma gridEevVal_def {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (xBar : HardeningPlan I) :
    gridEevVal G Δ p xBar = eevVal p (floodProfile Δ) (gridRecourseProfile G) xBar := by rfl

/-- Value of the Stochastic Solution `VSS = L_SO(xBar) - L_SO^*` (`results.tex`, Section 5.1),
reusing `Optimization.vss`. -/
noncomputable def gridVss {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ)
    (xBar : HardeningPlan I) : ℝ :=
  vss (firstStageFeasibleSet G Δ budget) p (floodProfile Δ) (gridRecourseProfile G) xBar

lemma gridVss_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ)
    (xBar : HardeningPlan I) :
    gridVss G Δ budget p xBar = vss (firstStageFeasibleSet G Δ budget) p (floodProfile Δ)
      (gridRecourseProfile G) xBar := by rfl

theorem gridEevVal_eq_soObjective {I J R K : Type*} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ)
    (xBar : HardeningPlan I) :
    gridEevVal G Δ p xBar = soObjective G Δ p xBar := by
  rw [gridEevVal_def, eevVal_apply, soObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gridRecourseProfile_floodProfile G Δ k xBar]

@[simp, grind =] lemma gridVss_apply {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ)
    (p : K → ℝ) (xBar : HardeningPlan I) :
    gridVss G Δ budget p xBar = soObjective G Δ p xBar - soOptVal G Δ budget p := by
  have hFun : (fun k ↦ gridRecourseProfile G (floodProfile Δ k)) = gridRecourse G Δ :=
    funext fun k ↦ funext fun plan ↦ gridRecourseProfile_floodProfile G Δ k plan
  rw [gridVss_def, vss_apply, ← gridEevVal_def, gridEevVal_eq_soObjective, soOptVal_def, hFun]

/-- Attainment of the Expected Value Problem on finite nonempty
`firstStageFeasibleSet`. -/
theorem exists_optimal_evp {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget)
    (p : K → ℝ) :
    ∃ xBar, IsMVPOptimal (firstStageFeasibleSet G Δ budget) p (floodProfile Δ)
      (gridRecourseProfile G) xBar ∧
        mvpObjective p (floodProfile Δ) (gridRecourseProfile G) xBar = evpOptVal G Δ budget p := by
  obtain ⟨xBar, hxMem, hxMin⟩ := Set.exists_min_image
    (firstStageFeasibleSet G Δ budget) (mvpObjective p (floodProfile Δ) (gridRecourseProfile G))
    (firstStageFeasibleSet_finite G Δ budget) (firstStageFeasibleSet_nonempty G Δ hB)
  have hMVP : IsMVPOptimal (firstStageFeasibleSet G Δ budget) p (floodProfile Δ)
      (gridRecourseProfile G) xBar :=
    isMVPOptimal_iff.mpr ⟨hxMem, isMinOn_iff.mpr hxMin⟩
  exact ⟨xBar, hMVP, (expectedValueProblemVal_eq_of_isMVPOptimal hMVP).symm⟩

/-- When `meanFloodScenario Δ p` takes nonnegative integer values `δNat`, the exact indicator
recourse used in Eq. (11) (`results.tex:54-57`) agrees identically with the big-M recourse
formulation Eqs. (3a)--(3n) (`model.tex:140-183`). -/
theorem gridRecourseProfile_mean_eq_recourseBigMVal_of_integral {I J R K : Type*}
    [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (p : K → ℝ)
    {δNat : I → ℕ} (hInt : meanFloodScenario Δ p = fun i ↦ (δNat i : ℝ))
    {mLink1 mLink2 : I → ℝ} {mAngle : R → ℝ} (plan : HardeningPlan I)
    (hM1 : ∀ i ∈ floodedSubstations (fun i (_ : Unit) ↦ δNat i), (δNat i : ℝ) ≤ mLink1 i)
    (hM2 : ∀ i ∈ floodedSubstations (fun i (_ : Unit) ↦ δNat i),
      (plan.height i : ℝ) + 1 / 2 ≤ mLink2 i)
    (hMA : ∀ r : R, 2 * Real.pi * G.susceptance r ≤ mAngle r) :
    gridRecourseProfile G (meanFloodScenario Δ p) plan =
      recourseBigMVal G (fun i (_ : Unit) ↦ δNat i) mLink1 mLink2 mAngle plan.height () := by
  rw [gridRecourseProfile_def G _ plan, hInt]
  exact (recourseBigMVal_eq_recourseIndicatorVal (G := G) (x := plan.height)
    hM1 hM2 (isValidGrid_iff.mp hG).2.2.1 hMA).symm

/-- When `meanFloodScenario Δ p` takes nonnegative integer values `δNat`, `evpOptVal` coincides
with minimizing the big-M recourse value Eqs. (3a)--(3n) over `firstStageFeasibleSet G Δ budget`.
-/
theorem evpOptVal_eq_bigM_of_integral {I J R K : Type*}
    [Fintype I] [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (budget : ℝ) (p : K → ℝ)
    {δNat : I → ℕ} (hInt : meanFloodScenario Δ p = fun i ↦ (δNat i : ℝ))
    {mLink1 mLink2 : I → ℝ} {mAngle : R → ℝ}
    (hM1 : ∀ i ∈ floodedSubstations (fun i (_ : Unit) ↦ δNat i), (δNat i : ℝ) ≤ mLink1 i)
    (hM2 : ∀ i ∈ floodedSubstations (fun i (_ : Unit) ↦ δNat i),
      (G.maxHardening i : ℝ) + 1 / 2 ≤ mLink2 i)
    (hMA : ∀ r : R, 2 * Real.pi * G.susceptance r ≤ mAngle r) :
    evpOptVal G Δ budget p =
      sInf ((fun plan : HardeningPlan I ↦
        recourseBigMVal G (fun i (_ : Unit) ↦ δNat i) mLink1 mLink2 mAngle plan.height ()) ''
        firstStageFeasibleSet G Δ budget) := by
  rw [evpOptVal_def, expectedValueProblemVal_apply]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨plan, hp, rfl⟩
    have hUnbud := (isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hp)).1
    have hM2Plan : ∀ i ∈ floodedSubstations (fun i (_ : Unit) ↦ δNat i),
        (plan.height i : ℝ) + 1 / 2 ≤ mLink2 i := fun i hi ↦ by
      have hLe : (plan.height i : ℝ) ≤ G.maxHardening i := Nat.cast_le.mpr (hUnbud.height_le i)
      linarith [hM2 i hi]
    refine ⟨plan, hp, ?_⟩
    rw [mvpObjective_apply, ← meanFloodScenario_def]
    exact (gridRecourseProfile_mean_eq_recourseBigMVal_of_integral
      hG Δ p hInt plan hM1 hM2Plan hMA).symm
  · rintro ⟨plan, hp, rfl⟩
    have hUnbud := (isFirstStageFeasible_iff.mp (mem_firstStageFeasibleSet_iff.mp hp)).1
    have hM2Plan : ∀ i ∈ floodedSubstations (fun i (_ : Unit) ↦ δNat i),
        (plan.height i : ℝ) + 1 / 2 ≤ mLink2 i := fun i hi ↦ by
      have hLe : (plan.height i : ℝ) ≤ G.maxHardening i := Nat.cast_le.mpr (hUnbud.height_le i)
      linarith [hM2 i hi]
    refine ⟨plan, hp, ?_⟩
    rw [mvpObjective_apply, ← meanFloodScenario_def]
    exact gridRecourseProfile_mean_eq_recourseBigMVal_of_integral
      hG Δ p hInt plan hM1 hM2Plan hMA

/-- Wait-and-See lower bound `L_WS^* ≤ L_SO^*` (`results.tex`, Section 5.1). -/
theorem wsOptVal_le_soOptVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k) :
    wsOptVal G Δ budget p ≤ soOptVal G Δ budget p := by
  rw [wsOptVal_def, soOptVal_def]
  exact waitAndSeeVal_le_recourseOptVal (firstStageFeasibleSet_nonempty G Δ hB) hp
    (bddBelow_gridRecourse hG Δ _)

/-- Nonnegativity of `EVPI = L_SO^* - L_WS^*` (`results.tex`, Section 5.1). -/
theorem gridEvpi_nonneg {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k) :
    0 ≤ gridEvpi G Δ budget p := by
  rw [gridEvpi_def]
  exact evpi_nonneg (firstStageFeasibleSet_nonempty G Δ hB) hp (bddBelow_gridRecourse hG Δ _)

/-- Expected Value upper bound `L_SO^* ≤ L_SO(xBar)` (`results.tex`, Section 5.1). -/
theorem soOptVal_le_gridEevVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (budget : ℝ)
    {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k) {xBar : HardeningPlan I}
    (hxBar : xBar ∈ firstStageFeasibleSet G Δ budget) :
    soOptVal G Δ budget p ≤ gridEevVal G Δ p xBar := by
  have hFun : (fun k ↦ gridRecourseProfile G (floodProfile Δ k)) = gridRecourse G Δ :=
    funext fun k ↦ funext fun plan ↦ gridRecourseProfile_floodProfile G Δ k plan
  rw [soOptVal_def, gridEevVal_def, ← hFun]
  exact recourseOptVal_le_eevVal hxBar
    (bddBelow_recourseObjective hp fun k ↦ by
      simp_rw [gridRecourseProfile_floodProfile]
      exact bddBelow_gridRecourse hG Δ _ k)

/-- Nonnegativity of `VSS = L_SO(xBar) - L_SO^*` (`results.tex`, Section 5.1). -/
theorem gridVss_nonneg {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (budget : ℝ)
    {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k) {xBar : HardeningPlan I}
    (hxBar : xBar ∈ firstStageFeasibleSet G Δ budget) :
    0 ≤ gridVss G Δ budget p xBar := by
  have hFun : (fun k ↦ gridRecourseProfile G (floodProfile Δ k)) = gridRecourse G Δ :=
    funext fun k ↦ funext fun plan ↦ gridRecourseProfile_floodProfile G Δ k plan
  rw [gridVss_def]
  exact vss_nonneg hxBar
    (bddBelow_recourseObjective hp fun k ↦ by
      simp_rw [gridRecourseProfile_floodProfile]
      exact bddBelow_gridRecourse hG Δ _ k)

/-- Full Wait-and-See / SO / EEV inequality chain `L_WS^* ≤ L_SO^* ≤ L_SO(xBar)`. -/
theorem wsOptVal_le_soOptVal_le_gridEevVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} (hp : ∀ k : K, 0 ≤ p k)
    {xBar : HardeningPlan I} (hxBar : xBar ∈ firstStageFeasibleSet G Δ budget) :
    wsOptVal G Δ budget p ≤ soOptVal G Δ budget p ∧
      soOptVal G Δ budget p ≤ gridEevVal G Δ p xBar :=
  ⟨wsOptVal_le_soOptVal hG Δ hB hp, soOptVal_le_gridEevVal hG Δ budget hp hxBar⟩

private lemma firstStageFeasibleSet_tighten_subset {I J R K : Type*} [Fintype I] [Fintype K]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (budget : ℝ) :
    firstStageFeasibleSet (tightenGrid G Δ) Δ budget ⊆ firstStageFeasibleSet G Δ budget := by
  intro plan hp
  rw [mem_firstStageFeasibleSet_iff, isFirstStageFeasible_iff] at hp ⊢
  obtain ⟨hUnbud, hCost⟩ := hp
  have hUnbudG : IsUnbudgetedHardening G Δ plan := by
    rw [isUnbudgetedHardening_iff] at hUnbud ⊢
    refine ⟨hUnbud.1, fun i hi ↦ ⟨(hUnbud.2 i hi).1, ?_⟩⟩
    have hLe := (hUnbud.2 i hi).2
    rw [tightenGrid_maxHardening] at hLe
    have hBin := (hUnbud.2 i hi).1
    have hy0 : 0 ≤ plan.choose i := by rcases hBin with h0 | h1 <;> linarith
    have hMin : ((min (G.maxHardening i) (maxFloodHeight Δ i) : ℕ) : ℝ) ≤
        (G.maxHardening i : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    exact hLe.trans (mul_le_mul_of_nonneg_right hMin hy0)
  have hCostG : hardeningCost G Δ plan = hardeningCost (tightenGrid G Δ) Δ plan := by
    rw [hardeningCost_def, hardeningCost_def]; rfl
  exact ⟨hUnbudG, hCostG ▸ hCost⟩

private lemma tightenHardeningPlan_mem_firstStageFeasibleSet {I J R K : Type*} [Fintype I]
    [Fintype K] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) {budget : ℝ}
    {plan : HardeningPlan I} (hp : plan ∈ firstStageFeasibleSet G Δ budget) :
    tightenHardeningPlan Δ plan ∈ firstStageFeasibleSet (tightenGrid G Δ) Δ budget := by
  rw [mem_firstStageFeasibleSet_iff, isFirstStageFeasible_iff] at hp ⊢
  exact ⟨tightenHardeningPlan_isUnbudgetedHardening hp.1,
    (hardeningCost_tightenHardeningPlan_le hG Δ plan).trans hp.2⟩

/-- Tightening `H_i ↦ min(H_i, W_i)` preserves `soOptVal`. -/
theorem soOptVal_tightenGrid {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} :
    soOptVal (tightenGrid G Δ) Δ budget p = soOptVal G Δ budget p := by
  obtain ⟨xT, hxT, _, hxTEq⟩ := exists_optimal_so (tightenGrid G Δ) Δ hB p
  obtain ⟨xG, hxG, _, hxGEq⟩ := exists_optimal_so G Δ hB p
  refine le_antisymm ?_ ?_
  · have hMem := tightenHardeningPlan_mem_firstStageFeasibleSet hG Δ hxG
    have hLe := soOptVal_le_soObjective (tightenGrid G Δ) Δ budget p hMem
    rwa [soObjective_tightenHardeningPlan, hxGEq] at hLe
  · have hMem := firstStageFeasibleSet_tighten_subset G Δ budget hxT
    have hLe := soOptVal_le_soObjective G Δ budget p hMem
    have hSame : soObjective G Δ p xT = soObjective (tightenGrid G Δ) Δ p xT := by
      simp only [soObjective_apply, gridRecourse_def, recourseIndicatorVal_def,
        totalLoadShed_tightenGrid, isIndicatorRecourseFeasible_tightenGrid_iff]
    rwa [hSame, hxTEq] at hLe

/-- Tightening `H_i ↦ min(H_i, W_i)` preserves `roOptVal`. -/
theorem roOptVal_tightenGrid {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) :
    roOptVal (tightenGrid G Δ) Δ budget = roOptVal G Δ budget := by
  obtain ⟨xT, hxT, _, hxTEq⟩ := exists_optimal_ro (tightenGrid G Δ) Δ hB
  obtain ⟨xG, hxG, _, hxGEq⟩ := exists_optimal_ro G Δ hB
  refine le_antisymm ?_ ?_
  · have hMem := tightenHardeningPlan_mem_firstStageFeasibleSet hG Δ hxG
    have hLe : roOptVal (tightenGrid G Δ) Δ budget ≤
        roObjective (tightenGrid G Δ) Δ (tightenHardeningPlan Δ xG) := by
      rw [roOptVal_def]
      exact csInf_le (bddBelow_roObjective (tightenGrid G Δ) Δ budget) ⟨_, hMem, rfl⟩
    rwa [roObjective_tightenHardeningPlan, hxGEq] at hLe
  · have hMem := firstStageFeasibleSet_tighten_subset G Δ budget hxT
    have hLe : roOptVal G Δ budget ≤ roObjective G Δ xT := by
      rw [roOptVal_def]
      exact csInf_le (bddBelow_roObjective G Δ budget) ⟨_, hMem, rfl⟩
    have hSame : roObjective G Δ xT = roObjective (tightenGrid G Δ) Δ xT := by
      simp only [roObjective_def, gridRecourse_def, recourseIndicatorVal_def,
        totalLoadShed_tightenGrid, isIndicatorRecourseFeasible_tightenGrid_iff]
    rwa [hSame, hxTEq] at hLe

/-- Tightening `H_i ↦ min(H_i, W_i)` preserves `wsOptVal`. -/
theorem wsOptVal_tightenGrid {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {budget : ℝ} (hB : 0 ≤ budget) {p : K → ℝ} :
    wsOptVal (tightenGrid G Δ) Δ budget p = wsOptVal G Δ budget p := by
  rw [wsOptVal_def, wsOptVal_def, waitAndSeeVal_apply, waitAndSeeVal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hSame : ∀ plan : HardeningPlan I,
      gridRecourse (tightenGrid G Δ) Δ k plan = gridRecourse G Δ k plan := fun plan ↦ by
    simp only [gridRecourse_def, recourseIndicatorVal_def, totalLoadShed_tightenGrid,
      isIndicatorRecourseFeasible_tightenGrid_iff]
  have hNeT := (firstStageFeasibleSet_nonempty (tightenGrid G Δ) Δ hB).image
    (gridRecourse (tightenGrid G Δ) Δ k)
  have hBddT : BddBelow (gridRecourse (tightenGrid G Δ) Δ k ''
      firstStageFeasibleSet (tightenGrid G Δ) Δ budget) :=
    bddBelow_gridRecourse (isValidGrid_tightenGrid_iff.mpr hG) Δ _ k
  have hBddG := bddBelow_gridRecourse hG Δ (firstStageFeasibleSet G Δ budget) k
  refine le_antisymm ?_ ?_
  · refine le_csInf ((firstStageFeasibleSet_nonempty G Δ hB).image _) ?_
    rintro _ ⟨plan, hp, rfl⟩
    rw [← gridRecourse_tightenHardeningPlan G Δ k plan]
    exact csInf_le hBddT ⟨_, tightenHardeningPlan_mem_firstStageFeasibleSet hG Δ hp, rfl⟩
  · refine le_csInf hNeT ?_
    rintro _ ⟨plan, hp, rfl⟩
    rw [hSame plan]
    exact csInf_le hBddG ⟨_, firstStageFeasibleSet_tighten_subset G Δ budget hp, rfl⟩

end WaitAndSeeEVPIAndVSS

section TotalDisasterManagement

/-- Total disaster management stochastic objective
`ω * L_SO(plan) + ∑ i ∈ I_f, (f_i y_i + v_i x_i)` (`model.tex`, line 255). -/
noncomputable def tdmSOObjective {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (ω : ℝ)
    (plan : HardeningPlan I) : ℝ :=
  ω * soObjective G Δ p plan + hardeningCost G Δ plan

lemma tdmSOObjective_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (ω : ℝ)
    (plan : HardeningPlan I) :
    tdmSOObjective G Δ p ω plan = ω * soObjective G Δ p plan + hardeningCost G Δ plan := by rfl

theorem tdmSOObjective_eq_twoStageObjective {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (ω : ℝ)
    (plan : HardeningPlan I) :
    tdmSOObjective G Δ p ω plan =
      twoStageObjective (hardeningCost G Δ) p (fun k x ↦ ω * gridRecourse G Δ k x) plan := by
  rw [tdmSOObjective_def G Δ p ω plan, twoStageObjective_apply, soObjective_apply, Finset.mul_sum,
    add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Optimal value `TDM_SO(ω)` (`model.tex`, line 255). -/
noncomputable def tdmSOVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (ω : ℝ) : ℝ :=
  sInf (tdmSOObjective G Δ p ω '' unbudgetedHardeningSet G Δ)

lemma tdmSOVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (ω : ℝ) :
    tdmSOVal G Δ p ω = sInf (tdmSOObjective G Δ p ω '' unbudgetedHardeningSet G Δ) := by rfl

theorem exists_optimal_tdmSO {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (p : K → ℝ) (ω : ℝ) :
    ∃ xStar ∈ unbudgetedHardeningSet G Δ,
      IsMinOn (tdmSOObjective G Δ p ω) (unbudgetedHardeningSet G Δ) xStar ∧
        tdmSOObjective G Δ p ω xStar = tdmSOVal G Δ p ω := by
  obtain ⟨xStar, hxMem, hxMin⟩ := Set.exists_min_image
    (unbudgetedHardeningSet G Δ) (tdmSOObjective G Δ p ω)
    (unbudgetedHardeningSet_finite G Δ) (unbudgetedHardeningSet_nonempty G Δ)
  have hIsMin : IsMinOn (tdmSOObjective G Δ p ω) (unbudgetedHardeningSet G Δ) xStar :=
    isMinOn_iff.mpr hxMin
  refine ⟨xStar, hxMem, hIsMin, ?_⟩
  rw [tdmSOVal_def]
  exact (sInf_eq_value_of_isMinOn hIsMin hxMem).symm

/-- Wait-and-See lower bound on `TDM_SO(ω)` via
`Optimization.waitAndSeeWithCostVal_le_sInf_twoStageObjective`. -/
theorem waitAndSeeWithCostVal_le_tdmSOVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype K] [DecidableEq J] {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ)
    {p : K → ℝ} (hp : IsProbWeights p) {ω : ℝ} (hω : 0 ≤ ω) :
    waitAndSeeWithCostVal (unbudgetedHardeningSet G Δ) (hardeningCost G Δ) p
        (fun k x ↦ ω * gridRecourse G Δ k x) ≤ tdmSOVal G Δ p ω := by
  rw [tdmSOVal_def]
  have hImg : tdmSOObjective G Δ p ω '' unbudgetedHardeningSet G Δ =
      twoStageObjective (hardeningCost G Δ) p (fun k x ↦ ω * gridRecourse G Δ k x) ''
        unbudgetedHardeningSet G Δ := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (tdmSOObjective_eq_twoStageObjective G Δ p ω x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, tdmSOObjective_eq_twoStageObjective G Δ p ω x⟩
  rw [hImg]
  refine waitAndSeeWithCostVal_le_sInf_twoStageObjective (unbudgetedHardeningSet_nonempty G Δ) hp ?_
  intro k
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact add_nonneg (hardeningCost_nonneg hG (mem_unbudgetedHardeningSet_iff.mp hx))
    (mul_nonneg hω (gridRecourse_nonneg hG Δ k x))

/-- Direct robust total disaster management objective `ω * L_RO(plan) + cost(plan)`. -/
noncomputable def tdmROObjective {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (ω : ℝ)
    (plan : HardeningPlan I) : ℝ :=
  ω * roObjective G Δ plan + hardeningCost G Δ plan

lemma tdmROObjective_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (ω : ℝ) (plan : HardeningPlan I) :
    tdmROObjective G Δ ω plan = ω * roObjective G Δ plan + hardeningCost G Δ plan := by rfl

/-- Epigraph feasibility for `TDM_RO` (`model.tex`, line 260). -/
def IsTDMROEpigraphFeasible {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) (τ : ℝ) : Prop :=
  IsUnbudgetedHardening G Δ plan ∧ ∀ k : K, gridRecourse G Δ k plan ≤ τ

@[simp, grind =] lemma isTDMROEpigraphFeasible_iff {I J R K : Type*} [Fintype J] [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ} {plan : HardeningPlan I} {τ : ℝ} :
    IsTDMROEpigraphFeasible G Δ plan τ ↔
      IsUnbudgetedHardening G Δ plan ∧ ∀ k : K, gridRecourse G Δ k plan ≤ τ := by
  exact Iff.rfl

/-- Optimal value `TDM_RO(ω)` (`model.tex`, line 260). -/
noncomputable def tdmROVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (ω : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ plan τ, IsTDMROEpigraphFeasible G Δ plan τ ∧ z = ω * τ + hardeningCost G Δ plan}

lemma tdmROVal_def {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (ω : ℝ) :
    tdmROVal G Δ ω = sInf {z : ℝ |
      ∃ plan τ, IsTDMROEpigraphFeasible G Δ plan τ ∧ z = ω * τ + hardeningCost G Δ plan} := by rfl

/-- Attainment of `tdmROObjective` on `unbudgetedHardeningSet G Δ`. -/
theorem exists_optimal_tdmRO_plan {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) (ω : ℝ) :
    ∃ xStar ∈ unbudgetedHardeningSet G Δ,
      IsMinOn (tdmROObjective G Δ ω) (unbudgetedHardeningSet G Δ) xStar :=
  let ⟨xStar, hxMem, hxMin⟩ := Set.exists_min_image
    (unbudgetedHardeningSet G Δ) (tdmROObjective G Δ ω)
    (unbudgetedHardeningSet_finite G Δ) (unbudgetedHardeningSet_nonempty G Δ)
  ⟨xStar, hxMem, isMinOn_iff.mpr hxMin⟩

/-- Exact equivalence between the epigraph definition `tdmROVal` (`model.tex`, line 260) and
minimizing `tdmROObjective` when `0 ≤ ω` and `K` is nonempty. -/
theorem tdmROVal_eq_sInf_tdmROObjective {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Finite K] [Nonempty K] [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    {ω : ℝ} (hω : 0 ≤ ω) :
    tdmROVal G Δ ω = sInf (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ) := by
  rw [tdmROVal_def]
  have hBddObj : BddBelow (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ) :=
    ((unbudgetedHardeningSet_finite G Δ).image (tdmROObjective G Δ ω)).bddBelow
  have hNeEpi : {z : ℝ |
      ∃ plan τ, IsTDMROEpigraphFeasible G Δ plan τ ∧
        z = ω * τ + hardeningCost G Δ plan}.Nonempty :=
    ⟨tdmROObjective G Δ ω (zeroHardeningPlan I), zeroHardeningPlan I,
      roObjective G Δ (zeroHardeningPlan I),
      isTDMROEpigraphFeasible_iff.mpr ⟨zeroHardeningPlan_isUnbudgetedHardening G Δ,
        fun k ↦ le_roObjective G Δ (zeroHardeningPlan I) k⟩,
      tdmROObjective_def G Δ ω (zeroHardeningPlan I)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ((unbudgetedHardeningSet_nonempty G Δ).image _) ?_
    rintro _ ⟨plan, hp, rfl⟩
    refine csInf_le ?_ ⟨plan, roObjective G Δ plan, isTDMROEpigraphFeasible_iff.mpr
      ⟨mem_unbudgetedHardeningSet_iff.mp hp, fun k ↦ le_roObjective G Δ plan k⟩,
      tdmROObjective_def G Δ ω plan⟩
    obtain ⟨m, hm⟩ := hBddObj
    refine ⟨m, ?_⟩
    rintro _ ⟨p', τ', hEpi, rfl⟩
    have hP' := isTDMROEpigraphFeasible_iff.mp hEpi
    have hLe : tdmROObjective G Δ ω p' ≤ ω * τ' + hardeningCost G Δ p' := by
      rw [tdmROObjective_def]
      exact add_le_add (mul_le_mul_of_nonneg_left (roObjective_le hP'.2) hω) le_rfl
    exact (hm ⟨p', mem_unbudgetedHardeningSet_iff.mpr hP'.1, rfl⟩).trans hLe
  · refine le_csInf hNeEpi ?_
    rintro _ ⟨plan, τ, hEpi, rfl⟩
    have hP := isTDMROEpigraphFeasible_iff.mp hEpi
    have hLe : tdmROObjective G Δ ω plan ≤ ω * τ + hardeningCost G Δ plan := by
      rw [tdmROObjective_def]
      exact add_le_add (mul_le_mul_of_nonneg_left (roObjective_le hP.2) hω) le_rfl
    exact (csInf_le hBddObj ⟨plan, mem_unbudgetedHardeningSet_iff.mpr hP.1, rfl⟩).trans hLe

/-- Total disaster management upper bound `TDM_SO(ω) ≤ TDM_RO(ω)` for `0 ≤ ω` and
`IsProbWeights p`. -/
theorem tdmSOVal_le_tdmROVal {I J R K : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] (G : SubstationGrid I J R) (Δ : I → K → ℕ) {p : K → ℝ}
    (hp : IsProbWeights p) {ω : ℝ} (hω : 0 ≤ ω) :
    tdmSOVal G Δ p ω ≤ tdmROVal G Δ ω := by
  have : Nonempty K := hp.nonempty
  rw [tdmROVal_eq_sInf_tdmROObjective G Δ hω]
  obtain ⟨xR, hxR, hxRMin⟩ := exists_optimal_tdmRO_plan G Δ ω
  have hEqRO : sInf (tdmROObjective G Δ ω '' unbudgetedHardeningSet G Δ) =
      tdmROObjective G Δ ω xR :=
    sInf_eq_value_of_isMinOn hxRMin hxR
  rw [hEqRO]
  have hBddSO : BddBelow (tdmSOObjective G Δ p ω '' unbudgetedHardeningSet G Δ) :=
    ((unbudgetedHardeningSet_finite G Δ).image (tdmSOObjective G Δ p ω)).bddBelow
  have hLe1 : tdmSOVal G Δ p ω ≤ tdmSOObjective G Δ p ω xR := by
    rw [tdmSOVal_def]
    exact csInf_le hBddSO ⟨xR, hxR, rfl⟩
  have hLe2 : tdmSOObjective G Δ p ω xR ≤ tdmROObjective G Δ ω xR := by
    rw [tdmSOObjective_def, tdmROObjective_def]
    exact add_le_add (mul_le_mul_of_nonneg_left (soObjective_le_roObjective G Δ hp xR) hω) le_rfl
  exact hLe1.trans hLe2

end TotalDisasterManagement

end Papers.arxiv_2302_10408
