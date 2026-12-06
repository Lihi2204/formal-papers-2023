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

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Carriers and Two-Stage Substation-Hardening Formulations

Core mathematical objects and constraint predicates for the scenario-based stochastic and robust
substation-hardening models over a DC power flow grid (`arXiv:2302.10408v1`, Sections 3.1--3.5).

## Main declarations

- `Papers.arxiv_2302_10408.SubstationGrid`: power network, bus-to-substation assignment,
  electrical branch parameters, generation bounds, demands, and hardening costs.
- `Papers.arxiv_2302_10408.IsValidGrid`: nonnegativity and interval-ordering assumptions on
  loads, thermal limits, susceptances, generation bounds, and hardening costs.
- `Papers.arxiv_2302_10408.HardeningPlan`,
  `Papers.arxiv_2302_10408.IsUnbudgetedHardening`,
  `Papers.arxiv_2302_10408.IsFirstStageFeasible`: binary hardening indicators and integer
  flood-protection heights restricted to flooded substations.
- `Papers.arxiv_2302_10408.PowerFlowDispatch`,
  `Papers.arxiv_2302_10408.IsBaseDispatchFeasible`,
  `Papers.arxiv_2302_10408.IsBigMRecourseFeasible`,
  `Papers.arxiv_2302_10408.IsIndicatorRecourseFeasible`: second-stage DC power flow variables,
  big-M formulation (Eqs. (3a)--(3n), `model.tex:140-183`), exact indicator semantics,
  and bridges to `ElectricalNetwork.directedIncidenceMatrix` and
  `ElectricalNetwork.lineSusceptanceMatrix`.
- `Papers.arxiv_2302_10408.recourseBigMVal`,
  `Papers.arxiv_2302_10408.recourseIndicatorVal`: second-stage recourse optimal values.

## Source correspondence

Corresponds to `model.tex`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes regarding `F_r + 2 * π * B_r` vs
`2 * π * B_r` and fractional mean flood scenarios in Eq. (11) (`results.tex:54-57`).
-/

public section

namespace Papers.arxiv_2302_10408

open Optimization ElectricalNetwork Matrix

section GridAndFloodSets

/-- Power grid network together with substation assignment, DC branch parameters, generation limits,
bus demands, and per-substation hardening cost and height parameters. -/
@[ext] structure SubstationGrid (I J R : Type*) where
  /-- Substation containing each bus (`\theta(j)`). -/
  substation : J → I
  /-- Sending bus of each directed branch (`\lambda(r)`). -/
  fromBus : R → J
  /-- Receiving bus of each directed branch (`\mu(r)`). -/
  toBus : R → J
  /-- Reference/slack bus whose phase angle is fixed to `0` (`\beta`). -/
  slackBus : J
  /-- Branch susceptance (`B_r`). -/
  susceptance : R → ℝ
  /-- Maximum thermal power flow limit on each branch (`F_r`). -/
  thermalLimit : R → ℝ
  /-- Power demand at each bus (`D_j`). -/
  load : J → ℝ
  /-- Minimum generation output when generator at bus `j` is committed (`\underline{G}_j`). -/
  genMin : J → ℝ
  /-- Maximum generation output when generator at bus `j` is committed (`\overline{G}_j`). -/
  genMax : J → ℝ
  /-- Fixed cost of hardening substation `i` (`f_i`). -/
  fixedCost : I → ℝ
  /-- Variable cost per unit hardening height at substation `i` (`v_i`). -/
  varCost : I → ℝ
  /-- Maximum discrete flood height to which substation `i` can be hardened (`H_i`). -/
  maxHardening : I → ℕ

/-- Physical nonnegativity and bound-ordering assumptions on `SubstationGrid` parameters. -/
def IsValidGrid {I J R : Type*} (G : SubstationGrid I J R) : Prop :=
  (∀ j : J, 0 ≤ G.load j) ∧
    (∀ r : R, 0 ≤ G.thermalLimit r) ∧
    (∀ r : R, 0 ≤ G.susceptance r) ∧
    (∀ j : J, 0 ≤ G.genMin j ∧ G.genMin j ≤ G.genMax j) ∧
    (∀ i : I, 0 ≤ G.fixedCost i ∧ 0 ≤ G.varCost i)

@[simp, grind =] lemma isValidGrid_iff {I J R : Type*} {G : SubstationGrid I J R} :
    IsValidGrid G ↔
      (∀ j : J, 0 ≤ G.load j) ∧
        (∀ r : R, 0 ≤ G.thermalLimit r) ∧
        (∀ r : R, 0 ≤ G.susceptance r) ∧
        (∀ j : J, 0 ≤ G.genMin j ∧ G.genMin j ≤ G.genMax j) ∧
        (∀ i : I, 0 ≤ G.fixedCost i ∧ 0 ≤ G.varCost i) := by exact Iff.rfl

/-- Set of substations that experience positive flood height in at least one scenario (`I_f`). -/
def floodedSubstations {I K : Type*} (Δ : I → K → ℕ) : Set I :=
  {i : I | ∃ k : K, 0 < Δ i k}

@[simp, grind =] lemma mem_floodedSubstations_iff {I K : Type*} {Δ : I → K → ℕ} {i : I} :
    i ∈ floodedSubstations Δ ↔ ∃ k : K, 0 < Δ i k := by exact Iff.rfl

/-- Finset of substations flooded in at least one scenario (`I_f`). -/
noncomputable def floodedSubstationFinset {I K : Type*} [Fintype I] (Δ : I → K → ℕ) : Finset I :=
  @Finset.filter I (fun i ↦ ∃ k : K, 0 < Δ i k) (Classical.decPred _) Finset.univ

lemma floodedSubstationFinset_def {I K : Type*} [Fintype I] (Δ : I → K → ℕ) :
    floodedSubstationFinset Δ =
      @Finset.filter I (fun i ↦ ∃ k : K, 0 < Δ i k) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] lemma mem_floodedSubstationFinset_iff {I K : Type*} [Fintype I]
    {Δ : I → K → ℕ} {i : I} :
    i ∈ floodedSubstationFinset Δ ↔ i ∈ floodedSubstations Δ := by
  simp [floodedSubstationFinset_def]

/-- Maximum flood height across all scenarios at substation `i` (`W_i`). -/
def maxFloodHeight {I K : Type*} [Fintype K] (Δ : I → K → ℕ) (i : I) : ℕ :=
  Finset.univ.sup (fun k : K ↦ Δ i k)

lemma maxFloodHeight_def {I K : Type*} [Fintype K] (Δ : I → K → ℕ) (i : I) :
    maxFloodHeight Δ i = Finset.univ.sup (fun k : K ↦ Δ i k) := by rfl

/-- In every scenario `k`, the flood height at `i` is at most `maxFloodHeight Δ i`. -/
theorem le_maxFloodHeight {I K : Type*} [Fintype K] (Δ : I → K → ℕ) (i : I) (k : K) :
    Δ i k ≤ maxFloodHeight Δ i :=
  Finset.le_sup (f := fun k' : K ↦ Δ i k') (Finset.mem_univ k)

/-- If `K` is nonempty, some scenario attains `maxFloodHeight Δ i`. -/
theorem exists_eq_maxFloodHeight {I K : Type*} [Fintype K] [Nonempty K]
    (Δ : I → K → ℕ) (i : I) :
    ∃ k : K, Δ i k = maxFloodHeight Δ i := by
  have hne : (Finset.univ : Finset K).Nonempty := Finset.univ_nonempty
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset K) hne (fun k' ↦ Δ i k')
  exact ⟨k, hk.symm⟩

/-- A substation belongs to `floodedSubstations Δ` iff its maximum flood height is positive. -/
theorem mem_floodedSubstations_iff_pos_maxFloodHeight {I K : Type*} [Fintype K]
    {Δ : I → K → ℕ} {i : I} :
    i ∈ floodedSubstations Δ ↔ 0 < maxFloodHeight Δ i := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    exact lt_of_lt_of_le hk (le_maxFloodHeight Δ i k)
  · intro hPos
    by_contra hNot
    have hZero : ∀ k : K, Δ i k = 0 := by
      intro k
      by_contra hk
      exact hNot ⟨k, Nat.pos_of_ne_zero hk⟩
    have hSup : maxFloodHeight Δ i ≤ 0 := by
      rw [maxFloodHeight_def]
      exact Finset.sup_le fun k _ ↦ (hZero k).le
    omega

/-- Outside `floodedSubstations Δ`, the flood height vanishes in every scenario. -/
theorem floodHeight_eq_zero_of_notMem {I K : Type*} {Δ : I → K → ℕ} {i : I}
    (hi : i ∉ floodedSubstations Δ) (k : K) : Δ i k = 0 := by
  by_contra hk
  exact hi ⟨k, Nat.pos_of_ne_zero hk⟩

/-- Tightened grid obtained by capping `maxHardening i` at `min (G.maxHardening i)
(maxFloodHeight Δ i)`. -/
@[expose] def tightenGrid {I J R K : Type*} [Fintype K] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) : SubstationGrid I J R where
  substation := G.substation
  fromBus := G.fromBus
  toBus := G.toBus
  slackBus := G.slackBus
  susceptance := G.susceptance
  thermalLimit := G.thermalLimit
  load := G.load
  genMin := G.genMin
  genMax := G.genMax
  fixedCost := G.fixedCost
  varCost := G.varCost
  maxHardening := fun i ↦ min (G.maxHardening i) (maxFloodHeight Δ i)

@[simp, grind =] lemma tightenGrid_maxHardening {I J R K : Type*} [Fintype K]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (i : I) :
    (tightenGrid G Δ).maxHardening i = min (G.maxHardening i) (maxFloodHeight Δ i) := by rfl

lemma isValidGrid_tightenGrid_iff {I J R K : Type*} [Fintype K] {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} :
    IsValidGrid (tightenGrid G Δ) ↔ IsValidGrid G := by
  simp [isValidGrid_iff, tightenGrid]

end GridAndFloodSets

section FirstStage

/-- First-stage substation-hardening decision vector `(y, x)`: binary hardening indicators `choose`
and nonnegative integer hardening heights `height`. -/
@[ext] structure HardeningPlan (I : Type*) where
  /-- Binary indicator `y_i` for hardening substation `i`. -/
  choose : I → ℝ
  /-- Discrete hardening height `x_i` at substation `i`. -/
  height : I → ℕ

/-- The trivial zero hardening plan `(y = 0, x = 0)`. -/
def zeroHardeningPlan (I : Type*) : HardeningPlan I where
  choose := 0
  height := 0

@[simp, grind =] lemma zeroHardeningPlan_choose (I : Type*) (i : I) :
    (zeroHardeningPlan I).choose i = 0 := by rfl

@[simp, grind =] lemma zeroHardeningPlan_height (I : Type*) (i : I) :
    (zeroHardeningPlan I).height i = 0 := by rfl

/-- Total substation-hardening expenditure `∑ i ∈ I_f, (f_i * y_i + v_i * x_i)`. -/
noncomputable def hardeningCost {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) (plan : HardeningPlan I) : ℝ :=
  ∑ i ∈ floodedSubstationFinset Δ,
    (G.fixedCost i * plan.choose i + G.varCost i * (plan.height i : ℝ))

lemma hardeningCost_def {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) (plan : HardeningPlan I) :
    hardeningCost G Δ plan =
      ∑ i ∈ floodedSubstationFinset Δ,
        (G.fixedCost i * plan.choose i + G.varCost i * (plan.height i : ℝ)) := by rfl

@[simp, grind =] lemma hardeningCost_zeroHardeningPlan {I J R K : Type*} [Fintype I]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) :
    hardeningCost G Δ (zeroHardeningPlan I) = 0 := by
  simp [hardeningCost_def]

/-- Feasibility of a hardening plan without a budget constraint: variables outside `I_f` are `0`,
and on `I_f` each `y_i` is binary with `x_i ≤ H_i * y_i`. -/
def IsUnbudgetedHardening {I J R K : Type*} (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (plan : HardeningPlan I) : Prop :=
  (∀ i : I, i ∉ floodedSubstations Δ → plan.choose i = 0 ∧ plan.height i = 0) ∧
    (∀ i : I, i ∈ floodedSubstations Δ →
      IsBinary (plan.choose i) ∧ (plan.height i : ℝ) ≤ (G.maxHardening i : ℝ) * plan.choose i)

@[simp, grind =] lemma isUnbudgetedHardening_iff {I J R K : Type*} {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} {plan : HardeningPlan I} :
    IsUnbudgetedHardening G Δ plan ↔
      (∀ i : I, i ∉ floodedSubstations Δ → plan.choose i = 0 ∧ plan.height i = 0) ∧
        (∀ i : I, i ∈ floodedSubstations Δ →
          IsBinary (plan.choose i) ∧
            (plan.height i : ℝ) ≤ (G.maxHardening i : ℝ) * plan.choose i) := by exact Iff.rfl

/-- Every unbudgeted hardening plan satisfies `height i ≤ maxHardening i`. -/
theorem IsUnbudgetedHardening.height_le {I J R K : Type*} {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} {plan : HardeningPlan I} (h : IsUnbudgetedHardening G Δ plan) (i : I) :
    plan.height i ≤ G.maxHardening i := by
  by_cases hi : i ∈ floodedSubstations Δ
  · obtain ⟨hBin, hLe⟩ := (isUnbudgetedHardening_iff.mp h).2 i hi
    rcases hBin with h0 | h1
    · rw [h0, mul_zero] at hLe
      have hNat : plan.height i = 0 := by simpa using hLe
      rw [hNat]
      exact Nat.zero_le _
    · rw [h1, mul_one] at hLe
      exact Nat.cast_le.mp hLe
  · rw [((isUnbudgetedHardening_iff.mp h).1 i hi).2]
    exact Nat.zero_le _

/-- For any unbudgeted hardening plan, `y_i = 0` implies `x_i = 0`. -/
theorem IsUnbudgetedHardening.height_eq_zero_of_choose_eq_zero {I J R K : Type*}
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {plan : HardeningPlan I}
    (h : IsUnbudgetedHardening G Δ plan) {i : I} (hy : plan.choose i = 0) :
    plan.height i = 0 := by
  by_cases hi : i ∈ floodedSubstations Δ
  · have hLe := ((isUnbudgetedHardening_iff.mp h).2 i hi).2
    rw [hy, mul_zero] at hLe
    simpa using hLe
  · exact ((isUnbudgetedHardening_iff.mp h).1 i hi).2

/-- First-stage feasibility within investment budget `budget`: `IsUnbudgetedHardening` together with
`hardeningCost G Δ plan ≤ budget`. -/
def IsFirstStageFeasible {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) (budget : ℝ) (plan : HardeningPlan I) : Prop :=
  IsUnbudgetedHardening G Δ plan ∧ hardeningCost G Δ plan ≤ budget

@[simp, grind =] lemma isFirstStageFeasible_iff {I J R K : Type*} [Fintype I]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {budget : ℝ} {plan : HardeningPlan I} :
    IsFirstStageFeasible G Δ budget plan ↔
      IsUnbudgetedHardening G Δ plan ∧ hardeningCost G Δ plan ≤ budget := by exact Iff.rfl

/-- Unbudgeted feasible set `X_unbud` of hardening plans. -/
def unbudgetedHardeningSet {I J R K : Type*} (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) : Set (HardeningPlan I) :=
  {plan | IsUnbudgetedHardening G Δ plan}

@[simp, grind =] lemma mem_unbudgetedHardeningSet_iff {I J R K : Type*}
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {plan : HardeningPlan I} :
    plan ∈ unbudgetedHardeningSet G Δ ↔ IsUnbudgetedHardening G Δ plan := by exact Iff.rfl

/-- Budget-constrained feasible first-stage set `X(I)`. -/
def firstStageFeasibleSet {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) (budget : ℝ) : Set (HardeningPlan I) :=
  {plan | IsFirstStageFeasible G Δ budget plan}

@[simp, grind =] lemma mem_firstStageFeasibleSet_iff {I J R K : Type*} [Fintype I]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {budget : ℝ} {plan : HardeningPlan I} :
    plan ∈ firstStageFeasibleSet G Δ budget ↔ IsFirstStageFeasible G Δ budget plan := by
  exact Iff.rfl

/-- The zero hardening plan satisfies `IsUnbudgetedHardening`. -/
theorem zeroHardeningPlan_isUnbudgetedHardening {I J R K : Type*} (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) : IsUnbudgetedHardening G Δ (zeroHardeningPlan I) := by
  rw [isUnbudgetedHardening_iff]
  refine ⟨fun _ _ ↦ ⟨zeroHardeningPlan_choose I _, zeroHardeningPlan_height I _⟩,
    fun _ _ ↦ ⟨Or.inl (zeroHardeningPlan_choose I _), ?_⟩⟩
  simp

/-- For any nonnegative budget, the zero hardening plan is first-stage feasible. -/
theorem zeroHardeningPlan_isFirstStageFeasible {I J R K : Type*} [Fintype I]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget) :
    IsFirstStageFeasible G Δ budget (zeroHardeningPlan I) :=
  ⟨zeroHardeningPlan_isUnbudgetedHardening G Δ, by simpa using hB⟩

/-- For any nonnegative budget, `firstStageFeasibleSet G Δ budget` is nonempty. -/
theorem firstStageFeasibleSet_nonempty {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) {budget : ℝ} (hB : 0 ≤ budget) :
    (firstStageFeasibleSet G Δ budget).Nonempty :=
  ⟨zeroHardeningPlan I, zeroHardeningPlan_isFirstStageFeasible G Δ hB⟩

/-- `unbudgetedHardeningSet G Δ` is nonempty. -/
theorem unbudgetedHardeningSet_nonempty {I J R K : Type*} (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) : (unbudgetedHardeningSet G Δ).Nonempty :=
  ⟨zeroHardeningPlan I, zeroHardeningPlan_isUnbudgetedHardening G Δ⟩

/-- Budget monotonicity: larger budgets enlarge the first-stage feasible set. -/
theorem firstStageFeasibleSet_mono {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    firstStageFeasibleSet G Δ b₁ ⊆ firstStageFeasibleSet G Δ b₂ :=
  fun _ hp ↦ isFirstStageFeasible_iff.mpr
    ⟨(isFirstStageFeasible_iff.mp hp).1, (isFirstStageFeasible_iff.mp hp).2.trans hb⟩

/-- Every unbudgeted hardening plan has nonnegative cost when grid costs are nonnegative. -/
theorem hardeningCost_nonneg {I J R K : Type*} [Fintype I] {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} {plan : HardeningPlan I} (hG : IsValidGrid G)
    (hp : IsUnbudgetedHardening G Δ plan) : 0 ≤ hardeningCost G Δ plan := by
  rw [hardeningCost_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hiS : i ∈ floodedSubstations Δ := mem_floodedSubstationFinset_iff.mp hi
  have hBin := ((isUnbudgetedHardening_iff.mp hp).2 i hiS).1
  have hy0 : 0 ≤ plan.choose i := by
    rcases hBin with h0 | h1
    · rw [h0]
    · rw [h1]; norm_num
  have hC := (isValidGrid_iff.mp hG).2.2.2.2 i
  exact add_nonneg (mul_nonneg hC.1 hy0) (mul_nonneg hC.2 (Nat.cast_nonneg _))

/-- On finite `I`, the set of unbudgeted feasible hardening plans is finite. -/
theorem unbudgetedHardeningSet_finite {I J R K : Type*} [Finite I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) : (unbudgetedHardeningSet G Δ).Finite := by
  classical
  let enc : HardeningPlan I → (I → Bool) × ((i : I) → Fin (G.maxHardening i + 1)) :=
    fun p ↦ (fun i ↦ decide (p.choose i = 1),
      fun i ↦ ⟨min (p.height i) (G.maxHardening i), Nat.lt_succ_of_le (min_le_right _ _)⟩)
  refine Set.Finite.of_finite_image (f := enc) (Set.toFinite _) ?_
  intro p hp q hq hEq
  have hp' : IsUnbudgetedHardening G Δ p := mem_unbudgetedHardeningSet_iff.mp hp
  have hq' : IsUnbudgetedHardening G Δ q := mem_unbudgetedHardeningSet_iff.mp hq
  have hBool : (fun i ↦ decide (p.choose i = 1)) = (fun i ↦ decide (q.choose i = 1)) :=
    congrArg Prod.fst hEq
  have hFin : (fun i ↦ (⟨min (p.height i) (G.maxHardening i),
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (G.maxHardening i + 1))) =
      (fun i ↦ ⟨min (q.height i) (G.maxHardening i),
        Nat.lt_succ_of_le (min_le_right _ _)⟩) := congrArg Prod.snd hEq
  ext i
  · by_cases hi : i ∈ floodedSubstations Δ
    · have hbi := congrFun hBool i
      rcases ((isUnbudgetedHardening_iff.mp hp').2 i hi).1 with hp0 | hp1 <;>
        rcases ((isUnbudgetedHardening_iff.mp hq').2 i hi).1 with hq0 | hq1
      · rw [hp0, hq0]
      · simp [hp0, hq1] at hbi
      · simp [hp1, hq0] at hbi
      · rw [hp1, hq1]
    · rw [((isUnbudgetedHardening_iff.mp hp').1 i hi).1,
        ((isUnbudgetedHardening_iff.mp hq').1 i hi).1]
  · have hfi := congrArg Fin.val (congrFun hFin i)
    dsimp only at hfi
    rw [min_eq_left (hp'.height_le i), min_eq_left (hq'.height_le i)] at hfi
    exact hfi

/-- On finite `I`, the budget-constrained first-stage feasible set is finite. -/
theorem firstStageFeasibleSet_finite {I J R K : Type*} [Fintype I] (G : SubstationGrid I J R)
    (Δ : I → K → ℕ) (budget : ℝ) : (firstStageFeasibleSet G Δ budget).Finite :=
  (unbudgetedHardeningSet_finite G Δ).subset fun _ hp ↦ (isFirstStageFeasible_iff.mp hp).1

end FirstStage

section SecondStage

/-- Second-stage DC power flow dispatch variables `(z, s, g, u, \alpha, e)`. -/
@[ext] structure PowerFlowDispatch (J R : Type*) where
  /-- Operational binary indicator `z_j` at bus `j`. -/
  busOp : J → ℝ
  /-- Power demand satisfied `s_j` at bus `j`. -/
  loadServed : J → ℝ
  /-- Power generated `g_j` at bus `j`. -/
  genPower : J → ℝ
  /-- Generator commitment binary indicator `u_j` at bus `j`. -/
  genCommit : J → ℝ
  /-- Voltage phase angle `\alpha_j` at bus `j`. -/
  angle : J → ℝ
  /-- Active power flow `e_r` along directed branch `r`. -/
  branchFlow : R → ℝ

/-- The trivial zero-flow, zero-generation, full-load-shed dispatch given bus indicators `z`. -/
def zeroFlowDispatch {J R : Type*} (z : J → ℝ) : PowerFlowDispatch J R where
  busOp := z
  loadServed := 0
  genPower := 0
  genCommit := 0
  angle := 0
  branchFlow := 0

@[simp, grind =] lemma zeroFlowDispatch_busOp {J R : Type*} (z : J → ℝ) :
    (zeroFlowDispatch (R := R) z).busOp = z := by rfl

@[simp, grind =] lemma zeroFlowDispatch_loadServed {J R : Type*} (z : J → ℝ) :
    (zeroFlowDispatch (R := R) z).loadServed = 0 := by rfl

@[simp, grind =] lemma zeroFlowDispatch_genPower {J R : Type*} (z : J → ℝ) :
    (zeroFlowDispatch (R := R) z).genPower = 0 := by rfl

@[simp, grind =] lemma zeroFlowDispatch_genCommit {J R : Type*} (z : J → ℝ) :
    (zeroFlowDispatch (R := R) z).genCommit = 0 := by rfl

@[simp, grind =] lemma zeroFlowDispatch_angle {J R : Type*} (z : J → ℝ) :
    (zeroFlowDispatch (R := R) z).angle = 0 := by rfl

@[simp, grind =] lemma zeroFlowDispatch_branchFlow {J R : Type*} (z : J → ℝ) :
    (zeroFlowDispatch (R := R) z).branchFlow = 0 := by rfl

/-- Total unsatisfied demand (load shed) `∑ j, (D_j - s_j)` of a dispatch `d`. -/
def totalLoadShed {I J R : Type*} [Fintype J] (G : SubstationGrid I J R)
    (d : PowerFlowDispatch J R) : ℝ :=
  ∑ j : J, (G.load j - d.loadServed j)

lemma totalLoadShed_def {I J R : Type*} [Fintype J] (G : SubstationGrid I J R)
    (d : PowerFlowDispatch J R) :
    totalLoadShed G d = ∑ j : J, (G.load j - d.loadServed j) := by rfl

@[simp, grind =] lemma totalLoadShed_zeroFlowDispatch {I J R : Type*} [Fintype J]
    (G : SubstationGrid I J R) (z : J → ℝ) :
    totalLoadShed G (zeroFlowDispatch z) = ∑ j : J, G.load j := by
  simp [totalLoadShed_def]

/-- Big-M linking constraints between substation hardening heights `x`, flood heights `Δ · k`,
and binary bus operational indicators `busOp`. -/
def IsBigMLinkingFeasible {I J R K : Type*} (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (mLink1 mLink2 : I → ℝ) (x : I → ℕ) (k : K) (busOp : J → ℝ) : Prop :=
  (∀ j : J, IsBinary (busOp j)) ∧
    (∀ j : J, G.substation j ∈ floodedSubstations Δ →
      (1 - busOp j) * mLink1 (G.substation j) ≥
        (Δ (G.substation j) k : ℝ) - (x (G.substation j) : ℝ)) ∧
    (∀ j : J, G.substation j ∈ floodedSubstations Δ →
      2 * busOp j * mLink2 (G.substation j) ≥
        1 - 2 * ((Δ (G.substation j) k : ℝ) - (x (G.substation j) : ℝ))) ∧
    (∀ j : J, G.substation j ∉ floodedSubstations Δ → busOp j = 1)

@[simp, grind =] lemma isBigMLinkingFeasible_iff {I J R K : Type*} {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} {mLink1 mLink2 : I → ℝ} {x : I → ℕ} {k : K} {busOp : J → ℝ} :
    IsBigMLinkingFeasible G Δ mLink1 mLink2 x k busOp ↔
      (∀ j : J, IsBinary (busOp j)) ∧
        (∀ j : J, G.substation j ∈ floodedSubstations Δ →
          (1 - busOp j) * mLink1 (G.substation j) ≥
            (Δ (G.substation j) k : ℝ) - (x (G.substation j) : ℝ)) ∧
        (∀ j : J, G.substation j ∈ floodedSubstations Δ →
          2 * busOp j * mLink2 (G.substation j) ≥
            1 - 2 * ((Δ (G.substation j) k : ℝ) - (x (G.substation j) : ℝ))) ∧
        (∀ j : J, G.substation j ∉ floodedSubstations Δ → busOp j = 1) := by exact Iff.rfl

/-- Shared second-stage DC power flow constraints. -/
def IsBaseDispatchFeasible {I J R : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (d : PowerFlowDispatch J R) : Prop :=
  (∀ j : J, IsBinary (d.busOp j)) ∧
    (∀ j : J, IsBinary (d.genCommit j)) ∧
    (∀ j : J, 0 ≤ d.loadServed j) ∧
    (∀ j : J, 0 ≤ d.genPower j) ∧
    (∀ j : J, d.genCommit j ≤ d.busOp j) ∧
    (∀ j : J, d.genCommit j * G.genMin j ≤ d.genPower j ∧
      d.genPower j ≤ d.genCommit j * G.genMax j) ∧
    (∀ r : R, -(d.busOp (G.fromBus r) * G.thermalLimit r) ≤ d.branchFlow r ∧
      d.branchFlow r ≤ d.busOp (G.fromBus r) * G.thermalLimit r) ∧
    (∀ r : R, -(d.busOp (G.toBus r) * G.thermalLimit r) ≤ d.branchFlow r ∧
      d.branchFlow r ≤ d.busOp (G.toBus r) * G.thermalLimit r) ∧
    (∀ j : J, (∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), d.branchFlow r) -
      (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), d.branchFlow r) =
        d.genPower j - d.loadServed j) ∧
    (∀ j : J, -Real.pi ≤ d.angle j ∧ d.angle j ≤ Real.pi) ∧
    d.angle G.slackBus = 0

lemma isBaseDispatchFeasible_iff {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {d : PowerFlowDispatch J R} :
    IsBaseDispatchFeasible G d ↔
      (∀ j : J, IsBinary (d.busOp j)) ∧
        (∀ j : J, IsBinary (d.genCommit j)) ∧
        (∀ j : J, 0 ≤ d.loadServed j) ∧
        (∀ j : J, 0 ≤ d.genPower j) ∧
        (∀ j : J, d.genCommit j ≤ d.busOp j) ∧
        (∀ j : J, d.genCommit j * G.genMin j ≤ d.genPower j ∧
          d.genPower j ≤ d.genCommit j * G.genMax j) ∧
        (∀ r : R, -(d.busOp (G.fromBus r) * G.thermalLimit r) ≤ d.branchFlow r ∧
          d.branchFlow r ≤ d.busOp (G.fromBus r) * G.thermalLimit r) ∧
        (∀ r : R, -(d.busOp (G.toBus r) * G.thermalLimit r) ≤ d.branchFlow r ∧
          d.branchFlow r ≤ d.busOp (G.toBus r) * G.thermalLimit r) ∧
        (∀ j : J, (∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), d.branchFlow r) -
          (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), d.branchFlow r) =
            d.genPower j - d.loadServed j) ∧
        (∀ j : J, -Real.pi ≤ d.angle j ∧ d.angle j ≤ Real.pi) ∧
        d.angle G.slackBus = 0 := by exact Iff.rfl

/-- Second-stage DC power flow constraints with supply-demand upper bound
and big-M phase-angle linearization. -/
def IsBigMDispatchFeasible {I J R : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (mAngle : R → ℝ) (d : PowerFlowDispatch J R) : Prop :=
  IsBaseDispatchFeasible G d ∧
    (∀ j : J, d.loadServed j ≤ d.busOp j * G.load j) ∧
    (∀ r : R, mAngle r * (d.busOp (G.fromBus r) + d.busOp (G.toBus r)) -
      2 * mAngle r + d.branchFlow r ≤
        G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r))) ∧
    (∀ r : R, G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) ≤
      -(mAngle r) * (d.busOp (G.fromBus r) + d.busOp (G.toBus r)) +
        2 * mAngle r + d.branchFlow r)

@[simp, grind =] lemma isBigMDispatchFeasible_iff {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {mAngle : R → ℝ} {d : PowerFlowDispatch J R} :
    IsBigMDispatchFeasible G mAngle d ↔
      IsBaseDispatchFeasible G d ∧
        (∀ j : J, d.loadServed j ≤ d.busOp j * G.load j) ∧
        (∀ r : R, mAngle r * (d.busOp (G.fromBus r) + d.busOp (G.toBus r)) -
          2 * mAngle r + d.branchFlow r ≤
            G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r))) ∧
        (∀ r : R, G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) ≤
          -(mAngle r) * (d.busOp (G.fromBus r) + d.busOp (G.toBus r)) +
            2 * mAngle r + d.branchFlow r) := by exact Iff.rfl

/-- Full big-M second-stage feasibility for hardening height vector `x` and scenario `k`. -/
def IsBigMRecourseFeasible {I J R K : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (mLink1 mLink2 : I → ℝ) (mAngle : R → ℝ)
    (x : I → ℕ) (k : K) (d : PowerFlowDispatch J R) : Prop :=
  IsBigMLinkingFeasible G Δ mLink1 mLink2 x k d.busOp ∧ IsBigMDispatchFeasible G mAngle d

@[simp, grind =] lemma isBigMRecourseFeasible_iff {I J R K : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ}
    {mLink1 mLink2 : I → ℝ} {mAngle : R → ℝ}
    {x : I → ℕ} {k : K} {d : PowerFlowDispatch J R} :
    IsBigMRecourseFeasible G Δ mLink1 mLink2 mAngle x k d ↔
      IsBigMLinkingFeasible G Δ mLink1 mLink2 x k d.busOp ∧
        IsBigMDispatchFeasible G mAngle d := by exact Iff.rfl

/-- Exact DC power flow feasibility without big-M relaxation: Ohm's law holds strictly on branches
whose two endpoints are operational. -/
def IsExactDispatchFeasible {I J R : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (d : PowerFlowDispatch J R) : Prop :=
  IsBaseDispatchFeasible G d ∧
    (∀ j : J, d.loadServed j ≤ d.busOp j * G.load j) ∧
    (∀ r : R, d.busOp (G.fromBus r) = 1 → d.busOp (G.toBus r) = 1 →
      G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) = d.branchFlow r)

@[simp, grind =] lemma isExactDispatchFeasible_iff {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {d : PowerFlowDispatch J R} :
    IsExactDispatchFeasible G d ↔
      IsBaseDispatchFeasible G d ∧
        (∀ j : J, d.loadServed j ≤ d.busOp j * G.load j) ∧
        (∀ r : R, d.busOp (G.fromBus r) = 1 → d.busOp (G.toBus r) = 1 →
          G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) = d.branchFlow r) := by
  exact Iff.rfl

/-- Exact threshold bus operational indicator `1_{δ_{θ(j)} ≤ x_{θ(j)}}` for any real flood
height profile `δ : I → ℝ`. -/
noncomputable def exactBusOp {I J R : Type*} (G : SubstationGrid I J R) (δ : I → ℝ)
    (x : I → ℕ) (j : J) : ℝ :=
  @ite ℝ (δ (G.substation j) ≤ (x (G.substation j) : ℝ)) (Classical.propDecidable _) 1 0

lemma exactBusOp_def {I J R : Type*} (G : SubstationGrid I J R) (δ : I → ℝ)
    (x : I → ℕ) (j : J) :
    exactBusOp G δ x j =
      @ite ℝ (δ (G.substation j) ≤ (x (G.substation j) : ℝ)) (Classical.propDecidable _) 1 0 :=
  by rfl

lemma exactBusOp_eq_one_of_le {I J R : Type*} {G : SubstationGrid I J R} {δ : I → ℝ}
    {x : I → ℕ} {j : J} (h : δ (G.substation j) ≤ (x (G.substation j) : ℝ)) :
    exactBusOp G δ x j = 1 := by
  classical
  simp [exactBusOp_def, h]

lemma exactBusOp_eq_zero_of_lt {I J R : Type*} {G : SubstationGrid I J R} {δ : I → ℝ}
    {x : I → ℕ} {j : J} (h : (x (G.substation j) : ℝ) < δ (G.substation j)) :
    exactBusOp G δ x j = 0 := by
  classical
  simp [exactBusOp_def, not_le.mpr h]

lemma exactBusOp_isBinary {I J R : Type*} (G : SubstationGrid I J R) (δ : I → ℝ)
    (x : I → ℕ) (j : J) : IsBinary (exactBusOp G δ x j) := by
  classical
  by_cases h : δ (G.substation j) ≤ (x (G.substation j) : ℝ)
  · exact Or.inr (exactBusOp_eq_one_of_le h)
  · exact Or.inl (exactBusOp_eq_zero_of_lt (not_le.mp h))

/-- Exact indicator-based second-stage feasibility for hardening height `x` and real flood profile
`δ : I → ℝ` (well-posed for both integer scenarios and fractional mean scenarios). -/
def IsIndicatorRecourseFeasible {I J R : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (x : I → ℕ) (δ : I → ℝ) (d : PowerFlowDispatch J R) : Prop :=
  (∀ j : J, d.busOp j = exactBusOp G δ x j) ∧ IsExactDispatchFeasible G d

@[simp, grind =] lemma isIndicatorRecourseFeasible_iff {I J R : Type*} [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} {x : I → ℕ} {δ : I → ℝ}
    {d : PowerFlowDispatch J R} :
    IsIndicatorRecourseFeasible G x δ d ↔
      (∀ j : J, d.busOp j = exactBusOp G δ x j) ∧ IsExactDispatchFeasible G d := by exact Iff.rfl

/-- Big-M second-stage recourse value `L_M(x, k)`. -/
noncomputable def recourseBigMVal {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (mLink1 mLink2 : I → ℝ) (mAngle : R → ℝ) (x : I → ℕ) (k : K) : ℝ :=
  sInf (totalLoadShed G '' {d | IsBigMRecourseFeasible G Δ mLink1 mLink2 mAngle x k d})

lemma recourseBigMVal_def {I J R K : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ)
    (mLink1 mLink2 : I → ℝ) (mAngle : R → ℝ) (x : I → ℕ) (k : K) :
    recourseBigMVal G Δ mLink1 mLink2 mAngle x k =
      sInf (totalLoadShed G '' {d | IsBigMRecourseFeasible G Δ mLink1 mLink2 mAngle x k d}) :=
  by rfl

/-- Exact indicator-based second-stage recourse value `L(x, \delta)` for a real flood profile
`\delta : I → ℝ`. -/
noncomputable def recourseIndicatorVal {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (x : I → ℕ) (δ : I → ℝ) : ℝ :=
  sInf (totalLoadShed G '' {d | IsIndicatorRecourseFeasible G x δ d})

lemma recourseIndicatorVal_def {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (x : I → ℕ) (δ : I → ℝ) :
    recourseIndicatorVal G x δ =
      sInf (totalLoadShed G '' {d | IsIndicatorRecourseFeasible G x δ d}) := by rfl

@[simp] lemma totalLoadShed_tightenGrid {I J R K : Type*} [Fintype J] [Fintype K]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (d : PowerFlowDispatch J R) :
    totalLoadShed (tightenGrid G Δ) d = totalLoadShed G d := by rfl

@[simp] lemma exactBusOp_tightenGrid {I J R K : Type*} [Fintype K]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (δ : I → ℝ) (x : I → ℕ) :
    exactBusOp (tightenGrid G Δ) δ x = exactBusOp G δ x := by rfl

lemma isIndicatorRecourseFeasible_tightenGrid_iff {I J R K : Type*}
    [Fintype R] [Fintype K] [DecidableEq J]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {x : I → ℕ} {δ : I → ℝ}
    {d : PowerFlowDispatch J R} :
    IsIndicatorRecourseFeasible (tightenGrid G Δ) x δ d ↔
      IsIndicatorRecourseFeasible G x δ d := by
  simp only [isIndicatorRecourseFeasible_iff, exactBusOp_tightenGrid]
  simp [isExactDispatchFeasible_iff, isBaseDispatchFeasible_iff, tightenGrid]

end SecondStage

section NetworkMatrixBridges

/-- The nodal net branch outflow `(∑_{λ(r)=j} e_r) - (∑_{μ(r)=j} e_r)` equals
`-(directedIncidenceMatrix fromBus toBus *ᵥ e) j`. -/
theorem netOutflow_eq_neg_directedIncidenceMatrix_mulVec {I J R : Type*}
    [Fintype R] [DecidableEq J] (G : SubstationGrid I J R) (e : R → ℝ) (j : J) :
    (∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), e r) -
      (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), e r) =
        -(directedIncidenceMatrix G.fromBus G.toBus *ᵥ e) j := by
  simp only [Matrix.mulVec, dotProduct, directedIncidenceMatrix_apply G.fromBus G.toBus,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_filter, neg_sub]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by simp [eq_comm]

/-- Global power conservation: under flow balance, total power generated equals total load
satisfied across all buses. -/
theorem sum_genPower_eq_sum_loadServed {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) {d : PowerFlowDispatch J R}
    (hBal : ∀ j : J,
      (∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), d.branchFlow r) -
        (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), d.branchFlow r) =
          d.genPower j - d.loadServed j) :
    ∑ j : J, d.genPower j = ∑ j : J, d.loadServed j := by
  have hSumZero : ∑ j : J,
      ((∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), d.branchFlow r) -
        (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), d.branchFlow r)) = 0 := by
    simp_rw [netOutflow_eq_neg_directedIncidenceMatrix_mulVec, Finset.sum_neg_distrib,
      sum_directedIncidenceMatrix_mulVec, neg_zero]
  have hDiff : ∑ j : J, (d.genPower j - d.loadServed j) = 0 := by
    simpa [hBal] using hSumZero
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hDiff
  exact hDiff

/-- On any branch whose endpoints are both operational, exact DC power flow matches
`ElectricalNetwork.lineSusceptanceMatrix`. -/
theorem branchFlow_eq_lineSusceptanceMatrix_mulVec {I J R : Type*}
    [Fintype J] [Fintype R] [DecidableEq J] [DecidableEq R]
    (G : SubstationGrid I J R) {d : PowerFlowDispatch J R}
    (hExact : IsExactDispatchFeasible G d) {r : R}
    (hFrom : d.busOp (G.fromBus r) = 1) (hTo : d.busOp (G.toBus r) = 1) :
    d.branchFlow r =
      (lineSusceptanceMatrix G.fromBus G.toBus G.susceptance *ᵥ d.angle) r := by
  rw [lineSusceptanceMatrix_mulVec_apply G.fromBus G.toBus G.susceptance d.angle r]
  exact ((isExactDispatchFeasible_iff.mp hExact).2.2 r hFrom hTo).symm

end NetworkMatrixBridges

end Papers.arxiv_2302_10408
