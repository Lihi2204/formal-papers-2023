module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Filippi, Gianfranco Guastaroba,
   Lorenzo Peirano, and M. Grazia Speranza, "Incorporating time-dependent demand patterns in the
   optimal location of capacitated charging stations", arXiv:2301.05077 (v1),
   https://arxiv.org/abs/2301.05077v1. Original paper copyright (c) 2023 Carlo Filippi,
   Gianfranco Guastaroba, Lorenzo Peirano, and M. Grazia Speranza, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2301_05077.TimeAggregation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Urban Structure Models and Testbed Parameterization

This module formalizes the Burgess concentric-ring (`COR`) and Hoyt sector (`SEC`) three-zone
Euclidean partitions of the radius-`3000` urban disk on `EuclideanSpace ℝ (Fin 2)`, normalized
nearest-integer rounded hourly demand generation, the `24`-hour quick/fast charger testbed network
parameterization, and concrete `3`-zone, `2`-charger-class, `24`-period Euclidean non-vacuity
witnesses simultaneously instantiating `IsMPFeasible` and `IsSPFeasible`.

## Main declarations

- `Papers.arxiv_2301_05077.UrbanZone`, `Papers.arxiv_2301_05077.urbanDisk`,
  `Papers.arxiv_2301_05077.corZone`: Urban zones, radius-`3000` study disk, and `COR` partition.
- `Papers.arxiv_2301_05077.planarAngle`, `Papers.arxiv_2301_05077.secAngleInterval`,
  `Papers.arxiv_2301_05077.secZone`: Principal planar angle in `(-π, π]`, equal-width `2π / 3`
  sector intervals, and `SEC` partition.
- `Papers.arxiv_2301_05077.StandardDemandLevel`,
  `Papers.arxiv_2301_05077.normalizedRoundedDemand`: Standard demand levels (`Fin 4`) and
  normalized rounded hourly demand with daily bound `|(∑_t d_i^t) - 10| ≤ T / 2`.
- `Papers.arxiv_2301_05077.ChargerClass`, `Papers.arxiv_2301_05077.testbedHorizon`,
  `Papers.arxiv_2301_05077.testbedRechargeDuration`,
  `Papers.arxiv_2301_05077.testbedMinZoneShare`, `Papers.arxiv_2301_05077.corTestbedNetwork`,
  `Papers.arxiv_2301_05077.secTestbedNetwork`: Quick/fast charger classes, `24`-hour horizon,
  zone charger-share table, and Euclidean testbed networks.
- `Papers.arxiv_2301_05077.exists_corTestbed_mpFeasible_and_spFeasible`,
  `Papers.arxiv_2301_05077.exists_secTestbed_mpFeasible_and_spFeasible`: Intended-domain `3`-zone,
  `2`-charger-class, `24`-period Euclidean non-vacuity witnesses for `COR` and `SEC`.

## Source correspondence

- Testing environment and spatial-temporal demand generation: `\label{sec:Testing}`,
  `\label{fig:profiles}`
  (Section 5.1–5.1.1, lines 577–685) of `arXiv:2301.05077v1`.
- Testbed network, charger, duration, and zone-share parameters: `\label{sec:RemainingParam}`
  (Section 5.1.2, lines 687–733) of `arXiv:2301.05077v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

/-! ### Urban Land-Use Zones and Euclidean Study Disk -/

/-- Urban land-use zone categories in the city structure models: commercial (`C`), residential
(`R`), and industrial (`I`). -/
inductive UrbanZone : Type | commercial | residential | industrial deriving DecidableEq, Repr

/-- Explicit finite enumeration of the three urban land-use zones. -/
instance instFintypeUrbanZone : Fintype UrbanZone where
  elems := {.commercial, .residential, .industrial}
  complete ℓ := by cases ℓ <;> simp

@[simp] theorem card_urbanZone : Fintype.card UrbanZone = 3 := by decide

/-- Closed Euclidean disk of radius `3000` centered at the origin representing the total urban area
over which demand nodes and potential charging stations are located. -/
noncomputable def urbanDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3000

theorem urbanDisk_def : urbanDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3000 := by rfl

@[simp, grind =]
theorem mem_urbanDisk_iff (p : EuclideanSpace ℝ (Fin 2)) : p ∈ urbanDisk ↔ ‖p‖ ≤ 3000 := by
  simp [urbanDisk, Metric.mem_closedBall]

/-! ### Concentric Ring (`COR`) Euclidean Zone Partition -/

/-- Concentric-ring (`COR`) urban zone classification on the Euclidean plane: central commercial
circle (`‖p‖ ≤ 1000`), middle residential ring (`1000 < ‖p‖ ≤ 2000`), and outer industrial region
(`2000 < ‖p‖`). -/
noncomputable def corZone (p : EuclideanSpace ℝ (Fin 2)) : UrbanZone :=
  if ‖p‖ ≤ 1000 then .commercial else if ‖p‖ ≤ 2000 then .residential else .industrial

theorem corZone_def (p : EuclideanSpace ℝ (Fin 2)) :
    corZone p = if ‖p‖ ≤ 1000 then .commercial
      else if ‖p‖ ≤ 2000 then .residential else .industrial := by rfl

@[simp, grind =]
theorem corZone_eq_commercial_iff (p : EuclideanSpace ℝ (Fin 2)) :
    corZone p = .commercial ↔ ‖p‖ ≤ 1000 := by rw [corZone_def]; split_ifs with h₁ h₂ <;> simp [h₁]

@[simp, grind =]
theorem corZone_eq_residential_iff (p : EuclideanSpace ℝ (Fin 2)) :
    corZone p = .residential ↔ 1000 < ‖p‖ ∧ ‖p‖ ≤ 2000 := by
  rw [corZone_def]; split_ifs with h₁ h₂
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.1 (not_lt.mpr h₁)⟩
  · exact ⟨fun _ ↦ ⟨lt_of_not_ge h₁, h₂⟩, fun _ ↦ rfl⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.2 h₂⟩

@[simp, grind =]
theorem corZone_eq_industrial_iff (p : EuclideanSpace ℝ (Fin 2)) :
    corZone p = .industrial ↔ 2000 < ‖p‖ := by
  rw [corZone_def]; split_ifs with h₁ h₂
  · exact ⟨by rintro ⟨⟩, fun h ↦ by linarith⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h₂ (not_le.mpr h)⟩
  · exact ⟨fun _ ↦ lt_of_not_ge h₂, fun _ ↦ rfl⟩

/-- Inside `urbanDisk`, the `COR` commercial zone is the central closed ball of radius `1000`. -/
theorem corZone_commercial_urbanDisk :
    {p ∈ urbanDisk | corZone p = .commercial} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1000 := by
  ext p; simp only [Set.mem_ofPred_eq, mem_urbanDisk_iff, corZone_eq_commercial_iff,
    Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans h (by norm_num), h⟩⟩

/-- Inside `urbanDisk`, the `COR` residential zone is the middle annulus with inner radius `1000`
and outer radius `2000`. -/
theorem corZone_residential_urbanDisk :
    {p ∈ urbanDisk | corZone p = .residential} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2000 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1000 := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_urbanDisk_iff, corZone_eq_residential_iff,
    Metric.mem_closedBall, dist_zero_right, not_le]
  exact ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₂, h₁⟩ ↦ ⟨le_trans h₂ (by norm_num), h₁, h₂⟩⟩

/-- Inside `urbanDisk`, the `COR` industrial zone is the outer annulus with inner radius `2000` and
outer radius `3000`. -/
theorem corZone_industrial_urbanDisk :
    {p ∈ urbanDisk | corZone p = .industrial} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3000 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2000 := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_urbanDisk_iff, corZone_eq_industrial_iff,
    Metric.mem_closedBall, dist_zero_right, not_le]

/-- The three `COR` urban zone subsets inside `urbanDisk` are pairwise disjoint. -/
theorem pairwiseDisjoint_corZone_urbanDisk :
    (Set.univ : Set UrbanZone).PairwiseDisjoint (fun ℓ ↦ {p ∈ urbanDisk | corZone p = ℓ}) := by
  intro ℓ₁ _ ℓ₂ _ hne
  change Disjoint {p ∈ urbanDisk | corZone p = ℓ₁} {p ∈ urbanDisk | corZone p = ℓ₂}
  exact Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (hp₁.2.symm.trans hp₂.2)

/-- The three `COR` urban zone subsets cover `urbanDisk`. -/
theorem iUnion_corZone_urbanDisk :
    (⋃ ℓ : UrbanZone, {p ∈ urbanDisk | corZone p = ℓ}) = urbanDisk := by
  ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨corZone p, hp, rfl⟩⟩

/-- Every `COR` urban zone is nonempty within `urbanDisk`. -/
theorem nonempty_corZone_urbanDisk (ℓ : UrbanZone) :
    {p ∈ urbanDisk | corZone p = ℓ}.Nonempty := by
  cases ℓ
  · exact ⟨0, by simp [mem_urbanDisk_iff]⟩
  · exact ⟨EuclideanSpace.single 0 1500,
      by simp [mem_urbanDisk_iff, corZone_eq_residential_iff]; norm_num⟩
  · exact ⟨EuclideanSpace.single 0 2500,
      by simp [mem_urbanDisk_iff, corZone_eq_industrial_iff]; norm_num⟩

/-! ### Sector (`SEC`) Euclidean Zone Partition -/

/-- Principal planar polar angle `Complex.arg ⟨p 0, p 1⟩ ∈ (-π, π]` of a point in
`EuclideanSpace ℝ (Fin 2)` (taking value `0` at the origin). -/
noncomputable def planarAngle (p : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg ⟨p 0, p 1⟩

theorem planarAngle_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarAngle p = Complex.arg ⟨p 0, p 1⟩ := by rfl

/-- Every planar point has principal polar angle in `(-π, π]`. -/
theorem planarAngle_mem_Ioc (p : EuclideanSpace ℝ (Fin 2)) :
    planarAngle p ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc ⟨p 0, p 1⟩

/-- Lower endpoint of the angular sector associated with each `UrbanZone` in `(-π, π]`. -/
noncomputable def secAngleLower : UrbanZone → ℝ
  | .commercial => -Real.pi | .residential => -Real.pi / 3 | .industrial => Real.pi / 3

/-- Upper endpoint of the angular sector associated with each `UrbanZone` in `(-π, π]`. -/
noncomputable def secAngleUpper : UrbanZone → ℝ
  | .commercial => -Real.pi / 3 | .residential => Real.pi / 3 | .industrial => Real.pi

/-- Half-open angular interval `(secAngleLower ℓ, secAngleUpper ℓ]` defining urban sector `ℓ`. -/
noncomputable def secAngleInterval (ℓ : UrbanZone) : Set ℝ :=
  Set.Ioc (secAngleLower ℓ) (secAngleUpper ℓ)

theorem secAngleInterval_def (ℓ : UrbanZone) :
    secAngleInterval ℓ = Set.Ioc (secAngleLower ℓ) (secAngleUpper ℓ) := by rfl

@[simp] theorem secAngleInterval_commercial :
    secAngleInterval .commercial = Set.Ioc (-Real.pi) (-Real.pi / 3) := by rfl
@[simp] theorem secAngleInterval_residential :
    secAngleInterval .residential = Set.Ioc (-Real.pi / 3) (Real.pi / 3) := by rfl
@[simp] theorem secAngleInterval_industrial :
    secAngleInterval .industrial = Set.Ioc (Real.pi / 3) Real.pi := by rfl

/-- Each of the three `SEC` angular intervals has identical angular width `2π / 3`. -/
theorem secAngleUpper_sub_secAngleLower (ℓ : UrbanZone) :
    secAngleUpper ℓ - secAngleLower ℓ = 2 * Real.pi / 3 := by
  cases ℓ <;> simp [secAngleLower, secAngleUpper] <;> ring

/-- The three `SEC` angular intervals in `(-π, π]` are pairwise disjoint. -/
theorem pairwiseDisjoint_secAngleInterval :
    (Set.univ : Set UrbanZone).PairwiseDisjoint secAngleInterval := by
  intro ℓ₁ _ ℓ₂ _ hne; change Disjoint (secAngleInterval ℓ₁) (secAngleInterval ℓ₂)
  rw [Set.disjoint_left]; intro θ hθ₁ hθ₂
  cases ℓ₁ <;> cases ℓ₂ <;> first
    | exact hne rfl
    | (simp only [secAngleInterval_commercial, secAngleInterval_residential,
         secAngleInterval_industrial, Set.mem_Ioc] at hθ₁ hθ₂; linarith [Real.pi_pos])

/-- The three `SEC` angular intervals partition the principal angle range `(-π, π]`. -/
theorem iUnion_secAngleInterval :
    (⋃ ℓ : UrbanZone, secAngleInterval ℓ) = Set.Ioc (-Real.pi) Real.pi := by
  ext θ; simp only [Set.mem_iUnion, Set.mem_Ioc]
  refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · cases ℓ <;> simp only [secAngleInterval_commercial, secAngleInterval_residential,
      secAngleInterval_industrial, Set.mem_Ioc] at hℓ <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · by_cases h₁ : θ ≤ -Real.pi / 3
    · exact ⟨.commercial, hlo, h₁⟩
    · by_cases h₂ : θ ≤ Real.pi / 3
      · exact ⟨.residential, lt_of_not_ge h₁, h₂⟩
      · exact ⟨.industrial, lt_of_not_ge h₂, hhi⟩

/-- Sector (`SEC`) urban zone classification on `EuclideanSpace ℝ (Fin 2)` dividing `(-π, π]` into
three angular slices of width `2π / 3`. -/
noncomputable def secZone (p : EuclideanSpace ℝ (Fin 2)) : UrbanZone :=
  if planarAngle p ≤ -Real.pi / 3 then .commercial
  else if planarAngle p ≤ Real.pi / 3 then .residential else .industrial

theorem secZone_def (p : EuclideanSpace ℝ (Fin 2)) :
    secZone p = if planarAngle p ≤ -Real.pi / 3 then .commercial
      else if planarAngle p ≤ Real.pi / 3 then .residential else .industrial := by rfl

@[simp, grind =]
theorem secZone_eq_commercial_iff (p : EuclideanSpace ℝ (Fin 2)) :
    secZone p = .commercial ↔ planarAngle p ≤ -Real.pi / 3 := by
  rw [secZone_def]; split_ifs with h₁ h₂ <;> simp [h₁]

@[simp, grind =]
theorem secZone_eq_residential_iff (p : EuclideanSpace ℝ (Fin 2)) :
    secZone p = .residential ↔ -Real.pi / 3 < planarAngle p ∧ planarAngle p ≤ Real.pi / 3 := by
  rw [secZone_def]; split_ifs with h₁ h₂
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.1 (not_lt.mpr h₁)⟩
  · exact ⟨fun _ ↦ ⟨lt_of_not_ge h₁, h₂⟩, fun _ ↦ rfl⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.2 h₂⟩

@[simp, grind =]
theorem secZone_eq_industrial_iff (p : EuclideanSpace ℝ (Fin 2)) :
    secZone p = .industrial ↔ Real.pi / 3 < planarAngle p := by
  rw [secZone_def]; split_ifs with h₁ h₂
  · exact ⟨by rintro ⟨⟩, fun h ↦ by linarith [Real.pi_pos]⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h₂ (not_le.mpr h)⟩
  · exact ⟨fun _ ↦ lt_of_not_ge h₂, fun _ ↦ rfl⟩

/-- A point belongs to `SEC` zone `ℓ` if and only if its principal polar angle lies in
`secAngleInterval ℓ`. -/
theorem secZone_eq_iff_mem_secAngleInterval (p : EuclideanSpace ℝ (Fin 2)) (ℓ : UrbanZone) :
    secZone p = ℓ ↔ planarAngle p ∈ secAngleInterval ℓ := by
  have hmem := planarAngle_mem_Ioc p
  cases ℓ <;> simp [secZone_eq_commercial_iff, secZone_eq_residential_iff,
    secZone_eq_industrial_iff, hmem.1, hmem.2]

/-- The three `SEC` urban zone subsets inside `urbanDisk` are pairwise disjoint. -/
theorem pairwiseDisjoint_secZone_urbanDisk :
    (Set.univ : Set UrbanZone).PairwiseDisjoint (fun ℓ ↦ {p ∈ urbanDisk | secZone p = ℓ}) := by
  intro ℓ₁ _ ℓ₂ _ hne
  change Disjoint {p ∈ urbanDisk | secZone p = ℓ₁} {p ∈ urbanDisk | secZone p = ℓ₂}
  exact Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (hp₁.2.symm.trans hp₂.2)

/-- The three `SEC` urban zone subsets cover `urbanDisk`. -/
theorem iUnion_secZone_urbanDisk :
    (⋃ ℓ : UrbanZone, {p ∈ urbanDisk | secZone p = ℓ}) = urbanDisk := by
  ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨secZone p, hp, rfl⟩⟩

private theorem planarAngle_single_zero_pos {r : ℝ} (hr : 0 < r) :
    planarAngle (EuclideanSpace.single 0 r) = 0 := by
  rw [planarAngle_def, show (⟨(EuclideanSpace.single (0 : Fin 2) r) 0,
    (EuclideanSpace.single (0 : Fin 2) r) 1⟩ : ℂ) = (r : ℂ) by
    apply Complex.ext <;> simp [EuclideanSpace.single]]
  exact Complex.arg_ofReal_of_nonneg hr.le

private theorem planarAngle_single_one_pos {r : ℝ} (hr : 0 < r) :
    planarAngle (EuclideanSpace.single 1 r) = Real.pi / 2 := by
  rw [planarAngle_def, show (⟨(EuclideanSpace.single (1 : Fin 2) r) 0,
    (EuclideanSpace.single (1 : Fin 2) r) 1⟩ : ℂ) = (r : ℂ) * Complex.I by
    apply Complex.ext <;> simp [EuclideanSpace.single],
    Complex.arg_real_mul Complex.I hr, Complex.arg_I]

private theorem planarAngle_single_one_neg {r : ℝ} (hr : 0 < r) :
    planarAngle (EuclideanSpace.single 1 (-r)) = -(Real.pi / 2) := by
  rw [planarAngle_def, show (⟨(EuclideanSpace.single (1 : Fin 2) (-r)) 0,
    (EuclideanSpace.single (1 : Fin 2) (-r)) 1⟩ : ℂ) = (r : ℂ) * (-Complex.I) by
    apply Complex.ext <;> simp [EuclideanSpace.single],
    Complex.arg_real_mul (-Complex.I) hr, Complex.arg_neg_I]

private theorem surjective_secZone_ray {r : ℝ} (hr : 0 < r) :
    Function.Surjective (fun j : Fin 3 ↦ secZone (![EuclideanSpace.single 1 (-r),
      EuclideanSpace.single 0 r, EuclideanSpace.single 1 r] j)) := by
  rintro (_ | _ | _)
  · refine ⟨0, ?_⟩; simp only [Matrix.cons_val_zero, secZone_eq_commercial_iff,
      planarAngle_single_one_neg hr]; linarith [Real.pi_pos]
  · refine ⟨1, ?_⟩; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
      secZone_eq_residential_iff, planarAngle_single_zero_pos hr]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · refine ⟨2, ?_⟩; change secZone (EuclideanSpace.single 1 r) = .industrial
    rw [secZone_eq_industrial_iff, planarAngle_single_one_pos hr]; linarith [Real.pi_pos]

/-- Every `SEC` urban zone is nonempty within `urbanDisk`. -/
theorem nonempty_secZone_urbanDisk (ℓ : UrbanZone) :
    {p ∈ urbanDisk | secZone p = ℓ}.Nonempty := by
  obtain ⟨j, hj⟩ := surjective_secZone_ray (by norm_num : (0 : ℝ) < 1000) ℓ
  refine ⟨![EuclideanSpace.single 1 (-1000), EuclideanSpace.single 0 1000,
    EuclideanSpace.single 1 1000] j, ?_, hj⟩
  fin_cases j <;> simp [mem_urbanDisk_iff] <;> norm_num

/-! ### Standard Demand Levels and Normalized Rounded Hourly Demand -/

/-- Four standard hourly demand levels `{0, 1, 2, 3}` (null, low, medium, high) used as basic zone
profile Poisson means. -/
abbrev StandardDemandLevel : Type := Fin 4

/-- Normalized nearest-integer rounded hourly demand `d_i^t = round ((d̃_i^t / ∑_s d̃_i^s) * 10)`,
returning `0` when the daily raw sum at node `i` vanishes. -/
noncomputable def normalizedRoundedDemand {I : Type*} {T : ℕ}
    (dTilde : Fin T → I → ℝ) (t : Fin T) (i : I) : ℤ :=
  if ∑ s : Fin T, dTilde s i = 0 then 0 else round ((dTilde t i / ∑ s : Fin T, dTilde s i) * 10)

theorem normalizedRoundedDemand_def {I : Type*} {T : ℕ}
    (dTilde : Fin T → I → ℝ) (t : Fin T) (i : I) :
    normalizedRoundedDemand dTilde t i = if ∑ s : Fin T, dTilde s i = 0 then 0
      else round ((dTilde t i / ∑ s : Fin T, dTilde s i) * 10) := by rfl

@[simp] theorem normalizedRoundedDemand_of_sum_eq_zero {I : Type*} {T : ℕ}
    {dTilde : Fin T → I → ℝ} (t : Fin T) {i : I} (hzero : ∑ s : Fin T, dTilde s i = 0) :
    normalizedRoundedDemand dTilde t i = 0 := by simp [normalizedRoundedDemand, hzero]

theorem normalizedRoundedDemand_of_sum_ne_zero {I : Type*} {T : ℕ}
    {dTilde : Fin T → I → ℝ} (t : Fin T) {i : I} (hne : ∑ s : Fin T, dTilde s i ≠ 0) :
    normalizedRoundedDemand dTilde t i = round ((dTilde t i / ∑ s : Fin T, dTilde s i) * 10) := by
  simp [normalizedRoundedDemand, hne]

/-- Normalized rounded hourly demand is nonnegative whenever raw realizations at node `i` are
nonnegative. -/
theorem normalizedRoundedDemand_nonneg {I : Type*} {T : ℕ}
    {dTilde : Fin T → I → ℝ} (t : Fin T) {i : I} (hd : ∀ s, 0 ≤ dTilde s i) :
    0 ≤ normalizedRoundedDemand dTilde t i := by
  rw [normalizedRoundedDemand_def]; split_ifs with h0
  · exact le_rfl
  · have hdiv : 0 ≤ dTilde t i / ∑ s : Fin T, dTilde s i :=
      div_nonneg (hd t) (Finset.sum_nonneg fun s _ ↦ hd s)
    rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)

/-- Normalized rounded hourly demand never exceeds `10` when raw realizations at node `i` are
nonnegative. -/
theorem normalizedRoundedDemand_le_ten {I : Type*} {T : ℕ}
    {dTilde : Fin T → I → ℝ} (t : Fin T) {i : I} (hd : ∀ s, 0 ≤ dTilde s i) :
    normalizedRoundedDemand dTilde t i ≤ 10 := by
  rw [normalizedRoundedDemand_def]; split_ifs with h0
  · norm_num
  · have hsum_pos : 0 < ∑ s : Fin T, dTilde s i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ hd s) (Ne.symm h0)
    have hdiv_le : dTilde t i / ∑ s : Fin T, dTilde s i ≤ 1 :=
      (div_le_one hsum_pos).mpr (Finset.single_le_sum (fun s _ ↦ hd s) (Finset.mem_univ t))
    rw [round_eq]
    exact le_trans (Int.floor_mono (show (dTilde t i / ∑ s, dTilde s i) * 10 + 1 / 2 ≤
      (10 : ℝ) + 1 / 2 by linarith)) (by norm_num)

/-- Whenever a demand node has positive daily raw demand sum, the sum of its normalized rounded
hourly demands over the `T`-period horizon stays within `T / 2` of `10`. -/
theorem abs_sum_normalizedRoundedDemand_sub_ten_le {I : Type*} {T : ℕ}
    {dTilde : Fin T → I → ℝ} {i : I} (hpos : 0 < ∑ s : Fin T, dTilde s i) :
    |(∑ t : Fin T, (normalizedRoundedDemand dTilde t i : ℝ)) - 10| ≤ (T : ℝ) / 2 := by
  set S : ℝ := ∑ s : Fin T, dTilde s i; have hS_ne : S ≠ 0 := ne_of_gt hpos
  let u : Fin T → ℝ := fun t ↦ (dTilde t i / S) * 10
  have hsum_u : ∑ t : Fin T, u t = 10 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hS_ne, one_mul]
  rw [show (∑ t : Fin T, (normalizedRoundedDemand dTilde t i : ℝ)) - 10 =
      ∑ t : Fin T, ((round (u t) : ℝ) - u t) by
    rw [← hsum_u, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [normalizedRoundedDemand_of_sum_ne_zero t hS_ne]]
  calc
    |∑ t : Fin T, ((round (u t) : ℝ) - u t)|
        ≤ ∑ t : Fin T, |(round (u t) : ℝ) - u t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin T, |u t - (round (u t) : ℝ)| := Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    _ ≤ ∑ _t : Fin T, (1 / 2 : ℝ) := Finset.sum_le_sum fun t _ ↦ abs_sub_round (u t)
    _ = (T : ℝ) / 2 := by simp [div_eq_mul_inv]

/-- Expressed in terms of `aggNodeDemand`, the aggregated daily demand of normalized rounded hourly
realizations at node `i` deviates from `10` by at most `T / 2`. -/
theorem abs_aggNodeDemand_normalizedRoundedDemand_sub_ten_le {I : Type*} {T : ℕ}
    {dTilde : Fin T → I → ℝ} {i : I} (hpos : 0 < ∑ s : Fin T, dTilde s i) :
    |aggNodeDemand (fun t j ↦ (normalizedRoundedDemand dTilde t j : ℝ)) i - 10| ≤
      (T : ℝ) / 2 := by
  rw [aggNodeDemand_def]; exact abs_sum_normalizedRoundedDemand_sub_ten_le hpos

/-! ### Testbed Charger Classes, Recharge Durations, and Euclidean Networks -/

/-- Charger technology classes in the urban testbed: quick chargers (`4`-hour full recharge) and
fast chargers (`1`-hour full recharge). -/
inductive ChargerClass : Type | quick | fast deriving DecidableEq, Repr

/-- Explicit finite enumeration of the two testbed charger classes. -/
instance instFintypeChargerClass : Fintype ChargerClass where
  elems := {.quick, .fast}
  complete k := by cases k <;> simp

@[simp] theorem card_chargerClass : Fintype.card ChargerClass = 2 := by decide

/-- Daily planning horizon of `24` hourly periods in the urban testbed. -/
def testbedHorizon : ℕ := 24

theorem testbedHorizon_def : testbedHorizon = 24 := by rfl
theorem testbedHorizon_pos : 0 < testbedHorizon := by decide

/-- Full recharge duration (in hours) for each testbed charger class: `4` hours for quick chargers
and `1` hour for fast chargers. -/
def testbedRechargeDuration : ChargerClass → ℕ | .quick => 4 | .fast => 1

@[simp, grind =]
theorem testbedRechargeDuration_quick : testbedRechargeDuration .quick = 4 := by rfl
@[simp, grind =]
theorem testbedRechargeDuration_fast : testbedRechargeDuration .fast = 1 := by rfl

/-- Every testbed charger class has strictly positive recharge duration. -/
theorem testbedRechargeDuration_pos (k : ChargerClass) : 0 < testbedRechargeDuration k := by
  cases k <;> decide

/-- Every testbed charger recharge duration divides the `24`-hour daily planning horizon. -/
theorem testbedRechargeDuration_dvd (k : ChargerClass) :
    testbedRechargeDuration k ∣ testbedHorizon := by cases k <;> decide

/-- Single-period daily throughput of a quick charger in the `24`-hour testbed is `6` EVs. -/
@[simp] theorem spThroughput_testbed_quick :
    spThroughput testbedHorizon testbedRechargeDuration .quick = 6 := by
  rw [spThroughput_def, testbedHorizon_def, testbedRechargeDuration_quick]; norm_num

/-- Single-period daily throughput of a fast charger in the `24`-hour testbed is `24` EVs. -/
@[simp] theorem spThroughput_testbed_fast :
    spThroughput testbedHorizon testbedRechargeDuration .fast = 24 := by
  rw [spThroughput_def, testbedHorizon_def, testbedRechargeDuration_fast]; norm_num

/-- Minimum required zone charger-class shares `ρ_{ℓk}` in the urban testbed: `(0.20, 0.40)` in the
commercial zone, `(0.50, 0.20)` in the residential zone, and `(0.25, 0.25)` in the industrial
zone. -/
noncomputable def testbedMinZoneShare : UrbanZone → ChargerClass → ℝ
  | .commercial, .quick => 1 / 5 | .commercial, .fast => 2 / 5
  | .residential, .quick => 1 / 2 | .residential, .fast => 1 / 5
  | .industrial, .quick => 1 / 4 | .industrial, .fast => 1 / 4

@[simp, grind =] theorem testbedMinZoneShare_commercial_quick :
    testbedMinZoneShare .commercial .quick = 1 / 5 := by rfl
@[simp, grind =] theorem testbedMinZoneShare_commercial_fast :
    testbedMinZoneShare .commercial .fast = 2 / 5 := by rfl
@[simp, grind =] theorem testbedMinZoneShare_residential_quick :
    testbedMinZoneShare .residential .quick = 1 / 2 := by rfl
@[simp, grind =] theorem testbedMinZoneShare_residential_fast :
    testbedMinZoneShare .residential .fast = 1 / 5 := by rfl
@[simp, grind =] theorem testbedMinZoneShare_industrial_quick :
    testbedMinZoneShare .industrial .quick = 1 / 4 := by rfl
@[simp, grind =] theorem testbedMinZoneShare_industrial_fast :
    testbedMinZoneShare .industrial .fast = 1 / 4 := by rfl

/-- All minimum zone charger shares in the testbed are nonnegative. -/
theorem testbedMinZoneShare_nonneg (ℓ : UrbanZone) (k : ChargerClass) :
    0 ≤ testbedMinZoneShare ℓ k := by cases ℓ <;> cases k <;> norm_num

/-- Every minimum zone charger share in the testbed is at most `1 / 2`. -/
theorem testbedMinZoneShare_le_half (ℓ : UrbanZone) (k : ChargerClass) :
    testbedMinZoneShare ℓ k ≤ 1 / 2 := by cases ℓ <;> cases k <;> norm_num

/-- In every urban zone, the sum of minimum required shares across quick and fast chargers is at
most `1`. -/
theorem sum_testbedMinZoneShare_le_one (ℓ : UrbanZone) :
    (∑ k : ChargerClass, testbedMinZoneShare ℓ k) ≤ 1 := by
  rw [show (Finset.univ : Finset ChargerClass) = {.quick, .fast} from rfl,
    Finset.sum_pair (by decide : ChargerClass.quick ≠ ChargerClass.fast)]
  cases ℓ <;> norm_num

/-- Per-charger installation cost in the urban testbed: `3000` for quick chargers and `25000` for
fast chargers. -/
def testbedInstallCost : ChargerClass → ℝ | .quick => 3000 | .fast => 25000

@[simp, grind =] theorem testbedInstallCost_quick : testbedInstallCost .quick = 3000 := by rfl
@[simp, grind =] theorem testbedInstallCost_fast : testbedInstallCost .fast = 25000 := by rfl

section TestbedNetworks

variable {I J : Type*} (demPos : I → EuclideanSpace ℝ (Fin 2))
  (staPos : J → EuclideanSpace ℝ (Fin 2)) (uCap : ℕ)

/-- Concentric-ring (`COR`) Euclidean testbed charging network parameterized by planar demand-node
locations `demPos`, potential station locations `staPos`, and uniform station charger capacity
`uCap`. -/
noncomputable def corTestbedNetwork : ChargingNetwork I J ChargerClass UrbanZone :=
  { travelDist := fun i j ↦ dist (demPos i) (staPos j), openCost := fun _ ↦ 100000,
    installCost := fun _ ↦ testbedInstallCost, maxTypeChargers := fun _ _ ↦ uCap,
    maxTotalChargers := fun _ ↦ uCap, stationZone := fun j ↦ corZone (staPos j),
    demandZone := fun i ↦ corZone (demPos i), minZoneShare := testbedMinZoneShare }

theorem corTestbedNetwork_def :
    corTestbedNetwork demPos staPos uCap =
      { travelDist := fun i j ↦ dist (demPos i) (staPos j), openCost := fun _ ↦ 100000,
        installCost := fun _ ↦ testbedInstallCost, maxTypeChargers := fun _ _ ↦ uCap,
        maxTotalChargers := fun _ ↦ uCap, stationZone := fun j ↦ corZone (staPos j),
        demandZone := fun i ↦ corZone (demPos i), minZoneShare := testbedMinZoneShare } := by rfl

@[simp] theorem corTestbedNetwork_travelDist (i : I) (j : J) :
    (corTestbedNetwork demPos staPos uCap).travelDist i j = dist (demPos i) (staPos j) := by rfl
@[simp] theorem corTestbedNetwork_openCost (j : J) :
    (corTestbedNetwork demPos staPos uCap).openCost j = 100000 := by rfl
@[simp] theorem corTestbedNetwork_installCost (j : J) (k : ChargerClass) :
    (corTestbedNetwork demPos staPos uCap).installCost j k = testbedInstallCost k := by rfl
@[simp] theorem corTestbedNetwork_maxTypeChargers (j : J) (k : ChargerClass) :
    (corTestbedNetwork demPos staPos uCap).maxTypeChargers j k = uCap := by rfl
@[simp] theorem corTestbedNetwork_maxTotalChargers (j : J) :
    (corTestbedNetwork demPos staPos uCap).maxTotalChargers j = uCap := by rfl
@[simp] theorem corTestbedNetwork_stationZone (j : J) :
    (corTestbedNetwork demPos staPos uCap).stationZone j = corZone (staPos j) := by rfl
@[simp] theorem corTestbedNetwork_demandZone (i : I) :
    (corTestbedNetwork demPos staPos uCap).demandZone i = corZone (demPos i) := by rfl
@[simp] theorem corTestbedNetwork_minZoneShare (ℓ : UrbanZone) (k : ChargerClass) :
    (corTestbedNetwork demPos staPos uCap).minZoneShare ℓ k = testbedMinZoneShare ℓ k := by rfl

/-- Sector (`SEC`) Euclidean testbed charging network parameterized by planar demand-node locations
`demPos`, potential station locations `staPos`, and uniform station charger capacity `uCap`. -/
noncomputable def secTestbedNetwork : ChargingNetwork I J ChargerClass UrbanZone :=
  { travelDist := fun i j ↦ dist (demPos i) (staPos j), openCost := fun _ ↦ 100000,
    installCost := fun _ ↦ testbedInstallCost, maxTypeChargers := fun _ _ ↦ uCap,
    maxTotalChargers := fun _ ↦ uCap, stationZone := fun j ↦ secZone (staPos j),
    demandZone := fun i ↦ secZone (demPos i), minZoneShare := testbedMinZoneShare }

theorem secTestbedNetwork_def :
    secTestbedNetwork demPos staPos uCap =
      { travelDist := fun i j ↦ dist (demPos i) (staPos j), openCost := fun _ ↦ 100000,
        installCost := fun _ ↦ testbedInstallCost, maxTypeChargers := fun _ _ ↦ uCap,
        maxTotalChargers := fun _ ↦ uCap, stationZone := fun j ↦ secZone (staPos j),
        demandZone := fun i ↦ secZone (demPos i), minZoneShare := testbedMinZoneShare } := by rfl

@[simp] theorem secTestbedNetwork_travelDist (i : I) (j : J) :
    (secTestbedNetwork demPos staPos uCap).travelDist i j = dist (demPos i) (staPos j) := by rfl
@[simp] theorem secTestbedNetwork_openCost (j : J) :
    (secTestbedNetwork demPos staPos uCap).openCost j = 100000 := by rfl
@[simp] theorem secTestbedNetwork_installCost (j : J) (k : ChargerClass) :
    (secTestbedNetwork demPos staPos uCap).installCost j k = testbedInstallCost k := by rfl
@[simp] theorem secTestbedNetwork_maxTypeChargers (j : J) (k : ChargerClass) :
    (secTestbedNetwork demPos staPos uCap).maxTypeChargers j k = uCap := by rfl
@[simp] theorem secTestbedNetwork_maxTotalChargers (j : J) :
    (secTestbedNetwork demPos staPos uCap).maxTotalChargers j = uCap := by rfl
@[simp] theorem secTestbedNetwork_stationZone (j : J) :
    (secTestbedNetwork demPos staPos uCap).stationZone j = secZone (staPos j) := by rfl
@[simp] theorem secTestbedNetwork_demandZone (i : I) :
    (secTestbedNetwork demPos staPos uCap).demandZone i = secZone (demPos i) := by rfl
@[simp] theorem secTestbedNetwork_minZoneShare (ℓ : UrbanZone) (k : ChargerClass) :
    (secTestbedNetwork demPos staPos uCap).minZoneShare ℓ k = testbedMinZoneShare ℓ k := by rfl

/-- Every `COR` Euclidean testbed network has nonnegative travel distances, station opening costs,
and charger installation costs. -/
theorem isNonnegCosts_corTestbedNetwork : IsNonnegCosts (corTestbedNetwork demPos staPos uCap) := by
  rw [isNonnegCosts_iff]
  exact ⟨fun _ _ ↦ dist_nonneg, fun _ ↦ by norm_num, fun _ k ↦ by cases k <;> norm_num⟩

/-- Every `SEC` Euclidean testbed network has nonnegative travel distances, station opening costs,
and charger installation costs. -/
theorem isNonnegCosts_secTestbedNetwork : IsNonnegCosts (secTestbedNetwork demPos staPos uCap) := by
  rw [isNonnegCosts_iff]
  exact ⟨fun _ _ ↦ dist_nonneg, fun _ ↦ by norm_num, fun _ k ↦ by cases k <;> norm_num⟩

end TestbedNetworks

/-! ### Intended-Domain Euclidean Non-Vacuity Witnesses (`COR` and `SEC`) -/

private noncomputable def witnessDemand : Fin testbedHorizon → Fin 3 → ℝ :=
  fun t _ ↦ if t.val < 12 then 1 / 4 else 1 / 8
private def witnessOpen : Fin 3 → ℕ := fun _ ↦ 1
private def witnessChargers : Fin 3 → ChargerClass → ℕ := fun _ _ ↦ 2
private noncomputable def witnessAssign :
    Fin testbedHorizon → Fin 3 → Fin 3 → ChargerClass → ℝ :=
  fun _ i j _ ↦ if j = i then 1 / 2 else 0

private theorem witnessDemand_pos (t : Fin testbedHorizon) (i : Fin 3) :
    0 < witnessDemand t i := by dsimp [witnessDemand]; split_ifs <;> norm_num
private theorem witnessDemand_le_quarter (t : Fin testbedHorizon) (i : Fin 3) :
    witnessDemand t i ≤ 1 / 4 := by dsimp [witnessDemand]; split_ifs <;> norm_num
private theorem witnessDemand_time_varying :
    ∃ t₁ t₂ : Fin testbedHorizon, ∃ i : Fin 3, witnessDemand t₁ i ≠ witnessDemand t₂ i :=
  ⟨⟨0, by decide⟩, ⟨12, by decide⟩, 0, by norm_num [witnessDemand]⟩

private theorem sum_chargerClass_eq (f : ChargerClass → ℝ) :
    (∑ k : ChargerClass, f k) = f .quick + f .fast :=
  Finset.sum_pair (by decide : ChargerClass.quick ≠ ChargerClass.fast)

private theorem sum_witnessChargers_nat (j : Fin 3) :
    (∑ k : ChargerClass, witnessChargers j k) = 4 := by
  rw [show (Finset.univ : Finset ChargerClass) = {.quick, .fast} from rfl,
    Finset.sum_pair (by decide : ChargerClass.quick ≠ ChargerClass.fast)]; rfl

private theorem isMPFeasible_witness_of_network
    {net : ChargingNetwork (Fin 3) (Fin 3) ChargerClass UrbanZone}
    (hmaxType : ∀ j k, net.maxTypeChargers j k = 10)
    (hmaxTot : ∀ j, net.maxTotalChargers j = 10)
    (hshare : ∀ ℓ k, net.minZoneShare ℓ k = testbedMinZoneShare ℓ k) :
    IsMPFeasible net testbedRechargeDuration witnessDemand
      witnessOpen witnessChargers witnessAssign := by
  rw [isMPFeasible_iff_activeChargerLoad]
  refine ⟨?_, fun _ _ _ _ ↦ by dsimp [witnessAssign]; split_ifs <;> norm_num, ?_,
    fun _ _ _ _ ↦ by dsimp [witnessAssign, witnessChargers]; split_ifs <;> norm_num, ?_⟩
  · rw [isDeploymentFeasible_iff]
    refine ⟨fun _ ↦ Or.inr rfl, fun j k ↦ by simp [hmaxType j k, witnessChargers, witnessOpen],
      fun j ↦ by simp [hmaxTot j, sum_witnessChargers_nat, witnessOpen], fun ℓ k ↦ ?_⟩
    have hinner : ∀ j : Fin 3, (∑ k' : ChargerClass, (witnessChargers j k' : ℝ)) = 4 := fun _ ↦ by
      rw [sum_chargerClass_eq]; norm_num [witnessChargers]
    rw [show net.minZoneShare ℓ k * (∑ j ∈ net.zoneStations ℓ,
          ∑ k' : ChargerClass, (witnessChargers j k' : ℝ)) =
        testbedMinZoneShare ℓ k * ((net.zoneStations ℓ).card * 4) by simp [hshare ℓ k, hinner],
      show (∑ j ∈ net.zoneStations ℓ, (witnessChargers j k : ℝ)) =
        (net.zoneStations ℓ).card * 2 by simp [witnessChargers]]
    nlinarith [testbedMinZoneShare_le_half ℓ k,
      (Nat.cast_nonneg (net.zoneStations ℓ).card : (0 : ℝ) ≤ ((net.zoneStations ℓ).card : ℝ))]
  · intro t i
    have hinner : ∀ j : Fin 3,
        (∑ k : ChargerClass, witnessAssign t i j k) = if j = i then 1 else 0 := fun j ↦ by
      rw [sum_chargerClass_eq]; dsimp [witnessAssign]; split_ifs <;> norm_num
    simp [hinner]
  · intro t j k; rw [activeChargerLoad_def]
    rw [show (∑ i : Fin 3, ∑ s ∈ activeWindow (testbedRechargeDuration k) t,
          witnessDemand s i * witnessAssign s i j k) =
        ∑ s ∈ activeWindow (testbedRechargeDuration k) t, witnessDemand s j * (1 / 2) by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hterm : ∀ i : Fin 3, witnessDemand s i * witnessAssign s i j k =
          if i = j then witnessDemand s j * (1 / 2) else 0 := fun i ↦ by
        dsimp [witnessAssign]; by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp [hterm]]
    have hstep : (∑ s ∈ activeWindow (testbedRechargeDuration k) t, witnessDemand s j * (1 / 2)) ≤
        ∑ _s ∈ activeWindow (testbedRechargeDuration k) t, (1 / 8 : ℝ) :=
      Finset.sum_le_sum fun s _ ↦ by linarith [witnessDemand_le_quarter s j]
    have hcard : ((activeWindow (testbedRechargeDuration k) t).card : ℝ) ≤ 4 := by
      exact_mod_cast le_trans (card_activeWindow_le (testbedRechargeDuration k) t)
        (by cases k <;> decide)
    have hsc : (∑ _s ∈ activeWindow (testbedRechargeDuration k) t, (1 / 8 : ℝ)) =
        ((activeWindow (testbedRechargeDuration k) t).card : ℝ) * (1 / 8) := by simp
    rw [show (witnessChargers j k : ℝ) = 2 by simp [witnessChargers]]; linarith

private theorem mpAvgDist_pos_witness_of_network
    {net : ChargingNetwork (Fin 3) (Fin 3) ChargerClass UrbanZone}
    (hcost : IsNonnegCosts net) (hdist0 : 0 < net.travelDist 0 0) :
    0 < mpAvgDist net witnessDemand witnessAssign := by
  rw [mpAvgDist_def, totalMPDemand_def]
  have ht0 : Fin testbedHorizon := ⟨0, testbedHorizon_pos⟩
  have hden : 0 < ∑ t : Fin testbedHorizon, ∑ i : Fin 3, witnessDemand t i :=
    Finset.sum_pos (fun t _ ↦ Finset.sum_pos (fun i _ ↦ witnessDemand_pos t i)
      ⟨0, Finset.mem_univ 0⟩) ⟨ht0, Finset.mem_univ ht0⟩
  have hx_nn : ∀ t i j k, 0 ≤ witnessAssign t i j k := fun _ _ _ _ ↦ by
    dsimp [witnessAssign]; split_ifs <;> norm_num
  have hc := (isNonnegCosts_iff net).mp hcost
  have hterm_nn : ∀ t i, 0 ≤ witnessDemand t i * ∑ j : Fin 3,
      net.travelDist i j * ∑ k : ChargerClass, witnessAssign t i j k := fun t i ↦
    mul_nonneg (witnessDemand_pos t i).le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hc.1 i j) (Finset.sum_nonneg fun k _ ↦ hx_nn t i j k))
  have hj0 : 0 < net.travelDist 0 0 * ∑ k : ChargerClass, witnessAssign ht0 0 0 k := by
    rw [sum_chargerClass_eq]; norm_num [witnessAssign]; exact hdist0
  have h00 : 0 < witnessDemand ht0 0 * ∑ j : Fin 3,
      net.travelDist 0 j * ∑ k : ChargerClass, witnessAssign ht0 0 j k :=
    mul_pos (witnessDemand_pos ht0 0) (lt_of_lt_of_le hj0 (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hc.1 0 j) (Finset.sum_nonneg fun k _ ↦ hx_nn ht0 0 j k))
      (Finset.mem_univ 0)))
  exact div_pos (lt_of_lt_of_le (lt_of_lt_of_le h00
    (Finset.single_le_sum (fun i _ ↦ hterm_nn ht0 i) (Finset.mem_univ 0)))
    (Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ hterm_nn t i)
      (Finset.mem_univ ht0))) hden

private theorem infraCost_pos_witness_of_network
    {net : ChargingNetwork (Fin 3) (Fin 3) ChargerClass UrbanZone}
    (hcost : IsNonnegCosts net) (hopen0 : 0 < net.openCost 0) :
    0 < infraCost net witnessOpen witnessChargers := by
  rw [infraCost_def]; have hc := (isNonnegCosts_iff net).mp hcost
  have hopen : 0 < ∑ j : Fin 3, net.openCost j * (witnessOpen j : ℝ) :=
    lt_of_lt_of_le (by simpa [witnessOpen] using hopen0)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc.2.1 j) (Nat.cast_nonneg _))
        (Finset.mem_univ 0))
  have hinst : 0 ≤ ∑ j : Fin 3, ∑ k : ChargerClass,
      net.installCost j k * (witnessChargers j k : ℝ) :=
    Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc.2.2 j k) (Nat.cast_nonneg _)
  linarith

/-- Intended-domain Euclidean non-vacuity theorem for the concentric-ring (`COR`) urban testbed:
there exist `3` demand nodes and `3` potential stations inside `urbanDisk` populating all `3`
urban zones (`commercial`, `residential`, `industrial`), a strictly positive time-varying `24`-hour
demand profile, and a `2`-charger-class deployment `(z, y, x)` with `uCap = 10` that is
simultaneously feasible for `MP-CFL` and (under time aggregation) for `SP-CFL`, with strictly
positive average travel distance and infrastructure cost. -/
theorem exists_corTestbed_mpFeasible_and_spFeasible :
    ∃ (demPos staPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (d : Fin testbedHorizon → Fin 3 → ℝ) (z : Fin 3 → ℕ) (y : Fin 3 → ChargerClass → ℕ)
      (x : Fin testbedHorizon → Fin 3 → Fin 3 → ChargerClass → ℝ),
      (∀ i, demPos i ∈ urbanDisk) ∧ (∀ j, staPos j ∈ urbanDisk) ∧
      Function.Surjective (corTestbedNetwork demPos staPos 10).stationZone ∧
      Function.Surjective (corTestbedNetwork demPos staPos 10).demandZone ∧
      (∀ t i, 0 < d t i) ∧ (∃ t₁ t₂ i, d t₁ i ≠ d t₂ i) ∧
      IsMPFeasible (corTestbedNetwork demPos staPos 10) testbedRechargeDuration d z y x ∧
      IsSPFeasible (corTestbedNetwork demPos staPos 10) (aggNodeDemand d)
        (spThroughput testbedHorizon testbedRechargeDuration) z y (timeAggAssignment d x) ∧
      0 < mpAvgDist (corTestbedNetwork demPos staPos 10) d x ∧
      0 < infraCost (corTestbedNetwork demPos staPos 10) z y := by
  let demPos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 0, EuclideanSpace.single 0 1200, EuclideanSpace.single 0 2200]
  let staPos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 500, EuclideanSpace.single 0 1500, EuclideanSpace.single 0 2500]
  have hMP := isMPFeasible_witness_of_network
    (net := corTestbedNetwork demPos staPos 10) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨demPos, staPos, witnessDemand, witnessOpen, witnessChargers, witnessAssign,
    fun i ↦ by fin_cases i <;> simp [demPos, mem_urbanDisk_iff] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [staPos, mem_urbanDisk_iff] <;> norm_num,
    ?_, ?_, witnessDemand_pos, witnessDemand_time_varying, hMP,
    hMP.isSPFeasible_timeAggAssignment testbedHorizon_pos testbedRechargeDuration_pos
      testbedRechargeDuration_dvd (fun t i ↦ (witnessDemand_pos t i).le), ?_,
    infraCost_pos_witness_of_network (isNonnegCosts_corTestbedNetwork demPos staPos 10)
      (by norm_num)⟩
  · rintro (_ | _ | _)
    · exact ⟨0, by simp [staPos, corZone_eq_commercial_iff]; norm_num⟩
    · exact ⟨1, by simp [staPos, corZone_eq_residential_iff]; norm_num⟩
    · exact ⟨2, by simp [staPos, corZone_eq_industrial_iff]; norm_num⟩
  · rintro (_ | _ | _)
    · exact ⟨0, by simp [demPos, corZone_eq_commercial_iff]⟩
    · exact ⟨1, by simp [demPos, corZone_eq_residential_iff]; norm_num⟩
    · exact ⟨2, by simp [demPos, corZone_eq_industrial_iff]; norm_num⟩
  · refine mpAvgDist_pos_witness_of_network (isNonnegCosts_corTestbedNetwork demPos staPos 10) ?_
    rw [corTestbedNetwork_travelDist, dist_pos]
    intro h; have h0 : demPos 0 0 = staPos 0 0 := by rw [h]
    norm_num [demPos, staPos, EuclideanSpace.single] at h0

/-- Intended-domain Euclidean non-vacuity theorem for the sector (`SEC`) urban testbed: there exist
`3` demand nodes and `3` potential stations inside `urbanDisk` populating all `3` angular urban
sectors (`commercial`, `residential`, `industrial`), a strictly positive time-varying `24`-hour
demand profile, and a `2`-charger-class deployment `(z, y, x)` with `uCap = 10` that is
simultaneously feasible for `MP-CFL` and (under time aggregation) for `SP-CFL`, with strictly
positive average travel distance and infrastructure cost. -/
theorem exists_secTestbed_mpFeasible_and_spFeasible :
    ∃ (demPos staPos : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (d : Fin testbedHorizon → Fin 3 → ℝ) (z : Fin 3 → ℕ) (y : Fin 3 → ChargerClass → ℕ)
      (x : Fin testbedHorizon → Fin 3 → Fin 3 → ChargerClass → ℝ),
      (∀ i, demPos i ∈ urbanDisk) ∧ (∀ j, staPos j ∈ urbanDisk) ∧
      Function.Surjective (secTestbedNetwork demPos staPos 10).stationZone ∧
      Function.Surjective (secTestbedNetwork demPos staPos 10).demandZone ∧
      (∀ t i, 0 < d t i) ∧ (∃ t₁ t₂ i, d t₁ i ≠ d t₂ i) ∧
      IsMPFeasible (secTestbedNetwork demPos staPos 10) testbedRechargeDuration d z y x ∧
      IsSPFeasible (secTestbedNetwork demPos staPos 10) (aggNodeDemand d)
        (spThroughput testbedHorizon testbedRechargeDuration) z y (timeAggAssignment d x) ∧
      0 < mpAvgDist (secTestbedNetwork demPos staPos 10) d x ∧
      0 < infraCost (secTestbedNetwork demPos staPos 10) z y := by
  let demPos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 1 (-500), EuclideanSpace.single 0 500, EuclideanSpace.single 1 500]
  let staPos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 1 (-1000), EuclideanSpace.single 0 1000, EuclideanSpace.single 1 1000]
  have hMP := isMPFeasible_witness_of_network
    (net := secTestbedNetwork demPos staPos 10) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨demPos, staPos, witnessDemand, witnessOpen, witnessChargers, witnessAssign,
    fun i ↦ by fin_cases i <;> simp [demPos, mem_urbanDisk_iff] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [staPos, mem_urbanDisk_iff] <;> norm_num,
    surjective_secZone_ray (by norm_num : (0 : ℝ) < 1000),
    surjective_secZone_ray (by norm_num : (0 : ℝ) < 500),
    witnessDemand_pos, witnessDemand_time_varying, hMP,
    hMP.isSPFeasible_timeAggAssignment testbedHorizon_pos testbedRechargeDuration_pos
      testbedRechargeDuration_dvd (fun t i ↦ (witnessDemand_pos t i).le), ?_,
    infraCost_pos_witness_of_network (isNonnegCosts_secTestbedNetwork demPos staPos 10)
      (by norm_num)⟩
  refine mpAvgDist_pos_witness_of_network (isNonnegCosts_secTestbedNetwork demPos staPos 10) ?_
  rw [secTestbedNetwork_travelDist, dist_pos]
  intro h; have h1 : demPos 0 1 = staPos 0 1 := by rw [h]
  norm_num [demPos, staPos, EuclideanSpace.single] at h1

end Papers.arxiv_2301_05077

end
