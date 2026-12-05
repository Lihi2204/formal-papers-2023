module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.BooleanAlgebra
public import Papers.arxiv_2312_01517.Comparison
public import Papers.arxiv_2312_01517.Strategy
public import Papers.arxiv_2312_01517.SveairAnalysis
public import Papers.arxiv_2312_01517.SveairModel

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Age-Cohort Strategies, Horizontal Lockdowns, and Age-Based Substrategies

Formalization of Sections 3.1–3.3 of Bitsouni, Gialelis, and Tsilidis (`arXiv:2312.01517`),
proved under standard Lean axioms.

## Main declarations

- Section 3.1: `AgePartition`, `lifespan`, `cohortInterval`, `cohortUnion`, `cohortDomain`,
  `cohortAgePt`, `contactScale`, `removalScale`, `cohortStrategicScale`,
  `cohortStrategicScale_castAdd_zero`, `cohortStrategicScale_fst`,
  `indepOfCoord_time_cohortStrategicScale`, `indepOfCoord_age_cohortStrategicScale_iff`,
  `contactScale_mul_transmissionRate`, `removalScale_mul_removalRate`, `NonnegRateRange`,
  `generalStrategy`.
- Section 3.2: `fiveCohortPartition`, `scaledFiveCohortPartition`,
  `scaledFiveCohortPartition_lifespan`, `fiveCohort_example_contactScale`,
  `fiveCohort_example_removalScale`.
- Section 3.3.1: `applyCohortScale`, `epidemicRefRateMap`, `epidemicRefRateMap_mem_nonnegRateRange`,
  `componentwiseNonzero_epidemicRefRateMap_iff`, `epidemicOtherParamMap`, `NonnegOtherParamRange`,
  `epidemicOfMaps`, `sveairMeasure`, `sveairMeasure_ref`, `sveairMeasure_lockdown_eq`,
  `horizontalAgeSubstrategy`, `horizontalLockdownSubstrategy`,
  `injOn_sveairMeasure_horizontalLockdown`, `isGradable_horizontalLockdownSubstrategy`,
  `lockdownScales`, `lockdownGrades`, `isGradation_lockdownGrades`,
  `isGradedStrategy_horizontalLockdown`, `tendsto_sveairMeasure_lockdown_one`.
- Section 3.3.2: `ageBasedSubstrategy`, `ageBasedSubstrategy_eq_sdiff_horizontalAge`,
  `ageBasedSubstrategy_largest_purely_ageBased`, `generalStrategy_isCoordBased_and_ssubset`,
  `sixteenCohortPairs`, `cohortPairSubstrategy`, `sixteenAgeBasedSubstrategies`.

## Formalization Notes

- In Section 3.3.2 (`IDM_BGT_Age_based_restrictions.tex` lines 873–878), `S₂` is called the
  "largest aged-based substrategy of `S`" and every substrategy of `S₂` is claimed to be
  aged-based. Under literal Definition 3 (`IsCoordBased`), `S` itself is age-based and strictly
  larger than `S₂` when `n ≥ 2` (`generalStrategy_isCoordBased_and_ssubset`), while `∅ ⊆ S₂` is
  horizontal (`not_isCoordBased_empty`). The sharp characterization is that `S₂` is the largest
  subset of `S` whose every singleton (or nonempty subset) is age-based
  (`ageBasedSubstrategy_largest_purely_ageBased`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2312_01517

/-! ### 1. Age Lifespan Partition and Cohort Scale Maps -/

/-- Partition `0 = δ₀ < δ₁ < ⋯ < δₙ` of the bounded lifespan `[0, δₙ)` into `n` cohorts. -/
@[ext]
structure AgePartition (n : ℕ) where
  /-- Strictly increasing partition endpoints `δ₀, …, δₙ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Initial endpoint `δ₀ = 0`. -/
  pts_zero : pts 0 = 0
  /-- Strict monotonicity of the endpoints. -/
  strictMono : StrictMono pts

namespace AgePartition

/-- All partition endpoints are nonnegative. -/
theorem pts_nonneg {n : ℕ} (Δ : AgePartition n) (i : Fin (n + 1)) : 0 ≤ Δ.pts i := by
  rw [← Δ.pts_zero]; exact Δ.strictMono.monotone (Fin.zero_le i)

/-- Every partition endpoint is bounded above by `δₙ`. -/
theorem pts_le_last {n : ℕ} (Δ : AgePartition n) (i : Fin (n + 1)) :
    Δ.pts i ≤ Δ.pts (Fin.last n) :=
  Δ.strictMono.monotone (Fin.le_last i)

/-- When `0 < n`, the final endpoint `δₙ` is strictly positive. -/
theorem pts_last_pos {n : ℕ} (Δ : AgePartition n) (hn : 0 < n) : 0 < Δ.pts (Fin.last n) := by
  rw [← Δ.pts_zero]; exact Δ.strictMono (Fin.mk_lt_mk.mpr hn)

/-- Adjacent endpoints satisfy `δ_j < δ_{j+1}`. -/
theorem pts_castSucc_lt_succ {n : ℕ} (Δ : AgePartition n) (j : Fin n) :
    Δ.pts j.castSucc < Δ.pts j.succ :=
  Δ.strictMono Fin.castSucc_lt_succ

end AgePartition

/-- Bounded lifespan interval `Λ = [0, δₙ)` induced by an age partition `Δ`. -/
def lifespan {n : ℕ} (Δ : AgePartition n) : Set ℝ := Set.Ico 0 (Δ.pts (Fin.last n))

/-- Definitional formula for `lifespan`. -/
theorem lifespan_def {n : ℕ} (Δ : AgePartition n) :
    lifespan Δ = Set.Ico 0 (Δ.pts (Fin.last n)) := by rfl

/-- Membership characterization for `lifespan`. -/
@[simp] theorem mem_lifespan_iff {n : ℕ} (Δ : AgePartition n) {θ : ℝ} :
    θ ∈ lifespan Δ ↔ 0 ≤ θ ∧ θ < Δ.pts (Fin.last n) := by rfl

/-- For `0 < n`, `lifespan Δ` is nonempty (containing `0`). -/
theorem lifespan_nonempty {n : ℕ} (Δ : AgePartition n) (hn : 0 < n) : (lifespan Δ).Nonempty :=
  ⟨0, le_rfl, Δ.pts_last_pos hn⟩

/-- Measurability of `lifespan Δ`. -/
theorem measurableSet_lifespan {n : ℕ} (Δ : AgePartition n) : MeasurableSet (lifespan Δ) := by
  rw [lifespan_def]; exact measurableSet_Ico

/-- The `j`-th cohort age interval `Λ_j = [δ_j, δ_{j+1})` (0-indexed). -/
def cohortInterval {n : ℕ} (Δ : AgePartition n) (j : Fin n) : Set ℝ :=
  Set.Ico (Δ.pts j.castSucc) (Δ.pts j.succ)

/-- Definitional formula for `cohortInterval`. -/
theorem cohortInterval_def {n : ℕ} (Δ : AgePartition n) (j : Fin n) :
    cohortInterval Δ j = Set.Ico (Δ.pts j.castSucc) (Δ.pts j.succ) := by rfl

/-- Every cohort interval is nonempty. -/
theorem cohortInterval_nonempty {n : ℕ} (Δ : AgePartition n) (j : Fin n) :
    (cohortInterval Δ j).Nonempty :=
  ⟨Δ.pts j.castSucc, le_rfl, Δ.pts_castSucc_lt_succ j⟩

/-- Every cohort interval is contained in `lifespan Δ`. -/
theorem cohortInterval_subset_lifespan {n : ℕ} (Δ : AgePartition n) (j : Fin n) :
    cohortInterval Δ j ⊆ lifespan Δ := fun _ hθ ↦
  ⟨(Δ.pts_nonneg j.castSucc).trans hθ.1, hθ.2.trans_le (Δ.pts_le_last j.succ)⟩

/-- Distinct cohort intervals are disjoint. -/
theorem cohortInterval_disjoint {n : ℕ} (Δ : AgePartition n) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (cohortInterval Δ j₁) (cohortInterval Δ j₂) := by
  rw [Set.disjoint_left]
  intro θ h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact not_le_of_gt h₁.2
      (h₂.1.trans' (Δ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)))
  · exact not_le_of_gt h₂.2
      (h₁.1.trans' (Δ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)))

/-- The cohort intervals form a pairwise disjoint family on `Fin n`. -/
theorem cohortInterval_pairwiseDisjoint {n : ℕ} (Δ : AgePartition n) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (cohortInterval Δ) :=
  fun _ _ _ _ hne ↦ cohortInterval_disjoint Δ hne

/-- Measurability of each cohort interval. -/
theorem measurableSet_cohortInterval {n : ℕ} (Δ : AgePartition n) (j : Fin n) :
    MeasurableSet (cohortInterval Δ j) := by
  rw [cohortInterval_def]; exact measurableSet_Ico

/-- Union `Λ_W = ⋃ j ∈ W, Λ_j` of the cohorts indexed by `W : Finset (Fin n)`. -/
def cohortUnion {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) : Set ℝ :=
  ⋃ j ∈ W, cohortInterval Δ j

/-- Definitional formula for `cohortUnion`. -/
theorem cohortUnion_def {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) :
    cohortUnion Δ W = ⋃ j ∈ W, cohortInterval Δ j := by rfl

/-- Membership characterization for `cohortUnion`. -/
theorem mem_cohortUnion_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) {θ : ℝ} :
    θ ∈ cohortUnion Δ W ↔ ∃ j ∈ W, θ ∈ cohortInterval Δ j := by
  simp [cohortUnion_def]

/-- Empty union of cohorts is empty. -/
@[simp] theorem cohortUnion_empty {n : ℕ} (Δ : AgePartition n) : cohortUnion Δ ∅ = ∅ := by
  simp [cohortUnion_def]

/-- The union over all cohorts equals `lifespan Δ`. -/
@[simp] theorem cohortUnion_univ {n : ℕ} (Δ : AgePartition n) :
    cohortUnion Δ Finset.univ = lifespan Δ := by
  ext θ
  rw [mem_cohortUnion_iff, mem_lifespan_iff]
  refine ⟨fun ⟨j, _, hθ⟩ ↦ cohortInterval_subset_lifespan Δ j hθ, fun ⟨h0, hlast⟩ ↦ ?_⟩
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ θ < Δ.pts i)
  have hS : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
  let i₀ := S.min' hS
  have hi₀_lt : θ < Δ.pts i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hi₀_pos : 0 < i₀.1 := Nat.pos_of_ne_zero fun h ↦ by
    have hz : i₀ = 0 := Fin.ext h
    rw [hz, Δ.pts_zero] at hi₀_lt
    exact (not_lt_of_ge h0) hi₀_lt
  let j : Fin n := ⟨i₀.1 - 1, by have := i₀.isLt; omega⟩
  have hj_succ : j.succ = i₀ := Fin.ext (by rw [Fin.val_succ]; dsimp [j]; omega)
  have hj_cast_lt : j.castSucc < i₀ :=
    Fin.lt_def.mpr (by rw [Fin.val_castSucc]; dsimp [j]; omega)
  have hj_le : Δ.pts j.castSucc ≤ θ := by
    by_contra hlt
    exact (not_lt_of_ge (Finset.min'_le S j.castSucc
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩))) hj_cast_lt
  exact ⟨j, Finset.mem_univ _, hj_le, by rwa [hj_succ]⟩

/-- Any cohort union is contained in `lifespan Δ`. -/
theorem cohortUnion_subset_lifespan {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) :
    cohortUnion Δ W ⊆ lifespan Δ := fun _ hθ ↦ by
  rcases (mem_cohortUnion_iff Δ W).mp hθ with ⟨j, _, hj⟩
  exact cohortInterval_subset_lifespan Δ j hj

/-- Monotonicity of `cohortUnion` under finset inclusion. -/
theorem cohortUnion_mono {n : ℕ} (Δ : AgePartition n) {W₁ W₂ : Finset (Fin n)} (hsub : W₁ ⊆ W₂) :
    cohortUnion Δ W₁ ⊆ cohortUnion Δ W₂ := fun _ hθ ↦ by
  rcases (mem_cohortUnion_iff Δ W₁).mp hθ with ⟨j, hj, hmem⟩
  exact (mem_cohortUnion_iff Δ W₂).mpr ⟨j, hsub hj, hmem⟩

/-- Complement of `cohortUnion Δ W` inside `lifespan Δ` equals `cohortUnion Δ Wᶜ`. -/
theorem cohortUnion_compl {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) :
    lifespan Δ \ cohortUnion Δ W = cohortUnion Δ Wᶜ := by
  ext θ
  rw [Set.mem_sdiff, ← cohortUnion_univ Δ, mem_cohortUnion_iff, mem_cohortUnion_iff,
    mem_cohortUnion_iff]
  constructor
  · rintro ⟨⟨j, _, hj⟩, hnot⟩
    exact ⟨j, Finset.mem_compl.mpr fun hjW ↦ hnot ⟨j, hjW, hj⟩, hj⟩
  · rintro ⟨j, hjc, hj⟩
    refine ⟨⟨j, Finset.mem_univ _, hj⟩, fun ⟨k, hkW, hk⟩ ↦ ?_⟩
    exact (Set.disjoint_left.mp (cohortInterval_disjoint Δ
      (by rintro rfl; exact (Finset.mem_compl.mp hjc) hkW))) hj hk

/-- Measurability of `cohortUnion Δ W`. -/
theorem measurableSet_cohortUnion {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) :
    MeasurableSet (cohortUnion Δ W) := by
  rw [cohortUnion_def]
  exact Finset.measurableSet_biUnion W fun j _ ↦ measurableSet_cohortInterval Δ j

/-- Spatio-temporal domain `X = [0, ∞) × Λ ⊆ ℝ²` where `x 0 = t` and `x 1 = θ`. -/
def cohortDomain {n : ℕ} (Δ : AgePartition n) : Set (Fin 2 → ℝ) :=
  { x | 0 ≤ x 0 ∧ x 1 ∈ lifespan Δ }

/-- Definitional formula for `cohortDomain`. -/
theorem cohortDomain_def {n : ℕ} (Δ : AgePartition n) :
    cohortDomain Δ = { x | 0 ≤ x 0 ∧ x 1 ∈ lifespan Δ } := by rfl

/-- Membership characterization for `cohortDomain`. -/
@[simp] theorem mem_cohortDomain_iff {n : ℕ} (Δ : AgePartition n) {x : Fin 2 → ℝ} :
    x ∈ cohortDomain Δ ↔ 0 ≤ x 0 ∧ x 1 ∈ lifespan Δ := by rfl

/-- Canonical point `(0, θ)` inside `cohortDomain Δ` for `θ ∈ lifespan Δ`. -/
def cohortAgePt {n : ℕ} (Δ : AgePartition n) {θ : ℝ} (hθ : θ ∈ lifespan Δ) :
    ↥(cohortDomain Δ) :=
  ⟨![0, θ], (mem_cohortDomain_iff Δ).mpr ⟨by simp, by simpa using hθ⟩⟩

/-- Time coordinate of `cohortAgePt` is `0`. -/
@[simp, grind =] theorem cohortAgePt_val_zero {n : ℕ} (Δ : AgePartition n) {θ : ℝ}
    (hθ : θ ∈ lifespan Δ) : (cohortAgePt Δ hθ).1 0 = 0 := by rfl

/-- Age coordinate of `cohortAgePt` is `θ`. -/
@[simp, grind =] theorem cohortAgePt_val_one {n : ℕ} (Δ : AgePartition n) {θ : ℝ}
    (hθ : θ ∈ lifespan Δ) : (cohortAgePt Δ hθ).1 1 = θ := by rfl

/-- Contact-reduction scaling function `ρ_W(θ; a)`, equal to `a` on `Λ_W` and `1` elsewhere. -/
def contactScale {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (a θ : ℝ) : ℝ := by
  classical
  exact if θ ∈ cohortUnion Δ W then a else 1

/-- Definitional formula for `contactScale`. -/
theorem contactScale_def {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (a θ : ℝ) :
    contactScale Δ W a θ =
      let _ := Classical.propDecidable (θ ∈ cohortUnion Δ W)
      if θ ∈ cohortUnion Δ W then a else 1 := by rfl

/-- Value of `contactScale` on `Λ_W`. -/
theorem contactScale_of_mem {n : ℕ} {Δ : AgePartition n} {W : Finset (Fin n)} {a θ : ℝ}
    (hθ : θ ∈ cohortUnion Δ W) : contactScale Δ W a θ = a := by
  classical
  rw [contactScale_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h

/-- Value of `contactScale` outside `Λ_W`. -/
theorem contactScale_of_not_mem {n : ℕ} {Δ : AgePartition n} {W : Finset (Fin n)} {a θ : ℝ}
    (hθ : θ ∉ cohortUnion Δ W) : contactScale Δ W a θ = 1 := by
  classical
  rw [contactScale_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ

/-- When `W = ∅`, `contactScale` is identically `1`. -/
@[simp] theorem contactScale_empty {n : ℕ} (Δ : AgePartition n) (a θ : ℝ) :
    contactScale Δ ∅ a θ = 1 :=
  contactScale_of_not_mem (by simp)

/-- When `W = univ` and `θ ∈ lifespan Δ`, `contactScale` equals `a`. -/
theorem contactScale_univ {n : ℕ} {Δ : AgePartition n} {a θ : ℝ} (hθ : θ ∈ lifespan Δ) :
    contactScale Δ Finset.univ a θ = a :=
  contactScale_of_mem (by simpa [cohortUnion_univ] using hθ)

/-- Nonnegativity of `contactScale` when `0 ≤ a`. -/
theorem contactScale_nonneg {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) {a : ℝ} (ha : 0 ≤ a)
    (θ : ℝ) : 0 ≤ contactScale Δ W a θ := by
  by_cases hθ : θ ∈ cohortUnion Δ W
  · rw [contactScale_of_mem hθ]; exact ha
  · rw [contactScale_of_not_mem hθ]; exact zero_le_one

/-- Removal-rate scaling function `g_W(θ; b)`, equal to `1 / b` on `Λ_W` and `1` elsewhere. -/
def removalScale {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (b θ : ℝ) : ℝ := by
  classical
  exact if θ ∈ cohortUnion Δ W then 1 / b else 1

/-- Definitional formula for `removalScale`. -/
theorem removalScale_def {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (b θ : ℝ) :
    removalScale Δ W b θ =
      let _ := Classical.propDecidable (θ ∈ cohortUnion Δ W)
      if θ ∈ cohortUnion Δ W then 1 / b else 1 := by rfl

/-- Value of `removalScale` on `Λ_W`. -/
theorem removalScale_of_mem {n : ℕ} {Δ : AgePartition n} {W : Finset (Fin n)} {b θ : ℝ}
    (hθ : θ ∈ cohortUnion Δ W) : removalScale Δ W b θ = 1 / b := by
  classical
  rw [removalScale_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h

/-- Value of `removalScale` outside `Λ_W`. -/
theorem removalScale_of_not_mem {n : ℕ} {Δ : AgePartition n} {W : Finset (Fin n)} {b θ : ℝ}
    (hθ : θ ∉ cohortUnion Δ W) : removalScale Δ W b θ = 1 := by
  classical
  rw [removalScale_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ

/-- When `W = ∅`, `removalScale` is identically `1`. -/
@[simp] theorem removalScale_empty {n : ℕ} (Δ : AgePartition n) (b θ : ℝ) :
    removalScale Δ ∅ b θ = 1 :=
  removalScale_of_not_mem (by simp)

/-- When `W = univ` and `θ ∈ lifespan Δ`, `removalScale` equals `1 / b`. -/
theorem removalScale_univ {n : ℕ} {Δ : AgePartition n} {b θ : ℝ} (hθ : θ ∈ lifespan Δ) :
    removalScale Δ Finset.univ b θ = 1 / b :=
  removalScale_of_mem (by simpa [cohortUnion_univ] using hθ)

/-- Positivity of `removalScale` when `0 < b`. -/
theorem removalScale_pos {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) {b : ℝ} (hb : 0 < b)
    (θ : ℝ) : 0 < removalScale Δ W b θ := by
  by_cases hθ : θ ∈ cohortUnion Δ W
  · rw [removalScale_of_mem hθ]; exact one_div_pos.mpr hb
  · rw [removalScale_of_not_mem hθ]; exact zero_lt_one

/-- Combined strategic scale `r_{Wβ, Wγ}(·; a, b) = (ρ_{Wβ}(·; a), ρ_{Wβ}(·; a), g_{Wγ}(·; b))`. -/
def cohortStrategicScale {n : ℕ} (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n)) (a b : ℝ) :
    ↥(cohortDomain Δ) → Fin (2 + 1) → ℝ :=
  fun x ↦ ![contactScale Δ Wβ a (x.1 1), contactScale Δ Wβ a (x.1 1),
    removalScale Δ Wγ b (x.1 1)]

/-- Coordinate `0` (asymptomatic transmission scale) of `cohortStrategicScale`. -/
@[simp, grind =] theorem cohortStrategicScale_zero {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) (x : ↥(cohortDomain Δ)) :
    cohortStrategicScale Δ Wβ Wγ a b x 0 = contactScale Δ Wβ a (x.1 1) := by rfl

/-- Coordinate `1` (symptomatic transmission scale) of `cohortStrategicScale`. -/
@[simp, grind =] theorem cohortStrategicScale_one {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) (x : ↥(cohortDomain Δ)) :
    cohortStrategicScale Δ Wβ Wγ a b x 1 = contactScale Δ Wβ a (x.1 1) := by rfl

/-- Coordinate `2` (symptomatic removal scale) of `cohortStrategicScale`. -/
@[simp, grind =] theorem cohortStrategicScale_two {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) (x : ↥(cohortDomain Δ)) :
    cohortStrategicScale Δ Wβ Wγ a b x 2 = removalScale Δ Wγ b (x.1 1) := by rfl

/-- Coordinate `Fin.castAdd 1 0` of `cohortStrategicScale`. -/
@[simp, grind =] theorem cohortStrategicScale_castAdd_zero {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) (x : ↥(cohortDomain Δ)) :
    cohortStrategicScale Δ Wβ Wγ a b x (Fin.castAdd 1 0) = contactScale Δ Wβ a (x.1 1) := by rfl

/-- Coordinate `Fin.castAdd 1 1` of `cohortStrategicScale`. -/
@[simp, grind =] theorem cohortStrategicScale_castAdd_one {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) (x : ↥(cohortDomain Δ)) :
    cohortStrategicScale Δ Wβ Wγ a b x (Fin.castAdd 1 1) = contactScale Δ Wβ a (x.1 1) := by rfl

/-- Transmission coordinate `Fin.castAdd 1 i` of `cohortStrategicScale`. -/
theorem cohortStrategicScale_fst {n : ℕ} (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n))
    (a b : ℝ) (x : ↥(cohortDomain Δ)) (i : Fin 2) :
    cohortStrategicScale Δ Wβ Wγ a b x (Fin.castAdd 1 i) = contactScale Δ Wβ a (x.1 1) := by
  fin_cases i <;> rfl

/-- Coordinate `Fin.natAdd 2 0` of `cohortStrategicScale`. -/
@[simp, grind =] theorem cohortStrategicScale_natAdd_zero {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) (x : ↥(cohortDomain Δ)) :
    cohortStrategicScale Δ Wβ Wγ a b x (Fin.natAdd 2 0) = removalScale Δ Wγ b (x.1 1) := by rfl

/-- When both cohort sets are empty, `cohortStrategicScale` equals `1`. -/
@[simp] theorem cohortStrategicScale_empty_empty {n : ℕ} (Δ : AgePartition n) (a b : ℝ) :
    cohortStrategicScale Δ ∅ ∅ a b = 1 := by
  ext x k; fin_cases k <;> simp

/-- Nonnegativity of all coordinates of `cohortStrategicScale` for `0 ≤ a` and `0 < b`. -/
theorem cohortStrategicScale_nonneg {n : ℕ} (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ↥(cohortDomain Δ)) (k : Fin 3) :
    0 ≤ cohortStrategicScale Δ Wβ Wγ a b x k := by
  fin_cases k
  · exact contactScale_nonneg Δ Wβ ha _
  · exact contactScale_nonneg Δ Wβ ha _
  · exact (removalScale_pos Δ Wγ hb _).le

private theorem cohort_step_eq_one_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 1) (hmem : ∀ θ ∈ cohortUnion Δ W, f θ = c)
    (hnot : ∀ θ ∉ cohortUnion Δ W, f θ = 1) :
    (∀ θ ∈ lifespan Δ, f θ = 1) ↔ W = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_, fun h θ _ ↦
    hnot θ (by rw [h, cohortUnion_empty]; simp)⟩
  obtain ⟨θ, hθ⟩ := cohortInterval_nonempty Δ j
  have h1 := h θ (cohortInterval_subset_lifespan Δ j hθ)
  rw [hmem θ ((mem_cohortUnion_iff Δ W).mpr ⟨j, hj, hθ⟩)] at h1
  exact hc h1

private theorem cohort_step_const_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 1) (hmem : ∀ θ ∈ cohortUnion Δ W, f θ = c)
    (hnot : ∀ θ ∉ cohortUnion Δ W, f θ = 1) :
    (∀ θ₁ ∈ lifespan Δ, ∀ θ₂ ∈ lifespan Δ, f θ₁ = f θ₂) ↔ W = ∅ ∨ W = Finset.univ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hW : W = ∅
    · exact Or.inl hW
    · right
      rw [Finset.eq_univ_iff_forall]
      intro j
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hW
      obtain ⟨θ₁, hθ₁⟩ := cohortInterval_nonempty Δ k
      obtain ⟨θ₂, hθ₂⟩ := cohortInterval_nonempty Δ j
      have heq := h θ₁ (cohortInterval_subset_lifespan Δ k hθ₁)
        θ₂ (cohortInterval_subset_lifespan Δ j hθ₂)
      rw [hmem θ₁ ((mem_cohortUnion_iff Δ W).mpr ⟨k, hk, hθ₁⟩)] at heq
      by_contra hj
      have hθ₂_not : θ₂ ∉ cohortUnion Δ W := fun hm ↦ by
        rcases (mem_cohortUnion_iff Δ W).mp hm with ⟨m, hmW, hm⟩
        exact (Set.disjoint_left.mp
          (cohortInterval_disjoint Δ (by rintro rfl; exact hj hmW))) hθ₂ hm
      rw [hnot θ₂ hθ₂_not] at heq
      exact hc heq
  · rintro (rfl | rfl) θ₁ h₁ θ₂ h₂
    · rw [hnot θ₁ (by simp), hnot θ₂ (by simp)]
    · rw [hmem θ₁ (by simpa [cohortUnion_univ] using h₁),
        hmem θ₂ (by simpa [cohortUnion_univ] using h₂)]

/-- Exact characterization of when `contactScale` is identically `1` on `lifespan Δ`. -/
theorem contactScale_eq_one_on_lifespan_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    {a : ℝ} (ha : a ≠ 1) :
    (∀ θ ∈ lifespan Δ, contactScale Δ W a θ = 1) ↔ W = ∅ :=
  cohort_step_eq_one_iff Δ W (contactScale Δ W a) ha
    (fun _ h ↦ contactScale_of_mem h) (fun _ h ↦ contactScale_of_not_mem h)

/-- Exact characterization of when `removalScale` is identically `1` on `lifespan Δ`. -/
theorem removalScale_eq_one_on_lifespan_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) :
    (∀ θ ∈ lifespan Δ, removalScale Δ W b θ = 1) ↔ W = ∅ :=
  cohort_step_eq_one_iff Δ W (removalScale Δ W b)
    (fun h ↦ hb1 (by rw [div_eq_one_iff_eq hb0.ne'] at h; exact h.symm))
    (fun _ h ↦ removalScale_of_mem h) (fun _ h ↦ removalScale_of_not_mem h)

/-- Exact characterization of when `contactScale` is constant on `lifespan Δ`. -/
theorem contactScale_const_on_lifespan_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    {a : ℝ} (ha : a ≠ 1) :
    (∀ θ₁ ∈ lifespan Δ, ∀ θ₂ ∈ lifespan Δ, contactScale Δ W a θ₁ = contactScale Δ W a θ₂) ↔
      W = ∅ ∨ W = Finset.univ :=
  cohort_step_const_iff Δ W (contactScale Δ W a) ha
    (fun _ h ↦ contactScale_of_mem h) (fun _ h ↦ contactScale_of_not_mem h)

/-- Exact characterization of when `removalScale` is constant on `lifespan Δ`. -/
theorem removalScale_const_on_lifespan_iff {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) :
    (∀ θ₁ ∈ lifespan Δ, ∀ θ₂ ∈ lifespan Δ, removalScale Δ W b θ₁ = removalScale Δ W b θ₂) ↔
      W = ∅ ∨ W = Finset.univ :=
  cohort_step_const_iff Δ W (removalScale Δ W b)
    (fun h ↦ hb1 (by rw [div_eq_one_iff_eq hb0.ne'] at h; exact h.symm))
    (fun _ h ↦ removalScale_of_mem h) (fun _ h ↦ removalScale_of_not_mem h)

/-- Every cohort strategic scale is independent of the time coordinate `0`. -/
theorem indepOfCoord_time_cohortStrategicScale {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) :
    IndepOfCoord 0 (cohortStrategicScale Δ Wβ Wγ a b) := by
  rw [indepOfCoord_iff]
  intro x x' hagree
  have hθ : x.1 1 = x'.1 1 := hagree 1 (by decide)
  ext k; fin_cases k <;> simp [hθ]

/-- Exact characterization of when `cohortStrategicScale` is independent of age coordinate `1`. -/
theorem indepOfCoord_age_cohortStrategicScale_iff {n : ℕ} (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    IndepOfCoord 1 (cohortStrategicScale Δ Wβ Wγ a b) ↔
      (Wβ = ∅ ∨ Wβ = Finset.univ) ∧ (Wγ = ∅ ∨ Wγ = Finset.univ) := by
  rw [indepOfCoord_iff]
  have hagree : ∀ {θ₁ θ₂} (hθ₁ : θ₁ ∈ lifespan Δ) (hθ₂ : θ₂ ∈ lifespan Δ) (j : Fin 2),
      j ≠ 1 → (cohortAgePt Δ hθ₁).1 j = (cohortAgePt Δ hθ₂).1 j := fun _ _ j hj ↦ by
    fin_cases j <;> simp_all
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hβ, hγ⟩ x x' _ ↦ ?_⟩
  · rw [← contactScale_const_on_lifespan_iff Δ Wβ ha.2.ne]
    intro θ₁ hθ₁ θ₂ hθ₂
    simpa using congrFun (h (cohortAgePt Δ hθ₁) (cohortAgePt Δ hθ₂) (hagree hθ₁ hθ₂)) 0
  · rw [← removalScale_const_on_lifespan_iff Δ Wγ hb.1 hb.2.ne]
    intro θ₁ hθ₁ θ₂ hθ₂
    simpa using congrFun (h (cohortAgePt Δ hθ₁) (cohortAgePt Δ hθ₂) (hagree hθ₁ hθ₂)) 2
  · have hx := ((mem_cohortDomain_iff Δ).mp x.2).2
    have hx' := ((mem_cohortDomain_iff Δ).mp x'.2).2
    have hcβ := (contactScale_const_on_lifespan_iff Δ Wβ ha.2.ne).mpr hβ (x.1 1) hx (x'.1 1) hx'
    have hcγ := (removalScale_const_on_lifespan_iff Δ Wγ hb.1 hb.2.ne).mpr
      hγ (x.1 1) hx (x'.1 1) hx'
    ext k; fin_cases k <;> simp [hcβ, hcγ]

/-- Reducing contacts inside `Λ_W` by `1 - a` scales the transmission rate by `a`. -/
theorem contactScale_mul_transmissionRate {n : ℕ} {Δ : AgePartition n} {W : Finset (Fin n)}
    {a θ : ℝ} (hθ : θ ∈ cohortUnion Δ W) (c prob N : ℝ) :
    contactScale Δ W a θ * transmissionRate c prob N = transmissionRate (a * c) prob N := by
  rw [contactScale_of_mem hθ, transmissionRate_def, transmissionRate_def]; ring

/-- Reducing infectious period inside `Λ_W` by `1 - b` scales the removal rate by `1 / b`. -/
theorem removalScale_mul_removalRate {n : ℕ} {Δ : AgePartition n} {W : Finset (Fin n)}
    {b θ : ℝ} (hθ : θ ∈ cohortUnion Δ W) (hb : b ≠ 0) (P : ℝ) (hP : P ≠ 0) :
    removalScale Δ W b θ * removalRate P = removalRate (b * P) := by
  rw [removalScale_of_mem hθ, removalRate_def, removalRate_def]; field_simp [hb, hP]

/-- Nonnegative orthant target range `ℝ₀⁺^{n₁} × ℝ₀⁺^{n₂}` for rate parameter maps. -/
def NonnegRateRange {n₁ n₂ : ℕ} : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  { p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) }

/-- Membership characterization for `NonnegRateRange`. -/
@[simp] theorem mem_nonnegRateRange_iff {n₁ n₂ : ℕ} (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    p ∈ (NonnegRateRange : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) ↔
      (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) := by rfl

/-- General cohort-based intervention strategy `S` over `(Wβ, Wγ)` and `(a, b) ∈ [0,1) × (0,1)`. -/
def generalStrategy {n : ℕ} (Δ : AgePartition n) (z₀ : RateMap (cohortDomain Δ) 2 1) :
    Set (RateMap (cohortDomain Δ) 2 1) :=
  { y | ∃ Wβ Wγ : Finset (Fin n), ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ }

/-- Membership characterization for `generalStrategy`. -/
theorem mem_generalStrategy_iff {n : ℕ} (Δ : AgePartition n)
    (z₀ y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ generalStrategy Δ z₀ ↔
      ∃ Wβ Wγ : Finset (Fin n), ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ := by rfl

/-- The reference rate map `z₀` always belongs to `generalStrategy Δ z₀`. -/
theorem self_mem_generalStrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) : z₀ ∈ generalStrategy Δ z₀ :=
  (mem_generalStrategy_iff Δ z₀ z₀).mpr
    ⟨∅, ∅, 0, ⟨le_rfl, zero_lt_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- `generalStrategy Δ z₀` is a strategy in `Set.univ`. -/
theorem isStrategy_generalStrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) : IsStrategy Set.univ z₀ (generalStrategy Δ z₀) := by
  rw [isStrategy_iff]
  refine ⟨fun _ _ _ ↦ Set.mem_univ _, fun y hy ↦ ?_⟩
  rcases (mem_generalStrategy_iff Δ z₀ y).mp hy with ⟨Wβ, Wγ, a, _, b, _, rfl⟩
  exact ⟨cohortStrategicScale Δ Wβ Wγ a b, (isStrategicScale_iff _ _ _).mpr rfl⟩

/-- When `z₀` takes nonnegative values, `generalStrategy Δ z₀` is a strategy in
`NonnegRateRange`. -/
theorem isStrategy_nonnegRateRange_generalStrategy {n : ℕ} (Δ : AgePartition n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hz₀ : ∀ x, z₀ x ∈ NonnegRateRange) :
    IsStrategy NonnegRateRange z₀ (generalStrategy Δ z₀) := by
  rw [isStrategy_iff]
  refine ⟨fun y hy x ↦ ?_, ((isStrategy_iff _ _ _).mp (isStrategy_generalStrategy Δ z₀)).2⟩
  rcases (mem_generalStrategy_iff Δ z₀ y).mp hy with ⟨Wβ, Wγ, a, ha, b, hb, rfl⟩
  rw [mem_nonnegRateRange_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [scaleProduct_fst]
    exact mul_nonneg (cohortStrategicScale_nonneg Δ Wβ Wγ ha.1 hb.1 x (Fin.castAdd 1 i))
      ((hz₀ x).1 i)
  · rw [scaleProduct_snd]
    exact mul_nonneg (cohortStrategicScale_nonneg Δ Wβ Wγ ha.1 hb.1 x (Fin.natAdd 2 j))
      ((hz₀ x).2 j)

/-! ### 2. Five-Cohort Lifespan Partition and Worked Example -/

/-- Five-cohort partition of `[0, 90)` years at endpoints `{0, 6, 18, 24, 65, 90}`. -/
def fiveCohortPartition : AgePartition 5 where
  pts := ![0, 6, 18, 24, 65, 90]
  pts_zero := rfl
  strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num

/-- Endpoint formula for `fiveCohortPartition`. -/
@[simp] theorem fiveCohortPartition_pts (i : Fin 6) :
    fiveCohortPartition.pts i = (![0, 6, 18, 24, 65, 90] : Fin 6 → ℝ) i := by rfl

/-- Rescaled five-cohort partition `ω * {0, 6, 18, 24, 65, 90}` for `ω > 0`. -/
def scaledFiveCohortPartition (ω : ℝ) (hω : 0 < ω) : AgePartition 5 where
  pts := fun i ↦ ω * fiveCohortPartition.pts i
  pts_zero := by simp
  strictMono := fun _ _ hij ↦ mul_lt_mul_of_pos_left (fiveCohortPartition.strictMono hij) hω

/-- Endpoint formula for `scaledFiveCohortPartition`. -/
@[simp] theorem scaledFiveCohortPartition_pts (ω : ℝ) (hω : 0 < ω) (i : Fin 6) :
    (scaledFiveCohortPartition ω hω).pts i = ω * fiveCohortPartition.pts i := by rfl

/-- Lifespan of `scaledFiveCohortPartition ω hω` is `[0, ω * 90)`. -/
theorem scaledFiveCohortPartition_lifespan (ω : ℝ) (hω : 0 < ω) :
    lifespan (scaledFiveCohortPartition ω hω) = Set.Ico 0 (ω * 90) := by
  rw [lifespan_def, scaledFiveCohortPartition_pts]; norm_num

/-- Unscaled lifespan of the five-cohort partition is `[0, 90)`. -/
theorem fiveCohortPartition_lifespan : lifespan fiveCohortPartition = Set.Ico 0 90 := by
  rw [lifespan_def]; norm_num

/-- First cohort interval `[0, 6)`. -/
theorem fiveCohortPartition_cohortInterval_zero :
    cohortInterval fiveCohortPartition 0 = Set.Ico 0 6 := by rw [cohortInterval_def]; norm_num

/-- Second cohort interval `[6, 18)`. -/
theorem fiveCohortPartition_cohortInterval_one :
    cohortInterval fiveCohortPartition 1 = Set.Ico 6 18 := by rw [cohortInterval_def]; norm_num

/-- Third cohort interval `[18, 24)`. -/
theorem fiveCohortPartition_cohortInterval_two :
    cohortInterval fiveCohortPartition 2 = Set.Ico 18 24 := by rw [cohortInterval_def]; norm_num

/-- Fourth cohort interval `[24, 65)`. -/
theorem fiveCohortPartition_cohortInterval_three :
    cohortInterval fiveCohortPartition 3 = Set.Ico 24 65 := by rw [cohortInterval_def]; norm_num

/-- Fifth cohort interval `[65, 90)`. -/
theorem fiveCohortPartition_cohortInterval_four :
    cohortInterval fiveCohortPartition 4 = Set.Ico 65 90 := by rw [cohortInterval_def]; norm_num

/-- Five-cohort contact scaling example: reducing contacts of cohorts `0` and `2` by `80%`
(`a = 1 / 5`) equals `1 / 5` on `[0, 6) ∪ [18, 24)` and `1` on `[6, 18) ∪ [24, 65) ∪ [65, 90)`. -/
theorem fiveCohort_example_contactScale (θ : ℝ) :
    (θ ∈ Set.Ico 0 6 ∪ Set.Ico 18 24 →
      contactScale fiveCohortPartition ({0, 2} : Finset (Fin 5)) (1 / 5) θ = 1 / 5) ∧
    (θ ∈ Set.Ico 6 18 ∪ Set.Ico 24 65 ∪ Set.Ico 65 90 →
      contactScale fiveCohortPartition ({0, 2} : Finset (Fin 5)) (1 / 5) θ = 1) := by
  refine ⟨fun hθ ↦ contactScale_of_mem ((mem_cohortUnion_iff _ _).mpr ?_),
    fun hθ ↦ contactScale_of_not_mem fun hmem ↦ ?_⟩
  · rcases hθ with h0 | h2
    · exact ⟨0, by simp, by rwa [fiveCohortPartition_cohortInterval_zero]⟩
    · exact ⟨2, by simp, by rwa [fiveCohortPartition_cohortInterval_two]⟩
  · rcases (mem_cohortUnion_iff _ _).mp hmem with ⟨j, hj, hjθ⟩
    have hk : ∃ k : Fin 5, (k = 1 ∨ k = 3 ∨ k = 4) ∧ θ ∈ cohortInterval fiveCohortPartition k := by
      rcases hθ with (h1 | h3) | h4
      · exact ⟨1, Or.inl rfl, by rwa [fiveCohortPartition_cohortInterval_one]⟩
      · exact ⟨3, Or.inr (Or.inl rfl), by rwa [fiveCohortPartition_cohortInterval_three]⟩
      · exact ⟨4, Or.inr (Or.inr rfl), by rwa [fiveCohortPartition_cohortInterval_four]⟩
    rcases hk with ⟨k, hk, hkθ⟩
    have hne : k ≠ j := by
      have hj' : j = 0 ∨ j = 2 := by simpa using hj
      rcases hk with rfl | rfl | rfl <;> rcases hj' with rfl | rfl <;> decide
    exact (Set.disjoint_left.mp (cohortInterval_disjoint fiveCohortPartition hne)) hkθ hjθ

/-- Five-cohort removal scaling example: with `Wγ = ∅`, `removalScale` is identically `1`. -/
theorem fiveCohort_example_removalScale (b θ : ℝ) :
    removalScale fiveCohortPartition (∅ : Finset (Fin 5)) b θ = 1 :=
  removalScale_empty fiveCohortPartition b θ

/-! ### 3. SVEAIR Bridge, Horizontal Lockdowns `S₁`, and `(ℋ, ℳ, ℒ)` Gradation -/

/-- Apply cohort scaling `(Wβ, Wγ, a, b)` directly to an SVEAIR parameter tuple `P`. -/
def applyCohortScale {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) : SveairEpidemic :=
  P.withRates (fun θ ↦ contactScale Δ Wβ a θ * P.βA θ)
    (fun θ ↦ contactScale Δ Wβ a θ * P.βI θ) (fun θ ↦ removalScale Δ Wγ b θ * P.γI θ)

/-- Definitional formula for `applyCohortScale`. -/
theorem applyCohortScale_def {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) :
    applyCohortScale P Δ Wβ Wγ a b =
      P.withRates (fun θ ↦ contactScale Δ Wβ a θ * P.βA θ)
        (fun θ ↦ contactScale Δ Wβ a θ * P.βI θ)
        (fun θ ↦ removalScale Δ Wγ b θ * P.γI θ) := by rfl

/-- Scaling by `(∅, ∅)` leaves `P` unchanged. -/
@[simp] theorem applyCohortScale_empty_empty {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (a b : ℝ) : applyCohortScale P Δ ∅ ∅ a b = P := by
  rw [applyCohortScale_def]; simp

/-- Admissibility of `SveairEpidemic` is preserved by `applyCohortScale` when `0 ≤ a`, `0 < b`.
-/
theorem IsNonnegSveairEpidemic.applyCohortScale {n : ℕ} {P : SveairEpidemic}
    (hP : IsNonnegSveairEpidemic P) (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsNonnegSveairEpidemic (applyCohortScale P Δ Wβ Wγ a b) := by
  rw [applyCohortScale_def]
  exact hP.withRates
    (fun θ ↦ mul_nonneg (contactScale_nonneg Δ Wβ ha θ) (hP.βA_nonneg θ))
    (fun θ ↦ mul_nonneg (contactScale_nonneg Δ Wβ ha θ) (hP.βI_nonneg θ))
    (fun θ ↦ mul_nonneg (removalScale_pos Δ Wγ hb θ).le (hP.γI_nonneg θ))

/-- Reference rate map `z₀ = (βA, βI, γI)` extracted from `P : SveairEpidemic`. -/
def epidemicRefRateMap {n : ℕ} (Δ : AgePartition n) (P : SveairEpidemic) :
    RateMap (cohortDomain Δ) 2 1 :=
  fun x ↦ (![P.βA (x.1 1), P.βI (x.1 1)], ![P.γI (x.1 1)])

/-- First transmission coordinate (`βA`) of `epidemicRefRateMap`. -/
@[simp, grind =] theorem epidemicRefRateMap_fst_zero {n : ℕ} (Δ : AgePartition n)
    (P : SveairEpidemic) (x : ↥(cohortDomain Δ)) :
    (epidemicRefRateMap Δ P x).1 0 = P.βA (x.1 1) := by rfl

/-- Second transmission coordinate (`βI`) of `epidemicRefRateMap`. -/
@[simp, grind =] theorem epidemicRefRateMap_fst_one {n : ℕ} (Δ : AgePartition n)
    (P : SveairEpidemic) (x : ↥(cohortDomain Δ)) :
    (epidemicRefRateMap Δ P x).1 1 = P.βI (x.1 1) := by rfl

/-- Removal coordinate (`γI`) of `epidemicRefRateMap`. -/
@[simp, grind =] theorem epidemicRefRateMap_snd_zero {n : ℕ} (Δ : AgePartition n)
    (P : SveairEpidemic) (x : ↥(cohortDomain Δ)) :
    (epidemicRefRateMap Δ P x).2 0 = P.γI (x.1 1) := by rfl

/-- An admissible `SveairEpidemic` induces `epidemicRefRateMap` inside `NonnegRateRange`. -/
theorem epidemicRefRateMap_mem_nonnegRateRange {n : ℕ} (Δ : AgePartition n)
    {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) (x : ↥(cohortDomain Δ)) :
    epidemicRefRateMap Δ P x ∈ NonnegRateRange := by
  rw [mem_nonnegRateRange_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [hP.βA_nonneg, hP.βI_nonneg]
  · fin_cases j; simp [hP.γI_nonneg]

/-- Characterization of `ComponentwiseNonzero (epidemicRefRateMap Δ P)` on `lifespan Δ`. -/
theorem componentwiseNonzero_epidemicRefRateMap_iff {n : ℕ} (Δ : AgePartition n)
    (P : SveairEpidemic) :
    ComponentwiseNonzero (epidemicRefRateMap Δ P) ↔
      ∀ θ ∈ lifespan Δ, P.βA θ ≠ 0 ∧ P.βI θ ≠ 0 ∧ P.γI θ ≠ 0 := by
  rw [componentwiseNonzero_iff]
  refine ⟨fun ⟨h₁, h₂⟩ θ hθ ↦ ?_, fun h ↦ ⟨fun x i ↦ ?_, fun x j ↦ ?_⟩⟩
  · simpa using ⟨h₁ (cohortAgePt Δ hθ) 0, h₁ (cohortAgePt Δ hθ) 1, h₂ (cohortAgePt Δ hθ) 0⟩
  · have hx := h (x.1 1) ((mem_cohortDomain_iff Δ).mp x.2).2
    fin_cases i <;> simp [hx]
  · have hx := h (x.1 1) ((mem_cohortDomain_iff Δ).mp x.2).2
    fin_cases j; simp [hx]

/-- Auxiliary parameter map `δ = (μ, p, ε, ζ, k, q, ξ, χ, γA)` extracted from `P`. -/
def epidemicOtherParamMap {n : ℕ} (Δ : AgePartition n) (P : SveairEpidemic) :
    OtherParamMap (cohortDomain Δ) 9 :=
  fun x ↦ ![P.μ, P.p, P.ε, P.ζ, P.k (x.1 1), P.q (x.1 1), P.ξ (x.1 1), P.χ (x.1 1),
    P.γA (x.1 1)]

/-- Pointwise evaluation of `epidemicOtherParamMap`. -/
@[simp, grind =] theorem epidemicOtherParamMap_apply {n : ℕ} (Δ : AgePartition n)
    (P : SveairEpidemic) (x : ↥(cohortDomain Δ)) :
    epidemicOtherParamMap Δ P x =
      ![P.μ, P.p, P.ε, P.ζ, P.k (x.1 1), P.q (x.1 1), P.ξ (x.1 1), P.χ (x.1 1),
        P.γA (x.1 1)] := by rfl

/-- Admissible target set `P_other ⊆ ℝ⁹` for auxiliary SVEAIR parameters. -/
def NonnegOtherParamRange : Set (Fin 9 → ℝ) :=
  { d | 0 < d 0 ∧ 0 ≤ d 1 ∧ 0 ≤ d 2 ∧ d 2 ≤ 1 ∧ 0 ≤ d 3 ∧ 0 ≤ d 4 ∧
    0 ≤ d 5 ∧ d 5 ≤ 1 ∧ 0 ≤ d 6 ∧ d 6 ≤ 1 ∧ 0 ≤ d 7 ∧ 0 ≤ d 8 }

/-- Membership characterization for `NonnegOtherParamRange`. -/
@[simp] theorem mem_nonnegOtherParamRange_iff (d : Fin 9 → ℝ) :
    d ∈ NonnegOtherParamRange ↔
      0 < d 0 ∧ 0 ≤ d 1 ∧ 0 ≤ d 2 ∧ d 2 ≤ 1 ∧ 0 ≤ d 3 ∧ 0 ≤ d 4 ∧
        0 ≤ d 5 ∧ d 5 ≤ 1 ∧ 0 ≤ d 6 ∧ d 6 ≤ 1 ∧ 0 ≤ d 7 ∧ 0 ≤ d 8 := by rfl

/-- An admissible `SveairEpidemic` induces `epidemicOtherParamMap` inside `NonnegOtherParamRange`.
-/
theorem epidemicOtherParamMap_mem_nonnegOtherParamRange {n : ℕ} (Δ : AgePartition n)
    {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) (x : ↥(cohortDomain Δ)) :
    epidemicOtherParamMap Δ P x ∈ NonnegOtherParamRange := by
  simp only [mem_nonnegOtherParamRange_iff, epidemicOtherParamMap_apply]
  exact ⟨hP.μ_pos, hP.p_nonneg, hP.ε_nonneg, hP.ε_le_one, hP.ζ_nonneg, hP.k_nonneg _,
    hP.q_nonneg _, hP.q_le_one _, hP.ξ_nonneg _, hP.ξ_le_one _, hP.χ_nonneg _, hP.γA_nonneg _⟩

/-- Reconstruct a `SveairEpidemic` from `y` and `δ`, reading scalars at `(0, 0)` and
age-dependent rates at `(0, θ)` on `lifespan Δ` (zero outside `lifespan Δ`). -/
def epidemicOfMaps {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ)
    (y : RateMap (cohortDomain Δ) 2 1) (δ : OtherParamMap (cohortDomain Δ) 9) :
    SveairEpidemic := by
  classical
  let hzero : (0 : ℝ) ∈ lifespan Δ := (mem_lifespan_iff Δ).mpr ⟨le_rfl, h0⟩
  exact
    { N₀ := N₀
      μ := δ (cohortAgePt Δ hzero) 0
      p := δ (cohortAgePt Δ hzero) 1
      ε := δ (cohortAgePt Δ hzero) 2
      ζ := δ (cohortAgePt Δ hzero) 3
      k := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 4 else 0
      q := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 5 else 0
      ξ := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 6 else 0
      χ := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 7 else 0
      βA := fun θ ↦ if hθ : θ ∈ lifespan Δ then (y (cohortAgePt Δ hθ)).1 0 else 0
      βI := fun θ ↦ if hθ : θ ∈ lifespan Δ then (y (cohortAgePt Δ hθ)).1 1 else 0
      γA := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 8 else 0
      γI := fun θ ↦ if hθ : θ ∈ lifespan Δ then (y (cohortAgePt Δ hθ)).2 0 else 0 }

/-- Explicit structure formula for `epidemicOfMaps`. -/
theorem epidemicOfMaps_def {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ)
    (y : RateMap (cohortDomain Δ) 2 1) (δ : OtherParamMap (cohortDomain Δ) 9) :
    epidemicOfMaps Δ h0 N₀ y δ =
      let _ := Classical.propDecidable
      let hzero : (0 : ℝ) ∈ lifespan Δ := (mem_lifespan_iff Δ).mpr ⟨le_rfl, h0⟩
      { N₀ := N₀
        μ := δ (cohortAgePt Δ hzero) 0
        p := δ (cohortAgePt Δ hzero) 1
        ε := δ (cohortAgePt Δ hzero) 2
        ζ := δ (cohortAgePt Δ hzero) 3
        k := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 4 else 0
        q := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 5 else 0
        ξ := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 6 else 0
        χ := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 7 else 0
        βA := fun θ ↦ if hθ : θ ∈ lifespan Δ then (y (cohortAgePt Δ hθ)).1 0 else 0
        βI := fun θ ↦ if hθ : θ ∈ lifespan Δ then (y (cohortAgePt Δ hθ)).1 1 else 0
        γA := fun θ ↦ if hθ : θ ∈ lifespan Δ then δ (cohortAgePt Δ hθ) 8 else 0
        γI := fun θ ↦ if hθ : θ ∈ lifespan Δ then (y (cohortAgePt Δ hθ)).2 0 else 0 } := by rfl

/-- When `N₀ ≥ 0`, `y ∈ NonnegRateRange`, and `δ ∈ NonnegOtherParamRange`,
`epidemicOfMaps Δ h0 N₀ y δ` satisfies `IsNonnegSveairEpidemic`. -/
theorem isNonnegSveairEpidemic_epidemicOfMaps {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    {y : RateMap (cohortDomain Δ) 2 1} (hy : ∀ x, y x ∈ NonnegRateRange)
    {δ : OtherParamMap (cohortDomain Δ) 9} (hδ : ∀ x, δ x ∈ NonnegOtherParamRange) :
    IsNonnegSveairEpidemic (epidemicOfMaps Δ h0 N₀ y δ) := by
  classical
  rw [epidemicOfMaps_def, isNonnegSveairEpidemic_iff]
  refine ⟨hN₀, (hδ _).1, (hδ _).2.1, (hδ _).2.2.1, (hδ _).2.2.2.1, (hδ _).2.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro θ <;> dsimp only <;> split_ifs with hθ
  · exact (hδ _).2.2.2.2.2.1
  · exact le_rfl
  · exact ⟨(hδ _).2.2.2.2.2.2.1, (hδ _).2.2.2.2.2.2.2.1⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact (hδ _).2.2.2.2.2.2.2.2.2.2.1
  · exact le_rfl
  · exact ⟨(hδ _).2.2.2.2.2.2.2.2.1, (hδ _).2.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact (hδ _).2.2.2.2.2.2.2.2.2.2.2
  · exact le_rfl
  · exact (hy _).2 0
  · exact le_rfl
  · exact (hy _).1 0
  · exact le_rfl
  · exact (hy _).1 1
  · exact le_rfl

/-- Scaling `y` by `cohortStrategicScale Δ Wβ Wγ a b` commutes with `epidemicOfMaps` and
`applyCohortScale`. -/
theorem epidemicOfMaps_scaleProduct {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (N₀ : ℝ) (y : RateMap (cohortDomain Δ) 2 1) (δ : OtherParamMap (cohortDomain Δ) 9)
    (Wβ Wγ : Finset (Fin n)) (a b : ℝ) :
    epidemicOfMaps Δ h0 N₀ (scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) y) δ =
      applyCohortScale (epidemicOfMaps Δ h0 N₀ y δ) Δ Wβ Wγ a b := by
  classical
  rw [epidemicOfMaps_def, applyCohortScale_def, epidemicOfMaps_def]
  ext θ <;> simp only [SveairEpidemic.withRates_N₀, SveairEpidemic.withRates_μ,
    SveairEpidemic.withRates_p, SveairEpidemic.withRates_ε, SveairEpidemic.withRates_ζ,
    SveairEpidemic.withRates_k, SveairEpidemic.withRates_q, SveairEpidemic.withRates_χ,
    SveairEpidemic.withRates_γA, SveairEpidemic.withRates_ξ, SveairEpidemic.withRates_βA,
    SveairEpidemic.withRates_βI, SveairEpidemic.withRates_γI]
  all_goals split_ifs with hθ <;> simp [scaleProduct_fst, scaleProduct_snd]

/-- Reconstructing `epidemicOfMaps` from reference maps recovers `P` when `P`'s age-dependent
parameters vanish outside `lifespan Δ`. -/
theorem epidemicOfMaps_ref {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (P : SveairEpidemic)
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0) :
    epidemicOfMaps Δ h0 P.N₀ (epidemicRefRateMap Δ P) (epidemicOtherParamMap Δ P) = P := by
  classical
  rw [epidemicOfMaps_def]
  ext θ
  · rfl
  · simp
  · simp
  · simp
  · simp
  all_goals
    by_cases hθ : θ ∈ lifespan Δ
    · simp [hθ]
    · simp only [epidemicOtherParamMap_apply, epidemicRefRateMap_fst_zero,
        epidemicRefRateMap_fst_one, epidemicRefRateMap_snd_zero, cohortAgePt_val_one]
      have hs := hsupp θ hθ
      split_ifs
      simp [hs]

/-- For `P` supported on `lifespan Δ`, `epidemicOfMaps` on scaled reference maps equals
`applyCohortScale P`. -/
theorem epidemicOfMaps_scaleProduct_cohort {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (P : SveairEpidemic) (Wβ Wγ : Finset (Fin n)) (a b : ℝ)
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0) :
    epidemicOfMaps Δ h0 P.N₀
        (scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) (epidemicRefRateMap Δ P))
        (epidemicOtherParamMap Δ P) =
      applyCohortScale P Δ Wβ Wγ a b := by
  rw [epidemicOfMaps_scaleProduct, epidemicOfMaps_ref Δ h0 P hsupp]

/-- Canonical reproduction measure `R₀ : ReproductionMeasure (cohortDomain Δ) 2 1 9`. -/
def sveairMeasure {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) :
    ReproductionMeasure (cohortDomain Δ) 2 1 9 :=
  fun y δ ↦ sveairR0 (epidemicOfMaps Δ h0 N₀ y δ)

/-- Definitional formula for `sveairMeasure`. -/
theorem sveairMeasure_def {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ)
    (y : RateMap (cohortDomain Δ) 2 1) (δ : OtherParamMap (cohortDomain Δ) 9) :
    sveairMeasure Δ h0 N₀ y δ = sveairR0 (epidemicOfMaps Δ h0 N₀ y δ) := by rfl

/-- Evaluating `sveairMeasure` on a cohort-scaled rate map equals `sveairR0` of `applyCohortScale`.
-/
theorem sveairMeasure_scaleProduct_cohort {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) (y : RateMap (cohortDomain Δ) 2 1)
    (δ : OtherParamMap (cohortDomain Δ) 9) (Wβ Wγ : Finset (Fin n)) (a b : ℝ) :
    sveairMeasure Δ h0 N₀ (scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) y) δ =
      sveairR0 (applyCohortScale (epidemicOfMaps Δ h0 N₀ y δ) Δ Wβ Wγ a b) := by
  rw [sveairMeasure_def, epidemicOfMaps_scaleProduct]

/-- For `P` supported on `lifespan Δ`, `sveairMeasure` on reference maps equals `sveairR0 P`. -/
theorem sveairMeasure_ref {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (P : SveairEpidemic)
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0) :
    sveairMeasure Δ h0 P.N₀ (epidemicRefRateMap Δ P) (epidemicOtherParamMap Δ P) =
      sveairR0 P := by
  rw [sveairMeasure_def, epidemicOfMaps_ref Δ h0 P hsupp]

/-- For `P` supported on `lifespan Δ`, `sveairMeasure` on scaled reference maps equals
`sveairR0 (applyCohortScale P ...)`. -/
theorem sveairMeasure_scaleProduct_ref {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (P : SveairEpidemic) (Wβ Wγ : Finset (Fin n)) (a b : ℝ)
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0) :
    sveairMeasure Δ h0 P.N₀
        (scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) (epidemicRefRateMap Δ P))
        (epidemicOtherParamMap Δ P) =
      sveairR0 (applyCohortScale P Δ Wβ Wγ a b) := by
  rw [sveairMeasure_def, epidemicOfMaps_scaleProduct_cohort Δ h0 P Wβ Wγ a b hsupp]

/-- Exact linearity of `sveairMeasure` under horizontal lockdown scaling `(Finset.univ, ∅, a, b)`.
-/
theorem sveairMeasure_lockdown_eq {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (N₀ : ℝ) (z₀ : RateMap (cohortDomain Δ) 2 1) (δ : OtherParamMap (cohortDomain Δ) 9)
    (a b : ℝ) :
    sveairMeasure Δ h0 N₀ (scaleProduct (cohortStrategicScale Δ Finset.univ ∅ a b) z₀) δ =
      a * sveairMeasure Δ h0 N₀ z₀ δ := by
  classical
  rw [sveairMeasure_scaleProduct_cohort, sveairMeasure_def]
  let P := epidemicOfMaps Δ h0 N₀ z₀ δ
  have hcongr : applyCohortScale P Δ Finset.univ ∅ a b =
      P.withRates (fun θ ↦ a * P.βA θ) (fun θ ↦ a * P.βI θ) P.γI := by
    rw [applyCohortScale_def]
    congr 1
    · ext θ; by_cases hθ : θ ∈ lifespan Δ
      · rw [contactScale_univ hθ]
      · dsimp only [P]; rw [epidemicOfMaps_def]; dsimp only; split_ifs; simp
    · ext θ; by_cases hθ : θ ∈ lifespan Δ
      · rw [contactScale_univ hθ]
      · dsimp only [P]; rw [epidemicOfMaps_def]; dsimp only; split_ifs; simp
    · ext θ; simp
  rw [hcongr, sveairR0_scale_transmission]

/-- Largest horizontal-with-respect-to-age substrategy `S_hor` of `generalStrategy Δ z₀`. -/
def horizontalAgeSubstrategy {n : ℕ} (Δ : AgePartition n) (z₀ : RateMap (cohortDomain Δ) 2 1) :
    Set (RateMap (cohortDomain Δ) 2 1) :=
  { y | ∃ Wβ Wγ : Finset (Fin n), ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    (Wβ = ∅ ∨ Wβ = Finset.univ) ∧ (Wγ = ∅ ∨ Wγ = Finset.univ) ∧
    y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ }

/-- Membership characterization for `horizontalAgeSubstrategy`. -/
theorem mem_horizontalAgeSubstrategy_iff {n : ℕ} (Δ : AgePartition n)
    (z₀ y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ horizontalAgeSubstrategy Δ z₀ ↔
      ∃ Wβ Wγ : Finset (Fin n), ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        (Wβ = ∅ ∨ Wβ = Finset.univ) ∧ (Wγ = ∅ ∨ Wγ = Finset.univ) ∧
        y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ := by rfl

/-- `z₀` always belongs to `horizontalAgeSubstrategy Δ z₀`. -/
theorem self_mem_horizontalAgeSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) : z₀ ∈ horizontalAgeSubstrategy Δ z₀ :=
  (mem_horizontalAgeSubstrategy_iff Δ z₀ z₀).mpr
    ⟨∅, ∅, 0, ⟨le_rfl, zero_lt_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
      Or.inl rfl, Or.inl rfl, by simp⟩

/-- `horizontalAgeSubstrategy Δ z₀ ⊆ generalStrategy Δ z₀`. -/
theorem horizontalAgeSubstrategy_subset_generalStrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    horizontalAgeSubstrategy Δ z₀ ⊆ generalStrategy Δ z₀ := fun _ hy ↦ by
  rcases (mem_horizontalAgeSubstrategy_iff Δ z₀ _).mp hy with
    ⟨Wβ, Wγ, a, ha, b, hb, _, _, rfl⟩
  exact (mem_generalStrategy_iff Δ z₀ _).mpr ⟨Wβ, Wγ, a, ha, b, hb, rfl⟩

/-- `horizontalAgeSubstrategy Δ z₀` is horizontal with respect to the age coordinate `1`. -/
theorem isHorizontalWrt_age_horizontalAgeSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    IsHorizontalWrt z₀ (horizontalAgeSubstrategy Δ z₀) 1 := by
  rw [isHorizontalWrt_iff]
  intro y hy
  rcases (mem_horizontalAgeSubstrategy_iff Δ z₀ y).mp hy with
    ⟨Wβ, Wγ, a, ha, b, hb, hβ, hγ, rfl⟩
  exact ⟨cohortStrategicScale Δ Wβ Wγ a b, (isStrategicScale_iff _ _ _).mpr rfl,
    (indepOfCoord_age_cohortStrategicScale_iff Δ Wβ Wγ ha hb).mpr ⟨hβ, hγ⟩⟩

/-- `horizontalAgeSubstrategy Δ z₀` is horizontal with respect to both coordinates. -/
theorem isHorizontal_horizontalAgeSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) : IsHorizontal z₀ (horizontalAgeSubstrategy Δ z₀) := by
  rw [isHorizontal_iff]
  intro i; fin_cases i
  · rw [isHorizontalWrt_iff]
    intro y hy
    rcases (mem_horizontalAgeSubstrategy_iff Δ z₀ y).mp hy with
      ⟨Wβ, Wγ, a, _, b, _, _, _, rfl⟩
    exact ⟨cohortStrategicScale Δ Wβ Wγ a b, (isStrategicScale_iff _ _ _).mpr rfl,
      indepOfCoord_time_cohortStrategicScale Δ Wβ Wγ a b⟩
  · exact isHorizontalWrt_age_horizontalAgeSubstrategy Δ z₀

/-- Under `ComponentwiseNonzero z₀`, `horizontalAgeSubstrategy Δ z₀` equals the `IndepOfCoord 1`
predicate substrategy of `generalStrategy Δ z₀`. -/
theorem horizontalAgeSubstrategy_eq_predicateSubstrategy {n : ℕ} (Δ : AgePartition n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀) :
    horizontalAgeSubstrategy Δ z₀ =
      predicateSubstrategy (generalStrategy Δ z₀) z₀ (IndepOfCoord 1) := by
  ext y
  rw [mem_predicateSubstrategy_iff]
  refine ⟨fun hy ↦ ⟨horizontalAgeSubstrategy_subset_generalStrategy Δ z₀ hy, ?_⟩,
    fun ⟨hy, hind⟩ ↦ ?_⟩
  · rcases (mem_horizontalAgeSubstrategy_iff Δ z₀ y).mp hy with
      ⟨Wβ, Wγ, a, ha, b, hb, hβ, hγ, rfl⟩
    rw [strategicScale_eq hcnz ((isStrategicScale_iff _ _ _).mpr rfl)]
    exact (indepOfCoord_age_cohortStrategicScale_iff Δ Wβ Wγ ha hb).mpr ⟨hβ, hγ⟩
  · rcases (mem_generalStrategy_iff Δ z₀ y).mp hy with ⟨Wβ, Wγ, a, ha, b, hb, rfl⟩
    rw [strategicScale_eq hcnz ((isStrategicScale_iff _ _ _).mpr rfl)] at hind
    obtain ⟨hβ, hγ⟩ := (indepOfCoord_age_cohortStrategicScale_iff Δ Wβ Wγ ha hb).mp hind
    exact (mem_horizontalAgeSubstrategy_iff Δ z₀ _).mpr ⟨Wβ, Wγ, a, ha, b, hb, hβ, hγ, rfl⟩

/-- Horizontal lockdowns substrategy `S₁` (`Wβ = univ`, `Wγ = ∅`, `a ∈ [0, 1)`). -/
def horizontalLockdownSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) : Set (RateMap (cohortDomain Δ) 2 1) :=
  { y | ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    y = scaleProduct (cohortStrategicScale Δ Finset.univ ∅ a b) z₀ }

/-- Membership characterization for `horizontalLockdownSubstrategy`. -/
theorem mem_horizontalLockdownSubstrategy_iff {n : ℕ} (Δ : AgePartition n)
    (z₀ y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ horizontalLockdownSubstrategy Δ z₀ ↔
      ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        y = scaleProduct (cohortStrategicScale Δ Finset.univ ∅ a b) z₀ := by rfl

/-- Simplified membership characterization for `horizontalLockdownSubstrategy` fixing `b = 1 / 2`.
-/
theorem mem_horizontalLockdownSubstrategy_iff_exists_a {n : ℕ} (Δ : AgePartition n)
    (z₀ y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ horizontalLockdownSubstrategy Δ z₀ ↔
      ∃ a ∈ Set.Ico (0 : ℝ) 1,
        y = scaleProduct (cohortStrategicScale Δ Finset.univ ∅ a (1 / 2)) z₀ := by
  rw [mem_horizontalLockdownSubstrategy_iff]
  refine ⟨fun ⟨a, ha, b, _, hy⟩ ↦ ⟨a, ha, ?_⟩,
    fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, 1 / 2, ⟨by norm_num, by norm_num⟩, hy⟩⟩
  rw [hy]; congr 1; ext x k; fin_cases k <;> simp

/-- `horizontalLockdownSubstrategy Δ z₀ ⊆ horizontalAgeSubstrategy Δ z₀`. -/
theorem horizontalLockdownSubstrategy_subset_horizontalAge {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    horizontalLockdownSubstrategy Δ z₀ ⊆ horizontalAgeSubstrategy Δ z₀ := fun _ hy ↦ by
  rcases (mem_horizontalLockdownSubstrategy_iff Δ z₀ _).mp hy with ⟨a, ha, b, hb, rfl⟩
  exact (mem_horizontalAgeSubstrategy_iff Δ z₀ _).mpr
    ⟨Finset.univ, ∅, a, ha, b, hb, Or.inr rfl, Or.inl rfl, rfl⟩

/-- `horizontalLockdownSubstrategy Δ z₀ ⊆ generalStrategy Δ z₀`. -/
theorem horizontalLockdownSubstrategy_subset_generalStrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    horizontalLockdownSubstrategy Δ z₀ ⊆ generalStrategy Δ z₀ :=
  (horizontalLockdownSubstrategy_subset_horizontalAge Δ z₀).trans
    (horizontalAgeSubstrategy_subset_generalStrategy Δ z₀)

/-- `horizontalLockdownSubstrategy Δ z₀` is horizontal. -/
theorem isHorizontal_horizontalLockdownSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) : IsHorizontal z₀ (horizontalLockdownSubstrategy Δ z₀) :=
  isHorizontal_subset (isHorizontal_horizontalAgeSubstrategy Δ z₀)
    (horizontalLockdownSubstrategy_subset_horizontalAge Δ z₀)

/-- `horizontalLockdownSubstrategy Δ z₀` is a strategy in `Set.univ`. -/
theorem isStrategy_horizontalLockdownSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    IsStrategy Set.univ z₀ (horizontalLockdownSubstrategy Δ z₀) :=
  isStrategy_subset (isStrategy_generalStrategy Δ z₀)
    (horizontalLockdownSubstrategy_subset_generalStrategy Δ z₀)

/-- When `z₀` takes values in `NonnegRateRange`, `horizontalLockdownSubstrategy Δ z₀` is a
strategy in `NonnegRateRange`. -/
theorem isStrategy_nonnegRateRange_horizontalLockdownSubstrategy {n : ℕ} (Δ : AgePartition n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hz₀ : ∀ x, z₀ x ∈ NonnegRateRange) :
    IsStrategy NonnegRateRange z₀ (horizontalLockdownSubstrategy Δ z₀) :=
  isStrategy_subset (isStrategy_nonnegRateRange_generalStrategy Δ hz₀)
    (horizontalLockdownSubstrategy_subset_generalStrategy Δ z₀)

/-- For any fixed `δ` with `0 < sveairMeasure Δ h0 N₀ z₀ δ`, `y ↦ sveairMeasure Δ h0 N₀ y δ`
is injective on `horizontalLockdownSubstrategy Δ z₀`. -/
theorem injOn_sveairMeasure_horizontalLockdown {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) {z₀ : RateMap (cohortDomain Δ) 2 1}
    {δ : OtherParamMap (cohortDomain Δ) 9} (hz₀ : 0 < sveairMeasure Δ h0 N₀ z₀ δ) :
    Set.InjOn (fun y ↦ sveairMeasure Δ h0 N₀ y δ) (horizontalLockdownSubstrategy Δ z₀) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rcases (mem_horizontalLockdownSubstrategy_iff_exists_a Δ z₀ y₁).mp hy₁ with ⟨a₁, _, rfl⟩
  rcases (mem_horizontalLockdownSubstrategy_iff_exists_a Δ z₀ y₂).mp hy₂ with ⟨a₂, _, rfl⟩
  dsimp only at heq
  rw [sveairMeasure_lockdown_eq, sveairMeasure_lockdown_eq] at heq
  rw [mul_right_cancel₀ hz₀.ne' heq]

/-- `horizontalLockdownSubstrategy Δ z₀` is gradable under `sveairMeasure Δ h0 N₀` when
`sveairMeasure Δ h0 N₀ z₀ δ > 0` for all admissible `δ`. -/
theorem isGradable_horizontalLockdownSubstrategy {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) (z₀ : RateMap (cohortDomain Δ) 2 1)
    (P_other : Set (Fin 9 → ℝ))
    (hz₀_pos : ∀ δ, (∀ x, δ x ∈ P_other) → 0 < sveairMeasure Δ h0 N₀ z₀ δ) :
    IsGradable (sveairMeasure Δ h0 N₀) P_other (horizontalLockdownSubstrategy Δ z₀) :=
  (isGradable_iff _ _ _).mpr fun δ hδ ↦
    injOn_sveairMeasure_horizontalLockdown Δ h0 N₀ (hz₀_pos δ hδ)

/-- Horizontal lockdown scale triple `(ℋ, ℳ, ℒ) = (1/5, 1/2, 4/5)`. -/
def lockdownScales : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]

/-- High-intensity lockdown scale `ℋ = 1 / 5` (80% contact reduction). -/
@[simp] theorem lockdownScales_zero : lockdownScales 0 = 1 / 5 := by rfl

/-- Medium-intensity lockdown scale `ℳ = 1 / 2` (50% contact reduction). -/
@[simp] theorem lockdownScales_one : lockdownScales 1 = 1 / 2 := by rfl

/-- Low-intensity lockdown scale `ℒ = 4 / 5` (20% contact reduction). -/
@[simp] theorem lockdownScales_two : lockdownScales 2 = 4 / 5 := by rfl

/-- The lockdown scales `(1/5, 1/2, 4/5)` are strictly increasing and lie in `[0, 1)`. -/
theorem strictMono_lockdownScales : StrictMono lockdownScales := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num

/-- Every lockdown scale lies in `[0, 1)`. -/
theorem lockdownScales_mem_Ico (i : Fin 3) : lockdownScales i ∈ Set.Ico (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

/-- Lockdown gradation `(G₁, G₂, G₃) = (1/5, 1/2, 4/5) · R₀_base`. -/
def lockdownGrades (R₀_base : ℝ) : Fin 3 → ℝ := fun i ↦ lockdownScales i * R₀_base

/-- Pointwise formula for `lockdownGrades`. -/
@[simp] theorem lockdownGrades_apply (R₀_base : ℝ) (i : Fin 3) :
    lockdownGrades R₀_base i = lockdownScales i * R₀_base := by rfl

/-- When `R₀_base > 0`, `lockdownGrades R₀_base` is strictly increasing. -/
theorem strictMono_lockdownGrades {R₀_base : ℝ} (hR : 0 < R₀_base) :
    StrictMono (lockdownGrades R₀_base) := fun _ _ hij ↦
  mul_lt_mul_of_pos_right (strictMono_lockdownScales hij) hR

/-- When `R₀_base > 0`, every lockdown grade is strictly below `R₀_base`. -/
theorem lockdownGrades_lt_base {R₀_base : ℝ} (hR : 0 < R₀_base) (i : Fin 3) :
    lockdownGrades R₀_base i < R₀_base := by
  simpa using mul_lt_mul_of_pos_right (lockdownScales_mem_Ico i).2 hR

/-- For any fixed `δ` with `0 < sveairMeasure Δ h0 N₀ z₀ δ`, `lockdownGrades` is a gradation of
`horizontalLockdownSubstrategy Δ z₀`. -/
theorem isGradation_lockdownGrades {n : ℕ} (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (N₀ : ℝ) {z₀ : RateMap (cohortDomain Δ) 2 1} {δ : OtherParamMap (cohortDomain Δ) 9}
    (hz₀ : 0 < sveairMeasure Δ h0 N₀ z₀ δ) :
    IsGradation (sveairMeasure Δ h0 N₀) δ (horizontalLockdownSubstrategy Δ z₀)
      (lockdownGrades (sveairMeasure Δ h0 N₀ z₀ δ)) := by
  let ys : Fin 3 → RateMap (cohortDomain Δ) 2 1 :=
    fun i ↦ scaleProduct (cohortStrategicScale Δ Finset.univ ∅ (lockdownScales i) (1 / 2)) z₀
  have hval : (fun i ↦ sveairMeasure Δ h0 N₀ (ys i) δ) =
      lockdownGrades (sveairMeasure Δ h0 N₀ z₀ δ) := by
    ext i; rw [sveairMeasure_lockdown_eq, lockdownGrades_apply]
  rw [← hval]
  refine isGradation_of_strictMono_mem ?_ fun i ↦
    (mem_horizontalLockdownSubstrategy_iff_exists_a Δ z₀ _).mpr
      ⟨lockdownScales i, lockdownScales_mem_Ico i, rfl⟩
  rw [hval]
  exact strictMono_lockdownGrades hz₀

/-- Graded-strategy certificate for `(horizontalLockdownSubstrategy Δ z₀, lockdownGrades)` in
any target range `P` containing `S₁`. -/
theorem isGradedStrategy_horizontalLockdown_of_isStrategy {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) (P : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))
    (P_other : Set (Fin 9 → ℝ)) {z₀ : RateMap (cohortDomain Δ) 2 1}
    (hcnz : ComponentwiseNonzero z₀) (hS₁ : IsStrategy P z₀ (horizontalLockdownSubstrategy Δ z₀))
    (hz₀_pos : ∀ δ, (∀ x, δ x ∈ P_other) → 0 < sveairMeasure Δ h0 N₀ z₀ δ)
    {δ : OtherParamMap (cohortDomain Δ) 9} (hδ : ∀ x, δ x ∈ P_other) :
    IsGradedStrategy (sveairMeasure Δ h0 N₀) P P_other z₀
      (horizontalLockdownSubstrategy Δ z₀) δ
      (lockdownGrades (sveairMeasure Δ h0 N₀ z₀ δ)) := by
  rw [isGradedStrategy_iff]
  exact ⟨hcnz, hS₁, isGradable_horizontalLockdownSubstrategy Δ h0 N₀ z₀ P_other hz₀_pos, hδ,
    isGradation_lockdownGrades Δ h0 N₀ (hz₀_pos δ hδ)⟩

/-- `(horizontalLockdownSubstrategy Δ z₀, lockdownGrades)` is a graded strategy in `Set.univ`. -/
theorem isGradedStrategy_horizontalLockdown {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) (P_other : Set (Fin 9 → ℝ))
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀)
    (hz₀_pos : ∀ δ, (∀ x, δ x ∈ P_other) → 0 < sveairMeasure Δ h0 N₀ z₀ δ)
    {δ : OtherParamMap (cohortDomain Δ) 9} (hδ : ∀ x, δ x ∈ P_other) :
    IsGradedStrategy (sveairMeasure Δ h0 N₀) Set.univ P_other z₀
      (horizontalLockdownSubstrategy Δ z₀) δ
      (lockdownGrades (sveairMeasure Δ h0 N₀ z₀ δ)) :=
  isGradedStrategy_horizontalLockdown_of_isStrategy Δ h0 N₀ Set.univ P_other hcnz
    (isStrategy_horizontalLockdownSubstrategy Δ z₀) hz₀_pos hδ

/-- For nonnegative `z₀`, `(horizontalLockdownSubstrategy Δ z₀, lockdownGrades)` is a graded
strategy in `NonnegRateRange`. -/
theorem isGradedStrategy_nonnegRateRange_horizontalLockdown {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) (P_other : Set (Fin 9 → ℝ))
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀)
    (hz₀_nn : ∀ x, z₀ x ∈ NonnegRateRange)
    (hz₀_pos : ∀ δ, (∀ x, δ x ∈ P_other) → 0 < sveairMeasure Δ h0 N₀ z₀ δ)
    {δ : OtherParamMap (cohortDomain Δ) 9} (hδ : ∀ x, δ x ∈ P_other) :
    IsGradedStrategy (sveairMeasure Δ h0 N₀) NonnegRateRange P_other z₀
      (horizontalLockdownSubstrategy Δ z₀) δ
      (lockdownGrades (sveairMeasure Δ h0 N₀ z₀ δ)) :=
  isGradedStrategy_horizontalLockdown_of_isStrategy Δ h0 N₀ NonnegRateRange P_other hcnz
    (isStrategy_nonnegRateRange_horizontalLockdownSubstrategy Δ hz₀_nn) hz₀_pos hδ

/-- Left-hand limit `a → 1⁻` of `sveairMeasure` under horizontal lockdown scaling recovers the
baseline reproduction number. -/
theorem tendsto_sveairMeasure_lockdown_one {n : ℕ} (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (N₀ : ℝ) (z₀ : RateMap (cohortDomain Δ) 2 1)
    (δ : OtherParamMap (cohortDomain Δ) 9) (b : ℝ) :
    Tendsto (fun a ↦ sveairMeasure Δ h0 N₀
      (scaleProduct (cohortStrategicScale Δ Finset.univ ∅ a b) z₀) δ)
      (𝓝[<] 1) (𝓝 (sveairMeasure Δ h0 N₀ z₀ δ)) := by
  have heq :
      (fun a ↦ sveairMeasure Δ h0 N₀
        (scaleProduct (cohortStrategicScale Δ Finset.univ ∅ a b) z₀) δ) =
      fun a ↦ a * sveairMeasure Δ h0 N₀ z₀ δ := by
    ext a; exact sveairMeasure_lockdown_eq Δ h0 N₀ z₀ δ a b
  rw [heq]
  simpa using ((continuous_id.continuousAt (x := (1 : ℝ))).tendsto.mono_left
    nhdsWithin_le_nhds).mul_const (sveairMeasure Δ h0 N₀ z₀ δ)

/-! ### 4. Age-Based Substrategy `S₂`, Erratum #3, and the Sixteen Substrategies -/

/-- Age-based substrategy `S₂` defined by `(Wβ, Wγ) ∉ {∅, univ}²`. -/
def ageBasedSubstrategy {n : ℕ} (Δ : AgePartition n) (z₀ : RateMap (cohortDomain Δ) 2 1) :
    Set (RateMap (cohortDomain Δ) 2 1) :=
  { y | ∃ Wβ Wγ : Finset (Fin n), ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    ¬ ((Wβ = ∅ ∨ Wβ = Finset.univ) ∧ (Wγ = ∅ ∨ Wγ = Finset.univ)) ∧
    y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ }

/-- Membership characterization for `ageBasedSubstrategy`. -/
theorem mem_ageBasedSubstrategy_iff {n : ℕ} (Δ : AgePartition n)
    (z₀ y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ ageBasedSubstrategy Δ z₀ ↔
      ∃ Wβ Wγ : Finset (Fin n), ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        ¬ ((Wβ = ∅ ∨ Wβ = Finset.univ) ∧ (Wγ = ∅ ∨ Wγ = Finset.univ)) ∧
        y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ := by rfl

/-- `ageBasedSubstrategy Δ z₀ ⊆ generalStrategy Δ z₀`. -/
theorem ageBasedSubstrategy_subset_generalStrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    ageBasedSubstrategy Δ z₀ ⊆ generalStrategy Δ z₀ := fun _ hy ↦ by
  rcases (mem_ageBasedSubstrategy_iff Δ z₀ _).mp hy with ⟨Wβ, Wγ, a, ha, b, hb, _, rfl⟩
  exact (mem_generalStrategy_iff Δ z₀ _).mpr ⟨Wβ, Wγ, a, ha, b, hb, rfl⟩

/-- Under `ComponentwiseNonzero z₀`, `S₂ = S \ S_hor`. -/
theorem ageBasedSubstrategy_eq_sdiff_horizontalAge {n : ℕ} (Δ : AgePartition n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀) :
    ageBasedSubstrategy Δ z₀ = generalStrategy Δ z₀ \ horizontalAgeSubstrategy Δ z₀ := by
  ext y; rw [Set.mem_sdiff]
  refine ⟨fun hy ↦ ⟨ageBasedSubstrategy_subset_generalStrategy Δ z₀ hy, fun hhor ↦ ?_⟩, ?_⟩
  · rcases (mem_ageBasedSubstrategy_iff Δ z₀ y).mp hy with ⟨Wβ, Wγ, a, ha, b, hb, hnot, rfl⟩
    rw [horizontalAgeSubstrategy_eq_predicateSubstrategy Δ hcnz, mem_predicateSubstrategy_iff,
      strategicScale_eq hcnz ((isStrategicScale_iff _ _ _).mpr rfl),
      indepOfCoord_age_cohortStrategicScale_iff Δ Wβ Wγ ha hb] at hhor
    exact hnot hhor.2
  · rintro ⟨hy, hnot⟩
    rcases (mem_generalStrategy_iff Δ z₀ y).mp hy with ⟨Wβ, Wγ, a, ha, b, hb, rfl⟩
    exact (mem_ageBasedSubstrategy_iff Δ z₀ _).mpr ⟨Wβ, Wγ, a, ha, b, hb, fun hhor ↦
      hnot ((mem_horizontalAgeSubstrategy_iff Δ z₀ _).mpr
        ⟨Wβ, Wγ, a, ha, b, hb, hhor.1, hhor.2, rfl⟩), rfl⟩

/-- Under `ComponentwiseNonzero z₀`, every nonempty subset of `ageBasedSubstrategy Δ z₀` is
age-based. -/
theorem isCoordBased_of_nonempty_subset_ageBasedSubstrategy {n : ℕ} (Δ : AgePartition n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀)
    {S₀ : Set (RateMap (cohortDomain Δ) 2 1)} (hsub : S₀ ⊆ ageBasedSubstrategy Δ z₀)
    (hne : S₀.Nonempty) : IsCoordBased z₀ S₀ 1 := by
  rw [isCoordBased_iff_exists]
  obtain ⟨y, hyS⟩ := hne
  refine ⟨y, hyS, fun r hr ↦ ?_⟩
  rcases (mem_ageBasedSubstrategy_iff Δ z₀ y).mp (hsub hyS) with
    ⟨Wβ, Wγ, a, ha, b, hb, hnot, rfl⟩
  rw [← strategicScale_eq hcnz hr, strategicScale_eq hcnz ((isStrategicScale_iff _ _ _).mpr rfl)]
  intro hind
  exact hnot ((indepOfCoord_age_cohortStrategicScale_iff Δ Wβ Wγ ha hb).mp hind)

/-- Under `ComponentwiseNonzero z₀`, `ageBasedSubstrategy Δ z₀` is the largest subset of
`generalStrategy Δ z₀` whose every singleton (equivalently every nonempty subset) is age-based. -/
theorem ageBasedSubstrategy_largest_purely_ageBased {n : ℕ} (Δ : AgePartition n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀)
    {S₀ : Set (RateMap (cohortDomain Δ) 2 1)} (hsub : S₀ ⊆ generalStrategy Δ z₀) :
    ((∀ y ∈ S₀, IsCoordBased z₀ {y} 1) ↔ S₀ ⊆ ageBasedSubstrategy Δ z₀) ∧
      ((∀ T ⊆ S₀, T.Nonempty → IsCoordBased z₀ T 1) ↔ S₀ ⊆ ageBasedSubstrategy Δ z₀) := by
  have h1 : (∀ y ∈ S₀, IsCoordBased z₀ {y} 1) ↔ S₀ ⊆ ageBasedSubstrategy Δ z₀ := by
    refine ⟨fun h y hy ↦ ?_, fun hS y hy ↦
      isCoordBased_of_nonempty_subset_ageBasedSubstrategy Δ hcnz
        (Set.singleton_subset_iff.mpr (hS hy)) (Set.singleton_nonempty y)⟩
    rw [ageBasedSubstrategy_eq_sdiff_horizontalAge Δ hcnz]
    exact ⟨hsub hy, fun hhor ↦ (isCoordBased_iff _ _ _).mp (h y hy)
      (isHorizontalWrt_subset (isHorizontalWrt_age_horizontalAgeSubstrategy Δ z₀)
        (Set.singleton_subset_iff.mpr hhor))⟩
  exact ⟨h1, ⟨fun h ↦ h1.mp fun y hy ↦ h {y} (Set.singleton_subset_iff.mpr hy)
      (Set.singleton_nonempty y),
    fun hS _ hT hne ↦ isCoordBased_of_nonempty_subset_ageBasedSubstrategy Δ hcnz
      (hT.trans hS) hne⟩⟩

/-- The empty subset of `ageBasedSubstrategy Δ z₀` is horizontal, not age-based. -/
theorem not_isCoordBased_empty {n : ℕ} (Δ : AgePartition n) (z₀ : RateMap (cohortDomain Δ) 2 1) :
    ¬ IsCoordBased z₀ (∅ : Set (RateMap (cohortDomain Δ) 2 1)) 1 := by
  rw [isCoordBased_iff, not_not]; exact isHorizontalWrt_empty z₀ 1

/-- For `2 ≤ n` and `ComponentwiseNonzero z₀`, `ageBasedSubstrategy Δ z₀` is strictly contained
in `generalStrategy Δ z₀`, while `generalStrategy Δ z₀` itself satisfies `IsCoordBased` in the
age coordinate. -/
theorem generalStrategy_isCoordBased_and_ssubset {n : ℕ} (Δ : AgePartition n) (hn : 2 ≤ n)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀) :
    ageBasedSubstrategy Δ z₀ ⊂ generalStrategy Δ z₀ ∧
      IsCoordBased z₀ (generalStrategy Δ z₀) 1 := by
  refine ⟨⟨ageBasedSubstrategy_subset_generalStrategy Δ z₀, fun hsub ↦ ?_⟩, ?_⟩
  · have hz := hsub (self_mem_generalStrategy Δ z₀)
    rw [ageBasedSubstrategy_eq_sdiff_horizontalAge Δ hcnz] at hz
    exact hz.2 (self_mem_horizontalAgeSubstrategy Δ z₀)
  · rw [isCoordBased_iff]
    let Wβ : Finset (Fin n) := {⟨0, by omega⟩}
    let y : RateMap (cohortDomain Δ) 2 1 :=
      scaleProduct (cohortStrategicScale Δ Wβ ∅ 0 (1 / 2)) z₀
    have hWβ_ne : Wβ ≠ ∅ := by simp [Wβ]
    have hWβ_ne_univ : Wβ ≠ Finset.univ := fun huniv ↦ by
      have hmem : (⟨1, by omega⟩ : Fin n) ∈ Wβ := huniv ▸ Finset.mem_univ _
      simp [Wβ, Fin.ext_iff] at hmem
    have hy_sub : {y} ⊆ ageBasedSubstrategy Δ z₀ := Set.singleton_subset_iff.mpr <|
      (mem_ageBasedSubstrategy_iff Δ z₀ y).mpr ⟨Wβ, ∅, 0, ⟨le_rfl, zero_lt_one⟩, 1 / 2,
        ⟨by norm_num, by norm_num⟩, fun h ↦ h.1.elim hWβ_ne hWβ_ne_univ, rfl⟩
    intro hhor
    exact (isCoordBased_iff _ _ _).mp (isCoordBased_of_nonempty_subset_ageBasedSubstrategy Δ hcnz
      hy_sub (Set.singleton_nonempty y))
      (isHorizontalWrt_subset hhor (hy_sub.trans (ageBasedSubstrategy_subset_generalStrategy Δ z₀)))

/-- Substrategy `cohortPairSubstrategy Δ z₀ Wβ Wγ` associated with a fixed pair `(Wβ, Wγ)`. -/
def cohortPairSubstrategy {n : ℕ} (Δ : AgePartition n) (z₀ : RateMap (cohortDomain Δ) 2 1)
    (Wβ Wγ : Finset (Fin n)) : Set (RateMap (cohortDomain Δ) 2 1) :=
  { y | ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
    y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ }

/-- Membership characterization for `cohortPairSubstrategy`. -/
theorem mem_cohortPairSubstrategy_iff {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (Wβ Wγ : Finset (Fin n))
    (y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ cohortPairSubstrategy Δ z₀ Wβ Wγ ↔
      ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        y = scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) z₀ := by rfl

/-- `horizontalLockdownSubstrategy Δ z₀` equals `cohortPairSubstrategy Δ z₀ Finset.univ ∅`. -/
theorem horizontalLockdownSubstrategy_eq_cohortPairSubstrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) :
    horizontalLockdownSubstrategy Δ z₀ = cohortPairSubstrategy Δ z₀ Finset.univ ∅ := by rfl

/-- Every `cohortPairSubstrategy` is a subset of `generalStrategy Δ z₀`. -/
theorem cohortPairSubstrategy_subset_generalStrategy {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (Wβ Wγ : Finset (Fin n)) :
    cohortPairSubstrategy Δ z₀ Wβ Wγ ⊆ generalStrategy Δ z₀ := fun _ hy ↦ by
  rcases (mem_cohortPairSubstrategy_iff Δ z₀ Wβ Wγ _).mp hy with ⟨a, ha, b, hb, rfl⟩
  exact (mem_generalStrategy_iff Δ z₀ _).mpr ⟨Wβ, Wγ, a, ha, b, hb, rfl⟩

/-- Every `cohortPairSubstrategy` is nonempty. -/
theorem cohortPairSubstrategy_nonempty {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (Wβ Wγ : Finset (Fin n)) :
    (cohortPairSubstrategy Δ z₀ Wβ Wγ).Nonempty :=
  ⟨_, (mem_cohortPairSubstrategy_iff Δ z₀ Wβ Wγ _).mpr
    ⟨0, ⟨le_rfl, zero_lt_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

/-- When `(Wβ, Wγ) ∉ {∅, univ}²`, `cohortPairSubstrategy Δ z₀ Wβ Wγ ⊆ ageBasedSubstrategy Δ z₀`.
-/
theorem cohortPairSubstrategy_subset_ageBased {n : ℕ} (Δ : AgePartition n)
    (z₀ : RateMap (cohortDomain Δ) 2 1) {Wβ Wγ : Finset (Fin n)}
    (hnot : ¬ ((Wβ = ∅ ∨ Wβ = Finset.univ) ∧ (Wγ = ∅ ∨ Wγ = Finset.univ))) :
    cohortPairSubstrategy Δ z₀ Wβ Wγ ⊆ ageBasedSubstrategy Δ z₀ := fun _ hy ↦ by
  rcases (mem_cohortPairSubstrategy_iff Δ z₀ Wβ Wγ _).mp hy with ⟨a, ha, b, hb, rfl⟩
  exact (mem_ageBasedSubstrategy_iff Δ z₀ _).mpr ⟨Wβ, Wγ, a, ha, b, hb, hnot, rfl⟩

/-- Sixteen concrete cohort pairs `(Wβ, Wγ)` (0-indexed in `Fin 5`) specifying contact-reduction
cohorts `Wβ` and testing/removal cohorts `Wγ`. -/
def sixteenCohortPairs : Fin 16 → Finset (Fin 5) × Finset (Fin 5) :=
  ![({0, 1, 2}, {3, 4}), ({3, 4}, {0, 1, 2}), ({0}, {3, 4}), ({3, 4}, {0}),
    ({1}, {3, 4}), ({3, 4}, {1}), ({2}, {3, 4}), ({3, 4}, {2}),
    ({0}, {1}), ({1}, {0}), ({3}, {4}), ({4}, {3}),
    ({1}, {3}), ({3}, {1}), ({1}, {4}), ({4}, {1})]

/-- Pointwise evaluation formula for `sixteenCohortPairs`. -/
theorem sixteenCohortPairs_apply (i : Fin 16) :
    sixteenCohortPairs i =
      (![({0, 1, 2}, {3, 4}), ({3, 4}, {0, 1, 2}), ({0}, {3, 4}), ({3, 4}, {0}),
        ({1}, {3, 4}), ({3, 4}, {1}), ({2}, {3, 4}), ({3, 4}, {2}),
        ({0}, {1}), ({1}, {0}), ({3}, {4}), ({4}, {3}),
        ({1}, {3}), ({3}, {1}), ({1}, {4}), ({4}, {1})] :
        Fin 16 → Finset (Fin 5) × Finset (Fin 5)) i := by rfl

/-- All sixteen cohort pairs consist of nonempty, disjoint cohort sets. -/
theorem sixteenCohortPairs_nonempty_disjoint (i : Fin 16) :
    (sixteenCohortPairs i).1.Nonempty ∧ (sixteenCohortPairs i).2.Nonempty ∧
      Disjoint (sixteenCohortPairs i).1 (sixteenCohortPairs i).2 := by
  rw [sixteenCohortPairs_apply]; fin_cases i <;> decide

/-- None of the sixteen cohort pairs lies in `{∅, univ}²`. -/
theorem sixteenCohortPairs_not_horizontal (i : Fin 16) :
    ¬ (((sixteenCohortPairs i).1 = ∅ ∨ (sixteenCohortPairs i).1 = Finset.univ) ∧
      ((sixteenCohortPairs i).2 = ∅ ∨ (sixteenCohortPairs i).2 = Finset.univ)) := by
  rw [sixteenCohortPairs_apply]; fin_cases i <;> decide

/-- Consecutive pairs `(2k, 2k + 1)` in `sixteenCohortPairs` swap `Wβ` and `Wγ`. -/
theorem sixteenCohortPairs_swap (k : Fin 8) :
    sixteenCohortPairs ⟨2 * k.1 + 1, by omega⟩ =
      (sixteenCohortPairs ⟨2 * k.1, by omega⟩).swap := by
  simp only [sixteenCohortPairs_apply]; fin_cases k <;> decide

/-- Family of sixteen age-based substrategies induced by `sixteenCohortPairs`. -/
def sixteenAgeBasedSubstrategies (Δ : AgePartition 5) (z₀ : RateMap (cohortDomain Δ) 2 1)
    (i : Fin 16) : Set (RateMap (cohortDomain Δ) 2 1) :=
  cohortPairSubstrategy Δ z₀ (sixteenCohortPairs i).1 (sixteenCohortPairs i).2

/-- Pointwise formula for `sixteenAgeBasedSubstrategies`. -/
@[simp] theorem sixteenAgeBasedSubstrategies_apply (Δ : AgePartition 5)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (i : Fin 16) :
    sixteenAgeBasedSubstrategies Δ z₀ i =
      cohortPairSubstrategy Δ z₀ (sixteenCohortPairs i).1 (sixteenCohortPairs i).2 := by rfl

/-- Membership characterization for `sixteenAgeBasedSubstrategies`. -/
theorem mem_sixteenAgeBasedSubstrategies_iff (Δ : AgePartition 5)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (i : Fin 16) (y : RateMap (cohortDomain Δ) 2 1) :
    y ∈ sixteenAgeBasedSubstrategies Δ z₀ i ↔
      ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        y = scaleProduct
          (cohortStrategicScale Δ (sixteenCohortPairs i).1 (sixteenCohortPairs i).2 a b) z₀ := by
  rw [sixteenAgeBasedSubstrategies_apply, mem_cohortPairSubstrategy_iff]

/-- Each of the sixteen substrategies is contained in `ageBasedSubstrategy Δ z₀`. -/
theorem sixteenAgeBasedSubstrategies_subset_ageBased (Δ : AgePartition 5)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (i : Fin 16) :
    sixteenAgeBasedSubstrategies Δ z₀ i ⊆ ageBasedSubstrategy Δ z₀ :=
  cohortPairSubstrategy_subset_ageBased Δ z₀ (sixteenCohortPairs_not_horizontal i)

/-- Each of the sixteen substrategies is nonempty. -/
theorem sixteenAgeBasedSubstrategies_nonempty (Δ : AgePartition 5)
    (z₀ : RateMap (cohortDomain Δ) 2 1) (i : Fin 16) :
    (sixteenAgeBasedSubstrategies Δ z₀ i).Nonempty :=
  cohortPairSubstrategy_nonempty Δ z₀ (sixteenCohortPairs i).1 (sixteenCohortPairs i).2

/-- Under `ComponentwiseNonzero z₀`, each of the sixteen substrategies is age-based. -/
theorem sixteenAgeBasedSubstrategies_isCoordBased (Δ : AgePartition 5)
    {z₀ : RateMap (cohortDomain Δ) 2 1} (hcnz : ComponentwiseNonzero z₀) (i : Fin 16) :
    IsCoordBased z₀ (sixteenAgeBasedSubstrategies Δ z₀ i) 1 :=
  isCoordBased_of_nonempty_subset_ageBasedSubstrategy Δ hcnz
    (sixteenAgeBasedSubstrategies_subset_ageBased Δ z₀ i)
    (sixteenAgeBasedSubstrategies_nonempty Δ z₀ i)

end Papers.arxiv_2312_01517
