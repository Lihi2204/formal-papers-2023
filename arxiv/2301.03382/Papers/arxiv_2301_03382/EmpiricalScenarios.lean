module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansoor Davoodi, Ana Batista,
   Abhishek Senapati, and Justin M. Calabrese, "Personnel Scheduling and Testing Strategy
   during Pandemics: The case of COVID-19", arXiv:2301.03382 (v1),
   https://arxiv.org/abs/2301.03382v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical models, statements, and proofs formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2301_03382.SchedulingModels

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Empirical Contact Network Preprocessing, Occupancy-Band Theory, and Scenario Studies

This module formalizes the three scenario studies and structural sensitivity theory of Section 5 of
Mansoor Davoodi, Ana Batista, Abhishek Senapati, and Justin M. Calabrese, *Personnel Scheduling and
Testing Strategy during Pandemics: The case of COVID-19* (`arXiv:2301.03382v1`):
1. **Twenty-employee base case study** (Subsection 5.1): Saxony incidence background risk, Monday
   weekend risk, 20-employee vaccination profile, cross-functional sections of sizes 12 and 8, exact
   verification of Tables 1 and 2, and calibrated dominance and sensitivity across `TC ∈ {1, 2, 3}`.
2. **SocioPatterns contact preprocessing and occupancy-band theory** (Subsection 5.2): colleague
   sets, degree-normalized daily contacts, capped symmetric contact probabilities, admissibility,
   scale invariance, maximum-colleague saturation, exact lower-boundary attainment on daily
   occupancy bands `[L, U]`, and monotonicity across non-nested occupancy bands.
3. **Sparse versus dense random graphs and sublinear density scaling** (Subsection 5.3): sparse and
   dense edge distributions, mean doubling, stochastic dominance, monotone quantile coupling, and
   strict one-step sublinear contact-density scaling.

## Main declarations

- **Subsection 5.1**: `saxonyBgRisk`, `mondayWeekendRisk`, `basePessimisticBeta`, `vaccineImmunity`,
  `baseFalseNeg`, `baseCaseTransProb`, `baseCaseInitRisk`, `isUnitVec_baseCaseInitRisk`,
  `section1Finset`, `section2Finset`, `baseCaseGraph`, `baseCaseProblem`, `canonicalBaseContact`,
  `baseCaseGraph_canonicalBaseContact_isAdmissible`, `table1Presence`, `table2Presence`,
  `table2Testing`, `table1Presence_mem_model2FeasibleSet`, `table1Presence_daily_sum`,
  `table2_mem_model1FeasibleSet`, `table2Presence_daily_sum`, `table2Testing_saturated`,
  `table2_monday_home_test`, `baseCase_dominance_calibrated`, `baseCase_model1OptVal_chain`,
  `baseCase_model2OptVal_chain`, `baseCase_exists_isLeast_model1_budget_saturated`.
- **Subsection 5.2**: `IsContactCountMatrix`, `colleagueSet`, `degreeNormAvgContact`,
  `empiricalContactProb`, `empiricalContactProb_eq_ite_of_nonempty`,
  `empiricalContactProb_eq_min_max`, `isAdmissible_empiricalContactProb`,
  `empiricalContactProb_smul_pos`, `exists_colleague_empiricalContactProb_eq_one`,
  `socioPatternsWitnessCounts`, `socioPatternsWitnessCounts_def`,
  `socioPatternsWitness_isAdmissible_and_nontrivial`,
  `occupancyBandProblem`, `occupancyBandProblem_model2FeasibleSet_nonempty`,
  `exists_isLeast_model1_occupancyBand_lower_boundary`,
  `exists_isLeast_model2_occupancyBand_lower_boundary`, `model1OptVal_occupancyBand_mono`,
  `model2OptVal_occupancyBand_mono`.
- **Subsection 5.3**: `sparseEdgeExpectation`, `denseEdgeExpectation`,
  `denseEdgeExpectation_id_eq_two_mul`, `sparseEdgeExpectation_le_denseEdgeExpectation`,
  `sparseEdgeQuantile`, `denseEdgeQuantile`, `sparseEdgeQuantile_le_denseEdgeQuantile`,
  `coupledSparseGraph`, `coupledDenseGraph`, `coupledGraphs_isAdmissible_and_contactProb_le`,
  `model1OptVal_coupledSparse_le_coupledDense`, `model2OptVal_coupledSparse_le_coupledDense`,
  `scaleContactProb`, `scheduledUpdateStep_scaleContactProb_le`,
  `scheduledUpdateStep_scaleContactProb_lt`, `scheduledUpdateStep_double_contactProb_lt`,
  `coupledGraphs_and_sublinear_double_witness`.

## Source correspondence

- `template.tex` Section 5:
  - Subsection 5.1 (, Tables  and
    , lines 486–592): `saxonyBgRisk`, `mondayWeekendRisk`,
    `baseCaseProblem`, `table1Presence`, `table2Presence`, `table2Testing`, and dominance chains.
  - Subsection 5.2 (Table , lines 595–659): `empiricalContactProb`,
    `occupancyBandProblem`, lower-boundary attainment, and non-nested band monotonicity.
  - Subsection 5.3 (Tables  and ,
    lines 662–705): `sparseEdgeExpectation`, `denseEdgeExpectation`, `coupledSparseGraph`,
    `coupledDenseGraph`, `scaleContactProb`, and one-step sublinear contact-density scaling.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_03382

private lemma unit_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

/-! ### 1. Twenty-employee base case study and empirical schedule verification -/

/-- Daily background infection risk `(1 / 7) * (300 / 100000)` from Saxony 7-day incidence `300`. -/
noncomputable def saxonyBgRisk : ℝ := (1 / 7) * (300 / 100000)
/-- Definitional expansion of `saxonyBgRisk`. -/
theorem saxonyBgRisk_def : saxonyBgRisk = (1 / 7) * (300 / 100000) := rfl
/-- Exact reduced rational value `3 / 7000` of `saxonyBgRisk`. -/
theorem saxonyBgRisk_eq : saxonyBgRisk = 3 / 7000 := by norm_num [saxonyBgRisk_def]
/-- Unvaccinated Monday morning infection risk `weekendRisk saxonyBgRisk` after a weekend. -/
noncomputable def mondayWeekendRisk : ℝ := weekendRisk saxonyBgRisk
/-- Definitional expansion of `mondayWeekendRisk`. -/
theorem mondayWeekendRisk_def : mondayWeekendRisk = weekendRisk saxonyBgRisk := rfl
/-- Strict positivity of `mondayWeekendRisk`. -/
theorem mondayWeekendRisk_pos : 0 < mondayWeekendRisk := by
  rw [mondayWeekendRisk_def, weekendRisk_def, saxonyBgRisk_eq]; norm_num
/-- Strict upper bound `mondayWeekendRisk < 1`. -/
theorem mondayWeekendRisk_lt_one : mondayWeekendRisk < 1 :=
  weekendRisk_lt_one (by rw [saxonyBgRisk_eq]; norm_num)
/-- Baseline unvaccinated per-contact disease transmission probability `β = 1 / 10`. -/
noncomputable def basePessimisticBeta : ℝ := 1 / 10
/-- Definitional expansion of `basePessimisticBeta`. -/
theorem basePessimisticBeta_def : basePessimisticBeta = 1 / 10 := rfl
/-- Full-vaccination immunity fraction `85 / 100` (`85%` reduction in susceptibility). -/
noncomputable def vaccineImmunity : ℝ := 85 / 100
/-- Definitional expansion of `vaccineImmunity`. -/
theorem vaccineImmunity_def : vaccineImmunity = 85 / 100 := rfl
/-- Baseline diagnostic test false-negative probability `FN = 1 / 5` (`0.2`). -/
noncomputable def baseFalseNeg : ℝ := 1 / 5
/-- Definitional expansion of `baseFalseNeg`. -/
theorem baseFalseNeg_def : baseFalseNeg = 1 / 5 := rfl

/-- Per-contact susceptibility vector for the 20-employee base case: 0-indexed employee `14`
(1-indexed employee 15) is unvaccinated (`basePessimisticBeta`) and all others are vaccinated. -/
noncomputable def baseCaseTransProb (i : Fin 20) : ℝ :=
  if i = 14 then basePessimisticBeta else vaccinatedRate basePessimisticBeta vaccineImmunity
/-- Definitional expansion of `baseCaseTransProb`. -/
theorem baseCaseTransProb_def : baseCaseTransProb = fun i : Fin 20 ↦
    if i = 14 then basePessimisticBeta else vaccinatedRate basePessimisticBeta vaccineImmunity :=
  rfl
/-- Coordinate evaluation of `baseCaseTransProb`. -/
@[simp, grind =] theorem baseCaseTransProb_apply (i : Fin 20) : baseCaseTransProb i =
    if i = 14 then basePessimisticBeta else vaccinatedRate basePessimisticBeta vaccineImmunity :=
  rfl
/-- `baseCaseTransProb` lies in the unit hypercube `[0, 1]^20`. -/
theorem isUnitVec_baseCaseTransProb : IsUnitVec baseCaseTransProb := by
  rw [isUnitVec_iff]; intro i; rw [baseCaseTransProb_apply]; split_ifs <;>
    norm_num [vaccinatedRate_def, basePessimisticBeta_def, vaccineImmunity_def]

/-- Initial Monday infection risk vector `PI^0` for the 20-employee base case: employee `14` has
`mondayWeekendRisk` and all other 19 employees have `vaccinatedRate mondayWeekendRisk` at
`vaccineImmunity`. -/
noncomputable def baseCaseInitRisk (i : Fin 20) : ℝ :=
  if i = 14 then mondayWeekendRisk else vaccinatedRate mondayWeekendRisk vaccineImmunity
/-- Definitional expansion of `baseCaseInitRisk`. -/
theorem baseCaseInitRisk_def : baseCaseInitRisk = fun i : Fin 20 ↦
    if i = 14 then mondayWeekendRisk else vaccinatedRate mondayWeekendRisk vaccineImmunity := rfl
/-- Coordinate evaluation of `baseCaseInitRisk`. -/
@[simp, grind =] theorem baseCaseInitRisk_apply (i : Fin 20) : baseCaseInitRisk i =
    if i = 14 then mondayWeekendRisk else vaccinatedRate mondayWeekendRisk vaccineImmunity := rfl
/-- Every employee in the 20-employee base case has strictly positive initial Monday risk. -/
theorem baseCaseInitRisk_pos (i : Fin 20) : 0 < baseCaseInitRisk i := by
  rw [baseCaseInitRisk_apply]; split_ifs
  · exact mondayWeekendRisk_pos
  · norm_num [vaccinatedRate_def, mondayWeekendRisk_def, weekendRisk_def, saxonyBgRisk_eq,
      vaccineImmunity_def]
/-- Every employee in the 20-employee base case has initial Monday risk strictly below `1`. -/
theorem baseCaseInitRisk_lt_one (i : Fin 20) : baseCaseInitRisk i < 1 := by
  rw [baseCaseInitRisk_apply]; split_ifs
  · exact mondayWeekendRisk_lt_one
  · norm_num [vaccinatedRate_def, mondayWeekendRisk_def, weekendRisk_def, saxonyBgRisk_eq,
      vaccineImmunity_def]
/-- `baseCaseInitRisk` belongs to `[0, 1]^20`. -/
theorem isUnitVec_baseCaseInitRisk : IsUnitVec baseCaseInitRisk :=
  isUnitVec_iff.mpr fun i ↦ ⟨(baseCaseInitRisk_pos i).le, (baseCaseInitRisk_lt_one i).le⟩

/-- First cross-functional section consisting of the first 12 employees (`i.1 < 12`). -/
def section1Finset : Finset (Fin 20) := Finset.univ.filter fun i : Fin 20 ↦ i.1 < 12
/-- Definitional expansion of `section1Finset`. -/
theorem section1Finset_def : section1Finset = Finset.univ.filter fun i : Fin 20 ↦ i.1 < 12 := rfl
/-- Membership criterion for `section1Finset`. -/
@[simp, grind =] theorem mem_section1Finset {i : Fin 20} : i ∈ section1Finset ↔ i.1 < 12 := by
  simp [section1Finset_def]
/-- `section1Finset` contains exactly `12` employees. -/
theorem card_section1Finset : section1Finset.card = 12 := by decide
/-- Second cross-functional section consisting of the remaining 8 employees (`12 ≤ i.1`). -/
def section2Finset : Finset (Fin 20) := Finset.univ.filter fun i : Fin 20 ↦ 12 ≤ i.1
/-- Definitional expansion of `section2Finset`. -/
theorem section2Finset_def : section2Finset = Finset.univ.filter fun i : Fin 20 ↦ 12 ≤ i.1 := rfl
/-- Membership criterion for `section2Finset`. -/
@[simp, grind =] theorem mem_section2Finset {i : Fin 20} : i ∈ section2Finset ↔ 12 ≤ i.1 := by
  simp [section2Finset_def]
/-- `section2Finset` contains exactly `8` employees. -/
theorem card_section2Finset : section2Finset.card = 8 := by decide
/-- `section1Finset` and `section2Finset` are disjoint. -/
theorem disjoint_section1Finset_section2Finset : Disjoint section1Finset section2Finset := by
  decide
/-- `section1Finset` and `section2Finset` partition all 20 employees. -/
theorem section1Finset_union_section2Finset : section1Finset ∪ section2Finset = Finset.univ := by
  decide

/-- Base-case 20-employee workplace contact network parameterized by pairwise contact matrix
`contact`, paired with `baseCaseTransProb`, `baseFalseNeg`, and `saxonyBgRisk`. -/
noncomputable def baseCaseGraph (contact : Fin 20 → Fin 20 → ℝ) : WorkplaceGraph 20 :=
  ⟨contact, baseCaseTransProb, baseFalseNeg, saxonyBgRisk⟩
/-- Definitional expansion of `baseCaseGraph`. -/
theorem baseCaseGraph_def (contact : Fin 20 → Fin 20 → ℝ) :
    baseCaseGraph contact = ⟨contact, baseCaseTransProb, baseFalseNeg, saxonyBgRisk⟩ := rfl
/-- Five-day, 20-employee base-case scheduling problem encoding: (i) `minDays = 2`, (ii) daily
total occupancy in `[10, 15]`, and (iii) section minimums `4` in Section 1 and `3` in Section 2. -/
noncomputable def baseCaseProblem (contact : Fin 20 → Fin 20 → ℝ) : SchedulingProblem 5 20 :=
  ⟨baseCaseGraph contact, baseCaseInitRisk,
    [⟨Finset.univ, 10⟩, ⟨section1Finset, 4⟩, ⟨section2Finset, 3⟩], [⟨Finset.univ, 15⟩], fun _ ↦ 2⟩
/-- Definitional expansion of `baseCaseProblem`. -/
theorem baseCaseProblem_def (contact : Fin 20 → Fin 20 → ℝ) : baseCaseProblem contact =
    ⟨baseCaseGraph contact, baseCaseInitRisk, [⟨Finset.univ, 10⟩, ⟨section1Finset, 4⟩,
      ⟨section2Finset, 3⟩], [⟨Finset.univ, 15⟩], fun _ ↦ 2⟩ := rfl
/-- Concrete two-section pairwise contact matrix on 20 employees assigning within-section contact
probability `1 / 5`, cross-section contact probability `1 / 10`, and zero self-contact. -/
noncomputable def canonicalBaseContact (i j : Fin 20) : ℝ :=
  if i = j then 0 else if (i.1 < 12 ↔ j.1 < 12) then 1 / 5 else 1 / 10
/-- Definitional expansion of `canonicalBaseContact`. -/
theorem canonicalBaseContact_def (i j : Fin 20) : canonicalBaseContact i j =
    if i = j then 0 else if (i.1 < 12 ↔ j.1 < 12) then 1 / 5 else 1 / 10 := rfl
/-- `baseCaseGraph canonicalBaseContact` satisfies every standing admissibility condition. -/
theorem baseCaseGraph_canonicalBaseContact_isAdmissible :
    (baseCaseGraph canonicalBaseContact).IsAdmissible := by
  rw [WorkplaceGraph.isAdmissible_iff, baseCaseGraph_def]
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [canonicalBaseContact_def],
    fun i j ↦ by simp only [canonicalBaseContact_def, eq_comm, iff_comm],
    isUnitVec_iff.mp isUnitVec_baseCaseTransProb, by norm_num [baseFalseNeg_def],
    by norm_num [saxonyBgRisk_eq]⟩
  dsimp only; rw [canonicalBaseContact_def]; split_ifs <;> norm_num

/-- Exact Boolean transcription of the 5-day × 20-employee Model 2 presence schedule in Table 1
(`d : Fin 5` indexes Monday..Friday; `i : Fin 20` indexes employees `1`..`20`). -/
def table1PresenceBool (d : Fin 5) (i : Fin 20) : Bool :=
  let T := true; let F := false
  (![![T, F, T, T, F], ![T, F, T, T, F], ![F, T, F, F, T], ![T, F, F, F, T], ![F, T, F, F, T],
     ![F, T, F, F, T], ![F, T, T, T, F], ![T, F, F, T, T], ![T, F, T, T, F], ![F, T, T, T, F],
     ![T, F, T, T, F], ![F, T, F, F, T], ![T, F, F, F, T], ![F, T, T, T, F], ![F, F, T, T, F],
     ![T, T, T, F, F], ![T, F, T, T, F], ![F, T, F, F, T], ![F, T, F, F, T], ![T, F, F, F, T]] :
    Fin 20 → Fin 5 → Bool) i d
/-- Real `0`/`1` presence matrix corresponding to Table 1 (`table1PresenceBool`). -/
def table1Presence : Fin 5 → Fin 20 → ℝ := boolScheduleToReal table1PresenceBool
/-- Definitional expansion of `table1Presence`. -/
theorem table1Presence_def : table1Presence = boolScheduleToReal table1PresenceBool := rfl
/-- Entrywise evaluation of `table1Presence`. -/
@[simp, grind =] theorem table1Presence_apply (d : Fin 5) (i : Fin 20) :
    table1Presence d i = if table1PresenceBool d i then 1 else 0 := rfl

/-- Exact Boolean transcription of the 5-day × 20-employee Model 1 presence schedule (left digits)
in Table 2 (`d : Fin 5` indexes Monday..Friday; `i : Fin 20` indexes employees `1`..`20`). -/
def table2PresenceBool (d : Fin 5) (i : Fin 20) : Bool :=
  let T := true; let F := false
  (![![F, T, T, T, F], ![F, T, T, T, F], ![F, T, T, T, F], ![T, F, F, T, T], ![T, F, F, F, T],
     ![T, T, F, F, F], ![T, F, F, T, T], ![T, F, F, F, T], ![F, T, F, T, T], ![F, T, F, F, T],
     ![F, T, F, T, T], ![T, F, T, T, F], ![F, T, T, F, F], ![T, F, F, T, T], ![F, F, T, T, F],
     ![F, T, T, T, T], ![T, F, T, F, F], ![T, F, T, F, F], ![T, F, F, F, T], ![F, T, T, F, F]] :
    Fin 20 → Fin 5 → Bool) i d
/-- Exact Boolean transcription of the 5-day × 20-employee Model 1 testing schedule (right digits)
in Table 2 (`d : Fin 5` indexes Monday..Friday; `i : Fin 20` indexes employees `1`..`20`). -/
def table2TestingBool (d : Fin 5) (i : Fin 20) : Bool :=
  let T := true; let F := false
  (![![T, F, F, T, F], ![T, F, F, T, F], ![T, F, F, T, F], ![T, T, F, F, F], ![F, T, T, F, F],
     ![F, T, F, F, T], ![F, T, T, F, F], ![T, T, F, F, F], ![T, F, T, F, F], ![T, F, T, F, F],
     ![T, F, T, F, F], ![T, T, F, F, F], ![T, F, T, F, F], ![F, T, T, F, F], ![F, T, T, F, F],
     ![T, F, T, F, F], ![T, T, F, F, F], ![F, T, T, F, F], ![F, F, T, T, F], ![T, T, F, F, F]] :
    Fin 20 → Fin 5 → Bool) i d
/-- Real `0`/`1` presence matrix corresponding to Table 2 (`table2PresenceBool`). -/
def table2Presence : Fin 5 → Fin 20 → ℝ := boolScheduleToReal table2PresenceBool
/-- Definitional expansion of `table2Presence`. -/
theorem table2Presence_def : table2Presence = boolScheduleToReal table2PresenceBool := rfl
/-- Entrywise evaluation of `table2Presence`. -/
@[simp, grind =] theorem table2Presence_apply (d : Fin 5) (i : Fin 20) :
    table2Presence d i = if table2PresenceBool d i then 1 else 0 := rfl
/-- Real `0`/`1` testing matrix corresponding to Table 2 (`table2TestingBool`). -/
def table2Testing : Fin 5 → Fin 20 → ℝ := boolScheduleToReal table2TestingBool
/-- Definitional expansion of `table2Testing`. -/
theorem table2Testing_def : table2Testing = boolScheduleToReal table2TestingBool := rfl
/-- Entrywise evaluation of `table2Testing`. -/
@[simp, grind =] theorem table2Testing_apply (d : Fin 5) (i : Fin 20) :
    table2Testing d i = if table2TestingBool d i then 1 else 0 := rfl

private lemma sum_boolScheduleToReal_row {D n : ℕ} (b : Fin D → Fin n → Bool)
    (s : Finset (Fin n)) (d : Fin D) :
    ∑ i ∈ s, boolScheduleToReal b d i = ((s.filter fun i ↦ b d i).card : ℝ) := by
  simp only [boolScheduleToReal_apply, Finset.sum_boole]

private lemma sum_boolScheduleToReal_col {D n : ℕ} (b : Fin D → Fin n → Bool) (i : Fin n) :
    ∑ d : Fin D, boolScheduleToReal b d i =
      (((Finset.univ : Finset (Fin D)).filter fun d ↦ b d i).card : ℝ) := by
  simp only [boolScheduleToReal_apply, Finset.sum_boole]

private lemma isFeasiblePresence_baseCaseProblem_of_bool (contact : Fin 20 → Fin 20 → ℝ)
    (b : Fin 5 → Fin 20 → Bool)
    (hmin_tot : ∀ d : Fin 5, 10 ≤ (Finset.univ.filter fun i ↦ b d i).card)
    (hsec1 : ∀ d : Fin 5, 4 ≤ (section1Finset.filter fun i ↦ b d i).card)
    (hsec2 : ∀ d : Fin 5, 3 ≤ (section2Finset.filter fun i ↦ b d i).card)
    (hroom : ∀ d : Fin 5, (Finset.univ.filter fun i ↦ b d i).card ≤ 15)
    (hdays : ∀ i : Fin 20, 2 ≤ ((Finset.univ : Finset (Fin 5)).filter fun d ↦ b d i).card) :
    (baseCaseProblem contact).IsFeasiblePresence (boolScheduleToReal b) := by
  rw [SchedulingProblem.isFeasiblePresence_iff, baseCaseProblem_def]
  refine ⟨isBinarySchedule_boolScheduleToReal b, ?_, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      · rw [meetsTaskRequirement_iff]; intro d
        rw [sum_boolScheduleToReal_row]; exact Nat.cast_le.mpr (by solve_by_elim)
  · intro l hl; simp only [List.mem_singleton] at hl; subst hl
    rw [meetsRoomLimit_iff]; intro d
    rw [sum_boolScheduleToReal_row]; exact Nat.cast_le.mpr (hroom d)
  · rw [meetsMinPresence_iff]; intro i
    rw [sum_boolScheduleToReal_col]; exact Nat.cast_le.mpr (hdays i)

/-- `table1Presence` is a feasible Model 2 presence schedule for `baseCaseProblem contact` for
every contact matrix `contact`. -/
theorem table1Presence_mem_model2FeasibleSet (contact : Fin 20 → Fin 20 → ℝ) :
    table1Presence ∈ model2FeasibleSet (baseCaseProblem contact) := by
  rw [mem_model2FeasibleSet, isModel2Feasible_iff, table1Presence_def]
  exact isFeasiblePresence_baseCaseProblem_of_bool contact table1PresenceBool
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Every working day Monday through Friday in Table 1 has exactly `10` on-site employees. -/
theorem table1Presence_daily_sum (d : Fin 5) : ∑ i : Fin 20, table1Presence d i = 10 := by
  rw [table1Presence_def, sum_boolScheduleToReal_row]
  have hcard : (Finset.univ.filter fun i : Fin 20 ↦ table1PresenceBool d i).card = 10 := by
    revert d; decide
  simp [hcard]
/-- `(table2Presence, table2Testing)` is a feasible Model 1 schedule pair for
`baseCaseProblem contact` under weekly budget `TC = 2` tests per employee for every `contact`. -/
theorem table2_mem_model1FeasibleSet (contact : Fin 20 → Fin 20 → ℝ) :
    (table2Presence, table2Testing) ∈ model1FeasibleSet (baseCaseProblem contact) (fun _ ↦ 2) := by
  rw [mem_model1FeasibleSet, isModel1Feasible_iff, table2Presence_def]
  refine ⟨isFeasiblePresence_baseCaseProblem_of_bool contact table2PresenceBool
      (by decide) (by decide) (by decide) (by decide) (by decide),
    isBinarySchedule_boolScheduleToReal table2TestingBool, ?_⟩
  rw [meetsTestCapacity_iff, table2Testing_def]; intro i; rw [sum_boolScheduleToReal_col]
  have hle : ((Finset.univ : Finset (Fin 5)).filter fun d ↦ table2TestingBool d i).card ≤ 2 := by
    revert i; decide
  exact Nat.cast_le.mpr hle
/-- Daily on-site headcounts of Table 2 equal `![10, 10, 10, 11, 10]` (`11` on Thursday). -/
theorem table2Presence_daily_sum (d : Fin 5) :
    ∑ i : Fin 20, table2Presence d i = (![10, 10, 10, 11, 10] : Fin 5 → ℝ) d := by
  rw [table2Presence_def, sum_boolScheduleToReal_row]
  have hcard : ∀ k : Fin 5, (Finset.univ.filter fun i : Fin 20 ↦ table2PresenceBool k i).card =
      (![10, 10, 10, 11, 10] : Fin 5 → ℕ) k := by decide
  rw [hcard d]; match d with | 0 | 1 | 2 | 3 | 4 => norm_num
/-- Every one of the 20 employees exhausts the full weekly budget of `2` tests in Table 2. -/
theorem table2Testing_saturated (i : Fin 20) : ∑ d : Fin 5, table2Testing d i = 2 := by
  rw [table2Testing_def, sum_boolScheduleToReal_col]
  have hcard : ((Finset.univ : Finset (Fin 5)).filter fun d ↦ table2TestingBool d i).card = 2 := by
    revert i; decide
  simp [hcard]
/-- In Table 2, employee `0` (1-indexed employee 1) stays home on Monday (`d = 0`) while testing. -/
theorem table2_monday_home_test : table2Presence 0 0 = 0 ∧ table2Testing 0 0 = 1 := by
  have hp : table2PresenceBool 0 0 = false := by decide
  have ht : table2TestingBool 0 0 = true := by decide
  simp [table2Presence_apply, table2Testing_apply, hp, ht]

/-- `model2FeasibleSet (baseCaseProblem contact)` is nonempty for every contact matrix `contact`. -/
theorem baseCaseProblem_model2FeasibleSet_nonempty (contact : Fin 20 → Fin 20 → ℝ) :
    (model2FeasibleSet (baseCaseProblem contact)).Nonempty :=
  ⟨table1Presence, table1Presence_mem_model2FeasibleSet contact⟩
/-- On `baseCaseProblem canonicalBaseContact`, Model 1 with uniform weekly budget `tc ≤ 5` achieves
optimal expected infection risk at most that of Model 2 at daily probability `tc / 5`. -/
theorem baseCase_model1OptVal_le_model2OptVal {tc : ℕ} (htc : tc ≤ 5) :
    model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ tc) ≤
      model2OptVal (baseCaseProblem canonicalBaseContact) ((tc : ℝ) / 5) := by
  simpa using model1OptVal_le_model2OptVal (baseCaseProblem canonicalBaseContact) (by decide) htc
    baseCaseGraph_canonicalBaseContact_isAdmissible.isProbBounded isUnitVec_baseCaseInitRisk
    (baseCaseProblem_model2FeasibleSet_nonempty canonicalBaseContact)
/-- Calibrated Model 1 ≤ Model 2 dominance across `TC = 1, 2, 3` paired with `prTest = 1/5, 2/5,
3/5` (`0.2, 0.4, 0.6`). -/
theorem baseCase_dominance_calibrated :
    model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 1) ≤
      model2OptVal (baseCaseProblem canonicalBaseContact) (1 / 5) ∧
    model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 2) ≤
      model2OptVal (baseCaseProblem canonicalBaseContact) (2 / 5) ∧
    model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 3) ≤
      model2OptVal (baseCaseProblem canonicalBaseContact) (3 / 5) :=
  ⟨by simpa using baseCase_model1OptVal_le_model2OptVal (tc := 1) (by decide),
    by simpa using baseCase_model1OptVal_le_model2OptVal (tc := 2) (by decide),
    by simpa using baseCase_model1OptVal_le_model2OptVal (tc := 3) (by decide)⟩
/-- Monotone decrease of `model1OptVal` on `baseCaseProblem canonicalBaseContact` across weekly
test budgets `TC = 1, 2, 3`. -/
theorem baseCase_model1OptVal_chain :
    model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 3) ≤
      model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 2) ∧
    model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 2) ≤
      model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ 1) :=
  have hfeas := baseCaseProblem_model2FeasibleSet_nonempty canonicalBaseContact
  ⟨model1OptVal_anti_testCap _ (fun _ ↦ Nat.le_succ 2) hfeas,
    model1OptVal_anti_testCap _ (fun _ ↦ Nat.le_succ 1) hfeas⟩
/-- Monotone decrease of `model2OptVal` on `baseCaseProblem canonicalBaseContact` across daily
random testing probabilities `1/5, 2/5, 3/5` (`0.2, 0.4, 0.6`). -/
theorem baseCase_model2OptVal_chain :
    model2OptVal (baseCaseProblem canonicalBaseContact) (3 / 5) ≤
      model2OptVal (baseCaseProblem canonicalBaseContact) (2 / 5) ∧
    model2OptVal (baseCaseProblem canonicalBaseContact) (2 / 5) ≤
      model2OptVal (baseCaseProblem canonicalBaseContact) (1 / 5) :=
  have hG := baseCaseGraph_canonicalBaseContact_isAdmissible.isProbBounded
  have hfeas := baseCaseProblem_model2FeasibleSet_nonempty canonicalBaseContact
  ⟨model2OptVal_anti_prTest _ (by norm_num) (by norm_num) (by norm_num)
      hG isUnitVec_baseCaseInitRisk hfeas,
    model2OptVal_anti_prTest _ (by norm_num) (by norm_num) (by norm_num)
      hG isUnitVec_baseCaseInitRisk hfeas⟩
/-- For every weekly test budget `tc ≤ 5`, `baseCaseProblem canonicalBaseContact` admits a global
Model 1 minimizer `(x⋆, t⋆)` exhausting all `tc` tests for every employee. -/
theorem baseCase_exists_isLeast_model1_budget_saturated {tc : ℕ} (htc : tc ≤ 5) :
    ∃ xt ∈ model1FeasibleSet (baseCaseProblem canonicalBaseContact) (fun _ ↦ tc),
      (∀ i : Fin 20, ∑ d : Fin 5, xt.2 d i = (tc : ℝ)) ∧
      model1Objective (baseCaseProblem canonicalBaseContact) xt =
        model1OptVal (baseCaseProblem canonicalBaseContact) (fun _ ↦ tc) ∧
      IsLeast (model1Objective (baseCaseProblem canonicalBaseContact) ''
        model1FeasibleSet (baseCaseProblem canonicalBaseContact) (fun _ ↦ tc))
        (model1Objective (baseCaseProblem canonicalBaseContact) xt) :=
  exists_isLeast_model1_budget_saturated (baseCaseProblem canonicalBaseContact) (fun _ ↦ tc)
    baseCaseGraph_canonicalBaseContact_isAdmissible.isProbBounded isUnitVec_baseCaseInitRisk
    (fun _ ↦ htc) (baseCaseProblem_model2FeasibleSet_nonempty canonicalBaseContact)

/-! ### 2. SocioPatterns contact preprocessing and occupancy-band theory -/

section SocioPatterns
variable {n : ℕ}

/-- Structural assumptions on an empirical daily average contact-count matrix `C` (`c_{ij}`):
nonnegative entries, zero diagonal (`c_{ii} = 0`), and symmetry (`c_{ij} = c_{ji}`). -/
def IsContactCountMatrix (C : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j) ∧ (∀ i, C i i = 0) ∧ (∀ i j, C i j = C j i)
/-- Definitional expansion of `IsContactCountMatrix`. -/
theorem isContactCountMatrix_def (C : Fin n → Fin n → ℝ) : IsContactCountMatrix C =
    ((∀ i j, 0 ≤ C i j) ∧ (∀ i, C i i = 0) ∧ (∀ i j, C i j = C j i)) := rfl
/-- Equivalence form of `IsContactCountMatrix`. -/
@[simp, grind =] theorem isContactCountMatrix_iff {C : Fin n → Fin n → ℝ} :
    IsContactCountMatrix C ↔
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, C i i = 0) ∧ (∀ i j, C i j = C j i) := Iff.rfl
/-- Finite set `{j : Fin n | 0 < C i j}` of colleagues with strictly positive contact count. -/
noncomputable def colleagueSet (C : Fin n → Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ 0 < C i j) (Classical.decPred _) Finset.univ
/-- Membership criterion for `colleagueSet`. -/
@[simp, grind =] theorem mem_colleagueSet {C : Fin n → Fin n → ℝ} {i j : Fin n} :
    j ∈ colleagueSet C i ↔ 0 < C i j := by simp [colleagueSet]
/-- Extensional characterization of `colleagueSet`. -/
theorem colleagueSet_def (C : Fin n → Fin n → ℝ) (i : Fin n) :
    ∀ j : Fin n, j ∈ colleagueSet C i ↔ 0 < C i j := fun _ ↦ mem_colleagueSet
/-- Degree-normalized average daily contacts `d_i = (∑_j C i j) / |colleagueSet C i|`. -/
noncomputable def degreeNormAvgContact (C : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, C i j) / ((colleagueSet C i).card : ℝ)
/-- Definitional expansion of `degreeNormAvgContact`. -/
theorem degreeNormAvgContact_def (C : Fin n → Fin n → ℝ) (i : Fin n) :
    degreeNormAvgContact C i = (∑ j : Fin n, C i j) / ((colleagueSet C i).card : ℝ) := rfl
/-- Preprocessed pairwise contact probability `p_{ij}` derived from daily contact counts `C`:
`0` when `C i j ≤ 0`, `1` when `C i j / d_i ≥ 1` or `C i j / d_j ≥ 1`, and
`max (C i j / d_i) (C i j / d_j)` otherwise. -/
noncomputable def empiricalContactProb (C : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if C i j ≤ 0 then 0
  else if 1 ≤ C i j / degreeNormAvgContact C i ∨ 1 ≤ C i j / degreeNormAvgContact C j then 1
  else max (C i j / degreeNormAvgContact C i) (C i j / degreeNormAvgContact C j)
/-- Definitional expansion of `empiricalContactProb`. -/
theorem empiricalContactProb_def (C : Fin n → Fin n → ℝ) (i j : Fin n) :
    empiricalContactProb C i j = if C i j ≤ 0 then 0
      else if 1 ≤ C i j / degreeNormAvgContact C i ∨ 1 ≤ C i j / degreeNormAvgContact C j then 1
      else max (C i j / degreeNormAvgContact C i) (C i j / degreeNormAvgContact C j) := rfl

private lemma sum_eq_sum_colleagueSet {C : Fin n → Fin n → ℝ} (hC : IsContactCountMatrix C)
    (i : Fin n) : ∑ j : Fin n, C i j = ∑ j ∈ colleagueSet C i, C i j := by
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_colleagueSet, not_lt] at hj; exact le_antisymm hj (hC.1 i j)

/-- Every non-isolated employee `(colleagueSet C i).Nonempty` under `IsContactCountMatrix C` has
`0 < degreeNormAvgContact C i`. -/
theorem degreeNormAvgContact_pos_of_nonempty {C : Fin n → Fin n → ℝ} (hC : IsContactCountMatrix C)
    {i : Fin n} (hne : (colleagueSet C i).Nonempty) : 0 < degreeNormAvgContact C i := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hsum_pos : 0 < ∑ j : Fin n, C i j := lt_of_lt_of_le (mem_colleagueSet.mp hj₀)
    (Finset.single_le_sum (fun j _ ↦ hC.1 i j) (Finset.mem_univ j₀))
  rw [degreeNormAvgContact_def]
  exact div_pos hsum_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩))
/-- Whenever `IsContactCountMatrix C` and `0 < C i j`, both `colleagueSet C i` and
`colleagueSet C j` are nonempty and both degree-normalized averages are strictly positive. -/
theorem colleagueSet_nonempty_and_degreeNormAvgContact_pos {C : Fin n → Fin n → ℝ}
    (hC : IsContactCountMatrix C) {i j : Fin n} (hpos : 0 < C i j) :
    (colleagueSet C i).Nonempty ∧ (colleagueSet C j).Nonempty ∧
      0 < degreeNormAvgContact C i ∧ 0 < degreeNormAvgContact C j := by
  have hi : (colleagueSet C i).Nonempty := ⟨j, mem_colleagueSet.mpr hpos⟩
  have hj : (colleagueSet C j).Nonempty := ⟨i, mem_colleagueSet.mpr (hC.2.2 i j ▸ hpos)⟩
  exact ⟨hi, hj, degreeNormAvgContact_pos_of_nonempty hC hi,
    degreeNormAvgContact_pos_of_nonempty hC hj⟩
/-- For non-isolated employees `i` and `j` under `IsContactCountMatrix C`, both denominators
`degreeNormAvgContact C i` and `degreeNormAvgContact C j` are strictly positive and
`empiricalContactProb C i j` coincides with the paper's displayed two-branch formula. -/
theorem empiricalContactProb_eq_ite_of_nonempty {C : Fin n → Fin n → ℝ}
    (hC : IsContactCountMatrix C) {i j : Fin n}
    (hi : (colleagueSet C i).Nonempty) (hj : (colleagueSet C j).Nonempty) :
    0 < degreeNormAvgContact C i ∧ 0 < degreeNormAvgContact C j ∧
    empiricalContactProb C i j =
      if 1 ≤ C i j / degreeNormAvgContact C i ∨ 1 ≤ C i j / degreeNormAvgContact C j then 1
      else max (C i j / degreeNormAvgContact C i) (C i j / degreeNormAvgContact C j) := by
  refine ⟨degreeNormAvgContact_pos_of_nonempty hC hi, degreeNormAvgContact_pos_of_nonempty hC hj,
    ?_⟩
  rw [empiricalContactProb_def]
  rcases (hC.1 i j).eq_or_lt with hzero | hpos <;> [simp [← hzero]; simp [not_le.mpr hpos]]
/-- Under `IsContactCountMatrix C`, `empiricalContactProb C i j` equals the capped maximum
`min 1 (max (C i j / degreeNormAvgContact C i) (C i j / degreeNormAvgContact C j))`. -/
theorem empiricalContactProb_eq_min_max {C : Fin n → Fin n → ℝ}
    (hC : IsContactCountMatrix C) (i j : Fin n) : empiricalContactProb C i j =
      min 1 (max (C i j / degreeNormAvgContact C i) (C i j / degreeNormAvgContact C j)) := by
  rw [empiricalContactProb_def]
  rcases (hC.1 i j).eq_or_lt with hzero | hpos
  · simp [← hzero]
  · simp only [not_le.mpr hpos, ↓reduceIte, ← le_max_iff]; split_ifs with hle
    · exact (min_eq_left hle).symm
    · exact (min_eq_right (le_of_not_ge hle)).symm
/-- Full admissibility: for any `IsContactCountMatrix C` and valid `[0, 1]` disease parameters,
`⟨empiricalContactProb C, transProb, falseNeg, bgRisk⟩` satisfies `WorkplaceGraph.IsAdmissible`. -/
theorem isAdmissible_empiricalContactProb {C : Fin n → Fin n → ℝ} (hC : IsContactCountMatrix C)
    {transProb : Fin n → ℝ} {falseNeg bgRisk : ℝ}
    (htr : ∀ i, 0 ≤ transProb i ∧ transProb i ≤ 1)
    (hfn : 0 ≤ falseNeg ∧ falseNeg ≤ 1) (hbr : 0 ≤ bgRisk ∧ bgRisk ≤ 1) :
    (⟨empiricalContactProb C, transProb, falseNeg, bgRisk⟩ : WorkplaceGraph n).IsAdmissible := by
  rw [WorkplaceGraph.isAdmissible_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [empiricalContactProb_def, hC.2.1 i], fun i j ↦ ?_,
    htr, hfn, hbr⟩
  · dsimp only; rw [empiricalContactProb_def]; split_ifs with hle hcap
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have hpos : 0 < C i j := not_le.mp hle
      obtain ⟨_, _, hdi, _⟩ := colleagueSet_nonempty_and_degreeNormAvgContact_pos hC hpos
      push Not at hcap
      exact ⟨le_max_of_le_left (div_nonneg hpos.le hdi.le), max_le hcap.1.le hcap.2.le⟩
  · simp only [empiricalContactProb_def, hC.2.2 i j, or_comm, max_comm]
/-- Positive scale invariance of `empiricalContactProb` under multiplication by `α > 0`. -/
theorem empiricalContactProb_smul_pos (C : Fin n → Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    empiricalContactProb (fun i j ↦ α * C i j) = empiricalContactProb C := by
  have hcol : ∀ k : Fin n, colleagueSet (fun i j ↦ α * C i j) k = colleagueSet C k := fun k ↦ by
    ext m; simp [mem_colleagueSet, mul_pos_iff_of_pos_left hα]
  have hdeg : ∀ k : Fin n,
      degreeNormAvgContact (fun i j ↦ α * C i j) k = α * degreeNormAvgContact C k := fun k ↦ by
    rw [degreeNormAvgContact_def, degreeNormAvgContact_def, hcol k, ← Finset.mul_sum,
      mul_div_assoc]
  ext i j
  have hnonpos : α * C i j ≤ 0 ↔ C i j ≤ 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  simp only [empiricalContactProb_def, hnonpos, hdeg, mul_div_mul_left _ _ hα.ne']
/-- Maximum-colleague saturation: every non-isolated employee `(colleagueSet C i).Nonempty` under
`IsContactCountMatrix C` has some `j ∈ colleagueSet C i` with `empiricalContactProb C i j = 1`. -/
theorem exists_colleague_empiricalContactProb_eq_one {C : Fin n → Fin n → ℝ}
    (hC : IsContactCountMatrix C) {i : Fin n} (hne : (colleagueSet C i).Nonempty) :
    ∃ j ∈ colleagueSet C i, empiricalContactProb C i j = 1 := by
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (colleagueSet C i) (fun j ↦ C i j) hne
  have hj₀_pos : 0 < C i j₀ := mem_colleagueSet.mp hj₀_mem
  have hdi_pos : 0 < degreeNormAvgContact C i := degreeNormAvgContact_pos_of_nonempty hC hne
  have hcard_pos : (0 : ℝ) < ((colleagueSet C i).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hsum_le : ∑ k : Fin n, C i k ≤ ((colleagueSet C i).card : ℝ) * C i j₀ := by
    rw [sum_eq_sum_colleagueSet hC i]
    exact (Finset.sum_le_sum fun k hk ↦ hj₀_max k hk).trans_eq (by simp)
  have hd_le : degreeNormAvgContact C i ≤ C i j₀ := by
    rw [degreeNormAvgContact_def, div_le_iff₀ hcard_pos]; linarith
  exact ⟨j₀, hj₀_mem, by simp [empiricalContactProb_def, not_le.mpr hj₀_pos,
    (one_le_div hdi_pos).mpr hd_le]⟩
/-- Concrete three-employee SocioPatterns daily contact-count matrix with asymmetric colleague
degrees (`d_0 = 3/2`, `d_1 = 5/2`, `d_2 = 2`). -/
def socioPatternsWitnessCounts : Fin 3 → Fin 3 → ℝ :=
  ![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]]
/-- Definitional expansion of `socioPatternsWitnessCounts`. -/
theorem socioPatternsWitnessCounts_def :
    socioPatternsWitnessCounts = ![![0, 2, 1], ![2, 0, 3], ![1, 3, 0]] := rfl
/-- Unconditional non-degenerate joint-hypothesis witness for Subsection 5.2:
`socioPatternsWitnessCounts` satisfies `IsContactCountMatrix`, lifts to an admissible
`WorkplaceGraph 3`, saturates edge `(0, 1)` to `1`, and realizes a strict interior contact
probability `2 / 3 ∈ (0, 1)` on edge `(0, 2)`. -/
theorem socioPatternsWitness_isAdmissible_and_nontrivial :
    IsContactCountMatrix socioPatternsWitnessCounts ∧
    (⟨empiricalContactProb socioPatternsWitnessCounts, fun _ ↦ 1 / 10, 1 / 5, 1 / 1000⟩ :
      WorkplaceGraph 3).IsAdmissible ∧
    empiricalContactProb socioPatternsWitnessCounts 0 1 = 1 ∧
    0 < empiricalContactProb socioPatternsWitnessCounts 0 2 ∧
    empiricalContactProb socioPatternsWitnessCounts 0 2 < 1 := by
  have hC : IsContactCountMatrix socioPatternsWitnessCounts := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        norm_num [socioPatternsWitnessCounts_def]
    · match i with | 0 | 1 | 2 => norm_num [socioPatternsWitnessCounts_def]
    · match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        norm_num [socioPatternsWitnessCounts_def]
  have hcol0 : colleagueSet socioPatternsWitnessCounts 0 = {1, 2} := by
    ext j; simp only [mem_colleagueSet, Finset.mem_insert, Finset.mem_singleton]
    match j with | 0 | 1 | 2 => norm_num [socioPatternsWitnessCounts_def]
  have hcol1 : colleagueSet socioPatternsWitnessCounts 1 = {0, 2} := by
    ext j; simp only [mem_colleagueSet, Finset.mem_insert, Finset.mem_singleton]
    match j with | 0 | 1 | 2 => norm_num [socioPatternsWitnessCounts_def]
  have hcol2 : colleagueSet socioPatternsWitnessCounts 2 = {0, 1} := by
    ext j; simp only [mem_colleagueSet, Finset.mem_insert, Finset.mem_singleton]
    match j with | 0 | 1 | 2 => norm_num [socioPatternsWitnessCounts_def]
  have hd0 : degreeNormAvgContact socioPatternsWitnessCounts 0 = 3 / 2 := by
    rw [degreeNormAvgContact_def, sum_eq_sum_colleagueSet hC, hcol0,
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [socioPatternsWitnessCounts_def]
  have hd1 : degreeNormAvgContact socioPatternsWitnessCounts 1 = 5 / 2 := by
    rw [degreeNormAvgContact_def, sum_eq_sum_colleagueSet hC, hcol1,
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [socioPatternsWitnessCounts_def]
  have hd2 : degreeNormAvgContact socioPatternsWitnessCounts 2 = 2 := by
    rw [degreeNormAvgContact_def, sum_eq_sum_colleagueSet hC, hcol2,
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [socioPatternsWitnessCounts_def]
  have hp01 : empiricalContactProb socioPatternsWitnessCounts 0 1 = 1 := by
    rw [empiricalContactProb_def, hd0, hd1]; norm_num [socioPatternsWitnessCounts_def]
  have hp02 : empiricalContactProb socioPatternsWitnessCounts 0 2 = 2 / 3 := by
    rw [empiricalContactProb_def, hd0, hd2]; norm_num [socioPatternsWitnessCounts_def]
  exact ⟨hC, isAdmissible_empiricalContactProb hC (fun _ ↦ by norm_num) (by norm_num) (by norm_num),
    hp01, by norm_num [hp02], by norm_num [hp02]⟩
end SocioPatterns

section OccupancyBands
variable {n : ℕ}

/-- Pure daily occupancy-band scheduling problem over `D` days requiring total daily on-site
attendance `∑_i x_i^d` to lie in `[L, U]` with `minDays = 0`. -/
def occupancyBandProblem (G : WorkplaceGraph n) (q0 : Fin n → ℝ) (D L U : ℕ) :
    SchedulingProblem D n :=
  SchedulingProblem.ofDailyConstraints G q0 [⟨Finset.univ, L⟩] [⟨Finset.univ, U⟩]
/-- Definitional expansion of `occupancyBandProblem`. -/
theorem occupancyBandProblem_def (G : WorkplaceGraph n) (q0 : Fin n → ℝ) (D L U : ℕ) :
    occupancyBandProblem G q0 D L U =
      SchedulingProblem.ofDailyConstraints G q0 [⟨Finset.univ, L⟩] [⟨Finset.univ, U⟩] := rfl
variable {G : WorkplaceGraph n} {q0 : Fin n → ℝ} {D : ℕ}

/-- Characterization of Model 2 feasibility for `occupancyBandProblem G q0 D L U`. -/
theorem mem_model2FeasibleSet_occupancyBandProblem {L U : ℕ}
    {x : Fin D → Fin n → ℝ} : x ∈ model2FeasibleSet (occupancyBandProblem G q0 D L U) ↔
      IsBinarySchedule x ∧ (∀ d : Fin D, (L : ℝ) ≤ ∑ i : Fin n, x d i) ∧
        (∀ d : Fin D, ∑ i : Fin n, x d i ≤ (U : ℝ)) := by
  rw [mem_model2FeasibleSet, isModel2Feasible_iff, occupancyBandProblem_def,
    SchedulingProblem.isFeasiblePresence_iff]
  simp only [SchedulingProblem.ofDailyConstraints_tasks, SchedulingProblem.ofDailyConstraints_rooms,
    SchedulingProblem.ofDailyConstraints_minDays, List.mem_singleton, forall_eq,
    meetsTaskRequirement_iff, meetsRoomLimit_iff]
  exact ⟨fun ⟨hx, hL, hU, _⟩ ↦ ⟨hx, hL, hU⟩,
    fun ⟨hx, hL, hU⟩ ↦ ⟨hx, hL, hU, hx.meetsMinPresence_zero⟩⟩
/-- `occupancyBandProblem G q0 D L U` is feasible whenever `L ≤ U` and `L ≤ n`. -/
theorem occupancyBandProblem_model2FeasibleSet_nonempty (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (D : ℕ) {L U : ℕ} (hLU : L ≤ U) (hLn : L ≤ n) :
    (model2FeasibleSet (occupancyBandProblem G q0 D L U)).Nonempty := by
  have hcard : ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.1 < L).card = L := by
    have hmap : ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.1 < L) =
        Finset.univ.map ⟨Fin.castLE hLn, Fin.castLE_injective hLn⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let b : Fin D → Fin n → Bool := fun _ i ↦ decide (i.1 < L)
  refine ⟨boolScheduleToReal b, mem_model2FeasibleSet_occupancyBandProblem.mpr
    ⟨isBinarySchedule_boolScheduleToReal b, fun d ↦ ?_, fun d ↦ ?_⟩⟩
  · rw [sum_boolScheduleToReal_row]; simp [b, hcard]
  · rw [sum_boolScheduleToReal_row]; simp [b, hcard, Nat.cast_le.mpr hLU]

private lemma exists_binary_subschedule_daily_sum_eq {L : ℕ} {x : Fin D → Fin n → ℝ}
    (hx : IsBinarySchedule x) (hL : ∀ d : Fin D, (L : ℝ) ≤ ∑ i : Fin n, x d i) :
    ∃ xLow : Fin D → Fin n → ℝ,
      IsBinarySchedule xLow ∧ xLow ≤ x ∧ ∀ d : Fin D, ∑ i : Fin n, xLow d i = (L : ℝ) := by
  classical
  have hex_day : ∀ d : Fin D, ∃ T : Finset (Fin n),
      T ⊆ Finset.univ.filter (fun i : Fin n ↦ x d i = 1) ∧ T.card = L := fun d ↦ by
    have hsum_eq : ∑ i : Fin n, x d i =
        ((Finset.univ.filter fun i : Fin n ↦ x d i = 1).card : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ show x d i = if x d i = 1 then (1 : ℝ) else 0 by
        rcases hx d i with h0 | h1 <;> simp [*], Finset.sum_boole]
    exact Finset.exists_subset_card_eq (Nat.cast_le.mp (hsum_eq ▸ hL d))
  choose T hT_sub hT_card using hex_day
  let xLow : Fin D → Fin n → ℝ := fun d i ↦ if i ∈ T d then 1 else 0
  refine ⟨xLow, fun d i ↦ by dsimp only [xLow]; split_ifs <;> simp, fun d i ↦ ?_,
    fun d ↦ by simp [xLow, hT_card d]⟩
  dsimp only [xLow]; split_ifs with hi
  · rw [(Finset.mem_filter.mp (hT_sub d hi)).2]
  · exact hx.nonneg d i

/-- **Lower-boundary attainment for Model 1 on occupancy-band problems**: when `G` is
probability-bounded, `q0 ∈ [0, 1]^n`, `L ≤ U`, and `L ≤ n`, Model 1 admits a global minimizer
`(x⋆, t⋆)` satisfying `∑_i x⋆_i^d = L` on every working day `d`. -/
theorem exists_isLeast_model1_occupancyBand_lower_boundary {L U : ℕ} (testCap : Fin n → ℕ)
    (hG : G.IsProbBounded) (hq0 : IsUnitVec q0) (hLU : L ≤ U) (hLn : L ≤ n) :
    ∃ xt ∈ model1FeasibleSet (occupancyBandProblem G q0 D L U) testCap,
      (∀ d : Fin D, ∑ i : Fin n, xt.1 d i = (L : ℝ)) ∧
      model1Objective (occupancyBandProblem G q0 D L U) xt =
        model1OptVal (occupancyBandProblem G q0 D L U) testCap ∧
      IsLeast (model1Objective (occupancyBandProblem G q0 D L U) ''
        model1FeasibleSet (occupancyBandProblem G q0 D L U) testCap)
        (model1Objective (occupancyBandProblem G q0 D L U) xt) := by
  let P := occupancyBandProblem G q0 D L U
  obtain ⟨⟨⟨x, t⟩, hxt, hxt_eq⟩, hopt_le⟩ := model1OptVal_mem_and_le P testCap
    (occupancyBandProblem_model2FeasibleSet_nonempty G q0 D hLU hLn)
  obtain ⟨hx_bin, hx_L, _⟩ := mem_model2FeasibleSet_occupancyBandProblem.mp hxt.1
  obtain ⟨xLow, hxLow_bin, hxLow_le, hxLow_sum⟩ :=
    exists_binary_subschedule_daily_sum_eq hx_bin hx_L
  have hxtLow : (xLow, t) ∈ model1FeasibleSet P testCap :=
    ⟨mem_model2FeasibleSet_occupancyBandProblem.mpr ⟨hxLow_bin, fun d ↦ (hxLow_sum d).ge,
      fun d ↦ (hxLow_sum d).le.trans (Nat.cast_le.mpr hLU)⟩, hxt.2⟩
  have hobj_le : model1Objective P (xLow, t) ≤ model1Objective P (x, t) :=
    scheduledObjective_mono_presence hG hq0 hxLow_bin.isUnitVec hx_bin.isUnitVec
      hxt.2.1.isUnitVec hxLow_le
  have hobj_eq : model1Objective P (xLow, t) = model1OptVal P testCap :=
    le_antisymm (hobj_le.trans_eq hxt_eq) (hopt_le (xLow, t) hxtLow)
  refine ⟨(xLow, t), hxtLow, hxLow_sum, hobj_eq, Set.mem_image_of_mem _ hxtLow, ?_⟩
  rintro _ ⟨xt', hxt', rfl⟩; exact hobj_eq.le.trans (hopt_le xt' hxt')
/-- **Lower-boundary attainment for Model 2 on occupancy-band problems**: when `G` is
probability-bounded, `q0 ∈ [0, 1]^n`, `prTest ∈ [0, 1]`, `L ≤ U`, and `L ≤ n`, Model 2 admits a
global minimizer `x⋆` satisfying `∑_i x⋆_i^d = L` on every working day `d`. -/
theorem exists_isLeast_model2_occupancyBand_lower_boundary {L U : ℕ} {prTest : ℝ}
    (hG : G.IsProbBounded) (hq0 : IsUnitVec q0) (hpr0 : 0 ≤ prTest) (hpr1 : prTest ≤ 1)
    (hLU : L ≤ U) (hLn : L ≤ n) :
    ∃ x ∈ model2FeasibleSet (occupancyBandProblem G q0 D L U),
      (∀ d : Fin D, ∑ i : Fin n, x d i = (L : ℝ)) ∧
      model2Objective (occupancyBandProblem G q0 D L U) prTest x =
        model2OptVal (occupancyBandProblem G q0 D L U) prTest ∧
      IsLeast (model2Objective (occupancyBandProblem G q0 D L U) prTest ''
        model2FeasibleSet (occupancyBandProblem G q0 D L U))
        (model2Objective (occupancyBandProblem G q0 D L U) prTest x) := by
  let P := occupancyBandProblem G q0 D L U
  obtain ⟨⟨x, hx, hx_eq⟩, hopt_le⟩ := model2OptVal_mem_and_le P prTest
    (occupancyBandProblem_model2FeasibleSet_nonempty G q0 D hLU hLn)
  obtain ⟨hx_bin, hx_L, _⟩ := mem_model2FeasibleSet_occupancyBandProblem.mp hx
  obtain ⟨xLow, hxLow_bin, hxLow_le, hxLow_sum⟩ :=
    exists_binary_subschedule_daily_sum_eq hx_bin hx_L
  have hxLow_feas : xLow ∈ model2FeasibleSet P :=
    mem_model2FeasibleSet_occupancyBandProblem.mpr ⟨hxLow_bin, fun d ↦ (hxLow_sum d).ge,
      fun d ↦ (hxLow_sum d).le.trans (Nat.cast_le.mpr hLU)⟩
  have hobj_le : model2Objective P prTest xLow ≤ model2Objective P prTest x := by
    rw [model2Objective_apply, model2Objective_apply]; dsimp only [P]
    rw [occupancyBandProblem_def, SchedulingProblem.ofDailyConstraints_graph,
      SchedulingProblem.ofDailyConstraints_initRisk, randomObjective_eq_scheduledObjective,
      randomObjective_eq_scheduledObjective]
    exact scheduledObjective_mono_presence hG hq0 hxLow_bin.isUnitVec hx_bin.isUnitVec
      (fun _ ↦ isUnitVec_uniformInitRisk n hpr0 hpr1) hxLow_le
  have hobj_eq : model2Objective P prTest xLow = model2OptVal P prTest :=
    le_antisymm (hobj_le.trans_eq hx_eq) (hopt_le xLow hxLow_feas)
  refine ⟨xLow, hxLow_feas, hxLow_sum, hobj_eq, Set.mem_image_of_mem _ hxLow_feas, ?_⟩
  rintro _ ⟨x', hx', rfl⟩; exact hobj_eq.le.trans (hopt_le x' hx')
/-- **Non-nested occupancy-band monotonicity for Model 1** (`[30%, 70%]` versus `[40%, 80%]`):
whenever `L₁ ≤ L₂`, `L₂ ≤ U₁`, `L₂ ≤ U₂`, and `L₂ ≤ n`, `model1OptVal` on `[L₁, U₁]` is at most
`model1OptVal` on `[L₂, U₂]`, even when `U₁ < U₂`. -/
theorem model1OptVal_occupancyBand_mono {L₁ U₁ L₂ U₂ : ℕ} (testCap : Fin n → ℕ)
    (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hL : L₁ ≤ L₂) (hL₂U₁ : L₂ ≤ U₁) (hL₂U₂ : L₂ ≤ U₂) (hL₂n : L₂ ≤ n) :
    model1OptVal (occupancyBandProblem G q0 D L₁ U₁) testCap ≤
      model1OptVal (occupancyBandProblem G q0 D L₂ U₂) testCap := by
  obtain ⟨xt, hxt, hsum, hxt_eq, _⟩ :=
    exists_isLeast_model1_occupancyBand_lower_boundary testCap hG hq0 hL₂U₂ hL₂n
  have hx₁ : xt.1 ∈ model2FeasibleSet (occupancyBandProblem G q0 D L₁ U₁) :=
    mem_model2FeasibleSet_occupancyBandProblem.mpr
      ⟨(mem_model2FeasibleSet_occupancyBandProblem.mp hxt.1).1,
        fun d ↦ (Nat.cast_le.mpr hL).trans_eq (hsum d).symm,
        fun d ↦ (hsum d).le.trans (Nat.cast_le.mpr hL₂U₁)⟩
  have hfeas₁ := occupancyBandProblem_model2FeasibleSet_nonempty G q0 D
    (hL.trans hL₂U₁) (hL.trans hL₂n)
  exact ((model1OptVal_mem_and_le _ testCap hfeas₁).2 xt ⟨hx₁, hxt.2⟩).trans_eq hxt_eq
/-- **Non-nested occupancy-band monotonicity for Model 2** (`[30%, 70%]` versus `[40%, 80%]`):
whenever `prTest ∈ [0, 1]`, `L₁ ≤ L₂`, `L₂ ≤ U₁`, `L₂ ≤ U₂`, and `L₂ ≤ n`, `model2OptVal` on
`[L₁, U₁]` is at most `model2OptVal` on `[L₂, U₂]`, even when `U₁ < U₂`. -/
theorem model2OptVal_occupancyBand_mono {L₁ U₁ L₂ U₂ : ℕ} {prTest : ℝ}
    (hG : G.IsProbBounded) (hq0 : IsUnitVec q0) (hpr0 : 0 ≤ prTest) (hpr1 : prTest ≤ 1)
    (hL : L₁ ≤ L₂) (hL₂U₁ : L₂ ≤ U₁) (hL₂U₂ : L₂ ≤ U₂) (hL₂n : L₂ ≤ n) :
    model2OptVal (occupancyBandProblem G q0 D L₁ U₁) prTest ≤
      model2OptVal (occupancyBandProblem G q0 D L₂ U₂) prTest := by
  obtain ⟨x, hx, hsum, hx_eq, _⟩ :=
    exists_isLeast_model2_occupancyBand_lower_boundary hG hq0 hpr0 hpr1 hL₂U₂ hL₂n
  have hx₁ : x ∈ model2FeasibleSet (occupancyBandProblem G q0 D L₁ U₁) :=
    mem_model2FeasibleSet_occupancyBandProblem.mpr
      ⟨(mem_model2FeasibleSet_occupancyBandProblem.mp hx).1,
        fun d ↦ (Nat.cast_le.mpr hL).trans_eq (hsum d).symm,
        fun d ↦ (hsum d).le.trans (Nat.cast_le.mpr hL₂U₁)⟩
  have hfeas₁ := occupancyBandProblem_model2FeasibleSet_nonempty G q0 D
    (hL.trans hL₂U₁) (hL.trans hL₂n)
  exact ((model2OptVal_mem_and_le _ prTest hfeas₁).2 x hx₁).trans_eq hx_eq
end OccupancyBands

/-! ### 3. Sparse versus dense random graphs and sublinear density scaling -/

/-- Expectation operator of the sparse random edge distribution (`0` w.p. `0.85`, `1 / 2` w.p.
`0.10`, and `1` w.p. `0.05`). -/
noncomputable def sparseEdgeExpectation (f : ℝ → ℝ) : ℝ :=
  (85 / 100) * f 0 + (10 / 100) * f (1 / 2) + (5 / 100) * f 1
/-- Definitional expansion of `sparseEdgeExpectation`. -/
theorem sparseEdgeExpectation_def (f : ℝ → ℝ) :
    sparseEdgeExpectation f = (85 / 100) * f 0 + (10 / 100) * f (1 / 2) + (5 / 100) * f 1 := rfl
/-- Expectation operator of the dense random edge distribution (`0` w.p. `0.70`, `1 / 2` w.p.
`0.20`, and `1` w.p. `0.10`). -/
noncomputable def denseEdgeExpectation (f : ℝ → ℝ) : ℝ :=
  (70 / 100) * f 0 + (20 / 100) * f (1 / 2) + (10 / 100) * f 1
/-- Definitional expansion of `denseEdgeExpectation`. -/
theorem denseEdgeExpectation_def (f : ℝ → ℝ) :
    denseEdgeExpectation f = (70 / 100) * f 0 + (20 / 100) * f (1 / 2) + (10 / 100) * f 1 := rfl
/-- Total probability mass of the sparse random edge distribution equals `1`. -/
@[simp] theorem sparseEdgeExpectation_const_one : sparseEdgeExpectation (fun _ ↦ 1) = 1 := by
  norm_num [sparseEdgeExpectation_def]
/-- Total probability mass of the dense random edge distribution equals `1`. -/
@[simp] theorem denseEdgeExpectation_const_one : denseEdgeExpectation (fun _ ↦ 1) = 1 := by
  norm_num [denseEdgeExpectation_def]
/-- Mean contact probability `1 / 10` (`0.10`) of an edge in the sparse random graph ensemble. -/
theorem sparseEdgeExpectation_id : sparseEdgeExpectation id = 1 / 10 := by
  norm_num [sparseEdgeExpectation_def]
/-- Mean contact probability `1 / 5` (`0.20`) of an edge in the dense random graph ensemble. -/
theorem denseEdgeExpectation_id : denseEdgeExpectation id = 1 / 5 := by
  norm_num [denseEdgeExpectation_def]
/-- Exact doubling of expected pairwise contact probability (`1 / 5 = 2 * (1 / 10)`). -/
theorem denseEdgeExpectation_id_eq_two_mul :
    denseEdgeExpectation id = 2 * sparseEdgeExpectation id := by
  rw [denseEdgeExpectation_id, sparseEdgeExpectation_id]; norm_num
/-- First-order stochastic dominance of `denseEdgeExpectation` over `sparseEdgeExpectation` for
every function `f` satisfying `f 0 ≤ f (1 / 2)` and `f (1 / 2) ≤ f 1`. -/
theorem sparseEdgeExpectation_le_denseEdgeExpectation {f : ℝ → ℝ}
    (h01 : f 0 ≤ f (1 / 2)) (h12 : f (1 / 2) ≤ f 1) :
    sparseEdgeExpectation f ≤ denseEdgeExpectation f := by
  rw [sparseEdgeExpectation_def, denseEdgeExpectation_def]; linarith
/-- Explicit quantile function on `[0, 1]` realizing the sparse random edge distribution. -/
noncomputable def sparseEdgeQuantile (u : ℝ) : ℝ :=
  if u < 85 / 100 then 0 else if u < 95 / 100 then 1 / 2 else 1
/-- Definitional expansion of `sparseEdgeQuantile`. -/
theorem sparseEdgeQuantile_def (u : ℝ) :
    sparseEdgeQuantile u = if u < 85 / 100 then 0 else if u < 95 / 100 then 1 / 2 else 1 := rfl
/-- Explicit quantile function on `[0, 1]` realizing the dense random edge distribution. -/
noncomputable def denseEdgeQuantile (u : ℝ) : ℝ :=
  if u < 70 / 100 then 0 else if u < 90 / 100 then 1 / 2 else 1
/-- Definitional expansion of `denseEdgeQuantile`. -/
theorem denseEdgeQuantile_def (u : ℝ) :
    denseEdgeQuantile u = if u < 70 / 100 then 0 else if u < 90 / 100 then 1 / 2 else 1 := rfl
/-- `sparseEdgeQuantile` maps all of `ℝ` into `[0, 1]`. -/
theorem sparseEdgeQuantile_mem_Icc (u : ℝ) :
    0 ≤ sparseEdgeQuantile u ∧ sparseEdgeQuantile u ≤ 1 := by
  rw [sparseEdgeQuantile_def]; split_ifs <;> norm_num
/-- `denseEdgeQuantile` maps all of `ℝ` into `[0, 1]`. -/
theorem denseEdgeQuantile_mem_Icc (u : ℝ) :
    0 ≤ denseEdgeQuantile u ∧ denseEdgeQuantile u ≤ 1 := by
  rw [denseEdgeQuantile_def]; split_ifs <;> norm_num
/-- Pointwise quantile coupling inequality `sparseEdgeQuantile u ≤ denseEdgeQuantile u`. -/
theorem sparseEdgeQuantile_le_denseEdgeQuantile (u : ℝ) :
    sparseEdgeQuantile u ≤ denseEdgeQuantile u := by
  rw [sparseEdgeQuantile_def, denseEdgeQuantile_def]; split_ifs <;> linarith

section CoupledGraphs
variable {D n : ℕ}

/-- Sparse workplace contact network lifted from a seed matrix `U` via `sparseEdgeQuantile`. -/
noncomputable def coupledSparseGraph (U : Fin n → Fin n → ℝ) (transProb : Fin n → ℝ)
    (falseNeg bgRisk : ℝ) : WorkplaceGraph n :=
  ⟨fun i j ↦ sparseEdgeQuantile (U i j), transProb, falseNeg, bgRisk⟩
/-- Definitional expansion of `coupledSparseGraph`. -/
theorem coupledSparseGraph_def (U : Fin n → Fin n → ℝ) (transProb : Fin n → ℝ)
    (falseNeg bgRisk : ℝ) : coupledSparseGraph U transProb falseNeg bgRisk =
      ⟨fun i j ↦ sparseEdgeQuantile (U i j), transProb, falseNeg, bgRisk⟩ := rfl
/-- Pairwise contact probability of `coupledSparseGraph`. -/
@[simp, grind =] theorem coupledSparseGraph_contactProb (U : Fin n → Fin n → ℝ)
    (transProb : Fin n → ℝ) (falseNeg bgRisk : ℝ) (i j : Fin n) :
    (coupledSparseGraph U transProb falseNeg bgRisk).contactProb i j =
      sparseEdgeQuantile (U i j) := rfl
/-- Dense workplace contact network lifted from the same seed matrix `U` via `denseEdgeQuantile`. -/
noncomputable def coupledDenseGraph (U : Fin n → Fin n → ℝ) (transProb : Fin n → ℝ)
    (falseNeg bgRisk : ℝ) : WorkplaceGraph n :=
  ⟨fun i j ↦ denseEdgeQuantile (U i j), transProb, falseNeg, bgRisk⟩
/-- Definitional expansion of `coupledDenseGraph`. -/
theorem coupledDenseGraph_def (U : Fin n → Fin n → ℝ) (transProb : Fin n → ℝ)
    (falseNeg bgRisk : ℝ) : coupledDenseGraph U transProb falseNeg bgRisk =
      ⟨fun i j ↦ denseEdgeQuantile (U i j), transProb, falseNeg, bgRisk⟩ := rfl
/-- Pairwise contact probability of `coupledDenseGraph`. -/
@[simp, grind =] theorem coupledDenseGraph_contactProb (U : Fin n → Fin n → ℝ)
    (transProb : Fin n → ℝ) (falseNeg bgRisk : ℝ) (i j : Fin n) :
    (coupledDenseGraph U transProb falseNeg bgRisk).contactProb i j =
      denseEdgeQuantile (U i j) := rfl

private lemma isProbBounded_coupled (U : Fin n → Fin n → ℝ) {transProb : Fin n → ℝ}
    {falseNeg bgRisk : ℝ} (htr : ∀ i, 0 ≤ transProb i ∧ transProb i ≤ 1)
    (hfn : 0 ≤ falseNeg ∧ falseNeg ≤ 1) (hbr : 0 ≤ bgRisk ∧ bgRisk ≤ 1) :
    (coupledSparseGraph U transProb falseNeg bgRisk).IsProbBounded ∧
      (coupledDenseGraph U transProb falseNeg bgRisk).IsProbBounded :=
  ⟨WorkplaceGraph.isProbBounded_iff.mpr
      ⟨fun i j ↦ sparseEdgeQuantile_mem_Icc (U i j), htr, hfn, hbr⟩,
    WorkplaceGraph.isProbBounded_iff.mpr
      ⟨fun i j ↦ denseEdgeQuantile_mem_Icc (U i j), htr, hfn, hbr⟩⟩

/-- Any symmetric zero-diagonal seed matrix `U` lifts via `coupledSparseGraph` and
`coupledDenseGraph` to admissible workplace networks satisfying edgewise contact dominance. -/
theorem coupledGraphs_isAdmissible_and_contactProb_le {U : Fin n → Fin n → ℝ}
    (hdiag : ∀ i, U i i = 0) (hsymm : ∀ i j, U i j = U j i)
    {transProb : Fin n → ℝ} {falseNeg bgRisk : ℝ}
    (htr : ∀ i, 0 ≤ transProb i ∧ transProb i ≤ 1)
    (hfn : 0 ≤ falseNeg ∧ falseNeg ≤ 1) (hbr : 0 ≤ bgRisk ∧ bgRisk ≤ 1) :
    (coupledSparseGraph U transProb falseNeg bgRisk).IsAdmissible ∧
    (coupledDenseGraph U transProb falseNeg bgRisk).IsAdmissible ∧
    (coupledSparseGraph U transProb falseNeg bgRisk).contactProb ≤
      (coupledDenseGraph U transProb falseNeg bgRisk).contactProb := by
  refine ⟨?_, ?_, fun i j ↦ sparseEdgeQuantile_le_denseEdgeQuantile (U i j)⟩
  · rw [WorkplaceGraph.isAdmissible_iff, coupledSparseGraph_def]
    exact ⟨fun i j ↦ sparseEdgeQuantile_mem_Icc (U i j),
      fun i ↦ by norm_num [hdiag i, sparseEdgeQuantile_def],
      fun i j ↦ by simp only [hsymm i j], htr, hfn, hbr⟩
  · rw [WorkplaceGraph.isAdmissible_iff, coupledDenseGraph_def]
    exact ⟨fun i j ↦ denseEdgeQuantile_mem_Icc (U i j),
      fun i ↦ by norm_num [hdiag i, denseEdgeQuantile_def],
      fun i j ↦ by simp only [hsymm i j], htr, hfn, hbr⟩
/-- Samplewise `model1OptVal` dominance of `coupledSparseGraph` below `coupledDenseGraph` under
identical scheduling constraints and valid `[0, 1]` disease parameters. -/
theorem model1OptVal_coupledSparse_le_coupledDense (U : Fin n → Fin n → ℝ)
    {transProb q0 : Fin n → ℝ} {falseNeg bgRisk : ℝ}
    (tasks : List (TaskRequirement n)) (rooms : List (RoomLimit n)) (minDays testCap : Fin n → ℕ)
    (htr : ∀ i, 0 ≤ transProb i ∧ transProb i ≤ 1)
    (hfn : 0 ≤ falseNeg ∧ falseNeg ≤ 1) (hbr : 0 ≤ bgRisk ∧ bgRisk ≤ 1) (hq0 : IsUnitVec q0)
    (hfeas : (model2FeasibleSet (⟨coupledDenseGraph U transProb falseNeg bgRisk, q0, tasks, rooms,
      minDays⟩ : SchedulingProblem D n)).Nonempty) :
    model1OptVal (⟨coupledSparseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩ :
      SchedulingProblem D n) testCap ≤
    model1OptVal (⟨coupledDenseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩ :
      SchedulingProblem D n) testCap := by
  let P₁ : SchedulingProblem D n :=
    ⟨coupledSparseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩
  let P₂ : SchedulingProblem D n :=
    ⟨coupledDenseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩
  obtain ⟨hGs, hGd⟩ := isProbBounded_coupled U htr hfn hbr
  obtain ⟨⟨xt, hxt, hxt_eq⟩, _⟩ := model1OptVal_mem_and_le P₂ testCap hfeas
  have hobj : model1Objective P₁ xt ≤ model1Objective P₂ xt := scheduledObjective_mono_contactProb
    hGs hGd hq0 hxt.1.isUnitVec hxt.2.1.isUnitVec
    (fun i j ↦ sparseEdgeQuantile_le_denseEdgeQuantile (U i j)) rfl rfl
  exact ((model1OptVal_mem_and_le P₁ testCap hfeas).2 xt hxt).trans (hobj.trans_eq hxt_eq)
/-- Samplewise `model2OptVal` dominance of `coupledSparseGraph` below `coupledDenseGraph` under
identical scheduling constraints, valid `[0, 1]` disease parameters, and `prTest ∈ [0, 1]`. -/
theorem model2OptVal_coupledSparse_le_coupledDense (U : Fin n → Fin n → ℝ)
    {transProb q0 : Fin n → ℝ} {falseNeg bgRisk prTest : ℝ}
    (tasks : List (TaskRequirement n)) (rooms : List (RoomLimit n)) (minDays : Fin n → ℕ)
    (htr : ∀ i, 0 ≤ transProb i ∧ transProb i ≤ 1)
    (hfn : 0 ≤ falseNeg ∧ falseNeg ≤ 1) (hbr : 0 ≤ bgRisk ∧ bgRisk ≤ 1) (hq0 : IsUnitVec q0)
    (hpr0 : 0 ≤ prTest) (hpr1 : prTest ≤ 1)
    (hfeas : (model2FeasibleSet (⟨coupledDenseGraph U transProb falseNeg bgRisk, q0, tasks, rooms,
      minDays⟩ : SchedulingProblem D n)).Nonempty) :
    model2OptVal (⟨coupledSparseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩ :
      SchedulingProblem D n) prTest ≤
    model2OptVal (⟨coupledDenseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩ :
      SchedulingProblem D n) prTest := by
  let P₁ : SchedulingProblem D n :=
    ⟨coupledSparseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩
  let P₂ : SchedulingProblem D n :=
    ⟨coupledDenseGraph U transProb falseNeg bgRisk, q0, tasks, rooms, minDays⟩
  obtain ⟨hGs, hGd⟩ := isProbBounded_coupled U htr hfn hbr
  obtain ⟨⟨x, hx, hx_eq⟩, _⟩ := model2OptVal_mem_and_le P₂ prTest hfeas
  have hobj : model2Objective P₁ prTest x ≤ model2Objective P₂ prTest x := by
    rw [model2Objective_apply, model2Objective_apply, randomObjective_eq_scheduledObjective,
      randomObjective_eq_scheduledObjective]
    exact scheduledObjective_mono_contactProb hGs hGd hq0 hx.isUnitVec
      (fun _ ↦ isUnitVec_uniformInitRisk n hpr0 hpr1)
      (fun i j ↦ sparseEdgeQuantile_le_denseEdgeQuantile (U i j)) rfl rfl
  exact ((model2OptVal_mem_and_le P₁ prTest hfeas).2 x hx).trans (hobj.trans_eq hx_eq)
end CoupledGraphs

section DensityScaling
variable {n : ℕ}

/-- Uniform scaling of all pairwise contact probabilities in `G` by a scalar factor `c`. -/
def scaleContactProb (c : ℝ) (G : WorkplaceGraph n) : WorkplaceGraph n :=
  { G with contactProb := fun i j ↦ c * G.contactProb i j }
/-- Definitional expansion of `scaleContactProb`. -/
theorem scaleContactProb_def (c : ℝ) (G : WorkplaceGraph n) :
    scaleContactProb c G = { G with contactProb := fun i j ↦ c * G.contactProb i j } := rfl
/-- Scaled contact probability of `scaleContactProb c G`. -/
@[simp, grind =] theorem scaleContactProb_contactProb (c : ℝ) (G : WorkplaceGraph n)
    (i j : Fin n) : (scaleContactProb c G).contactProb i j = c * G.contactProb i j := rfl

private lemma one_sub_prod_scale_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} {c : ℝ}
    (hc : 1 ≤ c) (hw0 : ∀ j ∈ s, 0 ≤ w j) (hcw1 : ∀ j ∈ s, c * w j ≤ 1) :
    1 - (∏ j ∈ s, (1 - c * w j)) ≤ c * (1 - ∏ j ∈ s, (1 - w j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    have hw0_s : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw0 j (Finset.mem_insert_of_mem hj)
    have hcw1_s : ∀ j ∈ s, c * w j ≤ 1 := fun j hj ↦ hcw1 j (Finset.mem_insert_of_mem hj)
    have hw0_k : 0 ≤ w k := hw0 k (Finset.mem_insert_self k s)
    have hcw1_k : c * w k ≤ 1 := hcw1 k (Finset.mem_insert_self k s)
    have hih := ih hw0_s hcw1_s
    have hP1_le1 : (∏ j ∈ s, (1 - w j)) ≤ 1 := Finset.prod_le_one₀
      (fun j hj ↦ sub_nonneg.mpr ((le_mul_of_one_le_left (hw0_s j hj) hc).trans (hcw1_s j hj)))
      (fun j hj ↦ sub_le_self 1 (hw0_s j hj))
    have hterm1 : 0 ≤ (1 - c * w k) * ((∏ j ∈ s, (1 - c * w j)) -
        (1 - c * (1 - ∏ j ∈ s, (1 - w j)))) := mul_nonneg (sub_nonneg.mpr hcw1_k) (by linarith)
    have hterm2 : 0 ≤ c * (c - 1) * w k * (1 - ∏ j ∈ s, (1 - w j)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hc)) hw0_k)
        (sub_nonneg.mpr hP1_le1)
    have hid : c * (1 - (1 - w k) * ∏ j ∈ s, (1 - w j)) -
        (1 - (1 - c * w k) * ∏ j ∈ s, (1 - c * w j)) =
        (1 - c * w k) * ((∏ j ∈ s, (1 - c * w j)) - (1 - c * (1 - ∏ j ∈ s, (1 - w j)))) +
          c * (c - 1) * w k * (1 - ∏ j ∈ s, (1 - w j)) := by ring
    linarith

/-- **Quantitative one-step sublinear density-scaling bound**: for `1 ≤ c`, probability-bounded
`G` with `∀ i j, c * G.contactProb i j ≤ 1`, and `x, t, q ∈ [0, 1]^n`, scaling all contact
probabilities by `c` satisfies
`(c - 1) * applyScheduledTest G.falseNeg t q i + scheduledUpdateStep (scaleContactProb c G) x t q i`
`≤ c * scheduledUpdateStep G x t q i`. -/
theorem scheduledUpdateStep_scaleContactProb_le {c : ℝ} {G : WorkplaceGraph n}
    {x t q : Fin n → ℝ} (hc : 1 ≤ c) (hG : G.IsProbBounded)
    (hcap : ∀ i j, c * G.contactProb i j ≤ 1)
    (hx : IsUnitVec x) (ht : IsUnitVec t) (hq : IsUnitVec q) (i : Fin n) :
    (c - 1) * applyScheduledTest G.falseNeg t q i +
      scheduledUpdateStep (scaleContactProb c G) x t q i ≤
      c * scheduledUpdateStep G x t q i := by
  let q' := applyScheduledTest G.falseNeg t q
  have hq' : IsUnitVec q' :=
    isUnitVec_applyScheduledTest hG.falseNeg_nonneg hG.falseNeg_le_one ht hq
  let w : Fin n → ℝ := fun j ↦ G.contactProb i j * G.transProb i * x i * x j * q' j
  have hw0 : ∀ j ∈ Finset.univ.erase i, 0 ≤ w j := fun j _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG.contactProb_nonneg i j)
      (hG.transProb_nonneg i)) (hx.nonneg i)) (hx.nonneg j)) (hq'.nonneg j)
  have hcw1 : ∀ j ∈ Finset.univ.erase i, c * w j ≤ 1 := fun j _ ↦ by
    have h4 : (c * G.contactProb i j) * G.transProb i * x i * x j * q' j ≤ 1 :=
      unit_mul_le_one (unit_mul_le_one (unit_mul_le_one (unit_mul_le_one (hcap i j)
        (hG.transProb_nonneg i) (hG.transProb_le_one i)) (hx.nonneg i) (hx.le_one i))
        (hx.nonneg j) (hx.le_one j)) (hq'.nonneg j) (hq'.le_one j)
    simpa only [w, mul_assoc] using h4
  have hmul := mul_nonneg (sub_nonneg.mpr (hq'.le_one i))
    (sub_nonneg.mpr (one_sub_prod_scale_le (Finset.univ.erase i) hc hw0 hcw1))
  rw [scheduledUpdateStep_apply, scheduledUpdateStep_apply, scaleContactProb_def,
    contactGraphUpdate_apply, contactGraphUpdate_apply]
  have hcongr_c : (∏ j ∈ Finset.univ.erase i,
      (1 - c * G.contactProb i j * G.transProb i * x i * x j * q' j)) =
      ∏ j ∈ Finset.univ.erase i, (1 - c * w j) :=
    Finset.prod_congr rfl fun j _ ↦ by dsimp [w]; ring
  change (c - 1) * q' i + (1 - (1 - q' i) *
      ∏ j ∈ Finset.univ.erase i, (1 - c * G.contactProb i j * G.transProb i * x i * x j * q' j)) ≤
    c * (1 - (1 - q' i) * ∏ j ∈ Finset.univ.erase i, (1 - w j))
  rw [hcongr_c]
  have hid : c * (1 - (1 - q' i) * ∏ j ∈ Finset.univ.erase i, (1 - w j)) -
      ((c - 1) * q' i + (1 - (1 - q' i) * ∏ j ∈ Finset.univ.erase i, (1 - c * w j))) =
      (1 - q' i) * ((c * (1 - ∏ j ∈ Finset.univ.erase i, (1 - w j))) -
        (1 - ∏ j ∈ Finset.univ.erase i, (1 - c * w j))) := by ring
  linarith
/-- **Strict one-step sublinearity in contact density**: whenever `1 < c`, `G` is
probability-bounded with `∀ i j, c * G.contactProb i j ≤ 1`, `x, t, q ∈ [0, 1]^n`, and
`0 < applyScheduledTest G.falseNeg t q i`, scaling all contact probabilities by `c` increases
single-day infection risk by strictly less than a factor of `c`. -/
theorem scheduledUpdateStep_scaleContactProb_lt {c : ℝ} {G : WorkplaceGraph n}
    {x t q : Fin n → ℝ} {i : Fin n} (hc : 1 < c) (hG : G.IsProbBounded)
    (hcap : ∀ i j, c * G.contactProb i j ≤ 1)
    (hx : IsUnitVec x) (ht : IsUnitVec t) (hq : IsUnitVec q)
    (hq_pos : 0 < applyScheduledTest G.falseNeg t q i) :
    scheduledUpdateStep (scaleContactProb c G) x t q i <
      c * scheduledUpdateStep G x t q i := by
  have hle := scheduledUpdateStep_scaleContactProb_le hc.le hG hcap hx ht hq i
  linarith [mul_pos (sub_pos.mpr hc) hq_pos]
/-- **Sublinear risk growth under contact-probability doubling (`c = 2`)**: doubling every pairwise
contact probability (`2 * G.contactProb i j ≤ 1`) strictly less than doubles single-day infection
risk whenever `0 < applyScheduledTest G.falseNeg t q i`. -/
theorem scheduledUpdateStep_double_contactProb_lt {G : WorkplaceGraph n}
    {x t q : Fin n → ℝ} {i : Fin n} (hG : G.IsProbBounded)
    (hcap : ∀ i j, 2 * G.contactProb i j ≤ 1)
    (hx : IsUnitVec x) (ht : IsUnitVec t) (hq : IsUnitVec q)
    (hq_pos : 0 < applyScheduledTest G.falseNeg t q i) :
    scheduledUpdateStep (scaleContactProb 2 G) x t q i <
      2 * scheduledUpdateStep G x t q i :=
  scheduledUpdateStep_scaleContactProb_lt (by norm_num) hG hcap hx ht hq hq_pos
/-- Unconditional non-degenerate joint-hypothesis witness for Subsection 5.3:
lifting the symmetric zero-diagonal seed `U i j = if i = j then 0 else 4 / 5` produces two
admissible two-employee graphs `coupledSparseGraph` and `coupledDenseGraph` with
`contactProb ≤` and strict edge separation `0 < 1 / 2` at `(0, 1)`, and doubling contact
probabilities on `erratum1Graph` strictly less than doubles single-day infection risk for
employee `0` on day `0`. -/
theorem coupledGraphs_and_sublinear_double_witness :
    let U : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 4 / 5
    let Gs := coupledSparseGraph U (fun _ ↦ 1 / 10) (1 / 5) (1 / 1000)
    let Gd := coupledDenseGraph U (fun _ ↦ 1 / 10) (1 / 5) (1 / 1000)
    Gs.IsAdmissible ∧ Gd.IsAdmissible ∧ Gs.contactProb ≤ Gd.contactProb ∧
    Gs.contactProb 0 1 = 0 ∧ Gd.contactProb 0 1 = 1 / 2 ∧
    erratum1Graph.IsAdmissible ∧
    scheduledUpdateStep (scaleContactProb 2 erratum1Graph) 1 0 (scaledInitRisk erratum1Graph) 0 <
      2 * scheduledUpdateStep erratum1Graph 1 0 (scaledInitRisk erratum1Graph) 0 := by
  dsimp only
  let U : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 4 / 5
  have hcouple := coupledGraphs_isAdmissible_and_contactProb_le
    (U := U) (fun i ↦ by simp [U]) (fun i j ↦ by simp [U, eq_comm])
    (transProb := fun _ ↦ 1 / 10) (falseNeg := 1 / 5) (bgRisk := 1 / 1000)
    (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
  have hsub : scheduledUpdateStep (scaleContactProb 2 erratum1Graph) 1 0
      (scaledInitRisk erratum1Graph) 0 <
      2 * scheduledUpdateStep erratum1Graph 1 0 (scaledInitRisk erratum1Graph) 0 :=
    scheduledUpdateStep_double_contactProb_lt erratum1Graph_isAdmissible.isProbBounded
      (fun i j ↦ by rw [erratum1Graph_contactProb]; split_ifs <;> norm_num)
      ((isBinarySchedule_one 1 2).isUnitVec 0)
      ((isBinarySchedule_zero 1 2).isUnitVec 0)
      (isUnitVec_scaledInitRisk erratum1Graph_isAdmissible.isProbBounded)
      (by simp only [applyScheduledTest_apply, scaledInitRisk_apply, erratum1Graph_transProb,
        erratum1Graph_bgRisk, Pi.zero_apply]; norm_num)
  refine ⟨hcouple.1, hcouple.2.1, hcouple.2.2, ?_, ?_, erratum1Graph_isAdmissible, hsub⟩
  · simp [sparseEdgeQuantile_def]; norm_num
  · simp [denseEdgeQuantile_def]; norm_num
end DensityScaling
end Papers.arxiv_2301_03382
