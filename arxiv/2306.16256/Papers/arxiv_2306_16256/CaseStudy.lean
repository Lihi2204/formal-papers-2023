module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris van de Klundert, Roberto Cominetti,
   Yun Liu, Qingxia Kong, "The interdependence between hospital choice and waiting time -- with
   a case study in urban China", arXiv:2306.16256, https://arxiv.org/abs/2306.16256v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16256.Examples

/-!
# Urban China Hospital Choice and Waiting-Time Case Study

Formalization of the urban China (Shanghai) healthcare-level MNL + `M/M/1` model, data tables
(Tables 1 and 2), policy intervention scenarios (Section 3.2), equilibrium existence and
uniqueness, and comparative structural propositions contrasting the endogenous equilibrium model
against the fixed-waiting-time MNL model (Sections 3.2–3.3 and Section 4) in arXiv:2306.16256,
using standard Lean axioms.

## Main declarations

- **Index types and policy scenarios**: `FacilityLevel` (`Fin 3`: Primary, Secondary, Tertiary),
  `PatientSeverity` (`Fin 2`: Mild, Severe), `UrbanChinaScenario` (`baseline`, `upskill`,
  `upgrade`, `upskillAndUpgrade`, `healthPromotion`, `uniformWaitingTimeSensitivity`).
- **Table 1 & Table 2 parameters and scenario specifications**: `serviceRate`,
  `visitTimeOtherThanWaitMin`, `referenceWaitTimes`, `baselineTable1Utility`, `waitMultiplier`,
  `numFacilities`, `doctorsPerFacility`, `firstVisitDoctorShare`, `annualWorkingHours`,
  `totalAnnualPatients`, `mildPatientShare`, `patientArrivalRate`, `baselineOptOutUtility`,
  `baselineWaitSensitivity`, `juniorDoctorUtility`, `seniorDoctorUtility`,
  `expertDoctorUtility`, `obsoleteEquipmentUtility`, `advancedEquipmentUtility`,
  `scenarioOptOutUtility`, `scenarioWaitSensitivity`, `scenarioRefUtility`.
- **Queuing models and equilibrium existence**: `annualDoctorHours`, `levelCapacity`,
  `urbanChinaQueueWait`, `urbanChinaSojournWait`, `isDelayMap_urbanChinaQueueWait`,
  `isDelayMap_urbanChinaSojournWait`, `urbanChina_unique_equilibrium`,
  `urbanChina_sojourn_unique_equilibrium`.
- **Comparative model propositions (Sections 3 & 4)**: `fixedWaitMNLChoiceProb`,
  `fixedWaitMNL_invariant_under_uniformWTS`, `endogenous_changes_under_uniformWTS`,
  `equilibrium_strictly_subcritical`, `totalAnnualPatients_gt_levelCapacity`,
  `endogenous_feedback_dampening`.

## Source correspondence

Read against `choiceandwaiting.tex` (up to `\end{document}` at
line 937):

- Section 3.1 (Model Specification, lines 252–262): `FacilityLevel`, `PatientSeverity`.
- Section 3.2, Table 1 (lines 271–301) and Table 2 (lines 309–329): `serviceRate`,
  `visitTimeOtherThanWaitMin`, `referenceWaitTimes`, `baselineTable1Utility`, `waitMultiplier`,
  `numFacilities`, `doctorsPerFacility`, `firstVisitDoctorShare`, `baselineOptOutUtility`,
  `baselineWaitSensitivity`, `juniorDoctorUtility`, `seniorDoctorUtility`,
  `expertDoctorUtility`, `obsoleteEquipmentUtility`, `advancedEquipmentUtility`.
- Section 3.3 (`M/M/1` Model, Parameters and Data, lines 336–352): `annualWorkingHours`,
  `totalAnnualPatients`, `mildPatientShare`, `patientArrivalRate`, `annualDoctorHours`,
  `levelCapacity`, `urbanChinaQueueWait`, `urbanChinaSojournWait`.
- Section 3.4 (Comparative Intervention Analysis Methods, lines 353–378): `UrbanChinaScenario`,
  `scenarioOptOutUtility`, `scenarioWaitSensitivity`, `scenarioRefUtility`.
- Section 3.5 & Section 4 (Comparative results & Discussion, lines 389–572):
  `urbanChina_unique_equilibrium`, `fixedWaitMNL_invariant_under_uniformWTS`,
  `endogenous_changes_under_uniformWTS`, `equilibrium_strictly_subcritical`,
  `totalAnnualPatients_gt_levelCapacity`, `endogenous_feedback_dampening`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2306_16256

/-! ### 1. Facility Levels, Patient Severity Types, and Policy Scenarios -/

section Types

/-- The three hospital facility levels in Section 3.1: `0` = Primary, `1` = Secondary,
`2` = Tertiary (with `none : Option FacilityLevel` representing opting out / self-care). -/
abbrev FacilityLevel := Fin 3

/-- The two patient perceived-severity types in Section 3.2: `0` = Mild, `1` = Severe. -/
abbrev PatientSeverity := Fin 2

/-- The baseline setting and five health-policy / sensitivity scenarios studied in Section 3.4
(lines 359–378). -/
inductive UrbanChinaScenario : Type
  | baseline
  | upskill
  | upgrade
  | upskillAndUpgrade
  | healthPromotion
  | uniformWaitingTimeSensitivity
  deriving DecidableEq

end Types

/-! ### 2. Table 1 and Table 2 Empirical Parameters -/

section Parameters

/-- Service rates `μ_i` (patients/hour) from Table 1 (line 287): `(10, 10, 12)`. -/
def serviceRate : FacilityLevel → ℝ := ![10, 10, 12]

/-- Service rates `μ_i` as positive `ℝ≥0` values. -/
def serviceRateNN : FacilityLevel → ℝ≥0 := ![10, 10, 12]

theorem serviceRateNN_coe (i : FacilityLevel) : (serviceRateNN i : ℝ) = serviceRate i := by
  fin_cases i <;> rfl

theorem serviceRateNN_pos (i : FacilityLevel) : 0 < serviceRateNN i := by
  rw [← NNReal.coe_pos, serviceRateNN_coe]
  fin_cases i <;> norm_num [serviceRate]

/-- Visit time other than waiting (minutes) from Table 1 (line 288): `(34, 88, 87)`. -/
def visitTimeOtherThanWaitMin : FacilityLevel → ℝ := ![34, 88, 87]

/-- DCE reference total visit / waiting times (hours) from Table 1 (line 284) and line 357:
`(1, 3, 5)`. -/
def referenceWaitTimes : FacilityLevel → ℝ := ![1, 3, 5]

/-- Baseline utility at the DCE reference waiting times from Table 1 (lines 289–290):
Mild `(0.207, 0.417, -0.259)` and Severe `(-0.257, 0.089, 0.773)`. -/
def baselineTable1Utility : PatientSeverity → FacilityLevel → ℝ :=
  ![![207 / 1000, 417 / 1000, -259 / 1000], ![-257 / 1000, 89 / 1000, 773 / 1000]]

/-- Follow-up queue waiting-time multipliers from Table 1 (line 291): `(3, 5, 7)`. -/
def waitMultiplier : FacilityLevel → ℝ := ![3, 5, 7]

theorem waitMultiplier_pos (i : FacilityLevel) : 0 < waitMultiplier i := by
  fin_cases i <;> norm_num [waitMultiplier]

/-- Number of facilities per level in Shanghai from Table 1 (line 292): `(1009, 105, 47)`. -/
def numFacilities : FacilityLevel → ℝ := ![1009, 105, 47]

/-- Average on-duty doctors per facility from Table 1 (line 293): `(6.76, 40.8, 98.9)`. -/
def doctorsPerFacility : FacilityLevel → ℝ := ![676 / 100, 408 / 10, 989 / 10]

/-- Fraction of physician time allocated to first-visit consultations (Table 1, line 294): `50%`.
-/
def firstVisitDoctorShare : ℝ := 1 / 2

/-- Annual working hours per physician (Section 3.3, line 346: `261` days × `8` hours): `2088`. -/
def annualWorkingHours : ℝ := 261 * 8

/-- Total annual Shanghai patient incidence considering a visit or opt-out (Section 3.3,
line 348): `160,432,700`. -/
def totalAnnualPatients : ℝ := 160432700

/-- Calibrated fraction of patients perceiving mild disease (Section 3.3, line 349): `47.9%`. -/
def mildPatientShare : ℝ := 479 / 1000

/-- Exogenous annual arrival rates `I^k` (patients/year) by perceived severity:
`0.479 × 160,432,700` (Mild) and `0.521 × 160,432,700` (Severe). -/
def patientArrivalRate : PatientSeverity → ℝ :=
  ![mildPatientShare * totalAnnualPatients, (1 - mildPatientShare) * totalAnnualPatients]

theorem patientArrivalRate_pos (k : PatientSeverity) : 0 < patientArrivalRate k := by
  fin_cases k <;> norm_num [patientArrivalRate, mildPatientShare, totalAnnualPatients]

/-- Baseline opt-out utility `uBar^k_0` from Table 2 (line 315): `2.499` (Mild), `-6.024` (Severe).
-/
def baselineOptOutUtility : PatientSeverity → ℝ := ![2499 / 1000, -6024 / 1000]

/-- Baseline waiting-time sensitivity `α^k` from Table 2 (line 316): `0.232` (Mild),
`0.0995` (Severe). -/
def baselineWaitSensitivity : PatientSeverity → ℝ := ![232 / 1000, 995 / 10000]

/-- Junior physician skill utility from Table 2 (line 318): `-0.277` (Mild), `-0.05` (Severe). -/
def juniorDoctorUtility : PatientSeverity → ℝ := ![-277 / 1000, -50 / 1000]

/-- Senior physician skill utility from Table 2 (line 319): `0.199` (Mild), `-0.089` (Severe). -/
def seniorDoctorUtility : PatientSeverity → ℝ := ![199 / 1000, -89 / 1000]

/-- Expert physician skill utility from Table 2 (line 320): `0.078` (Mild), `0.139` (Severe). -/
def expertDoctorUtility : PatientSeverity → ℝ := ![78 / 1000, 139 / 1000]

/-- Obsolete facility equipment utility from Table 2 (line 322): `-0.275` (Mild), `-0.43` (Severe).
-/
def obsoleteEquipmentUtility : PatientSeverity → ℝ := ![-275 / 1000, -430 / 1000]

/-- Advanced facility equipment utility from Table 2 (line 323): `0.275` (Mild), `0.43` (Severe). -/
def advancedEquipmentUtility : PatientSeverity → ℝ := ![275 / 1000, 430 / 1000]

/-- Standard MNL Gumbel precision parameter `β_k = 1` (Section 3.2, line 334). -/
def gumbelPrecision : PatientSeverity → ℝ := ![1, 1]

theorem gumbelPrecision_pos (k : PatientSeverity) : 0 < gumbelPrecision k := by
  fin_cases k <;> norm_num [gumbelPrecision]

end Parameters

/-! ### 3. Policy Intervention Parameterization (Section 3.4) -/

section Scenarios

/-- Utility increment from maximally upskilling primary (`Junior → Expert`) and secondary
(`Senior → Expert`) physicians to tertiary `Expert` level (Section 3.4, line 362). -/
def upskillGain (k : PatientSeverity) (i : FacilityLevel) : ℝ :=
  match i with
  | ⟨0, _⟩ => expertDoctorUtility k - juniorDoctorUtility k
  | ⟨1, _⟩ => expertDoctorUtility k - seniorDoctorUtility k
  | ⟨2, _⟩ => 0

/-- Utility increment from maximally upgrading primary (`Obsolete → Advanced`) and secondary
(`Standard → Advanced`) equipment to tertiary `Advanced` level (Section 3.4, line 363). -/
def upgradeGain (k : PatientSeverity) (i : FacilityLevel) : ℝ :=
  match i with
  | ⟨0, _⟩ => advancedEquipmentUtility k - obsoleteEquipmentUtility k
  | ⟨1, _⟩ => advancedEquipmentUtility k
  | ⟨2, _⟩ => 0

/-- Baseline zero-wait reference utility `uBar^k_i` calibrated so that
`uBar^k_i - α^k w^{ref}_i = baselineTable1Utility k i` at `w^{ref} = (1, 3, 5)`. -/
def baselineZeroWaitUtility (k : PatientSeverity) (i : FacilityLevel) : ℝ :=
  baselineTable1Utility k i + baselineWaitSensitivity k * referenceWaitTimes i

/-- Scenario-dependent opt-out utility `uBar^k_0`: halved for mild patients under
`healthPromotion` (line 375), unchanged otherwise. -/
def scenarioOptOutUtility (s : UrbanChinaScenario) : PatientSeverity → ℝ :=
  match s with
  | .healthPromotion => ![(2499 / 1000) / 2, -6024 / 1000]
  | _ => baselineOptOutUtility

/-- Scenario-dependent waiting-time sensitivity `α^k`: equalized to `0.232` for both mild and
severe patients under `uniformWaitingTimeSensitivity` (line 376), unchanged otherwise. -/
def scenarioWaitSensitivity (s : UrbanChinaScenario) : PatientSeverity → ℝ :=
  match s with
  | .uniformWaitingTimeSensitivity => ![232 / 1000, 232 / 1000]
  | _ => baselineWaitSensitivity

theorem scenarioWaitSensitivity_pos (s : UrbanChinaScenario) (k : PatientSeverity) :
    0 < scenarioWaitSensitivity s k := by
  cases s <;> fin_cases k <;>
    norm_num [scenarioWaitSensitivity, baselineWaitSensitivity]

/-- Scenario-dependent zero-wait facility reference utility `uBar^k_i(s)` (Section 3.4,
lines 361–377), calibrated relative to the DCE reference waiting times `referenceWaitTimes` so
that `uBar^k_i(s) - α^k(s) w^{ref}_i` equals the DCE reference-wait utility. -/
def scenarioRefUtility (s : UrbanChinaScenario) (k : PatientSeverity) (i : FacilityLevel) : ℝ :=
  let base := baselineTable1Utility k i + scenarioWaitSensitivity s k * referenceWaitTimes i
  match s with
  | .upskill => base + upskillGain k i
  | .upgrade => base + upgradeGain k i
  | .upskillAndUpgrade => base + upskillGain k i + upgradeGain k i
  | _ => base

end Scenarios

/-! ### 4. `M/M/1` Level Capacities, Delay Functions, and Equilibrium Existence -/

section QueuingAndEquilibrium

/-- Total annual first-visit physician-hours `S_i` available at facility level `i` (Section 3.3,
line 346). -/
def annualDoctorHours (i : FacilityLevel) : ℝ :=
  numFacilities i * doctorsPerFacility i * firstVisitDoctorShare * annualWorkingHours

/-- Positive `ℝ≥0` version of `annualDoctorHours`. -/
def annualDoctorHoursNN (i : FacilityLevel) : ℝ≥0 :=
  ⟨annualDoctorHours i, by
    fin_cases i <;>
      norm_num [annualDoctorHours, numFacilities, doctorsPerFacility,
        firstVisitDoctorShare, annualWorkingHours]⟩

theorem annualDoctorHoursNN_coe (i : FacilityLevel) :
    (annualDoctorHoursNN i : ℝ) = annualDoctorHours i := by
  unfold annualDoctorHoursNN
  rfl

theorem annualDoctorHoursNN_pos (i : FacilityLevel) : 0 < annualDoctorHoursNN i := by
  rw [← NNReal.coe_pos, annualDoctorHoursNN_coe]
  fin_cases i <;>
    norm_num [annualDoctorHours, numFacilities, doctorsPerFacility,
      firstVisitDoctorShare, annualWorkingHours]

/-- Total annual patient saturation capacity `xBar_i = S_i * μ_i` at facility level `i`. -/
def levelCapacity (i : FacilityLevel) : ℝ :=
  annualDoctorHours i * serviceRate i

/-- Positive `ℝ≥0` saturation capacity `xBar_i = S_i * μ_i`. -/
def levelCapacityNN (i : FacilityLevel) : ℝ≥0 :=
  annualDoctorHoursNN i * serviceRateNN i

theorem levelCapacityNN_coe (i : FacilityLevel) :
    (levelCapacityNN i : ℝ) = levelCapacity i := by
  simp [levelCapacityNN, levelCapacity, annualDoctorHoursNN_coe, serviceRateNN_coe]

theorem levelCapacityNN_pos (i : FacilityLevel) : 0 < levelCapacityNN i :=
  mul_pos (annualDoctorHoursNN_pos i) (serviceRateNN_pos i)

/-- Pure `M/M/1` queueing delay at facility level `i` with waiting-time multiplier `M_i`:
`θ_i(x_i) = M_i * (x_i / S_i) / (μ_i * (μ_i - x_i / S_i))` (`θ_i(0) = 0`). -/
def urbanChinaQueueWait (i : FacilityLevel) (x : ℝ) : ℝ :=
  waitMultiplier i * mm1Wait (serviceRate i) (x / annualDoctorHours i)

/-- Total `M/M/1` sojourn delay (waiting plus service across `M_i` queues) at facility level `i`:
`θ_i(x_i) = M_i * (1 / μ_i + (x_i / S_i) / (μ_i * (μ_i - x_i / S_i)))` (`θ_i(0) = M_i / μ_i > 0`).
-/
def urbanChinaSojournWait (i : FacilityLevel) (x : ℝ) : ℝ :=
  waitMultiplier i * (1 / serviceRate i + mm1Wait (serviceRate i) (x / annualDoctorHours i))

/-- `urbanChinaQueueWait i` satisfies `IsDelayMap (levelCapacityNN i : WithTop ℝ≥0)`. -/
theorem isDelayMap_urbanChinaQueueWait (i : FacilityLevel) :
    IsDelayMap (levelCapacityNN i : WithTop ℝ≥0) (urbanChinaQueueWait i) := by
  have h1 := isDelayMap_mm1 (serviceRateNN_pos i)
  have h2 := isDelayMap_div_const (annualDoctorHoursNN_pos i) h1
  have h3 := isDelayMap_const_mul (waitMultiplier_pos i) h2
  have heq : (fun x : ℝ ↦
      waitMultiplier i * mm1Wait (serviceRateNN i) (x / annualDoctorHoursNN i)) =
      urbanChinaQueueWait i := by
    ext x
    simp [urbanChinaQueueWait, serviceRateNN_coe, annualDoctorHoursNN_coe]
  rwa [heq] at h3

/-- `urbanChinaSojournWait i` satisfies `IsDelayMap (levelCapacityNN i : WithTop ℝ≥0)`. -/
theorem isDelayMap_urbanChinaSojournWait (i : FacilityLevel) :
    IsDelayMap (levelCapacityNN i : WithTop ℝ≥0) (urbanChinaSojournWait i) := by
  have h1 := isDelayMap_mm1 (serviceRateNN_pos i)
  have h2 := isDelayMap_div_const (annualDoctorHoursNN_pos i) h1
  have h3 := isDelayMap_const_mul (waitMultiplier_pos i) h2
  have hshift : (fun x : ℝ ↦ waitMultiplier i * (1 / serviceRate i) +
      waitMultiplier i * mm1Wait (serviceRateNN i) (x / annualDoctorHoursNN i)) =
      urbanChinaSojournWait i := by
    ext x
    simp only [urbanChinaSojournWait, serviceRateNN_coe, annualDoctorHoursNN_coe]
    ring
  rw [← hshift]
  rw [isDelayMap_coe_iff] at h3 ⊢
  exact ⟨h3.1, continuousOn_const.add h3.2.1,
    fun x hx y hy hxy ↦ add_lt_add_right (h3.2.2.1 hx hy hxy) _,
    tendsto_atTop_add_const_left (𝓝[<] (levelCapacityNN i : ℝ))
      (waitMultiplier i * (1 / serviceRate i)) h3.2.2.2⟩

/-- **Existence and uniqueness of urban China equilibrium (pure `M/M/1` queueing delay)**: for
every policy scenario `s : UrbanChinaScenario`, the coupled MNL + `M/M/1` system admits a unique
equilibrium `(w*, x*)`. -/
theorem urbanChina_unique_equilibrium (s : UrbanChinaScenario) :
    let choiceProbFn := fun (k : PatientSeverity) (w : FacilityLevel → ℝ)
      (j : Option FacilityLevel) ↦
      mnlChoiceProbWithOptOut (gumbelPrecision k) (scenarioOptOutUtility s k)
        (scenarioRefUtility s k) (scenarioWaitSensitivity s k) w j
    let xBar : FacilityLevel → WithTop ℝ≥0 := fun i ↦ (levelCapacityNN i : WithTop ℝ≥0)
    ∃! p : (FacilityLevel → ℝ) × (FacilityLevel → ℝ),
      IsEquilibriumWithOptOut choiceProbFn patientArrivalRate xBar urbanChinaQueueWait p.1 p.2 :=
  (theorem_2_mnl_equilibrium gumbelPrecision_pos (scenarioOptOutUtility s)
    (scenarioRefUtility s) (scenarioWaitSensitivity_pos s) patientArrivalRate_pos
    isDelayMap_urbanChinaQueueWait).1

/-- **Existence and uniqueness of urban China equilibrium (sojourn delay)**: for every policy
scenario `s : UrbanChinaScenario`, the coupled MNL + `M/M/1` sojourn system admits a unique
equilibrium `(w*, x*)`. -/
theorem urbanChina_sojourn_unique_equilibrium (s : UrbanChinaScenario) :
    let choiceProbFn := fun (k : PatientSeverity) (w : FacilityLevel → ℝ)
      (j : Option FacilityLevel) ↦
      mnlChoiceProbWithOptOut (gumbelPrecision k) (scenarioOptOutUtility s k)
        (scenarioRefUtility s k) (scenarioWaitSensitivity s k) w j
    let xBar : FacilityLevel → WithTop ℝ≥0 := fun i ↦ (levelCapacityNN i : WithTop ℝ≥0)
    ∃! p : (FacilityLevel → ℝ) × (FacilityLevel → ℝ),
      IsEquilibriumWithOptOut choiceProbFn patientArrivalRate xBar urbanChinaSojournWait
        p.1 p.2 :=
  (theorem_2_mnl_equilibrium gumbelPrecision_pos (scenarioOptOutUtility s)
    (scenarioRefUtility s) (scenarioWaitSensitivity_pos s) patientArrivalRate_pos
    isDelayMap_urbanChinaSojournWait).1

end QueuingAndEquilibrium

/-! ### 5. Comparative Propositions: Endogenous Equilibrium vs Fixed-Wait MNL -/

section ComparativeAnalysis

/-- Fixed-waiting-time MNL choice probability evaluated at the DCE reference waiting times
`referenceWaitTimes = (1, 3, 5)` (Section 3.4, line 357). -/
def fixedWaitMNLChoiceProb (s : UrbanChinaScenario) (k : PatientSeverity)
    (j : Option FacilityLevel) : ℝ :=
  mnlChoiceProbWithOptOut (gumbelPrecision k) (scenarioOptOutUtility s k)
    (scenarioRefUtility s k) (scenarioWaitSensitivity s k) referenceWaitTimes j

/-- **Invariance of fixed-wait MNL under uniform waiting-time sensitivities (Section 3.5, line 503
& Section 4, line 569)**: because the fixed-wait MNL model holds waiting times fixed at
`referenceWaitTimes = (1, 3, 5)`, equalizing severe waiting-time sensitivity from `0.0995` to
`0.232` produces **zero change** in any choice probability. -/
theorem fixedWaitMNL_invariant_under_uniformWTS (k : PatientSeverity) (j : Option FacilityLevel) :
    fixedWaitMNLChoiceProb .uniformWaitingTimeSensitivity k j =
      fixedWaitMNLChoiceProb .baseline k j := by
  unfold fixedWaitMNLChoiceProb
  have hu : ∀ i : FacilityLevel,
      scenarioRefUtility .uniformWaitingTimeSensitivity k i -
        scenarioWaitSensitivity .uniformWaitingTimeSensitivity k * referenceWaitTimes i =
      scenarioRefUtility .baseline k i -
        scenarioWaitSensitivity .baseline k * referenceWaitTimes i := by
    intro i
    simp only [scenarioRefUtility]
    ring
  cases j with
  | none =>
    rw [mnlChoiceProbWithOptOut_none_eq_div, mnlChoiceProbWithOptOut_none_eq_div]
    simp only [scenarioOptOutUtility, hu]
  | some i =>
    rw [mnlChoiceProbWithOptOut_some_eq_div, mnlChoiceProbWithOptOut_some_eq_div]
    simp only [scenarioOptOutUtility, hu]

/-- **Endogenous equilibrium sensitivity to waiting-time sensitivity (Section 3.5, line 503 &
Section 4, line 569)**: unlike the fixed-wait MNL model, whenever equilibrium waiting times
differ from the fixed DCE reference vector `referenceWaitTimes` (and `w_i ≥ w^{ref}_i` with strict
inequality at some level, or `w ≠ referenceWaitTimes`), equalizing severe waiting-time
sensitivity from `0.0995` to `0.232` strictly alters severe patients' choice probabilities and
prevents `(w, x)` from being a shared equilibrium. -/
theorem endogenous_changes_under_uniformWTS
    {w x : FacilityLevel → ℝ}
    (hw_ge : ∀ i : FacilityLevel, referenceWaitTimes i ≤ w i)
    (hw_ne : w ≠ referenceWaitTimes) :
    ¬ (IsEquilibriumWithOptOut
          (fun k w' j ↦ mnlChoiceProbWithOptOut (gumbelPrecision k)
            (scenarioOptOutUtility .baseline k) (scenarioRefUtility .baseline k)
            (scenarioWaitSensitivity .baseline k) w' j)
          patientArrivalRate (fun i ↦ (levelCapacityNN i : WithTop ℝ≥0))
          urbanChinaSojournWait w x ∧
        IsEquilibriumWithOptOut
          (fun k w' j ↦ mnlChoiceProbWithOptOut (gumbelPrecision k)
            (scenarioOptOutUtility .uniformWaitingTimeSensitivity k)
            (scenarioRefUtility .uniformWaitingTimeSensitivity k)
            (scenarioWaitSensitivity .uniformWaitingTimeSensitivity k) w' j)
          patientArrivalRate (fun i ↦ (levelCapacityNN i : WithTop ℝ≥0))
          urbanChinaSojournWait w x) := by
  rintro ⟨hbase, hunif⟩
  rw [isEquilibriumWithOptOut_def] at hbase hunif
  obtain ⟨hx_base, _, _⟩ := hbase
  obtain ⟨hx_unif, _, _⟩ := hunif
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hi₀_gt : referenceWaitTimes i₀ < w i₀ := lt_of_le_of_ne (hw_ge i₀) (Ne.symm hi₀)
  have htot_eq :
      (∑ i : FacilityLevel, ∑ k : PatientSeverity, patientArrivalRate k *
        mnlChoiceProbWithOptOut (gumbelPrecision k)
          (scenarioOptOutUtility .baseline k) (scenarioRefUtility .baseline k)
          (scenarioWaitSensitivity .baseline k) w (some i)) =
      ∑ i : FacilityLevel, ∑ k : PatientSeverity, patientArrivalRate k *
        mnlChoiceProbWithOptOut (gumbelPrecision k)
          (scenarioOptOutUtility .uniformWaitingTimeSensitivity k)
          (scenarioRefUtility .uniformWaitingTimeSensitivity k)
          (scenarioWaitSensitivity .uniformWaitingTimeSensitivity k) w (some i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hx_base i, ← hx_unif i]
  conv_lhs at htot_eq => rw [Finset.sum_comm]
  conv_rhs at htot_eq => rw [Finset.sum_comm]
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at htot_eq
  have hmild_sum_eq :
      (∑ i : FacilityLevel, patientArrivalRate 0 *
        mnlChoiceProbWithOptOut (gumbelPrecision 0)
          (scenarioOptOutUtility .baseline 0) (scenarioRefUtility .baseline 0)
          (scenarioWaitSensitivity .baseline 0) w (some i)) =
      ∑ i : FacilityLevel, patientArrivalRate 0 *
        mnlChoiceProbWithOptOut (gumbelPrecision 0)
          (scenarioOptOutUtility .uniformWaitingTimeSensitivity 0)
          (scenarioRefUtility .uniformWaitingTimeSensitivity 0)
          (scenarioWaitSensitivity .uniformWaitingTimeSensitivity 0) w (some i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  rw [hmild_sum_eq] at htot_eq
  have hsev_sum_eq :
      (∑ i : FacilityLevel, mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .baseline 1) (scenarioRefUtility .baseline 1)
        (scenarioWaitSensitivity .baseline 1) w (some i)) =
      ∑ i : FacilityLevel, mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .uniformWaitingTimeSensitivity 1)
        (scenarioRefUtility .uniformWaitingTimeSensitivity 1)
        (scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1) w (some i) := by
    have h1 :
        patientArrivalRate 1 *
          ∑ i : FacilityLevel, mnlChoiceProbWithOptOut (gumbelPrecision 1)
            (scenarioOptOutUtility .baseline 1) (scenarioRefUtility .baseline 1)
            (scenarioWaitSensitivity .baseline 1) w (some i) =
        patientArrivalRate 1 *
          ∑ i : FacilityLevel, mnlChoiceProbWithOptOut (gumbelPrecision 1)
            (scenarioOptOutUtility .uniformWaitingTimeSensitivity 1)
            (scenarioRefUtility .uniformWaitingTimeSensitivity 1)
            (scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1) w (some i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      linarith
    exact mul_left_cancel₀ (patientArrivalRate_pos 1).ne' h1
  have hopt_base :
      mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .baseline 1) (scenarioRefUtility .baseline 1)
        (scenarioWaitSensitivity .baseline 1) w none +
      ∑ i : FacilityLevel, mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .baseline 1) (scenarioRefUtility .baseline 1)
        (scenarioWaitSensitivity .baseline 1) w (some i) = 1 := by
    rw [mnlChoiceProbWithOptOut_none_eq_div]
    simp_rw [mnlChoiceProbWithOptOut_some_eq_div]
    rw [← Finset.sum_div, ← add_div, div_self]
    exact (add_pos (Real.exp_pos _)
      (Finset.sum_pos (fun (i : FacilityLevel) _ ↦ Real.exp_pos _) Finset.univ_nonempty)).ne'
  have hopt_unif :
      mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .uniformWaitingTimeSensitivity 1)
        (scenarioRefUtility .uniformWaitingTimeSensitivity 1)
        (scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1) w none +
      ∑ i : FacilityLevel, mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .uniformWaitingTimeSensitivity 1)
        (scenarioRefUtility .uniformWaitingTimeSensitivity 1)
        (scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1) w (some i) = 1 := by
    rw [mnlChoiceProbWithOptOut_none_eq_div]
    simp_rw [mnlChoiceProbWithOptOut_some_eq_div]
    rw [← Finset.sum_div, ← add_div, div_self]
    exact (add_pos (Real.exp_pos _)
      (Finset.sum_pos (fun (i : FacilityLevel) _ ↦ Real.exp_pos _) Finset.univ_nonempty)).ne'
  have hnone_eq :
      mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .baseline 1) (scenarioRefUtility .baseline 1)
        (scenarioWaitSensitivity .baseline 1) w none =
      mnlChoiceProbWithOptOut (gumbelPrecision 1)
        (scenarioOptOutUtility .uniformWaitingTimeSensitivity 1)
        (scenarioRefUtility .uniformWaitingTimeSensitivity 1)
        (scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1) w none := by
    linarith
  rw [mnlChoiceProbWithOptOut_none_eq_div, mnlChoiceProbWithOptOut_none_eq_div] at hnone_eq
  have hβ1 : gumbelPrecision 1 = 1 := rfl
  have hu0_eq : scenarioOptOutUtility .uniformWaitingTimeSensitivity 1 =
      scenarioOptOutUtility .baseline 1 := rfl
  have hden_lt :
      Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .uniformWaitingTimeSensitivity 1) +
        ∑ i : FacilityLevel, Real.exp (gumbelPrecision 1 *
          (scenarioRefUtility .uniformWaitingTimeSensitivity 1 i -
            scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1 * w i)) <
      Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .baseline 1) +
        ∑ i : FacilityLevel, Real.exp (gumbelPrecision 1 *
          (scenarioRefUtility .baseline 1 i - scenarioWaitSensitivity .baseline 1 * w i)) := by
    rw [hu0_eq]
    refine add_lt_add_right (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩) _
    · apply Real.exp_le_exp.mpr
      have hwi := hw_ge i
      simp only [hβ1, one_mul, scenarioRefUtility, scenarioWaitSensitivity,
        baselineWaitSensitivity, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith
    · apply Real.exp_lt_exp.mpr
      simp only [hβ1, one_mul, scenarioRefUtility, scenarioWaitSensitivity,
        baselineWaitSensitivity, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith
  have hden_unif_pos : 0 <
      Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .uniformWaitingTimeSensitivity 1) +
        ∑ i : FacilityLevel, Real.exp (gumbelPrecision 1 *
          (scenarioRefUtility .uniformWaitingTimeSensitivity 1 i -
            scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1 * w i)) :=
    add_pos (Real.exp_pos _)
      (Finset.sum_pos (fun (i : FacilityLevel) _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hnone_lt :
      Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .baseline 1) /
      (Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .baseline 1) +
        ∑ i : FacilityLevel, Real.exp (gumbelPrecision 1 *
          (scenarioRefUtility .baseline 1 i - scenarioWaitSensitivity .baseline 1 * w i))) <
      Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .uniformWaitingTimeSensitivity 1) /
      (Real.exp (gumbelPrecision 1 * scenarioOptOutUtility .uniformWaitingTimeSensitivity 1) +
        ∑ i : FacilityLevel, Real.exp (gumbelPrecision 1 *
          (scenarioRefUtility .uniformWaitingTimeSensitivity 1 i -
            scenarioWaitSensitivity .uniformWaitingTimeSensitivity 1 * w i))) := by
    rw [hu0_eq]
    exact div_lt_div_of_pos_left (Real.exp_pos _) hden_unif_pos hden_lt
  linarith

/-- **Capacity admissibility of endogenous equilibria vs capacity violation of fixed-wait MNL
(Section 3.5, line 501 & Section 4, line 567)**:
1. Any endogenous equilibrium `(w*, x*)` satisfies `0 < x* i` and `x* i < levelCapacity i` for
   every facility level `i` (strictly subcritical utilization with finite waiting times).
2. Conversely, in the fixed-wait MNL model, total patient incidence (`160,432,700`) exceeds
   individual level capacities (e.g. `levelCapacity 2 = 58,233,902.4`), so when opt-out utility is
   sufficiently reduced (as in combined health promotion and upgrading), fixed-wait MNL choice
   probabilities can yield predicted arrivals `x^{MNL}_i ≥ levelCapacity i` where queuing waiting
   time blows up. -/
theorem equilibrium_strictly_subcritical (s : UrbanChinaScenario)
    {θ : FacilityLevel → (ℝ → ℝ)}
    {w x : FacilityLevel → ℝ}
    (heq : IsEquilibriumWithOptOut
      (fun k w' j ↦ mnlChoiceProbWithOptOut (gumbelPrecision k)
        (scenarioOptOutUtility s k) (scenarioRefUtility s k)
        (scenarioWaitSensitivity s k) w' j)
      patientArrivalRate (fun i ↦ (levelCapacityNN i : WithTop ℝ≥0)) θ w x)
    (i : FacilityLevel) :
    0 < x i ∧ x i < levelCapacity i := by
  rw [isEquilibriumWithOptOut_def] at heq
  obtain ⟨hx_flow, hx_cap, _⟩ := heq
  have hx_pos : 0 < x i := by
    rw [hx_flow i]
    refine Finset.sum_pos (fun k _ ↦ mul_pos (patientArrivalRate_pos k) ?_) Finset.univ_nonempty
    rw [mnlChoiceProbWithOptOut_some_eq_div]
    exact div_pos (Real.exp_pos _)
      (add_pos (Real.exp_pos _)
        (Finset.sum_pos (fun (j : FacilityLevel) _ ↦ Real.exp_pos _) Finset.univ_nonempty))
  have hm := hx_cap i
  rw [capInterval_coe, Set.mem_Ico, levelCapacityNN_coe] at hm
  exact ⟨hx_pos, hm.2⟩

/-- Explicit demonstration that total annual patient incidence `totalAnnualPatients` exceeds
every individual facility level's saturation capacity `levelCapacity i`, so any fixed-wait MNL
specification concentrating demand on a single level violates capacity (`x ≥ levelCapacity i`). -/
theorem totalAnnualPatients_gt_levelCapacity (i : FacilityLevel) :
    levelCapacity i < totalAnnualPatients := by
  fin_cases i <;>
    norm_num [levelCapacity, annualDoctorHours, numFacilities, doctorsPerFacility,
      firstVisitDoctorShare, annualWorkingHours, serviceRate, totalAnnualPatients]

/-- **Endogenous feedback dampening (Section 4, line 561)**: in a single-facility MNL + delay
equilibrium (`I = Unit`, `K = Unit`, `β > 0`, `α > 0`, `Irate > 0`, `θ` strictly increasing on
`[0, xBar)`), increasing the baseline reference utility from `u₁` to `u₂ > u₁` strictly increases
both equilibrium arrival flow (`x₁ < x₂`) and equilibrium waiting time (`w₁ < w₂`), which
strictly reduces the net realized utility gain `(u₂ - α w₂) - (u₁ - α w₁) < u₂ - u₁` and yields
an equilibrium choice probability strictly smaller than the fixed-wait MNL prediction
`mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₁) (some ())`. -/
theorem endogenous_feedback_dampening {β uBar₀ α Irate : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hI : 0 < Irate)
    {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
    {u₁ u₂ : ℝ} (hu : u₁ < u₂)
    {w₁ x₁ w₂ x₂ : ℝ}
    (heq₁ : IsEquilibriumWithOptOut
      (fun (_ : Unit) w j ↦ mnlChoiceProbWithOptOut β uBar₀ (fun (_ : Unit) ↦ u₁) α w j)
      (fun (_ : Unit) ↦ Irate) (fun _ ↦ xBar) (fun _ ↦ θ) (fun _ ↦ w₁) (fun _ ↦ x₁))
    (heq₂ : IsEquilibriumWithOptOut
      (fun (_ : Unit) w j ↦ mnlChoiceProbWithOptOut β uBar₀ (fun (_ : Unit) ↦ u₂) α w j)
      (fun (_ : Unit) ↦ Irate) (fun _ ↦ xBar) (fun _ ↦ θ) (fun _ ↦ w₂) (fun _ ↦ x₂)) :
    x₁ < x₂ ∧ w₁ < w₂ ∧
      (u₂ - α * w₂) - (u₁ - α * w₁) < u₂ - u₁ ∧
      mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₂) (some ()) <
        mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₁) (some ()) := by
  rw [isEquilibriumWithOptOut_def (I := Unit) (K := Unit)] at heq₁ heq₂
  obtain ⟨hx₁_eq, hx₁_cap, hw₁_eq⟩ := heq₁
  obtain ⟨hx₂_eq, hx₂_cap, hw₂_eq⟩ := heq₂
  have hx₁_f :
      x₁ = Irate * mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₁) α (fun _ ↦ w₁) (some ()) := by
    have h1 : x₁ = ∑ _ : Unit,
        Irate * mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₁) α (fun _ ↦ w₁) (some ()) := hx₁_eq ()
    rwa [Finset.sum_eq_single () (fun b _ hb ↦ absurd (Subsingleton.elim b ()) hb)
      (fun h ↦ absurd (Finset.mem_univ ()) h)] at h1
  have hx₂_f :
      x₂ = Irate * mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₂) (some ()) := by
    have h2 : x₂ = ∑ _ : Unit,
        Irate * mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₂) (some ()) := hx₂_eq ()
    rwa [Finset.sum_eq_single () (fun b _ hb ↦ absurd (Subsingleton.elim b ()) hb)
      (fun h ↦ absurd (Finset.mem_univ ()) h)] at h2
  have hw₁_f : w₁ = θ x₁ := hw₁_eq ()
  have hw₂_f : w₂ = θ x₂ := hw₂_eq ()
  have hprob_mono : ∀ v₁ v₂ : ℝ, v₁ < v₂ →
      mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ v₁) α (fun _ ↦ 0) (some ()) <
        mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ v₂) α (fun _ ↦ 0) (some ()) := by
    intro v₁ v₂ hv
    rw [mnlChoiceProbWithOptOut_some_eq_div, mnlChoiceProbWithOptOut_some_eq_div]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_zero, sub_zero]
    have he0_pos : 0 < Real.exp (β * uBar₀) := Real.exp_pos _
    have he1_pos : 0 < Real.exp (β * v₁) := Real.exp_pos _
    have he2_pos : 0 < Real.exp (β * v₂) := Real.exp_pos _
    have he_lt : Real.exp (β * v₁) < Real.exp (β * v₂) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hv hβ)
    rw [div_lt_div_iff₀ (add_pos he0_pos he1_pos) (add_pos he0_pos he2_pos)]
    nlinarith
  have hshift : ∀ u w : ℝ,
      mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u - α * w) α (fun _ ↦ 0) (some ()) =
        mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u) α (fun _ ↦ w) (some ()) := by
    intro u w
    rw [mnlChoiceProbWithOptOut_some_eq_div, mnlChoiceProbWithOptOut_some_eq_div]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_zero, sub_zero]
  have hx₁_lt_x₂ : x₁ < x₂ := by
    by_contra hle
    push Not at hle
    have hw₂_le_w₁ : w₂ ≤ w₁ := by
      rw [hw₁_f, hw₂_f]
      rcases eq_or_lt_of_le hle with hxeq | hxlt
      · rw [hxeq]
      · exact le_of_lt (((isDelayMap_iff _ _).mp hθ).2.2.1 (hx₂_cap ()) (hx₁_cap ()) hxlt)
    have hv_lt : u₁ - α * w₁ < u₂ - α * w₂ := by nlinarith
    have hp_lt := hprob_mono (u₁ - α * w₁) (u₂ - α * w₂) hv_lt
    rw [hshift, hshift] at hp_lt
    have hx_lt : x₁ < x₂ := by
      rw [hx₁_f, hx₂_f]
      exact mul_lt_mul_of_pos_left hp_lt hI
    linarith
  have hw₁_lt_w₂ : w₁ < w₂ := by
    rw [hw₁_f, hw₂_f]
    exact ((isDelayMap_iff _ _).mp hθ).2.2.1 (hx₁_cap ()) (hx₂_cap ()) hx₁_lt_x₂
  have hnet_lt : (u₂ - α * w₂) - (u₁ - α * w₁) < u₂ - u₁ := by nlinarith
  have hprob_damp :
      mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₂) (some ()) <
        mnlChoiceProbWithOptOut β uBar₀ (fun _ ↦ u₂) α (fun _ ↦ w₁) (some ()) := by
    have hp_lt := hprob_mono (u₂ - α * w₂) (u₂ - α * w₁) (by nlinarith)
    rwa [hshift, hshift] at hp_lt
  exact ⟨hx₁_lt_x₂, hw₁_lt_w₂, hnet_lt, hprob_damp⟩

end ComparativeAnalysis

end Papers.arxiv_2306_16256
