module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Thul and Warren B. Powell,
   "An Information-Collecting Drone Management Problem for Wildfire Mitigation",
   arXiv:2301.07013 (v1), https://arxiv.org/abs/2301.07013v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_07013.Environment
public import Papers.arxiv_2301_07013.FuelBeliefUpdates
public import Papers.arxiv_2301_07013.IgnitionForecast
import Mathlib.Probability.Moments.Variance

/-!
# Agent State Transitions, Finite-Horizon Objectives, and Heuristic Policies

Formalization of the drone and helicopter state transitions and finite-horizon objectives, the
helicopter probabilistic direct lookahead (`DLA-1`) and hybrid cost-function / direct-lookahead
(`CFA-DLA`) extinguishing policies, the multinomial interval-estimation metric, and the myopic
drone `PFA-CFA` hybrid policy with feasible-set projection from Lawrence Thul and Warren B. Powell,
*An Information-Collecting Drone Management Problem for Wildfire Mitigation*
(`WF_Belief.tex`, `arXiv:2301.07013v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_07013`.

- **Agent state transitions & finite-horizon objectives**: `droneStateTransition`,
  `heliStateTransition`, `cumulativeCost`, `expectedCumulativeCost`,
  `expectedCumulativeCost_eq_sum_integral`, `expectedCumulativeCost_nonneg`.
- **Helicopter policies (`DLA-1` and `CFA-DLA`)**: `heliDla1Score`,
  `heliDla1Score_oneHot_eq_dotProduct`, `IsHeliDla1Decision`, `exists_isHeliDla1Decision`,
  `heliCfaDlaScore`, `heliCfaDlaScore_oneHot_eq_dotProduct`, `integral_heliCfaDla_eq_score`,
  `IsHeliCfaDlaDecision`, `exists_isHeliCfaDlaDecision`.
- **Drone feasible decisions, interval estimation metric, and myopic `PFA-CFA` hybrid**:
  `IsFeasibleDroneDecision`, `reachMask_isSymm`, `isFeasibleDroneDecision_oneHot_iff`,
  `isFeasibleDroneDecision_self`, `ieMean`, `ieStd`, `ieMetric`,
  `integral_cost_burning_eq_ieMean`, `cost_mul_sqrt_second_moment_sub_sq_eq_ieStd`,
  `dronePfaReturnHome`, `droneCfaScore`, `droneCfaScore_oneHot_eq_dotProduct`,
  `IsDroneCfaDecision`, `exists_isDroneCfaDecision`, `IsFeasibleZoneProjection`,
  `exists_isFeasibleZoneProjection`, `isFeasibleZoneProjection_self_of_le`, `droneHybridRaw`,
  `IsDroneHybridDecision`, `exists_isDroneHybridDecision`.

## Source correspondence

Formalizes `WF_Belief.tex` (`arXiv:2301.07013v1`):
- Section 4.2.2 (, lines 880–918) and Section 4.3
  (, lines 920–945): `droneStateTransition`, `heliStateTransition`,
  `cumulativeCost`, `expectedCumulativeCost`.
- Section 5.1 (, lines 964–981): `heliDla1Score`, `IsHeliDla1Decision`
  (noting line 971 writes `\max` where the prose selects an `\arg\max` zone and writes
  `\mathcal{Z}_t^{ext}(x_t^{heli})` for the extinguishing footprint
  `\mathcal{Z}_t^{heli}(x_t^{heli})`), `heliCfaDlaScore`, `integral_heliCfaDla_eq_score`,
  `IsHeliCfaDlaDecision`.
- Section 5.2.1 (Myopic `PFA-CFA` hybrid, lines 989–1018): `IsFeasibleDroneDecision`, `ieMean`,
  `ieStd`, `ieMetric`, `integral_cost_burning_eq_ieMean`,
  `cost_mul_sqrt_second_moment_sub_sq_eq_ieStd`, `dronePfaReturnHome`, `droneCfaScore`,
  `IsDroneCfaDecision`, `IsFeasibleZoneProjection`, `droneHybridRaw`, `IsDroneHybridDecision`.

## Formalization notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2301_07013

/-! ### 1. Agent state transitions and finite-horizon objectives -/

section TransitionsAndObjectives

/-- One-step drone state transition updating physical location to `xDrone`, battery via
`nextBattery`, wind measurements to `(uNext, phiNext)`, extinguished zones via
`extinguishedSetUpdate`, and the belief state via `updateBeliefState`. -/
def droneStateTransition {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (zp : Z → ZoneParams) (s : DroneState Z) (ρHeli : ℝ) (xHeli xDrone : Z → ℝ)
    (uNext phiNext : ℝ) (obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) :
    DroneState Z where
  pos := xDrone
  batt := nextBattery s.batt
  windSpeed := uNext
  windDir := phiNext
  extSet := extinguishedSetUpdate s.extSet ρHeli xHeli
  belief := updateBeliefState zp s.belief (extinguishedSetUpdate s.extSet ρHeli xHeli) obsSet
    fK kHat gBar postVar qHat

/-- Updated physical location of `droneStateTransition` equals `xDrone`. -/
@[simp, grind =]
theorem droneStateTransition_pos {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (zp : Z → ZoneParams) (s : DroneState Z) (ρHeli : ℝ) (xHeli xDrone : Z → ℝ)
    (uNext phiNext : ℝ) (obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) :
    (droneStateTransition zp s ρHeli xHeli xDrone uNext phiNext obsSet fK kHat gBar postVar
      qHat).pos = xDrone := by
  rfl

/-- Updated battery level of `droneStateTransition` equals `nextBattery s.batt`. -/
@[simp, grind =]
theorem droneStateTransition_batt {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (zp : Z → ZoneParams) (s : DroneState Z) (ρHeli : ℝ) (xHeli xDrone : Z → ℝ)
    (uNext phiNext : ℝ) (obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) :
    (droneStateTransition zp s ρHeli xHeli xDrone uNext phiNext obsSet fK kHat gBar postVar
      qHat).batt = nextBattery s.batt := by
  rfl

/-- Updated extinguished set of `droneStateTransition` equals `extinguishedSetUpdate`. -/
@[simp, grind =]
theorem droneStateTransition_extSet {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (zp : Z → ZoneParams) (s : DroneState Z) (ρHeli : ℝ) (xHeli xDrone : Z → ℝ)
    (uNext phiNext : ℝ) (obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) :
    (droneStateTransition zp s ρHeli xHeli xDrone uNext phiNext obsSet fK kHat gBar postVar
      qHat).extSet = extinguishedSetUpdate s.extSet ρHeli xHeli := by
  rfl

/-- Updated belief state of `droneStateTransition` equals `updateBeliefState`. -/
@[simp, grind =]
theorem droneStateTransition_belief {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (zp : Z → ZoneParams) (s : DroneState Z) (ρHeli : ℝ) (xHeli xDrone : Z → ℝ)
    (uNext phiNext : ℝ) (obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) :
    (droneStateTransition zp s ρHeli xHeli xDrone uNext phiNext obsSet fK kHat gBar postVar
      qHat).belief =
      updateBeliefState zp s.belief (extinguishedSetUpdate s.extSet ρHeli xHeli) obsSet
        fK kHat gBar postVar qHat := by
  rfl

/-- The drone state transition preserves monotonicity of the extinguished zone set. -/
theorem subset_droneStateTransition_extSet {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (zp : Z → ZoneParams) (s : DroneState Z) (ρHeli : ℝ) (xHeli xDrone : Z → ℝ)
    (uNext phiNext : ℝ) (obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) :
    s.extSet ⊆
      (droneStateTransition zp s ρHeli xHeli xDrone uNext phiNext obsSet fK kHat gBar postVar
        qHat).extSet := by
  rw [droneStateTransition_extSet]
  exact subset_extinguishedSetUpdate s.extSet ρHeli xHeli

/-- Helicopter state transition `S_{t+1}^{heli} = B_{t+1}^{drone}` receiving the updated belief
communicated by the drone. -/
def heliStateTransition {Z : Type*} (bNext : BeliefState Z) : HeliState Z where
  belief := bNext

/-- Belief state of `heliStateTransition bNext` equals `bNext`. -/
@[simp, grind =]
theorem heliStateTransition_belief {Z : Type*} (bNext : BeliefState Z) :
    (heliStateTransition bNext).belief = bNext := by
  rfl

/-- Cumulative finite-horizon cost `∑_{t=0}^{T-1} C(S_t^{env}, x_t^{heli})` summing `oneStepCost`
over `T` decision epochs. -/
def cumulativeCost {Z : Type*} [Fintype Z] {T : ℕ} (r : Z → ℝ) (Qnext : Fin T → Z → ℝ)
    (cFail : ℝ) (failInd : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, oneStepCost r (Qnext t) cFail (failInd t)

/-- Definitional unfolding of `cumulativeCost`. -/
theorem cumulativeCost_def {Z : Type*} [Fintype Z] {T : ℕ} (r : Z → ℝ) (Qnext : Fin T → Z → ℝ)
    (cFail : ℝ) (failInd : Fin T → ℝ) :
    cumulativeCost r Qnext cFail failInd =
      ∑ t : Fin T, oneStepCost r (Qnext t) cFail (failInd t) := by
  rfl

/-- Nonnegativity of `cumulativeCost` under nonnegative zone costs, fuel levels, penalty, and
indicators. -/
theorem cumulativeCost_nonneg {Z : Type*} [Fintype Z] {T : ℕ} {r : Z → ℝ}
    {Qnext : Fin T → Z → ℝ} {cFail : ℝ} {failInd : Fin T → ℝ}
    (hr : ∀ z, 0 ≤ r z) (hQ : ∀ t z, 0 ≤ Qnext t z) (hc : 0 ≤ cFail)
    (hf : ∀ t, 0 ≤ failInd t) :
    0 ≤ cumulativeCost r Qnext cFail failInd := by
  rw [cumulativeCost_def]
  exact Finset.sum_nonneg fun t _ ↦ oneStepCost_nonneg hr (hQ t) hc (hf t)

/-- Expected cumulative finite-horizon cost `E[∑_{t=0}^{T-1} C(S_t^{env}, x_t^{heli})]` shared by
the drone and helicopter optimization objectives. -/
def expectedCumulativeCost {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z] (P : Measure Ω) {T : ℕ}
    (r : Z → ℝ) (Qnext : Fin T → Ω → Z → ℝ) (cFail : ℝ) (failInd : Fin T → Ω → ℝ) : ℝ :=
  ∫ ω, cumulativeCost r (fun t ↦ Qnext t ω) cFail (fun t ↦ failInd t ω) ∂P

/-- Definitional unfolding of `expectedCumulativeCost`. -/
theorem expectedCumulativeCost_def {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z] (P : Measure Ω)
    {T : ℕ} (r : Z → ℝ) (Qnext : Fin T → Ω → Z → ℝ) (cFail : ℝ) (failInd : Fin T → Ω → ℝ) :
    expectedCumulativeCost P r Qnext cFail failInd =
      ∫ ω, cumulativeCost r (fun t ↦ Qnext t ω) cFail (fun t ↦ failInd t ω) ∂P := by
  rfl

/-- Expected cumulative cost decomposes as the sum of expected one-step costs when each period's
cost is integrable. -/
theorem expectedCumulativeCost_eq_sum_integral {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z]
    (P : Measure Ω) {T : ℕ} (r : Z → ℝ) (Qnext : Fin T → Ω → Z → ℝ) (cFail : ℝ)
    (failInd : Fin T → Ω → ℝ)
    (hInt : ∀ t : Fin T, Integrable (fun ω ↦ oneStepCost r (Qnext t ω) cFail (failInd t ω)) P) :
    expectedCumulativeCost P r Qnext cFail failInd =
      ∑ t : Fin T, ∫ ω, oneStepCost r (Qnext t ω) cFail (failInd t ω) ∂P := by
  rw [expectedCumulativeCost_def]
  simp_rw [cumulativeCost_def]
  exact integral_finsetSum Finset.univ fun t _ ↦ hInt t

/-- Expected cumulative cost is nonnegative when all zone costs, fuel levels, penalty, and failure
indicators are nonnegative. -/
theorem expectedCumulativeCost_nonneg {Ω Z : Type*} [MeasurableSpace Ω] [Fintype Z] (P : Measure Ω)
    {T : ℕ} {r : Z → ℝ} {Qnext : Fin T → Ω → Z → ℝ} {cFail : ℝ} {failInd : Fin T → Ω → ℝ}
    (hr : ∀ z, 0 ≤ r z) (hQ : ∀ t ω z, 0 ≤ Qnext t ω z) (hc : 0 ≤ cFail)
    (hf : ∀ t ω, 0 ≤ failInd t ω) :
    0 ≤ expectedCumulativeCost P r Qnext cFail failInd := by
  rw [expectedCumulativeCost_def]
  exact integral_nonneg fun ω ↦ cumulativeCost_nonneg hr (fun t z ↦ hQ t ω z) hc (fun t ↦ hf t ω)

end TransitionsAndObjectives

/-! ### 2. Helicopter policies (`DLA-1` and `CFA-DLA`) -/

section HelicopterPolicies

/-- Objective score `∑_{z ∈ Z_t^{heli}(x)} r_z (f_{t,t+1,z}^K - \bar{p}_{tz}^K)` of the
helicopter probabilistic direct lookahead policy (`DLA-1`). -/
def heliDla1Score {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r fK pK x : Z → ℝ) : ℝ :=
  ∑ z ∈ heliExtinguishSet ρHeli x, r z * (fK z - pK z)

/-- Definitional unfolding of `heliDla1Score`. -/
theorem heliDla1Score_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r fK pK x : Z → ℝ) :
    heliDla1Score ρHeli r fK pK x = ∑ z ∈ heliExtinguishSet ρHeli x, r z * (fK z - pK z) := by
  rfl

/-- Spatial-filter matrix representation of `heliDla1Score` at a one-hot extinguishing decision:
`heliDla1Score` equals the dot product of zone-wise marginal ignition cost with the extinguishing
footprint mask `reachMask ρHeli *ᵥ oneHotDecision z₀`. -/
theorem heliDla1Score_oneHot_eq_dotProduct {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρHeli : ℝ) (r fK pK : Z → ℝ) (z₀ : Z) :
    heliDla1Score ρHeli r fK pK (oneHotDecision z₀) =
      (fun z ↦ r z * (fK z - pK z)) ⬝ᵥ (reachMask ρHeli *ᵥ oneHotDecision z₀) := by
  classical
  rw [heliDla1Score_def, dotProduct]
  have hsum :
      ∑ z : Z, r z * (fK z - pK z) * (reachMask ρHeli *ᵥ oneHotDecision z₀) z =
        ∑ z : Z, if z ∈ heliExtinguishSet ρHeli (oneHotDecision z₀) then r z * (fK z - pK z)
          else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [reachMask_mulVec_oneHotDecision]
    by_cases hd : dist z z₀ ≤ ρHeli
    · simp [hd]
    · simp [hd]
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]

/-- Nonnegativity of `heliDla1Score` under nonnegative zone costs and monotone ignition forecasts.
-/
theorem heliDla1Score_nonneg {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    {r fK pK : Z → ℝ} (hr : ∀ z, 0 ≤ r z) (hf : ∀ z, pK z ≤ fK z) (x : Z → ℝ) :
    0 ≤ heliDla1Score ρHeli r fK pK x := by
  rw [heliDla1Score_def]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hr z) (sub_nonneg.mpr (hf z))

/-- Predicate asserting that `x` is a maximizing one-hot decision for the helicopter `DLA-1` policy.
-/
def IsHeliDla1Decision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r fK pK x : Z → ℝ) : Prop :=
  IsOneHotDecision x ∧ ∀ x', IsOneHotDecision x' →
    heliDla1Score ρHeli r fK pK x' ≤ heliDla1Score ρHeli r fK pK x

/-- Definitional unfolding of `IsHeliDla1Decision`. -/
theorem isHeliDla1Decision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r fK pK x : Z → ℝ) :
    IsHeliDla1Decision ρHeli r fK pK x ↔
      IsOneHotDecision x ∧ ∀ x', IsOneHotDecision x' →
        heliDla1Score ρHeli r fK pK x' ≤ heliDla1Score ρHeli r fK pK x := by
  rfl

/-- On any finite nonempty zone set, there exists an optimal helicopter `DLA-1` decision. -/
theorem exists_isHeliDla1Decision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [Nonempty Z]
    (ρHeli : ℝ) (r fK pK : Z → ℝ) :
    ∃ x, IsHeliDla1Decision ρHeli r fK pK x := by
  obtain ⟨zStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Z)
    (fun z ↦ heliDla1Score ρHeli r fK pK (oneHotDecision z)) Finset.univ_nonempty
  refine ⟨oneHotDecision zStar, isOneHotDecision_oneHotDecision zStar, fun x' hx' ↦ ?_⟩
  obtain ⟨z', rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision x').mp hx'
  exact hmax z' (Finset.mem_univ z')

/-- Objective score
`∑_{z ∈ Z_t^{heli}(x)} (r_z η_z \bar{p}_{t+1,z}^Q + θ^{heli} f_{t,t+1,z}^{start})` of the hybrid
helicopter `CFA-DLA` policy. -/
def heliCfaDlaScore {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (θHeli : ℝ) (x : Z → ℝ) : ℝ :=
  ∑ z ∈ heliExtinguishSet ρHeli x, (r z * (η z : ℝ) * pQNext z + θHeli * fStart z)

/-- Definitional unfolding of `heliCfaDlaScore`. -/
theorem heliCfaDlaScore_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (θHeli : ℝ) (x : Z → ℝ) :
    heliCfaDlaScore ρHeli r η pQNext fStart θHeli x =
      ∑ z ∈ heliExtinguishSet ρHeli x, (r z * (η z : ℝ) * pQNext z + θHeli * fStart z) := by
  rfl

/-- Spatial-filter matrix representation of `heliCfaDlaScore` at a one-hot extinguishing decision.
-/
theorem heliCfaDlaScore_oneHot_eq_dotProduct {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρHeli : ℝ) (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (θHeli : ℝ) (z₀ : Z) :
    heliCfaDlaScore ρHeli r η pQNext fStart θHeli (oneHotDecision z₀) =
      (fun z ↦ r z * (η z : ℝ) * pQNext z + θHeli * fStart z) ⬝ᵥ
        (reachMask ρHeli *ᵥ oneHotDecision z₀) := by
  classical
  rw [heliCfaDlaScore_def, dotProduct]
  have hsum :
      ∑ z : Z, (r z * (η z : ℝ) * pQNext z + θHeli * fStart z) *
          (reachMask ρHeli *ᵥ oneHotDecision z₀) z =
        ∑ z : Z, if z ∈ heliExtinguishSet ρHeli (oneHotDecision z₀) then
          r z * (η z : ℝ) * pQNext z + θHeli * fStart z else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [reachMask_mulVec_oneHotDecision]
    by_cases hd : dist z z₀ ≤ ρHeli
    · simp [hd]
    · simp [hd]
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]

/-- When `θHeli = 0`, `heliCfaDlaScore` reduces to the expected immediate burning-fuel cost in the
extinguished region. -/
@[simp]
theorem heliCfaDlaScore_theta_zero {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (x : Z → ℝ) :
    heliCfaDlaScore ρHeli r η pQNext fStart 0 x =
      ∑ z ∈ heliExtinguishSet ρHeli x, r z * (η z : ℝ) * pQNext z := by
  rw [heliCfaDlaScore_def]
  simp

private lemma integrable_binary_sub_and_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Kx Knext : Ω → ℝ} (hKxMeas : Measurable Kx)
    (hKnextMeas : Measurable Knext) (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1)
    (hKnextBin : ∀ ω, Knext ω = 0 ∨ Knext ω = 1) {fK pKx : ℝ}
    (hfK : P.real {ω | Knext ω = 1} = fK) (hpKx : P.real {ω | Kx ω = 1} = pKx) :
    Integrable (fun ω ↦ Knext ω - Kx ω) P ∧
      ∫ ω, (Knext ω - Kx ω) ∂P = priorStartProb fK pKx := by
  have hKxInt : Integrable Kx P := by
    refine Integrable.of_bound hKxMeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦
      ?_)
    rcases hKxBin ω with h | h <;> simp [h]
  have hKnextInt : Integrable Knext P := by
    refine Integrable.of_bound hKnextMeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases hKnextBin ω with h | h <;> simp [h]
  have hKxSet : MeasurableSet {ω | Kx ω = 1} := hKxMeas (measurableSet_singleton 1)
  have hKnextSet : MeasurableSet {ω | Knext ω = 1} := hKnextMeas (measurableSet_singleton 1)
  have hKxEq : Kx = {ω | Kx ω = 1}.indicator 1 := by
    ext ω
    by_cases h : Kx ω = 1
    · simp [h]
    · simp [(hKxBin ω).resolve_right h]
  have hKnextEq : Knext = {ω | Knext ω = 1}.indicator 1 := by
    ext ω
    by_cases h : Knext ω = 1
    · simp [h]
    · simp [(hKnextBin ω).resolve_right h]
  have hKxItg : ∫ ω, Kx ω ∂P = pKx := by
    rw [hKxEq, integral_indicator_one hKxSet, hpKx]
  have hKnextItg : ∫ ω, Knext ω ∂P = fK := by
    rw [hKnextEq, integral_indicator_one hKnextSet, hfK]
  refine ⟨hKnextInt.sub hKxInt, ?_⟩
  rw [integral_sub hKnextInt hKxInt, hKnextItg, hKxItg, priorStartProb_def]

/-- Measure-theoretic expectation identity for the helicopter `CFA-DLA` policy: taking expectation
of `∑_{z ∈ Z_t^{heli}(x)} (r_z Q_z + θ^{heli} (K_{t+1,z} - K_{tz}^x))` yields `heliCfaDlaScore`
with `f_{t,t+1,z}^{start} = priorStartProb (fK z) (pKx z)`. -/
theorem integral_heliCfaDla_eq_score {Ω Z : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Z]
    [Fintype Z] {P : Measure Ω} [IsProbabilityMeasure P] (ρHeli : ℝ) (r : Z → ℝ) (η : Z → ℕ)
    (pQNext fK pKx : Z → ℝ) (θHeli : ℝ) (x : Z → ℝ) (Q : Z → Ω → ℝ) (Kx Knext : Z → Ω → ℝ)
    (hQInt : ∀ z, Integrable (Q z) P) (hQMean : ∀ z, ∫ ω, Q z ω ∂P = (η z : ℝ) * pQNext z)
    (hKxMeas : ∀ z, Measurable (Kx z)) (hKnextMeas : ∀ z, Measurable (Knext z))
    (hKxBin : ∀ z ω, Kx z ω = 0 ∨ Kx z ω = 1) (hKnextBin : ∀ z ω, Knext z ω = 0 ∨ Knext z ω = 1)
    (hfK : ∀ z, P.real {ω | Knext z ω = 1} = fK z)
    (hpKx : ∀ z, P.real {ω | Kx z ω = 1} = pKx z) :
    ∫ ω, ∑ z ∈ heliExtinguishSet ρHeli x, (r z * Q z ω + θHeli * (Knext z ω - Kx z ω)) ∂P =
      heliCfaDlaScore ρHeli r η pQNext (fun z ↦ priorStartProb (fK z) (pKx z)) θHeli x := by
  have hDiff : ∀ z, Integrable (fun ω ↦ Knext z ω - Kx z ω) P ∧
      ∫ ω, (Knext z ω - Kx z ω) ∂P = priorStartProb (fK z) (pKx z) := fun z ↦
    integrable_binary_sub_and_integral (hKxMeas z) (hKnextMeas z) (hKxBin z) (hKnextBin z)
      (hfK z) (hpKx z)
  have hTermInt : ∀ z ∈ heliExtinguishSet ρHeli x,
      Integrable (fun ω ↦ r z * Q z ω + θHeli * (Knext z ω - Kx z ω)) P := fun z _ ↦
    ((hQInt z).const_mul (r z)).add ((hDiff z).1.const_mul θHeli)
  rw [integral_finsetSum _ hTermInt, heliCfaDlaScore_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_add ((hQInt z).const_mul (r z)) ((hDiff z).1.const_mul θHeli),
    integral_const_mul, integral_const_mul, hQMean z, (hDiff z).2]
  ring

/-- Predicate asserting that `x` is a maximizing one-hot decision for the helicopter `CFA-DLA`
hybrid policy. -/
def IsHeliCfaDlaDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (θHeli : ℝ) (x : Z → ℝ) : Prop :=
  IsOneHotDecision x ∧ ∀ x', IsOneHotDecision x' →
    heliCfaDlaScore ρHeli r η pQNext fStart θHeli x' ≤
      heliCfaDlaScore ρHeli r η pQNext fStart θHeli x

/-- Definitional unfolding of `IsHeliCfaDlaDecision`. -/
theorem isHeliCfaDlaDecision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρHeli : ℝ)
    (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (θHeli : ℝ) (x : Z → ℝ) :
    IsHeliCfaDlaDecision ρHeli r η pQNext fStart θHeli x ↔
      IsOneHotDecision x ∧ ∀ x', IsOneHotDecision x' →
        heliCfaDlaScore ρHeli r η pQNext fStart θHeli x' ≤
          heliCfaDlaScore ρHeli r η pQNext fStart θHeli x := by
  rfl

/-- On any finite nonempty zone set, there exists an optimal helicopter `CFA-DLA` decision. -/
theorem exists_isHeliCfaDlaDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [Nonempty Z]
    (ρHeli : ℝ) (r : Z → ℝ) (η : Z → ℕ) (pQNext fStart : Z → ℝ) (θHeli : ℝ) :
    ∃ x, IsHeliCfaDlaDecision ρHeli r η pQNext fStart θHeli x := by
  obtain ⟨zStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Z)
    (fun z ↦ heliCfaDlaScore ρHeli r η pQNext fStart θHeli (oneHotDecision z)) Finset.univ_nonempty
  refine ⟨oneHotDecision zStar, isOneHotDecision_oneHotDecision zStar, fun x' hx' ↦ ?_⟩
  obtain ⟨z', rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision x').mp hx'
  exact hmax z' (Finset.mem_univ z')

end HelicopterPolicies

/-! ### 3. Drone feasible set, interval estimation metric, and myopic `PFA-CFA` hybrid -/

section DroneMyopicPolicy

/-- Symmetry of the one-step reachability matrix `reachMask dMax`. -/
theorem reachMask_isSymm {Z : Type*} [PseudoMetricSpace Z] (dMax : ℝ) :
    (reachMask (Z := Z) dMax).IsSymm := by
  classical
  ext z z'
  simp [reachMask_apply, dist_comm]

/-- Symmetry of the field-of-view observation mask matrix `fovMask ρObs`. -/
theorem fovMask_isSymm {Z : Type*} [PseudoMetricSpace Z] (ρObs : ℝ) :
    (fovMask (Z := Z) ρObs).IsSymm := by
  classical
  ext z z'
  simp [fovMask_apply, dist_comm]

/-- For one-hot vectors `oneHotDecision z₀` and `oneHotDecision z₁`, the linear reachability
inequality `V x ≥ R` is equivalent to `dist z₀ z₁ ≤ dMax`. -/
theorem reachMask_mulVec_oneHot_ge_iff {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (dMax : ℝ) (z₀ z₁ : Z) :
    (∀ z, oneHotDecision z₀ z ≤ (reachMask dMax *ᵥ oneHotDecision z₁) z) ↔
      dist z₀ z₁ ≤ dMax := by
  classical
  constructor
  · intro h
    have h0 := h z₀
    rw [oneHotDecision_self, reachMask_mulVec_oneHotDecision] at h0
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h0
    linarith
  · intro hd z
    rw [reachMask_mulVec_oneHotDecision]
    by_cases hz : z = z₀
    · subst hz
      rw [oneHotDecision_self]
      simp [hd]
    · rw [oneHotDecision_of_ne hz]
      split_ifs <;> norm_num

/-- Equivalent reversed reachability inequality `V R ≥ x` for one-hot vectors `oneHotDecision z₀`
and `oneHotDecision z₁`. -/
theorem reachMask_mulVec_oneHot_le_iff {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (dMax : ℝ) (z₀ z₁ : Z) :
    (∀ z, oneHotDecision z₁ z ≤ (reachMask dMax *ᵥ oneHotDecision z₀) z) ↔
      dist z₀ z₁ ≤ dMax := by
  rw [reachMask_mulVec_oneHot_ge_iff, dist_comm]

/-- Single-step drone feasibility predicate `\mathcal{X}_t^{drone}` requiring a binary one-hot
decision `x` satisfying the linear reachability constraint `V x - R ≥ 0`. -/
def IsFeasibleDroneDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (dMax : ℝ) (pos x : Z → ℝ) : Prop :=
  IsOneHotDecision x ∧ ∀ z, pos z ≤ (reachMask dMax *ᵥ x) z

/-- Definitional unfolding of `IsFeasibleDroneDecision`. -/
theorem isFeasibleDroneDecision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (dMax : ℝ) (pos x : Z → ℝ) :
    IsFeasibleDroneDecision dMax pos x ↔
      IsOneHotDecision x ∧ ∀ z, pos z ≤ (reachMask dMax *ᵥ x) z := by
  rfl

/-- Characterization of single-step drone feasibility on one-hot vectors: moving from `z₀` to `z₁`
is feasible iff `dist z₀ z₁ ≤ dMax`. -/
theorem isFeasibleDroneDecision_oneHot_iff {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (dMax : ℝ) (z₀ z₁ : Z) :
    IsFeasibleDroneDecision dMax (oneHotDecision z₀) (oneHotDecision z₁) ↔
      dist z₀ z₁ ≤ dMax := by
  rw [isFeasibleDroneDecision_def, and_iff_right (isOneHotDecision_oneHotDecision z₁),
    reachMask_mulVec_oneHot_ge_iff]

/-- Whenever `0 ≤ dMax` and `pos` is a one-hot position vector, remaining at `pos` is feasible. -/
theorem isFeasibleDroneDecision_self {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    {dMax : ℝ} (hd : 0 ≤ dMax) {pos : Z → ℝ} (hpos : IsOneHotDecision pos) :
    IsFeasibleDroneDecision dMax pos pos := by
  obtain ⟨z₀, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision pos).mp hpos
  rw [isFeasibleDroneDecision_oneHot_iff, dist_self]
  exact hd

/-- Mean term `μ_{tz} = r_z η_z \bar{p}_{tz}^Q` of the interval-estimation metric. -/
def ieMean (r : ℝ) (η : ℕ) (pQ : ℝ) : ℝ := r * (η : ℝ) * pQ

/-- Definitional unfolding of `ieMean`. -/
theorem ieMean_def (r : ℝ) (η : ℕ) (pQ : ℝ) : ieMean r η pQ = r * (η : ℝ) * pQ := by rfl

/-- Standard-deviation term `σ_{tz} = r_z √(η_z \bar{p}_{tz}^Q (1 - \bar{p}_{tz}^Q))` of the
interval-estimation metric. -/
def ieStd (r : ℝ) (η : ℕ) (pQ : ℝ) : ℝ := r * Real.sqrt ((η : ℝ) * pQ * (1 - pQ))

/-- Definitional unfolding of `ieStd`. -/
theorem ieStd_def (r : ℝ) (η : ℕ) (pQ : ℝ) :
    ieStd r η pQ = r * Real.sqrt ((η : ℝ) * pQ * (1 - pQ)) := by
  rfl

/-- Interval-estimation marginal observation value `m_{tz} = μ_{tz} + θ^{IE} σ_{tz}`. -/
def ieMetric (r : ℝ) (η : ℕ) (pQ θIE : ℝ) : ℝ := ieMean r η pQ + θIE * ieStd r η pQ

/-- Definitional unfolding of `ieMetric`. -/
theorem ieMetric_def (r : ℝ) (η : ℕ) (pQ θIE : ℝ) :
    ieMetric r η pQ θIE = ieMean r η pQ + θIE * ieStd r η pQ := by
  rfl

/-- Nonnegativity of `ieStd` when the zone cost `r` is nonnegative. -/
theorem ieStd_nonneg {r : ℝ} (hr : 0 ≤ r) (η : ℕ) (pQ : ℝ) : 0 ≤ ieStd r η pQ := by
  rw [ieStd_def]
  exact mul_nonneg hr (Real.sqrt_nonneg _)

/-- For nonnegative zone cost `r`, `ieMetric` is monotone in the exploration parameter `θIE`. -/
theorem ieMetric_mono_theta {r : ℝ} (hr : 0 ≤ r) (η : ℕ) (pQ : ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    ieMetric r η pQ θ₁ ≤ ieMetric r η pQ θ₂ := by
  rw [ieMetric_def, ieMetric_def]
  have hσ := ieStd_nonneg hr η pQ
  nlinarith

/-- Under the multinomial fuel law `fuelMultinomialMeasure η p`, the expected burning-fuel cost
`E[r Q]` equals `ieMean r η (p.weights .burning)`. -/
theorem integral_cost_burning_eq_ieMean (r : ℝ) (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    ∫ k, r * (k .burning : ℝ) ∂fuelMultinomialMeasure η p =
      ieMean r η (p.weights .burning) := by
  rw [integral_const_mul, integral_burning_fuelMultinomialMeasure, ieMean_def, mul_assoc]

/-- Under the multinomial fuel law `fuelMultinomialMeasure η p`, the second-moment formula
`r √(E[Q²] - E[Q]²)` equals `ieStd r η (p.weights .burning)`. -/
theorem cost_mul_sqrt_second_moment_sub_sq_eq_ieStd (r : ℝ) (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    r * Real.sqrt ((∫ k, (k .burning : ℝ) ^ 2 ∂fuelMultinomialMeasure η p) -
        (∫ k, (k .burning : ℝ) ∂fuelMultinomialMeasure η p) ^ 2) =
      ieStd r η (p.weights .burning) := by
  have hQ : MemLp (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ)) 2
      (fuelMultinomialMeasure η p) := by
    have hmQ : Measurable (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ)) :=
      measurable_from_nat.comp (measurable_pi_apply FuelCompartment.burning)
    refine (memLp_two_iff_integrable_sq_norm hmQ.aestronglyMeasurable).2 ?_
    rw [fuelMultinomialMeasure_def]
    exact TauCeti.Probability.integrable_multinomialMeasure _ η p
  have hvar := variance_eq_sub hQ
  simp only [Pi.pow_apply] at hvar
  rw [← hvar, variance_burning_fuelMultinomialMeasure, ieStd_def]

/-- Policy-function-approximation (PFA) return-home indicator comparing the distance from the
drone's current zone `zPos` to home `z₀` against `dMax * (batt - ΔBatt * (t + 1))`. -/
def dronePfaReturnHome {Z : Type*} [PseudoMetricSpace Z] (z₀ zPos : Z)
    (dMax batt ΔBatt : ℝ) (t : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if dist z₀ zPos ≤ dMax * (batt - ΔBatt * ((t : ℝ) + 1)) then 1 else 0

/-- Definitional unfolding of `dronePfaReturnHome`. -/
theorem dronePfaReturnHome_def {Z : Type*} [PseudoMetricSpace Z] (z₀ zPos : Z)
    (dMax batt ΔBatt : ℝ) (t : ℕ) :
    dronePfaReturnHome z₀ zPos dMax batt ΔBatt t =
      (let _ := Classical.propDecidable
       if dist z₀ zPos ≤ dMax * (batt - ΔBatt * ((t : ℝ) + 1)) then 1 else 0) := by
  rfl

/-- `dronePfaReturnHome` evaluates to `1` when the threshold inequality holds. -/
@[simp, grind =]
theorem dronePfaReturnHome_of_le {Z : Type*} [PseudoMetricSpace Z] {z₀ zPos : Z}
    {dMax batt ΔBatt : ℝ} {t : ℕ} (h : dist z₀ zPos ≤ dMax * (batt - ΔBatt * ((t : ℝ) + 1))) :
    dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 1 := by
  classical
  simp [dronePfaReturnHome_def, h]

/-- `dronePfaReturnHome` evaluates to `0` when the threshold inequality fails. -/
@[simp, grind =]
theorem dronePfaReturnHome_of_gt {Z : Type*} [PseudoMetricSpace Z] {z₀ zPos : Z}
    {dMax batt ΔBatt : ℝ} {t : ℕ} (h : dMax * (batt - ΔBatt * ((t : ℝ) + 1)) < dist z₀ zPos) :
    dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 0 := by
  classical
  simp [dronePfaReturnHome_def, h.not_ge]

/-- `dronePfaReturnHome` is always binary (`0` or `1`). -/
theorem dronePfaReturnHome_eq_zero_or_one {Z : Type*} [PseudoMetricSpace Z] (z₀ zPos : Z)
    (dMax batt ΔBatt : ℝ) (t : ℕ) :
    dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 0 ∨
      dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 1 := by
  by_cases h : dist z₀ zPos ≤ dMax * (batt - ΔBatt * ((t : ℝ) + 1))
  · exact Or.inr (dronePfaReturnHome_of_le h)
  · exact Or.inl (dronePfaReturnHome_of_gt (lt_of_not_ge h))

/-- Cost-function-approximation (CFA) observation score `∑_{z' ∈ Z_{t+1}^{obs}(x)} m_{tz'}` for a
drone decision `x`. -/
def droneCfaScore {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (m x : Z → ℝ) : ℝ :=
  ∑ z' ∈ droneObsSet ρObs x, m z'

/-- Definitional unfolding of `droneCfaScore`. -/
theorem droneCfaScore_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (m x : Z → ℝ) :
    droneCfaScore ρObs m x = ∑ z' ∈ droneObsSet ρObs x, m z' := by
  rfl

/-- Matrix-vector mask identity for `droneCfaScore` at a one-hot decision: summing `m` over the
observed set equals `m ⬝ᵥ (fovMask ρObs *ᵥ oneHotDecision z₀)`. -/
theorem droneCfaScore_oneHot_eq_dotProduct {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (m : Z → ℝ) (z₀ : Z) :
    droneCfaScore ρObs m (oneHotDecision z₀) = m ⬝ᵥ (fovMask ρObs *ᵥ oneHotDecision z₀) := by
  classical
  rw [droneCfaScore_def, dotProduct]
  have hsum :
      ∑ z' : Z, m z' * (fovMask ρObs *ᵥ oneHotDecision z₀) z' =
        ∑ z' : Z, if z' ∈ droneObsSet ρObs (oneHotDecision z₀) then m z' else 0 := by
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [fovMask_mulVec_oneHotDecision]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]

/-- Predicate asserting that `x` is a maximizing one-hot decision for the drone CFA score. -/
def IsDroneCfaDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (m x : Z → ℝ) : Prop :=
  IsOneHotDecision x ∧ ∀ x', IsOneHotDecision x' →
    droneCfaScore ρObs m x' ≤ droneCfaScore ρObs m x

/-- Definitional unfolding of `IsDroneCfaDecision`. -/
theorem isDroneCfaDecision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (ρObs : ℝ)
    (m x : Z → ℝ) :
    IsDroneCfaDecision ρObs m x ↔
      IsOneHotDecision x ∧ ∀ x', IsOneHotDecision x' →
        droneCfaScore ρObs m x' ≤ droneCfaScore ρObs m x := by
  rfl

/-- On any finite nonempty zone set, there exists a maximizing one-hot CFA drone decision. -/
theorem exists_isDroneCfaDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [Nonempty Z]
    (ρObs : ℝ) (m : Z → ℝ) :
    ∃ x, IsDroneCfaDecision ρObs m x := by
  obtain ⟨zStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Z)
    (fun z ↦ droneCfaScore ρObs m (oneHotDecision z)) Finset.univ_nonempty
  refine ⟨oneHotDecision zStar, isOneHotDecision_oneHotDecision zStar, fun x' hx' ↦ ?_⟩
  obtain ⟨z', rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision x').mp hx'
  exact hmax z' (Finset.mem_univ z')

/-- Metric projection `\Pi_{\mathcal{X}}` onto the single-step feasible zone set reachable from
`zPos` within distance `dMax`: `zProj` is reachable from `zPos` and minimizes distance to
`zTarget` among all reachable zones. -/
def IsFeasibleZoneProjection {Z : Type*} [PseudoMetricSpace Z] (dMax : ℝ)
    (zPos zTarget zProj : Z) : Prop :=
  dist zPos zProj ≤ dMax ∧ ∀ z', dist zPos z' ≤ dMax → dist zProj zTarget ≤ dist z' zTarget

/-- Definitional unfolding of `IsFeasibleZoneProjection`. -/
theorem isFeasibleZoneProjection_def {Z : Type*} [PseudoMetricSpace Z] (dMax : ℝ)
    (zPos zTarget zProj : Z) :
    IsFeasibleZoneProjection dMax zPos zTarget zProj ↔
      dist zPos zProj ≤ dMax ∧
        ∀ z', dist zPos z' ≤ dMax → dist zProj zTarget ≤ dist z' zTarget := by
  rfl

/-- Whenever `0 ≤ dMax` on a finite zone space, every target zone admits a metric projection onto
the single-step feasible set around `zPos`. -/
theorem exists_isFeasibleZoneProjection {Z : Type*} [PseudoMetricSpace Z] [Finite Z]
    {dMax : ℝ} (hd : 0 ≤ dMax) (zPos zTarget : Z) :
    ∃ zProj, IsFeasibleZoneProjection dMax zPos zTarget zProj := by
  classical
  let := Fintype.ofFinite Z
  let s : Finset Z := Finset.univ.filter fun z' ↦ dist zPos z' ≤ dMax
  have hne : s.Nonempty := ⟨zPos, Finset.mem_filter.mpr ⟨Finset.mem_univ zPos, by simpa using hd⟩⟩
  obtain ⟨zProj, hzProj, hmin⟩ := Finset.exists_min_image s (fun z' ↦ dist z' zTarget) hne
  refine ⟨zProj, (Finset.mem_filter.mp hzProj).2, fun z' hz' ↦ ?_⟩
  exact hmin z' (Finset.mem_filter.mpr ⟨Finset.mem_univ z', hz'⟩)

/-- On a metric space, if `zTarget` is already within reach (`dist zPos zTarget ≤ dMax`), then
`zTarget` is the unique feasible projection of itself. -/
theorem isFeasibleZoneProjection_self_of_le {Z : Type*} [MetricSpace Z] {dMax : ℝ}
    {zPos zTarget zProj : Z} (hreach : dist zPos zTarget ≤ dMax) :
    IsFeasibleZoneProjection dMax zPos zTarget zProj ↔ zProj = zTarget := by
  constructor
  · intro h
    have hle : dist zProj zTarget ≤ 0 := by
      simpa [dist_self] using h.2 zTarget hreach
    exact dist_le_zero.mp hle
  · rintro rfl
    exact ⟨hreach, fun z' _ ↦ by simp [dist_self]⟩

/-- Unprojected convex-switch combination `x^{CFA} (1 - x^{PFA}) + x_{z₀} x^{PFA}` in the myopic
drone `PFA-CFA` hybrid policy. -/
def droneHybridRaw {Z : Type*} (xCfa xHome : Z → ℝ) (xPfa : ℝ) (z : Z) : ℝ :=
  xCfa z * (1 - xPfa) + xHome z * xPfa

/-- Definitional unfolding of `droneHybridRaw`. -/
theorem droneHybridRaw_def {Z : Type*} (xCfa xHome : Z → ℝ) (xPfa : ℝ) (z : Z) :
    droneHybridRaw xCfa xHome xPfa z = xCfa z * (1 - xPfa) + xHome z * xPfa := by
  rfl

/-- When the PFA indicator is `0`, `droneHybridRaw` selects `xCfa`. -/
@[simp, grind =]
theorem droneHybridRaw_of_pfa_zero {Z : Type*} (xCfa xHome : Z → ℝ) :
    droneHybridRaw xCfa xHome 0 = xCfa := by
  ext z
  rw [droneHybridRaw_def]
  ring

/-- When the PFA indicator is `1`, `droneHybridRaw` selects `xHome`. -/
@[simp, grind =]
theorem droneHybridRaw_of_pfa_one {Z : Type*} (xCfa xHome : Z → ℝ) :
    droneHybridRaw xCfa xHome 1 = xHome := by
  ext z
  rw [droneHybridRaw_def]
  ring

/-- For binary `xPfa ∈ {0, 1}`, `droneHybridRaw` applied to one-hot vectors `oneHotDecision zCfa`
and `oneHotDecision z₀` equals the one-hot vector at `if xPfa = 1 then z₀ else zCfa`. -/
theorem droneHybridRaw_oneHot_eq {Z : Type*} (zCfa z₀ : Z) {xPfa : ℝ}
    (hbin : xPfa = 0 ∨ xPfa = 1) :
    droneHybridRaw (oneHotDecision zCfa) (oneHotDecision z₀) xPfa =
      oneHotDecision (if xPfa = 1 then z₀ else zCfa) := by
  rcases hbin with rfl | rfl
  · simp
  · simp

/-- Predicate asserting that `x` is a valid output of the myopic `PFA-CFA` hybrid drone policy
`X^{hybrid}(S_t^{drone})` obtained by projecting `droneHybridRaw` onto the feasible set around
`zPos`. -/
def IsDroneHybridDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (z₀ zPos : Z)
    (ρObs dMax batt ΔBatt : ℝ) (t : ℕ) (m x : Z → ℝ) : Prop :=
  ∃ zCfa zProj : Z,
    IsDroneCfaDecision ρObs m (oneHotDecision zCfa) ∧
      IsFeasibleZoneProjection dMax zPos
        (if dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 1 then z₀ else zCfa) zProj ∧
      x = oneHotDecision zProj

/-- Definitional unfolding of `IsDroneHybridDecision`. -/
theorem isDroneHybridDecision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] (z₀ zPos : Z)
    (ρObs dMax batt ΔBatt : ℝ) (t : ℕ) (m x : Z → ℝ) :
    IsDroneHybridDecision z₀ zPos ρObs dMax batt ΔBatt t m x ↔
      ∃ zCfa zProj : Z,
        IsDroneCfaDecision ρObs m (oneHotDecision zCfa) ∧
          IsFeasibleZoneProjection dMax zPos
            (if dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 1 then z₀ else zCfa) zProj ∧
          x = oneHotDecision zProj := by
  rfl

/-- Every output of the myopic `PFA-CFA` hybrid policy is a feasible single-step drone decision. -/
theorem IsDroneHybridDecision.isFeasible {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    {z₀ zPos : Z} {ρObs dMax batt ΔBatt : ℝ} {t : ℕ} {m x : Z → ℝ}
    (h : IsDroneHybridDecision z₀ zPos ρObs dMax batt ΔBatt t m x) :
    IsFeasibleDroneDecision dMax (oneHotDecision zPos) x := by
  obtain ⟨_, zProj, _, hproj, rfl⟩ := h
  exact (isFeasibleDroneDecision_oneHot_iff dMax zPos zProj).mpr hproj.1

/-- On any finite nonempty zone set with `0 ≤ dMax`, the myopic `PFA-CFA` hybrid policy admits a
valid feasible decision. -/
theorem exists_isDroneHybridDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [Nonempty Z]
    (z₀ zPos : Z) (ρObs : ℝ) {dMax : ℝ} (hd : 0 ≤ dMax) (batt ΔBatt : ℝ) (t : ℕ) (m : Z → ℝ) :
    ∃ x, IsDroneHybridDecision z₀ zPos ρObs dMax batt ΔBatt t m x := by
  obtain ⟨xCfa, hxCfa⟩ := exists_isDroneCfaDecision ρObs m
  obtain ⟨zCfa, rfl⟩ := (isOneHotDecision_iff_exists_eq_oneHotDecision xCfa).mp hxCfa.1
  let zTarget := if dronePfaReturnHome z₀ zPos dMax batt ΔBatt t = 1 then z₀ else zCfa
  obtain ⟨zProj, hproj⟩ := exists_isFeasibleZoneProjection hd zPos zTarget
  exact ⟨oneHotDecision zProj, zCfa, zProj, hxCfa, hproj, rfl⟩

end DroneMyopicPolicy

end Papers.arxiv_2301_07013

end
