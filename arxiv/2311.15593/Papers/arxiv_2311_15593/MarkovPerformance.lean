module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Teng, Wannian An, Chen Dong, Xiaoqi
   Qin, Xiaodong Xu, "Performance Analysis of MDMA-Based Cooperative MRC Networks with Relays in
   Dissimilar Rayleigh Fading Channels", arXiv:2311.15593 (v1),
   https://arxiv.org/abs/2311.15593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2311_15593.Step2Outage

/-!
# State Transition Matrix, Stationary Law, System Outage, Time Slot Cost, and Efficiency

Formalizes the two-phase MDMA Markov chain state transition matrix `T`, stationary state
occupancy distribution, overall system outage probability `OP`, average time slot cost `T_c`, and
resource utilization efficiency `φ` from Section III of Teng, An, Dong, Qin, and Xu, *Performance
Analysis of MDMA-Based Cooperative MRC Networks with Relays in Dissimilar Rayleigh Fading Channels*
(`arXiv:2311.15593v1`), together with the end-to-end `CooperativeRelayNetwork` instantiation, the
planar 8-relay configuration from Section IV, and compiling counterexamples for
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2311_15593.ProtocolPhaseSlot` and
  `Papers.arxiv_2311_15593.card_protocolPhaseSlot`: The `2 (β_s + 2 β_p)` states of the two-phase
  MDMA cooperative transmission protocol.
- `Papers.arxiv_2311_15593.ProtocolOutageRates` and
  `Papers.arxiv_2311_15593.CooperativeRelayNetwork.protocolOutageRates`: Step-wise outage and
  all-relay failure probabilities and their canonical projection from a `CooperativeRelayNetwork`.
- `Papers.arxiv_2311_15593.stmMatrix`, `Papers.arxiv_2311_15593.isStochasticMatrix_stmMatrix`,
  and `Papers.arxiv_2311_15593.isMatrixTransitionSemigroup_stmMatrix_pow`: State transition
  matrix `T`, row-stochasticity, and matrix transition semigroup `n ↦ T ^ n`.
- `Papers.arxiv_2311_15593.stationaryDist` and
  `Papers.arxiv_2311_15593.isStationaryMeasure_stmMatrix`: Closed-form stationary probability
  distribution `π` satisfying `π ᵥ* T = π` (`ProbabilityTheory.IsStationaryMeasure`).
- `Papers.arxiv_2311_15593.systemOutageProb`,
  `Papers.arxiv_2311_15593.systemOutageProb_eq_phase_sums`, and
  `Papers.arxiv_2311_15593.CooperativeRelayNetwork.stationarySystemOutageProb_mem_Ioo`: Overall
  system outage probability `OP` and its strict `(0, 1)` bounds at stationarity.
- `Papers.arxiv_2311_15593.timeSlotCost_finiteSum_eq`,
  `Papers.arxiv_2311_15593.tendsto_timeSlotCost_eq`, and
  `Papers.arxiv_2311_15593.resourceEfficiency_eq_of_timeSlotCost`: Finite arithmetico-geometric
  partial sum, asymptotic limit `T_c = 1 / (1 - OP)`, and resource utilization efficiency `φ`.
- `Papers.arxiv_2311_15593.sectionIVNetwork`,
  `Papers.arxiv_2311_15593.sectionIVNetwork_injective_rateRD`, and
  `Papers.arxiv_2311_15593.sectionIVNetwork_endToEnd`: Concrete planar 8-relay network from
  Section IV satisfying all hypotheses jointly.
- `Papers.arxiv_2311_15593.rawUnrepairedStmMatrix_not_isStochasticMatrix` and
  `Papers.arxiv_2311_15593.misprintedPhaseIIS1StmMatrix_phaseIIS2_invariant`: Compiling
  counterexamples for the boundary and transition-label errata in `README.md#formalization-notes`.

## Source correspondence

- `conference_101719.tex`: Section III (Eqs. 27–43, noting
  `\setcounter{equation}{21}` inside Eq. 22 at line 226) and Section IV (system parameters,
  line 476).

## Formalization Notes

See `README.md#formalization-notes`:
1. Eqs. (33), (36), and (39) omit the boundary step-2 transitions at `j = β_s` and `j = β_p`, and
   Eq. (37) misprints the target of `(pIIS1s1, β_p)` as `(pIIS1s1, 1)` instead of `(pIIS2s1, 1)`.
2. Eq. (28) prints `OP_{pIS2s1}` and `OP_{pIS2s2}` for `OP_{pIIS2s1}` and
   `OP_{pIIS2s2}`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2311_15593

public section

noncomputable section

/-- Phase-slot-step state of the two-phase MDMA cooperative transmission protocol with `βs` shared
slots (Phase I source 1) and `βp` personalized slots for each source (Phase II source 1 and
Phase II source 2). -/
inductive ProtocolPhaseSlot (βs βp : ℕ) : Type
  | phaseIS1 (step2 : Bool) (slot : Fin βs)
  | phaseIIS1 (step2 : Bool) (slot : Fin βp)
  | phaseIIS2 (step2 : Bool) (slot : Fin βp)
  deriving DecidableEq, Fintype

/-- Equivalence between `ProtocolPhaseSlot βs βp` and the disjoint union of three `(Bool × Fin ·)`
blocks. -/
private def protocolPhaseSlotEquiv (βs βp : ℕ) :
    ProtocolPhaseSlot βs βp ≃ (Bool × Fin βs) ⊕ ((Bool × Fin βp) ⊕ (Bool × Fin βp)) where
  toFun
    | .phaseIS1 b s => Sum.inl (b, s)
    | .phaseIIS1 b s => Sum.inr (Sum.inl (b, s))
    | .phaseIIS2 b s => Sum.inr (Sum.inr (b, s))
  invFun
    | Sum.inl (b, s) => .phaseIS1 b s
    | Sum.inr (Sum.inl (b, s)) => .phaseIIS1 b s
    | Sum.inr (Sum.inr (b, s)) => .phaseIIS2 b s
  left_inv
    | .phaseIS1 _ _ => rfl
    | .phaseIIS1 _ _ => rfl
    | .phaseIIS2 _ _ => rfl
  right_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr (Sum.inl (_, _)) => rfl
    | Sum.inr (Sum.inr (_, _)) => rfl

/-- Total cardinality `2 * (βs + 2 * βp)` of the MDMA protocol state space. -/
theorem card_protocolPhaseSlot (βs βp : ℕ) :
    Fintype.card (ProtocolPhaseSlot βs βp) = 2 * (βs + 2 * βp) := by
  rw [Fintype.card_congr (protocolPhaseSlotEquiv βs βp)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Step-wise outage probabilities and all-relay decoding failure probabilities parametrizing the
MDMA Markov chain. -/
@[ext]
structure ProtocolOutageRates where
  /-- Phase I source-1 step-1 outage probability `OP_{pIS1s1}`. -/
  opIS1s1 : ℝ
  /-- Phase I source-1 step-2 outage probability `OP_{pIS1s2}`. -/
  opIS1s2 : ℝ
  /-- Phase II source-1 step-1 outage probability `OP_{pIIS1s1}`. -/
  opIIS1s1 : ℝ
  /-- Phase II source-1 step-2 outage probability `OP_{pIIS1s2}`. -/
  opIIS1s2 : ℝ
  /-- Phase II source-2 step-1 outage probability `OP_{pIIS2s1}`. -/
  opIIS2s1 : ℝ
  /-- Phase II source-2 step-2 outage probability `OP_{pIIS2s2}`. -/
  opIIS2s2 : ℝ
  /-- Product `∏_{i=1}^m A_i` of source-1-to-relay decoding failure probabilities. -/
  allRelayFailS1 : ℝ
  /-- Product `∏_{i=1}^m Â_i` of source-2-to-relay decoding failure probabilities. -/
  allRelayFailS2 : ℝ
  /-- Membership of `opIS1s1` in `[0, 1]`. -/
  opIS1s1_mem : opIS1s1 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `opIS1s2` in `[0, 1]`. -/
  opIS1s2_mem : opIS1s2 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `opIIS1s1` in `[0, 1]`. -/
  opIIS1s1_mem : opIIS1s1 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `opIIS1s2` in `[0, 1]`. -/
  opIIS1s2_mem : opIIS1s2 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `opIIS2s1` in `[0, 1]`. -/
  opIIS2s1_mem : opIIS2s1 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `opIIS2s2` in `[0, 1]`. -/
  opIIS2s2_mem : opIIS2s2 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `allRelayFailS1` in `[0, 1]`. -/
  allRelayFailS1_mem : allRelayFailS1 ∈ Set.Icc (0 : ℝ) 1
  /-- Membership of `allRelayFailS2` in `[0, 1]`. -/
  allRelayFailS2_mem : allRelayFailS2 ∈ Set.Icc (0 : ℝ) 1

namespace ProtocolOutageRates

/-- Effective per-slot success probability `1 - p1 * a1 - p1 * (1 - a1) * p2` for Phase I `S1`. -/
def slotSuccessIS1 (R : ProtocolOutageRates) : ℝ :=
  1 - R.opIS1s1 * R.allRelayFailS1 - R.opIS1s1 * (1 - R.allRelayFailS1) * R.opIS1s2

lemma slotSuccessIS1_def (R : ProtocolOutageRates) :
    R.slotSuccessIS1 =
      1 - R.opIS1s1 * R.allRelayFailS1 - R.opIS1s1 * (1 - R.allRelayFailS1) * R.opIS1s2 := (rfl)

/-- Effective per-slot success probability for Phase II `S1`. -/
def slotSuccessIIS1 (R : ProtocolOutageRates) : ℝ :=
  1 - R.opIIS1s1 * R.allRelayFailS1 - R.opIIS1s1 * (1 - R.allRelayFailS1) * R.opIIS1s2

lemma slotSuccessIIS1_def (R : ProtocolOutageRates) :
    R.slotSuccessIIS1 =
      1 - R.opIIS1s1 * R.allRelayFailS1 - R.opIIS1s1 * (1 - R.allRelayFailS1) * R.opIIS1s2 := (rfl)

/-- Effective per-slot success probability for Phase II `S2`. -/
def slotSuccessIIS2 (R : ProtocolOutageRates) : ℝ :=
  1 - R.opIIS2s1 * R.allRelayFailS2 - R.opIIS2s1 * (1 - R.allRelayFailS2) * R.opIIS2s2

lemma slotSuccessIIS2_def (R : ProtocolOutageRates) :
    R.slotSuccessIIS2 =
      1 - R.opIIS2s1 * R.allRelayFailS2 - R.opIIS2s1 * (1 - R.allRelayFailS2) * R.opIIS2s2 := (rfl)

lemma slotSuccessIS1_pos {R : ProtocolOutageRates} (h : R.opIS1s1 < 1) :
    0 < R.slotSuccessIS1 := by
  rw [slotSuccessIS1_def]
  have ha := R.allRelayFailS1_mem; have hp1 := R.opIS1s1_mem; have hp2 := R.opIS1s2_mem
  have hle : R.opIS1s1 * (1 - R.allRelayFailS1) * R.opIS1s2 ≤
      R.opIS1s1 * (1 - R.allRelayFailS1) :=
    mul_le_of_le_one_right (mul_nonneg hp1.1 (sub_nonneg.mpr ha.2)) hp2.2
  linarith

lemma slotSuccessIIS1_pos {R : ProtocolOutageRates} (h : R.opIIS1s1 < 1) :
    0 < R.slotSuccessIIS1 := by
  rw [slotSuccessIIS1_def]
  have ha := R.allRelayFailS1_mem; have hp1 := R.opIIS1s1_mem; have hp2 := R.opIIS1s2_mem
  have hle : R.opIIS1s1 * (1 - R.allRelayFailS1) * R.opIIS1s2 ≤
      R.opIIS1s1 * (1 - R.allRelayFailS1) :=
    mul_le_of_le_one_right (mul_nonneg hp1.1 (sub_nonneg.mpr ha.2)) hp2.2
  linarith

lemma slotSuccessIIS2_pos {R : ProtocolOutageRates} (h : R.opIIS2s1 < 1) :
    0 < R.slotSuccessIIS2 := by
  rw [slotSuccessIIS2_def]
  have ha := R.allRelayFailS2_mem; have hp1 := R.opIIS2s1_mem; have hp2 := R.opIIS2s2_mem
  have hle : R.opIIS2s1 * (1 - R.allRelayFailS2) * R.opIIS2s2 ≤
      R.opIIS2s1 * (1 - R.allRelayFailS2) :=
    mul_le_of_le_one_right (mul_nonneg hp1.1 (sub_nonneg.mpr ha.2)) hp2.2
  linarith

end ProtocolOutageRates

/-- Next step-1 state advanced to upon successful completion of the slot containing `s`. -/
private def nextSlotState {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) :
    ProtocolPhaseSlot βs βp → ProtocolPhaseSlot βs βp
  | .phaseIS1 _ j =>
      if hlt : j.1 + 1 < βs then .phaseIS1 false ⟨j.1 + 1, hlt⟩ else .phaseIIS1 false ⟨0, hβp⟩
  | .phaseIIS1 _ j =>
      if hlt : j.1 + 1 < βp then .phaseIIS1 false ⟨j.1 + 1, hlt⟩ else .phaseIIS2 false ⟨0, hβp⟩
  | .phaseIIS2 _ j =>
      if hlt : j.1 + 1 < βp then .phaseIIS2 false ⟨j.1 + 1, hlt⟩ else .phaseIS1 false ⟨0, hβs⟩

/-- State transition matrix `T` of the two-phase MDMA cooperative relay protocol with complete
boundary transitions at the final slots `βs - 1` and `βp - 1` for both step 1 and step 2. -/
def stmMatrix {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates) :
    Matrix (ProtocolPhaseSlot βs βp) (ProtocolPhaseSlot βs βp) ℝ
  | .phaseIS1 false j, s' =>
      if s' = .phaseIS1 false j then R.opIS1s1 * R.allRelayFailS1
      else if s' = .phaseIS1 true j then R.opIS1s1 * (1 - R.allRelayFailS1)
      else if hlt : j.1 + 1 < βs then
        if s' = .phaseIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIS1s1 else 0
      else
        if s' = .phaseIIS1 false ⟨0, hβp⟩ then 1 - R.opIS1s1 else 0
  | .phaseIS1 true j, s' =>
      if s' = .phaseIS1 false j then R.opIS1s2
      else if hlt : j.1 + 1 < βs then
        if s' = .phaseIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIS1s2 else 0
      else
        if s' = .phaseIIS1 false ⟨0, hβp⟩ then 1 - R.opIS1s2 else 0
  | .phaseIIS1 false j, s' =>
      if s' = .phaseIIS1 false j then R.opIIS1s1 * R.allRelayFailS1
      else if s' = .phaseIIS1 true j then R.opIIS1s1 * (1 - R.allRelayFailS1)
      else if hlt : j.1 + 1 < βp then
        if s' = .phaseIIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIIS1s1 else 0
      else
        if s' = .phaseIIS2 false ⟨0, hβp⟩ then 1 - R.opIIS1s1 else 0
  | .phaseIIS1 true j, s' =>
      if s' = .phaseIIS1 false j then R.opIIS1s2
      else if hlt : j.1 + 1 < βp then
        if s' = .phaseIIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIIS1s2 else 0
      else
        if s' = .phaseIIS2 false ⟨0, hβp⟩ then 1 - R.opIIS1s2 else 0
  | .phaseIIS2 false j, s' =>
      if s' = .phaseIIS2 false j then R.opIIS2s1 * R.allRelayFailS2
      else if s' = .phaseIIS2 true j then R.opIIS2s1 * (1 - R.allRelayFailS2)
      else if hlt : j.1 + 1 < βp then
        if s' = .phaseIIS2 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIIS2s1 else 0
      else
        if s' = .phaseIS1 false ⟨0, hβs⟩ then 1 - R.opIIS2s1 else 0
  | .phaseIIS2 true j, s' =>
      if s' = .phaseIIS2 false j then R.opIIS2s2
      else if hlt : j.1 + 1 < βp then
        if s' = .phaseIIS2 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIIS2s2 else 0
      else
        if s' = .phaseIS1 false ⟨0, hβs⟩ then 1 - R.opIIS2s2 else 0

private lemma stmMatrix_eq_nextSlotState_false_IS1 {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (j : Fin βs) (s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R (.phaseIS1 false j) s' =
      if s' = .phaseIS1 false j then R.opIS1s1 * R.allRelayFailS1
      else if s' = .phaseIS1 true j then R.opIS1s1 * (1 - R.allRelayFailS1)
      else if s' = nextSlotState hβs hβp (.phaseIS1 false j) then 1 - R.opIS1s1 else 0 := by
  dsimp [stmMatrix, nextSlotState]
  split_ifs <;> rfl

private lemma stmMatrix_eq_nextSlotState_true_IS1 {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (j : Fin βs) (s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R (.phaseIS1 true j) s' =
      if s' = .phaseIS1 false j then R.opIS1s2
      else if s' = nextSlotState hβs hβp (.phaseIS1 true j) then 1 - R.opIS1s2 else 0 := by
  dsimp [stmMatrix, nextSlotState]
  split_ifs <;> rfl

private lemma stmMatrix_eq_nextSlotState_false_IIS1 {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (j : Fin βp) (s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R (.phaseIIS1 false j) s' =
      if s' = .phaseIIS1 false j then R.opIIS1s1 * R.allRelayFailS1
      else if s' = .phaseIIS1 true j then R.opIIS1s1 * (1 - R.allRelayFailS1)
      else if s' = nextSlotState hβs hβp (.phaseIIS1 false j) then 1 - R.opIIS1s1 else 0 := by
  dsimp [stmMatrix, nextSlotState]
  split_ifs <;> rfl

private lemma stmMatrix_eq_nextSlotState_true_IIS1 {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (j : Fin βp) (s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R (.phaseIIS1 true j) s' =
      if s' = .phaseIIS1 false j then R.opIIS1s2
      else if s' = nextSlotState hβs hβp (.phaseIIS1 true j) then 1 - R.opIIS1s2 else 0 := by
  dsimp [stmMatrix, nextSlotState]
  split_ifs <;> rfl

private lemma stmMatrix_eq_nextSlotState_false_IIS2 {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (j : Fin βp) (s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R (.phaseIIS2 false j) s' =
      if s' = .phaseIIS2 false j then R.opIIS2s1 * R.allRelayFailS2
      else if s' = .phaseIIS2 true j then R.opIIS2s1 * (1 - R.allRelayFailS2)
      else if s' = nextSlotState hβs hβp (.phaseIIS2 false j) then 1 - R.opIIS2s1 else 0 := by
  dsimp [stmMatrix, nextSlotState]
  split_ifs <;> rfl

private lemma stmMatrix_eq_nextSlotState_true_IIS2 {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (j : Fin βp) (s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R (.phaseIIS2 true j) s' =
      if s' = .phaseIIS2 false j then R.opIIS2s2
      else if s' = nextSlotState hβs hβp (.phaseIIS2 true j) then 1 - R.opIIS2s2 else 0 := by
  dsimp [stmMatrix, nextSlotState]
  split_ifs <;> rfl

private lemma sum_two_states {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (wa wb : ℝ) :
    ∑ x : α, (if x = a then wa else if x = b then wb else 0) = wa + wb := by
  have h_split : ∀ x : α, (if x = a then wa else if x = b then wb else 0) =
      (if x = a then wa else 0) + (if x = b then wb else 0) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa]
  simp_rw [h_split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_three_states {α : Type*} [Fintype α] [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (wa wb wc : ℝ) :
    ∑ x : α, (if x = a then wa else if x = b then wb else if x = c then wc else 0) =
      wa + wb + wc := by
  have h_split : ∀ x : α,
      (if x = a then wa else if x = b then wb else if x = c then wc else 0) =
        (if x = a then wa else 0) + (if x = b then wb else 0) + (if x = c then wc else 0) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [hab, hac]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, hbc]
      · simp [hxa, hxb]
  simp_rw [h_split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma nextSlotState_is_false {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (s : ProtocolPhaseSlot βs βp) :
    (∀ j, nextSlotState hβs hβp s ≠ .phaseIS1 true j) ∧
      (∀ j, nextSlotState hβs hβp s ≠ .phaseIIS1 true j) ∧
      (∀ j, nextSlotState hβs hβp s ≠ .phaseIIS2 true j) := by
  cases s <;> dsimp [nextSlotState] <;> split_ifs <;> simp

private lemma nextSlotState_ne_self_false {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) :
    (∀ j : Fin βs, ∀ b, ProtocolPhaseSlot.phaseIS1 false j ≠
        nextSlotState hβs hβp (.phaseIS1 b j)) ∧
      (∀ j : Fin βp, ∀ b, ProtocolPhaseSlot.phaseIIS1 false j ≠
        nextSlotState hβs hβp (.phaseIIS1 b j)) ∧
      (∀ j : Fin βp, ∀ b, ProtocolPhaseSlot.phaseIIS2 false j ≠
        nextSlotState hβs hβp (.phaseIIS2 b j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j b; dsimp [nextSlotState]; split_ifs with hlt
    · intro h; injection h with _ h'; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val h')
    · simp
  · intro j b; dsimp [nextSlotState]; split_ifs with hlt
    · intro h; injection h with _ h'; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val h')
    · simp
  · intro j b; dsimp [nextSlotState]; split_ifs with hlt
    · intro h; injection h with _ h'; exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val h')
    · simp

/-- Row-stochasticity of the MDMA state transition matrix `T`: `0 ≤ T s s'` and
`∑ s', T s s' = 1` for all states `s`. -/
theorem isStochasticMatrix_stmMatrix {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) :
    IsStochasticMatrix (stmMatrix hβs hβp R) := by
  rw [isStochasticMatrix_iff]
  refine ⟨?_, ?_⟩
  · intro s s'
    have h1 := R.opIS1s1_mem; have h2 := R.opIS1s2_mem
    have h3 := R.opIIS1s1_mem; have h4 := R.opIIS1s2_mem
    have h5 := R.opIIS2s1_mem; have h6 := R.opIIS2s2_mem
    have ha1 := R.allRelayFailS1_mem; have ha2 := R.allRelayFailS2_mem
    cases s with
    | phaseIS1 b j =>
      cases b <;> dsimp [stmMatrix] <;> split_ifs <;>
        nlinarith [h1.1, h1.2, h2.1, h2.2, ha1.1, ha1.2]
    | phaseIIS1 b j =>
      cases b <;> dsimp [stmMatrix] <;> split_ifs <;>
        nlinarith [h3.1, h3.2, h4.1, h4.2, ha1.1, ha1.2]
    | phaseIIS2 b j =>
      cases b <;> dsimp [stmMatrix] <;> split_ifs <;>
        nlinarith [h5.1, h5.2, h6.1, h6.2, ha2.1, ha2.2]
  · intro s
    have hne := nextSlotState_ne_self_false hβs hβp
    cases s with
    | phaseIS1 b j =>
      cases b
      · simp_rw [stmMatrix_eq_nextSlotState_false_IS1]
        rw [sum_three_states (.phaseIS1 false j) (.phaseIS1 true j)
          (nextSlotState hβs hβp (.phaseIS1 false j)) (by simp) (hne.1 j false)
          ((nextSlotState_is_false hβs hβp _).1 j).symm]
        ring
      · simp_rw [stmMatrix_eq_nextSlotState_true_IS1]
        rw [sum_two_states (.phaseIS1 false j) (nextSlotState hβs hβp (.phaseIS1 true j))
          (hne.1 j true)]
        ring
    | phaseIIS1 b j =>
      cases b
      · simp_rw [stmMatrix_eq_nextSlotState_false_IIS1]
        rw [sum_three_states (.phaseIIS1 false j) (.phaseIIS1 true j)
          (nextSlotState hβs hβp (.phaseIIS1 false j)) (by simp) (hne.2.1 j false)
          ((nextSlotState_is_false hβs hβp _).2.1 j).symm]
        ring
      · simp_rw [stmMatrix_eq_nextSlotState_true_IIS1]
        rw [sum_two_states (.phaseIIS1 false j) (nextSlotState hβs hβp (.phaseIIS1 true j))
          (hne.2.1 j true)]
        ring
    | phaseIIS2 b j =>
      cases b
      · simp_rw [stmMatrix_eq_nextSlotState_false_IIS2]
        rw [sum_three_states (.phaseIIS2 false j) (.phaseIIS2 true j)
          (nextSlotState hβs hβp (.phaseIIS2 false j)) (by simp) (hne.2.2 j false)
          ((nextSlotState_is_false hβs hβp _).2.2 j).symm]
        ring
      · simp_rw [stmMatrix_eq_nextSlotState_true_IIS2]
        rw [sum_two_states (.phaseIIS2 false j) (nextSlotState hβs hβp (.phaseIIS2 true j))
          (hne.2.2 j true)]
        ring

/-- Matrix transition semigroup generated by natural powers `n ↦ T ^ n` of `stmMatrix`. -/
theorem isMatrixTransitionSemigroup_stmMatrix_pow {βs βp : ℕ}
    (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates) :
    IsMatrixTransitionSemigroup (fun n : ℕ ↦ stmMatrix hβs hβp R ^ n) := by
  rw [isMatrixTransitionSemigroup_iff]
  refine ⟨pow_zero _, fun s t ↦ pow_add _ s t, fun n ↦ ?_⟩
  induction n with
  | zero =>
    rw [pow_zero]
    exact isStochasticMatrix_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (isStochasticMatrix_stmMatrix hβs hβp R)

/-- One-step row-vector state distribution update `p ↦ p ᵥ* T`. -/
def stateDistStep {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates)
    (p : ProtocolPhaseSlot βs βp → ℝ) : ProtocolPhaseSlot βs βp → ℝ :=
  p ᵥ* stmMatrix hβs hβp R

lemma stateDistStep_def {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates)
    (p : ProtocolPhaseSlot βs βp → ℝ) :
    stateDistStep hβs hβp R p = p ᵥ* stmMatrix hβs hβp R := (rfl)

/-- Updating any probability distribution on `ProtocolPhaseSlot βs βp` by `p ↦ p ᵥ* T` preserves
nonnegativity and total mass `1`. -/
theorem stateDistStep_prob {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates)
    {p : ProtocolPhaseSlot βs βp → ℝ} (hp_nonneg : ∀ s, 0 ≤ p s) (hp_sum : ∑ s, p s = 1) :
    (∀ s', 0 ≤ stateDistStep hβs hβp R p s') ∧ ∑ s', stateDistStep hβs hβp R p s' = 1 := by
  have hT := isStochasticMatrix_stmMatrix hβs hβp R
  refine ⟨?_, ?_⟩
  · intro s'
    simp only [stateDistStep, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp_nonneg s) (hT.nonneg s s')
  · simp only [stateDistStep, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hT.row_sum, mul_one]
    exact hp_sum

/-- Unnormalized stationary weight of each MDMA protocol state, normalized so that unit probability
flux advances from each slot to the next slot per cycle. -/
private def unnormWeight {βs βp : ℕ} (R : ProtocolOutageRates) : ProtocolPhaseSlot βs βp → ℝ
  | .phaseIS1 false _ => 1 / R.slotSuccessIS1
  | .phaseIS1 true _ => R.opIS1s1 * (1 - R.allRelayFailS1) / R.slotSuccessIS1
  | .phaseIIS1 false _ => 1 / R.slotSuccessIIS1
  | .phaseIIS1 true _ => R.opIIS1s1 * (1 - R.allRelayFailS1) / R.slotSuccessIIS1
  | .phaseIIS2 false _ => 1 / R.slotSuccessIIS2
  | .phaseIIS2 true _ => R.opIIS2s1 * (1 - R.allRelayFailS2) / R.slotSuccessIIS2

/-- Partition function `∑ s, unnormWeight R s` of the unnormalized stationary measure. -/
def stationaryPartition (βs βp : ℕ) (R : ProtocolOutageRates) : ℝ :=
  (βs : ℝ) * ((1 + R.opIS1s1 * (1 - R.allRelayFailS1)) / R.slotSuccessIS1) +
    (βp : ℝ) * ((1 + R.opIIS1s1 * (1 - R.allRelayFailS1)) / R.slotSuccessIIS1) +
    (βp : ℝ) * ((1 + R.opIIS2s1 * (1 - R.allRelayFailS2)) / R.slotSuccessIIS2)

lemma stationaryPartition_def (βs βp : ℕ) (R : ProtocolOutageRates) :
    stationaryPartition βs βp R =
      (βs : ℝ) * ((1 + R.opIS1s1 * (1 - R.allRelayFailS1)) / R.slotSuccessIS1) +
        (βp : ℝ) * ((1 + R.opIIS1s1 * (1 - R.allRelayFailS1)) / R.slotSuccessIIS1) +
        (βp : ℝ) * ((1 + R.opIIS2s1 * (1 - R.allRelayFailS2)) / R.slotSuccessIIS2) := (rfl)

private lemma sum_unnormWeight_eq {βs βp : ℕ} (R : ProtocolOutageRates) :
    (∑ s : ProtocolPhaseSlot βs βp, unnormWeight R s) = stationaryPartition βs βp R := by
  rw [← Equiv.sum_comp (protocolPhaseSlotEquiv βs βp).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    protocolPhaseSlotEquiv, Equiv.coe_fn_symm_mk, unnormWeight, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, stationaryPartition]
  ring

lemma stationaryPartition_pos {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    {R : ProtocolOutageRates} (h1 : R.opIS1s1 < 1) (h2 : R.opIIS1s1 < 1) (h3 : R.opIIS2s1 < 1) :
    0 < stationaryPartition βs βp R := by
  rw [stationaryPartition_def]
  have hβs' : (0 : ℝ) < βs := Nat.cast_pos.mpr hβs
  have hβp' : (0 : ℝ) < βp := Nat.cast_pos.mpr hβp
  have hn1 : 0 < 1 + R.opIS1s1 * (1 - R.allRelayFailS1) := by
    nlinarith [R.opIS1s1_mem.1, R.allRelayFailS1_mem.2]
  have hn2 : 0 < 1 + R.opIIS1s1 * (1 - R.allRelayFailS1) := by
    nlinarith [R.opIIS1s1_mem.1, R.allRelayFailS1_mem.2]
  have hn3 : 0 < 1 + R.opIIS2s1 * (1 - R.allRelayFailS2) := by
    nlinarith [R.opIIS2s1_mem.1, R.allRelayFailS2_mem.2]
  exact add_pos (add_pos (mul_pos hβs' (div_pos hn1 (R.slotSuccessIS1_pos h1)))
    (mul_pos hβp' (div_pos hn2 (R.slotSuccessIIS1_pos h2))))
    (mul_pos hβp' (div_pos hn3 (R.slotSuccessIIS2_pos h3)))

/-- Closed-form stationary state probability distribution `π` of the MDMA Markov chain `T`. -/
def stationaryDist {βs βp : ℕ} (R : ProtocolOutageRates) (s : ProtocolPhaseSlot βs βp) : ℝ :=
  (match s with
    | .phaseIS1 false _ => 1 / R.slotSuccessIS1
    | .phaseIS1 true _ => R.opIS1s1 * (1 - R.allRelayFailS1) / R.slotSuccessIS1
    | .phaseIIS1 false _ => 1 / R.slotSuccessIIS1
    | .phaseIIS1 true _ => R.opIIS1s1 * (1 - R.allRelayFailS1) / R.slotSuccessIIS1
    | .phaseIIS2 false _ => 1 / R.slotSuccessIIS2
    | .phaseIIS2 true _ => R.opIIS2s1 * (1 - R.allRelayFailS2) / R.slotSuccessIIS2) /
    stationaryPartition βs βp R

private lemma stationaryDist_eq_div {βs βp : ℕ} (R : ProtocolOutageRates)
    (s : ProtocolPhaseSlot βs βp) :
    stationaryDist R s = unnormWeight R s / stationaryPartition βs βp R := by
  cases s <;> rfl

/-- Unique cyclic predecessor slot whose `nextSlotState` lands on a given step-1 state. -/
private def prevSlotPair {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) :
    ProtocolPhaseSlot βs βp → ProtocolPhaseSlot βs βp × ProtocolPhaseSlot βs βp
  | .phaseIS1 _ k =>
      if hk : 0 < k.1 then
        (.phaseIS1 false ⟨k.1 - 1, by omega⟩, .phaseIS1 true ⟨k.1 - 1, by omega⟩)
      else
        (.phaseIIS2 false ⟨βp - 1, Nat.sub_lt hβp Nat.one_pos⟩,
          .phaseIIS2 true ⟨βp - 1, Nat.sub_lt hβp Nat.one_pos⟩)
  | .phaseIIS1 _ k =>
      if hk : 0 < k.1 then
        (.phaseIIS1 false ⟨k.1 - 1, by omega⟩, .phaseIIS1 true ⟨k.1 - 1, by omega⟩)
      else
        (.phaseIS1 false ⟨βs - 1, Nat.sub_lt hβs Nat.one_pos⟩,
          .phaseIS1 true ⟨βs - 1, Nat.sub_lt hβs Nat.one_pos⟩)
  | .phaseIIS2 _ k =>
      if hk : 0 < k.1 then
        (.phaseIIS2 false ⟨k.1 - 1, by omega⟩, .phaseIIS2 true ⟨k.1 - 1, by omega⟩)
      else
        (.phaseIIS1 false ⟨βp - 1, Nat.sub_lt hβp Nat.one_pos⟩,
          .phaseIIS1 true ⟨βp - 1, Nat.sub_lt hβp Nat.one_pos⟩)

private lemma nextSlotState_eq_iff_prevSlotPair {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (s s₀ : ProtocolPhaseSlot βs βp) (hs₀ : ∀ j, s₀ ≠ .phaseIS1 true j ∧
      (∀ k, s₀ ≠ .phaseIIS1 true k) ∧ (∀ k, s₀ ≠ .phaseIIS2 true k)) :
    nextSlotState hβs hβp s = s₀ ↔
      s = (prevSlotPair hβs hβp s₀).1 ∨ s = (prevSlotPair hβs hβp s₀).2 := by
  cases s₀ with
  | phaseIS1 b₀ k =>
    cases b₀
    · by_cases hk : 0 < k.1
      · simp only [prevSlotPair, hk, dite_true]
        cases s with
        | phaseIS1 b j =>
          dsimp [nextSlotState]
          split_ifs with hlt
          · constructor
            · intro h; injection h with _ hj
              have hjv : j.1 + 1 = k.1 := congrArg Fin.val hj
              have hjv' : j.1 = k.1 - 1 := by omega
              cases b <;> [left; right] <;> exact congrArg _ (Fin.ext hjv')
            · rintro (h | h) <;> injection h with hb hj
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                exact congrArg _ (Fin.ext (by change j.1 + 1 = k.1; omega))
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                exact congrArg _ (Fin.ext (by change j.1 + 1 = k.1; omega))
          · constructor
            · intro h; cases h
            · rintro (h | h) <;> injection h with _ hj
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                have := k.2; omega
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                have := k.2; omega
        | phaseIIS1 b j => dsimp [nextSlotState]; split_ifs <;> simp
        | phaseIIS2 b j =>
          dsimp [nextSlotState]; split_ifs
          · simp
          · have h0k : (⟨0, hβs⟩ : Fin βs) ≠ k :=
              fun h ↦ hk.ne (by simpa using congrArg Fin.val h)
            simp [h0k]
      · have hk0 : k = ⟨0, hβs⟩ := Fin.ext (Nat.eq_zero_of_not_pos hk)
        subst hk0
        simp only [prevSlotPair, lt_self_iff_false, dite_false]
        cases s with
        | phaseIS1 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · have hne0 : (⟨j.1 + 1, hlt⟩ : Fin βs) ≠ ⟨0, hβs⟩ := by
              intro h
              have hv : j.1 + 1 = 0 := congrArg Fin.val h
              omega
            simp [hne0]
          · simp
        | phaseIIS1 b j => dsimp [nextSlotState]; split_ifs <;> simp
        | phaseIIS2 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · constructor
            · intro h; cases h
            · rintro (h | h) <;> injection h with _ hj
              · have hjv : j.1 = βp - 1 := congrArg Fin.val hj; omega
              · have hjv : j.1 = βp - 1 := congrArg Fin.val hj; omega
          · have hj_eq : j = ⟨βp - 1, Nat.sub_lt hβp Nat.one_pos⟩ :=
              Fin.ext (by change j.1 = βp - 1; have := j.2; omega)
            subst hj_eq
            cases b <;> simp
    · exact absurd rfl (hs₀ k).1
  | phaseIIS1 b₀ k =>
    cases b₀
    · by_cases hk : 0 < k.1
      · simp only [prevSlotPair, hk, dite_true]
        cases s with
        | phaseIS1 b j =>
          dsimp [nextSlotState]; split_ifs
          · simp
          · have h0k : (⟨0, hβp⟩ : Fin βp) ≠ k :=
              fun h ↦ hk.ne (by simpa using congrArg Fin.val h)
            simp [h0k]
        | phaseIIS1 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · constructor
            · intro h; injection h with _ hj
              have hjv : j.1 + 1 = k.1 := congrArg Fin.val hj
              have hjv' : j.1 = k.1 - 1 := by omega
              cases b <;> [left; right] <;> exact congrArg _ (Fin.ext hjv')
            · rintro (h | h) <;> injection h with hb hj
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                exact congrArg _ (Fin.ext (by change j.1 + 1 = k.1; omega))
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                exact congrArg _ (Fin.ext (by change j.1 + 1 = k.1; omega))
          · constructor
            · intro h; cases h
            · rintro (h | h) <;> injection h with _ hj
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                have := k.2; omega
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                have := k.2; omega
        | phaseIIS2 b j => dsimp [nextSlotState]; split_ifs <;> simp
      · have hk0 : k = ⟨0, hβp⟩ := Fin.ext (Nat.eq_zero_of_not_pos hk)
        subst hk0
        simp only [prevSlotPair, lt_self_iff_false, dite_false]
        cases s with
        | phaseIS1 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · constructor
            · intro h; cases h
            · rintro (h | h) <;> injection h with _ hj
              · have hjv : j.1 = βs - 1 := congrArg Fin.val hj; omega
              · have hjv : j.1 = βs - 1 := congrArg Fin.val hj; omega
          · have hj_eq : j = ⟨βs - 1, Nat.sub_lt hβs Nat.one_pos⟩ :=
              Fin.ext (by change j.1 = βs - 1; have := j.2; omega)
            subst hj_eq
            cases b <;> simp
        | phaseIIS1 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · have hne0 : (⟨j.1 + 1, hlt⟩ : Fin βp) ≠ ⟨0, hβp⟩ := by
              intro h
              have hv : j.1 + 1 = 0 := congrArg Fin.val h
              omega
            simp [hne0]
          · simp
        | phaseIIS2 b j => dsimp [nextSlotState]; split_ifs <;> simp
    · exact absurd rfl ((hs₀ ⟨0, hβs⟩).2.1 k)
  | phaseIIS2 b₀ k =>
    cases b₀
    · by_cases hk : 0 < k.1
      · simp only [prevSlotPair, hk, dite_true]
        cases s with
        | phaseIS1 b j => dsimp [nextSlotState]; split_ifs <;> simp
        | phaseIIS1 b j =>
          dsimp [nextSlotState]; split_ifs
          · simp
          · have h0k : (⟨0, hβp⟩ : Fin βp) ≠ k :=
              fun h ↦ hk.ne (by simpa using congrArg Fin.val h)
            simp [h0k]
        | phaseIIS2 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · constructor
            · intro h; injection h with _ hj
              have hjv : j.1 + 1 = k.1 := congrArg Fin.val hj
              have hjv' : j.1 = k.1 - 1 := by omega
              cases b <;> [left; right] <;> exact congrArg _ (Fin.ext hjv')
            · rintro (h | h) <;> injection h with hb hj
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                exact congrArg _ (Fin.ext (by change j.1 + 1 = k.1; omega))
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                exact congrArg _ (Fin.ext (by change j.1 + 1 = k.1; omega))
          · constructor
            · intro h; cases h
            · rintro (h | h) <;> injection h with _ hj
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                have := k.2; omega
              · have hjv : j.1 = k.1 - 1 := congrArg Fin.val hj
                have := k.2; omega
      · have hk0 : k = ⟨0, hβp⟩ := Fin.ext (Nat.eq_zero_of_not_pos hk)
        subst hk0
        simp only [prevSlotPair, lt_self_iff_false, dite_false]
        cases s with
        | phaseIS1 b j => dsimp [nextSlotState]; split_ifs <;> simp
        | phaseIIS1 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · constructor
            · intro h; cases h
            · rintro (h | h) <;> injection h with _ hj
              · have hjv : j.1 = βp - 1 := congrArg Fin.val hj; omega
              · have hjv : j.1 = βp - 1 := congrArg Fin.val hj; omega
          · have hj_eq : j = ⟨βp - 1, Nat.sub_lt hβp Nat.one_pos⟩ :=
              Fin.ext (by change j.1 = βp - 1; have := j.2; omega)
            subst hj_eq
            cases b <;> simp
        | phaseIIS2 b j =>
          dsimp [nextSlotState]; split_ifs with hlt
          · have hne0 : (⟨j.1 + 1, hlt⟩ : Fin βp) ≠ ⟨0, hβp⟩ := by
              intro h
              have hv : j.1 + 1 = 0 := congrArg Fin.val h
              omega
            simp [hne0]
          · simp
    · exact absurd rfl ((hs₀ ⟨0, hβs⟩).2.2 k)

/-- State-wise outage probability associated with each MDMA protocol state. -/
def stateOutageRate {βs βp : ℕ} (R : ProtocolOutageRates) : ProtocolPhaseSlot βs βp → ℝ
  | .phaseIS1 false _ => R.opIS1s1
  | .phaseIS1 true _ => R.opIS1s2
  | .phaseIIS1 false _ => R.opIIS1s1
  | .phaseIIS1 true _ => R.opIIS1s2
  | .phaseIIS2 false _ => R.opIIS2s1
  | .phaseIIS2 true _ => R.opIIS2s2

private lemma prevSlotPair_flux_eq_one {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    {R : ProtocolOutageRates} (h1 : R.opIS1s1 < 1) (h2 : R.opIIS1s1 < 1) (h3 : R.opIIS2s1 < 1)
    (s₀ : ProtocolPhaseSlot βs βp) :
    unnormWeight R (prevSlotPair hβs hβp s₀).1 *
        (1 - stateOutageRate R (prevSlotPair hβs hβp s₀).1) +
      unnormWeight R (prevSlotPair hβs hβp s₀).2 *
        (1 - stateOutageRate R (prevSlotPair hβs hβp s₀).2) = 1 ∧
      (prevSlotPair hβs hβp s₀).1 ≠ (prevSlotPair hβs hβp s₀).2 := by
  have hs1 : R.slotSuccessIS1 ≠ 0 := (R.slotSuccessIS1_pos h1).ne'
  have hs2 : R.slotSuccessIIS1 ≠ 0 := (R.slotSuccessIIS1_pos h2).ne'
  have hs3 : R.slotSuccessIIS2 ≠ 0 := (R.slotSuccessIIS2_pos h3).ne'
  cases s₀ with
  | phaseIS1 _ k =>
    by_cases hk : 0 < k.1 <;> simp only [prevSlotPair, hk, dite_true, dite_false]
    · refine ⟨?_, by simp⟩
      dsimp [unnormWeight, stateOutageRate]
      rw [ProtocolOutageRates.slotSuccessIS1_def] at *; field_simp [hs1]; ring
    · refine ⟨?_, by simp⟩
      dsimp [unnormWeight, stateOutageRate]
      rw [ProtocolOutageRates.slotSuccessIIS2_def] at *; field_simp [hs3]; ring
  | phaseIIS1 _ k =>
    by_cases hk : 0 < k.1 <;> simp only [prevSlotPair, hk, dite_true, dite_false]
    · refine ⟨?_, by simp⟩
      dsimp [unnormWeight, stateOutageRate]
      rw [ProtocolOutageRates.slotSuccessIIS1_def] at *; field_simp [hs2]; ring
    · refine ⟨?_, by simp⟩
      dsimp [unnormWeight, stateOutageRate]
      rw [ProtocolOutageRates.slotSuccessIS1_def] at *; field_simp [hs1]; ring
  | phaseIIS2 _ k =>
    by_cases hk : 0 < k.1 <;> simp only [prevSlotPair, hk, dite_true, dite_false]
    · refine ⟨?_, by simp⟩
      dsimp [unnormWeight, stateOutageRate]
      rw [ProtocolOutageRates.slotSuccessIIS2_def] at *; field_simp [hs3]; ring
    · refine ⟨?_, by simp⟩
      dsimp [unnormWeight, stateOutageRate]
      rw [ProtocolOutageRates.slotSuccessIIS1_def] at *; field_simp [hs2]; ring

/-- Decomposition of every entry of `stmMatrix` into same-slot transitions plus the cyclic
slot-advancement term `(1 - stateOutageRate R s) * 1_{s' = nextSlotState s}`. -/
private lemma stmMatrix_decomp {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) (s s' : ProtocolPhaseSlot βs βp) :
    stmMatrix hβs hβp R s s' =
      (match s with
        | .phaseIS1 false j =>
            if s' = .phaseIS1 false j then R.opIS1s1 * R.allRelayFailS1
            else if s' = .phaseIS1 true j then R.opIS1s1 * (1 - R.allRelayFailS1) else 0
        | .phaseIS1 true j => if s' = .phaseIS1 false j then R.opIS1s2 else 0
        | .phaseIIS1 false j =>
            if s' = .phaseIIS1 false j then R.opIIS1s1 * R.allRelayFailS1
            else if s' = .phaseIIS1 true j then R.opIIS1s1 * (1 - R.allRelayFailS1) else 0
        | .phaseIIS1 true j => if s' = .phaseIIS1 false j then R.opIIS1s2 else 0
        | .phaseIIS2 false j =>
            if s' = .phaseIIS2 false j then R.opIIS2s1 * R.allRelayFailS2
            else if s' = .phaseIIS2 true j then R.opIIS2s1 * (1 - R.allRelayFailS2) else 0
        | .phaseIIS2 true j => if s' = .phaseIIS2 false j then R.opIIS2s2 else 0) +
      (if s' = nextSlotState hβs hβp s then 1 - stateOutageRate R s else 0) := by
  have hne := nextSlotState_ne_self_false hβs hβp
  have hnf := nextSlotState_is_false hβs hβp s
  cases s with
  | phaseIS1 b j =>
    cases b
    · rw [stmMatrix_eq_nextSlotState_false_IS1]
      dsimp [stateOutageRate]
      by_cases h1 : s' = .phaseIS1 false j
      · subst h1; simp [hne.1 j false]
      · by_cases h2 : s' = .phaseIS1 true j
        · subst h2; simp [h1, hnf.1 j |>.symm]
        · simp [h1, h2]
    · rw [stmMatrix_eq_nextSlotState_true_IS1]
      dsimp [stateOutageRate]
      by_cases h1 : s' = .phaseIS1 false j
      · subst h1; simp [hne.1 j true]
      · simp [h1]
  | phaseIIS1 b j =>
    cases b
    · rw [stmMatrix_eq_nextSlotState_false_IIS1]
      dsimp [stateOutageRate]
      by_cases h1 : s' = .phaseIIS1 false j
      · subst h1; simp [hne.2.1 j false]
      · by_cases h2 : s' = .phaseIIS1 true j
        · subst h2; simp [h1, hnf.2.1 j |>.symm]
        · simp [h1, h2]
    · rw [stmMatrix_eq_nextSlotState_true_IIS1]
      dsimp [stateOutageRate]
      by_cases h1 : s' = .phaseIIS1 false j
      · subst h1; simp [hne.2.1 j true]
      · simp [h1]
  | phaseIIS2 b j =>
    cases b
    · rw [stmMatrix_eq_nextSlotState_false_IIS2]
      dsimp [stateOutageRate]
      by_cases h1 : s' = .phaseIIS2 false j
      · subst h1; simp [hne.2.2 j false]
      · by_cases h2 : s' = .phaseIIS2 true j
        · subst h2; simp [h1, hnf.2.2 j |>.symm]
        · simp [h1, h2]
    · rw [stmMatrix_eq_nextSlotState_true_IIS2]
      dsimp [stateOutageRate]
      by_cases h1 : s' = .phaseIIS2 false j
      · subst h1; simp [hne.2.2 j true]
      · simp [h1]

/-- Helper lemma checking `unnormWeight R ᵥ* stmMatrix hβs hβp R = unnormWeight R`. -/
private lemma unnormWeight_vecMul_stmMatrix {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    {R : ProtocolOutageRates} (h1 : R.opIS1s1 < 1) (h2 : R.opIIS1s1 < 1) (h3 : R.opIIS2s1 < 1) :
    unnormWeight (βs := βs) (βp := βp) R ᵥ* stmMatrix hβs hβp R = unnormWeight R := by
  have hs1 : R.slotSuccessIS1 ≠ 0 := (R.slotSuccessIS1_pos h1).ne'
  have hs2 : R.slotSuccessIIS1 ≠ 0 := (R.slotSuccessIIS1_pos h2).ne'
  have hs3 : R.slotSuccessIIS2 ≠ 0 := (R.slotSuccessIIS2_pos h3).ne'
  ext s'
  rw [Matrix.vecMul, dotProduct]
  simp_rw [stmMatrix_decomp hβs hβp R _ s', mul_add, Finset.sum_add_distrib]
  have h_local :
      (∑ s : ProtocolPhaseSlot βs βp, unnormWeight R s *
        match s with
        | .phaseIS1 false j =>
            if s' = .phaseIS1 false j then R.opIS1s1 * R.allRelayFailS1
            else if s' = .phaseIS1 true j then R.opIS1s1 * (1 - R.allRelayFailS1) else 0
        | .phaseIS1 true j => if s' = .phaseIS1 false j then R.opIS1s2 else 0
        | .phaseIIS1 false j =>
            if s' = .phaseIIS1 false j then R.opIIS1s1 * R.allRelayFailS1
            else if s' = .phaseIIS1 true j then R.opIIS1s1 * (1 - R.allRelayFailS1) else 0
        | .phaseIIS1 true j => if s' = .phaseIIS1 false j then R.opIIS1s2 else 0
        | .phaseIIS2 false j =>
            if s' = .phaseIIS2 false j then R.opIIS2s1 * R.allRelayFailS2
            else if s' = .phaseIIS2 true j then R.opIIS2s1 * (1 - R.allRelayFailS2) else 0
        | .phaseIIS2 true j => if s' = .phaseIIS2 false j then R.opIIS2s2 else 0) =
      match s' with
      | .phaseIS1 false k =>
          unnormWeight (βs := βs) (βp := βp) R (.phaseIS1 false k) *
              (R.opIS1s1 * R.allRelayFailS1) +
            unnormWeight (βs := βs) (βp := βp) R (.phaseIS1 true k) * R.opIS1s2
      | .phaseIS1 true k =>
          unnormWeight (βs := βs) (βp := βp) R (.phaseIS1 false k) *
            (R.opIS1s1 * (1 - R.allRelayFailS1))
      | .phaseIIS1 false k =>
          unnormWeight (βs := βs) (βp := βp) R (.phaseIIS1 false k) *
              (R.opIIS1s1 * R.allRelayFailS1) +
            unnormWeight (βs := βs) (βp := βp) R (.phaseIIS1 true k) * R.opIIS1s2
      | .phaseIIS1 true k =>
          unnormWeight (βs := βs) (βp := βp) R (.phaseIIS1 false k) *
            (R.opIIS1s1 * (1 - R.allRelayFailS1))
      | .phaseIIS2 false k =>
          unnormWeight (βs := βs) (βp := βp) R (.phaseIIS2 false k) *
              (R.opIIS2s1 * R.allRelayFailS2) +
            unnormWeight (βs := βs) (βp := βp) R (.phaseIIS2 true k) * R.opIIS2s2
      | .phaseIIS2 true k =>
          unnormWeight (βs := βs) (βp := βp) R (.phaseIIS2 false k) *
            (R.opIIS2s1 * (1 - R.allRelayFailS2)) := by
    rw [← Equiv.sum_comp (protocolPhaseSlotEquiv βs βp).symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      protocolPhaseSlotEquiv, Equiv.coe_fn_symm_mk]
    cases s' with
    | phaseIS1 b k =>
      cases b
      · simp; ring
      · simp
    | phaseIIS1 b k =>
      cases b
      · simp; ring
      · simp
    | phaseIIS2 b k =>
      cases b
      · simp; ring
      · simp
  rw [h_local]
  cases s' with
  | phaseIS1 b k =>
    cases b
    · have h_adv : (∑ s : ProtocolPhaseSlot βs βp,
          unnormWeight R s * (if ProtocolPhaseSlot.phaseIS1 false k = nextSlotState hβs hβp s then
            1 - stateOutageRate R s else 0)) = 1 := by
        have h_iff := fun s ↦ nextSlotState_eq_iff_prevSlotPair hβs hβp s (.phaseIS1 false k)
          (by simp)
        have h_pair := prevSlotPair_flux_eq_one hβs hβp h1 h2 h3 (.phaseIS1 false k)
        set p1 := (prevSlotPair hβs hβp (.phaseIS1 false k)).1
        set p2 := (prevSlotPair hβs hβp (.phaseIS1 false k)).2
        have hp12 : p1 ≠ p2 := h_pair.2
        have h_rw : ∀ s : ProtocolPhaseSlot βs βp,
            unnormWeight R s * (if ProtocolPhaseSlot.phaseIS1 false k = nextSlotState hβs hβp s then
              1 - stateOutageRate R s else 0) =
            (if s = p1 then unnormWeight R s * (1 - stateOutageRate R s) else 0) +
            (if s = p2 then unnormWeight R s * (1 - stateOutageRate R s) else 0) := by
          intro s
          by_cases heq : ProtocolPhaseSlot.phaseIS1 false k = nextSlotState hβs hβp s
          · rcases (h_iff s).mp heq.symm with hs1' | hs2'
            · simp only [heq, ite_true, hs1', hp12, ite_false, add_zero]
            · simp only [heq, ite_true, hs2', hp12.symm, ite_false, zero_add]
          · have hnor1 : s ≠ p1 := fun hs ↦ heq ((h_iff s).mpr (Or.inl hs)).symm
            have hnor2 : s ≠ p2 := fun hs ↦ heq ((h_iff s).mpr (Or.inr hs)).symm
            simp only [heq, hnor1, hnor2, ite_false, mul_zero, add_zero]
        simp_rw [h_rw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact h_pair.1
      rw [h_adv]; dsimp [unnormWeight]
      rw [ProtocolOutageRates.slotSuccessIS1_def] at *; field_simp [hs1]; ring
    · have h_adv : (∑ s : ProtocolPhaseSlot βs βp,
          unnormWeight R s * (if ProtocolPhaseSlot.phaseIS1 true k = nextSlotState hβs hβp s then
            1 - stateOutageRate R s else 0)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ProtocolPhaseSlot.phaseIS1 true k ≠ nextSlotState hβs hβp s :=
          ((nextSlotState_is_false hβs hβp s).1 k).symm
        simp only [hne, ite_false, mul_zero]
      rw [h_adv, add_zero]; dsimp [unnormWeight]; ring
  | phaseIIS1 b k =>
    cases b
    · have h_adv : (∑ s : ProtocolPhaseSlot βs βp,
          unnormWeight R s * (if ProtocolPhaseSlot.phaseIIS1 false k = nextSlotState hβs hβp s then
            1 - stateOutageRate R s else 0)) = 1 := by
        have h_iff := fun s ↦ nextSlotState_eq_iff_prevSlotPair hβs hβp s (.phaseIIS1 false k)
          (by simp)
        have h_pair := prevSlotPair_flux_eq_one hβs hβp h1 h2 h3 (.phaseIIS1 false k)
        set p1 := (prevSlotPair hβs hβp (.phaseIIS1 false k)).1
        set p2 := (prevSlotPair hβs hβp (.phaseIIS1 false k)).2
        have hp12 : p1 ≠ p2 := h_pair.2
        have h_rw : ∀ s : ProtocolPhaseSlot βs βp,
            unnormWeight R s *
              (if ProtocolPhaseSlot.phaseIIS1 false k = nextSlotState hβs hβp s then
                1 - stateOutageRate R s else 0) =
            (if s = p1 then unnormWeight R s * (1 - stateOutageRate R s) else 0) +
            (if s = p2 then unnormWeight R s * (1 - stateOutageRate R s) else 0) := by
          intro s
          by_cases heq : ProtocolPhaseSlot.phaseIIS1 false k = nextSlotState hβs hβp s
          · rcases (h_iff s).mp heq.symm with hs1' | hs2'
            · simp only [heq, ite_true, hs1', hp12, ite_false, add_zero]
            · simp only [heq, ite_true, hs2', hp12.symm, ite_false, zero_add]
          · have hnor1 : s ≠ p1 := fun hs ↦ heq ((h_iff s).mpr (Or.inl hs)).symm
            have hnor2 : s ≠ p2 := fun hs ↦ heq ((h_iff s).mpr (Or.inr hs)).symm
            simp only [heq, hnor1, hnor2, ite_false, mul_zero, add_zero]
        simp_rw [h_rw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact h_pair.1
      rw [h_adv]; dsimp [unnormWeight]
      rw [ProtocolOutageRates.slotSuccessIIS1_def] at *; field_simp [hs2]; ring
    · have h_adv : (∑ s : ProtocolPhaseSlot βs βp,
          unnormWeight R s * (if ProtocolPhaseSlot.phaseIIS1 true k = nextSlotState hβs hβp s then
            1 - stateOutageRate R s else 0)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ProtocolPhaseSlot.phaseIIS1 true k ≠ nextSlotState hβs hβp s :=
          ((nextSlotState_is_false hβs hβp s).2.1 k).symm
        simp only [hne, ite_false, mul_zero]
      rw [h_adv, add_zero]; dsimp [unnormWeight]; ring
  | phaseIIS2 b k =>
    cases b
    · have h_adv : (∑ s : ProtocolPhaseSlot βs βp,
          unnormWeight R s * (if ProtocolPhaseSlot.phaseIIS2 false k = nextSlotState hβs hβp s then
            1 - stateOutageRate R s else 0)) = 1 := by
        have h_iff := fun s ↦ nextSlotState_eq_iff_prevSlotPair hβs hβp s (.phaseIIS2 false k)
          (by simp)
        have h_pair := prevSlotPair_flux_eq_one hβs hβp h1 h2 h3 (.phaseIIS2 false k)
        set p1 := (prevSlotPair hβs hβp (.phaseIIS2 false k)).1
        set p2 := (prevSlotPair hβs hβp (.phaseIIS2 false k)).2
        have hp12 : p1 ≠ p2 := h_pair.2
        have h_rw : ∀ s : ProtocolPhaseSlot βs βp,
            unnormWeight R s *
              (if ProtocolPhaseSlot.phaseIIS2 false k = nextSlotState hβs hβp s then
                1 - stateOutageRate R s else 0) =
            (if s = p1 then unnormWeight R s * (1 - stateOutageRate R s) else 0) +
            (if s = p2 then unnormWeight R s * (1 - stateOutageRate R s) else 0) := by
          intro s
          by_cases heq : ProtocolPhaseSlot.phaseIIS2 false k = nextSlotState hβs hβp s
          · rcases (h_iff s).mp heq.symm with hs1' | hs2'
            · simp only [heq, ite_true, hs1', hp12, ite_false, add_zero]
            · simp only [heq, ite_true, hs2', hp12.symm, ite_false, zero_add]
          · have hnor1 : s ≠ p1 := fun hs ↦ heq ((h_iff s).mpr (Or.inl hs)).symm
            have hnor2 : s ≠ p2 := fun hs ↦ heq ((h_iff s).mpr (Or.inr hs)).symm
            simp only [heq, hnor1, hnor2, ite_false, mul_zero, add_zero]
        simp_rw [h_rw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact h_pair.1
      rw [h_adv]; dsimp [unnormWeight]
      rw [ProtocolOutageRates.slotSuccessIIS2_def] at *; field_simp [hs3]; ring
    · have h_adv : (∑ s : ProtocolPhaseSlot βs βp,
          unnormWeight R s * (if ProtocolPhaseSlot.phaseIIS2 true k = nextSlotState hβs hβp s then
            1 - stateOutageRate R s else 0)) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ProtocolPhaseSlot.phaseIIS2 true k ≠ nextSlotState hβs hβp s :=
          ((nextSlotState_is_false hβs hβp s).2.2 k).symm
        simp only [hne, ite_false, mul_zero]
      rw [h_adv, add_zero]; dsimp [unnormWeight]; ring

/-- Nonnegativity of `stationaryDist` when step-1 outage rates are strictly `< 1`. -/
theorem stationaryDist_nonneg {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    {R : ProtocolOutageRates} (h1 : R.opIS1s1 < 1) (h2 : R.opIIS1s1 < 1) (h3 : R.opIIS2s1 < 1)
    (s : ProtocolPhaseSlot βs βp) :
    0 ≤ stationaryDist R s := by
  rw [stationaryDist_eq_div]
  refine div_nonneg ?_ (stationaryPartition_pos hβs hβp h1 h2 h3).le
  cases s with
  | phaseIS1 b _ =>
    cases b
    · exact div_nonneg zero_le_one (R.slotSuccessIS1_pos h1).le
    · exact div_nonneg (mul_nonneg R.opIS1s1_mem.1 (sub_nonneg.mpr R.allRelayFailS1_mem.2))
        (R.slotSuccessIS1_pos h1).le
  | phaseIIS1 b _ =>
    cases b
    · exact div_nonneg zero_le_one (R.slotSuccessIIS1_pos h2).le
    · exact div_nonneg (mul_nonneg R.opIIS1s1_mem.1 (sub_nonneg.mpr R.allRelayFailS1_mem.2))
        (R.slotSuccessIIS1_pos h2).le
  | phaseIIS2 b _ =>
    cases b
    · exact div_nonneg zero_le_one (R.slotSuccessIIS2_pos h3).le
    · exact div_nonneg (mul_nonneg R.opIIS2s1_mem.1 (sub_nonneg.mpr R.allRelayFailS2_mem.2))
        (R.slotSuccessIIS2_pos h3).le

/-- Normalization `∑ s, stationaryDist R s = 1` of the stationary state distribution. -/
theorem sum_stationaryDist_eq_one {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    {R : ProtocolOutageRates} (h1 : R.opIS1s1 < 1) (h2 : R.opIIS1s1 < 1) (h3 : R.opIIS2s1 < 1) :
    ∑ s : ProtocolPhaseSlot βs βp, stationaryDist R s = 1 := by
  simp_rw [stationaryDist_eq_div, ← Finset.sum_div, sum_unnormWeight_eq]
  exact div_self (stationaryPartition_pos hβs hβp h1 h2 h3).ne'

/-- Stationarity `stationaryDist R ᵥ* stmMatrix hβs hβp R = stationaryDist R` of `stationaryDist`
with respect to the canonical `ProbabilityTheory.IsStationaryMeasure` predicate. -/
theorem isStationaryMeasure_stmMatrix {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    {R : ProtocolOutageRates} (h1 : R.opIS1s1 < 1) (h2 : R.opIIS1s1 < 1) (h3 : R.opIIS2s1 < 1) :
    IsStationaryMeasure (stmMatrix hβs hβp R) (stationaryDist R) := by
  rw [isStationaryMeasure_iff]
  have h_eq : stationaryDist (βs := βs) (βp := βp) R =
      (stationaryPartition βs βp R)⁻¹ • unnormWeight R := by
    ext s
    rw [stationaryDist_eq_div, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [h_eq, Matrix.smul_vecMul, unnormWeight_vecMul_stmMatrix hβs hβp h1 h2 h3]

/-- Overall system outage probability `OP` obtained by weighting each state's occupancy
probability by its step-wise outage probability. -/
def systemOutageProb {βs βp : ℕ} (R : ProtocolOutageRates)
    (p : ProtocolPhaseSlot βs βp → ℝ) : ℝ :=
  ∑ s : ProtocolPhaseSlot βs βp, stateOutageRate R s * p s

lemma systemOutageProb_def {βs βp : ℕ} (R : ProtocolOutageRates)
    (p : ProtocolPhaseSlot βs βp → ℝ) :
    systemOutageProb R p = ∑ s : ProtocolPhaseSlot βs βp, stateOutageRate R s * p s := (rfl)

/-- Expansion of `systemOutageProb` into the six phase-and-step probability sums. -/
theorem systemOutageProb_eq_phase_sums {βs βp : ℕ} (R : ProtocolOutageRates)
    (p : ProtocolPhaseSlot βs βp → ℝ) :
    systemOutageProb R p =
      R.opIS1s1 * (∑ j : Fin βs, p (.phaseIS1 false j)) +
      R.opIS1s2 * (∑ j : Fin βs, p (.phaseIS1 true j)) +
      R.opIIS1s1 * (∑ j : Fin βp, p (.phaseIIS1 false j)) +
      R.opIIS1s2 * (∑ j : Fin βp, p (.phaseIIS1 true j)) +
      R.opIIS2s1 * (∑ j : Fin βp, p (.phaseIIS2 false j)) +
      R.opIIS2s2 * (∑ j : Fin βp, p (.phaseIIS2 true j)) := by
  rw [systemOutageProb_def, ← Equiv.sum_comp (protocolPhaseSlotEquiv βs βp).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    protocolPhaseSlotEquiv, Equiv.coe_fn_symm_mk, stateOutageRate, Finset.mul_sum]
  ring

/-- System outage probability `OP` lies in `[0, 1]` for any state probability distribution `p`. -/
theorem systemOutageProb_mem_Icc {βs βp : ℕ} (R : ProtocolOutageRates)
    {p : ProtocolPhaseSlot βs βp → ℝ} (hp_nonneg : ∀ s, 0 ≤ p s) (hp_sum : ∑ s, p s = 1) :
    systemOutageProb R p ∈ Set.Icc (0 : ℝ) 1 := by
  have h_bounds : ∀ s : ProtocolPhaseSlot βs βp, stateOutageRate R s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s
    cases s with
    | phaseIS1 b _ => cases b <;> [exact R.opIS1s1_mem; exact R.opIS1s2_mem]
    | phaseIIS1 b _ => cases b <;> [exact R.opIIS1s1_mem; exact R.opIIS1s2_mem]
    | phaseIIS2 b _ => cases b <;> [exact R.opIIS2s1_mem; exact R.opIIS2s2_mem]
  rw [systemOutageProb_def]
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (h_bounds s).1 (hp_nonneg s)
  · calc
      ∑ s : ProtocolPhaseSlot βs βp, stateOutageRate R s * p s
        ≤ ∑ s : ProtocolPhaseSlot βs βp, 1 * p s :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (h_bounds s).2 (hp_nonneg s)
      _ = 1 := by simp [hp_sum]

/-- Strict bounds `0 < OP < 1` on `systemOutageProb` whenever all six step outage rates lie in
`(0, 1)` and `p` is a probability distribution. -/
theorem systemOutageProb_mem_Ioo {βs βp : ℕ} {R : ProtocolOutageRates}
    (h1 : R.opIS1s1 ∈ Set.Ioo (0 : ℝ) 1) (h2 : R.opIS1s2 ∈ Set.Ioo (0 : ℝ) 1)
    (h3 : R.opIIS1s1 ∈ Set.Ioo (0 : ℝ) 1) (h4 : R.opIIS1s2 ∈ Set.Ioo (0 : ℝ) 1)
    (h5 : R.opIIS2s1 ∈ Set.Ioo (0 : ℝ) 1) (h6 : R.opIIS2s2 ∈ Set.Ioo (0 : ℝ) 1)
    {p : ProtocolPhaseSlot βs βp → ℝ} (hp_nonneg : ∀ s, 0 ≤ p s) (hp_sum : ∑ s, p s = 1) :
    systemOutageProb R p ∈ Set.Ioo (0 : ℝ) 1 := by
  have h_ioo : ∀ s : ProtocolPhaseSlot βs βp, stateOutageRate R s ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s
    cases s with
    | phaseIS1 b _ => cases b <;> [exact h1; exact h2]
    | phaseIIS1 b _ => cases b <;> [exact h3; exact h4]
    | phaseIIS2 b _ => cases b <;> [exact h5; exact h6]
  obtain ⟨s₀, _, hs₀_pos⟩ : ∃ s ∈ Finset.univ, 0 < p s := by
    by_contra! h_all_le
    have h_zero : ∀ s, p s = 0 := fun s ↦ le_antisymm (h_all_le s (Finset.mem_univ s)) (hp_nonneg s)
    simp [h_zero] at hp_sum
  refine ⟨?_, ?_⟩
  · rw [systemOutageProb_def]
    exact lt_of_lt_of_le (mul_pos (h_ioo s₀).1 hs₀_pos)
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (h_ioo s).1.le (hp_nonneg s))
        (Finset.mem_univ s₀))
  · rw [systemOutageProb_def]
    calc
      ∑ s : ProtocolPhaseSlot βs βp, stateOutageRate R s * p s
        < ∑ s : ProtocolPhaseSlot βs βp, 1 * p s := by
          refine Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_right (h_ioo s).2.le
            (hp_nonneg s)) ⟨s₀, Finset.mem_univ s₀, ?_⟩
          exact mul_lt_mul_of_pos_right (h_ioo s₀).2 hs₀_pos
      _ = 1 := by simp [hp_sum]

/-- Finite partial-sum algebraic identity for the arithmetico-geometric series of transmission
attempts: for `op ≠ 1`, `∑_{i=1}^N op^{i-1} (1 - op) i = (1 - op^N) / (1 - op) - N * op^N`. -/
theorem timeSlotCost_finiteSum_eq {op : ℝ} (hop : op ≠ 1) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, op ^ (i - 1) * (1 - op) * (i : ℝ) =
      (1 - op ^ N) / (1 - op) - (N : ℝ) * op ^ N := by
  have h1 : 1 - op ≠ 0 := sub_ne_zero.mpr hop.symm
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [h1]
    ring

/-- Average time slot cost limit: for `0 ≤ OP < 1`, the expected number of transmissions
`lim_{N → ∞} ∑_{i=1}^N OP^{i-1} (1 - OP) i` converges to `1 / (1 - OP)`. -/
theorem tendsto_timeSlotCost_eq {op : ℝ} (hop0 : 0 ≤ op) (hop1 : op < 1) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, op ^ (i - 1) * (1 - op) * (i : ℝ))
      atTop (nhds (1 / (1 - op))) := by
  have h_norm : ‖op‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hop0]
    exact hop1
  have h_eq : (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N, op ^ (i - 1) * (1 - op) * (i : ℝ)) =
      fun N : ℕ ↦ (1 - op ^ N) / (1 - op) - (N : ℝ) * op ^ N := by
    ext N
    exact timeSlotCost_finiteSum_eq hop1.ne N
  rw [h_eq]
  have h_pow : Tendsto (fun N : ℕ ↦ op ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one h_norm
  have h_npow : Tendsto (fun N : ℕ ↦ (N : ℝ) * op ^ N) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hop0 hop1
  have h_first : Tendsto (fun N : ℕ ↦ (1 - op ^ N) / (1 - op)) atTop (nhds ((1 - 0) / (1 - op))) :=
    (tendsto_const_nhds.sub h_pow).div_const (1 - op)
  simpa using h_first.sub h_npow

/-- Resource utilization efficiency `φ = 2 / (Tc * (βs + 2 * βp) * bandwidth * power)` of the
two-source MDMA cooperative system. -/
def resourceEfficiency (Tc : ℝ) (βs βp : ℕ) (bandwidth power : ℝ) : ℝ :=
  2 / (Tc * ((βs + 2 * βp : ℕ) : ℝ) * bandwidth * power)

lemma resourceEfficiency_def (Tc : ℝ) (βs βp : ℕ) (bandwidth power : ℝ) :
    resourceEfficiency Tc βs βp bandwidth power =
      2 / (Tc * ((βs + 2 * βp : ℕ) : ℝ) * bandwidth * power) := (rfl)

/-- Closed-form resource utilization efficiency `2 * (1 - op) / ((βs + 2 * βp) * B * W)` upon
substituting `Tc = 1 / (1 - op)`. -/
theorem resourceEfficiency_eq_of_timeSlotCost {op : ℝ} (hop : op ≠ 1)
    (βs βp : ℕ) (bandwidth power : ℝ) :
    resourceEfficiency (1 / (1 - op)) βs βp bandwidth power =
      2 * (1 - op) / (((βs + 2 * βp : ℕ) : ℝ) * bandwidth * power) := by
  have h1 : 1 - op ≠ 0 := sub_ne_zero.mpr hop.symm
  rw [resourceEfficiency_def]
  field_simp [h1]

namespace CooperativeRelayNetwork

variable {m : ℕ} (P : CooperativeRelayNetwork m)

/-- Strict `(0, 1)` bounds for the Phase II source-2 step-2 conditional MRC outage probability
`P.outageStep2S2`. -/
lemma outageStep2S2_mem_Ioo (hm : 0 < m) (hinj : Function.Injective P.rateRD) :
    P.outageStep2S2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [outageStep2S2_def]
  have hinj' : Function.Injective P.swapSources.rateRD := by
    intro i j hij
    rw [swapSources_rateRD, swapSources_rateRD] at hij
    exact hinj hij
  exact outageStep2S1_mem_Ioo P.swapSources hm hinj'

/-- Product `∏ i : Fin m, P.relayFailProbS1 i` lies in `[0, 1]`. -/
lemma prod_relayFailProbS1_mem_Icc :
    (∏ i : Fin m, P.relayFailProbS1 i) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun i _ ↦ (P.relayFailProbS1_mem_Ioo i).1.le, ?_⟩
  have h_aux : ∀ s : Finset (Fin m), ∏ i ∈ s, P.relayFailProbS1 i ≤ 1 := by
    refine Finset.cons_induction (by simp) fun a s _ ih ↦ ?_
    rw [Finset.prod_cons]
    exact (mul_le_of_le_one_right (P.relayFailProbS1_mem_Ioo a).1.le ih).trans
      (P.relayFailProbS1_mem_Ioo a).2.le
  exact h_aux Finset.univ

/-- Product `∏ i : Fin m, P.relayFailProbS2 i` lies in `[0, 1]`. -/
lemma prod_relayFailProbS2_mem_Icc :
    (∏ i : Fin m, P.relayFailProbS2 i) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun i _ ↦ (P.relayFailProbS2_mem_Ioo i).1.le, ?_⟩
  have h_aux : ∀ s : Finset (Fin m), ∏ i ∈ s, P.relayFailProbS2 i ≤ 1 := by
    refine Finset.cons_induction (by simp) fun a s _ ih ↦ ?_
    rw [Finset.prod_cons]
    exact (mul_le_of_le_one_right (P.relayFailProbS2_mem_Ioo a).1.le ih).trans
      (P.relayFailProbS2_mem_Ioo a).2.le
  exact h_aux Finset.univ

/-- Canonical `ProtocolOutageRates` induced by a `CooperativeRelayNetwork` with `0 < m` relays
having pairwise distinct relay-to-destination fading rates. -/
def protocolOutageRates (hm : 0 < m) (hinj : Function.Injective P.rateRD) :
    ProtocolOutageRates where
  opIS1s1 := P.outageStep1S1
  opIS1s2 := P.outageStep2S1
  opIIS1s1 := P.outageStep1S1
  opIIS1s2 := P.outageStep2S1
  opIIS2s1 := P.outageStep1S2
  opIIS2s2 := P.outageStep2S2
  allRelayFailS1 := ∏ i : Fin m, P.relayFailProbS1 i
  allRelayFailS2 := ∏ i : Fin m, P.relayFailProbS2 i
  opIS1s1_mem := Set.Ioo_subset_Icc_self P.outageStep1S1_mem_Ioo
  opIS1s2_mem := Set.Ioo_subset_Icc_self (outageStep2S1_mem_Ioo P hm hinj)
  opIIS1s1_mem := Set.Ioo_subset_Icc_self P.outageStep1S1_mem_Ioo
  opIIS1s2_mem := Set.Ioo_subset_Icc_self (outageStep2S1_mem_Ioo P hm hinj)
  opIIS2s1_mem := Set.Ioo_subset_Icc_self P.outageStep1S2_mem_Ioo
  opIIS2s2_mem := Set.Ioo_subset_Icc_self (P.outageStep2S2_mem_Ioo hm hinj)
  allRelayFailS1_mem := P.prod_relayFailProbS1_mem_Icc
  allRelayFailS2_mem := P.prod_relayFailProbS2_mem_Icc

/-- Phase I and Phase II `S1` outage-rate symmetry identities (`OP_{pIIS1s1} = OP_{pIS1s1}` and
`OP_{pIIS1s2} = OP_{pIS1s2}`). -/
theorem protocolOutageRates_phaseIIS1_eq (hm : 0 < m) (hinj : Function.Injective P.rateRD) :
    (P.protocolOutageRates hm hinj).opIIS1s1 = (P.protocolOutageRates hm hinj).opIS1s1 ∧
      (P.protocolOutageRates hm hinj).opIIS1s2 = (P.protocolOutageRates hm hinj).opIS1s2 :=
  ⟨rfl, rfl⟩

/-- Stationary overall system outage probability `OP` of a `CooperativeRelayNetwork`. -/
def stationarySystemOutageProb (hm : 0 < m) (hinj : Function.Injective P.rateRD) : ℝ :=
  systemOutageProb (βs := P.sharedSlots) (βp := P.personalizedSlots)
    (P.protocolOutageRates hm hinj) (stationaryDist (P.protocolOutageRates hm hinj))

/-- End-to-end strict `(0, 1)` bounds for the stationary overall system outage probability `OP` of
a `CooperativeRelayNetwork` when `0 < η < 1`. -/
theorem stationarySystemOutageProb_mem_Ioo (hm : 0 < m) (hinj : Function.Injective P.rateRD)
    (hη0 : 0 < P.sharedRatio) (hη1 : P.sharedRatio < 1) :
    P.stationarySystemOutageProb hm hinj ∈ Set.Ioo (0 : ℝ) 1 := by
  have hβs : 0 < P.sharedSlots := P.sharedSlots_pos hη0
  have hβp : 0 < P.personalizedSlots := P.personalizedSlots_pos hη1
  let R := P.protocolOutageRates hm hinj
  have h1 : R.opIS1s1 ∈ Set.Ioo (0 : ℝ) 1 := P.outageStep1S1_mem_Ioo
  have h2 : R.opIS1s2 ∈ Set.Ioo (0 : ℝ) 1 := outageStep2S1_mem_Ioo P hm hinj
  have h5 : R.opIIS2s1 ∈ Set.Ioo (0 : ℝ) 1 := P.outageStep1S2_mem_Ioo
  have h6 : R.opIIS2s2 ∈ Set.Ioo (0 : ℝ) 1 := P.outageStep2S2_mem_Ioo hm hinj
  exact systemOutageProb_mem_Ioo h1 h2 h1 h2 h5 h6
    (stationaryDist_nonneg hβs hβp h1.2 h1.2 h5.2)
    (sum_stationaryDist_eq_one hβs hβp h1.2 h1.2 h5.2)

/-- End-to-end convergence of the expected transmission count to `1 / (1 - OP)` at stationarity for
any `CooperativeRelayNetwork` with `0 < η < 1`. -/
theorem tendsto_stationaryTimeSlotCost (hm : 0 < m) (hinj : Function.Injective P.rateRD)
    (hη0 : 0 < P.sharedRatio) (hη1 : P.sharedRatio < 1) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc 1 N,
        (P.stationarySystemOutageProb hm hinj) ^ (i - 1) *
          (1 - P.stationarySystemOutageProb hm hinj) * (i : ℝ))
      atTop (nhds (1 / (1 - P.stationarySystemOutageProb hm hinj))) := by
  have hop := P.stationarySystemOutageProb_mem_Ioo hm hinj hη0 hη1
  exact tendsto_timeSlotCost_eq hop.1.le hop.2

/-- End-to-end closed-form stationary resource utilization efficiency of a
`CooperativeRelayNetwork` with `0 < η < 1`. -/
theorem stationaryResourceEfficiency_eq (hm : 0 < m) (hinj : Function.Injective P.rateRD)
    (hη0 : 0 < P.sharedRatio) (hη1 : P.sharedRatio < 1) (bandwidth : ℝ) :
    resourceEfficiency (1 / (1 - P.stationarySystemOutageProb hm hinj))
      P.sharedSlots P.personalizedSlots bandwidth P.powerS =
      2 * (1 - P.stationarySystemOutageProb hm hinj) /
        (((P.sharedSlots + 2 * P.personalizedSlots : ℕ) : ℝ) * bandwidth * P.powerS) := by
  have hop := P.stationarySystemOutageProb_mem_Ioo hm hinj hη0 hη1
  exact resourceEfficiency_eq_of_timeSlotCost hop.2.ne
    P.sharedSlots P.personalizedSlots bandwidth P.powerS

end CooperativeRelayNetwork

/-- Relay `y`-coordinate `50 - 100 * ((i + 1) - 0.5) / 8 + 5` from Section IV for `0`-indexed
relay `i : Fin 8` (corresponding to `1`-based `i_1 = i + 1 ∈ {1, ..., 8}`). -/
def sectionIVRelayY (i : Fin 8) : ℝ :=
  50 - 100 * (((i.1 : ℝ) + 1) - 0.5) / 8 + 5

/-- Concrete planar 8-relay network from Section IV (`S1 = (20, 20)`, `S2 = (0, 20)`,
`R_i = (50, 50 - 100(i - 0.5)/8 + 5)` for `i = 1..8`, `D = (100, 0)`, `α = 3`, `R_0 = 1`,
`B_t = 10`, `η = 1/2`, `P_S = 1`, `N_0 = 10^{-8}`). -/
def sectionIVNetwork : CooperativeRelayNetwork 8 where
  dS1D := Real.sqrt ((100 - 20) ^ 2 + (0 - 20) ^ 2)
  dS2D := Real.sqrt ((100 - 0) ^ 2 + (0 - 20) ^ 2)
  dS1R := fun i ↦ Real.sqrt ((50 - 20) ^ 2 + (sectionIVRelayY i - 20) ^ 2)
  dS2R := fun i ↦ Real.sqrt ((50 - 0) ^ 2 + (sectionIVRelayY i - 20) ^ 2)
  dRD := fun i ↦ Real.sqrt ((100 - 50) ^ 2 + (0 - sectionIVRelayY i) ^ 2)
  alpha := 3
  powerS := 1
  noiseVar := (10 : ℝ) ^ (-8 : ℝ)
  targetRate := 1
  totalBits := 10
  sharedRatio := 1 / 2
  dS1D_pos := Real.sqrt_pos.mpr (by norm_num)
  dS2D_pos := Real.sqrt_pos.mpr (by norm_num)
  dS1R_pos := fun _ ↦ Real.sqrt_pos.mpr (by positivity)
  dS2R_pos := fun _ ↦ Real.sqrt_pos.mpr (by positivity)
  dRD_pos := fun _ ↦ Real.sqrt_pos.mpr (by positivity)
  alpha_pos := by norm_num
  powerS_pos := by norm_num
  noiseVar_pos := Real.rpow_pos_of_pos (by norm_num) _
  targetRate_pos := by norm_num
  totalBits_pos := by norm_num
  sharedRatio_mem_Icc := ⟨by norm_num, by norm_num⟩

/-- Pairwise distinctness of the relay-to-destination fading rates `rateRD` in `sectionIVNetwork`:
the squared `y`-coordinates `(sectionIVRelayY i)^2` are pairwise distinct across `i : Fin 8`. -/
theorem sectionIVNetwork_injective_rateRD :
    Function.Injective sectionIVNetwork.rateRD := by
  intro i j hij
  have h_snr_ne : sectionIVNetwork.snr ≠ 0 := sectionIVNetwork.snr_pos.ne'
  have h_rpow : sectionIVNetwork.dRD i ^ sectionIVNetwork.alpha =
      sectionIVNetwork.dRD j ^ sectionIVNetwork.alpha := by
    rw [CooperativeRelayNetwork.rateRD_def, CooperativeRelayNetwork.rateRD_def] at hij
    exact (div_left_inj₀ h_snr_ne).mp hij
  have h_dRD : sectionIVNetwork.dRD i = sectionIVNetwork.dRD j :=
    Real.rpow_left_injOn (by norm_num [sectionIVNetwork])
      (sectionIVNetwork.dRD_pos i).le (sectionIVNetwork.dRD_pos j).le h_rpow
  have h_sq : (100 - 50 : ℝ) ^ 2 + (0 - sectionIVRelayY i) ^ 2 =
      (100 - 50 : ℝ) ^ 2 + (0 - sectionIVRelayY j) ^ 2 := by
    have hi_nn : 0 ≤ (100 - 50 : ℝ) ^ 2 + (0 - sectionIVRelayY i) ^ 2 := by positivity
    have hj_nn : 0 ≤ (100 - 50 : ℝ) ^ 2 + (0 - sectionIVRelayY j) ^ 2 := by positivity
    exact (Real.sqrt_inj hi_nn hj_nn).mp h_dRD
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [sectionIVRelayY] at h_sq)

/-- Joint satisfaction of all standing and analytical hypotheses on `sectionIVNetwork`: positive
slot counts `β_s = 5` and `β_p = 5`, pairwise distinct `rateRD`, stationary measure invariance, and
strict `(0, 1)` overall system outage probability. -/
theorem sectionIVNetwork_endToEnd :
    sectionIVNetwork.sharedSlots = 5 ∧
      sectionIVNetwork.personalizedSlots = 5 ∧
      sectionIVNetwork.snrThreshold = 1 ∧
      IsStationaryMeasure
        (stmMatrix (sectionIVNetwork.sharedSlots_pos (by norm_num [sectionIVNetwork]))
          (sectionIVNetwork.personalizedSlots_pos (by norm_num [sectionIVNetwork]))
          (sectionIVNetwork.protocolOutageRates (by decide) sectionIVNetwork_injective_rateRD))
        (stationaryDist
          (sectionIVNetwork.protocolOutageRates (by decide) sectionIVNetwork_injective_rateRD)) ∧
      sectionIVNetwork.stationarySystemOutageProb (by decide) sectionIVNetwork_injective_rateRD ∈
        Set.Ioo (0 : ℝ) 1 := by
  have hη0 : 0 < sectionIVNetwork.sharedRatio := by norm_num [sectionIVNetwork]
  have hη1 : sectionIVNetwork.sharedRatio < 1 := by norm_num [sectionIVNetwork]
  refine ⟨?_, ?_, ?_, ?_,
    sectionIVNetwork.stationarySystemOutageProb_mem_Ioo (by decide)
      sectionIVNetwork_injective_rateRD hη0 hη1⟩
  · rw [CooperativeRelayNetwork.sharedSlots_def, CooperativeRelayNetwork.sharedBits_def]
    norm_num [sectionIVNetwork]
  · rw [CooperativeRelayNetwork.personalizedSlots_def, CooperativeRelayNetwork.personalizedBits_def]
    norm_num [sectionIVNetwork]
  · rw [CooperativeRelayNetwork.snrThreshold_def]
    norm_num [sectionIVNetwork]
  · exact isStationaryMeasure_stmMatrix
      (sectionIVNetwork.sharedSlots_pos hη0)
      (sectionIVNetwork.personalizedSlots_pos hη1)
      sectionIVNetwork.outageStep1S1_mem_Ioo.2
      sectionIVNetwork.outageStep1S1_mem_Ioo.2
      sectionIVNetwork.outageStep1S2_mem_Ioo.2

/-- Un-repaired raw state transition matrix omitting the boundary step-2 transitions at
`j = βs - 1` and `j = βp - 1` (see `README.md#formalization-notes`). -/
def rawUnrepairedStmMatrix {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates) :
    Matrix (ProtocolPhaseSlot βs βp) (ProtocolPhaseSlot βs βp) ℝ
  | .phaseIS1 true j, s' =>
      if hlt : j.1 + 1 < βs then
        if s' = .phaseIS1 false j then R.opIS1s2
        else if s' = .phaseIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIS1s2
        else 0
      else 0
  | s, s' => stmMatrix hβs hβp R s s'

/-- Counterexample for `README.md#formalization-notes`: when `βs = 1`, boundary step-2 row
`(.phaseIS1 true ⟨0, _⟩)` in
`rawUnrepairedStmMatrix` sums to `0 ≠ 1`, so the un-repaired matrix fails `IsStochasticMatrix`. -/
theorem rawUnrepairedStmMatrix_not_isStochasticMatrix (R : ProtocolOutageRates) :
    ¬ IsStochasticMatrix (rawUnrepairedStmMatrix Nat.one_pos Nat.one_pos R) := by
  rw [isStochasticMatrix_iff]
  rintro ⟨_, hrow⟩
  have h0 := hrow (.phaseIS1 true ⟨0, Nat.one_pos⟩)
  simp [rawUnrepairedStmMatrix] at h0

/-- Transition matrix with the misprinted boundary transition
`(pIIS1s1, βp) → (pIIS1s1, 1)` (together with `(pIIS1s2, βp) → (pIIS1s1, 1)`) in place of
advancing to Phase II `S2` state `(pIIS2s1, 1)` (see `README.md#formalization-notes`). -/
def misprintedPhaseIIS1StmMatrix {βs βp : ℕ} (hβs : 0 < βs) (hβp : 0 < βp)
    (R : ProtocolOutageRates) :
    Matrix (ProtocolPhaseSlot βs βp) (ProtocolPhaseSlot βs βp) ℝ
  | .phaseIIS1 false j, s' =>
      if s' = .phaseIIS1 false j then R.opIIS1s1 * R.allRelayFailS1
      else if s' = .phaseIIS1 true j then R.opIIS1s1 * (1 - R.allRelayFailS1)
      else if hlt : j.1 + 1 < βp then
        if s' = .phaseIIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIIS1s1 else 0
      else
        if s' = .phaseIIS1 false ⟨0, hβp⟩ then 1 - R.opIIS1s1 else 0
  | .phaseIIS1 true j, s' =>
      if s' = .phaseIIS1 false j then R.opIIS1s2
      else if hlt : j.1 + 1 < βp then
        if s' = .phaseIIS1 false ⟨j.1 + 1, hlt⟩ then 1 - R.opIIS1s2 else 0
      else
        if s' = .phaseIIS1 false ⟨0, hβp⟩ then 1 - R.opIIS1s2 else 0
  | s, s' => stmMatrix hβs hβp R s s'

/-- Counterexample for `README.md#formalization-notes`: under `misprintedPhaseIIS1StmMatrix`, any
distribution `p`
assigning zero mass to Phase II `S2` continues to assign zero mass to every Phase II `S2` state
after one step (`p ᵥ* T`), trapping the protocol outside Phase II `S2`. -/
theorem misprintedPhaseIIS1StmMatrix_phaseIIS2_invariant {βs βp : ℕ}
    (hβs : 0 < βs) (hβp : 0 < βp) (R : ProtocolOutageRates)
    {p : ProtocolPhaseSlot βs βp → ℝ} (hp : ∀ b j, p (.phaseIIS2 b j) = 0)
    (b' : Bool) (j' : Fin βp) :
    (p ᵥ* misprintedPhaseIIS1StmMatrix hβs hβp R) (.phaseIIS2 b' j') = 0 := by
  rw [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  cases s with
  | phaseIS1 b j =>
    cases b <;> { dsimp [misprintedPhaseIIS1StmMatrix, stmMatrix]; split_ifs <;> simp }
  | phaseIIS1 b j =>
    cases b <;> { dsimp [misprintedPhaseIIS1StmMatrix]; split_ifs <;> simp }
  | phaseIIS2 b j =>
    simp [hp b j]

end

end

end Papers.arxiv_2311_15593
