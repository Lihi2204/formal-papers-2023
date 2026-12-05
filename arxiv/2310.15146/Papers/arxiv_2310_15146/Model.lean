module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kosmas, Özlem Ergun, "When Should
   the FDA Inspect Pharmaceutical Manufacturing Facilities to Better Mitigate Drug Shortages?",
   arXiv:2310.15146 (v1), https://arxiv.org/abs/2310.15146. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Finite-Horizon POMDP Model for FDA Facility Inspections

This module formalizes the finite-horizon partially observable Markov decision process (POMDP)
model of pharmaceutical manufacturing facility degradation and FDA inspection timing from
Daniel Kosmas and Özlem Ergun, *When Should the FDA Inspect Pharmaceutical Manufacturing
Facilities to Better Mitigate Drug Shortages?* (`arXiv:2310.15146v1`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2310.15146».OpState`: operational FDA classification states (`N`, `V`, `O`) with
  finite linear degradation order `N < V < O` and `Finset.Ici` intervals.
- `Papers.«arxiv-2310.15146».FacilityState`, `Papers.«arxiv-2310.15146».FacilityAction`,
  `Papers.«arxiv-2310.15146».FacilityObs`: 6-state Markov chain carrier (`N`, `V`, `O`, `D`, `C`,
  `I`), actions (`inspect`, `noInspect`), and observations (`dr`, `cr`, `nr`).
- `Papers.«arxiv-2310.15146».inspectMatrix`, `Papers.«arxiv-2310.15146».IsDegradationMatrix`,
  `Papers.«arxiv-2310.15146».transitionMatrix`: row-stochastic inspection matrix $P(i)$ and
  degradation transition matrix predicate for $P(ni)$.
- `Papers.«arxiv-2310.15146».inspectedBelief`, `Papers.«arxiv-2310.15146».failureBelief`,
  `Papers.«arxiv-2310.15146».closureBelief`, `Papers.«arxiv-2310.15146».liftOpBelief`,
  `Papers.«arxiv-2310.15146».initialOpBelief`: belief categories on `ProbabilityTheory.IsProbDist`.
- `Papers.«arxiv-2310.15146».probDR`, `Papers.«arxiv-2310.15146».probCR`,
  `Papers.«arxiv-2310.15146».probNR`, `Papers.«arxiv-2310.15146».unnormUpdate`,
  `Papers.«arxiv-2310.15146».beliefUpdate`, `Papers.«arxiv-2310.15146».beliefAt`,
  `Papers.«arxiv-2310.15146».obsProbDR`, `Papers.«arxiv-2310.15146».obsProbCR`,
  `Papers.«arxiv-2310.15146».obsProbNR`: observation probabilities and Bayesian belief filtering.
- `Papers.«arxiv-2310.15146».ConditionalPlan`, `Papers.«arxiv-2310.15146».finPlanActions`,
  `Papers.«arxiv-2310.15146».terminalStateValue`, `Papers.«arxiv-2310.15146».stepReward`,
  `Papers.«arxiv-2310.15146».baseValueRec`, `Papers.«arxiv-2310.15146».horizonBaseValue`:
  conditional plans $\sigma^t_j$, terminal rewards, continuation constants $k_S$, and recursive
  value functions.
- `Papers.«arxiv-2310.15146».opPaths`, `Papers.«arxiv-2310.15146».allOpPaths`,
  `Papers.«arxiv-2310.15146».pathFactor`, `Papers.«arxiv-2310.15146».pathRewardCoeff`,
  `Papers.«arxiv-2310.15146».baseValueClosed`: monotone operational paths $\Theta^m_{SS'}$,
  recursive path weights $f_\theta$, path coefficients $k^m_{SS'}$, and closed-form value
  functions.
- `Papers.«arxiv-2310.15146».baseValueRec_eq_baseValueClosed`,
  `Papers.«arxiv-2310.15146».theorem_equiv`,
  `Papers.«arxiv-2310.15146».theorem_equiv_of_initial`: equivalence between the recursive and
  closed-form value function formulations.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15146v1`):

- Section 3 (`\label{sec:model}`) and Appendix A (`\label{app:notation}`):
  `OpState`, `FacilityState`, `FacilityAction`, `FacilityObs`, `inspectMatrix`,
  `IsDegradationMatrix`, `inspectedBelief`, `failureBelief`, `closureBelief`, `liftOpBelief`,
  `initialOpBelief`, `probDR`, `probCR`, `probNR`, `beliefUpdate`, `beliefAt`, `obsProbDR`,
  `obsProbCR`, `obsProbNR`, `ConditionalPlan`, `finPlanActions`, `terminalStateValue`,
  `stepReward`.
- Equation `\label{eq:rec}`: `baseValueRec`, `horizonBaseValue`, `horizonBaseValue_sub_eq`.
- Equation `\label{eq:nonrec}`: `opPaths`, `allOpPaths`, `pathFactor`, `pathRewardCoeff`,
  `baseValueClosed`.
- Theorem 1 (`\label{thrm:equiv}`, proved in Appendix B `\label{app:pfvar}`):
  `sum_pathFactor_succ_of_ne`, `sum_pathFactor_succ_self`, `baseValueRec_eq_baseValueClosed`,
  `eq_rec_eq_nonrec`, `theorem_equiv`, `theorem_equiv_of_initial`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_15146

/-! ### States, actions, observations, and operational degradation order -/

/-- Operational FDA classification states of a manufacturing facility: `N` (No Action Indicated),
`V` (Voluntary Action Indicated), and `O` (Official Action Indicated). -/
inductive OpState : Type
  | N | V | O
  deriving DecidableEq, Repr

instance instFintypeOpState : Fintype OpState where
  elems := {.N, .V, .O}
  complete s := by cases s <;> simp

@[simp, grind =] lemma card_opState : Fintype.card OpState = 3 := rfl

@[simp]
lemma sum_opState {α : Type*} [AddCommMonoid α] (f : OpState → α) :
    ∑ S : OpState, f S = f .N + f .V + f .O := by
  change ∑ S ∈ ({OpState.N, .V, .O} : Finset OpState), f S = _
  simp [add_assoc]

/-- Canonical index of an operational state in `Fin 3` (`N ↦ 0`, `V ↦ 1`, `O ↦ 2`). -/
def OpState.toFin3Fun : OpState → Fin 3
  | .N => 0 | .V => 1 | .O => 2

/-- Inverse map from `Fin 3` to `OpState` (`0 ↦ N`, `1 ↦ V`, `2 ↦ O`). -/
def OpState.ofFin3Fun : Fin 3 → OpState
  | 0 => .N | 1 => .V | 2 => .O

@[simp, grind =] lemma OpState.toFin3Fun_N : OpState.N.toFin3Fun = 0 := rfl
@[simp, grind =] lemma OpState.toFin3Fun_V : OpState.V.toFin3Fun = 1 := rfl
@[simp, grind =] lemma OpState.toFin3Fun_O : OpState.O.toFin3Fun = 2 := rfl

lemma OpState.toFin3Fun_injective : Function.Injective OpState.toFin3Fun := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

instance instLinearOrderOpState : LinearOrder OpState where
  le a b := a.toFin3Fun ≤ b.toFin3Fun
  lt a b := a.toFin3Fun < b.toFin3Fun
  le_refl a := by exact le_refl a.toFin3Fun
  le_trans _ _ _ := by exact le_trans
  lt_iff_le_not_ge a b := by exact lt_iff_le_not_ge
  le_antisymm _ _ hab hba := by exact OpState.toFin3Fun_injective (le_antisymm hab hba)
  le_total a b := by exact le_total a.toFin3Fun b.toFin3Fun
  toDecidableLE a b := inferInstanceAs (Decidable (a.toFin3Fun ≤ b.toFin3Fun))
  toDecidableLT a b := inferInstanceAs (Decidable (a.toFin3Fun < b.toFin3Fun))
  toDecidableEq := inferInstance
  min a b := if a.toFin3Fun ≤ b.toFin3Fun then a else b
  max a b := if a.toFin3Fun ≤ b.toFin3Fun then b else a
  min_def a b := by rfl
  max_def a b := by rfl
  compare a b := compare a.toFin3Fun b.toFin3Fun
  compare_eq_compareOfLessAndEq a b := by cases a <;> cases b <;> rfl

/-- Order isomorphism `OpState ≃o Fin 3` witnessing the degradation order `N < V < O`. -/
def OpState.toFin3 : OpState ≃o Fin 3 where
  toFun := OpState.toFin3Fun
  invFun := OpState.ofFin3Fun
  left_inv s := by cases s <;> rfl
  right_inv := by decide
  map_rel_iff' := by rfl

@[simp, grind =] lemma OpState.toFin3_N : OpState.toFin3 .N = 0 := rfl
@[simp, grind =] lemma OpState.toFin3_V : OpState.toFin3 .V = 1 := rfl
@[simp, grind =] lemma OpState.toFin3_O : OpState.toFin3 .O = 2 := rfl

@[simp] lemma OpState.N_lt_V : OpState.N < .V := by decide
@[simp] lemma OpState.V_lt_O : OpState.V < .O := by decide
@[simp] lemma OpState.N_lt_O : OpState.N < .O := by decide
@[simp] lemma OpState.N_le (S : OpState) : OpState.N ≤ S := by cases S <;> decide
@[simp] lemma OpState.le_O (S : OpState) : S ≤ OpState.O := by cases S <;> decide

instance instBoundedOrderOpState : BoundedOrder OpState where
  bot := .N
  bot_le := by exact OpState.N_le
  top := .O
  le_top := by exact OpState.le_O

instance instLocallyFiniteOrderOpState : LocallyFiniteOrder OpState :=
  Fintype.toLocallyFiniteOrder

instance instLocallyFiniteOrderTopOpState : LocallyFiniteOrderTop OpState :=
  LocallyFiniteOrderTop.ofIci' OpState
    (fun | .N => {.N, .V, .O} | .V => {.V, .O} | .O => {.O})
    (fun a x ↦ by cases a <;> cases x <;> decide)

@[simp, grind =] lemma opState_Ici_N : Finset.Ici OpState.N = {.N, .V, .O} := rfl
@[simp, grind =] lemma opState_Ici_V : Finset.Ici OpState.V = {.V, .O} := rfl
@[simp, grind =] lemma opState_Ici_O : Finset.Ici OpState.O = {.O} := rfl

lemma sum_Ici_N {α : Type*} [AddCommMonoid α] (f : OpState → α) :
    ∑ S' ∈ Finset.Ici OpState.N, f S' = f .N + f .V + f .O := by simp [add_assoc]

lemma sum_Ici_V {α : Type*} [AddCommMonoid α] (f : OpState → α) :
    ∑ S' ∈ Finset.Ici OpState.V, f S' = f .V + f .O := by simp

lemma sum_Ici_O {α : Type*} [AddCommMonoid α] (f : OpState → α) :
    ∑ S' ∈ Finset.Ici OpState.O, f S' = f .O := by simp

/-- Full 6-state Markov chain state space of the manufacturing facility: operational states `N`,
`V`, `O`, manufacturing failure `D`, non-mandatory maintenance closure `C`, and inspected `I`. -/
inductive FacilityState : Type
  | N | V | O | D | C | I
  deriving DecidableEq, Repr

instance instFintypeFacilityState : Fintype FacilityState where
  elems := {.N, .V, .O, .D, .C, .I}
  complete s := by cases s <;> simp

@[simp, grind =] lemma card_facilityState : Fintype.card FacilityState = 6 := rfl

@[simp]
lemma sum_facilityState {α : Type*} [AddCommMonoid α] (f : FacilityState → α) :
    ∑ S : FacilityState, f S = f .N + f .V + f .O + f .D + f .C + f .I := by
  change ∑ S ∈ ({FacilityState.N, .V, .O, .D, .C, .I} : Finset FacilityState), f S = _
  simp [add_assoc]

/-- Canonical embedding of operational classification states into the 6-state facility space. -/
def OpState.toFacilityState : OpState → FacilityState
  | .N => .N | .V => .V | .O => .O

lemma OpState.toFacilityState_def (S : OpState) :
    S.toFacilityState = match S with | .N => .N | .V => .V | .O => .O := rfl

@[simp, grind =] lemma OpState.toFacilityState_N : OpState.N.toFacilityState = .N := rfl
@[simp, grind =] lemma OpState.toFacilityState_V : OpState.V.toFacilityState = .V := rfl
@[simp, grind =] lemma OpState.toFacilityState_O : OpState.O.toFacilityState = .O := rfl

lemma OpState.toFacilityState_injective : Function.Injective OpState.toFacilityState := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

@[simp, grind =]
lemma OpState.toFacilityState_inj {S S' : OpState} :
    S.toFacilityState = S'.toFacilityState ↔ S = S' :=
  OpState.toFacilityState_injective.eq_iff

@[simp] lemma OpState.toFacilityState_ne_D (S : OpState) : S.toFacilityState ≠ .D := by
  cases S <;> decide
@[simp] lemma OpState.toFacilityState_ne_C (S : OpState) : S.toFacilityState ≠ .C := by
  cases S <;> decide
@[simp] lemma OpState.toFacilityState_ne_I (S : OpState) : S.toFacilityState ≠ .I := by
  cases S <;> decide

/-- FDA action in a decision period: `inspect` ($i$) or `noInspect` ($ni$). -/
inductive FacilityAction : Type
  | inspect | noInspect
  deriving DecidableEq, Repr

instance instFintypeFacilityAction : Fintype FacilityAction where
  elems := {.inspect, .noInspect}
  complete a := by cases a <;> simp

@[simp]
lemma sum_facilityAction {α : Type*} [AddCommMonoid α] (f : FacilityAction → α) :
    ∑ a : FacilityAction, f a = f .inspect + f .noInspect := by
  change ∑ a ∈ ({FacilityAction.inspect, .noInspect} : Finset FacilityAction), f a = _
  simp

/-- Observation received by the FDA in each time period: `dr` (reported manufacturing failure),
`cr` (reported non-mandatory maintenance closure), or `nr` (no reported issues). -/
inductive FacilityObs : Type
  | dr | cr | nr
  deriving DecidableEq, Repr

instance instFintypeFacilityObs : Fintype FacilityObs where
  elems := {.dr, .cr, .nr}
  complete o := by cases o <;> simp

@[simp]
lemma sum_facilityObs {α : Type*} [AddCommMonoid α] (f : FacilityObs → α) :
    ∑ o : FacilityObs, f o = f .dr + f .cr + f .nr := by
  change ∑ o ∈ ({FacilityObs.dr, .cr, .nr} : Finset FacilityObs), f o = _
  simp [add_assoc]

/-! ### Transition matrices $P(i)$ and $P(ni)$ on `Matrix.rowStochastic` -/

/-- Transition matrix $P(i)$ under inspection: every facility state transitions with probability $1$
into the absorbing inspected state `I`. -/
noncomputable def inspectMatrix : Matrix FacilityState FacilityState ℝ :=
  Matrix.of fun _ S' ↦ if S' = .I then 1 else 0

lemma inspectMatrix_def :
    inspectMatrix = Matrix.of fun _ S' ↦ if S' = FacilityState.I then (1 : ℝ) else 0 := rfl

lemma inspectMatrix_apply (S S' : FacilityState) :
    inspectMatrix S S' = if S' = .I then 1 else 0 := rfl

@[simp, grind =] lemma inspectMatrix_apply_I (S : FacilityState) : inspectMatrix S .I = 1 := rfl
@[simp, grind =] lemma inspectMatrix_apply_N (S : FacilityState) : inspectMatrix S .N = 0 := rfl
@[simp, grind =] lemma inspectMatrix_apply_V (S : FacilityState) : inspectMatrix S .V = 0 := rfl
@[simp, grind =] lemma inspectMatrix_apply_O (S : FacilityState) : inspectMatrix S .O = 0 := rfl
@[simp, grind =] lemma inspectMatrix_apply_D (S : FacilityState) : inspectMatrix S .D = 0 := rfl
@[simp, grind =] lemma inspectMatrix_apply_C (S : FacilityState) : inspectMatrix S .C = 0 := rfl

lemma inspectMatrix_apply_of_ne (S : FacilityState) {S' : FacilityState} (h : S' ≠ .I) :
    inspectMatrix S S' = 0 := by simp [inspectMatrix_apply, h]

/-- The inspection transition matrix $P(i)$ is row-stochastic. -/
lemma inspectMatrix_mem_rowStochastic :
    inspectMatrix ∈ Matrix.rowStochastic ℝ FacilityState := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ by simp⟩
  rw [inspectMatrix_apply]; split_ifs <;> norm_num

/-- Structural predicate for the no-inspection degradation transition matrix $P(ni)$:
row-stochasticity on `FacilityState`, operational upper-triangularity (no quality improvement
without inspection), zero spontaneous transition into `I` from operational states, and absorbing
terminal states `D`, `C`, and `I`. -/
def IsDegradationMatrix (P : Matrix FacilityState FacilityState ℝ) : Prop :=
  P ∈ Matrix.rowStochastic ℝ FacilityState ∧
    (∀ S S' : OpState, S' < S → P S.toFacilityState S'.toFacilityState = 0) ∧
    (∀ S : OpState, P S.toFacilityState .I = 0) ∧
    P .D .D = 1 ∧ P .C .C = 1 ∧ P .I .I = 1

lemma isDegradationMatrix_def (P : Matrix FacilityState FacilityState ℝ) :
    IsDegradationMatrix P =
      (P ∈ Matrix.rowStochastic ℝ FacilityState ∧
        (∀ S S' : OpState, S' < S → P S.toFacilityState S'.toFacilityState = 0) ∧
        (∀ S : OpState, P S.toFacilityState .I = 0) ∧
        P .D .D = 1 ∧ P .C .C = 1 ∧ P .I .I = 1) := rfl

@[simp, grind =]
lemma isDegradationMatrix_iff {P : Matrix FacilityState FacilityState ℝ} :
    IsDegradationMatrix P ↔
      P ∈ Matrix.rowStochastic ℝ FacilityState ∧
        (∀ S S' : OpState, S' < S → P S.toFacilityState S'.toFacilityState = 0) ∧
        (∀ S : OpState, P S.toFacilityState .I = 0) ∧
        P .D .D = 1 ∧ P .C .C = 1 ∧ P .I .I = 1 := Iff.rfl

/-- Characterization of `IsDegradationMatrix` via explicit zero and unit matrix entries. -/
lemma isDegradationMatrix_iff_entries {P : Matrix FacilityState FacilityState ℝ} :
    IsDegradationMatrix P ↔
      P ∈ Matrix.rowStochastic ℝ FacilityState ∧
        P .V .N = 0 ∧ P .O .N = 0 ∧ P .O .V = 0 ∧
        P .N .I = 0 ∧ P .V .I = 0 ∧ P .O .I = 0 ∧
        P .D .D = 1 ∧ P .C .C = 1 ∧ P .I .I = 1 := by
  rw [isDegradationMatrix_iff]
  refine ⟨fun ⟨hstoch, htri, hI, hD, hC, hII⟩ ↦
    ⟨hstoch, htri .V .N (by decide), htri .O .N (by decide), htri .O .V (by decide),
      hI .N, hI .V, hI .O, hD, hC, hII⟩, ?_⟩
  rintro ⟨hstoch, hVN, hON, hOV, hNI, hVI, hOI, hD, hC, hII⟩
  refine ⟨hstoch, fun S S' hlt ↦ ?_, fun S ↦ ?_, hD, hC, hII⟩
  · cases S <;> cases S' <;> first | exact absurd hlt (by decide) | assumption
  · cases S <;> assumption

namespace IsDegradationMatrix

variable {P : Matrix FacilityState FacilityState ℝ}

lemma mem_rowStochastic (hP : IsDegradationMatrix P) :
    P ∈ Matrix.rowStochastic ℝ FacilityState := hP.1

lemma nonneg (hP : IsDegradationMatrix P) (S S' : FacilityState) : 0 ≤ P S S' :=
  Matrix.nonneg_of_mem_rowStochastic hP.mem_rowStochastic

lemma le_one (hP : IsDegradationMatrix P) (S S' : FacilityState) : P S S' ≤ 1 :=
  Matrix.le_one_of_mem_rowStochastic hP.mem_rowStochastic

lemma row_sum_eq_one (hP : IsDegradationMatrix P) (S : FacilityState) :
    ∑ S' : FacilityState, P S S' = 1 :=
  Matrix.sum_row_of_mem_rowStochastic hP.mem_rowStochastic S

lemma op_eq_zero_of_lt (hP : IsDegradationMatrix P) {S S' : OpState} (hlt : S' < S) :
    P S.toFacilityState S'.toFacilityState = 0 := hP.2.1 S S' hlt

lemma apply_V_N (hP : IsDegradationMatrix P) : P .V .N = 0 :=
  hP.op_eq_zero_of_lt (S := .V) (S' := .N) (by decide)
lemma apply_O_N (hP : IsDegradationMatrix P) : P .O .N = 0 :=
  hP.op_eq_zero_of_lt (S := .O) (S' := .N) (by decide)
lemma apply_O_V (hP : IsDegradationMatrix P) : P .O .V = 0 :=
  hP.op_eq_zero_of_lt (S := .O) (S' := .V) (by decide)

lemma op_apply_I (hP : IsDegradationMatrix P) (S : OpState) :
    P S.toFacilityState .I = 0 := hP.2.2.1 S

lemma apply_N_I (hP : IsDegradationMatrix P) : P .N .I = 0 := hP.op_apply_I .N
lemma apply_V_I (hP : IsDegradationMatrix P) : P .V .I = 0 := hP.op_apply_I .V
lemma apply_O_I (hP : IsDegradationMatrix P) : P .O .I = 0 := hP.op_apply_I .O
lemma apply_D_D (hP : IsDegradationMatrix P) : P .D .D = 1 := hP.2.2.2.1
lemma apply_C_C (hP : IsDegradationMatrix P) : P .C .C = 1 := hP.2.2.2.2.1
lemma apply_I_I (hP : IsDegradationMatrix P) : P .I .I = 1 := hP.2.2.2.2.2

private lemma off_diag_eq_zero_of_diag_eq_one (hP : IsDegradationMatrix P)
    {A S : FacilityState} (hdiag : P A A = 1) (hne : S ≠ A) : P A S = 0 := by
  have hsum := hP.row_sum_eq_one A
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({S, A} : Finset _))
    fun x _ _ ↦ hP.nonneg A x
  rw [Finset.sum_pair hne] at hsub
  linarith [hP.nonneg A S]

lemma apply_D_of_ne (hP : IsDegradationMatrix P) {S : FacilityState} (hne : S ≠ .D) :
    P .D S = 0 := hP.off_diag_eq_zero_of_diag_eq_one hP.apply_D_D hne

lemma apply_C_of_ne (hP : IsDegradationMatrix P) {S : FacilityState} (hne : S ≠ .C) :
    P .C S = 0 := hP.off_diag_eq_zero_of_diag_eq_one hP.apply_C_C hne

lemma apply_I_of_ne (hP : IsDegradationMatrix P) {S : FacilityState} (hne : S ≠ .I) :
    P .I S = 0 := hP.off_diag_eq_zero_of_diag_eq_one hP.apply_I_I hne

/-- Operational row identity: for any operational state $S \in \{N, V, O\}$, the transition
probabilities into $\{N, V, O\}$ sum to $1 - p_{SD} - p_{SC}$. -/
lemma sum_opState_eq (hP : IsDegradationMatrix P) (S : OpState) :
    ∑ S' : OpState, P S.toFacilityState S'.toFacilityState =
      1 - P S.toFacilityState .D - P S.toFacilityState .C := by
  have hrow := hP.row_sum_eq_one S.toFacilityState
  rw [sum_facilityState] at hrow
  simp only [sum_opState, OpState.toFacilityState_N, OpState.toFacilityState_V,
    OpState.toFacilityState_O]
  linarith [hP.op_apply_I S]

/-- Operational row identity summed over reachable operational states `Finset.Ici S`. -/
lemma sum_Ici_eq (hP : IsDegradationMatrix P) (S : OpState) :
    ∑ S' ∈ Finset.Ici S, P S.toFacilityState S'.toFacilityState =
      1 - P S.toFacilityState .D - P S.toFacilityState .C := by
  rw [← hP.sum_opState_eq S]
  cases S <;> simp [sum_opState, hP.apply_V_N, hP.apply_O_N, hP.apply_O_V, add_assoc]

/-- Row identity for operational state $N$: $p_{NN} + p_{NV} + p_{NO} = 1 - p_{ND} - p_{NC}$. -/
lemma row_N_eq (hP : IsDegradationMatrix P) :
    P .N .N + P .N .V + P .N .O = 1 - P .N .D - P .N .C := by
  simpa [sum_opState] using hP.sum_opState_eq .N

/-- Row identity for operational state $V$: $p_{VV} + p_{VO} = 1 - p_{VD} - p_{VC}$. -/
lemma row_V_eq (hP : IsDegradationMatrix P) :
    P .V .V + P .V .O = 1 - P .V .D - P .V .C := by
  have h := hP.sum_opState_eq .V
  simp only [sum_opState, OpState.toFacilityState_V, OpState.toFacilityState_N,
    OpState.toFacilityState_O, hP.apply_V_N, zero_add] at h
  exact h

/-- Row identity for operational state $O$: $p_{OO} = 1 - p_{OD} - p_{OC}$. -/
lemma row_O_eq (hP : IsDegradationMatrix P) :
    P .O .O = 1 - P .O .D - P .O .C := by
  have h := hP.sum_opState_eq .O
  simp only [sum_opState, OpState.toFacilityState_O, OpState.toFacilityState_N,
    OpState.toFacilityState_V, hP.apply_O_N, hP.apply_O_V, add_zero, zero_add] at h
  exact h

lemma add_D_C_le_one (hP : IsDegradationMatrix P) (S : OpState) :
    P S.toFacilityState .D + P S.toFacilityState .C ≤ 1 := by
  have hsum : 0 ≤ ∑ S' : OpState, P S.toFacilityState S'.toFacilityState :=
    Finset.sum_nonneg fun _ _ ↦ hP.nonneg _ _
  linarith [hP.sum_opState_eq S]

end IsDegradationMatrix

/-- Action-indexed Markov transition matrix dispatching `.inspect` to `inspectMatrix` and
`.noInspect` to the degradation matrix `P`. -/
noncomputable def transitionMatrix (P : Matrix FacilityState FacilityState ℝ) :
    FacilityAction → Matrix FacilityState FacilityState ℝ
  | .inspect => inspectMatrix | .noInspect => P

lemma transitionMatrix_def (P : Matrix FacilityState FacilityState ℝ) (a : FacilityAction) :
    transitionMatrix P a = match a with | .inspect => inspectMatrix | .noInspect => P := rfl

@[simp, grind =] lemma transitionMatrix_inspect (P : Matrix FacilityState FacilityState ℝ) :
    transitionMatrix P .inspect = inspectMatrix := rfl
@[simp, grind =] lemma transitionMatrix_noInspect (P : Matrix FacilityState FacilityState ℝ) :
    transitionMatrix P .noInspect = P := rfl

lemma transitionMatrix_mem_rowStochastic {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (a : FacilityAction) :
    transitionMatrix P a ∈ Matrix.rowStochastic ℝ FacilityState := by
  cases a
  · exact inspectMatrix_mem_rowStochastic
  · exact hP.mem_rowStochastic

/-! ### Belief vectors and belief categories on `ProbabilityTheory.IsProbDist` -/

/-- Point-mass belief vector `(0, 0, 0, 0, 0, 1)` representing an inspected facility. -/
noncomputable def inspectedBelief : FacilityState → ℝ := Pi.single FacilityState.I 1

lemma inspectedBelief_def : inspectedBelief = Pi.single FacilityState.I (1 : ℝ) := rfl

@[simp, grind =] lemma inspectedBelief_I : inspectedBelief .I = 1 :=
  Pi.single_eq_same FacilityState.I 1

lemma inspectedBelief_of_ne {S : FacilityState} (h : S ≠ .I) : inspectedBelief S = 0 :=
  Pi.single_eq_of_ne h 1

lemma isProbDist_inspectedBelief : ProbabilityTheory.IsProbDist inspectedBelief :=
  ProbabilityTheory.isProbDist_pi_single FacilityState.I

/-- Point-mass belief vector `(0, 0, 0, 1, 0, 0)` representing manufacturing failure. -/
noncomputable def failureBelief : FacilityState → ℝ := Pi.single FacilityState.D 1

lemma failureBelief_def : failureBelief = Pi.single FacilityState.D (1 : ℝ) := rfl

@[simp, grind =] lemma failureBelief_D : failureBelief .D = 1 :=
  Pi.single_eq_same FacilityState.D 1

lemma failureBelief_of_ne {S : FacilityState} (h : S ≠ .D) : failureBelief S = 0 :=
  Pi.single_eq_of_ne h 1

lemma isProbDist_failureBelief : ProbabilityTheory.IsProbDist failureBelief :=
  ProbabilityTheory.isProbDist_pi_single FacilityState.D

/-- Point-mass belief vector `(0, 0, 0, 0, 1, 0)` representing non-mandatory maintenance closure. -/
noncomputable def closureBelief : FacilityState → ℝ := Pi.single FacilityState.C 1

lemma closureBelief_def : closureBelief = Pi.single FacilityState.C (1 : ℝ) := rfl

@[simp, grind =] lemma closureBelief_C : closureBelief .C = 1 :=
  Pi.single_eq_same FacilityState.C 1

lemma closureBelief_of_ne {S : FacilityState} (h : S ≠ .C) : closureBelief S = 0 :=
  Pi.single_eq_of_ne h 1

lemma isProbDist_closureBelief : ProbabilityTheory.IsProbDist closureBelief :=
  ProbabilityTheory.isProbDist_pi_single FacilityState.C

/-- Lifts an operational belief vector `b : OpState → ℝ` to `(b .N, b .V, b .O, 0, 0, 0)`. -/
def liftOpBelief (b : OpState → ℝ) : FacilityState → ℝ
  | .N => b .N | .V => b .V | .O => b .O | .D => 0 | .C => 0 | .I => 0

lemma liftOpBelief_def (b : OpState → ℝ) (S : FacilityState) :
    liftOpBelief b S =
      match S with
      | .N => b .N | .V => b .V | .O => b .O | .D => 0 | .C => 0 | .I => 0 := rfl

@[simp, grind =] lemma liftOpBelief_N (b : OpState → ℝ) : liftOpBelief b .N = b .N := rfl
@[simp, grind =] lemma liftOpBelief_V (b : OpState → ℝ) : liftOpBelief b .V = b .V := rfl
@[simp, grind =] lemma liftOpBelief_O (b : OpState → ℝ) : liftOpBelief b .O = b .O := rfl
@[simp, grind =] lemma liftOpBelief_D (b : OpState → ℝ) : liftOpBelief b .D = 0 := rfl
@[simp, grind =] lemma liftOpBelief_C (b : OpState → ℝ) : liftOpBelief b .C = 0 := rfl
@[simp, grind =] lemma liftOpBelief_I (b : OpState → ℝ) : liftOpBelief b .I = 0 := rfl

lemma liftOpBelief_toFacilityState (b : OpState → ℝ) (S : OpState) :
    liftOpBelief b S.toFacilityState = b S := by cases S <;> rfl

@[grind =]
lemma sum_liftOpBelief (b : OpState → ℝ) :
    ∑ S : FacilityState, liftOpBelief b S = ∑ S : OpState, b S := by
  simp [sum_facilityState, sum_opState]

@[grind =]
lemma isProbDist_liftOpBelief_iff {b : OpState → ℝ} :
    ProbabilityTheory.IsProbDist (liftOpBelief b) ↔ ProbabilityTheory.IsProbDist b := by
  rw [ProbabilityTheory.isProbDist_iff, ProbabilityTheory.isProbDist_iff, sum_liftOpBelief]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun S ↦ ?_, hsum⟩, fun ⟨hnn, hsum⟩ ↦ ⟨fun S ↦ ?_, hsum⟩⟩
  · simpa [liftOpBelief_toFacilityState] using hnn S.toFacilityState
  · cases S <;> simp [hnn]

lemma isProbDist_liftOpBelief {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) :
    ProbabilityTheory.IsProbDist (liftOpBelief b) :=
  isProbDist_liftOpBelief_iff.mpr hb

/-- Initial operational belief vector $b^1 = (1, 0, 0)$ concentrating full mass on `N`. -/
noncomputable def initialOpBelief : OpState → ℝ := Pi.single OpState.N 1

lemma initialOpBelief_def : initialOpBelief = Pi.single OpState.N (1 : ℝ) := rfl

@[simp, grind =] lemma initialOpBelief_N : initialOpBelief .N = 1 :=
  Pi.single_eq_same OpState.N 1
@[simp, grind =] lemma initialOpBelief_V : initialOpBelief .V = 0 :=
  Pi.single_eq_of_ne (by decide) 1
@[simp, grind =] lemma initialOpBelief_O : initialOpBelief .O = 0 :=
  Pi.single_eq_of_ne (by decide) 1

lemma isProbDist_initialOpBelief : ProbabilityTheory.IsProbDist initialOpBelief :=
  ProbabilityTheory.isProbDist_pi_single OpState.N

/-! ### Observation probabilities and Bayesian belief filtering -/

/-- One-step probability $P[(dr)]$ of observing a manufacturing failure from belief `b`. -/
noncomputable def probDR (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) : ℝ :=
  ∑ S : OpState, P S.toFacilityState .D * b S

/-- One-step probability $P[(cr)]$ of observing a non-mandatory maintenance closure from `b`. -/
noncomputable def probCR (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) : ℝ :=
  ∑ S : OpState, P S.toFacilityState .C * b S

/-- One-step probability $P[(nr)]$ of observing no reported issues from belief `b`. -/
noncomputable def probNR (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) : ℝ :=
  ∑ S : OpState, (∑ S' : OpState, P S.toFacilityState S'.toFacilityState) * b S

lemma probDR_def (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    probDR P b = ∑ S : OpState, P S.toFacilityState .D * b S := rfl
lemma probCR_def (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    probCR P b = ∑ S : OpState, P S.toFacilityState .C * b S := rfl
lemma probNR_def (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    probNR P b = ∑ S : OpState, (∑ S' : OpState, P S.toFacilityState S'.toFacilityState) * b S :=
  rfl

/-- Explicit 3-state expansion of `probDR`. -/
lemma probDR_eq (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    probDR P b = P .N .D * b .N + P .V .D * b .V + P .O .D * b .O := by simp [probDR]

/-- Explicit 3-state expansion of `probCR`. -/
lemma probCR_eq (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    probCR P b = P .N .C * b .N + P .V .C * b .V + P .O .C * b .O := by simp [probCR]

/-- Explicit 3-state expansion of `probNR` under `IsDegradationMatrix P`. -/
lemma probNR_eq {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (b : OpState → ℝ) :
    probNR P b =
      (P .N .O + P .N .V + P .N .N) * b .N + (P .V .O + P .V .V) * b .V + P .O .O * b .O := by
  simp only [probNR, sum_opState, OpState.toFacilityState_N, OpState.toFacilityState_V,
    OpState.toFacilityState_O, hP.apply_V_N, hP.apply_O_N, hP.apply_O_V]
  ring

lemma probDR_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) : 0 ≤ probDR P b :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (hP.nonneg _ _) (hb S)

lemma probCR_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) : 0 ≤ probCR P b :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (hP.nonneg _ _) (hb S)

lemma probNR_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) : 0 ≤ probNR P b :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hP.nonneg _ _) (hb S)

lemma probDR_add_probCR_add_probNR_eq_sum {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (b : OpState → ℝ) :
    probDR P b + probCR P b + probNR P b = ∑ S : OpState, b S := by
  simp only [probDR, probCR, probNR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [hP.sum_opState_eq S]; ring

/-- Under `IsDegradationMatrix P` and `ProbabilityTheory.IsProbDist b`, the three observation
probabilities sum to $1$. -/
lemma probDR_add_probCR_add_probNR_eq_one {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) :
    probDR P b + probCR P b + probNR P b = 1 := by
  rw [probDR_add_probCR_add_probNR_eq_sum hP b, hb.sum_eq_one]

lemma probDR_le_one {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) : probDR P b ≤ 1 := by
  linarith [probDR_add_probCR_add_probNR_eq_one hP hb, probCR_nonneg hP hb.nonneg,
    probNR_nonneg hP hb.nonneg]

lemma probCR_le_one {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) : probCR P b ≤ 1 := by
  linarith [probDR_add_probCR_add_probNR_eq_one hP hb, probDR_nonneg hP hb.nonneg,
    probNR_nonneg hP hb.nonneg]

lemma probNR_le_one {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) : probNR P b ≤ 1 := by
  linarith [probDR_add_probCR_add_probNR_eq_one hP hb, probDR_nonneg hP hb.nonneg,
    probCR_nonneg hP hb.nonneg]

/-- One-step unnormalized operational belief pushforward $\sum_{S \in \{N,V,O\}} p_{SS'} b_S$. -/
noncomputable def unnormUpdate (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ)
    (S' : OpState) : ℝ := ∑ S : OpState, P S.toFacilityState S'.toFacilityState * b S

lemma unnormUpdate_def (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    unnormUpdate P b = fun S' ↦ ∑ S : OpState, P S.toFacilityState S'.toFacilityState * b S := rfl
lemma unnormUpdate_apply (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ)
    (S' : OpState) :
    unnormUpdate P b S' = ∑ S : OpState, P S.toFacilityState S'.toFacilityState * b S := rfl

@[grind =] lemma unnormUpdate_N {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (b : OpState → ℝ) : unnormUpdate P b .N = P .N .N * b .N := by
  simp [unnormUpdate, sum_opState, hP.apply_V_N, hP.apply_O_N]

@[grind =] lemma unnormUpdate_V {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (b : OpState → ℝ) :
    unnormUpdate P b .V = P .N .V * b .N + P .V .V * b .V := by
  simp [unnormUpdate, sum_opState, hP.apply_O_V]

@[simp, grind =] lemma unnormUpdate_O (P : Matrix FacilityState FacilityState ℝ)
    (b : OpState → ℝ) : unnormUpdate P b .O = P .N .O * b .N + P .V .O * b .V + P .O .O * b .O := by
  simp [unnormUpdate, sum_opState]

@[grind =] lemma sum_unnormUpdate (P : Matrix FacilityState FacilityState ℝ)
    (b : OpState → ℝ) : ∑ S' : OpState, unnormUpdate P b S' = probNR P b := by
  simp only [unnormUpdate, probNR]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ (Finset.sum_mul _ _ (b S)).symm

lemma unnormUpdate_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) (S' : OpState) : 0 ≤ unnormUpdate P b S' :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (hP.nonneg _ _) (hb S)

lemma unnormUpdate_le_probNR {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) (S' : OpState) :
    unnormUpdate P b S' ≤ probNR P b := by
  rw [← sum_unnormUpdate P b]
  exact Finset.single_le_sum (fun S _ ↦ unnormUpdate_nonneg hP hb S) (Finset.mem_univ S')

/-- Bayesian posterior operational belief after observing no reported issues (`nr`). -/
noncomputable def beliefUpdate (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ)
    (S' : OpState) : ℝ := unnormUpdate P b S' / probNR P b

lemma beliefUpdate_def (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    beliefUpdate P b = fun S' ↦ unnormUpdate P b S' / probNR P b := rfl
lemma beliefUpdate_apply (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ)
    (S' : OpState) : beliefUpdate P b S' = unnormUpdate P b S' / probNR P b := rfl

/-- Posterior belief formula for state `N` after observing `nr`. -/
lemma beliefUpdate_N {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (b : OpState → ℝ) : beliefUpdate P b .N = P .N .N * b .N / probNR P b := by
  rw [beliefUpdate_apply, unnormUpdate_N hP]

/-- Posterior belief formula for state `V` after observing `nr`. -/
lemma beliefUpdate_V {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (b : OpState → ℝ) : beliefUpdate P b .V = (P .N .V * b .N + P .V .V * b .V) / probNR P b := by
  rw [beliefUpdate_apply, unnormUpdate_V hP]

/-- Posterior belief formula for state `O` after observing `nr`. -/
lemma beliefUpdate_O (P : Matrix FacilityState FacilityState ℝ) (b : OpState → ℝ) :
    beliefUpdate P b .O = (P .N .O * b .N + P .V .O * b .V + P .O .O * b .O) / probNR P b := by
  rw [beliefUpdate_apply, unnormUpdate_O]

lemma beliefUpdate_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) (S' : OpState) : 0 ≤ beliefUpdate P b S' :=
  div_nonneg (unnormUpdate_nonneg hP hb S') (probNR_nonneg hP hb)

/-- Unconditional clearing of the normalization denominator: for any nonnegative operational belief
`b` and degradation matrix `P`, `probNR P b * beliefUpdate P b S' = unnormUpdate P b S'` even when
`probNR P b = 0`. -/
@[grind =]
lemma probNR_mul_beliefUpdate_eq {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) (S' : OpState) :
    probNR P b * beliefUpdate P b S' = unnormUpdate P b S' := by
  rcases eq_or_ne (probNR P b) 0 with h0 | hne
  · have hun : unnormUpdate P b S' = 0 := by
      linarith [unnormUpdate_le_probNR hP hb S', unnormUpdate_nonneg hP hb S']
    simp [beliefUpdate_apply, h0, hun]
  · rw [beliefUpdate_apply]
    exact mul_div_cancel₀ (unnormUpdate P b S') hne

lemma isProbDist_beliefUpdate_of_nonneg {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hpos : 0 < probNR P b) : ProbabilityTheory.IsProbDist (beliefUpdate P b) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨beliefUpdate_nonneg hP hb, ?_⟩
  simp only [beliefUpdate_apply, ← Finset.sum_div, sum_unnormUpdate]
  exact div_self (ne_of_gt hpos)

/-- Whenever `probNR P b > 0`, Bayesian filtering preserves `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_beliefUpdate {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b)
    (hpos : 0 < probNR P b) : ProbabilityTheory.IsProbDist (beliefUpdate P b) :=
  isProbDist_beliefUpdate_of_nonneg hP hb.nonneg hpos

/-- `1`-indexed operational belief trajectory $b^t$ under repeated `nr` observations starting from
initial belief $b^1$ at $t = 1$ (with $b^0 = b^1$). -/
noncomputable def beliefAt (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    (t : ℕ) : OpState → ℝ :=
  (beliefUpdate P)^[t - 1] b₁

lemma beliefAt_def (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (t : ℕ) :
    beliefAt P b₁ t = (beliefUpdate P)^[t - 1] b₁ := rfl

@[simp, grind =] lemma beliefAt_zero (P : Matrix FacilityState FacilityState ℝ)
    (b₁ : OpState → ℝ) : beliefAt P b₁ 0 = b₁ := rfl
@[simp, grind =] lemma beliefAt_one (P : Matrix FacilityState FacilityState ℝ)
    (b₁ : OpState → ℝ) : beliefAt P b₁ 1 = b₁ := rfl

@[simp, grind =]
lemma beliefAt_succ (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) {t : ℕ}
    (ht : 1 ≤ t) : beliefAt P b₁ (t + 1) = beliefUpdate P (beliefAt P b₁ t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  change (beliefUpdate P)^[n + 1] b₁ = beliefUpdate P ((beliefUpdate P)^[n] b₁)
  exact Function.iterate_succ_apply' (beliefUpdate P) n b₁

lemma beliefAt_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S) (t : ℕ) (S : OpState) :
    0 ≤ beliefAt P b₁ t S := by
  suffices h : ∀ k S, 0 ≤ ((beliefUpdate P)^[k] b₁) S from h (t - 1) S
  intro k; induction k with
  | zero => exact hb₁
  | succ k ih => intro S'; rw [Function.iterate_succ_apply']; exact beliefUpdate_nonneg hP ih S'

/-- `1`-indexed period-$t$ observation probability $P[(dr)]^t = \mathrm{probDR}(P, b^{t-1})$. -/
noncomputable def obsProbDR (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    (t : ℕ) : ℝ := probDR P (beliefAt P b₁ (t - 1))

/-- `1`-indexed period-$t$ observation probability $P[(cr)]^t = \mathrm{probCR}(P, b^{t-1})$. -/
noncomputable def obsProbCR (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    (t : ℕ) : ℝ := probCR P (beliefAt P b₁ (t - 1))

/-- `1`-indexed period-$t$ observation probability $P[(nr)]^t = \mathrm{probNR}(P, b^{t-1})$. -/
noncomputable def obsProbNR (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ)
    (t : ℕ) : ℝ := probNR P (beliefAt P b₁ (t - 1))

lemma obsProbDR_def (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (t : ℕ) :
    obsProbDR P b₁ t = probDR P (beliefAt P b₁ (t - 1)) := rfl
lemma obsProbCR_def (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (t : ℕ) :
    obsProbCR P b₁ t = probCR P (beliefAt P b₁ (t - 1)) := rfl
lemma obsProbNR_def (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ) (t : ℕ) :
    obsProbNR P b₁ t = probNR P (beliefAt P b₁ (t - 1)) := rfl

@[simp, grind =] lemma obsProbDR_succ (P : Matrix FacilityState FacilityState ℝ)
    (b₁ : OpState → ℝ) (t : ℕ) : obsProbDR P b₁ (t + 1) = probDR P (beliefAt P b₁ t) := rfl
@[simp, grind =] lemma obsProbCR_succ (P : Matrix FacilityState FacilityState ℝ)
    (b₁ : OpState → ℝ) (t : ℕ) : obsProbCR P b₁ (t + 1) = probCR P (beliefAt P b₁ t) := rfl
@[simp, grind =] lemma obsProbNR_succ (P : Matrix FacilityState FacilityState ℝ)
    (b₁ : OpState → ℝ) (t : ℕ) : obsProbNR P b₁ (t + 1) = probNR P (beliefAt P b₁ t) := rfl

lemma obsProbDR_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S) (t : ℕ) : 0 ≤ obsProbDR P b₁ t :=
  probDR_nonneg hP (beliefAt_nonneg hP hb₁ (t - 1))

lemma obsProbCR_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S) (t : ℕ) : 0 ≤ obsProbCR P b₁ t :=
  probCR_nonneg hP (beliefAt_nonneg hP hb₁ (t - 1))

lemma obsProbNR_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S) (t : ℕ) : 0 ≤ obsProbNR P b₁ t :=
  probNR_nonneg hP (beliefAt_nonneg hP hb₁ (t - 1))

lemma obsProbNR_mul_beliefAt_succ_eq {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b₁ : OpState → ℝ} (hb₁ : ∀ S, 0 ≤ b₁ S) {t : ℕ} (ht : 1 ≤ t)
    (S' : OpState) :
    obsProbNR P b₁ (t + 1) * beliefAt P b₁ (t + 1) S' =
      unnormUpdate P (beliefAt P b₁ t) S' := by
  rw [obsProbNR_succ, beliefAt_succ P b₁ ht]
  exact probNR_mul_beliefUpdate_eq hP (beliefAt_nonneg hP hb₁ t) S'

/-- Positive no-issue observation probabilities up to period `t` propagate
`ProbabilityTheory.IsProbDist` from $b^1$ to $b^t$. -/
lemma isProbDist_beliefAt {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    {b₁ : OpState → ℝ} (hb₁ : ProbabilityTheory.IsProbDist b₁) {t : ℕ}
    (hpos : ∀ s, 1 ≤ s → s < t → 0 < obsProbNR P b₁ (s + 1)) :
    ProbabilityTheory.IsProbDist (beliefAt P b₁ t) := by
  induction t with
  | zero => simpa using hb₁
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hb₁
    · rw [beliefAt_succ P b₁ hn]
      exact isProbDist_beliefUpdate hP (ih fun s hs₁ hs₂ ↦ hpos s hs₁ (Nat.lt_succ_of_lt hs₂))
        (hpos n hn (Nat.lt_succ_self n))

lemma obsProbDR_add_obsProbCR_add_obsProbNR_succ_eq_one {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b₁ : OpState → ℝ} {t : ℕ}
    (hb : ProbabilityTheory.IsProbDist (beliefAt P b₁ t)) :
    obsProbDR P b₁ (t + 1) + obsProbCR P b₁ (t + 1) + obsProbNR P b₁ (t + 1) = 1 :=
  probDR_add_probCR_add_probNR_eq_one hP hb

/-! ### Conditional plans, terminal rewards, and recursive value functions -/

/-- A conditional plan $\sigma^t_j$ starting at period `t` under horizon `T`, parameterized by the
number `waitSteps = j` of operating periods to wait before inspecting (`0 ≤ j ≤ T - t`). -/
@[ext]
structure ConditionalPlan (T t : ℕ) where
  /-- Number of operating periods $j$ to wait before inspecting. -/
  waitSteps : ℕ
  /-- Horizon admissibility bound $j \le T - t$. -/
  waitSteps_le : waitSteps ≤ T - t := by omega
  deriving DecidableEq, Repr

/-- Canonical equivalence between admissible conditional plans at `(T, t)` and `Fin (T - t + 1)`. -/
def ConditionalPlan.equivFin (T t : ℕ) : ConditionalPlan T t ≃ Fin (T - t + 1) where
  toFun σ := ⟨σ.waitSteps, by exact Nat.lt_succ_of_le σ.waitSteps_le⟩
  invFun k := ⟨k.val, by exact Nat.le_of_lt_succ k.isLt⟩
  left_inv σ := by ext; rfl
  right_inv k := by ext; rfl

instance instFintypeConditionalPlan (T t : ℕ) : Fintype (ConditionalPlan T t) :=
  Fintype.ofEquiv (Fin (T - t + 1)) (ConditionalPlan.equivFin T t).symm

@[simp, grind =]
lemma card_conditionalPlan (T t : ℕ) : Fintype.card (ConditionalPlan T t) = T - t + 1 := by
  rw [Fintype.card_congr (ConditionalPlan.equivFin T t), Fintype.card_fin]

/-- Immediate-inspection conditional plan $\sigma^t_0 = (i)$. -/
def immediatePlan (T t : ℕ) : ConditionalPlan T t where
  waitSteps := 0
  waitSteps_le := by omega

/-- End-of-horizon conditional plan $\sigma^t_{T-t}$ waiting until period $T$ to inspect. -/
def horizonPlan (T t : ℕ) : ConditionalPlan T t where
  waitSteps := T - t
  waitSteps_le := by omega

@[simp, grind =] lemma immediatePlan_waitSteps (T t : ℕ) : (immediatePlan T t).waitSteps = 0 := rfl
@[simp, grind =] lemma horizonPlan_waitSteps (T t : ℕ) : (horizonPlan T t).waitSteps = T - t := rfl

/-- Action schedule `(ni, ..., ni, i)` waiting `j` operating steps before inspecting. -/
def finPlanActions (j s : ℕ) : FacilityAction :=
  if s < j then .noInspect else .inspect

lemma finPlanActions_def (j s : ℕ) :
    finPlanActions j s = if s < j then .noInspect else .inspect := rfl

lemma finPlanActions_of_lt {j s : ℕ} (h : s < j) : finPlanActions j s = .noInspect := by
  simp [finPlanActions, h]

lemma finPlanActions_of_le {j s : ℕ} (h : j ≤ s) : finPlanActions j s = .inspect := by
  simp [finPlanActions, Nat.not_lt.mpr h]

@[simp, grind =] lemma finPlanActions_zero (s : ℕ) : finPlanActions 0 s = .inspect := rfl
@[simp, grind =] lemma finPlanActions_self (j : ℕ) : finPlanActions j j = .inspect := by
  simp [finPlanActions]

/-- Immediate/terminal state reward: $1$ in operational states `N`, `V`, `O`, $-d$ in manufacturing
failure `D`, $-c$ in non-mandatory maintenance closure `C`, and $0$ once inspected (`I`). -/
noncomputable def terminalStateValue (d c : ℝ) : FacilityState → ℝ
  | .N => 1 | .V => 1 | .O => 1 | .D => -d | .C => -c | .I => 0

lemma terminalStateValue_def (d c : ℝ) (S : FacilityState) :
    terminalStateValue d c S =
      match S with
      | .N => 1 | .V => 1 | .O => 1 | .D => -d | .C => -c | .I => 0 := rfl

@[simp, grind =] lemma terminalStateValue_N (d c : ℝ) : terminalStateValue d c .N = 1 := rfl
@[simp, grind =] lemma terminalStateValue_V (d c : ℝ) : terminalStateValue d c .V = 1 := rfl
@[simp, grind =] lemma terminalStateValue_O (d c : ℝ) : terminalStateValue d c .O = 1 := rfl
@[simp, grind =] lemma terminalStateValue_D (d c : ℝ) : terminalStateValue d c .D = -d := rfl
@[simp, grind =] lemma terminalStateValue_C (d c : ℝ) : terminalStateValue d c .C = -c := rfl
@[simp, grind =] lemma terminalStateValue_I (d c : ℝ) : terminalStateValue d c .I = 0 := rfl

@[simp, grind =]
lemma terminalStateValue_toFacilityState (d c : ℝ) (S : OpState) :
    terminalStateValue d c S.toFacilityState = 1 := by cases S <;> rfl

/-- Expected immediate reward on a 6-state belief vector `B : FacilityState → ℝ`. -/
noncomputable def expectedImmediateValue (d c : ℝ) (B : FacilityState → ℝ) : ℝ :=
  ∑ S : FacilityState, terminalStateValue d c S * B S

lemma expectedImmediateValue_def (d c : ℝ) (B : FacilityState → ℝ) :
    expectedImmediateValue d c B = ∑ S : FacilityState, terminalStateValue d c S * B S := rfl

@[simp, grind =] lemma expectedImmediateValue_inspectedBelief (d c : ℝ) :
    expectedImmediateValue d c inspectedBelief = 0 := by
  simp [expectedImmediateValue, sum_facilityState, inspectedBelief_of_ne]

@[simp, grind =] lemma expectedImmediateValue_failureBelief (d c : ℝ) :
    expectedImmediateValue d c failureBelief = -d := by
  simp [expectedImmediateValue, sum_facilityState, failureBelief_of_ne]

@[simp, grind =] lemma expectedImmediateValue_closureBelief (d c : ℝ) :
    expectedImmediateValue d c closureBelief = -c := by
  simp [expectedImmediateValue, sum_facilityState, closureBelief_of_ne]

@[grind =] lemma expectedImmediateValue_liftOpBelief (d c : ℝ) {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) :
    expectedImmediateValue d c (liftOpBelief b) = 1 := by
  have hsum := hb.sum_eq_one; rw [sum_opState] at hsum
  simp [expectedImmediateValue, sum_facilityState, hsum]

/-- Expected next-period continuation value $k_S = 1 - (d + 1) p_{SD} - (c + 1) p_{SC}$ when waiting
one period from operational state $S \in \{N, V, O\}$ before inspecting. -/
noncomputable def stepReward (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (S : OpState) : ℝ :=
  1 - (d + 1) * P S.toFacilityState .D - (c + 1) * P S.toFacilityState .C

lemma stepReward_def (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (S : OpState) :
    stepReward P d c S =
      1 - (d + 1) * P S.toFacilityState .D - (c + 1) * P S.toFacilityState .C := rfl

lemma stepReward_N (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) :
    stepReward P d c .N = 1 - (d + 1) * P .N .D - (c + 1) * P .N .C := rfl
lemma stepReward_V (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) :
    stepReward P d c .V = 1 - (d + 1) * P .V .D - (c + 1) * P .V .C := rfl
lemma stepReward_O (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) :
    stepReward P d c .O = 1 - (d + 1) * P .O .D - (c + 1) * P .O .C := rfl

/-- Penalty perturbation formula $\bar{k}_S = k_S - p_{SD} \delta - p_{SC} \gamma$. -/
lemma stepReward_add (P : Matrix FacilityState FacilityState ℝ) (d δ c γ : ℝ) (S : OpState) :
    stepReward P (d + δ) (c + γ) S =
      stepReward P d c S - P S.toFacilityState .D * δ - P S.toFacilityState .C * γ := by
  simp only [stepReward]; ring

/-- Recursive value function $V(b, \sigma_j)$ accumulating expected rewards when waiting $j$
operating periods from operational belief $b$ before inspecting. -/
noncomputable def baseValueRec (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      1 - probDR P b * d - probCR P b * c + probNR P b * baseValueRec P d c (beliefUpdate P b) j

lemma baseValueRec_def (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (b : OpState → ℝ)
    (j : ℕ) :
    baseValueRec P d c b j =
      match j with
      | 0 => 1
      | k + 1 =>
          1 - probDR P b * d - probCR P b * c +
            probNR P b * baseValueRec P d c (beliefUpdate P b) k := by cases j <;> rfl

@[simp, grind =] lemma baseValueRec_zero (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) : baseValueRec P d c b 0 = 1 := rfl

@[simp, grind =] lemma baseValueRec_succ (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) (j : ℕ) :
    baseValueRec P d c b (j + 1) =
      1 - probDR P b * d - probCR P b * c +
        probNR P b * baseValueRec P d c (beliefUpdate P b) j := rfl

/-- One-step value formula $V(b, (ni, i)) = 1 + \sum_{S \in \{N, V, O\}} k_S b_S$ for any
degradation matrix `P`. -/
lemma baseValueRec_one {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (d c : ℝ) (b : OpState → ℝ) :
    baseValueRec P d c b 1 = 1 + ∑ S : OpState, stepReward P d c S * b S := by
  have hN : P .N .O + P .N .V + P .N .N = 1 - P .N .D - P .N .C := by linarith [hP.row_N_eq]
  have hV : P .V .O + P .V .V = 1 - P .V .D - P .V .C := by linarith [hP.row_V_eq]
  rw [baseValueRec_succ, baseValueRec_zero, mul_one, probDR_eq, probCR_eq, probNR_eq hP,
    hN, hV, hP.row_O_eq, sum_opState, stepReward_N, stepReward_V, stepReward_O]
  ring

/-- Finite-horizon value function $V^t(b, \sigma^t_j)$ at horizon `T` and decision period `t`:
returns $1$ on immediate inspection ($j = 0$) or when $j > T - t$, and otherwise applies the
period-$t$ Bellman step into period $t + 1$. -/
noncomputable def horizonBaseValue (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (T t : ℕ) (b : OpState → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      if j < T - t then
        1 - probDR P b * d - probCR P b * c +
          probNR P b * horizonBaseValue P d c T (t + 1) (beliefUpdate P b) j
      else 1

lemma horizonBaseValue_def (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (T t : ℕ)
    (b : OpState → ℝ) {j : ℕ} (hj : j ≤ T - t) :
    horizonBaseValue P d c T t b j = baseValueRec P d c b j := by
  induction j generalizing t b with
  | zero => rfl
  | succ j ih =>
    have hlt : j < T - t := by omega
    have hj' : j ≤ T - (t + 1) := by omega
    simp [horizonBaseValue, hlt, ih (t + 1) (beliefUpdate P b) hj']

@[simp, grind =] lemma horizonBaseValue_zero (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (T t : ℕ) (b : OpState → ℝ) : horizonBaseValue P d c T t b 0 = 1 := rfl

lemma horizonBaseValue_succ (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) {T t : ℕ}
    (b : OpState → ℝ) {j : ℕ} (hj : j < T - t) :
    horizonBaseValue P d c T t b (j + 1) =
      1 - probDR P b * d - probCR P b * c +
        probNR P b * horizonBaseValue P d c T (t + 1) (beliefUpdate P b) j := by
  simp [horizonBaseValue, hj]

lemma horizonBaseValue_one {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P)
    (d c : ℝ) {T t : ℕ} (ht : t < T) (b : OpState → ℝ) :
    horizonBaseValue P d c T t b 1 = 1 + ∑ S : OpState, stepReward P d c S * b S := by
  rw [horizonBaseValue_def P d c T t b (by omega)]
  exact baseValueRec_one hP d c b

/-- Dynamic programming step for `horizonBaseValue` along `beliefAt` at wait length `j + 1`. -/
lemma horizonBaseValue_succ_beliefAt (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) {T t : ℕ} (ht : 1 ≤ t) {j : ℕ} (hj : j < T - t) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) (j + 1) =
      1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          horizonBaseValue P d c T (t + 1) (beliefAt P b₁ (t + 1)) j := by
  rw [horizonBaseValue_succ P d c _ hj, beliefAt_succ P b₁ ht,
    obsProbDR_succ, obsProbCR_succ, obsProbNR_succ]

lemma horizonBaseValue_one_beliefAt (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < T) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) 1 =
      1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c + obsProbNR P b₁ (t + 1) := by
  simpa using horizonBaseValue_succ_beliefAt P d c b₁ ht₁ (j := 0) (by omega)

/-- Recursive dynamic programming equation for the end-of-horizon plan $\sigma^t_{T-t}$ when
$1 \le t < T$. -/
lemma horizonBaseValue_sub_eq (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b₁ : OpState → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < T) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) (T - t) =
      1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          horizonBaseValue P d c T (t + 1) (beliefAt P b₁ (t + 1)) (T - (t + 1)) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [hsub]
  exact horizonBaseValue_succ_beliefAt P d c b₁ ht₁ (by omega)

/-- Time-shift invariance $V^t(b, \sigma^t_j) = V^{T-j}(b, \sigma^{T-j}_{T-(T-j)})$ for
$j \le T - t$. -/
lemma horizonBaseValue_time_shift (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    {T t : ℕ} (b : OpState → ℝ) {j : ℕ} (hj : j ≤ T - t) :
    horizonBaseValue P d c T t b j = horizonBaseValue P d c T (T - j) b (T - (T - j)) := by
  have hjT : j ≤ T := by omega
  have hsub : T - (T - j) = j := Nat.sub_sub_self hjT
  rw [horizonBaseValue_def P d c T t b hj, hsub, horizonBaseValue_def P d c T (T - j) b (by omega)]

/-! ### Monotone operational paths $\Theta^m_{SS'}$, path factor $f_\theta$, and closed form -/

/-- Set $\Theta^m_{SS'}$ of monotone operational state paths of length $m$ ($m - 1$ transitions)
from $S$ to $S'$, defined as empty for $m = 0$. -/
def opPaths : (m : ℕ) → OpState → OpState → Finset (Fin m → OpState)
  | 0, _, _ => ∅
  | n + 1, S, S' =>
      Finset.univ.filter fun θ : Fin (n + 1) → OpState ↦
        θ 0 = S ∧ θ (Fin.last n) = S' ∧ Monotone θ

lemma opPaths_def (m : ℕ) (S S' : OpState) :
    opPaths m S S' =
      match m with
      | 0 => ∅
      | n + 1 =>
          Finset.univ.filter fun θ : Fin (n + 1) → OpState ↦
            θ 0 = S ∧ θ (Fin.last n) = S' ∧ Monotone θ := by cases m <;> rfl

@[simp, grind =] lemma opPaths_zero (S S' : OpState) : opPaths 0 S S' = ∅ := rfl

@[simp, grind =]
lemma mem_opPaths_succ_iff {n : ℕ} {S S' : OpState} {θ : Fin (n + 1) → OpState} :
    θ ∈ opPaths (n + 1) S S' ↔ θ 0 = S ∧ θ (Fin.last n) = S' ∧ Monotone θ := by simp [opPaths]

lemma opPaths_eq_empty_of_lt (m : ℕ) {S S' : OpState} (hlt : S' < S) :
    opPaths m S S' = ∅ := by
  cases m with
  | zero => rfl
  | succ n =>
    rw [Finset.eq_empty_iff_forall_notMem]
    intro θ hθ; rw [mem_opPaths_succ_iff] at hθ
    rcases hθ with ⟨h0, hlast, hmono⟩
    exact not_lt_of_ge (h0 ▸ hlast ▸ hmono (Fin.zero_le (Fin.last n))) hlt

@[simp, grind =]
lemma opPaths_succ_self (n : ℕ) (S : OpState) :
    opPaths (n + 1) S S = {fun _ ↦ S} := by
  ext θ; rw [mem_opPaths_succ_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h0, hlast, hmono⟩ ↦ funext fun k ↦
    le_antisymm (hlast ▸ hmono (Fin.le_last k)) (h0 ▸ hmono (Fin.zero_le k)), ?_⟩
  rintro rfl; exact ⟨rfl, rfl, monotone_const⟩

lemma opPaths_one_of_ne {S S' : OpState} (hne : S ≠ S') : opPaths 1 S S' = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro θ hθ; rw [mem_opPaths_succ_iff] at hθ; exact hne (hθ.1.symm.trans hθ.2.1)

/-- Set $\Theta^m = \bigcup_{S, S' \in \{N, V, O\}} \Theta^m_{SS'}$ of all monotone operational
paths of length $m$. -/
def allOpPaths (m : ℕ) : Finset (Fin m → OpState) :=
  Finset.univ.biUnion fun S : OpState ↦ Finset.univ.biUnion fun S' : OpState ↦ opPaths m S S'

lemma allOpPaths_def (m : ℕ) :
    allOpPaths m =
      Finset.univ.biUnion fun S : OpState ↦
        Finset.univ.biUnion fun S' : OpState ↦ opPaths m S S' := rfl

@[simp, grind =] lemma allOpPaths_zero : allOpPaths 0 = ∅ := by ext θ; simp [allOpPaths]

@[simp, grind =]
lemma mem_allOpPaths_succ_iff {n : ℕ} {θ : Fin (n + 1) → OpState} :
    θ ∈ allOpPaths (n + 1) ↔ Monotone θ := by simp [allOpPaths]

/-- There are exactly $6$ operational paths of length $2$:
$(N,N), (N,V), (N,O), (V,V), (V,O), (O,O)$. -/
theorem card_allOpPaths_two : (allOpPaths 2).card = 6 := by decide

/-- There are exactly $10$ operational paths of length $3$. -/
theorem card_allOpPaths_three : (allOpPaths 3).card = 10 := by decide

/-- First-step decomposition of sums over $\Theta^{n+2}_{SS'}$ along the second vertex
$S_1 = \theta_1 \in \mathrm{Ici}(S)$ and tail path $\bar{\theta} \in \Theta^{n+1}_{S_1 S'}$. -/
lemma sum_opPaths_succ {β : Type*} [AddCommMonoid β] (n : ℕ) (S S' : OpState)
    (F : (Fin (n + 2) → OpState) → β) :
    ∑ θ ∈ opPaths (n + 2) S S', F θ =
      ∑ S₁ ∈ Finset.Ici S, ∑ tail ∈ opPaths (n + 1) S₁ S', F (Fin.cons S tail) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij
    (fun (p : Σ S₁ : OpState, Fin (n + 1) → OpState) _ ↦
      Fin.cons (α := fun _ ↦ OpState) S p.2) ?hi ?hinj ?hsurj ?hval).symm
  · rintro ⟨S₁, tail⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ici, mem_opPaths_succ_iff] at hp ⊢
    rcases hp with ⟨hSS₁, ht0, htlast, htmono⟩
    refine ⟨rfl, ?_, ?_⟩
    · have hlast : Fin.cons (α := fun _ ↦ OpState) S tail (Fin.last n).succ = S' := by
        simpa using htlast
      exact hlast
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; exact le_rfl
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact hSS₁.trans (ht0 ▸ htmono (Fin.zero_le j'))
      · intro h; exact absurd h (not_le_of_gt (Fin.succ_pos i'))
      · intro h
        simp only [Fin.cons_succ]
        exact htmono (Fin.succ_le_succ_iff.mp h)
  · rintro ⟨S₁, tail₁⟩ hp₁ ⟨S₂, tail₂⟩ hp₂ hcons
    simp only [Finset.mem_sigma, mem_opPaths_succ_iff] at hp₁ hp₂
    have htail : tail₁ = tail₂ := funext fun k ↦ by simpa using congr_fun hcons k.succ
    subst htail
    have hS : S₁ = S₂ := hp₁.2.1.symm.trans hp₂.2.1
    subst hS; rfl
  · intro θ hθ
    rw [mem_opPaths_succ_iff] at hθ
    rcases hθ with ⟨h0, hlast, hmono⟩
    refine ⟨⟨θ ((0 : Fin (n + 1)).succ), Fin.tail θ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Ici, mem_opPaths_succ_iff]
      refine ⟨h0 ▸ hmono (Fin.zero_le _), rfl, by simpa [Fin.tail] using hlast, fun i j hij ↦ ?_⟩
      exact hmono (Fin.succ_le_succ_iff.mpr hij)
    · ext k; refine Fin.cases ?_ (fun _ ↦ rfl) k; simpa using h0.symm
  · rintro ⟨_, _⟩ _; rfl

/-- Recursive path weight $f_\theta$ associated with an operational state path $\theta$. -/
noncomputable def pathFactor (P : Matrix FacilityState FacilityState ℝ) :
    {m : ℕ} → (Fin m → OpState) → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | 2, θ =>
      if θ 0 = θ 1 then P (θ 0).toFacilityState (θ 0).toFacilityState + 1
      else P (θ 0).toFacilityState (θ 1).toFacilityState
  | n + 3, θ =>
      let tail : Fin (n + 2) → OpState := fun k ↦ θ k.succ
      if θ 0 = θ 1 ∧ θ 1 = θ (Fin.last (n + 2)) then
        P (θ 0).toFacilityState (θ 1).toFacilityState * pathFactor P tail + 1
      else
        P (θ 0).toFacilityState (θ 1).toFacilityState * pathFactor P tail

@[simp, grind =] lemma pathFactor_zero (P : Matrix FacilityState FacilityState ℝ)
    (θ : Fin 0 → OpState) : pathFactor P θ = 0 := rfl
@[simp, grind =] lemma pathFactor_one (P : Matrix FacilityState FacilityState ℝ)
    (θ : Fin 1 → OpState) : pathFactor P θ = 1 := rfl

lemma pathFactor_two (P : Matrix FacilityState FacilityState ℝ) (θ : Fin 2 → OpState) :
    pathFactor P θ =
      if θ 0 = θ 1 then P (θ 0).toFacilityState (θ 0).toFacilityState + 1
      else P (θ 0).toFacilityState (θ 1).toFacilityState := rfl

lemma pathFactor_add_three (P : Matrix FacilityState FacilityState ℝ) (n : ℕ)
    (θ : Fin (n + 3) → OpState) :
    pathFactor P θ =
      let tail : Fin (n + 2) → OpState := fun k ↦ θ k.succ
      if θ 0 = θ 1 ∧ θ 1 = θ (Fin.last (n + 2)) then
        P (θ 0).toFacilityState (θ 1).toFacilityState * pathFactor P tail + 1
      else
        P (θ 0).toFacilityState (θ 1).toFacilityState * pathFactor P tail := rfl

private lemma fin_succ_zero_eq_one (n : ℕ) :
    ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 1 := by
  ext; change 1 = 1 % (n + 2); exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Unified recurrence for `pathFactor` on paths of length $n + 2$ ($n \ge 0$). -/
lemma pathFactor_succ_succ (P : Matrix FacilityState FacilityState ℝ) (n : ℕ)
    (θ : Fin (n + 2) → OpState) :
    pathFactor P θ =
      let tail : Fin (n + 1) → OpState := fun k ↦ θ k.succ
      if θ 0 = θ 1 ∧ θ 1 = θ (Fin.last (n + 1)) then
        P (θ 0).toFacilityState (θ 1).toFacilityState * pathFactor P tail + 1
      else
        P (θ 0).toFacilityState (θ 1).toFacilityState * pathFactor P tail := by
  cases n with
  | zero =>
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [pathFactor_two]
    simp only [hlast, and_true, pathFactor_one, mul_one]
    split_ifs with h
    · rw [h]
    · rfl
  | succ m => rfl

lemma pathFactor_nonneg {P : Matrix FacilityState FacilityState ℝ} (hP : IsDegradationMatrix P) :
    ∀ {m : ℕ} (θ : Fin m → OpState), 0 ≤ pathFactor P θ
  | 0, _ => le_rfl
  | 1, _ => zero_le_one
  | 2, θ => by
      rw [pathFactor_two]; split_ifs
      · linarith [hP.nonneg (θ 0).toFacilityState (θ 0).toFacilityState]
      · exact hP.nonneg _ _
  | n + 3, θ => by
      rw [pathFactor_add_three]
      have ih := pathFactor_nonneg hP (fun k : Fin (n + 2) ↦ θ k.succ)
      have hmul := mul_nonneg (hP.nonneg (θ 0).toFacilityState (θ 1).toFacilityState) ih
      dsimp only; split_ifs <;> linarith

/-- Path-sum recurrence for distinct operational endpoints $S \neq S'$ and $m \ge 1$. -/
lemma sum_pathFactor_succ_of_ne (P : Matrix FacilityState FacilityState ℝ) {m : ℕ} (hm : 1 ≤ m)
    {S S' : OpState} (hne : S ≠ S') :
    ∑ θ ∈ opPaths (m + 1) S S', pathFactor P θ =
      ∑ S₁ ∈ Finset.Ici S,
        P S.toFacilityState S₁.toFacilityState * ∑ tail ∈ opPaths m S₁ S', pathFactor P tail := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [sum_opPaths_succ]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tail htail ↦ ?_
  rw [mem_opPaths_succ_iff] at htail
  rcases htail with ⟨ht0, htlast, _⟩
  rw [pathFactor_succ_succ]
  have h1 : Fin.cons (α := fun _ ↦ OpState) S tail 1 = S₁ := by
    rw [← fin_succ_zero_eq_one n, Fin.cons_succ, ht0]
  have hlast : Fin.cons (α := fun _ ↦ OpState) S tail (Fin.last (n + 1)) = S' := by
    change Fin.cons (α := fun _ ↦ OpState) S tail (Fin.last n).succ = S'
    simpa using htlast
  have hnot : ¬ (S = S₁ ∧ S₁ = S') := fun ⟨h1', h2'⟩ ↦ hne (h1'.trans h2')
  simp [h1, hlast, hnot]

/-- Diagonal path-sum recurrence for $S = S'$ and $m \ge 1$. -/
lemma sum_pathFactor_succ_self (P : Matrix FacilityState FacilityState ℝ) {m : ℕ} (hm : 1 ≤ m)
    (S : OpState) :
    ∑ θ ∈ opPaths (m + 1) S S, pathFactor P θ =
      P S.toFacilityState S.toFacilityState * (∑ tail ∈ opPaths m S S, pathFactor P tail) + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [opPaths_succ_self, Finset.sum_singleton]
  rw [pathFactor_succ_succ]; simp

/-- Path-aggregated reward coefficient
$k^m_{SS'} = k_{S'} \sum_{\theta \in \Theta^m_{SS'}} f_\theta$. -/
noncomputable def pathRewardCoeff (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (m : ℕ)
    (S S' : OpState) : ℝ := stepReward P d c S' * ∑ θ ∈ opPaths m S S', pathFactor P θ

lemma pathRewardCoeff_def (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (m : ℕ)
    (S S' : OpState) :
    pathRewardCoeff P d c m S S' = stepReward P d c S' * ∑ θ ∈ opPaths m S S', pathFactor P θ :=
  rfl

@[simp, grind =] lemma pathRewardCoeff_zero (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (S S' : OpState) : pathRewardCoeff P d c 0 S S' = 0 := by simp [pathRewardCoeff]
@[simp, grind =] lemma pathRewardCoeff_one_self (P : Matrix FacilityState FacilityState ℝ)
    (d c : ℝ) (S : OpState) : pathRewardCoeff P d c 1 S S = stepReward P d c S := by
  simp [pathRewardCoeff]

lemma pathRewardCoeff_one_of_ne (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    {S S' : OpState} (hne : S ≠ S') : pathRewardCoeff P d c 1 S S' = 0 := by
  simp [pathRewardCoeff, opPaths_one_of_ne hne]

lemma pathRewardCoeff_eq_zero_of_lt (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (m : ℕ)
    {S S' : OpState} (hlt : S' < S) : pathRewardCoeff P d c m S S' = 0 := by
  simp [pathRewardCoeff, opPaths_eq_empty_of_lt m hlt]

/-- Off-diagonal recurrence $k^{m+1}_{SS'} = \sum_{S_1 \in \mathrm{Ici}(S)} p_{SS_1} k^m_{S_1 S'}$
for $S \neq S'$ and $m \ge 1$. -/
lemma pathRewardCoeff_succ_of_ne (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) {m : ℕ}
    (hm : 1 ≤ m) {S S' : OpState} (hne : S ≠ S') :
    pathRewardCoeff P d c (m + 1) S S' =
      ∑ S₁ ∈ Finset.Ici S,
        P S.toFacilityState S₁.toFacilityState * pathRewardCoeff P d c m S₁ S' := by
  rw [pathRewardCoeff_def, sum_pathFactor_succ_of_ne P hm hne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_; rw [pathRewardCoeff_def]; ring

/-- Diagonal recurrence $k^{m+1}_{SS} = k_S + p_{SS} k^m_{SS}$ for $m \ge 1$. -/
lemma pathRewardCoeff_succ_self (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (S : OpState) :
    pathRewardCoeff P d c (m + 1) S S =
      stepReward P d c S + P S.toFacilityState S.toFacilityState * pathRewardCoeff P d c m S S := by
  rw [pathRewardCoeff_def, sum_pathFactor_succ_self P hm S, pathRewardCoeff_def]; ring

/-- Closed-form operational value function
$1 + \sum_{S \in \{N, V, O\}} \sum_{S' \in \mathrm{Ici}(S)} k^m_{SS'} b_S$. -/
noncomputable def baseValueClosed (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) (m : ℕ) : ℝ :=
  1 + ∑ S : OpState, ∑ S' ∈ Finset.Ici S, pathRewardCoeff P d c m S S' * b S

lemma baseValueClosed_def (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (b : OpState → ℝ)
    (m : ℕ) :
    baseValueClosed P d c b m =
      1 + ∑ S : OpState, ∑ S' ∈ Finset.Ici S, pathRewardCoeff P d c m S S' * b S := rfl

@[simp, grind =] lemma baseValueClosed_zero (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (b : OpState → ℝ) : baseValueClosed P d c b 0 = 1 := by simp [baseValueClosed]

lemma baseValueClosed_one (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ) (b : OpState → ℝ) :
    baseValueClosed P d c b 1 = 1 + ∑ S : OpState, stepReward P d c S * b S := by
  simp only [baseValueClosed, sum_opState, opState_Ici_N, opState_Ici_V, opState_Ici_O]
  simp [pathRewardCoeff_one_of_ne, add_assoc]

/-- Specialization of `baseValueClosed` at initial belief $b^1 = (1, 0, 0)$. -/
lemma baseValueClosed_initialOpBelief (P : Matrix FacilityState FacilityState ℝ) (d c : ℝ)
    (m : ℕ) :
    baseValueClosed P d c initialOpBelief m =
      1 + ∑ S' : OpState, pathRewardCoeff P d c m .N S' := by
  simp [baseValueClosed, sum_opState, add_assoc]

/-! ### Equivalence of recursive and closed-form value functions -/

private lemma sum_unnorm_pathRewardCoeff_eq {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {m : ℕ} (hm : 1 ≤ m) (b : OpState → ℝ) :
    (∑ S : OpState, stepReward P d c S * b S) +
        (∑ S₁ : OpState,
          ∑ S' ∈ Finset.Ici S₁, pathRewardCoeff P d c m S₁ S' * unnormUpdate P b S₁) =
      ∑ S : OpState, ∑ S' ∈ Finset.Ici S, pathRewardCoeff P d c (m + 1) S S' * b S := by
  have hNN := pathRewardCoeff_succ_self P d c hm .N
  have hVV := pathRewardCoeff_succ_self P d c hm .V
  have hOO := pathRewardCoeff_succ_self P d c hm .O
  have hNV := pathRewardCoeff_succ_of_ne P d c hm (S := .N) (S' := .V) (by decide)
  have hNO := pathRewardCoeff_succ_of_ne P d c hm (S := .N) (S' := .O) (by decide)
  have hVO := pathRewardCoeff_succ_of_ne P d c hm (S := .V) (S' := .O) (by decide)
  have hOV0 : pathRewardCoeff P d c m .O .V = 0 :=
    pathRewardCoeff_eq_zero_of_lt P d c m (by decide)
  simp only [sum_Ici_N, sum_Ici_V, OpState.toFacilityState_N, OpState.toFacilityState_V,
    OpState.toFacilityState_O, hOV0] at hNV hNO hVO
  simp only [OpState.toFacilityState_N, OpState.toFacilityState_V,
    OpState.toFacilityState_O] at hNN hVV hOO
  simp only [sum_opState, opState_Ici_N, opState_Ici_V, opState_Ici_O,
    unnormUpdate_N hP, unnormUpdate_V hP, unnormUpdate_O]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [hNN, hNV, hNO, hVV, hVO, hOO]; ring

/-- Equivalence of `baseValueRec` and `baseValueClosed` for every wait length $m \in \mathbb{N}$
and every coordinatewise nonnegative operational belief `b`. -/
theorem baseValueRec_eq_baseValueClosed_of_nonneg {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) (m : ℕ) :
    baseValueRec P d c b m = baseValueClosed P d c b m := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rcases m with _ | n
    · rw [baseValueRec_one hP, baseValueClosed_one]
    · rw [baseValueRec_succ, ih (beliefUpdate_nonneg hP hb), baseValueClosed_def]
      have hmul :
          probNR P b *
              (1 + ∑ S₁ : OpState,
                ∑ S' ∈ Finset.Ici S₁,
                  pathRewardCoeff P d c (n + 1) S₁ S' * beliefUpdate P b S₁) =
            probNR P b +
              ∑ S₁ : OpState,
                ∑ S' ∈ Finset.Ici S₁,
                  pathRewardCoeff P d c (n + 1) S₁ S' * unnormUpdate P b S₁ := by
        rw [mul_add, mul_one, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun S₁ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S' _ ↦ ?_
        calc
          probNR P b * (pathRewardCoeff P d c (n + 1) S₁ S' * beliefUpdate P b S₁) =
              pathRewardCoeff P d c (n + 1) S₁ S' * (probNR P b * beliefUpdate P b S₁) := by ring
          _ = pathRewardCoeff P d c (n + 1) S₁ S' * unnormUpdate P b S₁ := by
              rw [probNR_mul_beliefUpdate_eq hP hb S₁]
      have hone := baseValueRec_one hP d c b
      simp only [baseValueRec_succ, baseValueRec_zero, mul_one] at hone
      have hstep := sum_unnorm_pathRewardCoeff_eq hP d c (Nat.succ_le_succ (Nat.zero_le n)) b
      rw [baseValueClosed_def]; linarith

/-- For any degradation matrix $P$, penalties $d, c \in \mathbb{R}$, operational probability
distribution $b$, and wait length $m \in \mathbb{N}$, `baseValueRec` equals `baseValueClosed`. -/
theorem baseValueRec_eq_baseValueClosed {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) (m : ℕ) :
    baseValueRec P d c b m = baseValueClosed P d c b m :=
  baseValueRec_eq_baseValueClosed_of_nonneg hP d c hb.nonneg m

/-- Finite-horizon value equivalence `horizonBaseValue = baseValueClosed` for any admissible
conditional plan $\sigma^t_j$ (`j ≤ T - t`) and operational probability distribution `b`. -/
theorem horizonBaseValue_eq_baseValueClosed {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {T t : ℕ} {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) (σ : ConditionalPlan T t) :
    horizonBaseValue P d c T t b σ.waitSteps = baseValueClosed P d c b σ.waitSteps := by
  rw [horizonBaseValue_def P d c T t b σ.waitSteps_le]
  exact baseValueRec_eq_baseValueClosed hP d c hb σ.waitSteps

/-- Direct equality between the right-hand side of the period-$t$ recursive dynamic programming
equation and the closed-form path expansion `baseValueClosed` for $1 \le t \le T - 2$. -/
theorem eq_rec_eq_nonrec {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) (b₁ : OpState → ℝ) {T t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T - 2)
    (hb : ProbabilityTheory.IsProbDist (beliefAt P b₁ t)) :
    1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          horizonBaseValue P d c T (t + 1) (beliefAt P b₁ (t + 1)) (T - (t + 1)) =
      baseValueClosed P d c (beliefAt P b₁ t) (T - t) := by
  rw [← horizonBaseValue_sub_eq P d c b₁ ht₁ (by omega)]
  exact horizonBaseValue_eq_baseValueClosed hP d c hb (horizonPlan T t)

/-- Equivalence of the recursive finite-horizon value function `horizonBaseValue` and the
closed-form path expansion `baseValueClosed` at $V^t(b^t, \sigma^t_{T-t})$ for
$1 \le t \le T - 2$. -/
theorem theorem_equiv {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) (b₁ : OpState → ℝ) {T t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T - 2)
    (hb : ProbabilityTheory.IsProbDist (beliefAt P b₁ t)) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) (T - t) =
      baseValueClosed P d c (beliefAt P b₁ t) (T - t) := by
  rw [horizonBaseValue_sub_eq P d c b₁ ht₁ (by omega)]
  exact eq_rec_eq_nonrec hP d c b₁ ht₁ ht₂ hb

/-- Unconditional finite-horizon value equivalence from any initial probability distribution $b^1$,
holding for all horizons $T$ and periods $t$ without intermediate positivity assumptions. -/
theorem theorem_equiv_of_initial {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (d c : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ProbabilityTheory.IsProbDist b₁) (T t : ℕ) :
    horizonBaseValue P d c T t (beliefAt P b₁ t) (T - t) =
      baseValueClosed P d c (beliefAt P b₁ t) (T - t) := by
  rw [horizonBaseValue_def P d c T t (beliefAt P b₁ t) le_rfl]
  exact baseValueRec_eq_baseValueClosed_of_nonneg hP d c (beliefAt_nonneg hP hb₁.nonneg t) (T - t)

/-! ### Benchmark degradation matrix $P^1(ni)$ and non-vacuity check -/

/-- Benchmark degradation transition matrix $P^1(ni)$ from the paper's computational study. -/
noncomputable def benchmarkMatrixP1 : Matrix FacilityState FacilityState ℝ :=
  Matrix.of fun S S' ↦
    match S, S' with
    | .N, .N => 0.9125 | .N, .V => 0.0875 | .V, .V => 0.825 | .V, .O => 0.1125
    | .V, .D => 0.045  | .V, .C => 0.0175 | .O, .O => 0.75  | .O, .D => 0.175  | .O, .C => 0.075
    | .D, .D => 1      | .C, .C => 1      | .I, .I => 1     | _, _ => 0

lemma benchmarkMatrixP1_apply (S S' : FacilityState) :
    benchmarkMatrixP1 S S' = match S, S' with
      | .N, .N => 0.9125 | .N, .V => 0.0875 | .V, .V => 0.825 | .V, .O => 0.1125
      | .V, .D => 0.045  | .V, .C => 0.0175 | .O, .O => 0.75  | .O, .D => 0.175  | .O, .C => 0.075
      | .D, .D => 1      | .C, .C => 1      | .I, .I => 1     | _, _ => 0 := rfl

/-- The benchmark matrix $P^1(ni)$ satisfies `IsDegradationMatrix`. -/
theorem isDegradationMatrix_benchmarkMatrixP1 : IsDegradationMatrix benchmarkMatrixP1 := by
  rw [isDegradationMatrix_iff_entries, Matrix.mem_rowStochastic_iff_sum]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, by norm_num [benchmarkMatrixP1]⟩
  · cases i <;> cases j <;> norm_num [benchmarkMatrixP1]
  · cases i <;> simp [sum_facilityState, benchmarkMatrixP1] <;> norm_num

/-- Joint non-vacuity witness for `theorem_equiv` on $P^1(ni)$ and $b^1 = (1, 0, 0)$ at
horizon $T = 4$, $t = 2$. -/
theorem exists_benchmark_theorem_equiv_witness :
    ∃ (P : Matrix FacilityState FacilityState ℝ) (b₁ : OpState → ℝ),
      IsDegradationMatrix P ∧ ProbabilityTheory.IsProbDist b₁ ∧
      ProbabilityTheory.IsProbDist (beliefAt P b₁ 2) ∧
      horizonBaseValue P 18 5 4 2 (beliefAt P b₁ 2) (4 - 2) =
        baseValueClosed P 18 5 (beliefAt P b₁ 2) (4 - 2) := by
  have hpos : ∀ s, 1 ≤ s → s < 2 → 0 < obsProbNR benchmarkMatrixP1 initialOpBelief (s + 1) := by
    intro s hs₁ hs₂; obtain rfl : s = 1 := by omega
    rw [obsProbNR_succ, beliefAt_one, probNR_eq isDegradationMatrix_benchmarkMatrixP1]
    norm_num [benchmarkMatrixP1]
  have hb2 := isProbDist_beliefAt isDegradationMatrix_benchmarkMatrixP1
    isProbDist_initialOpBelief hpos
  exact ⟨benchmarkMatrixP1, initialOpBelief, isDegradationMatrix_benchmarkMatrixP1,
    isProbDist_initialOpBelief, hb2,
    theorem_equiv isDegradationMatrix_benchmarkMatrixP1 18 5 initialOpBelief
      (by omega) (by omega) hb2⟩

end Papers.arxiv_2310_15146
