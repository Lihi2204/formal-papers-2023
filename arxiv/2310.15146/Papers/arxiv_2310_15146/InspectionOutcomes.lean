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

public import Papers.arxiv_2310_15146.Model

/-!
# Inspection-Outcome POMDP Variant, Rate-Index Counterexamples, and Repaired Structural Theory

This module formalizes the model extension accounting for mandatory post-inspection closures,
its closed-form path value equivalence, concrete POMDP counterexamples for the unshifted
rate-increment index convention, and the sharp repaired structural optimality theorems from
Daniel Kosmas and Özlem Ergun, *When Should the FDA Inspect Pharmaceutical Manufacturing
Facilities to Better Mitigate Drug Shortages?* (`arXiv:2310.15146v1`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2310.15146».OutcomeState`,
  `Papers.«arxiv-2310.15146».FacilityState.toOutcomeState`,
  `Papers.«arxiv-2310.15146».OpState.toOutcomeState`: 7-state Markov chain carrier (`N`, `V`, `O`,
  `D`, `C`, `I`, `IC`) and canonical state embeddings.
- `Papers.«arxiv-2310.15146».IsInspectionClosureProb`,
  `Papers.«arxiv-2310.15146».outcomeInspectMatrix`,
  `Papers.«arxiv-2310.15146».liftOutcomeDegradationMatrix`: inspection closure probability
  predicate $p_{SIC} \in [0, 1]$ and row-stochastic 7-state inspection and degradation matrices.
- `Papers.«arxiv-2310.15146».probCRGivenI`, `Papers.«arxiv-2310.15146».obsProbCRGivenI`,
  `Papers.«arxiv-2310.15146».outcomeValueRec`, `Papers.«arxiv-2310.15146».horizonOutcomeValue`:
  expected inspection-induced closure probability $P[(cr)|(i)]^t$ and recursive value functions
  with mandatory closure penalty $\tilde{c}$.
- `Papers.«arxiv-2310.15146».pathTransProd`, `Papers.«arxiv-2310.15146».pathClosurePenalty`,
  `Papers.«arxiv-2310.15146».outcomeValueClosed`,
  `Papers.«arxiv-2310.15146».outcomeValueRec_eq_outcomeValueClosed`,
  `Papers.«arxiv-2310.15146».theorem_equivAlt`: operational path transition products, expected
  inspection-closure path penalties $\tilde{c}^m_{SS'IC}$, and equivalence between recursive and
  closed-form value functions.
- `Papers.«arxiv-2310.15146».errataMatrix`, `Papers.«arxiv-2310.15146».errataPIC`,
  `Papers.«arxiv-2310.15146».counterexample_lemma_timeincAlt_literal`,
  `Papers.«arxiv-2310.15146».counterexample_theorem_niiAlt_literal`,
  `Papers.«arxiv-2310.15146».counterexample_corollary_niiAlt_literal`: genuine 7-state POMDP
  counterexample satisfying all standing and literal unshifted sequence hypotheses globally while
  refuting the unshifted statements at $t = 2$.
- `Papers.«arxiv-2310.15146».outcomeValueRec_ge_succ_time`,
  `Papers.«arxiv-2310.15146».lemma_timeincAlt`, `Papers.«arxiv-2310.15146».theorem_niiAlt`,
  `Papers.«arxiv-2310.15146».corollary_niiAlt`, `Papers.«arxiv-2310.15146».outcomeSSMScore`,
  `Papers.«arxiv-2310.15146».antitoneOn_outcomeSSMScore`: sharp repaired structural monotonicity
  and one-step lookahead optimality theorems under the aligned period-$t$-to-$(t+1)$ rate condition.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15146v1`):

- Section 5 (`\label{sec:modelvar}`, lines 255–281): `OutcomeState`, `IsInspectionClosureProb`,
  `outcomeInspectMatrix`, `liftOutcomeDegradationMatrix`, `outcomeTerminalStateValue`,
  `probCRGivenI`, `outcomeValueRec`, `outcomeValueRec_one`, `horizonOutcomeValue`.
- Equation `\label{eq:nonrecAlt}` and Theorem 3 (`\label{thrm:equivAlt}`, lines 282–291, proved in
  Appendix B `\label{app:pfvar}`, lines 950–1027): `pathTransProd`, `pathClosurePenalty`,
  `pathClosurePenalty_succ`, `outcomeValueClosed`, `outcomeValueRec_eq_outcomeValueClosed`,
  `eq_rec_eq_nonrecAlt`, `theorem_equivAlt`, `theorem_equivAlt_of_initial`.
- Lemma 2 (`\label{lm:timeincAlt}`, lines 295–298, proof lines 1029–1070), Theorem 4
  (`\label{thrm:niiAlt}`, lines 302–305, proof lines 1072–1089), Corollary 3
  (`\label{cor:niiAlt}`, lines 309–312), and variant SSM score (line 314):
  `obsProbCRGivenI`, `outcomeSSMScore`, `outcomeSSMScore_succ_le`, `antitoneOn_outcomeSSMScore`,
  `outcomeValueRec_ge_succ_time`, `lemma_timeincAlt_direct`, `lemma_timeincAlt`,
  `outcomeValueRec_antitone_waitSteps`, `theorem_niiAlt_direct`, `theorem_niiAlt`,
  `corollary_niiAlt_direct`, `corollary_niiAlt`, `corollary_niiAlt_zero`,
  `exists_repaired_niiAlt_witness`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_15146

/-! ### 7-state inspection-outcome Markov chain and row-stochastic transition matrices -/

/-- Extended 7-state Markov chain state space accounting for inspection outcomes: operational
states `N`, `V`, `O`, manufacturing failure `D`, non-mandatory maintenance closure `C`, inspected
without mandatory closure `I`, and mandatory post-inspection closure `IC`. -/
inductive OutcomeState : Type
  | N | V | O | D | C | I | IC
  deriving DecidableEq, Repr

instance instFintypeOutcomeState : Fintype OutcomeState where
  elems := {.N, .V, .O, .D, .C, .I, .IC}
  complete s := by cases s <;> simp

@[simp, grind =] lemma card_outcomeState : Fintype.card OutcomeState = 7 := rfl

@[simp]
lemma sum_outcomeState {α : Type*} [AddCommMonoid α] (f : OutcomeState → α) :
    ∑ S : OutcomeState, f S = f .N + f .V + f .O + f .D + f .C + f .I + f .IC := by
  change ∑ S ∈ ({OutcomeState.N, .V, .O, .D, .C, .I, .IC} : Finset OutcomeState), f S = _
  simp [add_assoc]

/-- Canonical embedding of the 6-state facility space into the 7-state outcome space. -/
def FacilityState.toOutcomeState : FacilityState → OutcomeState
  | .N => .N | .V => .V | .O => .O | .D => .D | .C => .C | .I => .I

lemma FacilityState.toOutcomeState_def (S : FacilityState) :
    S.toOutcomeState =
      match S with
      | .N => .N | .V => .V | .O => .O | .D => .D | .C => .C | .I => .I := rfl

@[simp, grind =] lemma FacilityState.toOutcomeState_N : FacilityState.N.toOutcomeState = .N := rfl
@[simp, grind =] lemma FacilityState.toOutcomeState_V : FacilityState.V.toOutcomeState = .V := rfl
@[simp, grind =] lemma FacilityState.toOutcomeState_O : FacilityState.O.toOutcomeState = .O := rfl
@[simp, grind =] lemma FacilityState.toOutcomeState_D : FacilityState.D.toOutcomeState = .D := rfl
@[simp, grind =] lemma FacilityState.toOutcomeState_C : FacilityState.C.toOutcomeState = .C := rfl
@[simp, grind =] lemma FacilityState.toOutcomeState_I : FacilityState.I.toOutcomeState = .I := rfl

lemma FacilityState.toOutcomeState_injective :
    Function.Injective FacilityState.toOutcomeState := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

@[simp, grind =]
lemma FacilityState.toOutcomeState_inj {S S' : FacilityState} :
    S.toOutcomeState = S'.toOutcomeState ↔ S = S' :=
  FacilityState.toOutcomeState_injective.eq_iff

@[simp] lemma FacilityState.toOutcomeState_ne_IC (S : FacilityState) : S.toOutcomeState ≠ .IC := by
  cases S <;> decide

/-- Canonical embedding of operational classification states into the 7-state outcome space. -/
def OpState.toOutcomeState : OpState → OutcomeState
  | .N => .N | .V => .V | .O => .O

lemma OpState.toOutcomeState_def (S : OpState) :
    S.toOutcomeState = match S with | .N => .N | .V => .V | .O => .O := rfl

@[simp, grind =] lemma OpState.toOutcomeState_N : OpState.N.toOutcomeState = .N := rfl
@[simp, grind =] lemma OpState.toOutcomeState_V : OpState.V.toOutcomeState = .V := rfl
@[simp, grind =] lemma OpState.toOutcomeState_O : OpState.O.toOutcomeState = .O := rfl

lemma OpState.toOutcomeState_eq_toFacilityState (S : OpState) :
    S.toOutcomeState = S.toFacilityState.toOutcomeState := by cases S <;> rfl

lemma OpState.toOutcomeState_injective : Function.Injective OpState.toOutcomeState := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

@[simp, grind =]
lemma OpState.toOutcomeState_inj {S S' : OpState} : S.toOutcomeState = S'.toOutcomeState ↔ S = S' :=
  OpState.toOutcomeState_injective.eq_iff

/-- Partial projection from `OutcomeState` back to `FacilityState`, mapping `IC` to `none`. -/
def OutcomeState.toFacilityState? : OutcomeState → Option FacilityState
  | .N => some .N | .V => some .V | .O => some .O
  | .D => some .D | .C => some .C | .I => some .I | .IC => none

/-- Validity predicate for post-inspection mandatory closure probabilities
$p_{SIC} \in [0, 1]$ across operational states $S \in \{N, V, O\}$. -/
def IsInspectionClosureProb (pIC : OpState → ℝ) : Prop := ∀ S : OpState, pIC S ∈ Set.Icc 0 1

lemma isInspectionClosureProb_def (pIC : OpState → ℝ) :
    IsInspectionClosureProb pIC = (∀ S : OpState, pIC S ∈ Set.Icc 0 1) := rfl

@[simp, grind =]
lemma isInspectionClosureProb_iff {pIC : OpState → ℝ} :
    IsInspectionClosureProb pIC ↔ ∀ S : OpState, pIC S ∈ Set.Icc 0 1 := Iff.rfl

namespace IsInspectionClosureProb

variable {pIC : OpState → ℝ}

lemma nonneg (hpIC : IsInspectionClosureProb pIC) (S : OpState) : 0 ≤ pIC S := (hpIC S).1
lemma le_one (hpIC : IsInspectionClosureProb pIC) (S : OpState) : pIC S ≤ 1 := (hpIC S).2

end IsInspectionClosureProb

/-- 7-state inspection transition matrix: operational states $S \in \{N, V, O\}$ transition to
mandatory closure `IC` with probability $p_{SIC}$ and to `I` with probability $1 - p_{SIC}$,
states `D`, `C`, `I` transition to `I` with probability $1$, and `IC` is absorbing. -/
noncomputable def outcomeInspectMatrix (pIC : OpState → ℝ) : Matrix OutcomeState OutcomeState ℝ :=
  Matrix.of fun S S' ↦
    match S, S' with
    | .N, .I => 1 - pIC .N | .N, .IC => pIC .N
    | .V, .I => 1 - pIC .V | .V, .IC => pIC .V
    | .O, .I => 1 - pIC .O | .O, .IC => pIC .O
    | .D, .I => 1 | .C, .I => 1 | .I, .I => 1 | .IC, .IC => 1
    | _, _ => 0

lemma outcomeInspectMatrix_def (pIC : OpState → ℝ) :
    outcomeInspectMatrix pIC =
      Matrix.of fun S S' ↦
        match S, S' with
        | .N, .I => 1 - pIC .N | .N, .IC => pIC .N
        | .V, .I => 1 - pIC .V | .V, .IC => pIC .V
        | .O, .I => 1 - pIC .O | .O, .IC => pIC .O
        | .D, .I => 1 | .C, .I => 1 | .I, .I => 1 | .IC, .IC => 1
        | _, _ => 0 := rfl

@[simp, grind =] lemma outcomeInspectMatrix_toOutcomeState_IC (pIC : OpState → ℝ) (S : OpState) :
    outcomeInspectMatrix pIC S.toOutcomeState .IC = pIC S := by cases S <;> rfl

@[simp, grind =] lemma outcomeInspectMatrix_toOutcomeState_I (pIC : OpState → ℝ) (S : OpState) :
    outcomeInspectMatrix pIC S.toOutcomeState .I = 1 - pIC S := by cases S <;> rfl

/-- The 7-state inspection matrix `outcomeInspectMatrix pIC` is row-stochastic whenever
`IsInspectionClosureProb pIC` holds. -/
lemma outcomeInspectMatrix_mem_rowStochastic {pIC : OpState → ℝ}
    (hpIC : IsInspectionClosureProb pIC) :
    outcomeInspectMatrix pIC ∈ Matrix.rowStochastic ℝ OutcomeState := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j <;> simp [outcomeInspectMatrix, hpIC.nonneg, hpIC.le_one]
  · cases i <;> simp [sum_outcomeState, outcomeInspectMatrix]

/-- Exact characterization: `outcomeInspectMatrix pIC` is row-stochastic if and only if
`IsInspectionClosureProb pIC` holds. -/
lemma outcomeInspectMatrix_mem_rowStochastic_iff {pIC : OpState → ℝ} :
    outcomeInspectMatrix pIC ∈ Matrix.rowStochastic ℝ OutcomeState ↔
      IsInspectionClosureProb pIC := by
  refine ⟨fun hstoch S ↦ ?_, outcomeInspectMatrix_mem_rowStochastic⟩
  have hnn : 0 ≤ outcomeInspectMatrix pIC S.toOutcomeState .IC :=
    Matrix.nonneg_of_mem_rowStochastic hstoch
  have hsub : 0 ≤ outcomeInspectMatrix pIC S.toOutcomeState .I :=
    Matrix.nonneg_of_mem_rowStochastic hstoch
  rw [outcomeInspectMatrix_toOutcomeState_IC] at hnn
  rw [outcomeInspectMatrix_toOutcomeState_I] at hsub
  exact ⟨hnn, by linarith⟩

/-- Lifts a 6-state no-inspection matrix `P` to the 7-state `OutcomeState` space by keeping `IC`
absorbing and setting transitions between `FacilityState` and `IC` to `0`. -/
noncomputable def liftOutcomeDegradationMatrix (P : Matrix FacilityState FacilityState ℝ) :
    Matrix OutcomeState OutcomeState ℝ :=
  Matrix.of fun S S' ↦
    match S.toFacilityState?, S'.toFacilityState? with
    | some s, some s' => P s s' | none, none => 1 | _, _ => 0

lemma liftOutcomeDegradationMatrix_def (P : Matrix FacilityState FacilityState ℝ) :
    liftOutcomeDegradationMatrix P =
      Matrix.of fun S S' ↦
        match S.toFacilityState?, S'.toFacilityState? with
        | some s, some s' => P s s' | none, none => 1 | _, _ => 0 := rfl

@[simp, grind =]
lemma liftOutcomeDegradationMatrix_toOutcomeState (P : Matrix FacilityState FacilityState ℝ)
    (S S' : FacilityState) :
    liftOutcomeDegradationMatrix P S.toOutcomeState S'.toOutcomeState = P S S' := by
  cases S <;> cases S' <;> rfl

@[simp, grind =]
lemma liftOutcomeDegradationMatrix_toOutcomeState_IC (P : Matrix FacilityState FacilityState ℝ)
    (S : FacilityState) : liftOutcomeDegradationMatrix P S.toOutcomeState .IC = 0 := by
  cases S <;> rfl

@[simp, grind =]
lemma liftOutcomeDegradationMatrix_IC_IC (P : Matrix FacilityState FacilityState ℝ) :
    liftOutcomeDegradationMatrix P .IC .IC = 1 := rfl

/-- When `P` is a degradation matrix on `FacilityState`, its 7-state lift
`liftOutcomeDegradationMatrix P` is row-stochastic on `OutcomeState`. -/
lemma liftOutcomeDegradationMatrix_mem_rowStochastic {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) :
    liftOutcomeDegradationMatrix P ∈ Matrix.rowStochastic ℝ OutcomeState := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j <;> simp [liftOutcomeDegradationMatrix, OutcomeState.toFacilityState?,
      hP.nonneg]
  · have hrow : ∀ s : FacilityState,
        P s .N + P s .V + P s .O + P s .D + P s .C + P s .I = 1 := fun s ↦ by
      simpa [sum_facilityState] using hP.row_sum_eq_one s
    cases i <;> simp [sum_outcomeState, liftOutcomeDegradationMatrix,
      OutcomeState.toFacilityState?, hrow]

/-- Immediate/terminal state reward on `OutcomeState`: $1$ in operational states `N`, `V`, `O`,
$-d$ in `D`, $-c$ in `C`, $0$ in `I`, and $-\tilde{c}$ in mandatory post-inspection closure `IC`. -/
noncomputable def outcomeTerminalStateValue (d c cTilde : ℝ) : OutcomeState → ℝ
  | .N => 1 | .V => 1 | .O => 1 | .D => -d | .C => -c | .I => 0 | .IC => -cTilde

lemma outcomeTerminalStateValue_def (d c cTilde : ℝ) (S : OutcomeState) :
    outcomeTerminalStateValue d c cTilde S =
      match S with
      | .N => 1 | .V => 1 | .O => 1 | .D => -d | .C => -c | .I => 0 | .IC => -cTilde := rfl

/-! ### Inspection-outcome value functions and closed-form path equivalence -/

/-- Expected probability $p_{NIC} b_N + p_{VIC} b_V + p_{OIC} b_O$ that inspecting at operational
belief `b` results in mandatory facility closure `IC`. -/
noncomputable def probCRGivenI (pIC b : OpState → ℝ) : ℝ := ∑ S : OpState, pIC S * b S

lemma probCRGivenI_def (pIC b : OpState → ℝ) : probCRGivenI pIC b = ∑ S : OpState, pIC S * b S :=
  rfl

lemma probCRGivenI_eq (pIC b : OpState → ℝ) :
    probCRGivenI pIC b = pIC .N * b .N + pIC .V * b .V + pIC .O * b .O := by simp [probCRGivenI]

lemma probCRGivenI_nonneg {pIC : OpState → ℝ} (hpIC : IsInspectionClosureProb pIC)
    {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) : 0 ≤ probCRGivenI pIC b :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (hpIC.nonneg S) (hb S)

lemma probCRGivenI_le_one {pIC : OpState → ℝ} (hpIC : IsInspectionClosureProb pIC)
    {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) : probCRGivenI pIC b ≤ 1 :=
  (Finset.sum_le_sum fun S _ ↦ mul_le_of_le_one_left (hb.nonneg S) (hpIC.le_one S)).trans_eq
    hb.sum_eq_one

lemma probCRGivenI_mem_Icc {pIC : OpState → ℝ} (hpIC : IsInspectionClosureProb pIC)
    {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) :
    probCRGivenI pIC b ∈ Set.Icc 0 1 :=
  ⟨probCRGivenI_nonneg hpIC hb.nonneg, probCRGivenI_le_one hpIC hb⟩

/-- Clearing the normalization denominator in `probNR P b * probCRGivenI pIC (beliefUpdate P b)`. -/
@[grind =]
lemma probNR_mul_probCRGivenI_beliefUpdate {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) {b : OpState → ℝ} (hb : ∀ S, 0 ≤ b S) :
    probNR P b * probCRGivenI pIC (beliefUpdate P b) =
      ∑ S' : OpState, pIC S' * unnormUpdate P b S' := by
  rw [probCRGivenI_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  calc
    probNR P b * (pIC S' * beliefUpdate P b S') =
        pIC S' * (probNR P b * beliefUpdate P b S') := by ring
    _ = pIC S' * unnormUpdate P b S' := by rw [probNR_mul_beliefUpdate_eq hP hb S']

/-- `1`-indexed period-$t$ conditional closure probability given inspection
$P[(cr)|(i)]^t = \mathrm{probCRGivenI}(p_{IC}, b^t)$, evaluated directly at $b^t$. -/
noncomputable def obsProbCRGivenI (P : Matrix FacilityState FacilityState ℝ)
    (pIC b₁ : OpState → ℝ) (t : ℕ) : ℝ := probCRGivenI pIC (beliefAt P b₁ t)

lemma obsProbCRGivenI_def (P : Matrix FacilityState FacilityState ℝ) (pIC b₁ : OpState → ℝ)
    (t : ℕ) : obsProbCRGivenI P pIC b₁ t = probCRGivenI pIC (beliefAt P b₁ t) := rfl

@[simp, grind =] lemma obsProbCRGivenI_one (P : Matrix FacilityState FacilityState ℝ)
    (pIC b₁ : OpState → ℝ) : obsProbCRGivenI P pIC b₁ 1 = probCRGivenI pIC b₁ := rfl

/-- Recursive value function $V(b, \sigma_j)$ accounting for mandatory post-inspection closures
with penalty $\tilde{c}$: immediate inspection yields $1 - \tilde{c}\,\mathrm{probCRGivenI}(b)$,
and waiting $j + 1$ steps applies the Bellman recursion along `beliefUpdate`. -/
noncomputable def outcomeValueRec (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b : OpState → ℝ) : ℕ → ℝ
  | 0 => 1 - cTilde * probCRGivenI pIC b
  | j + 1 =>
      1 - probDR P b * d - probCR P b * c +
        probNR P b * outcomeValueRec P pIC d c cTilde (beliefUpdate P b) j

lemma outcomeValueRec_def (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b : OpState → ℝ) (j : ℕ) :
    outcomeValueRec P pIC d c cTilde b j =
      match j with
      | 0 => 1 - cTilde * probCRGivenI pIC b
      | k + 1 =>
          1 - probDR P b * d - probCR P b * c +
            probNR P b * outcomeValueRec P pIC d c cTilde (beliefUpdate P b) k := by
  cases j <;> rfl

@[simp, grind =] lemma outcomeValueRec_zero (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b : OpState → ℝ) :
    outcomeValueRec P pIC d c cTilde b 0 = 1 - cTilde * probCRGivenI pIC b := rfl

@[simp, grind =] lemma outcomeValueRec_succ (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b : OpState → ℝ) (j : ℕ) :
    outcomeValueRec P pIC d c cTilde b (j + 1) =
      1 - probDR P b * d - probCR P b * c +
        probNR P b * outcomeValueRec P pIC d c cTilde (beliefUpdate P b) j := rfl

/-- Bridge from the 7-state Markov chain to `outcomeValueRec ... 0`: for any operational
probability distribution `b`, the immediate operational reward plus expected post-inspection
outcome value under `outcomeInspectMatrix pIC` equals `outcomeValueRec P pIC d c cTilde b 0`. -/
lemma outcomeInspect_expectedValue (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) {b : OpState → ℝ} (hb : ProbabilityTheory.IsProbDist b) :
    (∑ S : OpState, outcomeTerminalStateValue d c cTilde S.toOutcomeState * b S) +
      (∑ S : OpState, ∑ S' : OutcomeState,
        b S * outcomeInspectMatrix pIC S.toOutcomeState S' *
          outcomeTerminalStateValue d c cTilde S') =
      outcomeValueRec P pIC d c cTilde b 0 := by
  have hsum : b .N + b .V + b .O = 1 := by simpa [sum_opState] using hb.sum_eq_one
  simp only [sum_opState, sum_outcomeState, outcomeValueRec_zero, probCRGivenI_eq,
    OpState.toOutcomeState_N, OpState.toOutcomeState_V, OpState.toOutcomeState_O,
    outcomeTerminalStateValue_def, outcomeInspectMatrix_def, Matrix.of_apply]
  linear_combination hsum

/-- Explicit one-step expansion of `outcomeValueRec` for coordinatewise nonnegative `b`. -/
lemma outcomeValueRec_one_of_nonneg {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b : OpState → ℝ}
    (hb : ∀ S, 0 ≤ b S) :
    outcomeValueRec P pIC d c cTilde b 1 =
      1 + (stepReward P d c .N -
            cTilde * (P .N .N * pIC .N + P .N .V * pIC .V + P .N .O * pIC .O)) * b .N +
        (stepReward P d c .V - cTilde * (P .V .V * pIC .V + P .V .O * pIC .O)) * b .V +
        (stepReward P d c .O - cTilde * (P .O .O * pIC .O)) * b .O := by
  have hbase := baseValueRec_one hP d c b
  simp only [baseValueRec_succ, baseValueRec_zero, mul_one, sum_opState] at hbase
  have hpen := probNR_mul_probCRGivenI_beliefUpdate hP pIC hb
  simp only [sum_opState, unnormUpdate_N hP, unnormUpdate_V hP, unnormUpdate_O] at hpen
  rw [outcomeValueRec_succ, outcomeValueRec_zero]
  linear_combination hbase - cTilde * hpen

/-- Explicit one-step expansion of $V(b, (ni, i))$ when `IsDegradationMatrix P` and
`ProbabilityTheory.IsProbDist b`. -/
lemma outcomeValueRec_one {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) :
    outcomeValueRec P pIC d c cTilde b 1 =
      1 + (stepReward P d c .N -
            cTilde * (P .N .N * pIC .N + P .N .V * pIC .V + P .N .O * pIC .O)) * b .N +
        (stepReward P d c .V - cTilde * (P .V .V * pIC .V + P .V .O * pIC .O)) * b .V +
        (stepReward P d c .O - cTilde * (P .O .O * pIC .O)) * b .O :=
  outcomeValueRec_one_of_nonneg hP pIC d c cTilde hb.nonneg

/-- Dynamic programming step for `outcomeValueRec` along `beliefAt` for $t \ge 1$. -/
lemma outcomeValueRec_succ_beliefAt (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b₁ : OpState → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) (j + 1) =
      1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          outcomeValueRec P pIC d c cTilde (beliefAt P b₁ (t + 1)) j := by
  rw [outcomeValueRec_succ, beliefAt_succ P b₁ ht, obsProbDR_succ, obsProbCR_succ, obsProbNR_succ]

/-- Finite-horizon inspection-outcome value function $V^t(b, \sigma^t_j)$ at horizon `T` and
decision period `t`: returns $1 - \tilde{c}\,\mathrm{probCRGivenI}(b)$ at $j = 0$ or when
$j > T - t$, and otherwise applies the Bellman step into period $t + 1$. -/
noncomputable def horizonOutcomeValue (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (T t : ℕ) (b : OpState → ℝ) : ℕ → ℝ
  | 0 => 1 - cTilde * probCRGivenI pIC b
  | j + 1 =>
      if j < T - t then
        1 - probDR P b * d - probCR P b * c +
          probNR P b * horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefUpdate P b) j
      else 1 - cTilde * probCRGivenI pIC b

lemma horizonOutcomeValue_def (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (T t : ℕ) (b : OpState → ℝ) {j : ℕ} (hj : j ≤ T - t) :
    horizonOutcomeValue P pIC d c cTilde T t b j = outcomeValueRec P pIC d c cTilde b j := by
  induction j generalizing t b with
  | zero => rfl
  | succ j ih =>
    have hlt : j < T - t := by omega
    simp [horizonOutcomeValue, hlt, ih (t + 1) (beliefUpdate P b) (by omega)]

@[simp, grind =] lemma horizonOutcomeValue_zero (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (T t : ℕ) (b : OpState → ℝ) :
    horizonOutcomeValue P pIC d c cTilde T t b 0 = 1 - cTilde * probCRGivenI pIC b := rfl

lemma horizonOutcomeValue_succ (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) {T t : ℕ} (b : OpState → ℝ) {j : ℕ} (hj : j < T - t) :
    horizonOutcomeValue P pIC d c cTilde T t b (j + 1) =
      1 - probDR P b * d - probCR P b * c +
        probNR P b * horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefUpdate P b) j := by
  simp [horizonOutcomeValue, hj]

/-- Dynamic programming step for `horizonOutcomeValue` along `beliefAt` at wait length `j + 1`. -/
lemma horizonOutcomeValue_succ_beliefAt (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b₁ : OpState → ℝ) {T t : ℕ} (ht : 1 ≤ t) {j : ℕ}
    (hj : j < T - t) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (j + 1) =
      1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefAt P b₁ (t + 1)) j := by
  rw [horizonOutcomeValue_succ P pIC d c cTilde _ hj, beliefAt_succ P b₁ ht,
    obsProbDR_succ, obsProbCR_succ, obsProbNR_succ]

/-- Recursive dynamic programming equation for the end-of-horizon plan $\sigma^t_{T-t}$ when
$1 \le t < T$. -/
lemma horizonOutcomeValue_sub_eq (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b₁ : OpState → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < T) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (T - t) =
      1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          horizonOutcomeValue P pIC d c cTilde T (t + 1)
            (beliefAt P b₁ (t + 1)) (T - (t + 1)) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [hsub]
  exact horizonOutcomeValue_succ_beliefAt P pIC d c cTilde b₁ ht₁ (by omega)

/-- Product $\prod_{l=1}^{m-1} p_{\theta_l \theta_{l+1}}$ of transition probabilities along an
operational path $\theta$ of length $m$ ($m - 1$ transitions), defined as $0$ for $m = 0$. -/
noncomputable def pathTransProd (P : Matrix FacilityState FacilityState ℝ) :
    {m : ℕ} → (Fin m → OpState) → ℝ
  | 0, _ => 0
  | n + 1, θ => ∏ l : Fin n, P (θ l.castSucc).toFacilityState (θ l.succ).toFacilityState

@[simp, grind =] lemma pathTransProd_zero (P : Matrix FacilityState FacilityState ℝ)
    (θ : Fin 0 → OpState) : pathTransProd P θ = 0 := rfl

@[simp, grind =] lemma pathTransProd_one (P : Matrix FacilityState FacilityState ℝ)
    (θ : Fin 1 → OpState) : pathTransProd P θ = 1 := by simp [pathTransProd]

lemma pathTransProd_succ (P : Matrix FacilityState FacilityState ℝ) (n : ℕ)
    (θ : Fin (n + 1) → OpState) :
    pathTransProd P θ =
      ∏ l : Fin n, P (θ l.castSucc).toFacilityState (θ l.succ).toFacilityState := rfl

/-- First-step factorization of `pathTransProd` on `Fin.cons S tail`. -/
lemma pathTransProd_cons (P : Matrix FacilityState FacilityState ℝ) {n : ℕ} (S : OpState)
    (tail : Fin (n + 1) → OpState) :
    pathTransProd P (Fin.cons (α := fun _ ↦ OpState) S tail) =
      P S.toFacilityState (tail 0).toFacilityState * pathTransProd P tail := by
  rw [pathTransProd_succ, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, pathTransProd_succ]; rfl

/-- Expected post-inspection closure penalty coefficient
$\tilde{c}^m_{SS'IC} = \tilde{c}\, p_{S'IC} \sum_{\theta \in \Theta^m_{SS'}}
\prod_{l=1}^{m-1} p_{\theta_l \theta_{l+1}}$. -/
noncomputable def pathClosurePenalty (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (cTilde : ℝ) (m : ℕ) (S S' : OpState) : ℝ :=
  cTilde * pIC S' * ∑ θ ∈ opPaths m S S', pathTransProd P θ

lemma pathClosurePenalty_def (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (cTilde : ℝ) (m : ℕ) (S S' : OpState) :
    pathClosurePenalty P pIC cTilde m S S' =
      cTilde * pIC S' * ∑ θ ∈ opPaths m S S', pathTransProd P θ := rfl

@[simp, grind =] lemma pathClosurePenalty_zero (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (cTilde : ℝ) (S S' : OpState) :
    pathClosurePenalty P pIC cTilde 0 S S' = 0 := by simp [pathClosurePenalty]

@[simp, grind =] lemma pathClosurePenalty_one_self (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (cTilde : ℝ) (S : OpState) :
    pathClosurePenalty P pIC cTilde 1 S S = cTilde * pIC S := by simp [pathClosurePenalty]

lemma pathClosurePenalty_one_of_ne (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (cTilde : ℝ) {S S' : OpState} (hne : S ≠ S') : pathClosurePenalty P pIC cTilde 1 S S' = 0 := by
  simp [pathClosurePenalty, opPaths_one_of_ne hne]

lemma pathClosurePenalty_eq_zero_of_lt (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (cTilde : ℝ) (m : ℕ) {S S' : OpState} (hlt : S' < S) :
    pathClosurePenalty P pIC cTilde m S S' = 0 := by
  simp [pathClosurePenalty, opPaths_eq_empty_of_lt m hlt]

/-- First-step path-product recurrence
$\tilde{c}^{m+1}_{SS'IC} = \sum_{S_1 \in \mathrm{Ici}(S)} p_{SS_1} \tilde{c}^m_{S_1 S' IC}$ for
all $m \ge 1$ and $S, S' \in \{N, V, O\}$. -/
lemma pathClosurePenalty_succ (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (cTilde : ℝ) {m : ℕ} (hm : 1 ≤ m) (S S' : OpState) :
    pathClosurePenalty P pIC cTilde (m + 1) S S' =
      ∑ S₁ ∈ Finset.Ici S,
        P S.toFacilityState S₁.toFacilityState * pathClosurePenalty P pIC cTilde m S₁ S' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pathClosurePenalty_def, sum_opPaths_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [pathClosurePenalty_def]
  have hsum :
      ∑ tail ∈ opPaths (n + 1) S₁ S',
          pathTransProd P (Fin.cons (α := fun _ ↦ OpState) S tail) =
        P S.toFacilityState S₁.toFacilityState *
          ∑ tail ∈ opPaths (n + 1) S₁ S', pathTransProd P tail := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail htail ↦ ?_
    rw [mem_opPaths_succ_iff] at htail
    rw [pathTransProd_cons, htail.1]
  rw [hsum]; ring

/-- Closed-form operational value function accounting for mandatory post-inspection closures:
$1 + \sum_{S \in \{N, V, O\}} \sum_{S' \in \mathrm{Ici}(S)}
(k^m_{SS'} - \tilde{c}^{m+1}_{SS'IC}) b_S$. -/
noncomputable def outcomeValueClosed (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b : OpState → ℝ) (m : ℕ) : ℝ :=
  1 + ∑ S : OpState,
    ∑ S' ∈ Finset.Ici S,
      (pathRewardCoeff P d c m S S' - pathClosurePenalty P pIC cTilde (m + 1) S S') * b S

lemma outcomeValueClosed_def (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b : OpState → ℝ) (m : ℕ) :
    outcomeValueClosed P pIC d c cTilde b m =
      1 + ∑ S : OpState, ∑ S' ∈ Finset.Ici S,
        (pathRewardCoeff P d c m S S' - pathClosurePenalty P pIC cTilde (m + 1) S S') * b S := rfl

lemma outcomeValueClosed_eq_baseValueClosed_sub (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b : OpState → ℝ) (m : ℕ) :
    outcomeValueClosed P pIC d c cTilde b m =
      baseValueClosed P d c b m -
        ∑ S : OpState, ∑ S' ∈ Finset.Ici S, pathClosurePenalty P pIC cTilde (m + 1) S S' * b S := by
  rw [outcomeValueClosed_def, baseValueClosed_def]
  have hsplit :
      ∑ S : OpState, ∑ S' ∈ Finset.Ici S,
          (pathRewardCoeff P d c m S S' - pathClosurePenalty P pIC cTilde (m + 1) S S') * b S =
        (∑ S : OpState, ∑ S' ∈ Finset.Ici S, pathRewardCoeff P d c m S S' * b S) -
          ∑ S : OpState, ∑ S' ∈ Finset.Ici S,
            pathClosurePenalty P pIC cTilde (m + 1) S S' * b S := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S' _ ↦ sub_mul _ _ _
  linarith

@[simp, grind =] lemma outcomeValueClosed_zero (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) (b : OpState → ℝ) :
    outcomeValueClosed P pIC d c cTilde b 0 = 1 - cTilde * probCRGivenI pIC b := by
  rw [outcomeValueClosed_def, probCRGivenI_eq]
  simp only [sum_opState, opState_Ici_N, opState_Ici_V, opState_Ici_O, pathRewardCoeff_zero,
    Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [pathClosurePenalty_one_self, pathClosurePenalty_one_of_ne P pIC cTilde (by decide),
    pathClosurePenalty_one_of_ne P pIC cTilde (by decide), pathClosurePenalty_one_self,
    pathClosurePenalty_one_of_ne P pIC cTilde (by decide), pathClosurePenalty_one_self]
  ring

private lemma sum_unnorm_pathClosurePenalty_eq {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (cTilde : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (b : OpState → ℝ) :
    (∑ S₁ : OpState,
        ∑ S' ∈ Finset.Ici S₁, pathClosurePenalty P pIC cTilde m S₁ S' * unnormUpdate P b S₁) =
      ∑ S : OpState, ∑ S' ∈ Finset.Ici S, pathClosurePenalty P pIC cTilde (m + 1) S S' * b S := by
  have hNN := pathClosurePenalty_succ P pIC cTilde hm .N .N
  have hNV := pathClosurePenalty_succ P pIC cTilde hm .N .V
  have hNO := pathClosurePenalty_succ P pIC cTilde hm .N .O
  have hVV := pathClosurePenalty_succ P pIC cTilde hm .V .V
  have hVO := pathClosurePenalty_succ P pIC cTilde hm .V .O
  have hOO := pathClosurePenalty_succ P pIC cTilde hm .O .O
  have hVN0 := pathClosurePenalty_eq_zero_of_lt P pIC cTilde m (S := .V) (S' := .N) (by decide)
  have hON0 := pathClosurePenalty_eq_zero_of_lt P pIC cTilde m (S := .O) (S' := .N) (by decide)
  have hOV0 := pathClosurePenalty_eq_zero_of_lt P pIC cTilde m (S := .O) (S' := .V) (by decide)
  simp only [sum_Ici_N, sum_Ici_V, sum_Ici_O, OpState.toFacilityState_N, OpState.toFacilityState_V,
    OpState.toFacilityState_O, hVN0, hON0, hOV0] at hNN hNV hNO hVV hVO hOO
  simp only [sum_opState, opState_Ici_N, opState_Ici_V, opState_Ici_O, unnormUpdate_N hP,
    unnormUpdate_V hP, unnormUpdate_O, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [hNN, hNV, hNO, hVV, hVO, hOO]; ring

/-- Equivalence of `outcomeValueRec` and `outcomeValueClosed` for every wait length
$m \in \mathbb{N}$ and every coordinatewise nonnegative operational belief `b`. -/
theorem outcomeValueRec_eq_outcomeValueClosed_of_nonneg {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b : OpState → ℝ}
    (hb : ∀ S, 0 ≤ b S) (m : ℕ) :
    outcomeValueRec P pIC d c cTilde b m = outcomeValueClosed P pIC d c cTilde b m := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [outcomeValueRec_succ, ih (beliefUpdate_nonneg hP hb),
      outcomeValueClosed_eq_baseValueClosed_sub,
      ← baseValueRec_eq_baseValueClosed_of_nonneg hP d c (beliefUpdate_nonneg hP hb) m]
    have hmul :
        probNR P b * (∑ S₁ : OpState, ∑ S' ∈ Finset.Ici S₁,
            pathClosurePenalty P pIC cTilde (m + 1) S₁ S' * beliefUpdate P b S₁) =
          ∑ S₁ : OpState, ∑ S' ∈ Finset.Ici S₁,
            pathClosurePenalty P pIC cTilde (m + 1) S₁ S' * unnormUpdate P b S₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      calc
        probNR P b * (pathClosurePenalty P pIC cTilde (m + 1) S₁ S' * beliefUpdate P b S₁) =
            pathClosurePenalty P pIC cTilde (m + 1) S₁ S' *
              (probNR P b * beliefUpdate P b S₁) := by ring
        _ = pathClosurePenalty P pIC cTilde (m + 1) S₁ S' * unnormUpdate P b S₁ := by
            rw [probNR_mul_beliefUpdate_eq hP hb S₁]
    have hbase :
        1 - probDR P b * d - probCR P b * c + probNR P b * baseValueRec P d c (beliefUpdate P b) m =
          baseValueClosed P d c b (m + 1) := by
      rw [← baseValueRec_succ]
      exact baseValueRec_eq_baseValueClosed_of_nonneg hP d c hb (m + 1)
    have hpen := sum_unnorm_pathClosurePenalty_eq hP pIC cTilde (Nat.succ_pos m) b
    rw [outcomeValueClosed_eq_baseValueClosed_sub]; linarith

/-- For any degradation matrix `P`, inspection-closure probabilities `pIC`, penalties
`d, c, cTilde`, operational probability distribution `b`, and wait length $m \in \mathbb{N}$
(including all $m \ge 2$), `outcomeValueRec` equals `outcomeValueClosed`. -/
theorem outcomeValueRec_eq_outcomeValueClosed {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) (m : ℕ) :
    outcomeValueRec P pIC d c cTilde b m = outcomeValueClosed P pIC d c cTilde b m :=
  outcomeValueRec_eq_outcomeValueClosed_of_nonneg hP pIC d c cTilde hb.nonneg m

/-- Finite-horizon value equivalence `horizonOutcomeValue = outcomeValueClosed` for any admissible
conditional plan $\sigma^t_j$ (`j ≤ T - t`) and operational probability distribution `b`. -/
theorem horizonOutcomeValue_eq_outcomeValueClosed {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {T t : ℕ} {b : OpState → ℝ}
    (hb : ProbabilityTheory.IsProbDist b) (σ : ConditionalPlan T t) :
    horizonOutcomeValue P pIC d c cTilde T t b σ.waitSteps =
      outcomeValueClosed P pIC d c cTilde b σ.waitSteps := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t b σ.waitSteps_le]
  exact outcomeValueRec_eq_outcomeValueClosed hP pIC d c cTilde hb σ.waitSteps

/-- Direct equality between the right-hand side of the period-$t$ recursive dynamic programming
equation and the closed-form path expansion `outcomeValueClosed` for $1 \le t \le T - 2$. -/
theorem eq_rec_eq_nonrecAlt {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) (b₁ : OpState → ℝ) {T t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T - 2) (hb : ProbabilityTheory.IsProbDist (beliefAt P b₁ t)) :
    1 - obsProbDR P b₁ (t + 1) * d - obsProbCR P b₁ (t + 1) * c +
        obsProbNR P b₁ (t + 1) *
          horizonOutcomeValue P pIC d c cTilde T (t + 1)
            (beliefAt P b₁ (t + 1)) (T - (t + 1)) =
      outcomeValueClosed P pIC d c cTilde (beliefAt P b₁ t) (T - t) := by
  rw [← horizonOutcomeValue_sub_eq P pIC d c cTilde b₁ ht₁ (by omega)]
  exact horizonOutcomeValue_eq_outcomeValueClosed hP pIC d c cTilde hb (horizonPlan T t)

/-- Equivalence of the recursive finite-horizon value function `horizonOutcomeValue` and the
closed-form path expansion `outcomeValueClosed` at $V^t(b^t, \sigma^t_{T-t})$ for
$1 \le t \le T - 2$ ($i = T - t \ge 2$). -/
theorem theorem_equivAlt {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) (b₁ : OpState → ℝ) {T t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ T - 2) (hb : ProbabilityTheory.IsProbDist (beliefAt P b₁ t)) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (T - t) =
      outcomeValueClosed P pIC d c cTilde (beliefAt P b₁ t) (T - t) := by
  rw [horizonOutcomeValue_sub_eq P pIC d c cTilde b₁ ht₁ (by omega)]
  exact eq_rec_eq_nonrecAlt hP pIC d c cTilde b₁ ht₁ ht₂ hb

/-- Unconditional finite-horizon value equivalence from any initial probability distribution $b^1$,
holding for all horizons $T$ and periods $t$ without intermediate positivity assumptions. -/
theorem theorem_equivAlt_of_initial {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ProbabilityTheory.IsProbDist b₁) (T t : ℕ) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (T - t) =
      outcomeValueClosed P pIC d c cTilde (beliefAt P b₁ t) (T - t) := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t (beliefAt P b₁ t) le_rfl]
  exact outcomeValueRec_eq_outcomeValueClosed_of_nonneg hP pIC d c cTilde
    (beliefAt_nonneg hP hb₁.nonneg t) (T - t)

/-! ### Counterexamples on a genuine 7-state POMDP under the literal unshifted rate index -/

private lemma monotoneOn_Ici_of_le_succ {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ s, k ≤ s → f s ≤ f (s + 1)) : MonotoneOn f (Set.Ici k) := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction m with
  | zero => simp
  | succ m ih => exact ih.trans (hstep (a + m) (le_trans ha (Nat.le_add_right a m)))

private lemma antitoneOn_Ici_of_succ_le {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ s, k ≤ s → f (s + 1) ≤ f s) : AntitoneOn f (Set.Ici k) := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction m with
  | zero => simp
  | succ m ih => exact (hstep (a + m) (le_trans ha (Nat.le_add_right a m))).trans ih

/-- Degradation transition matrix witnessing that the literal unshifted $(t + 1, t)$ rate
condition does not preserve one-step inspection optimality across time periods. -/
noncomputable def errataMatrix : Matrix FacilityState FacilityState ℝ :=
  Matrix.of fun S S' ↦
    match S, S' with
    | .N, .V => 1
    | .V, .V => 9 / 20 | .V, .O => 1 / 2 | .V, .D => 1 / 20
    | .O, .O => 23 / 25 | .O, .D => 2 / 25
    | .D, .D => 1 | .C, .C => 1 | .I, .I => 1
    | _, _ => 0

/-- Post-inspection mandatory closure probabilities $(0, 9/10, 1)$ accompanying `errataMatrix`. -/
noncomputable def errataPIC : OpState → ℝ
  | .N => 0 | .V => 9 / 10 | .O => 1

/-- `errataMatrix` is a genuine row-stochastic upper-triangular degradation matrix. -/
theorem isDegradationMatrix_errataMatrix : IsDegradationMatrix errataMatrix := by
  rw [isDegradationMatrix_iff_entries, Matrix.mem_rowStochastic_iff_sum]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, by norm_num [errataMatrix]⟩
  · cases i <;> cases j <;> norm_num [errataMatrix]
  · cases i <;> simp [sum_facilityState, errataMatrix] <;> norm_num

/-- `errataPIC` satisfies $p_{SIC} \in [0, 1]$ for every operational state $S \in \{N, V, O\}$. -/
theorem isInspectionClosureProb_errataPIC : IsInspectionClosureProb errataPIC := by
  intro S; cases S <;> norm_num [errataPIC, Set.mem_Icc]

private noncomputable def errataV (t : ℕ) : ℝ := beliefAt errataMatrix initialOpBelief t .V

private lemma errata_beliefAt_two :
    beliefAt errataMatrix initialOpBelief 2 .N = 0 ∧ errataV 2 = 1 ∧
      beliefAt errataMatrix initialOpBelief 2 .O = 0 := by
  have hnr : probNR errataMatrix initialOpBelief = 1 := by
    rw [probNR_eq isDegradationMatrix_errataMatrix]; simp [errataMatrix]
  have hstep := beliefAt_succ errataMatrix initialOpBelief (t := 1) le_rfl
  rw [beliefAt_one] at hstep
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep, beliefUpdate_N isDegradationMatrix_errataMatrix, hnr]; simp [errataMatrix]
  · change beliefAt errataMatrix initialOpBelief 2 .V = 1
    rw [hstep, beliefUpdate_V isDegradationMatrix_errataMatrix, hnr]; simp [errataMatrix]
  · rw [hstep, beliefUpdate_O, hnr]; simp [errataMatrix]

private lemma errata_beliefAt_structure {t : ℕ} (ht : 2 ≤ t) :
    beliefAt errataMatrix initialOpBelief t .N = 0 ∧
      beliefAt errataMatrix initialOpBelief t .O = 1 - errataV t ∧
      0 < errataV t ∧ errataV t ≤ 1 ∧
      errataV (t + 1) = 45 * errataV t / (92 + 3 * errataV t) := by
  have hnext : ∀ {s : ℕ}, 1 ≤ s →
      beliefAt errataMatrix initialOpBelief s .N = 0 →
      beliefAt errataMatrix initialOpBelief s .O = 1 - errataV s →
      0 < errataV s →
      errataV (s + 1) = 45 * errataV s / (92 + 3 * errataV s) ∧
        beliefAt errataMatrix initialOpBelief (s + 1) .N = 0 ∧
        beliefAt errataMatrix initialOpBelief (s + 1) .O = 1 - errataV (s + 1) := by
    intro s hs1 hN hO hv_pos
    have hstep := beliefAt_succ errataMatrix initialOpBelief hs1
    have hnr : probNR errataMatrix (beliefAt errataMatrix initialOpBelief s) =
        (92 + 3 * errataV s) / 100 := by
      rw [probNR_eq isDegradationMatrix_errataMatrix, hN, hO]
      change (errataMatrix .N .O + errataMatrix .N .V + errataMatrix .N .N) * 0 +
          (errataMatrix .V .O + errataMatrix .V .V) * errataV s +
          errataMatrix .O .O * (1 - errataV s) = _
      norm_num [errataMatrix]; ring
    have hne : 92 + 3 * errataV s ≠ 0 := by linarith
    have hv_succ : errataV (s + 1) = 45 * errataV s / (92 + 3 * errataV s) := by
      change beliefAt errataMatrix initialOpBelief (s + 1) .V = _
      rw [hstep, beliefUpdate_V isDegradationMatrix_errataMatrix, hN, hnr]
      change (errataMatrix .N .V * 0 + errataMatrix .V .V * errataV s) /
          ((92 + 3 * errataV s) / 100) = _
      norm_num [errataMatrix]; field_simp [hne]; ring
    refine ⟨hv_succ, ?_, ?_⟩
    · rw [hstep, beliefUpdate_N isDegradationMatrix_errataMatrix, hN]; simp [errataMatrix]
    · rw [hstep, beliefUpdate_O, hN, hO, hnr, hv_succ]
      change (errataMatrix .N .O * 0 + errataMatrix .V .O * errataV s +
          errataMatrix .O .O * (1 - errataV s)) / ((92 + 3 * errataV s) / 100) = _
      norm_num [errataMatrix]; field_simp [hne]; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k with
  | zero =>
    rcases errata_beliefAt_two with ⟨hN, hV, hO⟩
    have hO' : beliefAt errataMatrix initialOpBelief 2 .O = 1 - errataV 2 := by linarith
    have hv_pos : 0 < errataV 2 := by linarith
    exact ⟨hN, hO', hv_pos, by linarith, (hnext (by omega) hN hO' hv_pos).1⟩
  | succ k ih =>
    rcases ih with ⟨hN, hO, hv_pos, hv_le, hv_succ⟩
    rcases hnext (s := k + 2) (by omega) hN hO hv_pos with ⟨_, hN1, hO1⟩
    have hdenom : 0 < 92 + 3 * errataV (k + 2) := by linarith
    have hv1_pos : 0 < errataV (k + 2 + 1) := by
      rw [hv_succ]; exact div_pos (by linarith) hdenom
    have hv1_le : errataV (k + 2 + 1) ≤ 1 := by
      rw [hv_succ, div_le_iff₀ hdenom]; linarith
    exact ⟨hN1, hO1, hv1_pos, hv1_le, (hnext (s := k + 2 + 1) (by omega) hN1 hO1 hv1_pos).1⟩

private lemma errataV_succ_lt {t : ℕ} (ht : 2 ≤ t) : errataV (t + 1) < errataV t := by
  rcases errata_beliefAt_structure ht with ⟨_, _, hv_pos, _, hv_succ⟩
  rw [hv_succ, div_lt_iff₀ (by linarith)]; nlinarith

private lemma errataV_two : errataV 2 = 1 := errata_beliefAt_two.2.1
private lemma errataV_three : errataV 3 = 9 / 19 := by
  rw [(errata_beliefAt_structure (t := 2) le_rfl).2.2.2.2, errataV_two]; norm_num
private lemma errataV_four : errataV 4 = 81 / 355 := by
  rw [(errata_beliefAt_structure (t := 3) (by omega)).2.2.2.2, errataV_three]; norm_num

private lemma errata_obsProbDR_succ {t : ℕ} (ht : 2 ≤ t) :
    obsProbDR errataMatrix initialOpBelief (t + 1) = 2 / 25 - 3 / 100 * errataV t := by
  rcases errata_beliefAt_structure ht with ⟨hN, hO, _, _, _⟩
  rw [obsProbDR_succ, probDR_eq, hN, hO]
  change errataMatrix .N .D * 0 + errataMatrix .V .D * errataV t +
      errataMatrix .O .D * (1 - errataV t) = _
  norm_num [errataMatrix]; ring

private lemma errata_obsProbDR_two : obsProbDR errataMatrix initialOpBelief 2 = 0 := by
  rw [obsProbDR_succ, beliefAt_one, probDR_eq]; simp [errataMatrix]

private lemma errata_obsProbCR_eq_zero (s : ℕ) : obsProbCR errataMatrix initialOpBelief s = 0 := by
  rw [obsProbCR_def, probCR_eq]; simp [errataMatrix]

private lemma errata_obsProbNR_succ {t : ℕ} (ht : 2 ≤ t) :
    obsProbNR errataMatrix initialOpBelief (t + 1) = 23 / 25 + 3 / 100 * errataV t := by
  rcases errata_beliefAt_structure ht with ⟨hN, hO, _, _, _⟩
  rw [obsProbNR_succ, probNR_eq isDegradationMatrix_errataMatrix, hN, hO]
  change (errataMatrix .N .O + errataMatrix .N .V + errataMatrix .N .N) * 0 +
      (errataMatrix .V .O + errataMatrix .V .V) * errataV t +
      errataMatrix .O .O * (1 - errataV t) = _
  norm_num [errataMatrix]; ring

private lemma errata_obsProbNR_two : obsProbNR errataMatrix initialOpBelief 2 = 1 := by
  rw [obsProbNR_succ, beliefAt_one, probNR_eq isDegradationMatrix_errataMatrix]
  simp [errataMatrix]

private lemma errata_obsProbCRGivenI_eq {t : ℕ} (ht : 2 ≤ t) :
    obsProbCRGivenI errataMatrix errataPIC initialOpBelief t = 1 - 1 / 10 * errataV t := by
  rcases errata_beliefAt_structure ht with ⟨hN, hO, _, _, _⟩
  rw [obsProbCRGivenI_def, probCRGivenI_eq, hN, hO]
  change errataPIC .N * 0 + errataPIC .V * errataV t + errataPIC .O * (1 - errataV t) = _
  norm_num [errataPIC]; ring

private lemma errata_obsProbCRGivenI_one :
    obsProbCRGivenI errataMatrix errataPIC initialOpBelief 1 = 0 := by
  rw [obsProbCRGivenI_one, probCRGivenI_eq]; simp [errataPIC]

private lemma errata_obsProbNR_mul_obsProbCRGivenI_succ {t : ℕ} (ht : 2 ≤ t) :
    obsProbNR errataMatrix initialOpBelief (t + 1) *
        obsProbCRGivenI errataMatrix errataPIC initialOpBelief (t + 1) =
      23 / 25 - 3 / 200 * errataV t := by
  rcases errata_beliefAt_structure ht with ⟨_, _, hv_pos, _, hv_succ⟩
  rw [errata_obsProbNR_succ ht, errata_obsProbCRGivenI_eq (by omega), hv_succ]
  have hne : 92 + 3 * errataV t ≠ 0 := by linarith
  field_simp [hne]; ring

/-- Strict positivity $P[(nr)]^s > 0$ for all periods $s \ge 2$ under `errataMatrix`. -/
theorem errata_obsProbNR_pos {s : ℕ} (hs : 2 ≤ s) :
    0 < obsProbNR errataMatrix initialOpBelief s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [errata_obsProbNR_two]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have ht : 2 ≤ t := by omega
    rcases errata_beliefAt_structure ht with ⟨_, _, hv_pos, _, _⟩
    rw [errata_obsProbNR_succ ht]; linarith

/-- Non-decreasing sequence $(P[(dr)]^s)_{s \ge 2}$ under `errataMatrix`. -/
theorem errata_monotoneOn_obsProbDR :
    MonotoneOn (obsProbDR errataMatrix initialOpBelief) (Set.Ici 2) := by
  refine monotoneOn_Ici_of_le_succ fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [errata_obsProbDR_two, errata_obsProbDR_succ le_rfl, errataV_two]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have ht : 2 ≤ t := by omega
    rw [errata_obsProbDR_succ ht, errata_obsProbDR_succ (by omega)]
    linarith [errataV_succ_lt ht]

/-- Non-decreasing sequence $(P[(cr)]^s)_{s \ge 2}$ under `errataMatrix`. -/
theorem errata_monotoneOn_obsProbCR :
    MonotoneOn (obsProbCR errataMatrix initialOpBelief) (Set.Ici 2) :=
  monotoneOn_Ici_of_le_succ fun _ _ ↦ by rw [errata_obsProbCR_eq_zero, errata_obsProbCR_eq_zero]

/-- Non-increasing sequence $(P[(nr)]^s)_{s \ge 2}$ under `errataMatrix`. -/
theorem errata_antitoneOn_obsProbNR :
    AntitoneOn (obsProbNR errataMatrix initialOpBelief) (Set.Ici 2) := by
  refine antitoneOn_Ici_of_succ_le fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [errata_obsProbNR_two, errata_obsProbNR_succ le_rfl, errataV_two]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have ht : 2 ≤ t := by omega
    rw [errata_obsProbNR_succ ht, errata_obsProbNR_succ (by omega)]
    linarith [errataV_succ_lt ht]

/-- Non-decreasing sequence $(P[(cr)|(i)]^s)_{s \ge 1}$ under `errataMatrix` and `errataPIC`. -/
theorem errata_monotoneOn_obsProbCRGivenI :
    MonotoneOn (obsProbCRGivenI errataMatrix errataPIC initialOpBelief) (Set.Ici 1) := by
  refine monotoneOn_Ici_of_le_succ fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [errata_obsProbCRGivenI_one, errata_obsProbCRGivenI_eq le_rfl, errataV_two]; norm_num
  · have hs2 : 2 ≤ s := by omega
    rw [errata_obsProbCRGivenI_eq hs2, errata_obsProbCRGivenI_eq (by omega)]
    linarith [errataV_succ_lt hs2]

/-- Non-decreasing product sequence $(P[(nr)]^s P[(cr)|(i)]^s)_{s \ge 2}$ under `errataMatrix`
and `errataPIC`. -/
theorem errata_monotoneOn_obsProbNR_mul_obsProbCRGivenI :
    MonotoneOn
      (fun s ↦ obsProbNR errataMatrix initialOpBelief s *
        obsProbCRGivenI errataMatrix errataPIC initialOpBelief s) (Set.Ici 2) := by
  refine monotoneOn_Ici_of_le_succ fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [errata_obsProbNR_two, errata_obsProbCRGivenI_eq le_rfl,
      errata_obsProbNR_mul_obsProbCRGivenI_succ le_rfl, errataV_two]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have ht : 2 ≤ t := by omega
    rw [errata_obsProbNR_mul_obsProbCRGivenI_succ ht,
      errata_obsProbNR_mul_obsProbCRGivenI_succ (by omega)]
    linarith [errataV_succ_lt ht]

private lemma errata_step_lipschitz {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u) :
    45 * u / (92 + 3 * u) - 45 * v / (92 + 3 * v) ≤ 45 / 92 * (u - v) := by
  have hdu : 0 < 92 + 3 * u := by linarith
  have hdv : 0 < 92 + 3 * v := by linarith
  have hquot :
      45 * u / (92 + 3 * u) - 45 * v / (92 + 3 * v) =
        45 * 92 * (u - v) / ((92 + 3 * u) * (92 + 3 * v)) := by
    field_simp [ne_of_gt hdu, ne_of_gt hdv]; ring
  rw [hquot, div_le_iff₀ (mul_pos hdu hdv)]
  have hprod : 92 * 92 ≤ (92 + 3 * u) * (92 + 3 * v) := by nlinarith
  nlinarith

/-- Global verification of the literal unshifted rate condition
$2 (P[(dr)]^{s+1} - P[(dr)]^s) + 1 (P[(cr)]^{s+1} - P[(cr)]^s) \ge
P[(cr)|(i)]^{s+1} - P[(cr)|(i)]^s$ for all $s \ge 2$ on `errataMatrix` and `errataPIC`. -/
theorem errata_literal_rate_cond {s : ℕ} (hs : 2 ≤ s) :
    obsProbCRGivenI errataMatrix errataPIC initialOpBelief (s + 1) -
        obsProbCRGivenI errataMatrix errataPIC initialOpBelief s ≤
      2 * (obsProbDR errataMatrix initialOpBelief (s + 1) -
          obsProbDR errataMatrix initialOpBelief s) +
        1 * (obsProbCR errataMatrix initialOpBelief (s + 1) -
          obsProbCR errataMatrix initialOpBelief s) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [errata_obsProbCRGivenI_eq (by omega), errata_obsProbCRGivenI_eq le_rfl,
      errata_obsProbDR_succ le_rfl, errata_obsProbDR_two, errata_obsProbCR_eq_zero,
      errata_obsProbCR_eq_zero, errataV_two, errataV_three]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have ht : 2 ≤ t := by omega
    rcases errata_beliefAt_structure ht with ⟨_, _, hv_pos, _, h1⟩
    rcases errata_beliefAt_structure (t := t + 1) (by omega) with ⟨_, _, hv1_pos, _, h2⟩
    have hgt : errataV (t + 1) < errataV t := errataV_succ_lt ht
    have hdiff_le := errata_step_lipschitz hv_pos hv1_pos (le_of_lt hgt)
    rw [← h1, ← h2] at hdiff_le
    rw [errata_obsProbCRGivenI_eq (by omega), errata_obsProbCRGivenI_eq (by omega),
      errata_obsProbDR_succ (by omega), errata_obsProbDR_succ ht,
      errata_obsProbCR_eq_zero, errata_obsProbCR_eq_zero]
    linarith

/-- Exact evaluation $V^2(b^2, (i)) = -8$ at $\tilde{c} = 10, d = 20, c = 10$. -/
lemma errata_outcomeValueRec_two_zero :
    outcomeValueRec errataMatrix errataPIC 20 10 10
      (beliefAt errataMatrix initialOpBelief 2) 0 = -8 := by
  rw [outcomeValueRec_zero, ← obsProbCRGivenI_def, errata_obsProbCRGivenI_eq le_rfl, errataV_two]
  norm_num

/-- Exact evaluation $V^3(b^3, (i)) = -162 / 19$ at $\tilde{c} = 10, d = 20, c = 10$. -/
lemma errata_outcomeValueRec_three_zero :
    outcomeValueRec errataMatrix errataPIC 20 10 10
      (beliefAt errataMatrix initialOpBelief 3) 0 = -162 / 19 := by
  rw [outcomeValueRec_zero, ← obsProbCRGivenI_def, errata_obsProbCRGivenI_eq (by omega),
    errataV_three]; norm_num

/-- Exact evaluation $V^2(b^2, (ni, i)) = -81 / 10$ at $\tilde{c} = 10, d = 20, c = 10$. -/
lemma errata_outcomeValueRec_two_one :
    outcomeValueRec errataMatrix errataPIC 20 10 10
      (beliefAt errataMatrix initialOpBelief 2) 1 = -81 / 10 := by
  rw [outcomeValueRec_succ_beliefAt errataMatrix errataPIC 20 10 10 initialOpBelief (by omega) 0,
    errata_obsProbDR_succ le_rfl, errata_obsProbCR_eq_zero, errata_obsProbNR_succ le_rfl,
    errata_outcomeValueRec_three_zero, errataV_two]; norm_num

/-- Exact evaluation $V^3(b^3, (ni, i)) = -1617 / 190$ at $\tilde{c} = 10, d = 20, c = 10$. -/
lemma errata_outcomeValueRec_three_one :
    outcomeValueRec errataMatrix errataPIC 20 10 10
      (beliefAt errataMatrix initialOpBelief 3) 1 = -1617 / 190 := by
  rw [outcomeValueRec_succ_beliefAt errataMatrix errataPIC 20 10 10 initialOpBelief (by omega) 0,
    errata_obsProbDR_succ (by omega), errata_obsProbCR_eq_zero, errata_obsProbNR_succ (by omega),
    outcomeValueRec_zero, ← obsProbCRGivenI_def, errata_obsProbCRGivenI_eq (by omega),
    errataV_three, errataV_four]; norm_num

/-- Exact evaluation $V^2(b^2, (ni, ni, i)) = -1617 / 200$ at $\tilde{c} = 10, d = 20, c = 10$. -/
lemma errata_outcomeValueRec_two_two :
    outcomeValueRec errataMatrix errataPIC 20 10 10
      (beliefAt errataMatrix initialOpBelief 2) 2 = -1617 / 200 := by
  rw [outcomeValueRec_succ_beliefAt errataMatrix errataPIC 20 10 10 initialOpBelief (by omega) 1,
    errata_obsProbDR_succ le_rfl, errata_obsProbCR_eq_zero, errata_obsProbNR_succ le_rfl,
    errata_outcomeValueRec_three_one, errataV_two]; norm_num

/-- Counterexample to the literal unshifted rate-index formulation of single-step time propagation:
for every horizon $T \ge 4$, `errataMatrix` and `errataPIC` satisfy all standing POMDP and literal
unshifted sequence assumptions globally, satisfy $V^2(b^2, (i)) \ge V^2(b^2, (ni, i))$
(`-8 ≥ -81/10`), yet violate $V^3(b^3, (i)) \ge V^3(b^3, (ni, i))$ (`-162/19 < -1617/190`). -/
theorem counterexample_lemma_timeincAlt_literal {T : ℕ} (hT : 4 ≤ T) :
    IsDegradationMatrix errataMatrix ∧ IsInspectionClosureProb errataPIC ∧
      ProbabilityTheory.IsProbDist initialOpBelief ∧
      ((0 : ℝ) < 10 ∧ (10 : ℝ) ≤ 10 ∧ (10 : ℝ) ≤ 20 ∧
        (20 : ℝ) = 2 * 10 ∧ (10 : ℝ) = 1 * 10 ∧ (1 : ℝ) ≤ 2 ∧ (1 : ℝ) ≤ 1) ∧
      (∀ s ≥ 2, 0 < obsProbNR errataMatrix initialOpBelief s) ∧
      MonotoneOn (obsProbDR errataMatrix initialOpBelief) (Set.Ici 2) ∧
      MonotoneOn (obsProbCR errataMatrix initialOpBelief) (Set.Ici 2) ∧
      AntitoneOn (obsProbNR errataMatrix initialOpBelief) (Set.Ici 2) ∧
      MonotoneOn (obsProbCRGivenI errataMatrix errataPIC initialOpBelief) (Set.Ici 1) ∧
      MonotoneOn
        (fun s ↦ obsProbNR errataMatrix initialOpBelief s *
          obsProbCRGivenI errataMatrix errataPIC initialOpBelief s) (Set.Ici 2) ∧
      (∀ s ≥ 2,
        obsProbCRGivenI errataMatrix errataPIC initialOpBelief (s + 1) -
            obsProbCRGivenI errataMatrix errataPIC initialOpBelief s ≤
          2 * (obsProbDR errataMatrix initialOpBelief (s + 1) -
              obsProbDR errataMatrix initialOpBelief s) +
            1 * (obsProbCR errataMatrix initialOpBelief (s + 1) -
              obsProbCR errataMatrix initialOpBelief s)) ∧
      horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
          (beliefAt errataMatrix initialOpBelief 2) 1 ≤
        horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
          (beliefAt errataMatrix initialOpBelief 2) 0 ∧
      horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 3
          (beliefAt errataMatrix initialOpBelief 3) 0 <
        horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 3
          (beliefAt errataMatrix initialOpBelief 3) 1 := by
  refine ⟨isDegradationMatrix_errataMatrix, isInspectionClosureProb_errataPIC,
    isProbDist_initialOpBelief, by norm_num, fun _ hs ↦ errata_obsProbNR_pos hs,
    errata_monotoneOn_obsProbDR, errata_monotoneOn_obsProbCR, errata_antitoneOn_obsProbNR,
    errata_monotoneOn_obsProbCRGivenI, errata_monotoneOn_obsProbNR_mul_obsProbCRGivenI,
    fun _ hs ↦ errata_literal_rate_cond hs, ?_, ?_⟩
  · rw [horizonOutcomeValue_def _ _ _ _ _ T 2 _ (by omega),
      horizonOutcomeValue_def _ _ _ _ _ T 2 _ (by omega),
      errata_outcomeValueRec_two_one, errata_outcomeValueRec_two_zero]; norm_num
  · rw [horizonOutcomeValue_def _ _ _ _ _ T 3 _ (by omega),
      horizonOutcomeValue_def _ _ _ _ _ T 3 _ (by omega),
      errata_outcomeValueRec_three_zero, errata_outcomeValueRec_three_one]; norm_num

/-- Counterexample to the literal unshifted rate-index formulation of wait-step monotonicity:
for every horizon $T \ge 4$, $V^2(b^2, (i)) \ge V^2(b^2, (ni, i))$ holds on `errataMatrix` and
`errataPIC`, yet $V^2(b^2, (ni, i)) = -81/10 < -1617/200 = V^2(b^2, (ni, ni, i))$ at $j = 1$. -/
theorem counterexample_theorem_niiAlt_literal {T : ℕ} (hT : 4 ≤ T) :
    horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
        (beliefAt errataMatrix initialOpBelief 2) 1 ≤
      horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
        (beliefAt errataMatrix initialOpBelief 2) 0 ∧
    horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
        (beliefAt errataMatrix initialOpBelief 2) 1 <
      horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
        (beliefAt errataMatrix initialOpBelief 2) 2 := by
  refine ⟨(counterexample_lemma_timeincAlt_literal hT).2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [horizonOutcomeValue_def _ _ _ _ _ T 2 _ (by omega),
    horizonOutcomeValue_def _ _ _ _ _ T 2 _ (by omega),
    errata_outcomeValueRec_two_one, errata_outcomeValueRec_two_two]; norm_num

/-- Counterexample to the literal unshifted rate-index formulation of one-step lookahead
dominance: at $T = 5$ (and any $T \ge 4$) and $t = 2$, $V^2(b^2, (i)) \ge V^2(b^2, (ni, i))$ holds
under all literal assumptions, yet $V^2(b^2, \sigma^2_2) > V^2(b^2, (ni, i))$ for $j = 2$. -/
theorem counterexample_corollary_niiAlt_literal {T : ℕ} (hT : 4 ≤ T) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ T - 2 ∧
      horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
          (beliefAt errataMatrix initialOpBelief 2) 1 <
        horizonOutcomeValue errataMatrix errataPIC 20 10 10 T 2
          (beliefAt errataMatrix initialOpBelief 2) j :=
  ⟨2, le_rfl, by omega, (counterexample_theorem_niiAlt_literal hT).2⟩

/-! ### Sharp repaired structural monotonicity theorems and variant SSM urgency score -/

/-- Because $P[(dr)]^s + P[(cr)]^s + P[(nr)]^s = 1$ whenever $b^{s-1}$ is a probability
distribution, non-decreasing $(P[(dr)]^s)_{s \ge 2}$ and $(P[(cr)]^s)_{s \ge 2}$ imply
non-increasing $(P[(nr)]^s)_{s \ge 2}$ under positive `obsProbNR`. -/
lemma antitoneOn_obsProbNR_of_monotoneOn {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) {b₁ : OpState → ℝ} (hb₁ : ProbabilityTheory.IsProbDist b₁)
    (hpos : ∀ s, 2 ≤ s → 0 < obsProbNR P b₁ s) (hDR : MonotoneOn (obsProbDR P b₁) (Set.Ici 2))
    (hCR : MonotoneOn (obsProbCR P b₁) (Set.Ici 2)) : AntitoneOn (obsProbNR P b₁) (Set.Ici 2) := by
  intro a ha b hb hab
  have ha2 : 2 ≤ a := ha
  have hb2 : 2 ≤ b := hb
  obtain ⟨ta, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  obtain ⟨tb, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  have hba := isProbDist_beliefAt hP hb₁ (t := ta) fun s hs₁ _ ↦ hpos (s + 1) (by omega)
  have hbb := isProbDist_beliefAt hP hb₁ (t := tb) fun s hs₁ _ ↦ hpos (s + 1) (by omega)
  linarith [obsProbDR_add_obsProbCR_add_obsProbNR_succ_eq_one hP hba,
    obsProbDR_add_obsProbCR_add_obsProbNR_succ_eq_one hP hbb, hDR ha hb hab, hCR ha hb hab]

private lemma rate_of_alpha (P : Matrix FacilityState FacilityState ℝ) (pIC b₁ : OpState → ℝ)
    {d c cTilde α_d α_c : ℝ} (hcTilde : 0 ≤ cTilde) (hd : d = α_d * cTilde)
    (hc : c = α_c * cTilde) {s : ℕ}
    (h : obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s ≤
      α_d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        α_c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1))) :
    cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)) := by
  have hmul := mul_le_mul_of_nonneg_left h hcTilde
  rw [hd, hc]; linarith

/-- Variant SSM inspection urgency score $V(b, (ni, i)) - V(b, (i))$ accounting for mandatory
post-inspection closure penalties; lower (and negative) scores indicate greater urgency to
inspect. -/
noncomputable def outcomeSSMScore (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b : OpState → ℝ) : ℝ :=
  outcomeValueRec P pIC d c cTilde b 1 - outcomeValueRec P pIC d c cTilde b 0

lemma outcomeSSMScore_def (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b : OpState → ℝ) :
    outcomeSSMScore P pIC d c cTilde b =
      outcomeValueRec P pIC d c cTilde b 1 - outcomeValueRec P pIC d c cTilde b 0 := rfl

lemma horizonOutcomeValue_sub_zero_eq_outcomeSSMScore (P : Matrix FacilityState FacilityState ℝ)
    (pIC : OpState → ℝ) (d c cTilde : ℝ) {T t : ℕ} (ht : t < T) (b : OpState → ℝ) :
    horizonOutcomeValue P pIC d c cTilde T t b 1 -
        horizonOutcomeValue P pIC d c cTilde T t b 0 =
      outcomeSSMScore P pIC d c cTilde b := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t b (by omega), horizonOutcomeValue_zero,
    outcomeSSMScore_def, outcomeValueRec_zero]

/-- Exact one-step decrease of `outcomeSSMScore` from period `t` to `t + 1` under the aligned
period-$t$-to-$(t+1)$ rate increment inequality. -/
lemma outcomeSSMScore_succ_le (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b₁ : OpState → ℝ) {t : ℕ} (ht : 1 ≤ t) (hcTilde : 0 ≤ cTilde)
    (hNR_step : obsProbNR P b₁ (t + 2) ≤ obsProbNR P b₁ (t + 1))
    (hNR_IC_step : obsProbNR P b₁ (t + 1) * obsProbCRGivenI P pIC b₁ (t + 1) ≤
      obsProbNR P b₁ (t + 2) * obsProbCRGivenI P pIC b₁ (t + 2))
    (hrate_step : cTilde * (obsProbCRGivenI P pIC b₁ (t + 1) - obsProbCRGivenI P pIC b₁ t) ≤
      d * (obsProbDR P b₁ (t + 2) - obsProbDR P b₁ (t + 1)) +
        c * (obsProbCR P b₁ (t + 2) - obsProbCR P b₁ (t + 1))) :
    outcomeSSMScore P pIC d c cTilde (beliefAt P b₁ (t + 1)) ≤
      outcomeSSMScore P pIC d c cTilde (beliefAt P b₁ t) := by
  have hv1t := outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ ht 0
  have hv1t1 := outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ (Nat.le_succ_of_le ht) 0
  rw [outcomeValueRec_zero, ← obsProbCRGivenI_def] at hv1t hv1t1
  have hprod := mul_nonneg hcTilde (sub_nonneg.mpr hNR_IC_step)
  rw [outcomeSSMScore_def, outcomeSSMScore_def, hv1t, hv1t1, outcomeValueRec_zero,
    outcomeValueRec_zero, ← obsProbCRGivenI_def, ← obsProbCRGivenI_def]
  linarith

/-- Antitonicity of the variant SSM urgency score $t \mapsto V^t(b^t, (ni, i)) - V^t(b^t, (i))$
on $t \ge 1$ under the aligned rate-increment condition. -/
theorem antitoneOn_outcomeSSMScore (P : Matrix FacilityState FacilityState ℝ) (pIC : OpState → ℝ)
    (d c cTilde : ℝ) (b₁ : OpState → ℝ) (hcTilde : 0 ≤ cTilde)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    (hrate : ∀ s, 1 ≤ s → cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1))) :
    AntitoneOn (fun t ↦ outcomeSSMScore P pIC d c cTilde (beliefAt P b₁ t)) (Set.Ici 1) := by
  refine antitoneOn_Ici_of_succ_le fun s hs ↦ ?_
  have hs1 : s + 1 ∈ Set.Ici 2 := by change 2 ≤ s + 1; omega
  have hs2 : s + 2 ∈ Set.Ici 2 := by change 2 ≤ s + 2; omega
  exact outcomeSSMScore_succ_le P pIC d c cTilde b₁ hs hcTilde
    (hNR hs1 hs2 (by omega)) (hNR_IC hs1 hs2 (by omega)) (hrate s hs)

/-- Repaired time-propagation monotonicity on `outcomeValueRec`: under the aligned one-step rate
condition from period $s$ to $s + 1$, if waiting $j$ steps dominates waiting $j + 1$ steps at
period $t \ge 1$, then waiting $j$ steps also dominates waiting $j + 1$ steps at period $t + 1$. -/
theorem outcomeValueRec_ge_succ_time {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ∀ S, 0 ≤ b₁ S) (hcTilde : 0 ≤ cTilde) (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {t : ℕ} (ht : 1 ≤ t)
    (hrate : ∀ s, t ≤ s → cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (j : ℕ)
    (hval : outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) (j + 1) ≤
      outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) j) :
    outcomeValueRec P pIC d c cTilde (beliefAt P b₁ (t + 1)) (j + 1) ≤
      outcomeValueRec P pIC d c cTilde (beliefAt P b₁ (t + 1)) j := by
  induction j generalizing t with
  | zero =>
    have ht1 : t + 1 ∈ Set.Ici 2 := by change 2 ≤ t + 1; omega
    have ht2 : t + 2 ∈ Set.Ici 2 := by change 2 ≤ t + 2; omega
    have hscore := outcomeSSMScore_succ_le P pIC d c cTilde b₁ ht hcTilde
      (hNR ht1 ht2 (by omega)) (hNR_IC ht1 ht2 (by omega)) (hrate t le_rfl)
    rw [outcomeSSMScore_def, outcomeSSMScore_def] at hscore; linarith
  | succ j ih =>
    rw [outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ ht (j + 1),
      outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ ht j] at hval
    have hmul :
        obsProbNR P b₁ (t + 1) *
            outcomeValueRec P pIC d c cTilde (beliefAt P b₁ (t + 1)) (j + 1) ≤
          obsProbNR P b₁ (t + 1) *
            outcomeValueRec P pIC d c cTilde (beliefAt P b₁ (t + 1)) j := by linarith
    rw [outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ (Nat.le_succ_of_le ht) (j + 1),
      outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ (Nat.le_succ_of_le ht) j]
    rcases eq_or_lt_of_le (obsProbNR_nonneg hP hb₁ (t + 1)) with hnr0 | hnr_pos
    · have ht1 : t + 1 ∈ Set.Ici 2 := by change 2 ≤ t + 1; omega
      have ht2 : t + 2 ∈ Set.Ici 2 := by change 2 ≤ t + 2; omega
      have hnr2_le : obsProbNR P b₁ (t + 2) ≤ 0 := by linarith [hNR ht1 ht2 (by omega), hnr0]
      rw [le_antisymm hnr2_le (obsProbNR_nonneg hP hb₁ (t + 2))]; linarith
    · have hstep2 := ih (Nat.le_succ_of_le ht) (fun s hs ↦ hrate s (by omega))
        (le_of_mul_le_mul_left hmul hnr_pos)
      linarith [mul_le_mul_of_nonneg_left hstep2 (obsProbNR_nonneg hP hb₁ (t + 2))]

/-- Direct `(d, c, cTilde)` finite-horizon version of repaired time-propagation monotonicity. -/
theorem lemma_timeincAlt_direct {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ProbabilityTheory.IsProbDist b₁) (hcTilde : 0 ≤ cTilde)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t j : ℕ} (ht : 1 ≤ t) (hj : j + 1 ≤ T - (t + 1))
    (hrate : ∀ s, t ≤ s → cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (hval : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (j + 1) ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j) :
    horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefAt P b₁ (t + 1)) (j + 1) ≤
      horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefAt P b₁ (t + 1)) j := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega),
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)] at hval
  rw [horizonOutcomeValue_def P pIC d c cTilde T (t + 1) _ hj,
    horizonOutcomeValue_def P pIC d c cTilde T (t + 1) _ (by omega)]
  exact outcomeValueRec_ge_succ_time hP pIC d c cTilde hb₁.nonneg hcTilde hNR hNR_IC ht hrate j
    hval

/-- Repaired finite-horizon time-propagation lemma in $(\alpha_d, \alpha_c, \tilde{c})$ form:
under $d = \alpha_d \tilde{c}$, $c = \alpha_c \tilde{c}$, $\tilde{c} \ge 0$, and the aligned
rate-increment inequality $\alpha_d (P[(dr)]^{s+2} - P[(dr)]^{s+1}) +
\alpha_c (P[(cr)]^{s+2} - P[(cr)]^{s+1}) \ge P[(cr)|(i)]^{s+1} - P[(cr)|(i)]^s$, preference of
$\sigma^t_j$ over $\sigma^t_{j+1}$ propagates to $\sigma^{t+1}_j$ over $\sigma^{t+1}_{j+1}$. -/
theorem lemma_timeincAlt {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) {d c cTilde α_d α_c : ℝ}
    (hcTilde : 0 ≤ cTilde) (hd : d = α_d * cTilde) (hc : c = α_c * cTilde)
    {b₁ : OpState → ℝ} (hb₁ : ProbabilityTheory.IsProbDist b₁)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t j : ℕ} (ht : 1 ≤ t) (hj : j + 1 ≤ T - (t + 1))
    (hrate : ∀ s, t ≤ s → obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s ≤
      α_d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        α_c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (hval : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (j + 1) ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j) :
    horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefAt P b₁ (t + 1)) (j + 1) ≤
      horizonOutcomeValue P pIC d c cTilde T (t + 1) (beliefAt P b₁ (t + 1)) j :=
  lemma_timeincAlt_direct hP pIC d c cTilde hb₁ hcTilde hNR hNR_IC ht hj
    (fun _ hs ↦ rate_of_alpha P pIC b₁ hcTilde hd hc (hrate _ hs)) hval

/-- Repaired wait-step antitonicity on `outcomeValueRec`: if immediate inspection $(i)$ dominates
one-step waiting $(ni, i)$ at period $t \ge 1$, then `outcomeValueRec` is antitone across all wait
lengths $j \in \mathbb{N}$ at period $t$. -/
theorem outcomeValueRec_antitone_waitSteps {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ∀ S, 0 ≤ b₁ S) (hcTilde : 0 ≤ cTilde) (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {t : ℕ} (ht : 1 ≤ t)
    (hrate : ∀ s, t ≤ s → cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (h0 : outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) 1 ≤
      outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) 0) :
    ∀ j : ℕ, outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) (j + 1) ≤
      outcomeValueRec P pIC d c cTilde (beliefAt P b₁ t) j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hnext :=
      outcomeValueRec_ge_succ_time hP pIC d c cTilde hb₁ hcTilde hNR hNR_IC ht hrate j ih
    rw [outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ ht (j + 1),
      outcomeValueRec_succ_beliefAt P pIC d c cTilde b₁ ht j]
    linarith [mul_le_mul_of_nonneg_left hnext (obsProbNR_nonneg hP hb₁ (t + 1))]

/-- Direct `(d, c, cTilde)` finite-horizon version of repaired wait-step monotonicity: if
$V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$ at $t \ge 1$, then $V^t(b^t, \sigma^t_j) \ge
V^t(b^t, \sigma^t_{j+1})$ for all $j$ with $j + 1 \le T - t$. -/
theorem theorem_niiAlt_direct {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ProbabilityTheory.IsProbDist b₁) (hcTilde : 0 ≤ cTilde)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hrate : ∀ s, t ≤ s → cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (h0 : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 0) {j : ℕ} (hj : j + 1 ≤ T - t) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (j + 1) ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega),
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)] at h0
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ hj,
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)]
  exact outcomeValueRec_antitone_waitSteps hP pIC d c cTilde hb₁.nonneg hcTilde hNR hNR_IC ht
    hrate h0 j

/-- Repaired finite-horizon wait-step monotonicity theorem in $(\alpha_d, \alpha_c, \tilde{c})$
form: under the aligned rate-increment inequality, if $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$ at
$t \ge 1$, then $V^t(b^t, \sigma^t_j) \ge V^t(b^t, \sigma^t_{j+1})$ for all admissible wait steps
$j$ with $j + 1 \le T - t$ (in particular all $1 \le j$ with $j + 1 \le T - t$). -/
theorem theorem_niiAlt {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) {d c cTilde α_d α_c : ℝ}
    (hcTilde : 0 ≤ cTilde) (hd : d = α_d * cTilde) (hc : c = α_c * cTilde)
    {b₁ : OpState → ℝ} (hb₁ : ProbabilityTheory.IsProbDist b₁)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hrate : ∀ s, t ≤ s → obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s ≤
      α_d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        α_c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (h0 : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 0) {j : ℕ} (hj : j + 1 ≤ T - t) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) (j + 1) ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j :=
  theorem_niiAlt_direct hP pIC d c cTilde hb₁ hcTilde hNR hNR_IC ht
    (fun _ hs ↦ rate_of_alpha P pIC b₁ hcTilde hd hc (hrate _ hs)) h0 hj

/-- Direct `(d, c, cTilde)` repaired one-step lookahead dominance corollary: if
$V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$, then $V^t(b^t, (ni, i)) \ge V^t(b^t, \sigma^t_j)$ for all
$2 \le j \le T - t$. -/
theorem corollary_niiAlt_direct {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) (d c cTilde : ℝ) {b₁ : OpState → ℝ}
    (hb₁ : ProbabilityTheory.IsProbDist b₁) (hcTilde : 0 ≤ cTilde)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hrate : ∀ s, t ≤ s → cTilde * (obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s) ≤
      d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (h0 : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 0)
    {j : ℕ} (hj₁ : 2 ≤ j) (hj₂ : j ≤ T - t) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega),
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)] at h0
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ hj₂,
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)]
  exact antitone_nat_of_succ_le
    (outcomeValueRec_antitone_waitSteps hP pIC d c cTilde hb₁.nonneg hcTilde hNR hNR_IC ht hrate
      h0) (by omega)

/-- Repaired finite-horizon one-step lookahead dominance corollary in $(\alpha_d, \alpha_c,
\tilde{c})$ form: if $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$, then
$V^t(b^t, (ni, i)) \ge V^t(b^t, \sigma^t_j)$ for all $2 \le j \le T - t$. -/
theorem corollary_niiAlt {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) {d c cTilde α_d α_c : ℝ}
    (hcTilde : 0 ≤ cTilde) (hd : d = α_d * cTilde) (hc : c = α_c * cTilde)
    {b₁ : OpState → ℝ} (hb₁ : ProbabilityTheory.IsProbDist b₁)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t : ℕ} (ht : 1 ≤ t)
    (hrate : ∀ s, t ≤ s → obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s ≤
      α_d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        α_c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (h0 : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 0)
    {j : ℕ} (hj₁ : 2 ≤ j) (hj₂ : j ≤ T - t) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 :=
  corollary_niiAlt_direct hP pIC d c cTilde hb₁ hcTilde hNR hNR_IC ht
    (fun _ hs ↦ rate_of_alpha P pIC b₁ hcTilde hd hc (hrate _ hs)) h0 hj₁ hj₂

/-- Global optimality of immediate inspection $(i)$ over all admissible wait lengths
$j \le T - t$ once $V^t(b^t, (i)) \ge V^t(b^t, (ni, i))$ holds at $1 \le t < T$. -/
theorem corollary_niiAlt_zero {P : Matrix FacilityState FacilityState ℝ}
    (hP : IsDegradationMatrix P) (pIC : OpState → ℝ) {d c cTilde α_d α_c : ℝ}
    (hcTilde : 0 ≤ cTilde) (hd : d = α_d * cTilde) (hc : c = α_c * cTilde)
    {b₁ : OpState → ℝ} (hb₁ : ProbabilityTheory.IsProbDist b₁)
    (hNR : AntitoneOn (obsProbNR P b₁) (Set.Ici 2))
    (hNR_IC : MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2))
    {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < T)
    (hrate : ∀ s, t ≤ s → obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s ≤
      α_d * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
        α_c * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1)))
    (h0 : horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 1 ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 0) {j : ℕ} (hj : j ≤ T - t) :
    horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) j ≤
      horizonOutcomeValue P pIC d c cTilde T t (beliefAt P b₁ t) 0 := by
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega),
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)] at h0
  rw [horizonOutcomeValue_def P pIC d c cTilde T t _ hj,
    horizonOutcomeValue_def P pIC d c cTilde T t _ (by omega)]
  exact antitone_nat_of_succ_le
    (outcomeValueRec_antitone_waitSteps hP pIC d c cTilde hb₁.nonneg hcTilde hNR hNR_IC ht₁
      (fun _ hs ↦ rate_of_alpha P pIC b₁ hcTilde hd hc (hrate _ hs)) h0) (Nat.zero_le j)

/-- Non-degenerate interior-optimum ($t^* = 2$) witness demonstrating joint consistency of all
hypotheses of the repaired `lemma_timeincAlt`, `theorem_niiAlt`, and `corollary_niiAlt` on a
genuine 7-state POMDP (`errataMatrix`, `errataPIC`, $\tilde{c} = 1$, $c = 10$, $d = 20$): waiting
is strictly preferred at $t = 1$ (`11/10 > 1`), while immediate inspection becomes optimal at
$t = 2$ (`1/10 > 9/200`) and dominates all multi-step conditional plans. -/
theorem exists_repaired_niiAlt_witness :
    ∃ (P : Matrix FacilityState FacilityState ℝ) (pIC b₁ : OpState → ℝ),
      IsDegradationMatrix P ∧ IsInspectionClosureProb pIC ∧ ProbabilityTheory.IsProbDist b₁ ∧
      AntitoneOn (obsProbNR P b₁) (Set.Ici 2) ∧
      MonotoneOn (fun s ↦ obsProbNR P b₁ s * obsProbCRGivenI P pIC b₁ s) (Set.Ici 2) ∧
      (∀ s, 1 ≤ s →
        obsProbCRGivenI P pIC b₁ (s + 1) - obsProbCRGivenI P pIC b₁ s ≤
          20 * (obsProbDR P b₁ (s + 2) - obsProbDR P b₁ (s + 1)) +
            10 * (obsProbCR P b₁ (s + 2) - obsProbCR P b₁ (s + 1))) ∧
      horizonOutcomeValue P pIC 20 10 1 5 1 (beliefAt P b₁ 1) 0 <
        horizonOutcomeValue P pIC 20 10 1 5 1 (beliefAt P b₁ 1) 1 ∧
      horizonOutcomeValue P pIC 20 10 1 5 2 (beliefAt P b₁ 2) 1 <
        horizonOutcomeValue P pIC 20 10 1 5 2 (beliefAt P b₁ 2) 0 ∧
      (∀ j, 2 ≤ j → j ≤ 5 - 2 →
        horizonOutcomeValue P pIC 20 10 1 5 2 (beliefAt P b₁ 2) j ≤
          horizonOutcomeValue P pIC 20 10 1 5 2 (beliefAt P b₁ 2) 1) := by
  have hrate : ∀ s, 1 ≤ s →
      obsProbCRGivenI errataMatrix errataPIC initialOpBelief (s + 1) -
          obsProbCRGivenI errataMatrix errataPIC initialOpBelief s ≤
        20 * (obsProbDR errataMatrix initialOpBelief (s + 2) -
            obsProbDR errataMatrix initialOpBelief (s + 1)) +
          10 * (obsProbCR errataMatrix initialOpBelief (s + 2) -
            obsProbCR errataMatrix initialOpBelief (s + 1)) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rw [errata_obsProbCRGivenI_eq le_rfl, errata_obsProbCRGivenI_one,
        errata_obsProbDR_succ le_rfl, errata_obsProbDR_two, errata_obsProbCR_eq_zero,
        errata_obsProbCR_eq_zero, errataV_two]; norm_num
    · have hs2 : 2 ≤ s := by omega
      rw [errata_obsProbCRGivenI_eq (by omega), errata_obsProbCRGivenI_eq hs2,
        errata_obsProbDR_succ (by omega), errata_obsProbDR_succ hs2,
        errata_obsProbCR_eq_zero, errata_obsProbCR_eq_zero]
      linarith [errataV_succ_lt hs2]
  have hv20 : horizonOutcomeValue errataMatrix errataPIC 20 10 1 5 2
      (beliefAt errataMatrix initialOpBelief 2) 0 = 1 / 10 := by
    rw [horizonOutcomeValue_zero, ← obsProbCRGivenI_def, errata_obsProbCRGivenI_eq le_rfl,
      errataV_two]; norm_num
  have hv21 : horizonOutcomeValue errataMatrix errataPIC 20 10 1 5 2
      (beliefAt errataMatrix initialOpBelief 2) 1 = 9 / 200 := by
    rw [horizonOutcomeValue_succ_beliefAt errataMatrix errataPIC 20 10 1 initialOpBelief
        (by omega) (by omega), horizonOutcomeValue_zero, ← obsProbCRGivenI_def,
      errata_obsProbDR_succ le_rfl, errata_obsProbCR_eq_zero, errata_obsProbNR_succ le_rfl,
      errata_obsProbCRGivenI_eq (by omega), errataV_two, errataV_three]; norm_num
  have hv10 : horizonOutcomeValue errataMatrix errataPIC 20 10 1 5 1
      (beliefAt errataMatrix initialOpBelief 1) 0 = 1 := by
    rw [horizonOutcomeValue_zero, ← obsProbCRGivenI_def, errata_obsProbCRGivenI_one]; norm_num
  have hv11 : horizonOutcomeValue errataMatrix errataPIC 20 10 1 5 1
      (beliefAt errataMatrix initialOpBelief 1) 1 = 11 / 10 := by
    rw [horizonOutcomeValue_succ_beliefAt errataMatrix errataPIC 20 10 1 initialOpBelief
        le_rfl (by omega), errata_obsProbDR_two, errata_obsProbCR_eq_zero,
      errata_obsProbNR_two, hv20]; norm_num
  refine ⟨errataMatrix, errataPIC, initialOpBelief, isDegradationMatrix_errataMatrix,
    isInspectionClosureProb_errataPIC, isProbDist_initialOpBelief, errata_antitoneOn_obsProbNR,
    errata_monotoneOn_obsProbNR_mul_obsProbCRGivenI, hrate, by linarith, by linarith, ?_⟩
  intro j hj1 hj2
  exact corollary_niiAlt isDegradationMatrix_errataMatrix errataPIC (α_d := 20) (α_c := 10)
    (by norm_num) (by norm_num) (by norm_num) isProbDist_initialOpBelief
    errata_antitoneOn_obsProbNR errata_monotoneOn_obsProbNR_mul_obsProbCRGivenI
    (by omega) (fun s hs ↦ hrate s (by omega)) (by linarith) hj1 hj2

end Papers.arxiv_2310_15146
