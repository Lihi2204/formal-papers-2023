module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky

/-!
# Formula Construction and Profile Semantics for `SharedSynth(FO^2[~])`

This module defines the `FO^2[~]` shared-process reduction `redShared` from two-counter Minsky
machine halting (used in Theorem 5, `th:twomixed`, `main.tex:854-879`), proves syntactic fragment
membership (`IsFOtwoeq`) and primitive recursiveness (`Primrec redShared`), and establishes an
exact equivalence between `w.Models (phiShared M)` and a pure 2-capped action-count profile
predicate `ProfWin M (sharedProfile w)`.

## Main definitions

* `Papers.arxiv_2307_04499.phiShared`: the `FO^2[~]` shared-process specification for `M`.
* `Papers.arxiv_2307_04499.redShared`: the reduction `MinskyMachine → SynthInst`.
* `Papers.arxiv_2307_04499.SharedProfile`: 2-capped per-process action-count profile.
* `Papers.arxiv_2307_04499.sharedProfile`: profile extracted from a shared data word.

## Main results

* `Papers.arxiv_2307_04499.redShared_isFOtwoeq`: syntactic membership in `FO^2[~]`.
* `Papers.arxiv_2307_04499.primrec_redShared`: primitive recursiveness of `redShared`.
* `Papers.arxiv_2307_04499.realize_phiShared_iff`: exact profile characterization of
  `w.Models (phiShared M)`.
* `Papers.arxiv_2307_04499.sharedProfile_stabilizes`: every finite or infinite word attains its
  full 2-capped profile on a finite prefix.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Action indices and 2-variable counting gadgets -/

/-- Number of System actions in `redShared M`: `Q` states, `T` transitions, `s_ack`, `s_fin`,
and split counter actions `a1_0, a2_0, a1_1, a2_1`. -/
abbrev shAS (M : MinskyMachine) : ℕ := M.numStates + M.trans.length + 6

/-- System action index for `s_ack`. -/
abbrev shSAck (M : MinskyMachine) : ℕ := M.numStates + M.trans.length + 0

/-- System action index for `s_fin`. -/
abbrev shSFin (M : MinskyMachine) : ℕ := M.numStates + M.trans.length + 1

/-- System action index for `a1_c` (`c = false` is counter 0, `c = true` is counter 1). -/
abbrev shA1 (M : MinskyMachine) (c : Bool) : ℕ :=
  M.numStates + M.trans.length + if c then 4 else 2

/-- System action index for `a2_c`. -/
abbrev shA2 (M : MinskyMachine) (c : Bool) : ℕ :=
  M.numStates + M.trans.length + if c then 5 else 3

/-- Environment action index for `e_st`. -/
abbrev shESt : ℕ := 0
/-- Environment action index for `e_tr`. -/
abbrev shETr : ℕ := 1
/-- Environment action index for `e_ack`. -/
abbrev shEAck : ℕ := 2
/-- Environment action index for `e_fin`. -/
abbrev shEFin : ℕ := 3

/-- Environment action index for `b1_c`. -/
abbrev shB1 (c : Bool) : ℕ := if c then 6 else 4

/-- Environment action index for `b2_c`. -/
abbrev shB2 (c : Bool) : ℕ := if c then 7 else 5

/-- Formula asserting that process variable `v` has at least 1 occurrence of System action `a`. -/
@[expose]
def shGe1S (a v : ℕ) : RawFormula :=
  RawFormula.ex (1 - v) ((fSim v (1 - v)).conj (fActS a (1 - v)))

/-- Formula asserting that process variable `v` has at least 2 occurrences of System action `a`. -/
@[expose]
def shGe2S (a v : ℕ) : RawFormula :=
  RawFormula.ex (1 - v) ((fSim v (1 - v)).conj
    ((fActS a (1 - v)).conj
      (RawFormula.ex v ((fSim v (1 - v)).conj (((RawFormula.equal v (1 - v)).neg).conj
        (fActS a v))))))

/-- Formula asserting that process variable `v` has at least 1 occurrence of Env action `b`. -/
@[expose]
def shGe1E (b v : ℕ) : RawFormula :=
  RawFormula.ex (1 - v) ((fSim v (1 - v)).conj (fActE b (1 - v)))

/-- Formula asserting that process variable `v` has at least 2 occurrences of Env action `b`. -/
@[expose]
def shGe2E (b v : ℕ) : RawFormula :=
  RawFormula.ex (1 - v) ((fSim v (1 - v)).conj
    ((fActE b (1 - v)).conj
      (RawFormula.ex v ((fSim v (1 - v)).conj (((RawFormula.equal v (1 - v)).neg).conj
        (fActE b v))))))

/-- Formula asserting that process variable `v` has 2-capped count `m` for System action `a`. -/
@[expose]
def shCntS (a : ℕ) (m : Fin 3) (v : ℕ) : RawFormula :=
  match m.val with
  | 0 => (shGe1S a v).neg
  | 1 => (shGe1S a v).conj (shGe2S a v).neg
  | _ => shGe2S a v

/-- Formula asserting that process variable `v` has 2-capped count `m ∈ {0, 1, 2}` for Env `b`. -/
@[expose]
def shCntE (b : ℕ) (m : Fin 3) (v : ℕ) : RawFormula :=
  match m.val with
  | 0 => (shGe1E b v).neg
  | 1 => (shGe1E b v).conj (shGe2E b v).neg
  | _ => shGe2E b v

/-- Formula asserting there exists a shared process satisfying 1-variable predicate `P`. -/
@[expose]
def shExists (P : ℕ → RawFormula) : RawFormula :=
  RawFormula.ex 0 ((fProcSE 0).conj (P 0))

/-- Formula asserting at most one shared process satisfies 1-variable predicate `P`. -/
@[expose]
def shAtMostOne (P : ℕ → RawFormula) : RawFormula :=
  (RawFormula.ex 0 ((fProcSE 0).conj ((P 0).conj
    (RawFormula.ex 1 ((fProcSE 1).conj (((RawFormula.equal 0 1).neg).conj (P 1))))))).neg

/-! ### Per-process counter and control formulas -/

/-- Exact 2-capped counter-`c` tuple `(x1, y1, x2, y2)` on process `v`. -/
@[expose]
def shCntState (M : MinskyMachine) (c : Bool) (x1 y1 x2 y2 : Fin 3) (v : ℕ) : RawFormula :=
  ((shCntS (shA1 M c) x1 v).conj (shCntE (shB1 c) y1 v)).conj
    ((shCntS (shA2 M c) x2 v).conj (shCntE (shB2 c) y2 v))

/-- Counter `c` ladder state `INC1 (1, 0, 0, 0)`. -/
@[expose]
def shINC1 (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 1 0 0 0 v
/-- Counter `c` ladder state `INC2 (1, 1, 0, 0)`. -/
@[expose]
def shINC2 (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 1 1 0 0 v
/-- Counter `c` ladder state `INC3 (1, 1, 1, 0)`. -/
@[expose]
def shINC3 (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 1 1 1 0 v
/-- Counter `c` ladder state `ONE (1, 1, 1, 1)`. -/
@[expose]
def shONE (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 1 1 1 1 v
/-- Counter `c` ladder state `DEC1 (2+, 1, 1, 1)`. -/
@[expose]
def shDEC1 (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 2 1 1 1 v
/-- Counter `c` ladder state `DEC2 (2+, 2+, 1, 1)`. -/
@[expose]
def shDEC2 (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 2 2 1 1 v
/-- Counter `c` ladder state `DEC3 (2+, 2+, 2+, 1)`. -/
@[expose]
def shDEC3 (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula := shCntState M c 2 2 2 1 v

/-- Mid-increment state (`INC1`, `INC2`, or `INC3`) on counter `c`. -/
@[expose]
def shMidInc (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula :=
  ((shINC1 M c v).disj (shINC2 M c v)).disj (shINC3 M c v)

/-- Mid-decrement state (`DEC1`, `DEC2`, or `DEC3`) on counter `c`. -/
@[expose]
def shMidDec (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula :=
  ((shDEC1 M c v).disj (shDEC2 M c v)).disj (shDEC3 M c v)

/-- Any intermediate counter state (`INC1..3` or `DEC1..3` on either counter). -/
@[expose]
def shMidAny (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shMidInc M false v).disj (shMidInc M true v)).disj
    ((shMidDec M false v).disj (shMidDec M true v))

/-- Local System error on counter `c` of process `v`. -/
@[expose]
def shLocalSCnt (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula :=
  (((shGe2S (shA1 M c) v).conj (shGe1E (shB2 c) v).neg).disj
    ((shGe1S (shA2 M c) v).conj (shGe1E (shB1 c) v).neg)).disj
    ((shGe2S (shA2 M c) v).conj (shGe2E (shB1 c) v).neg)

/-- Local Environment error on counter `c` of process `v`. -/
@[expose]
def shLocalECnt (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula :=
  (((shGe1E (shB1 c) v).conj (shGe1S (shA1 M c) v).neg).disj
    ((shGe2E (shB1 c) v).conj (shGe2S (shA1 M c) v).neg)).disj
    (((shGe1E (shB2 c) v).conj (shGe1S (shA2 M c) v).neg).disj
      ((shGe2E (shB2 c) v).conj (shGe2S (shA2 M c) v).neg))

/-- Process `v` has some System state action `s_st q`. -/
@[expose]
def shHasSt (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.numStates).map fun q => shGe1S q v)

/-- Process `v` has some System transition action `s_tr k`. -/
@[expose]
def shHasTr (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k => shGe1S (M.numStates + k) v)

/-- Process `v` has some System transition performing counter op `op`. -/
@[expose]
def shHasTrOp (M : MinskyMachine) (op : MinskyOp) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => if t.op = op then shGe1S (M.numStates + k) v else .falsum
    | none => .falsum)

/-- Process `v` has some System transition performing an increment or decrement. -/
@[expose]
def shHasTrIncDec (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shHasTrOp M (.inc false) v).disj (shHasTrOp M (.inc true) v)).disj
    ((shHasTrOp M (.dec false) v).disj (shHasTrOp M (.dec true) v))

/-- Process `v` has some System transition performing a zero-test. -/
@[expose]
def shHasTrZero (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shHasTrOp M (.zero false) v).disj (shHasTrOp M (.zero true) v)

/-- Process `v` has at least one System control action. -/
@[expose]
def shHasSysCtrl (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shHasSt M v).disj (shHasTr M v)).disj ((shGe1S (shSAck M) v).disj (shGe1S (shSFin M) v))

/-- Process `v` has at least one Environment control action. -/
@[expose]
def shHasEnvCtrl (v : ℕ) : RawFormula :=
  ((shGe1E shESt v).disj (shGe1E shETr v)).disj ((shGe1E shEAck v).disj (shGe1E shEFin v))

/-- Process `v` has at least one System counter-`c` action. -/
@[expose]
def shHasSysCnt (M : MinskyMachine) (c : Bool) (v : ℕ) : RawFormula :=
  (shGe1S (shA1 M c) v).disj (shGe1S (shA2 M c) v)

/-- Process `v` has at least one Environment counter-`c` action. -/
@[expose]
def shHasEnvCnt (c : Bool) (v : ℕ) : RawFormula :=
  (shGe1E (shB1 c) v).disj (shGe1E (shB2 c) v)

/-- Local System role-mixing error on process `v`. -/
@[expose]
def shLocalSMix (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (((shHasSysCtrl M v).conj (shHasSysCnt M false v)).disj
    ((shHasSysCtrl M v).conj (shHasSysCnt M true v))).disj
    ((shHasSysCnt M false v).conj (shHasSysCnt M true v))

/-- Local Environment role-mixing error on process `v`. -/
@[expose]
def shLocalEMix (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (((shHasEnvCtrl v).conj (shHasSysCtrl M v).neg).disj
    ((shHasEnvCnt false v).conj (shHasSysCnt M false v).neg)).disj
    ((shHasEnvCnt true v).conj (shHasSysCnt M true v).neg)

/-- Process `v` has two distinct System state actions. -/
@[expose]
def shTwoStates (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.numStates).map fun q1 =>
    bigDisj ((List.range M.numStates).map fun q2 =>
      if q1 = q2 then .falsum else (shGe1S q1 v).conj (shGe1S q2 v)))

/-- Process `v` has two distinct System transition actions. -/
@[expose]
def shTwoTrans (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k1 =>
    bigDisj ((List.range M.trans.length).map fun k2 =>
      if k1 = k2 then .falsum
      else (shGe1S (M.numStates + k1) v).conj (shGe1S (M.numStates + k2) v)))

/-- Process `v` has a transition without matching source state or without `e_st`. -/
@[expose]
def shBadTrOnCtrl (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => (shGe1S (M.numStates + k) v).conj ((shGe1S t.src v).neg.disj (shGe1E shESt v).neg)
    | none => .falsum)

/-- Local System control-protocol violation on process `v`. -/
@[expose]
def shLocalSCtrl (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj
    [ shTwoStates M v,
      shTwoTrans M v,
      shBadTrOnCtrl M v,
      (shGe1S (shSAck M) v).conj ((shHasTr M v).neg.disj (shGe1E shETr v).neg),
      (shGe1S (shSFin M) v).conj ((shGe1S (shSAck M) v).neg.disj (shGe1E shEAck v).neg) ]

/-- Local Environment control-protocol violation on process `v`. -/
@[expose]
def shLocalECtrl (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj
    [ (shGe1E shESt v).conj (shHasSt M v).neg,
      (shGe1E shETr v).conj (shHasTr M v).neg,
      (shGe1E shEAck v).conj (shGe1S (shSAck M) v).neg,
      (shGe1E shEFin v).conj (shGe1S (shSFin M) v).neg ]

/-- Control phase `C1` (`st`, no `e_st`). -/
@[expose]
def shC1 (M : MinskyMachine) (v : ℕ) : RawFormula := (shHasSt M v).conj (shGe1E shESt v).neg
/-- Control phase `C2` (`st`, `e_st`, no `tr`). -/
@[expose]
def shC2 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shHasSt M v).conj (shGe1E shESt v)).conj (shHasTr M v).neg
/-- Control phase `C3` (`tr`, no `e_tr`). -/
@[expose]
def shC3 (M : MinskyMachine) (v : ℕ) : RawFormula := (shHasTr M v).conj (shGe1E shETr v).neg
/-- Control phase `C4` (`e_tr`, no `s_ack`). -/
@[expose]
def shC4 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shGe1E shETr v).conj (shGe1S (shSAck M) v).neg
/-- Control phase `C5` (`s_ack`, no `e_ack`). -/
@[expose]
def shC5 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shGe1S (shSAck M) v).conj (shGe1E shEAck v).neg
/-- Control phase `C6` (`e_ack`, no `s_fin`). -/
@[expose]
def shC6 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shGe1E shEAck v).conj (shGe1S (shSFin M) v).neg
/-- Control phase `C7` (`s_fin`, no `e_fin`). -/
@[expose]
def shC7 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shGe1S (shSFin M) v).conj (shGe1E shEFin v).neg
/-- Control phase `C8` (retired: `e_fin` present). -/
@[expose]
def shC8 (v : ℕ) : RawFormula := shGe1E shEFin v
/-- Active control process (`HasSysCtrl ∧ ¬ e_fin`). -/
@[expose]
def shActiveCtrl (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shHasSysCtrl M v).conj (shGe1E shEFin v).neg
/-- Active non-`C7` control process (`HasSysCtrl ∧ ¬ s_fin`). -/
@[expose]
def shActiveNonC7 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shHasSysCtrl M v).conj (shGe1S (shSFin M) v).neg
/-- Control phase `C1` or `C2` (`st ∧ ¬ tr`). -/
@[expose]
def shC12 (M : MinskyMachine) (v : ℕ) : RawFormula := (shHasSt M v).conj (shHasTr M v).neg
/-- Control phase `C3..C6` (`tr ∧ ¬ s_fin`). -/
@[expose]
def shC36 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shHasTr M v).conj (shGe1S (shSFin M) v).neg
/-- Control phase `C3..C7` (`tr ∧ ¬ e_fin`). -/
@[expose]
def shC37 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (shHasTr M v).conj (shGe1E shEFin v).neg

/-! ### Global `E_ERROR`, `S_ERROR`, `E_TURN`, `HALTED`, and `phiShared` -/

/-- Any `INC2` or `DEC2` counter process. -/
@[expose]
def shIs2 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shINC2 M false v).disj (shINC2 M true v)).disj ((shDEC2 M false v).disj (shDEC2 M true v))

/-- Any `INC1` or `DEC1` counter process. -/
@[expose]
def shIs1 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shINC1 M false v).disj (shINC1 M true v)).disj ((shDEC1 M false v).disj (shDEC1 M true v))

/-- Any `INC3` or `DEC3` counter process. -/
@[expose]
def shIs3 (M : MinskyMachine) (v : ℕ) : RawFormula :=
  ((shINC3 M false v).disj (shINC3 M true v)).disj ((shDEC3 M false v).disj (shDEC3 M true v))

/-- Environment violation formula (monotone under all Environment moves). -/
@[expose]
def shEError (M : MinskyMachine) : RawFormula :=
  bigDisj
    [ shExists fun v => ((shLocalEMix M v).disj (shLocalECtrl M v)).disj
        ((shLocalECnt M false v).disj (shLocalECnt M true v)),
      (shExists shC8).conj (shExists (shActiveCtrl M)).neg,
      (shExists fun v => (shC4 M v).conj (shHasTrIncDec M v)).conj (shExists (shMidAny M)).neg,
      (shExists fun v => (shC3 M v).disj (shC4 M v)).conj (shExists (shIs2 M)),
      (shExists (shC6 M)).conj (shExists fun v => (shIs1 M v).disj (shIs2 M v)),
      (shExists fun v => ((shC5 M v).disj (shC6 M v)).conj (shHasTrIncDec M v)).conj
        (shExists (shMidAny M)).neg ]

/-- System handover target mismatch between `C7` and `C12`. -/
@[expose]
def shBadHandover (M : MinskyMachine) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t =>
      (shExists fun v => (shC7 M v).conj (shGe1S (M.numStates + k) v)).conj
        (shExists fun v => (shC12 M v).conj (shGe1S t.dst v).neg)
    | none => .falsum)

/-- System counter/operation mismatch while in `C3..C7`. -/
@[expose]
def shBadMidOp (M : MinskyMachine) : RawFormula :=
  bigDisj
    [ (shExists fun v => (shC37 M v).conj (shHasTrOp M (.zero false) v)).conj
        ((shExists (shMidAny M)).disj (shExists (shONE M false))),
      (shExists fun v => (shC37 M v).conj (shHasTrOp M (.zero true) v)).conj
        ((shExists (shMidAny M)).disj (shExists (shONE M true))),
      (shExists fun v => (shC37 M v).conj (shHasTrOp M (.inc false) v)).conj
        (shExists fun v => (shMidInc M true v).disj
          ((shMidDec M false v).disj (shMidDec M true v))),
      (shExists fun v => (shC37 M v).conj (shHasTrOp M (.inc true) v)).conj
        (shExists fun v => (shMidInc M false v).disj
          ((shMidDec M false v).disj (shMidDec M true v))),
      (shExists fun v => (shC37 M v).conj (shHasTrOp M (.dec false) v)).conj
        (shExists fun v => (shMidDec M true v).disj
          ((shMidInc M false v).disj (shMidInc M true v))),
      (shExists fun v => (shC37 M v).conj (shHasTrOp M (.dec true) v)).conj
        (shExists fun v => (shMidDec M false v).disj
          ((shMidInc M false v).disj (shMidInc M true v))) ]

/-- System violation formula. -/
@[expose]
def shSError (M : MinskyMachine) : RawFormula :=
  bigDisj
    [ shExists fun v => ((shLocalSMix M v).disj (shLocalSCtrl M v)).disj
        ((shLocalSCnt M false v).disj (shLocalSCnt M true v)),
      (shAtMostOne (shActiveNonC7 M)).neg,
      (shAtMostOne (shC7 M)).neg,
      (shExists (shC7 M)).conj (shExists (shC36 M)),
      ((shExists (shC7 M)).conj (shExists (shC12 M))).conj (shExists (shMidAny M)),
      shBadHandover M,
      (((shExists shC8).neg).conj (shExists (shC7 M)).neg).conj
        (shExists fun v => (shC12 M v).conj (shGe1S M.initState v).neg),
      (shAtMostOne (shMidAny M)).neg,
      ((shExists (shMidAny M)).conj (shExists (shC37 M)).neg).conj
        ((shExists (shActiveCtrl M)).disj (shExists shC8).neg),
      shBadMidOp M,
      (shExists (shC7 M)).conj (shExists fun v => (shIs1 M v).disj (shIs2 M v)) ]

/-- Environment-turn formula: System wins if the play ends while Environment owes a move. -/
@[expose]
def shETurn (M : MinskyMachine) : RawFormula :=
  bigDisj
    [ shExists (shC1 M),
      (shExists (shC7 M)).conj (shExists (shC2 M)),
      shExists fun v => (shC3 M v).conj (shHasTrZero M v),
      (shExists fun v => (shC3 M v).conj (shHasTrIncDec M v)).conj (shExists (shIs1 M)),
      (shExists (shC5 M)).conj
        ((shExists fun v => (shC5 M v).conj (shHasTrZero M v)).disj
          (shExists fun v => (shIs1 M v).disj (shIs3 M v))),
      (shExists (shC7 M)).conj (shExists (shIs3 M)) ]

/-- Halted formula: `M` reached `M.haltState` in phase `C2`. -/
@[expose]
def shHalted (M : MinskyMachine) : RawFormula :=
  shExists fun v => (shC2 M v).conj (shGe1S M.haltState v)

/-- The `FO^2[~]` shared-process synthesis specification for Theorem 5. -/
@[expose]
def phiShared (M : MinskyMachine) : RawFormula :=
  (RawFormula.ex 0 (fProcSE 0)).conj
    ((shSError M).neg.conj ((shEError M).disj ((shETurn M).disj (shHalted M))))

/-- Reduction from two-counter Minsky machines to `SharedSynth(FO^2[~])`. -/
@[expose]
def redShared (M : MinskyMachine) : SynthInst := ((shAS M, 8), phiShared M)

/-! ### Definitional equation lemmas -/

theorem shAS_eq (M : MinskyMachine) : shAS M = M.numStates + M.trans.length + 6 := rfl

theorem shSAck_eq (M : MinskyMachine) : shSAck M = M.numStates + M.trans.length + 0 := rfl

theorem shSFin_eq (M : MinskyMachine) : shSFin M = M.numStates + M.trans.length + 1 := rfl

theorem shA1_eq (M : MinskyMachine) (c : Bool) :
    shA1 M c = M.numStates + M.trans.length + if c then 4 else 2 := rfl

theorem shA2_eq (M : MinskyMachine) (c : Bool) :
    shA2 M c = M.numStates + M.trans.length + if c then 5 else 3 := rfl

theorem shESt_eq : shESt = 0 := rfl

theorem shETr_eq : shETr = 1 := rfl

theorem shEAck_eq : shEAck = 2 := rfl

theorem shEFin_eq : shEFin = 3 := rfl

theorem shB1_eq (c : Bool) : shB1 c = if c then 6 else 4 := rfl

theorem shB2_eq (c : Bool) : shB2 c = if c then 7 else 5 := rfl

theorem shGe1S_eq (a v : ℕ) :
    shGe1S a v = RawFormula.ex (1 - v) ((fSim v (1 - v)).conj (fActS a (1 - v))) := rfl

theorem shGe2S_eq (a v : ℕ) :
    shGe2S a v =
    RawFormula.ex (1 - v) ((fSim v (1 - v)).conj
        ((fActS a (1 - v)).conj
          (RawFormula.ex v ((fSim v (1 - v)).conj (((RawFormula.equal v (1 - v)).neg).conj
            (fActS a v)))))) := rfl

theorem shGe1E_eq (b v : ℕ) :
    shGe1E b v = RawFormula.ex (1 - v) ((fSim v (1 - v)).conj (fActE b (1 - v))) := rfl

theorem shGe2E_eq (b v : ℕ) :
    shGe2E b v =
    RawFormula.ex (1 - v) ((fSim v (1 - v)).conj
        ((fActE b (1 - v)).conj
          (RawFormula.ex v ((fSim v (1 - v)).conj (((RawFormula.equal v (1 - v)).neg).conj
            (fActE b v)))))) := rfl

theorem shCntS_eq (a : ℕ) (m : Fin 3) (v : ℕ) :
    shCntS a m v =
    match m.val with
      | 0 => (shGe1S a v).neg
      | 1 => (shGe1S a v).conj (shGe2S a v).neg
      | _ => shGe2S a v := rfl

theorem shCntE_eq (b : ℕ) (m : Fin 3) (v : ℕ) :
    shCntE b m v =
    match m.val with
      | 0 => (shGe1E b v).neg
      | 1 => (shGe1E b v).conj (shGe2E b v).neg
      | _ => shGe2E b v := rfl

theorem shExists_eq (P : ℕ → RawFormula) :
    shExists P = RawFormula.ex 0 ((fProcSE 0).conj (P 0)) := rfl

theorem shAtMostOne_eq (P : ℕ → RawFormula) :
    shAtMostOne P =
    (RawFormula.ex 0 ((fProcSE 0).conj ((P 0).conj
        (RawFormula.ex 1 ((fProcSE 1).conj (((RawFormula.equal 0 1).neg).conj (P 1))))))).neg := rfl

theorem shCntState_eq (M : MinskyMachine) (c : Bool) (x1 y1 x2 y2 : Fin 3) (v : ℕ) :
    shCntState M c x1 y1 x2 y2 v =
    ((shCntS (shA1 M c) x1 v).conj (shCntE (shB1 c) y1 v)).conj
        ((shCntS (shA2 M c) x2 v).conj (shCntE (shB2 c) y2 v)) := rfl

theorem shINC1_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shINC1 M c v = shCntState M c 1 0 0 0 v := rfl

theorem shINC2_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shINC2 M c v = shCntState M c 1 1 0 0 v := rfl

theorem shINC3_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shINC3 M c v = shCntState M c 1 1 1 0 v := rfl

theorem shONE_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shONE M c v = shCntState M c 1 1 1 1 v := rfl

theorem shDEC1_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shDEC1 M c v = shCntState M c 2 1 1 1 v := rfl

theorem shDEC2_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shDEC2 M c v = shCntState M c 2 2 1 1 v := rfl

theorem shDEC3_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shDEC3 M c v = shCntState M c 2 2 2 1 v := rfl

theorem shMidInc_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shMidInc M c v = ((shINC1 M c v).disj (shINC2 M c v)).disj (shINC3 M c v) := rfl

theorem shMidDec_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shMidDec M c v = ((shDEC1 M c v).disj (shDEC2 M c v)).disj (shDEC3 M c v) := rfl

theorem shMidAny_eq (M : MinskyMachine) (v : ℕ) :
    shMidAny M v =
    ((shMidInc M false v).disj (shMidInc M true v)).disj
        ((shMidDec M false v).disj (shMidDec M true v)) := rfl

theorem shLocalSCnt_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shLocalSCnt M c v =
    (((shGe2S (shA1 M c) v).conj (shGe1E (shB2 c) v).neg).disj
        ((shGe1S (shA2 M c) v).conj (shGe1E (shB1 c) v).neg)).disj
        ((shGe2S (shA2 M c) v).conj (shGe2E (shB1 c) v).neg) := rfl

theorem shLocalECnt_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shLocalECnt M c v =
    (((shGe1E (shB1 c) v).conj (shGe1S (shA1 M c) v).neg).disj
        ((shGe2E (shB1 c) v).conj (shGe2S (shA1 M c) v).neg)).disj
        (((shGe1E (shB2 c) v).conj (shGe1S (shA2 M c) v).neg).disj
          ((shGe2E (shB2 c) v).conj (shGe2S (shA2 M c) v).neg)) := rfl

theorem shHasSt_eq (M : MinskyMachine) (v : ℕ) :
    shHasSt M v = bigDisj ((List.range M.numStates).map fun q => shGe1S q v) := rfl

theorem shHasTr_eq (M : MinskyMachine) (v : ℕ) :
    shHasTr M v =
    bigDisj ((List.range M.trans.length).map fun k => shGe1S (M.numStates + k) v) := rfl

theorem shHasTrOp_eq (M : MinskyMachine) (op : MinskyOp) (v : ℕ) :
    shHasTrOp M op v =
    bigDisj ((List.range M.trans.length).map fun k =>
        match M.trans[k]? with
        | some t => if t.op = op then shGe1S (M.numStates + k) v else .falsum
        | none => .falsum) := rfl

theorem shHasTrIncDec_eq (M : MinskyMachine) (v : ℕ) :
    shHasTrIncDec M v =
    ((shHasTrOp M (.inc false) v).disj (shHasTrOp M (.inc true) v)).disj
        ((shHasTrOp M (.dec false) v).disj (shHasTrOp M (.dec true) v)) := rfl

theorem shHasTrZero_eq (M : MinskyMachine) (v : ℕ) :
    shHasTrZero M v = (shHasTrOp M (.zero false) v).disj (shHasTrOp M (.zero true) v) := rfl

theorem shHasSysCtrl_eq (M : MinskyMachine) (v : ℕ) :
    shHasSysCtrl M v =
    ((shHasSt M v).disj (shHasTr M v)).disj
      ((shGe1S (shSAck M) v).disj (shGe1S (shSFin M) v)) := rfl

theorem shHasEnvCtrl_eq (v : ℕ) :
    shHasEnvCtrl v =
    ((shGe1E shESt v).disj (shGe1E shETr v)).disj ((shGe1E shEAck v).disj (shGe1E shEFin v)) := rfl

theorem shHasSysCnt_eq (M : MinskyMachine) (c : Bool) (v : ℕ) :
    shHasSysCnt M c v = (shGe1S (shA1 M c) v).disj (shGe1S (shA2 M c) v) := rfl

theorem shHasEnvCnt_eq (c : Bool) (v : ℕ) :
    shHasEnvCnt c v = (shGe1E (shB1 c) v).disj (shGe1E (shB2 c) v) := rfl

theorem shLocalSMix_eq (M : MinskyMachine) (v : ℕ) :
    shLocalSMix M v =
    (((shHasSysCtrl M v).conj (shHasSysCnt M false v)).disj
        ((shHasSysCtrl M v).conj (shHasSysCnt M true v))).disj
        ((shHasSysCnt M false v).conj (shHasSysCnt M true v)) := rfl

theorem shLocalEMix_eq (M : MinskyMachine) (v : ℕ) :
    shLocalEMix M v =
    (((shHasEnvCtrl v).conj (shHasSysCtrl M v).neg).disj
        ((shHasEnvCnt false v).conj (shHasSysCnt M false v).neg)).disj
        ((shHasEnvCnt true v).conj (shHasSysCnt M true v).neg) := rfl

theorem shTwoStates_eq (M : MinskyMachine) (v : ℕ) :
    shTwoStates M v =
    bigDisj ((List.range M.numStates).map fun q1 =>
        bigDisj ((List.range M.numStates).map fun q2 =>
          if q1 = q2 then .falsum else (shGe1S q1 v).conj (shGe1S q2 v))) := rfl

theorem shTwoTrans_eq (M : MinskyMachine) (v : ℕ) :
    shTwoTrans M v =
    bigDisj ((List.range M.trans.length).map fun k1 =>
        bigDisj ((List.range M.trans.length).map fun k2 =>
          if k1 = k2 then .falsum
          else (shGe1S (M.numStates + k1) v).conj (shGe1S (M.numStates + k2) v))) := rfl

theorem shBadTrOnCtrl_eq (M : MinskyMachine) (v : ℕ) :
    shBadTrOnCtrl M v =
    bigDisj ((List.range M.trans.length).map fun k =>
        match M.trans[k]? with
        | some t =>
          (shGe1S (M.numStates + k) v).conj ((shGe1S t.src v).neg.disj (shGe1E shESt v).neg)
        | none => .falsum) := rfl

theorem shLocalSCtrl_eq (M : MinskyMachine) (v : ℕ) :
    shLocalSCtrl M v =
    bigDisj
        [ shTwoStates M v,
          shTwoTrans M v,
          shBadTrOnCtrl M v,
          (shGe1S (shSAck M) v).conj ((shHasTr M v).neg.disj (shGe1E shETr v).neg),
          (shGe1S (shSFin M) v).conj ((shGe1S (shSAck M) v).neg.disj (shGe1E shEAck v).neg) ] := rfl

theorem shLocalECtrl_eq (M : MinskyMachine) (v : ℕ) :
    shLocalECtrl M v =
    bigDisj
        [ (shGe1E shESt v).conj (shHasSt M v).neg,
          (shGe1E shETr v).conj (shHasTr M v).neg,
          (shGe1E shEAck v).conj (shGe1S (shSAck M) v).neg,
          (shGe1E shEFin v).conj (shGe1S (shSFin M) v).neg ] := rfl

theorem shC1_eq (M : MinskyMachine) (v : ℕ) :
    shC1 M v = (shHasSt M v).conj (shGe1E shESt v).neg := rfl

theorem shC2_eq (M : MinskyMachine) (v : ℕ) :
    shC2 M v = ((shHasSt M v).conj (shGe1E shESt v)).conj (shHasTr M v).neg := rfl

theorem shC3_eq (M : MinskyMachine) (v : ℕ) :
    shC3 M v = (shHasTr M v).conj (shGe1E shETr v).neg := rfl

theorem shC4_eq (M : MinskyMachine) (v : ℕ) :
    shC4 M v = (shGe1E shETr v).conj (shGe1S (shSAck M) v).neg := rfl

theorem shC5_eq (M : MinskyMachine) (v : ℕ) :
    shC5 M v = (shGe1S (shSAck M) v).conj (shGe1E shEAck v).neg := rfl

theorem shC6_eq (M : MinskyMachine) (v : ℕ) :
    shC6 M v = (shGe1E shEAck v).conj (shGe1S (shSFin M) v).neg := rfl

theorem shC7_eq (M : MinskyMachine) (v : ℕ) :
    shC7 M v = (shGe1S (shSFin M) v).conj (shGe1E shEFin v).neg := rfl

theorem shC8_eq (v : ℕ) : shC8 v = shGe1E shEFin v := rfl

theorem shActiveCtrl_eq (M : MinskyMachine) (v : ℕ) :
    shActiveCtrl M v = (shHasSysCtrl M v).conj (shGe1E shEFin v).neg := rfl

theorem shActiveNonC7_eq (M : MinskyMachine) (v : ℕ) :
    shActiveNonC7 M v = (shHasSysCtrl M v).conj (shGe1S (shSFin M) v).neg := rfl

theorem shC12_eq (M : MinskyMachine) (v : ℕ) :
    shC12 M v = (shHasSt M v).conj (shHasTr M v).neg := rfl

theorem shC36_eq (M : MinskyMachine) (v : ℕ) :
    shC36 M v = (shHasTr M v).conj (shGe1S (shSFin M) v).neg := rfl

theorem shC37_eq (M : MinskyMachine) (v : ℕ) :
    shC37 M v = (shHasTr M v).conj (shGe1E shEFin v).neg := rfl

theorem shIs2_eq (M : MinskyMachine) (v : ℕ) :
    shIs2 M v =
    ((shINC2 M false v).disj (shINC2 M true v)).disj
      ((shDEC2 M false v).disj (shDEC2 M true v)) := rfl

theorem shIs1_eq (M : MinskyMachine) (v : ℕ) :
    shIs1 M v =
    ((shINC1 M false v).disj (shINC1 M true v)).disj
      ((shDEC1 M false v).disj (shDEC1 M true v)) := rfl

theorem shIs3_eq (M : MinskyMachine) (v : ℕ) :
    shIs3 M v =
    ((shINC3 M false v).disj (shINC3 M true v)).disj
      ((shDEC3 M false v).disj (shDEC3 M true v)) := rfl

theorem shEError_eq (M : MinskyMachine) :
    shEError M =
    bigDisj
        [ shExists fun v => ((shLocalEMix M v).disj (shLocalECtrl M v)).disj
            ((shLocalECnt M false v).disj (shLocalECnt M true v)),
          (shExists shC8).conj (shExists (shActiveCtrl M)).neg,
          (shExists fun v => (shC4 M v).conj (shHasTrIncDec M v)).conj (shExists (shMidAny M)).neg,
          (shExists fun v => (shC3 M v).disj (shC4 M v)).conj (shExists (shIs2 M)),
          (shExists (shC6 M)).conj (shExists fun v => (shIs1 M v).disj (shIs2 M v)),
          (shExists fun v => ((shC5 M v).disj (shC6 M v)).conj (shHasTrIncDec M v)).conj
            (shExists (shMidAny M)).neg ] := rfl

theorem shBadHandover_eq (M : MinskyMachine) :
    shBadHandover M =
    bigDisj ((List.range M.trans.length).map fun k =>
        match M.trans[k]? with
        | some t =>
          (shExists fun v => (shC7 M v).conj (shGe1S (M.numStates + k) v)).conj
            (shExists fun v => (shC12 M v).conj (shGe1S t.dst v).neg)
        | none => .falsum) := rfl

theorem shBadMidOp_eq (M : MinskyMachine) :
    shBadMidOp M =
    bigDisj
        [ (shExists fun v => (shC37 M v).conj (shHasTrOp M (.zero false) v)).conj
            ((shExists (shMidAny M)).disj (shExists (shONE M false))),
          (shExists fun v => (shC37 M v).conj (shHasTrOp M (.zero true) v)).conj
            ((shExists (shMidAny M)).disj (shExists (shONE M true))),
          (shExists fun v => (shC37 M v).conj (shHasTrOp M (.inc false) v)).conj
            (shExists fun v => (shMidInc M true v).disj
              ((shMidDec M false v).disj (shMidDec M true v))),
          (shExists fun v => (shC37 M v).conj (shHasTrOp M (.inc true) v)).conj
            (shExists fun v => (shMidInc M false v).disj
              ((shMidDec M false v).disj (shMidDec M true v))),
          (shExists fun v => (shC37 M v).conj (shHasTrOp M (.dec false) v)).conj
            (shExists fun v => (shMidDec M true v).disj
              ((shMidInc M false v).disj (shMidInc M true v))),
          (shExists fun v => (shC37 M v).conj (shHasTrOp M (.dec true) v)).conj
            (shExists fun v => (shMidDec M false v).disj
              ((shMidInc M false v).disj (shMidInc M true v))) ] := rfl

theorem shSError_eq (M : MinskyMachine) :
    shSError M =
    bigDisj
        [ shExists fun v => ((shLocalSMix M v).disj (shLocalSCtrl M v)).disj
            ((shLocalSCnt M false v).disj (shLocalSCnt M true v)),
          (shAtMostOne (shActiveNonC7 M)).neg,
          (shAtMostOne (shC7 M)).neg,
          (shExists (shC7 M)).conj (shExists (shC36 M)),
          ((shExists (shC7 M)).conj (shExists (shC12 M))).conj (shExists (shMidAny M)),
          shBadHandover M,
          (((shExists shC8).neg).conj (shExists (shC7 M)).neg).conj
            (shExists fun v => (shC12 M v).conj (shGe1S M.initState v).neg),
          (shAtMostOne (shMidAny M)).neg,
          ((shExists (shMidAny M)).conj (shExists (shC37 M)).neg).conj
            ((shExists (shActiveCtrl M)).disj (shExists shC8).neg),
          shBadMidOp M,
          (shExists (shC7 M)).conj (shExists fun v => (shIs1 M v).disj (shIs2 M v)) ] := rfl

theorem shETurn_eq (M : MinskyMachine) :
    shETurn M =
    bigDisj
        [ shExists (shC1 M),
          (shExists (shC7 M)).conj (shExists (shC2 M)),
          shExists fun v => (shC3 M v).conj (shHasTrZero M v),
          (shExists fun v => (shC3 M v).conj (shHasTrIncDec M v)).conj (shExists (shIs1 M)),
          (shExists (shC5 M)).conj
            ((shExists fun v => (shC5 M v).conj (shHasTrZero M v)).disj
              (shExists fun v => (shIs1 M v).disj (shIs3 M v))),
          (shExists (shC7 M)).conj (shExists (shIs3 M)) ] := rfl

theorem shHalted_eq (M : MinskyMachine) :
    shHalted M = shExists fun v => (shC2 M v).conj (shGe1S M.haltState v) := rfl

theorem phiShared_eq (M : MinskyMachine) :
    phiShared M =
    (RawFormula.ex 0 (fProcSE 0)).conj
        ((shSError M).neg.conj ((shEError M).disj ((shETurn M).disj (shHalted M)))) := rfl

theorem redShared_eq (M : MinskyMachine) : redShared M = ((shAS M, 8), phiShared M) := rfl

end Papers.arxiv_2307_04499
