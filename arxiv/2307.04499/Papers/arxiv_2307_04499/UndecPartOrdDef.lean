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
import Papers.arxiv_2307_04499.UndecCommon

/-!
# Formula Construction and Semantics for `PartSynth(FO^2[~, <])`

This module defines the `FO^2[~, <]` reduction `redPartOrd` from two-counter Minsky machine halting
(used in Theorem 3, `th:twoeqord`, `main.tex:668-833`), proves syntactic fragment membership
(`IsFOtwoeqord`) and primitive recursiveness (`Primrec redPartOrd`), and provides semantic
realization lemmas for the component formulas.

## Main definitions

* `Papers.arxiv_2307_04499.phiPartOrd`: the `FO^2[~, <]` synthesis specification for a Minsky
  machine `M`.
* `Papers.arxiv_2307_04499.redPartOrd`: the reduction `MinskyMachine → SynthInst`.

## Main results

* `Papers.arxiv_2307_04499.redPartOrd_isFOtwoeqord`: syntactic membership in `FO^2[~, <]`.
* `Papers.arxiv_2307_04499.primrec_redPartOrd`: primitive recursiveness of `redPartOrd`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Formula construction for `PartSynth(FO^2[~, <])` -/

/-- Formula asserting that variable `v` holds a state action of `M`. -/
@[expose]
def poIsState (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.numStates).map fun q => fActS q v)

/-- Formula asserting that variable `v` holds a transition action of `M`. -/
@[expose]
def poIsTrans (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k => fActS (M.numStates + k) v)

/-- Formula asserting that variable `v` holds a System action of `redPartOrd M`. -/
@[expose]
def poIsSys (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (poIsState M v).disj (poIsTrans M v)

/-- Formula asserting that variable `v` holds the Environment acknowledgement `ok_E`. -/
@[expose]
def poIsOkE (v : ℕ) : RawFormula := fActE 0 v

/-- Formula asserting that variable `v` holds the Environment refutation `ko_E`. -/
@[expose]
def poIsKoE (v : ℕ) : RawFormula := fActE 1 v

/-- Formula asserting that variable `v` holds an Environment action (`ok_E` or `ko_E`). -/
@[expose]
def poIsEnv (v : ℕ) : RawFormula := (poIsOkE v).disj (poIsKoE v)

/-- Formula asserting that variable `v` is a position in the word. -/
@[expose]
def poIsPos (M : MinskyMachine) (v : ℕ) : RawFormula := (poIsSys M v).disj (poIsEnv v)

/-- Formula asserting that variable `v` is the first position of the word. -/
@[expose]
def poIsFirst (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (poIsPos M v).conj (RawFormula.ex (1 - v) (fLt (1 - v) v)).neg

/-- Formula asserting that variable `v` is the last position of the word. -/
@[expose]
def poIsLast (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (poIsPos M v).conj (RawFormula.ex (1 - v) (fLt v (1 - v))).neg

/-- Formula asserting that variable `v` is the last System position in the word. -/
@[expose]
def poLastSys (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (poIsSys M v).conj (RawFormula.all (1 - v) ((fLt v (1 - v)).imp (poIsSys M (1 - v)).neg))

/-- Formula asserting that variable `v` is the last `ok_E` position in the word. -/
@[expose]
def poLastOkE (v : ℕ) : RawFormula :=
  (poIsOkE v).conj (RawFormula.all (1 - v) ((fLt v (1 - v)).imp (poIsOkE (1 - v)).neg))

/-- Formula asserting that variable `v` is the last transition position in the word. -/
@[expose]
def poLastTrans (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (poIsTrans M v).conj (RawFormula.all (1 - v) ((fLt v (1 - v)).imp (poIsTrans M (1 - v)).neg))

/-- Formula asserting that variable `v` holds a transition performing counter operation `op`. -/
@[expose]
def poIsOp (M : MinskyMachine) (op : MinskyOp) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => if t.op = op then fActS (M.numStates + k) v else .falsum
    | none => .falsum)

/-- Formula asserting that variable `v` holds a transition whose source state is not `q`. -/
@[expose]
def poIsTransNotFrom (M : MinskyMachine) (q v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => if t.src = q then .falsum else fActS (M.numStates + k) v
    | none => .falsum)

/-- Formula asserting that variable `v` holds a transition whose target state is not `q`. -/
@[expose]
def poIsTransNotTo (M : MinskyMachine) (q v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => if t.dst = q then .falsum else fActS (M.numStates + k) v
    | none => .falsum)

/-- Formula asserting that variable `v` holds a state different from `M.initState`. -/
@[expose]
def poIsStateNotInit (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.numStates).map fun q =>
    if q = M.initState then .falsum else fActS q v)

/-- Environment misplay: the first position of the word is an Environment event. -/
@[expose]
def poEnvFirst (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((poIsFirst M 0).conj (poIsEnv 0))

/-- Environment misplay: `ok_E` played after a non-transition last System move. -/
@[expose]
def poEnvEarlyOk (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((poLastSys M 0).conj
    ((poIsTrans M 0).neg.conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsOkE 1)))))

/-- Environment misplay: two `ok_E` moves played after the last System move. -/
@[expose]
def poEnvDoubleOk (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((poLastSys M 0).conj
    (RawFormula.ex 1 ((fLt 0 1).conj
      ((poIsOkE 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsOkE 0)))))))

/-- Environment misplay: an Environment move occurs after `ko_E`. -/
@[expose]
def poEnvAfterKo : RawFormula :=
  RawFormula.ex 0 ((poIsKoE 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsEnv 1))))

/-- System misplay: a System move occurs after `ko_E`. -/
@[expose]
def poSysAfterKo (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((poIsKoE 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsSys M 1))))

/-- Formula asserting that `ok_E` occurs in the word. -/
@[expose]
def poHasOkE : RawFormula := RawFormula.ex 0 (poIsOkE 0)

/-- Formula asserting that `ko_E` occurs in the word. -/
@[expose]
def poHasKoE : RawFormula := RawFormula.ex 0 (poIsKoE 0)

/-- Environment blocked: finite word ends on a transition without `ok_E`/`ko_E`. -/
@[expose]
def poEnvBlocked (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((poIsLast M 0).conj (poIsTrans M 0))

/-- Halting condition: finite word ends on `M.haltState`. -/
@[expose]
def poEndsInHalt (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((poIsLast M 0).conj (fActS M.haltState 0))

/-- System violations detectable by `ko_E` before any `ok_E` has occurred. -/
@[expose]
def poJustKoEInit (M : MinskyMachine) : RawFormula :=
  bigDisj
    [ RawFormula.ex 0 ((poIsState M 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsState M 1)))),
      RawFormula.ex 0 ((poIsTrans M 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsSys M 1)))),
      (RawFormula.ex 0 (poIsTrans M 0)).conj (RawFormula.ex 0 (poIsState M 0)).neg,
      RawFormula.ex 0 (poIsStateNotInit M 0),
      bigDisj ((List.range M.numStates).map fun q =>
        (RawFormula.ex 0 (fActS q 0)).conj (RawFormula.ex 0 (poIsTransNotFrom M q 0))),
      RawFormula.ex 0 (poIsOp M (.dec false) 0),
      RawFormula.ex 0 (poIsOp M (.dec true) 0) ]

/-- Violation after `lastOkE` (var `0`): duplicate counter op `op` on the same process. -/
@[expose]
def poDoubleOpAfter (M : MinskyMachine) (op : MinskyOp) : RawFormula :=
  RawFormula.ex 1 ((fLt 0 1).conj ((poIsOp M op 1).conj
    (RawFormula.ex 0 ((fLt 0 1).conj ((fSim 0 1).conj (poIsOp M op 0))))))

/-- Violation after `lastOkE` (var `0`): decrement on `c` with no earlier increment on the same
process. -/
@[expose]
def poDecNoIncAfter (M : MinskyMachine) (c : Bool) : RawFormula :=
  RawFormula.ex 1 ((fLt 0 1).conj ((poIsOp M (.dec c) 1).conj
    (RawFormula.ex 0 ((fLt 0 1).conj ((fSim 0 1).conj (poIsOp M (.inc c) 0)))).neg))

/-- Violation after `lastOkE` (var `0`): zero-test on `c` while an unmatched increment exists. -/
@[expose]
def poBadZeroAfter (M : MinskyMachine) (c : Bool) : RawFormula :=
  (RawFormula.ex 1 ((fLt 0 1).conj (poIsOp M (.zero c) 1))).conj
  (RawFormula.ex 0 ((poIsOp M (.inc c) 0).conj
    (RawFormula.ex 1 ((fSim 0 1).conj (poIsOp M (.dec c) 1))).neg))

/-- System violations detectable by `ko_E` after the last `ok_E` (bound in variable `0`). -/
@[expose]
def poJustKoEStep (M : MinskyMachine) : RawFormula :=
  bigDisj
    [ RawFormula.ex 1 ((fLt 0 1).conj
        ((poIsState M 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsState M 0))))),
      RawFormula.ex 1 ((fLt 0 1).conj
        ((poIsTrans M 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsSys M 0))))),
      (RawFormula.ex 1 ((fLt 0 1).conj (poIsTrans M 1))).conj
        (RawFormula.ex 1 ((fLt 0 1).conj (poIsState M 1))).neg,
      (RawFormula.ex 1 ((fLt 0 1).conj (poIsTrans M 1))).neg.conj
        (bigDisj ((List.range M.numStates).map fun q =>
          (RawFormula.ex 1 ((fLt 0 1).conj (fActS q 1))).conj
            (RawFormula.ex 0 ((poLastTrans M 0).conj (poIsTransNotTo M q 0))))),
      bigDisj ((List.range M.numStates).map fun q =>
        (RawFormula.ex 1 ((fLt 0 1).conj (fActS q 1))).conj
          (RawFormula.ex 1 ((fLt 0 1).conj (poIsTransNotFrom M q 1)))),
      poDoubleOpAfter M (.inc false),
      poDoubleOpAfter M (.inc true),
      poDoubleOpAfter M (.dec false),
      poDoubleOpAfter M (.dec true),
      poDecNoIncAfter M false,
      poDecNoIncAfter M true,
      poBadZeroAfter M false,
      poBadZeroAfter M true ]

/-- Formula asserting that Environment's `ko_E` caught a valid System violation. -/
@[expose]
def poJustifiedKoE (M : MinskyMachine) : RawFormula :=
  (poHasOkE.neg.conj (poJustKoEInit M)).disj
    (RawFormula.ex 0 ((poLastOkE 0).conj (poJustKoEStep M)))

/-- The `FO^2[~, <]` synthesis specification `phiPartOrd M` for Theorem 3. -/
@[expose]
def phiPartOrd (M : MinskyMachine) : RawFormula :=
  (RawFormula.ex 0 (fProcE 0)).conj
    (bigDisj
      [ poEnvFirst M,
        poEnvEarlyOk M,
        poEnvDoubleOk M,
        poEnvAfterKo,
        poHasKoE.neg.conj ((poEnvBlocked M).disj (poEndsInHalt M)),
        poHasKoE.conj ((poSysAfterKo M).neg.conj (poJustifiedKoE M).neg) ])

/-- Reduction from two-counter Minsky machines to `PartSynth(FO^2[~, <])`. -/
@[expose]
def redPartOrd (M : MinskyMachine) : SynthInst :=
  ((M.numStates + M.trans.length, 2), phiPartOrd M)

theorem poIsOkE_eq (v : ℕ) : poIsOkE v = fActE 0 v := rfl

theorem poIsKoE_eq (v : ℕ) : poIsKoE v = fActE 1 v := rfl

theorem poLastSys_eq (M : MinskyMachine) (v : ℕ) :
    poLastSys M v =
      (poIsSys M v).conj (RawFormula.all (1 - v) ((fLt v (1 - v)).imp (poIsSys M (1 - v)).neg)) :=
  by rfl

theorem poLastOkE_eq (v : ℕ) :
    poLastOkE v =
      (poIsOkE v).conj (RawFormula.all (1 - v) ((fLt v (1 - v)).imp (poIsOkE (1 - v)).neg)) := rfl

theorem poLastTrans_eq (M : MinskyMachine) (v : ℕ) :
    poLastTrans M v =
      (poIsTrans M v).conj
        (RawFormula.all (1 - v) ((fLt v (1 - v)).imp (poIsTrans M (1 - v)).neg)) := rfl

theorem poEnvFirst_eq (M : MinskyMachine) :
    poEnvFirst M = RawFormula.ex 0 ((poIsFirst M 0).conj (poIsEnv 0)) := rfl

theorem poEnvEarlyOk_eq (M : MinskyMachine) :
    poEnvEarlyOk M =
      RawFormula.ex 0 ((poLastSys M 0).conj
        ((poIsTrans M 0).neg.conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsOkE 1))))) := rfl

theorem poEnvDoubleOk_eq (M : MinskyMachine) :
    poEnvDoubleOk M =
      RawFormula.ex 0 ((poLastSys M 0).conj
        (RawFormula.ex 1 ((fLt 0 1).conj
          ((poIsOkE 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsOkE 0))))))) := rfl

theorem poEnvAfterKo_eq :
    poEnvAfterKo =
      RawFormula.ex 0 ((poIsKoE 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsEnv 1)))) := rfl

theorem poSysAfterKo_eq (M : MinskyMachine) :
    poSysAfterKo M =
      RawFormula.ex 0 ((poIsKoE 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsSys M 1)))) := rfl

theorem poHasOkE_eq : poHasOkE = RawFormula.ex 0 (poIsOkE 0) := rfl

theorem poHasKoE_eq : poHasKoE = RawFormula.ex 0 (poIsKoE 0) := rfl

theorem poEnvBlocked_eq (M : MinskyMachine) :
    poEnvBlocked M = RawFormula.ex 0 ((poIsLast M 0).conj (poIsTrans M 0)) := rfl

theorem poEndsInHalt_eq (M : MinskyMachine) :
    poEndsInHalt M = RawFormula.ex 0 ((poIsLast M 0).conj (fActS M.haltState 0)) := rfl

theorem poJustKoEInit_eq (M : MinskyMachine) :
    poJustKoEInit M =
      bigDisj
        [ RawFormula.ex 0 ((poIsState M 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsState M 1)))),
          RawFormula.ex 0 ((poIsTrans M 0).conj (RawFormula.ex 1 ((fLt 0 1).conj (poIsSys M 1)))),
          (RawFormula.ex 0 (poIsTrans M 0)).conj (RawFormula.ex 0 (poIsState M 0)).neg,
          RawFormula.ex 0 (poIsStateNotInit M 0),
          bigDisj ((List.range M.numStates).map fun q =>
            (RawFormula.ex 0 (fActS q 0)).conj (RawFormula.ex 0 (poIsTransNotFrom M q 0))),
          RawFormula.ex 0 (poIsOp M (.dec false) 0),
          RawFormula.ex 0 (poIsOp M (.dec true) 0) ] := rfl

theorem poDoubleOpAfter_eq (M : MinskyMachine) (op : MinskyOp) :
    poDoubleOpAfter M op =
      RawFormula.ex 1 ((fLt 0 1).conj ((poIsOp M op 1).conj
        (RawFormula.ex 0 ((fLt 0 1).conj ((fSim 0 1).conj (poIsOp M op 0)))))) := rfl

theorem poDecNoIncAfter_eq (M : MinskyMachine) (c : Bool) :
    poDecNoIncAfter M c =
      RawFormula.ex 1 ((fLt 0 1).conj ((poIsOp M (.dec c) 1).conj
        (RawFormula.ex 0 ((fLt 0 1).conj ((fSim 0 1).conj (poIsOp M (.inc c) 0)))).neg)) := rfl

theorem poBadZeroAfter_eq (M : MinskyMachine) (c : Bool) :
    poBadZeroAfter M c =
      (RawFormula.ex 1 ((fLt 0 1).conj (poIsOp M (.zero c) 1))).conj
        (RawFormula.ex 0 ((poIsOp M (.inc c) 0).conj
          (RawFormula.ex 1 ((fSim 0 1).conj (poIsOp M (.dec c) 1))).neg)) := rfl

theorem poJustKoEStep_eq (M : MinskyMachine) :
    poJustKoEStep M =
      bigDisj
        [ RawFormula.ex 1 ((fLt 0 1).conj
            ((poIsState M 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsState M 0))))),
          RawFormula.ex 1 ((fLt 0 1).conj
            ((poIsTrans M 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsSys M 0))))),
          (RawFormula.ex 1 ((fLt 0 1).conj (poIsTrans M 1))).conj
            (RawFormula.ex 1 ((fLt 0 1).conj (poIsState M 1))).neg,
          (RawFormula.ex 1 ((fLt 0 1).conj (poIsTrans M 1))).neg.conj
            (bigDisj ((List.range M.numStates).map fun q =>
              (RawFormula.ex 1 ((fLt 0 1).conj (fActS q 1))).conj
                (RawFormula.ex 0 ((poLastTrans M 0).conj (poIsTransNotTo M q 0))))),
          bigDisj ((List.range M.numStates).map fun q =>
            (RawFormula.ex 1 ((fLt 0 1).conj (fActS q 1))).conj
              (RawFormula.ex 1 ((fLt 0 1).conj (poIsTransNotFrom M q 1)))),
          poDoubleOpAfter M (.inc false),
          poDoubleOpAfter M (.inc true),
          poDoubleOpAfter M (.dec false),
          poDoubleOpAfter M (.dec true),
          poDecNoIncAfter M false,
          poDecNoIncAfter M true,
          poBadZeroAfter M false,
          poBadZeroAfter M true ] := rfl

theorem poJustifiedKoE_eq (M : MinskyMachine) :
    poJustifiedKoE M =
      (poHasOkE.neg.conj (poJustKoEInit M)).disj
        (RawFormula.ex 0 ((poLastOkE 0).conj (poJustKoEStep M))) := rfl

theorem phiPartOrd_eq (M : MinskyMachine) :
    phiPartOrd M =
      (RawFormula.ex 0 (fProcE 0)).conj
        (bigDisj
          [ poEnvFirst M,
            poEnvEarlyOk M,
            poEnvDoubleOk M,
            poEnvAfterKo,
            poHasKoE.neg.conj ((poEnvBlocked M).disj (poEndsInHalt M)),
            poHasKoE.conj ((poSysAfterKo M).neg.conj (poJustifiedKoE M).neg) ]) := rfl

/-! ### Syntactic membership in `FO^2[~, <]` -/

private lemma poIsState_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag true false (M.numStates + M.trans.length) 2 fv (poIsState M v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hφ
  exact InFrag.actS (by have := List.mem_range.mp hq; omega) hv hvf

private lemma poIsTrans_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag true false (M.numStates + M.trans.length) 2 fv (poIsTrans M v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
  exact InFrag.actS (by have := List.mem_range.mp hk; omega) hv hvf

private lemma poIsSys_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ}
    (hvf : v ∈ fv) : InFrag true false (M.numStates + M.trans.length) 2 fv (poIsSys M v) :=
  (poIsState_inFrag M hv hvf).disj (poIsTrans_inFrag M hv hvf)

private lemma poIsOkE_inFrag {aS v : ℕ} (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false aS 2 fv (poIsOkE v) := InFrag.actE (by omega) hv hvf

private lemma poIsKoE_inFrag {aS v : ℕ} (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false aS 2 fv (poIsKoE v) := InFrag.actE (by omega) hv hvf

private lemma poIsEnv_inFrag {aS v : ℕ} (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false aS 2 fv (poIsEnv v) := (poIsOkE_inFrag hv hvf).disj (poIsKoE_inFrag hv hvf)

private lemma poTransFilter_inFrag (M : MinskyMachine) (pred : MinskyTrans → Bool) {v : ℕ}
    (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false (M.numStates + M.trans.length) 2 fv
      (bigDisj ((List.range M.trans.length).map fun k =>
        match M.trans[k]? with
        | some t => if pred t then fActS (M.numStates + k) v else .falsum
        | none => .falsum)) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
  have hkt := List.mem_range.mp hk
  cases M.trans[k]? with
  | none => exact InFrag.falsum
  | some t =>
    dsimp only; split_ifs
    · exact InFrag.actS (by omega) hv hvf
    · exact InFrag.falsum

private lemma poIsOp_inFrag (M : MinskyMachine) (op : MinskyOp) {v : ℕ} (hv : v < 2)
    {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false (M.numStates + M.trans.length) 2 fv (poIsOp M op v) := by
  simpa [poIsOp] using poTransFilter_inFrag M (fun t => decide (t.op = op)) hv hvf

private lemma poIsTransNotFrom_inFrag (M : MinskyMachine) (q : ℕ) {v : ℕ} (hv : v < 2)
    {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false (M.numStates + M.trans.length) 2 fv (poIsTransNotFrom M q v) := by
  simpa [poIsTransNotFrom, ite_not] using
    poTransFilter_inFrag M (fun t => decide (t.src ≠ q)) hv hvf

private lemma poIsTransNotTo_inFrag (M : MinskyMachine) (q : ℕ) {v : ℕ} (hv : v < 2)
    {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag true false (M.numStates + M.trans.length) 2 fv (poIsTransNotTo M q v) := by
  simpa [poIsTransNotTo, ite_not] using
    poTransFilter_inFrag M (fun t => decide (t.dst ≠ q)) hv hvf

/-- For any valid Minsky machine `M`, `redPartOrd M` belongs to `FO^2[~, <]`. -/
theorem redPartOrd_isFOtwoeqord (M : MinskyMachine) (hM : M.Valid) :
    IsFOtwoeqord (redPartOrd M).1.1 (redPartOrd M).1.2 (redPartOrd M).2 := by
  rw [MinskyMachine.valid_iff] at hM
  refine InFrag.toIsFOtwoeqord ?_
  let aS := M.numStates + M.trans.length
  have hproc : InFrag true false aS 2 ∅ (RawFormula.ex 0 (fProcE 0)) :=
    InFrag.ex (by omega) (InFrag.procE (by omega) (by simp))
  have hlastSys : InFrag true false aS 2 (insert 0 ∅) (poLastSys M 0) :=
    (poIsSys_inFrag M (by omega) (by simp)).conj
      (InFrag.all (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).imp
        (poIsSys_inFrag M (by omega) (by simp)).neg))
  have hlastOk : InFrag true false aS 2 (insert 0 ∅) (poLastOkE 0) :=
    (poIsOkE_inFrag (by omega) (by simp)).conj
      (InFrag.all (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).imp
        (poIsOkE_inFrag (by omega) (by simp)).neg))
  have hlastTr : InFrag true false aS 2 (insert 0 ∅) (poLastTrans M 0) :=
    (poIsTrans_inFrag M (by omega) (by simp)).conj
      (InFrag.all (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).imp
        (poIsTrans_inFrag M (by omega) (by simp)).neg))
  have hfirst : InFrag true false aS 2 (insert 0 ∅) (poIsFirst M 0) :=
    ((poIsSys_inFrag M (by omega) (by simp)).disj (poIsEnv_inFrag (by omega) (by simp))).conj
      (InFrag.ex (by omega) (InFrag.lt (by omega) (by omega) (by simp) (by simp))).neg
  have hlast : InFrag true false aS 2 (insert 0 ∅) (poIsLast M 0) :=
    ((poIsSys_inFrag M (by omega) (by simp)).disj (poIsEnv_inFrag (by omega) (by simp))).conj
      (InFrag.ex (by omega) (InFrag.lt (by omega) (by omega) (by simp) (by simp))).neg
  have hhasOk : InFrag true false aS 2 ∅ poHasOkE :=
    InFrag.ex (by omega) (poIsOkE_inFrag (by omega) (by simp))
  have hhasKo : InFrag true false aS 2 ∅ poHasKoE :=
    InFrag.ex (by omega) (poIsKoE_inFrag (by omega) (by simp))
  have hinit : InFrag true false aS 2 ∅ (poJustKoEInit M) := by
    refine InFrag.bigDisj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact InFrag.ex (by omega) ((poIsState_inFrag M (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsState_inFrag M (by omega) (by simp)))))
    · exact InFrag.ex (by omega) ((poIsTrans_inFrag M (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsSys_inFrag M (by omega) (by simp)))))
    · exact (InFrag.ex (by omega) (poIsTrans_inFrag M (by omega) (by simp))).conj
        (InFrag.ex (by omega) (poIsState_inFrag M (by omega) (by simp))).neg
    · refine InFrag.ex (by omega) (InFrag.bigDisj fun ψ hψ => ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
      have := List.mem_range.mp hq
      split_ifs
      · exact InFrag.falsum
      · exact InFrag.actS (by omega) (by omega) (by simp)
    · refine InFrag.bigDisj fun ψ hψ => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
      have := List.mem_range.mp hq
      exact (InFrag.ex (by omega) (InFrag.actS (by omega) (by omega) (by simp))).conj
        (InFrag.ex (by omega) (poIsTransNotFrom_inFrag M q (by omega) (by simp)))
    · exact InFrag.ex (by omega) (poIsOp_inFrag M (.dec false) (by omega) (by simp))
    · exact InFrag.ex (by omega) (poIsOp_inFrag M (.dec true) (by omega) (by simp))
  have hdbl : ∀ op, InFrag true false aS 2 (insert 0 ∅) (poDoubleOpAfter M op) := fun op =>
    InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
      ((poIsOp_inFrag M op (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          ((InFrag.sim (by omega) (by omega) (by simp) (by simp)).conj
            (poIsOp_inFrag M op (by omega) (by simp)))))))
  have hdecNo : ∀ c, InFrag true false aS 2 (insert 0 ∅) (poDecNoIncAfter M c) := fun c =>
    InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
      ((poIsOp_inFrag M (.dec c) (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          ((InFrag.sim (by omega) (by omega) (by simp) (by simp)).conj
            (poIsOp_inFrag M (.inc c) (by omega) (by simp))))).neg))
  have hbz : ∀ c, InFrag true false aS 2 (insert 0 ∅) (poBadZeroAfter M c) := fun c =>
    (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
      (poIsOp_inFrag M (.zero c) (by omega) (by simp)))).conj
    (InFrag.ex (by omega) ((poIsOp_inFrag M (.inc c) (by omega) (by simp)).conj
      (InFrag.ex (by omega) ((InFrag.sim (by omega) (by omega) (by simp) (by simp)).conj
        (poIsOp_inFrag M (.dec c) (by omega) (by simp)))).neg))
  have hstep : InFrag true false aS 2 (insert 0 ∅) (poJustKoEStep M) := by
    refine InFrag.bigDisj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
        ((poIsState_inFrag M (by omega) (by simp)).conj
          (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
            (poIsState_inFrag M (by omega) (by simp))))))
    · exact InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
        ((poIsTrans_inFrag M (by omega) (by simp)).conj
          (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
            (poIsSys_inFrag M (by omega) (by simp))))))
    · exact (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
        (poIsTrans_inFrag M (by omega) (by simp)))).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsState_inFrag M (by omega) (by simp)))).neg
    · refine (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsTrans_inFrag M (by omega) (by simp)))).neg.conj
        (InFrag.bigDisj fun ψ hψ => ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
      have := List.mem_range.mp hq
      exact (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (InFrag.actS (by omega) (by omega) (by simp)))).conj
        (InFrag.ex (by omega)
          ((hlastTr.mono_fv (by
            intro x hx
            simp only [insert_empty_eq, Set.mem_singleton_iff, Set.insert_eq_of_mem] at hx ⊢
            exact hx)).conj
          (poIsTransNotTo_inFrag M q (by omega) (by simp))))
    · refine InFrag.bigDisj fun ψ hψ => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
      have := List.mem_range.mp hq
      exact (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (InFrag.actS (by omega) (by omega) (by simp)))).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsTransNotFrom_inFrag M q (by omega) (by simp))))
    · exact hdbl (.inc false)
    · exact hdbl (.inc true)
    · exact hdbl (.dec false)
    · exact hdbl (.dec true)
    · exact hdecNo false
    · exact hdecNo true
    · exact hbz false
    · exact hbz true
  have hjust : InFrag true false aS 2 ∅ (poJustifiedKoE M) :=
    (hhasOk.neg.conj hinit).disj (InFrag.ex (by omega) (hlastOk.conj hstep))
  refine hproc.conj (InFrag.bigDisj fun φ hφ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact InFrag.ex (by omega) (hfirst.conj (poIsEnv_inFrag (by omega) (by simp)))
  · exact InFrag.ex (by omega) (hlastSys.conj
      ((poIsTrans_inFrag M (by omega) (by simp)).neg.conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsOkE_inFrag (by omega) (by simp))))))
  · exact InFrag.ex (by omega) (hlastSys.conj
      (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
        ((poIsOkE_inFrag (by omega) (by simp)).conj
          (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
            (poIsOkE_inFrag (by omega) (by simp))))))))
  · exact InFrag.ex (by omega) ((poIsKoE_inFrag (by omega) (by simp)).conj
      (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
        (poIsEnv_inFrag (by omega) (by simp)))))
  · exact hhasKo.neg.conj
      ((InFrag.ex (by omega) (hlast.conj (poIsTrans_inFrag M (by omega) (by simp)))).disj
        (InFrag.ex (by omega) (hlast.conj
          (InFrag.actS (by omega) (by omega) (by simp)))))
  · exact hhasKo.conj
      ((InFrag.ex (by omega) ((poIsKoE_inFrag (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.lt (by omega) (by omega) (by simp) (by simp)).conj
          (poIsSys_inFrag M (by omega) (by simp)))))).neg.conj hjust.neg)

/-! ### Primitive recursiveness of `redPartOrd` -/

private lemma primrec_poIsState (v : ℕ) : Primrec fun M : MinskyMachine => poIsState M v :=
  primrec_bigDisj.comp
    (primrec_list_map_range MinskyMachine.primrec_numStates
      (primrec_fActS (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)) (Primrec.const v)))

private lemma primrec_poIsTrans (v : ℕ) : Primrec fun M : MinskyMachine => poIsTrans M v :=
  primrec_bigDisj.comp
    (primrec_list_map_range (Primrec.list_length.comp MinskyMachine.primrec_trans)
      (primrec_fActS
        (Primrec.nat_add.comp
          (MinskyMachine.primrec_numStates.comp
            (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)))
          (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)))
        (Primrec.const v)))

private lemma primrec_poIsSys (v : ℕ) : Primrec fun M : MinskyMachine => poIsSys M v :=
  primrec_disj (primrec_poIsState v) (primrec_poIsTrans v)

private lemma primrec_poIsOp (op : MinskyOp) (v : ℕ) :
    Primrec fun M : MinskyMachine => poIsOp M op v := by
  have hpred : PrimrecPred fun q : (MinskyMachine × ℕ) × MinskyTrans => q.2.op = op :=
    Primrec.eq.comp
      (MinskyTrans.primrec_op.comp
        (Primrec.snd : Primrec (Prod.snd : (MinskyMachine × ℕ) × MinskyTrans → MinskyTrans)))
      (Primrec.const op)
  have hthen : Primrec fun q : (MinskyMachine × ℕ) × MinskyTrans =>
      fActS (q.1.1.numStates + q.1.2) v :=
    primrec_fActS
      (Primrec.nat_add.comp
        (MinskyMachine.primrec_numStates.comp
          ((Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)).comp
            (Primrec.fst : Primrec
              (Prod.fst : (MinskyMachine × ℕ) × MinskyTrans → MinskyMachine × ℕ))))
        ((Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)).comp
          (Primrec.fst : Primrec
            (Prod.fst : (MinskyMachine × ℕ) × MinskyTrans → MinskyMachine × ℕ))))
      (Primrec.const v)
  have hsome : Primrec fun q : (MinskyMachine × ℕ) × MinskyTrans =>
      if q.2.op = op then fActS (q.1.1.numStates + q.1.2) v else RawFormula.falsum :=
    Primrec.ite hpred hthen (Primrec.const RawFormula.falsum)
  have hbody : Primrec fun p : MinskyMachine × ℕ =>
      match p.1.trans[p.2]? with
      | some t => if t.op = op then fActS (p.1.numStates + p.2) v else RawFormula.falsum
      | none => RawFormula.falsum :=
    primrec_match_trans
      (fsome := fun (p : MinskyMachine × ℕ) (t : MinskyTrans) =>
        if t.op = op then fActS (p.1.numStates + p.2) v else RawFormula.falsum)
      (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine))
      (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
      (Primrec.const RawFormula.falsum) hsome
  exact primrec_bigDisj.comp (primrec_list_map_range
    (fg := fun M k => match M.trans[k]? with
      | some t => if t.op = op then fActS (M.numStates + k) v else RawFormula.falsum
      | none => RawFormula.falsum)
    (Primrec.list_length.comp MinskyMachine.primrec_trans) hbody)

private lemma primrec_poIsTransNotEq (v : ℕ) :
    Primrec fun z : (ℕ × ℕ) × List ℕ =>
      bigDisj ((List.range z.2.length).map fun k =>
        match z.2[k]? with
        | none => RawFormula.falsum
        | some s => if s = z.1.2 then RawFormula.falsum else fActS (z.1.1 + k) v) := by
  have hproj : Primrec fun q : ((ℕ × ℕ) × List ℕ) × ℕ =>
      ((q.1.1.1 + q.2, q.1.1.2), q.1.2[q.2]?) :=
    Primrec.pair
      (Primrec.pair
        (Primrec.nat_add.comp
          ((Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)).comp
            ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × List ℕ → ℕ × ℕ)).comp Primrec.fst))
          Primrec.snd)
        ((Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp
          ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × List ℕ → ℕ × ℕ)).comp Primrec.fst)))
      (Primrec.list_getElem?.comp
        ((Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × List ℕ → List ℕ)).comp Primrec.fst)
        Primrec.snd)
  have hcore : Primrec fun r : ((ℕ × ℕ) × Option ℕ) × ℕ =>
      if r.2 = r.1.1.2 then RawFormula.falsum else fActS r.1.1.1 v :=
    Primrec.ite
      (Primrec.eq.comp Primrec.snd
        ((Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp
          ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × Option ℕ → ℕ × ℕ)).comp Primrec.fst)))
      (Primrec.const RawFormula.falsum)
      (primrec_fActS
        ((Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)).comp
          ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × Option ℕ → ℕ × ℕ)).comp Primrec.fst))
        (Primrec.const v))
  have hopt : Primrec fun z : (ℕ × ℕ) × Option ℕ =>
      match z.2 with
      | none => RawFormula.falsum
      | some s => if s = z.1.2 then RawFormula.falsum else fActS z.1.1 v :=
    (Primrec.option_casesOn
      (Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × Option ℕ → Option ℕ))
      (Primrec.const RawFormula.falsum) hcore.to₂).of_eq fun z => by cases z.2 <;> rfl
  exact primrec_bigDisj.comp (primrec_list_map_range
    (Primrec.list_length.comp Primrec.snd) (hopt.comp hproj))

private lemma primrec_poIsTransNotFrom (v : ℕ) :
    Primrec fun p : MinskyMachine × ℕ => poIsTransNotFrom p.1 p.2 v := by
  have hsrcs : Primrec fun M : MinskyMachine => M.trans.map MinskyTrans.src :=
    Primrec.list_map MinskyMachine.primrec_trans (MinskyTrans.primrec_src.comp Primrec.snd).to₂
  have hto : Primrec fun p : MinskyMachine × ℕ =>
      ((p.1.numStates, p.2), p.1.trans.map MinskyTrans.src) :=
    Primrec.pair
      (Primrec.pair (MinskyMachine.primrec_numStates.comp Primrec.fst) Primrec.snd)
      (hsrcs.comp Primrec.fst)
  exact ((primrec_poIsTransNotEq v).comp hto).of_eq fun p => by
    dsimp only [poIsTransNotFrom]
    rw [List.length_map]
    congr 1; apply List.map_congr_left; intro k _
    rw [List.getElem?_map]; cases p.1.trans[k]? <;> rfl

private lemma primrec_poIsTransNotTo (v : ℕ) :
    Primrec fun p : MinskyMachine × ℕ => poIsTransNotTo p.1 p.2 v := by
  have hdsts : Primrec fun M : MinskyMachine => M.trans.map MinskyTrans.dst :=
    Primrec.list_map MinskyMachine.primrec_trans (MinskyTrans.primrec_dst.comp Primrec.snd).to₂
  have hto : Primrec fun p : MinskyMachine × ℕ =>
      ((p.1.numStates, p.2), p.1.trans.map MinskyTrans.dst) :=
    Primrec.pair
      (Primrec.pair (MinskyMachine.primrec_numStates.comp Primrec.fst) Primrec.snd)
      (hdsts.comp Primrec.fst)
  exact ((primrec_poIsTransNotEq v).comp hto).of_eq fun p => by
    dsimp only [poIsTransNotTo]
    rw [List.length_map]
    congr 1; apply List.map_congr_left; intro k _
    rw [List.getElem?_map]; cases p.1.trans[k]? <;> rfl

/-- The reduction `redPartOrd : MinskyMachine → SynthInst` is primitive recursive. -/
theorem primrec_redPartOrd : Primrec redPartOrd := by
  have haS : Primrec fun M : MinskyMachine => M.numStates + M.trans.length :=
    Primrec.nat_add.comp MinskyMachine.primrec_numStates
      (Primrec.list_length.comp MinskyMachine.primrec_trans)
  have hpos0 : Primrec fun M : MinskyMachine => poIsPos M 0 :=
    primrec_disj (primrec_poIsSys 0) (Primrec.const (poIsEnv 0))
  have hfirst : Primrec fun M : MinskyMachine => poIsFirst M 0 :=
    RawFormula.primrec_conj hpos0 (Primrec.const (RawFormula.ex 1 (fLt 1 0)).neg)
  have hlast : Primrec fun M : MinskyMachine => poIsLast M 0 :=
    RawFormula.primrec_conj hpos0 (Primrec.const (RawFormula.ex 1 (fLt 0 1)).neg)
  have hlastSys : Primrec fun M : MinskyMachine => poLastSys M 0 :=
    RawFormula.primrec_conj (primrec_poIsSys 0)
      (RawFormula.primrec_all (Primrec.const 1)
        (RawFormula.primrec_imp (Primrec.const (fLt 0 1))
          (RawFormula.primrec_neg (primrec_poIsSys 1))))
  have hlastTr : Primrec fun M : MinskyMachine => poLastTrans M 0 :=
    RawFormula.primrec_conj (primrec_poIsTrans 0)
      (RawFormula.primrec_all (Primrec.const 1)
        (RawFormula.primrec_imp (Primrec.const (fLt 0 1))
          (RawFormula.primrec_neg (primrec_poIsTrans 1))))
  have hEnvFirst : Primrec poEnvFirst :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hfirst (Primrec.const (poIsEnv 0)))
  have hEnvEarly : Primrec poEnvEarlyOk :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hlastSys
        (RawFormula.primrec_conj (RawFormula.primrec_neg (primrec_poIsTrans 0))
          (Primrec.const (RawFormula.ex 1 ((fLt 0 1).conj (poIsOkE 1))))))
  have hEnvDbl : Primrec poEnvDoubleOk :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hlastSys
        (Primrec.const (RawFormula.ex 1 ((fLt 0 1).conj
          ((poIsOkE 1).conj (RawFormula.ex 0 ((fLt 1 0).conj (poIsOkE 0))))))))
  have hSysAfterKo : Primrec poSysAfterKo :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj (Primrec.const (poIsKoE 0))
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsSys 1))))
  have hBlocked : Primrec poEnvBlocked :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hlast (primrec_poIsTrans 0))
  have hHalt : Primrec poEndsInHalt :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hlast
        (primrec_fActS MinskyMachine.primrec_haltState (Primrec.const 0)))
  have hNotInit : Primrec fun M : MinskyMachine => poIsStateNotInit M 0 :=
    primrec_bigDisj.comp (primrec_list_map_range MinskyMachine.primrec_numStates
      (Primrec.ite
        (Primrec.eq.comp (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
          (MinskyMachine.primrec_initState.comp
            (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine))))
        (Primrec.const RawFormula.falsum)
        (primrec_fActS (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
          (Primrec.const 0))))
  have hBadSrcInit : Primrec fun M : MinskyMachine =>
      bigDisj ((List.range M.numStates).map fun q =>
        (RawFormula.ex 0 (fActS q 0)).conj (RawFormula.ex 0 (poIsTransNotFrom M q 0))) :=
    primrec_bigDisj.comp (primrec_list_map_range MinskyMachine.primrec_numStates
      (RawFormula.primrec_conj
        (RawFormula.primrec_ex (Primrec.const 0)
          (primrec_fActS (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
            (Primrec.const 0)))
        (RawFormula.primrec_ex (Primrec.const 0) (primrec_poIsTransNotFrom 0))))
  have hInit : Primrec poJustKoEInit :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp
        (RawFormula.primrec_ex (Primrec.const 0)
          (RawFormula.primrec_conj (primrec_poIsState 0)
            (RawFormula.primrec_ex (Primrec.const 1)
              (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsState 1)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_ex (Primrec.const 0)
          (RawFormula.primrec_conj (primrec_poIsTrans 0)
            (RawFormula.primrec_ex (Primrec.const 1)
              (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsSys 1)))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (RawFormula.primrec_ex (Primrec.const 0) (primrec_poIsTrans 0))
          (RawFormula.primrec_neg
            (RawFormula.primrec_ex (Primrec.const 0) (primrec_poIsState 0))))
      (Primrec.list_cons.comp (RawFormula.primrec_ex (Primrec.const 0) hNotInit)
      (Primrec.list_cons.comp hBadSrcInit
      (Primrec.list_cons.comp
        (RawFormula.primrec_ex (Primrec.const 0) (primrec_poIsOp (.dec false) 0))
      (Primrec.list_cons.comp
        (RawFormula.primrec_ex (Primrec.const 0) (primrec_poIsOp (.dec true) 0))
        (Primrec.const []))))))))
  have hBadTgtStep : Primrec fun M : MinskyMachine =>
      (RawFormula.ex 1 ((fLt 0 1).conj (poIsTrans M 1))).neg.conj
        (bigDisj ((List.range M.numStates).map fun q =>
          (RawFormula.ex 1 ((fLt 0 1).conj (fActS q 1))).conj
            (RawFormula.ex 0 ((poLastTrans M 0).conj (poIsTransNotTo M q 0))))) :=
    RawFormula.primrec_conj
      (RawFormula.primrec_neg (RawFormula.primrec_ex (Primrec.const 1)
        (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsTrans 1))))
      (primrec_bigDisj.comp (primrec_list_map_range MinskyMachine.primrec_numStates
        (RawFormula.primrec_conj
          (RawFormula.primrec_ex (Primrec.const 1)
            (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
              (primrec_fActS (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
                (Primrec.const 1))))
          (RawFormula.primrec_ex (Primrec.const 0)
            (RawFormula.primrec_conj
              (hlastTr.comp
                (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)))
              (primrec_poIsTransNotTo 0))))))
  have hBadSrcStep : Primrec fun M : MinskyMachine =>
      bigDisj ((List.range M.numStates).map fun q =>
        (RawFormula.ex 1 ((fLt 0 1).conj (fActS q 1))).conj
          (RawFormula.ex 1 ((fLt 0 1).conj (poIsTransNotFrom M q 1)))) :=
    primrec_bigDisj.comp (primrec_list_map_range MinskyMachine.primrec_numStates
      (RawFormula.primrec_conj
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
            (primrec_fActS (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
              (Primrec.const 1))))
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsTransNotFrom 1)))))
  have hDblOp : ∀ op, Primrec fun M : MinskyMachine => poDoubleOpAfter M op := fun op =>
    RawFormula.primrec_ex (Primrec.const 1)
      (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
        (RawFormula.primrec_conj (primrec_poIsOp op 1)
          (RawFormula.primrec_ex (Primrec.const 0)
            (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
              (RawFormula.primrec_conj (Primrec.const (fSim 0 1)) (primrec_poIsOp op 0))))))
  have hDecNo : ∀ c, Primrec fun M : MinskyMachine => poDecNoIncAfter M c := fun c =>
    RawFormula.primrec_ex (Primrec.const 1)
      (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
        (RawFormula.primrec_conj (primrec_poIsOp (.dec c) 1)
          (RawFormula.primrec_neg (RawFormula.primrec_ex (Primrec.const 0)
            (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
              (RawFormula.primrec_conj (Primrec.const (fSim 0 1))
                (primrec_poIsOp (.inc c) 0)))))))
  have hBZ : ∀ c, Primrec fun M : MinskyMachine => poBadZeroAfter M c := fun c =>
    RawFormula.primrec_conj
      (RawFormula.primrec_ex (Primrec.const 1)
        (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsOp (.zero c) 1)))
      (RawFormula.primrec_ex (Primrec.const 0)
        (RawFormula.primrec_conj (primrec_poIsOp (.inc c) 0)
          (RawFormula.primrec_neg (RawFormula.primrec_ex (Primrec.const 1)
            (RawFormula.primrec_conj (Primrec.const (fSim 0 1)) (primrec_poIsOp (.dec c) 1))))))
  have hStep : Primrec poJustKoEStep :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
            (RawFormula.primrec_conj (primrec_poIsState 1)
              (RawFormula.primrec_ex (Primrec.const 0)
                (RawFormula.primrec_conj (Primrec.const (fLt 1 0)) (primrec_poIsState 0))))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fLt 0 1))
            (RawFormula.primrec_conj (primrec_poIsTrans 1)
              (RawFormula.primrec_ex (Primrec.const 0)
                (RawFormula.primrec_conj (Primrec.const (fLt 1 0)) (primrec_poIsSys 0))))))
      (Primrec.list_cons.comp
        (RawFormula.primrec_conj
          (RawFormula.primrec_ex (Primrec.const 1)
            (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsTrans 1)))
          (RawFormula.primrec_neg (RawFormula.primrec_ex (Primrec.const 1)
            (RawFormula.primrec_conj (Primrec.const (fLt 0 1)) (primrec_poIsState 1)))))
      (Primrec.list_cons.comp hBadTgtStep
      (Primrec.list_cons.comp hBadSrcStep
      (Primrec.list_cons.comp (hDblOp (.inc false))
      (Primrec.list_cons.comp (hDblOp (.inc true))
      (Primrec.list_cons.comp (hDblOp (.dec false))
      (Primrec.list_cons.comp (hDblOp (.dec true))
      (Primrec.list_cons.comp (hDecNo false)
      (Primrec.list_cons.comp (hDecNo true)
      (Primrec.list_cons.comp (hBZ false)
      (Primrec.list_cons.comp (hBZ true) (Primrec.const []))))))))))))))
  have hJust : Primrec poJustifiedKoE :=
    primrec_disj
      (RawFormula.primrec_conj (Primrec.const poHasOkE.neg) hInit)
      (RawFormula.primrec_ex (Primrec.const 0)
        (RawFormula.primrec_conj (Primrec.const (poLastOkE 0)) hStep))
  have hphi : Primrec phiPartOrd :=
    RawFormula.primrec_conj (Primrec.const (RawFormula.ex 0 (fProcE 0)))
      (primrec_bigDisj.comp
        (Primrec.list_cons.comp hEnvFirst
        (Primrec.list_cons.comp hEnvEarly
        (Primrec.list_cons.comp hEnvDbl
        (Primrec.list_cons.comp (Primrec.const poEnvAfterKo)
        (Primrec.list_cons.comp
          (RawFormula.primrec_conj (Primrec.const poHasKoE.neg) (primrec_disj hBlocked hHalt))
        (Primrec.list_cons.comp
          (RawFormula.primrec_conj (Primrec.const poHasKoE)
            (RawFormula.primrec_conj (RawFormula.primrec_neg hSysAfterKo)
              (RawFormula.primrec_neg hJust)))
          (Primrec.const []))))))))
  exact Primrec.pair (Primrec.pair haS (Primrec.const 2)) hphi

/-! ### Semantic evaluation helpers for `phiPartOrd` -/

/-- Shorthand for a partitioned data word over the alphabet of `redPartOrd M`. -/
abbrev POWord (M : MinskyMachine) (nS nE : ℕ) :=
  DataWord (M.numStates + M.trans.length) 2 nS nE 0

/-- Realization of `fActS a v` on a `POWord`. -/
theorem po_fActS_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (a v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (fActS a v) env ↔
      ∃ (i : w.Pos) (a' : Fin (M.numStates + M.trans.length)) (p : Fin nS),
        x = .inl i ∧ w.eventAt i = .inl (a', .inl p) ∧ a'.val = a := by
  rw [realize_fActS_at_gen w a v env hx]
  constructor
  · rintro ⟨i, a', p | p, rfl, hev, ha⟩
    · exact ⟨i, a', p, rfl, hev, ha⟩
    · exact Fin.elim0 p
  · rintro ⟨i, a', p, rfl, hev, ha⟩
    exact ⟨i, a', .inl p, rfl, hev, ha⟩

/-- Realization of `fActE a v` on a `POWord`. -/
theorem po_fActE_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (a v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (fActE a v) env ↔
      ∃ (i : w.Pos) (a' : Fin 2) (p : Fin nE),
        x = .inl i ∧ w.eventAt i = .inr (a', .inl p) ∧ a'.val = a := by
  rw [realize_fActE_at_gen w a v env hx]
  constructor
  · rintro ⟨i, a', p | p, rfl, hev, ha⟩
    · exact ⟨i, a', p, rfl, hev, ha⟩
    · exact Fin.elim0 p
  · rintro ⟨i, a', p, rfl, hev, ha⟩
    exact ⟨i, a', .inl p, rfl, hev, ha⟩

/-- Realization of `poIsState M v` on a `POWord`. -/
theorem po_isState_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsState M v) env ↔
      ∃ (i : w.Pos) (q : ℕ) (hq : q < M.numStates) (p : Fin nS),
        x = .inl i ∧ w.eventAt i = .inl (⟨q, by omega⟩, .inl p) := by
  simp only [poIsState, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    obtain ⟨i, a', p, rfl, hev, ha⟩ := (po_fActS_at w q v env hx).mp h
    exact ⟨i, q, hq, p, rfl, by rw [hev]; congr 2; exact Fin.ext ha⟩
  · rintro ⟨i, q, hq, p, rfl, hev⟩
    exact ⟨fActS q v, ⟨q, hq, rfl⟩,
      (po_fActS_at w q v env hx).mpr ⟨i, ⟨q, by omega⟩, p, rfl, hev, rfl⟩⟩

/-- Realization of `poIsTrans M v` on a `POWord`. -/
theorem po_isTrans_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsTrans M v) env ↔
      ∃ (i : w.Pos) (k : Fin M.trans.length) (p : Fin nS),
        x = .inl i ∧ w.eventAt i = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) := by
  simp only [poIsTrans, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    obtain ⟨i, a', p, rfl, hev, ha⟩ := (po_fActS_at w _ v env hx).mp h
    exact ⟨i, ⟨k, hk⟩, p, rfl, by rw [hev]; congr 2; exact Fin.ext ha⟩
  · rintro ⟨i, k, p, rfl, hev⟩
    exact ⟨fActS (M.numStates + k.val) v, ⟨k.val, k.isLt, rfl⟩,
      (po_fActS_at w _ v env hx).mpr ⟨i, ⟨M.numStates + k.val, by omega⟩, p, rfl, hev, rfl⟩⟩

/-- Realization of `poIsSys M v` on a `POWord`. -/
theorem po_isSys_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsSys M v) env ↔ ∃ i : w.Pos, x = .inl i ∧ (w.eventAt i).isLeft := by
  simp only [poIsSys, realizeOpt_disj, po_isState_at w v env hx, po_isTrans_at w v env hx]
  constructor
  · rintro (⟨i, _, _, _, rfl, hev⟩ | ⟨i, _, _, rfl, hev⟩) <;> exact ⟨i, rfl, by simp [hev]⟩
  · rintro ⟨i, rfl, hl⟩
    cases hev : w.eventAt i with
    | inr _ => simp [hev] at hl
    | inl s =>
      rcases s with ⟨a', p | p⟩
      · by_cases hlt : a'.val < M.numStates
        · left; exact ⟨i, a'.val, hlt, p, rfl, by rw [hev]⟩
        · right; refine ⟨i, ⟨a'.val - M.numStates, by omega⟩, p, rfl, ?_⟩
          rw [hev]; congr 2; exact Fin.ext (by dsimp only; omega)
      · exact Fin.elim0 p

/-- Realization of `poIsEnv v` on a `POWord`. -/
theorem po_isEnv_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsEnv v) env ↔ ∃ i : w.Pos, x = .inl i ∧ (w.eventAt i).isRight := by
  simp only [poIsEnv, poIsOkE, poIsKoE, realizeOpt_disj, po_fActE_at w 0 v env hx,
    po_fActE_at w 1 v env hx]
  constructor
  · rintro (⟨i, _, _, rfl, hev, _⟩ | ⟨i, _, _, rfl, hev, _⟩) <;> exact ⟨i, rfl, by simp [hev]⟩
  · rintro ⟨i, rfl, hr⟩
    cases hev : w.eventAt i with
    | inl _ => simp [hev] at hr
    | inr e =>
      rcases e with ⟨a', p | p⟩
      · have h01 : a'.val = 0 ∨ a'.val = 1 := by omega
        rcases h01 with h0 | h1
        · left; exact ⟨i, a', p, rfl, hev, h0⟩
        · right; exact ⟨i, a', p, rfl, hev, h1⟩
      · exact Fin.elim0 p

/-- Realization of `poIsPos M v` on a `POWord`. -/
theorem po_isPos_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsPos M v) env ↔ ∃ i : w.Pos, x = .inl i := by
  simp only [poIsPos, realizeOpt_disj, po_isSys_at w v env hx, po_isEnv_at w v env hx]
  constructor
  · rintro (⟨i, rfl, _⟩ | ⟨i, rfl, _⟩) <;> exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    cases h : w.eventAt i
    · left; exact ⟨i, rfl, by simp [h]⟩
    · right; exact ⟨i, rfl, by simp [h]⟩

/-- Realization of `poIsFirst M 0` on a `POWord`. -/
theorem po_isFirst_0 {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env 0 = some x) :
    realizeOpt w.interp (poIsFirst M 0) env ↔ ∃ i : w.Pos, x = .inl i ∧ DataWord.posIdx i = 0 := by
  simp only [poIsFirst, realizeOpt_conj, realizeOpt_neg, realizeOpt_ex, po_isPos_at w 0 env hx]
  constructor
  · rintro ⟨⟨i, rfl⟩, hno⟩
    refine ⟨i, rfl, ?_⟩
    by_contra hne; apply hno
    cases w with
    | fin l =>
      dsimp only [DataWord.pos_fin] at i
      rw [DataWord.posIdx_fin] at hne
      refine ⟨.inl ⟨0, by omega⟩,
        (realize_fLt_at_gen (.fin l) _ (x := .inl ⟨0, by omega⟩) (y := .inl i)
          (by simp) (by simp [hx])).mpr
        ⟨⟨0, by omega⟩, i, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩⟩
    | inf f =>
      dsimp only [DataWord.pos_inf] at i
      rw [DataWord.posIdx_inf] at hne
      refine ⟨.inl (0 : ℕ),
        (realize_fLt_at_gen (.inf f) _ (x := .inl (0 : ℕ)) (y := .inl i)
          (by simp) (by simp [hx])).mpr
        ⟨(0 : ℕ), i, rfl, rfl,
          by rw [DataWord.posIdx_inf f 0, DataWord.posIdx_inf f i]; omega⟩⟩
  · rintro ⟨i, rfl, hi0⟩
    refine ⟨⟨i, rfl⟩, fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨j, i', _, hi', hji⟩ :=
      (realize_fLt_at_gen _ _ (x := m) (y := .inl i) (by simp) (by simp [hx])).mp hm
    cases hi'; omega

/-- Realization of `poIsLast M 0` on a `POWord`. -/
theorem po_isLast_0 {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env 0 = some x) :
    realizeOpt w.interp (poIsLast M 0) env ↔
      ∃ (l : List (Event (M.numStates + M.trans.length) 2 nS nE 0)) (h : w = .fin l)
        (i : Fin l.length), x = .inl (h ▸ i) ∧ i.val + 1 = l.length := by
  cases w with
  | inf f =>
    simp only [poIsLast, realizeOpt_conj, realizeOpt_neg, realizeOpt_ex,
      po_isPos_at (.inf f) 0 env hx]
    constructor
    · rintro ⟨⟨i, rfl⟩, hno⟩
      dsimp only [DataWord.pos_inf] at i
      exfalso; apply hno
      exact ⟨.inl (i + 1 : ℕ),
        (realize_fLt_at_gen (.inf f) _ (x := .inl i) (y := .inl (i + 1 : ℕ))
          (by simp [hx]) (by simp)).mpr ⟨i, (i + 1 : ℕ), rfl, rfl,
            by rw [DataWord.posIdx_inf f i, DataWord.posIdx_inf f (i + 1)]; omega⟩⟩
    · rintro ⟨_, h, _⟩; cases h
  | fin l =>
    simp only [poIsLast, realizeOpt_conj, realizeOpt_neg, realizeOpt_ex,
      po_isPos_at (.fin l) 0 env hx]
    constructor
    · rintro ⟨⟨i, rfl⟩, hno⟩
      dsimp only [DataWord.pos_fin] at i
      refine ⟨l, rfl, i, rfl, ?_⟩
      by_contra hne; apply hno
      exact ⟨.inl ⟨i.val + 1, by omega⟩,
        (realize_fLt_at_gen (.fin l) _ (x := .inl i) (y := .inl ⟨i.val + 1, by omega⟩)
          (by simp [hx]) (by simp)).mpr
          ⟨i, ⟨i.val + 1, by omega⟩, rfl, rfl, by simp [DataWord.posIdx_fin]⟩⟩
    · rintro ⟨l', h, i, rfl, hlast⟩
      cases h; refine ⟨⟨i, rfl⟩, fun ⟨m, hm⟩ => ?_⟩
      obtain ⟨i', j, hi', _, hij⟩ :=
        (realize_fLt_at_gen (.fin l) _ (x := .inl i) (y := m) (by simp [hx]) (by simp)).mp hm
      cases hi'
      dsimp only [DataWord.pos_fin] at j
      simp only [DataWord.posIdx_fin] at hij
      have := j.isLt; omega

/-- Realization of `poIsOp M op v` on a `POWord`. -/
theorem po_isOp_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (op : MinskyOp) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsOp M op v) env ↔
      ∃ (i : w.Pos) (k : Fin M.trans.length) (p : Fin nS),
        x = .inl i ∧ M.trans[k.val].op = op ∧
        w.eventAt i = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) := by
  simp only [poIsOp, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    split_ifs at h with hop
    · obtain ⟨i, a', p, rfl, hev, ha⟩ := (po_fActS_at w _ v env hx).mp h
      exact ⟨i, ⟨k, hk⟩, p, rfl, hop, by rw [hev]; congr 2; exact Fin.ext ha⟩
    · rw [realizeOpt_falsum] at h; exact False.elim h
  · rintro ⟨i, k, p, rfl, hop, hev⟩
    refine ⟨fActS (M.numStates + k.val) v, ⟨k.val, k.isLt, ?_⟩,
      (po_fActS_at w _ v env hx).mpr ⟨i, ⟨M.numStates + k.val, by omega⟩, p, rfl, hev, rfl⟩⟩
    rw [List.getElem?_eq_getElem k.isLt]; simp [hop]

/-- Realization of `poIsTransNotFrom M q v` on a `POWord`. -/
theorem po_isTransNotFrom_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (q v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsTransNotFrom M q v) env ↔
      ∃ (i : w.Pos) (k : Fin M.trans.length) (p : Fin nS),
        x = .inl i ∧ M.trans[k.val].src ≠ q ∧
        w.eventAt i = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) := by
  simp only [poIsTransNotFrom, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    split_ifs at h with hsrc
    · rw [realizeOpt_falsum] at h; exact False.elim h
    · obtain ⟨i, a', p, rfl, hev, ha⟩ := (po_fActS_at w _ v env hx).mp h
      exact ⟨i, ⟨k, hk⟩, p, rfl, hsrc, by rw [hev]; congr 2; exact Fin.ext ha⟩
  · rintro ⟨i, k, p, rfl, hsrc, hev⟩
    refine ⟨fActS (M.numStates + k.val) v, ⟨k.val, k.isLt, ?_⟩,
      (po_fActS_at w _ v env hx).mpr ⟨i, ⟨M.numStates + k.val, by omega⟩, p, rfl, hev, rfl⟩⟩
    rw [List.getElem?_eq_getElem k.isLt]; simp [hsrc]

/-- Realization of `poIsTransNotTo M q v` on a `POWord`. -/
theorem po_isTransNotTo_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (q v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsTransNotTo M q v) env ↔
      ∃ (i : w.Pos) (k : Fin M.trans.length) (p : Fin nS),
        x = .inl i ∧ M.trans[k.val].dst ≠ q ∧
        w.eventAt i = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) := by
  simp only [poIsTransNotTo, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    split_ifs at h with hdst
    · rw [realizeOpt_falsum] at h; exact False.elim h
    · obtain ⟨i, a', p, rfl, hev, ha⟩ := (po_fActS_at w _ v env hx).mp h
      exact ⟨i, ⟨k, hk⟩, p, rfl, hdst, by rw [hev]; congr 2; exact Fin.ext ha⟩
  · rintro ⟨i, k, p, rfl, hdst, hev⟩
    refine ⟨fActS (M.numStates + k.val) v, ⟨k.val, k.isLt, ?_⟩,
      (po_fActS_at w _ v env hx).mpr ⟨i, ⟨M.numStates + k.val, by omega⟩, p, rfl, hev, rfl⟩⟩
    rw [List.getElem?_eq_getElem k.isLt]; simp [hdst]

/-- Realization of `poIsStateNotInit M v` on a `POWord`. -/
theorem po_isStateNotInit_at {M : MinskyMachine} {nS nE : ℕ} (w : POWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (poIsStateNotInit M v) env ↔
      ∃ (i : w.Pos) (q : ℕ) (hq : q < M.numStates) (p : Fin nS),
        x = .inl i ∧ q ≠ M.initState ∧ w.eventAt i = .inl (⟨q, by omega⟩, .inl p) := by
  simp only [poIsStateNotInit, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    split_ifs at h with hqi
    · rw [realizeOpt_falsum] at h; exact False.elim h
    · obtain ⟨i, a', p, rfl, hev, ha⟩ := (po_fActS_at w q v env hx).mp h
      exact ⟨i, q, hq, p, rfl, hqi, by rw [hev]; congr 2; exact Fin.ext ha⟩
  · rintro ⟨i, q, hq, p, rfl, hqi, hev⟩
    refine ⟨fActS q v, ⟨q, hq, by simp [hqi]⟩,
      (po_fActS_at w q v env hx).mpr ⟨i, ⟨q, by omega⟩, p, rfl, hev, rfl⟩⟩

end Papers.arxiv_2307_04499
