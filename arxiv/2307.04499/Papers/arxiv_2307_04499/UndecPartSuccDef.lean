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
# Formula Construction and Semantics for `PartSynth(FO^2[~, +1])`

This module defines the `FO^2[~, +1]` reduction `redPartSucc` from two-counter Minsky machine
halting (used in Theorem 4, `th:twoeqplusone`, `main.tex:837-840`), proves syntactic fragment
membership (`IsFOtwoeqplusone`) and primitive recursiveness (`Primrec redPartSucc`), and provides
semantic realization lemmas for the component formulas.

## Main definitions

* `Papers.arxiv_2307_04499.phiPartSucc`: the `FO^2[~, +1]` synthesis specification for a Minsky
  machine `M`.
* `Papers.arxiv_2307_04499.redPartSucc`: the reduction `MinskyMachine → SynthInst`.

## Main results

* `Papers.arxiv_2307_04499.redPartSucc_isFOtwoeqplusone`: syntactic membership in `FO^2[~, +1]`.
* `Papers.arxiv_2307_04499.primrec_redPartSucc`: primitive recursiveness of `redPartSucc`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Formula construction for `PartSynth(FO^2[~, +1])` -/

/-- Formula asserting that variable `v` holds a System action of `redPartSucc M`. -/
@[expose]
def psIsSys (M : MinskyMachine) (v : ℕ) : RawFormula :=
  bigDisj ((List.range (M.numStates + M.trans.length)).map fun a => fActS a v)

/-- Formula asserting that variable `v` holds the Environment check action `chk`. -/
@[expose]
def psIsChk (v : ℕ) : RawFormula := fActE 0 v

/-- Formula asserting that variable `v` is a position (System or Environment action). -/
@[expose]
def psIsPos (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (psIsSys M v).disj (psIsChk v)

/-- Formula asserting that variable `v` is the first position of the word. -/
@[expose]
def psIsFirst (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (psIsPos M v).conj (RawFormula.ex (1 - v) (fSucc v (1 - v))).neg

/-- Formula asserting that variable `v` is the last position of the word. -/
@[expose]
def psIsLast (M : MinskyMachine) (v : ℕ) : RawFormula :=
  (psIsPos M v).conj (RawFormula.ex (1 - v) (fSucc (1 - v) v)).neg

/-- Formula asserting that variable `v` plays a transition of `M` performing counter op `op`. -/
@[expose]
def psIsOp (M : MinskyMachine) (op : MinskyOp) (v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => if t.op = op then fActS (M.numStates + k) v else .falsum
    | none => .falsum)

/-- Formula asserting that variable `v` plays a transition of `M` originating from state `q`. -/
@[expose]
def psIsTransFrom (M : MinskyMachine) (q v : ℕ) : RawFormula :=
  bigDisj ((List.range M.trans.length).map fun k =>
    match M.trans[k]? with
    | some t => if t.src = q then fActS (M.numStates + k) v else .falsum
    | none => .falsum)

/-- Formula asserting that counter operation `op` occurs at most once on each process. -/
@[expose]
def psUniqueOp (M : MinskyMachine) (op : MinskyOp) : RawFormula :=
  RawFormula.all 0 ((psIsOp M op 0).imp
    (RawFormula.all 1 (((fSim 0 1).conj (psIsOp M op 1)).imp (.equal 0 1))))

/-- Formula encoding a syntactically valid finite halting run of `M` with unique `inc`/`dec`
per process. -/
@[expose]
def psValidRun (M : MinskyMachine) : RawFormula :=
  RawFormula.bigConj
    [ RawFormula.ex 0 ((psIsFirst M 0).conj (fActS M.initState 0)),
      RawFormula.ex 0 ((psIsLast M 0).conj (fActS M.haltState 0)),
      RawFormula.all 0 (RawFormula.bigConj ((List.range M.numStates).map fun q =>
        (fActS q 0).imp (RawFormula.all 1 ((fSucc 1 0).imp (psIsTransFrom M q 1))))),
      RawFormula.all 0 (RawFormula.bigConj ((List.range M.trans.length).map fun k =>
        match M.trans[k]? with
        | some t => (fActS (M.numStates + k) 0).imp
            (RawFormula.ex 1 ((fSucc 1 0).conj (fActS t.dst 1)))
        | none => .verum)),
      psUniqueOp M (.inc false),
      psUniqueOp M (.inc true),
      psUniqueOp M (.dec false),
      psUniqueOp M (.dec true) ]

/-- Formula asserting that a System action immediately follows a `chk` action. -/
@[expose]
def psSysAfterChk (M : MinskyMachine) : RawFormula :=
  RawFormula.ex 0 ((psIsChk 0).conj (RawFormula.ex 1 ((fSucc 1 0).conj (psIsSys M 1))))

/-- Formula asserting that a `chk` action immediately follows another `chk` action. -/
@[expose]
def psChkAfterChk : RawFormula :=
  RawFormula.ex 0 ((psIsChk 0).conj (RawFormula.ex 1 ((fSucc 1 0).conj (psIsChk 1))))

/-- Formula witnessing a cheating decrement on counter `c` immediately before `chk`. -/
@[expose]
def psBadDec (M : MinskyMachine) (c : Bool) : RawFormula :=
  RawFormula.ex 0 ((psIsChk 0).conj
    (RawFormula.ex 1 ((fSucc 0 1).conj
      ((psIsOp M (.dec c) 1).conj
        (RawFormula.ex 0 ((fSim 0 1).conj (psIsOp M (.inc c) 0))).neg))))

/-- Formula witnessing a cheating zero-test on counter `c` immediately before `chk`. -/
@[expose]
def psBadZero (M : MinskyMachine) (c : Bool) : RawFormula :=
  (RawFormula.ex 0 ((psIsChk 0).conj (RawFormula.ex 1 ((fSucc 0 1).conj (psIsOp M (.zero c) 1)))))
    |>.conj
  (RawFormula.ex 0 ((psIsOp M (.inc c) 0).conj
    (RawFormula.ex 1 ((fSim 0 1).conj (psIsOp M (.dec c) 1))).neg))

/-- Formula asserting that Environment's `chk` caught a counter violation. -/
@[expose]
def psJustifiedChk (M : MinskyMachine) : RawFormula :=
  bigDisj [psBadDec M false, psBadDec M true, psBadZero M false, psBadZero M true]

/-- Formula asserting that at least one `chk` action occurs in the word. -/
@[expose]
def psHasChk : RawFormula := RawFormula.ex 0 (psIsChk 0)

/-- The `FO^2[~, +1]` synthesis specification `phiPartSucc M` for Theorem 4. -/
@[expose]
def phiPartSucc (M : MinskyMachine) : RawFormula :=
  (RawFormula.ex 0 (fProcE 0)).conj
    ((psHasChk.neg.imp (psValidRun M)).conj
     (psHasChk.imp ((psSysAfterChk M).neg.conj (psChkAfterChk.disj (psJustifiedChk M).neg))))

/-- Reduction from two-counter Minsky machines to `PartSynth(FO^2[~, +1])`. -/
@[expose]
def redPartSucc (M : MinskyMachine) : SynthInst :=
  ((M.numStates + M.trans.length, 1), phiPartSucc M)

theorem psUniqueOp_eq (M : MinskyMachine) (op : MinskyOp) :
    psUniqueOp M op =
      RawFormula.all 0 ((psIsOp M op 0).imp
        (RawFormula.all 1 (((fSim 0 1).conj (psIsOp M op 1)).imp (.equal 0 1)))) := rfl

theorem psValidRun_eq (M : MinskyMachine) :
    psValidRun M =
      RawFormula.bigConj
        [ RawFormula.ex 0 ((psIsFirst M 0).conj (fActS M.initState 0)),
          RawFormula.ex 0 ((psIsLast M 0).conj (fActS M.haltState 0)),
          RawFormula.all 0 (RawFormula.bigConj ((List.range M.numStates).map fun q =>
            (fActS q 0).imp (RawFormula.all 1 ((fSucc 1 0).imp (psIsTransFrom M q 1))))),
          RawFormula.all 0 (RawFormula.bigConj ((List.range M.trans.length).map fun k =>
            match M.trans[k]? with
            | some t => (fActS (M.numStates + k) 0).imp
                (RawFormula.ex 1 ((fSucc 1 0).conj (fActS t.dst 1)))
            | none => .verum)),
          psUniqueOp M (.inc false),
          psUniqueOp M (.inc true),
          psUniqueOp M (.dec false),
          psUniqueOp M (.dec true) ] := rfl

theorem psSysAfterChk_eq (M : MinskyMachine) :
    psSysAfterChk M =
      RawFormula.ex 0 ((psIsChk 0).conj (RawFormula.ex 1 ((fSucc 1 0).conj (psIsSys M 1)))) := rfl

theorem psChkAfterChk_eq :
    psChkAfterChk =
      RawFormula.ex 0 ((psIsChk 0).conj (RawFormula.ex 1 ((fSucc 1 0).conj (psIsChk 1)))) := rfl

theorem psBadDec_eq (M : MinskyMachine) (c : Bool) :
    psBadDec M c =
      RawFormula.ex 0 ((psIsChk 0).conj
        (RawFormula.ex 1 ((fSucc 0 1).conj
          ((psIsOp M (.dec c) 1).conj
            (RawFormula.ex 0 ((fSim 0 1).conj (psIsOp M (.inc c) 0))).neg)))) := rfl

theorem psBadZero_eq (M : MinskyMachine) (c : Bool) :
    psBadZero M c =
      ((RawFormula.ex 0 ((psIsChk 0).conj (RawFormula.ex 1 ((fSucc 0 1).conj
          (psIsOp M (.zero c) 1)))))).conj
        (RawFormula.ex 0 ((psIsOp M (.inc c) 0).conj
          (RawFormula.ex 1 ((fSim 0 1).conj (psIsOp M (.dec c) 1))).neg)) := rfl

theorem psJustifiedChk_eq (M : MinskyMachine) :
    psJustifiedChk M =
      bigDisj [psBadDec M false, psBadDec M true, psBadZero M false, psBadZero M true] := rfl

theorem phiPartSucc_eq (M : MinskyMachine) :
    phiPartSucc M =
      (RawFormula.ex 0 (fProcE 0)).conj
        ((psHasChk.neg.imp (psValidRun M)).conj
          (psHasChk.imp ((psSysAfterChk M).neg.conj
            (psChkAfterChk.disj (psJustifiedChk M).neg)))) := rfl

/-! ### Syntactic membership in `FO^2[~, +1]` -/

private lemma psIsSys_inFrag (M : MinskyMachine) {v : ℕ} (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false true (M.numStates + M.trans.length) 1 fv (psIsSys M v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
  exact InFrag.actS (List.mem_range.mp ha) hv hvf

private lemma psIsChk_inFrag {aS v : ℕ} (hv : v < 2) {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false true aS 1 fv (psIsChk v) :=
  InFrag.actE (by omega) hv hvf

private lemma psIsOp_inFrag (M : MinskyMachine) (op : MinskyOp) {v : ℕ} (hv : v < 2)
    {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false true (M.numStates + M.trans.length) 1 fv (psIsOp M op v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
  have hkt : k < M.trans.length := List.mem_range.mp hk
  cases h : M.trans[k]? with
  | none => exact InFrag.falsum
  | some t =>
    dsimp only; split_ifs
    · exact InFrag.actS (by omega) hv hvf
    · exact InFrag.falsum

private lemma psIsTransFrom_inFrag (M : MinskyMachine) (q : ℕ) {v : ℕ} (hv : v < 2)
    {fv : Set ℕ} (hvf : v ∈ fv) :
    InFrag false true (M.numStates + M.trans.length) 1 fv (psIsTransFrom M q v) := by
  refine InFrag.bigDisj fun φ hφ => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
  have hkt : k < M.trans.length := List.mem_range.mp hk
  cases h : M.trans[k]? with
  | none => exact InFrag.falsum
  | some t =>
    dsimp only; split_ifs
    · exact InFrag.actS (by omega) hv hvf
    · exact InFrag.falsum

/-- For any valid Minsky machine `M`, `redPartSucc M` belongs to `FO^2[~, +1]`. -/
theorem redPartSucc_isFOtwoeqplusone (M : MinskyMachine) (hM : M.Valid) :
    IsFOtwoeqplusone (redPartSucc M).1.1 (redPartSucc M).1.2 (redPartSucc M).2 := by
  rw [MinskyMachine.valid_iff] at hM
  refine InFrag.toIsFOtwoeqplusone ?_
  have hproc : InFrag false true (M.numStates + M.trans.length) 1 ∅ (RawFormula.ex 0 (fProcE 0)) :=
    InFrag.ex (by omega) (InFrag.procE (by omega) (by simp))
  have hhasChk : InFrag false true (M.numStates + M.trans.length) 1 ∅ psHasChk :=
    InFrag.ex (by omega) (psIsChk_inFrag (by omega) (by simp))
  have hfirst : InFrag false true (M.numStates + M.trans.length) 1 (insert 0 ∅) (psIsFirst M 0) :=
    ((psIsSys_inFrag M (by omega) (by simp)).disj (psIsChk_inFrag (by omega) (by simp))).conj
      (InFrag.ex (by omega) (InFrag.succ (by omega) (by omega) (by simp) (by simp))).neg
  have hlast : InFrag false true (M.numStates + M.trans.length) 1 (insert 0 ∅) (psIsLast M 0) :=
    ((psIsSys_inFrag M (by omega) (by simp)).disj (psIsChk_inFrag (by omega) (by simp))).conj
      (InFrag.ex (by omega) (InFrag.succ (by omega) (by omega) (by simp) (by simp))).neg
  have huniq : ∀ op, InFrag false true (M.numStates + M.trans.length) 1 ∅ (psUniqueOp M op) :=
    fun op => InFrag.all (by omega) ((psIsOp_inFrag M op (by omega) (by simp)).imp
      (InFrag.all (by omega)
        (((InFrag.sim (by omega) (by omega) (by simp) (by simp)).conj
          (psIsOp_inFrag M op (by omega) (by simp))).imp
          (InFrag.equal (by omega) (by omega) (by simp) (by simp)))))
  have hvr : InFrag false true (M.numStates + M.trans.length) 1 ∅ (psValidRun M) := by
    refine InFrag.bigConj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact InFrag.ex (by omega) (hfirst.conj (InFrag.actS (by omega) (by omega) (by simp)))
    · exact InFrag.ex (by omega) (hlast.conj (InFrag.actS (by omega) (by omega) (by simp)))
    · refine InFrag.all (by omega) (InFrag.bigConj fun ψ hψ => ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
      exact (InFrag.actS (by have := List.mem_range.mp hq; omega) (by omega) (by simp)).imp
        (InFrag.all (by omega) ((InFrag.succ (by omega) (by omega) (by simp) (by simp)).imp
          (psIsTransFrom_inFrag M q (by omega) (by simp))))
    · refine InFrag.all (by omega) (InFrag.bigConj fun ψ hψ => ?_)
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hψ
      have hkt : k < M.trans.length := List.mem_range.mp hk
      cases h : M.trans[k]? with
      | none => exact InFrag.verum
      | some t =>
        have htmem : t ∈ M.trans := by
          rw [List.getElem?_eq_getElem hkt, Option.some.injEq] at h
          rw [← h]; exact List.getElem_mem _
        have hdst := (hM.2.2.2 t htmem).2.1
        exact (InFrag.actS (by omega) (by omega) (by simp)).imp
          (InFrag.ex (by omega) ((InFrag.succ (by omega) (by omega) (by simp) (by simp)).conj
            (InFrag.actS (by omega) (by omega) (by simp))))
    · exact huniq (.inc false)
    · exact huniq (.inc true)
    · exact huniq (.dec false)
    · exact huniq (.dec true)
  have hsysAfter : InFrag false true (M.numStates + M.trans.length) 1 ∅ (psSysAfterChk M) :=
    InFrag.ex (by omega) ((psIsChk_inFrag (by omega) (by simp)).conj
      (InFrag.ex (by omega) ((InFrag.succ (by omega) (by omega) (by simp) (by simp)).conj
        (psIsSys_inFrag M (by omega) (by simp)))))
  have hchkAfter : InFrag false true (M.numStates + M.trans.length) 1 ∅ psChkAfterChk :=
    InFrag.ex (by omega) ((psIsChk_inFrag (by omega) (by simp)).conj
      (InFrag.ex (by omega) ((InFrag.succ (by omega) (by omega) (by simp) (by simp)).conj
        (psIsChk_inFrag (by omega) (by simp)))))
  have hbadDec : ∀ c, InFrag false true (M.numStates + M.trans.length) 1 ∅ (psBadDec M c) :=
    fun c => InFrag.ex (by omega) ((psIsChk_inFrag (by omega) (by simp)).conj
      (InFrag.ex (by omega) ((InFrag.succ (by omega) (by omega) (by simp) (by simp)).conj
        ((psIsOp_inFrag M (.dec c) (by omega) (by simp)).conj
          (InFrag.ex (by omega) ((InFrag.sim (by omega) (by omega) (by simp) (by simp)).conj
            (psIsOp_inFrag M (.inc c) (by omega) (by simp)))).neg))))
  have hbadZero : ∀ c, InFrag false true (M.numStates + M.trans.length) 1 ∅ (psBadZero M c) :=
    fun c => (InFrag.ex (by omega) ((psIsChk_inFrag (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.succ (by omega) (by omega) (by simp) (by simp)).conj
          (psIsOp_inFrag M (.zero c) (by omega) (by simp)))))).conj
      (InFrag.ex (by omega) ((psIsOp_inFrag M (.inc c) (by omega) (by simp)).conj
        (InFrag.ex (by omega) ((InFrag.sim (by omega) (by omega) (by simp) (by simp)).conj
          (psIsOp_inFrag M (.dec c) (by omega) (by simp)))).neg))
  have hjust : InFrag false true (M.numStates + M.trans.length) 1 ∅ (psJustifiedChk M) := by
    refine InFrag.bigDisj fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact hbadDec false
    · exact hbadDec true
    · exact hbadZero false
    · exact hbadZero true
  exact hproc.conj ((hhasChk.neg.imp hvr).conj
    (hhasChk.imp (hsysAfter.neg.conj (hchkAfter.disj hjust.neg))))

/-! ### Primitive recursiveness of `redPartSucc` -/

private lemma primrec_psIsOp (op : MinskyOp) (v : ℕ) :
    Primrec fun M : MinskyMachine => psIsOp M op v := by
  have hlen : Primrec fun M : MinskyMachine => M.trans.length :=
    Primrec.list_length.comp MinskyMachine.primrec_trans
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
    hlen hbody)

private lemma primrec_psIsSys (v : ℕ) : Primrec fun M : MinskyMachine => psIsSys M v := by
  have haS : Primrec fun M : MinskyMachine => M.numStates + M.trans.length :=
    Primrec.nat_add.comp MinskyMachine.primrec_numStates
      (Primrec.list_length.comp MinskyMachine.primrec_trans)
  exact primrec_bigDisj.comp
    (primrec_list_map_range haS (primrec_fActS Primrec.snd (Primrec.const v)))

private lemma primrec_psIsTransFrom (v : ℕ) :
    Primrec fun p : MinskyMachine × ℕ => psIsTransFrom p.1 p.2 v := by
  let fNat : (ℕ × ℕ) × List ℕ → RawFormula := fun z =>
    bigDisj ((List.range z.2.length).map fun k =>
      match z.2[k]? with
      | none => RawFormula.falsum
      | some s => if s = z.1.2 then fActS (z.1.1 + k) v else RawFormula.falsum)
  have hfNat : Primrec fNat := by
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
        if r.2 = r.1.1.2 then fActS r.1.1.1 v else RawFormula.falsum :=
      Primrec.ite
        (Primrec.eq.comp Primrec.snd
          ((Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp
            ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × Option ℕ → ℕ × ℕ)).comp Primrec.fst)))
        (primrec_fActS
          ((Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)).comp
            ((Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × Option ℕ → ℕ × ℕ)).comp Primrec.fst))
          (Primrec.const v))
        (Primrec.const RawFormula.falsum)
    have hopt : Primrec fun z : (ℕ × ℕ) × Option ℕ =>
        match z.2 with
        | none => RawFormula.falsum
        | some s => if s = z.1.2 then fActS z.1.1 v else RawFormula.falsum :=
      (Primrec.option_casesOn
        (Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × Option ℕ → Option ℕ))
        (Primrec.const RawFormula.falsum) hcore.to₂).of_eq fun z => by cases z.2 <;> rfl
    exact primrec_bigDisj.comp (primrec_list_map_range
      (Primrec.list_length.comp Primrec.snd) (hopt.comp hproj))
  have hsrcs : Primrec fun M : MinskyMachine => M.trans.map MinskyTrans.src :=
    Primrec.list_map MinskyMachine.primrec_trans (MinskyTrans.primrec_src.comp Primrec.snd).to₂
  have hto : Primrec fun p : MinskyMachine × ℕ =>
      ((p.1.numStates, p.2), p.1.trans.map MinskyTrans.src) :=
    Primrec.pair
      (Primrec.pair (MinskyMachine.primrec_numStates.comp Primrec.fst) Primrec.snd)
      (hsrcs.comp Primrec.fst)
  exact (hfNat.comp hto).of_eq fun p => by
    dsimp only [fNat, psIsTransFrom]
    rw [List.length_map]
    congr 1; apply List.map_congr_left; intro k _
    rw [List.getElem?_map]; cases p.1.trans[k]? <;> rfl

/-- The reduction `redPartSucc : MinskyMachine → SynthInst` is primitive recursive. -/
theorem primrec_redPartSucc : Primrec redPartSucc := by
  have haS : Primrec fun M : MinskyMachine => M.numStates + M.trans.length :=
    Primrec.nat_add.comp MinskyMachine.primrec_numStates
      (Primrec.list_length.comp MinskyMachine.primrec_trans)
  have hpos0 : Primrec fun M : MinskyMachine => psIsPos M 0 :=
    primrec_disj (primrec_psIsSys 0) (Primrec.const (psIsChk 0))
  have hfirst : Primrec fun M : MinskyMachine => psIsFirst M 0 :=
    RawFormula.primrec_conj hpos0 (Primrec.const (RawFormula.ex 1 (fSucc 0 1)).neg)
  have hlast : Primrec fun M : MinskyMachine => psIsLast M 0 :=
    RawFormula.primrec_conj hpos0 (Primrec.const (RawFormula.ex 1 (fSucc 1 0)).neg)
  have hinitF : Primrec fun M : MinskyMachine =>
      RawFormula.ex 0 ((psIsFirst M 0).conj (fActS M.initState 0)) :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hfirst
        (primrec_fActS MinskyMachine.primrec_initState (Primrec.const 0)))
  have hhaltF : Primrec fun M : MinskyMachine =>
      RawFormula.ex 0 ((psIsLast M 0).conj (fActS M.haltState 0)) :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj hlast
        (primrec_fActS MinskyMachine.primrec_haltState (Primrec.const 0)))
  have hstepState : Primrec fun M : MinskyMachine =>
      RawFormula.all 0 (RawFormula.bigConj ((List.range M.numStates).map fun q =>
        (fActS q 0).imp (RawFormula.all 1 ((fSucc 1 0).imp (psIsTransFrom M q 1))))) :=
    RawFormula.primrec_all (Primrec.const 0) (RawFormula.primrec_bigConj.comp
      (primrec_list_map_range MinskyMachine.primrec_numStates
        (RawFormula.primrec_imp
          (primrec_fActS (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
            (Primrec.const 0))
          (RawFormula.primrec_all (Primrec.const 1)
            (RawFormula.primrec_imp (Primrec.const (fSucc 1 0)) (primrec_psIsTransFrom 1))))))
  have hstepTrans : Primrec fun M : MinskyMachine =>
      RawFormula.all 0 (RawFormula.bigConj ((List.range M.trans.length).map fun k =>
        match M.trans[k]? with
        | some t => (fActS (M.numStates + k) 0).imp
            (RawFormula.ex 1 ((fSucc 1 0).conj (fActS t.dst 1)))
        | none => .verum)) := by
    have hbody : Primrec fun p : MinskyMachine × ℕ =>
        match p.1.trans[p.2]? with
        | some t => (fActS (p.1.numStates + p.2) 0).imp
            (RawFormula.ex 1 ((fSucc 1 0).conj (fActS t.dst 1)))
        | none => .verum :=
      primrec_match_trans
        (fsome := fun (p : MinskyMachine × ℕ) (t : MinskyTrans) =>
          (fActS (p.1.numStates + p.2) 0).imp
            (RawFormula.ex 1 ((fSucc 1 0).conj (fActS t.dst 1))))
        (Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine))
        (Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ))
        (Primrec.const RawFormula.verum)
        (RawFormula.primrec_imp
          (primrec_fActS
            (Primrec.nat_add.comp
              (MinskyMachine.primrec_numStates.comp
                ((Primrec.fst : Primrec (Prod.fst : MinskyMachine × ℕ → MinskyMachine)).comp
                  (Primrec.fst : Primrec
                    (Prod.fst : (MinskyMachine × ℕ) × MinskyTrans → MinskyMachine × ℕ))))
              ((Primrec.snd : Primrec (Prod.snd : MinskyMachine × ℕ → ℕ)).comp
                (Primrec.fst : Primrec
                  (Prod.fst : (MinskyMachine × ℕ) × MinskyTrans → MinskyMachine × ℕ))))
            (Primrec.const 0))
          (RawFormula.primrec_ex (Primrec.const 1)
            (RawFormula.primrec_conj (Primrec.const (fSucc 1 0))
              (primrec_fActS
                (MinskyTrans.primrec_dst.comp
                  (Primrec.snd : Primrec
                    (Prod.snd : (MinskyMachine × ℕ) × MinskyTrans → MinskyTrans)))
                (Primrec.const 1)))))
    exact RawFormula.primrec_all (Primrec.const 0) (RawFormula.primrec_bigConj.comp
      (primrec_list_map_range (Primrec.list_length.comp MinskyMachine.primrec_trans) hbody))
  have huniq : ∀ op, Primrec fun M : MinskyMachine => psUniqueOp M op := fun op =>
    RawFormula.primrec_all (Primrec.const 0) (RawFormula.primrec_imp (primrec_psIsOp op 0)
      (RawFormula.primrec_all (Primrec.const 1)
        (RawFormula.primrec_imp
          (RawFormula.primrec_conj (Primrec.const (fSim 0 1)) (primrec_psIsOp op 1))
          (Primrec.const (RawFormula.equal 0 1)))))
  have hvr : Primrec psValidRun :=
    RawFormula.primrec_bigConj.comp
      (Primrec.list_cons.comp hinitF
        (Primrec.list_cons.comp hhaltF
          (Primrec.list_cons.comp hstepState
            (Primrec.list_cons.comp hstepTrans
              (Primrec.list_cons.comp (huniq (.inc false))
                (Primrec.list_cons.comp (huniq (.inc true))
                  (Primrec.list_cons.comp (huniq (.dec false))
                    (Primrec.list_cons.comp (huniq (.dec true)) (Primrec.const [])))))))))
  have hsysAfter : Primrec psSysAfterChk :=
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj (Primrec.const (psIsChk 0))
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fSucc 1 0)) (primrec_psIsSys 1))))
  have hbadDec : ∀ c, Primrec fun M : MinskyMachine => psBadDec M c := fun c =>
    RawFormula.primrec_ex (Primrec.const 0)
      (RawFormula.primrec_conj (Primrec.const (psIsChk 0))
        (RawFormula.primrec_ex (Primrec.const 1)
          (RawFormula.primrec_conj (Primrec.const (fSucc 0 1))
            (RawFormula.primrec_conj (primrec_psIsOp (.dec c) 1)
              (RawFormula.primrec_neg
                (RawFormula.primrec_ex (Primrec.const 0)
                  (RawFormula.primrec_conj (Primrec.const (fSim 0 1))
                    (primrec_psIsOp (.inc c) 0))))))))
  have hbadZero : ∀ c, Primrec fun M : MinskyMachine => psBadZero M c := fun c =>
    RawFormula.primrec_conj
      (RawFormula.primrec_ex (Primrec.const 0)
        (RawFormula.primrec_conj (Primrec.const (psIsChk 0))
          (RawFormula.primrec_ex (Primrec.const 1)
            (RawFormula.primrec_conj (Primrec.const (fSucc 0 1)) (primrec_psIsOp (.zero c) 1)))))
      (RawFormula.primrec_ex (Primrec.const 0)
        (RawFormula.primrec_conj (primrec_psIsOp (.inc c) 0)
          (RawFormula.primrec_neg
            (RawFormula.primrec_ex (Primrec.const 1)
              (RawFormula.primrec_conj (Primrec.const (fSim 0 1)) (primrec_psIsOp (.dec c) 1))))))
  have hjust : Primrec psJustifiedChk :=
    primrec_bigDisj.comp
      (Primrec.list_cons.comp (hbadDec false)
        (Primrec.list_cons.comp (hbadDec true)
          (Primrec.list_cons.comp (hbadZero false)
            (Primrec.list_cons.comp (hbadZero true) (Primrec.const [])))))
  have hphi : Primrec phiPartSucc :=
    RawFormula.primrec_conj (Primrec.const (RawFormula.ex 0 (fProcE 0)))
      (RawFormula.primrec_conj
        (RawFormula.primrec_imp (Primrec.const psHasChk.neg) hvr)
        (RawFormula.primrec_imp (Primrec.const psHasChk)
          (RawFormula.primrec_conj (RawFormula.primrec_neg hsysAfter)
            (primrec_disj (Primrec.const psChkAfterChk) (RawFormula.primrec_neg hjust)))))
  exact Primrec.pair (Primrec.pair haS (Primrec.const 1)) hphi

/-! ### Semantic evaluation lemmas for `phiPartSucc` -/

/-- Shorthand for a partitioned data word over the alphabet of `redPartSucc M`. -/
abbrev PSWord (M : MinskyMachine) (nS nE : ℕ) :=
  DataWord (M.numStates + M.trans.length) 1 nS nE 0

/-- Realization of `fActS a v` on a `PSWord`. -/
theorem realize_ps_fActS_at {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) (a v : ℕ)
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

/-- Realization of `psIsChk v` on a `PSWord`. -/
theorem realize_psIsChk_at {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (psIsChk v) env ↔
      ∃ (i : w.Pos), x = .inl i ∧ (w.eventAt i).isRight := by
  rw [psIsChk, realize_fActE_at_gen w 0 v env hx]
  constructor
  · rintro ⟨i, _, _, rfl, hev, _⟩
    exact ⟨i, rfl, by simp [hev]⟩
  · rintro ⟨i, rfl, hr⟩
    cases hev : w.eventAt i with
    | inl _ => simp [hev] at hr
    | inr e => exact ⟨i, e.1, e.2, rfl, hev, by omega⟩

/-- Realization of `psIsSys M v` on a `PSWord`. -/
theorem realize_psIsSys_at {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (psIsSys M v) env ↔
      ∃ (i : w.Pos), x = .inl i ∧ (w.eventAt i).isLeft := by
  simp only [psIsSys, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨a, _, rfl⟩, h⟩
    obtain ⟨i, _, _, rfl, hev, _⟩ := (realize_ps_fActS_at w a v env hx).mp h
    exact ⟨i, rfl, by simp [hev]⟩
  · rintro ⟨i, rfl, hl⟩
    cases hev : w.eventAt i with
    | inr _ => simp [hev] at hl
    | inl s =>
      rcases s with ⟨a', p | p⟩
      · refine ⟨fActS a'.val v, ⟨a'.val, a'.isLt, rfl⟩, ?_⟩
        exact (realize_ps_fActS_at w a'.val v env hx).mpr ⟨i, a', p, rfl, hev, rfl⟩
      · exact Fin.elim0 p

/-- Realization of `psIsPos M v` on a `PSWord`. -/
theorem realize_psIsPos_at {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (psIsPos M v) env ↔ ∃ i : w.Pos, x = .inl i := by
  simp only [psIsPos, realizeOpt_disj, realize_psIsSys_at w v env hx,
    realize_psIsChk_at w v env hx]
  constructor
  · rintro (⟨i, rfl, _⟩ | ⟨i, rfl, _⟩) <;> exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    cases h : w.eventAt i
    · left; exact ⟨i, rfl, by simp [h]⟩
    · right; exact ⟨i, rfl, by simp [h]⟩

/-- Realization of `psIsFirst M 0` on a `PSWord`. -/
theorem realize_psIsFirst_0 {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env 0 = some x) :
    realizeOpt w.interp (psIsFirst M 0) env ↔ ∃ i : w.Pos, x = .inl i ∧ DataWord.posIdx i = 0 := by
  simp only [psIsFirst, realizeOpt_conj, realizeOpt_neg, realizeOpt_ex,
    realize_psIsPos_at w 0 env hx]
  constructor
  · rintro ⟨⟨i, rfl⟩, hno⟩
    refine ⟨i, rfl, ?_⟩
    by_contra hne
    apply hno
    cases w with
    | fin l =>
      dsimp only [DataWord.pos_fin] at i
      rw [DataWord.posIdx_fin] at hne
      refine ⟨.inl ⟨i.val - 1, by omega⟩, ?_⟩
      rw [realize_fSucc_at_gen (.fin l) _ (x := .inl i) (y := .inl ⟨i.val - 1, by omega⟩)
        (by simp [hx]) (by simp)]
      exact ⟨i, ⟨i.val - 1, by omega⟩, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩
    | inf f =>
      dsimp only [DataWord.pos_inf] at i
      rw [DataWord.posIdx_inf] at hne
      refine ⟨.inl (i - 1 : ℕ), ?_⟩
      rw [realize_fSucc_at_gen (.inf f) _ (x := .inl i) (y := .inl (i - 1 : ℕ))
        (by simp [hx]) (by simp)]
      exact ⟨i, (i - 1 : ℕ), rfl, rfl,
        by rw [DataWord.posIdx_inf f i, DataWord.posIdx_inf f (i - 1)]; omega⟩
  · rintro ⟨i, rfl, hi0⟩
    refine ⟨⟨i, rfl⟩, fun ⟨m, hm⟩ => ?_⟩
    rw [realize_fSucc_at_gen _ _ (x := .inl i) (y := m) (by simp [hx]) (by simp)] at hm
    obtain ⟨i', j', h1, _, hij⟩ := hm
    cases h1; omega

/-- Realization of `psIsLast M 0` on a `PSWord`. -/
theorem realize_psIsLast_0 {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env 0 = some x) :
    realizeOpt w.interp (psIsLast M 0) env ↔
      ∃ (l : List (Event (M.numStates + M.trans.length) 1 nS nE 0)) (h : w = .fin l)
        (i : Fin l.length), x = .inl (h ▸ i) ∧ i.val + 1 = l.length := by
  cases w with
  | inf f =>
    simp only [psIsLast, realizeOpt_conj, realizeOpt_neg, realizeOpt_ex,
      realize_psIsPos_at (.inf f) 0 env hx]
    constructor
    · rintro ⟨⟨i, rfl⟩, hno⟩
      dsimp only [DataWord.pos_inf] at i
      exfalso; apply hno
      refine ⟨.inl (i + 1 : ℕ), ?_⟩
      rw [realize_fSucc_at_gen (.inf f) _ (x := .inl (i + 1 : ℕ)) (y := .inl i)
        (by simp) (by simp [hx])]
      exact ⟨(i + 1 : ℕ), i, rfl, rfl,
        by rw [DataWord.posIdx_inf f (i + 1), DataWord.posIdx_inf f i]⟩
    · rintro ⟨_, h, _⟩; cases h
  | fin l =>
    simp only [psIsLast, realizeOpt_conj, realizeOpt_neg, realizeOpt_ex,
      realize_psIsPos_at (.fin l) 0 env hx]
    constructor
    · rintro ⟨⟨i, rfl⟩, hno⟩
      dsimp only [DataWord.pos_fin] at i
      refine ⟨l, rfl, i, rfl, ?_⟩
      by_contra hne
      have hlt : i.val + 1 < l.length := by omega
      apply hno
      refine ⟨.inl ⟨i.val + 1, hlt⟩, ?_⟩
      rw [realize_fSucc_at_gen (.fin l) _ (x := .inl ⟨i.val + 1, hlt⟩) (y := .inl i)
        (by simp) (by simp [hx])]
      exact ⟨⟨i.val + 1, hlt⟩, i, rfl, rfl, by simp [DataWord.posIdx_fin]⟩
    · rintro ⟨l', h, i, rfl, hlast⟩
      cases h
      refine ⟨⟨i, rfl⟩, fun ⟨m, hm⟩ => ?_⟩
      rw [realize_fSucc_at_gen (.fin l) _ (x := m) (y := .inl i) (by simp) (by simp [hx])] at hm
      obtain ⟨j', i', _, h2, hij⟩ := hm
      cases h2
      dsimp only [DataWord.pos_fin] at j'
      simp only [DataWord.posIdx_fin] at hij
      have := j'.isLt; omega

/-- Realization of `psIsOp M op v` on a `PSWord`. -/
theorem realize_psIsOp_at {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) (op : MinskyOp)
    (v : ℕ) (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (psIsOp M op v) env ↔
      ∃ (i : w.Pos) (k : Fin M.trans.length) (p : Fin nS),
        x = .inl i ∧ M.trans[k.val].op = op ∧
        w.eventAt i = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) := by
  simp only [psIsOp, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    split_ifs at h with hop
    · obtain ⟨i, a', p, rfl, hev, ha⟩ := (realize_ps_fActS_at w _ v env hx).mp h
      refine ⟨i, ⟨k, hk⟩, p, rfl, hop, ?_⟩
      have ha' : a' = ⟨M.numStates + k, by omega⟩ := Fin.ext ha
      rwa [ha'] at hev
    · rw [realizeOpt_falsum] at h; exact False.elim h
  · rintro ⟨i, k, p, rfl, hop, hev⟩
    refine ⟨fActS (M.numStates + k.val) v, ⟨k.val, k.isLt, ?_⟩, ?_⟩
    · rw [List.getElem?_eq_getElem k.isLt]; simp [hop]
    · exact (realize_ps_fActS_at w _ v env hx).mpr
        ⟨i, ⟨M.numStates + k.val, by omega⟩, p, rfl, hev, rfl⟩

/-- Realization of `psIsTransFrom M q v` on a `PSWord`. -/
theorem realize_psIsTransFrom_at {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) (q v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (psIsTransFrom M q v) env ↔
      ∃ (i : w.Pos) (k : Fin M.trans.length) (p : Fin nS),
        x = .inl i ∧ M.trans[k.val].src = q ∧
        w.eventAt i = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) := by
  simp only [psIsTransFrom, realizeOpt_bigDisj, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h⟩
    rw [List.getElem?_eq_getElem hk] at h; dsimp only at h
    split_ifs at h with hsrc
    · obtain ⟨i, a', p, rfl, hev, ha⟩ := (realize_ps_fActS_at w _ v env hx).mp h
      refine ⟨i, ⟨k, hk⟩, p, rfl, hsrc, ?_⟩
      have ha' : a' = ⟨M.numStates + k, by omega⟩ := Fin.ext ha
      rwa [ha'] at hev
    · rw [realizeOpt_falsum] at h; exact False.elim h
  · rintro ⟨i, k, p, rfl, hsrc, hev⟩
    refine ⟨fActS (M.numStates + k.val) v, ⟨k.val, k.isLt, ?_⟩, ?_⟩
    · rw [List.getElem?_eq_getElem k.isLt]; simp [hsrc]
    · exact (realize_ps_fActS_at w _ v env hx).mpr
        ⟨i, ⟨M.numStates + k.val, by omega⟩, p, rfl, hev, rfl⟩

/-- Realization of `psHasChk` on a `PSWord`. -/
theorem realize_psHasChk {M : MinskyMachine} {nS nE : ℕ} (w : PSWord M nS nE) :
    w.Models psHasChk ↔ ∃ i : w.Pos, (w.eventAt i).isRight := by
  rw [DataWord.models_iff, psHasChk, realizeOpt_ex]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨i, _, hr⟩ := (realize_psIsChk_at w 0 _ (x := m) (by simp)).mp hm
    exact ⟨i, hr⟩
  · rintro ⟨i, hr⟩
    exact ⟨.inl i, (realize_psIsChk_at w 0 _ (by simp)).mpr ⟨i, rfl, hr⟩⟩

end Papers.arxiv_2307_04499
