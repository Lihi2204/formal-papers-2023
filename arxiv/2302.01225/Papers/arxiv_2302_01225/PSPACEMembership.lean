module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Papers.arxiv_2302_01225.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Data.List.Enum

/-!
# `PSPACE` Membership for Binary PFA Careful Synchronization

This module defines the explicit binary-alphabet PFA representation `BinaryPFA`, its canonical
encoding `encBinaryPFA`, the decision problem `BinaryCarefulSync`, and proves that
`BinaryCarefulSync ∈ Cslib.Complexity.PSPACE encBinaryPFA` via Fact 1 (`fact1_iff`) and Savitch's
reachability algorithm (`Cslib.Reachability.exists_polyBounded_space_savitch`).

## Main definitions

* `Papers.arxiv_2302_01225.BinaryPFA`, `encBinaryPFA`: explicit transition-table representation
  and binary bitstring encoding of a binary-alphabet PFA (`|Σ| = 2`).
* `Papers.arxiv_2302_01225.BinaryCarefulSync`: the decision problem of checking whether a binary
  PFA is carefully synchronizing.

## Main results

* `Papers.arxiv_2302_01225.binaryCarefulSync_mem_PSPACE`: membership in `PSPACE`.

## References

* V. Vorel, *Subset synchronization and careful synchronization of binary finite automata*,
  Int. J. Found. Comput. Sci. 27 (2016), 557–578.
* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 2, Fact 1 and Theorem (`main.tex:138-148`).
-/

public section

namespace Papers.arxiv_2302_01225

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### Explicit Binary PFA Instances and Encoding -/

/-- Explicit transition-table representation of a binary-alphabet PFA (`|Σ| = 2`). Entry `q`
stores `(δ(q, false), δ(q, true))`; a target `some j` with `j < table.length` transitions to state
`⟨j, _⟩`, while `none` (or an out-of-range index) is undefined. -/
@[ext]
structure BinaryPFA where
  /-- List of per-state transition pairs `(δ(q, false), δ(q, true))`. -/
  table : List (Option ℕ × Option ℕ)
  deriving DecidableEq, Inhabited

/-- Canonical bitstring encoding of `BinaryPFA` using framed lists of binary-encoded state
indices (`Θ(|Q| log |Q|)` bits for valid transition tables). -/
@[expose]
def encBinaryPFA : BinaryPFA ↪ List Bool :=
  ⟨fun A => encList (encPair (encOption encNat) (encOption encNat)) A.table,
    fun _ _ h => BinaryPFA.ext ((encList _).injective h)⟩

namespace BinaryPFA

/-- Single-step transition of a `BinaryPFA` on `Fin A.table.length` and alphabet `Bool`. -/
@[expose]
def trBool (A : BinaryPFA) (q : Fin A.table.length) (b : Bool) : Option (Fin A.table.length) :=
  match if b then A.table[q.val].2 else A.table[q.val].1 with
  | none => none
  | some j => if h : j < A.table.length then some ⟨j, h⟩ else none

/-- The mathematical `PFA (Fin A.table.length) Bool` represented by `A : BinaryPFA`. -/
@[expose]
def toPFA (A : BinaryPFA) : PFA (Fin A.table.length) Bool where
  tr := A.trBool

/-- Transition rule of `A.toPFA` in terms of the lookup table `A.table`. -/
theorem toPFA_tr_eq (A : BinaryPFA) (q : Fin A.table.length) (b : Bool) :
    A.toPFA.tr q b =
      match if b then A.table[q.val].2 else A.table[q.val].1 with
      | none => none
      | some j => if h : j < A.table.length then some ⟨j, h⟩ else none := rfl

/-- Build a `BinaryPFA` representing any finite binary `PFA (Fin n) Bool`. -/
@[expose]
def ofPFA {n : ℕ} (M : PFA (Fin n) Bool) : BinaryPFA where
  table := (List.finRange n).map fun q =>
    ((M.tr q false).map Fin.val, (M.tr q true).map Fin.val)

theorem ofPFA_table_length {n : ℕ} (M : PFA (Fin n) Bool) :
    (ofPFA M).table.length = n := by
  simp [ofPFA]

/-- Every `PFA (Fin n) Bool` is faithfully represented by `BinaryPFA.ofPFA M`. -/
theorem ofPFA_trBool {n : ℕ} (M : PFA (Fin n) Bool) (q : Fin (ofPFA M).table.length) (b : Bool) :
    ((ofPFA M).trBool q b).map Fin.val =
      (M.tr ⟨q.val, by simpa [ofPFA] using q.isLt⟩ b).map Fin.val := by
  have hq : q.val < n := by simpa [ofPFA] using q.isLt
  unfold trBool
  have hget : (ofPFA M).table[q.val] =
      ((M.tr ⟨q.val, hq⟩ false).map Fin.val, (M.tr ⟨q.val, hq⟩ true).map Fin.val) := by
    simp [ofPFA]
  rw [hget]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases h : M.tr ⟨q.val, hq⟩ false with
    | none => rfl
    | some r =>
      have hr : r.val < (ofPFA M).table.length := by simp [ofPFA]
      simp [hr]
  · cases h : M.tr ⟨q.val, hq⟩ true with
    | none => rfl
    | some r =>
      have hr : r.val < (ofPFA M).table.length := by simp [ofPFA]
      simp [hr]

end BinaryPFA

/-- The decision problem of checking whether a binary-alphabet PFA (`|Σ| = 2`) is carefully
synchronizing (`main.tex:146-148`). -/
@[expose]
def BinaryCarefulSync : Set BinaryPFA :=
  {A | A.toPFA.IsCarefullySynchronizing}

/-! ### Membership in `PSPACE` via Savitch Reachability -/

private def pspaceWidth (A : BinaryPFA) : ℕ :=
  A.table.length + 1

private def startWord (A : BinaryPFA) : List Bool :=
  false :: List.replicate A.table.length true

private def acceptWord (A : BinaryPFA) : List Bool :=
  true :: List.replicate A.table.length false

private def setOfBits (n : ℕ) (u : List Bool) : Set (Fin n) :=
  {i | u.getD i.val false = true}

private def bitsOfSet {n : ℕ} (S : Set (Fin n)) [DecidablePred (· ∈ S)] : List Bool :=
  (List.range n).map fun i => if h : i < n then decide (⟨i, h⟩ ∈ S) else false

private theorem length_bitsOfSet {n : ℕ} (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    (bitsOfSet S).length = n := by
  simp [bitsOfSet]

private theorem setOfBits_bitsOfSet {n : ℕ} (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    setOfBits n (bitsOfSet S) = S := by
  ext i
  simp [setOfBits, bitsOfSet]

private theorem setOfBits_replicate_true (n : ℕ) :
    setOfBits n (List.replicate n true) = Set.univ := by
  ext i
  simp [setOfBits, List.getD_eq_getElem?_getD]

private def stepBit (A : BinaryPFA) (b : Bool) (u v : List Bool) : Bool :=
  let n := A.table.length
  let defAll := A.table.zipIdx.all fun p =>
    !(u.getD p.2 false) ||
      (if b then p.1.2 else p.1.1).elim false (fun j => decide (j < n))
  let imgEq := (List.range n).all fun k =>
    decide (v.getD k false = A.table.zipIdx.any fun p =>
      u.getD p.2 false && decide ((if b then p.1.2 else p.1.1) = some k))
  defAll && imgEq

private def wordEdge (A : BinaryPFA) (x y : List Bool) : Bool :=
  let n := A.table.length
  decide (x.length = n + 1) && decide (y.length = n + 1) &&
    !(x.headD true) &&
    if y.headD false then
      decide (y.tail = List.replicate n false) && decide (x.tail.count true = 1)
    else
      stepBit A false x.tail y.tail || stepBit A true x.tail y.tail

private theorem stepBit_eq_true_iff (A : BinaryPFA) (b : Bool) (u v : List Bool) :
    stepBit A b u v = true ↔
      A.toPFA.stepSet (setOfBits A.table.length u) b = some (setOfBits A.table.length v) := by
  rw [PFA.stepSet_eq_some_iff]
  unfold stepBit
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_zipIdx_iff_getElem?,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  have htr : ∀ (i j : Fin A.table.length),
      A.toPFA.tr i b = some j ↔
        (if b then A.table[i.val].2 else A.table[i.val].1) = some j.val := by
    intro i j
    change A.trBool i b = some j ↔ _
    unfold BinaryPFA.trBool
    cases h : (if b then A.table[i.val].2 else A.table[i.val].1) with
    | none => simp
    | some m =>
      by_cases hm : m < A.table.length
      · simp [hm, Fin.ext_iff]
      · simp only [hm, ↓reduceDIte, reduceCtorEq, false_iff, Option.some.injEq]
        intro heq
        exact hm (heq ▸ j.isLt)
  have htrSome : ∀ (i : Fin A.table.length),
      (A.toPFA.tr i b).isSome ↔
        (if b then A.table[i.val].2 else A.table[i.val].1).elim false
          (fun j => decide (j < A.table.length)) = true := by
    intro i
    change (A.trBool i b).isSome ↔ _
    unfold BinaryPFA.trBool
    cases h : (if b then A.table[i.val].2 else A.table[i.val].1) with
    | none => simp
    | some m =>
      by_cases hm : m < A.table.length <;> simp [hm]
  have hanyIff : ∀ k : Fin A.table.length,
      (A.table.zipIdx.any fun p =>
        u.getD p.2 false && decide ((if b then p.1.2 else p.1.1) = some k.val)) = true ↔
      ∃ q : Fin A.table.length, u.getD q.val false = true ∧ A.toPFA.tr q b = some k := by
    intro k
    rw [List.any_eq_true]
    constructor
    · rintro ⟨⟨e, i⟩, hmem, hcond⟩
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem hcond
      have hlt : i < A.table.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmem
      have he : A.table[i] = e := by simpa [hlt] using hmem
      exact ⟨⟨i, hlt⟩, hcond.1, (htr ⟨i, hlt⟩ k).mpr (he.symm ▸ hcond.2)⟩
    · rintro ⟨q, hq, htrq⟩
      refine ⟨(A.table[q.val], q.val), ?_, ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?]
        simp [q.isLt]
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hq, (htr q k).mp htrq⟩
  constructor
  · rintro ⟨hdef, himg⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [htrSome i]
      have hres := hdef (A.table[i.val], i.val) (by simp [i.isLt])
      rcases hres with hfalse | hok
      · have htrue : u.getD i.val false = true := hi
        change u.getD i.val false = false at hfalse
        rw [htrue] at hfalse
        cases hfalse
      · exact hok
    · ext k
      simp only [setOfBits, Set.mem_ofPred_eq]
      rw [himg k.val k.isLt, hanyIff k]
  · rintro ⟨hdef, hset⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨e, i⟩ hi
      have hlt : i < A.table.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
      have he : A.table[i] = e := by simpa [hlt] using hi
      cases hb : u.getD i false with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [← he, ← htrSome ⟨i, hlt⟩]
        exact hdef ⟨i, hlt⟩ hb
    · intro k hk
      have hmem : v.getD k false = true ↔
          ∃ q : Fin A.table.length, u.getD q.val false = true ∧ A.toPFA.tr q b = some ⟨k, hk⟩ := by
        have h := congrArg (fun S : Set (Fin A.table.length) => (⟨k, hk⟩ : Fin A.table.length) ∈ S)
          hset
        simpa [setOfBits] using h
      apply Bool.eq_iff_iff.mpr
      rw [hmem, ← hanyIff ⟨k, hk⟩]

private theorem count_true_eq_one_iff {n : ℕ} {u : List Bool} (hu : u.length = n) :
    u.count true = 1 ↔ ∃ q : Fin n, setOfBits n u = {q} := by
  have hcount :
      u.count true = (Finset.univ.filter fun i : Fin n => u.getD i.val false = true).card := by
    subst hu
    induction u with
    | nil => simp
    | cons b bs ih =>
      simp only [List.count_cons, ih]
      change _ = (Finset.univ.filter fun i : Fin (bs.length + 1) =>
        (b :: bs).getD i.val false = true).card
      rw [Fin.card_filter_univ_succ]
      cases b <;> simp [Nat.add_comm]
  rw [hcount, Finset.card_eq_one]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    ext i
    have hi := Finset.ext_iff.mp hq i
    simpa [setOfBits] using hi
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    ext i
    have hi := Set.ext_iff.mp hq i
    simpa [setOfBits] using hi

private def CodeStep (A : BinaryPFA) (x y : List Bool) : Prop :=
  x.length = pspaceWidth A ∧ y.length = pspaceWidth A ∧ wordEdge A x y = true

private theorem wordEdge_acceptWord (A : BinaryPFA) (y : List Bool) :
    wordEdge A (acceptWord A) y = false := by
  simp [wordEdge, acceptWord]

private theorem wordEdge_stateWord_iff (A : BinaryPFA) {u : List Bool}
    (hu : u.length = A.table.length) (y : List Bool) :
    wordEdge A (false :: u) y = true ↔
      (y = acceptWord A ∧ ∃ q : Fin A.table.length, setOfBits A.table.length u = {q}) ∨
      ∃ (v : List Bool) (b : Bool),
        v.length = A.table.length ∧ y = false :: v ∧
          A.toPFA.stepSet (setOfBits A.table.length u) b = some (setOfBits A.table.length v) := by
  cases y with
  | nil => simp [wordEdge, acceptWord]
  | cons c v =>
    cases c
    · have hwe : wordEdge A (false :: u) (false :: v) = true ↔
          v.length = A.table.length ∧ (stepBit A false u v = true ∨ stepBit A true u v = true) := by
        unfold wordEdge
        simp [hu]
      rw [hwe]
      constructor
      · rintro ⟨hv, hstep | hstep⟩
        · exact Or.inr ⟨v, false, hv, rfl, (stepBit_eq_true_iff A false u v).mp hstep⟩
        · exact Or.inr ⟨v, true, hv, rfl, (stepBit_eq_true_iff A true u v).mp hstep⟩
      · rintro (⟨hacc, _⟩ | ⟨v', b, hv', heq, hstep⟩)
        · simp [acceptWord] at hacc
        · injection heq with _ hvv
          subst hvv
          refine ⟨hv', ?_⟩
          cases b
          · exact Or.inl ((stepBit_eq_true_iff A false u v).mpr hstep)
          · exact Or.inr ((stepBit_eq_true_iff A true u v).mpr hstep)
    · have hwe : wordEdge A (false :: u) (true :: v) = true ↔
          v.length = A.table.length ∧ v = List.replicate A.table.length false ∧
            u.count true = 1 := by
        change (decide ((false :: u).length = A.table.length + 1) &&
          decide ((true :: v).length = A.table.length + 1) && !(false) &&
          (decide (v = List.replicate A.table.length false) &&
            decide (u.count true = 1))) = true ↔ _
        simp [hu]
      rw [hwe]
      constructor
      · rintro ⟨_, hv, hcnt⟩
        exact Or.inl ⟨by simp [acceptWord, hv], (count_true_eq_one_iff hu).mp hcnt⟩
      · rintro (⟨hacc, hq⟩ | ⟨_, _, _, heq, _⟩)
        · simp only [acceptWord, List.cons.injEq, true_and] at hacc
          exact ⟨by simp [hacc], hacc, (count_true_eq_one_iff hu).mpr hq⟩
        · cases heq

private theorem code_reachable_of_evalFrom (A : BinaryPFA) (w : List Bool)
    (S : Set (Fin A.table.length)) (h : A.toPFA.powerAutomaton.evalFrom Set.univ w = some S) :
    ∃ u : List Bool, u.length = A.table.length ∧ setOfBits A.table.length u = S ∧
      Relation.ReflTransGen (CodeStep A) (startWord A) (false :: u) := by
  classical
  induction w using List.reverseRecOn generalizing S with
  | nil =>
    simp only [PFA.evalFrom_nil, Option.some.injEq] at h
    subst h
    exact ⟨List.replicate A.table.length true, by simp, setOfBits_replicate_true _, .refl⟩
  | append_singleton w b ih =>
    rw [PFA.evalFrom_append] at h
    cases hmid : A.toPFA.powerAutomaton.evalFrom Set.univ w with
    | none => simp [hmid] at h
    | some S' =>
      rw [hmid, Option.bind_some, PFA.evalFrom_singleton] at h
      obtain ⟨u, hu, hS', hreach⟩ := ih S' hmid
      let v := bitsOfSet S
      have hv : v.length = A.table.length := length_bitsOfSet S
      have hS : setOfBits A.table.length v = S := setOfBits_bitsOfSet S
      refine ⟨v, hv, hS, hreach.tail ?_⟩
      refine ⟨by simp [pspaceWidth, hu], by simp [pspaceWidth, hv], ?_⟩
      rw [wordEdge_stateWord_iff A hu]
      exact Or.inr ⟨v, b, hv, rfl, by rwa [hS', hS]⟩

private theorem decode_reachable (A : BinaryPFA) {x : List Bool}
    (hr : Relation.ReflTransGen (CodeStep A) (startWord A) x) :
    (∃ u : List Bool, u.length = A.table.length ∧ x = false :: u ∧
      ∃ w : List Bool, A.toPFA.powerAutomaton.evalFrom Set.univ w =
        some (setOfBits A.table.length u)) ∨
    (x = acceptWord A ∧ A.toPFA.IsCarefullySynchronizing) := by
  induction hr with
  | refl =>
    exact Or.inl ⟨List.replicate A.table.length true, by simp, rfl, [],
      by simp [setOfBits_replicate_true]⟩
  | @tail a b _ hstep ih =>
    rcases ih with ⟨u, hu, rfl, w, hw⟩ | ⟨rfl, _⟩
    · rcases (wordEdge_stateWord_iff A hu b).mp hstep.2.2 with ⟨rfl, q, hq⟩ | ⟨v, c, hv, rfl, hst⟩
      · right
        refine ⟨rfl, (fact1_iff A.toPFA).mpr ⟨q, w, ?_⟩⟩
        rwa [hq] at hw
      · left
        refine ⟨v, hv, rfl, w ++ [c], ?_⟩
        rw [PFA.evalFrom_append, hw, Option.bind_some, PFA.evalFrom_singleton]
        exact hst
    · simp [CodeStep, wordEdge_acceptWord] at hstep

private theorem mem_binaryCarefulSync_iff_reachable (A : BinaryPFA) :
    A ∈ BinaryCarefulSync ↔
      Relation.ReflTransGen (CodeStep A) (startWord A) (acceptWord A) := by
  constructor
  · intro h
    obtain ⟨q, w, hw⟩ := (fact1_iff A.toPFA).mp h
    obtain ⟨u, hu, hS, hreach⟩ := code_reachable_of_evalFrom A w {q} hw
    refine hreach.tail ⟨by simp [pspaceWidth, hu], by simp [pspaceWidth, acceptWord], ?_⟩
    rw [wordEdge_stateWord_iff A hu]
    exact Or.inl ⟨rfl, q, hS⟩
  · intro hr
    rcases decode_reachable A hr with ⟨u, _, hacc, _⟩ | ⟨_, hsync⟩
    · simp [acceptWord] at hacc
    · exact hsync

private def solvePSPACE (A : BinaryPFA) : Bool :=
  Cslib.Reachability.savitch (wordEdge A) (pspaceWidth A) (pspaceWidth A)
    (startWord A) (acceptWord A)

private theorem solvePSPACE_eq_true_iff (A : BinaryPFA) :
    solvePSPACE A = true ↔ A ∈ BinaryCarefulSync := by
  have hsrc : (startWord A).length = pspaceWidth A := by simp [startWord, pspaceWidth]
  have hdst : (acceptWord A).length = pspaceWidth A := by simp [acceptWord, pspaceWidth]
  have hsub : {x | Relation.ReflTransGen (CodeStep A) (startWord A) x} ⊆
      {x : List Bool | x.length = pspaceWidth A} := by
    intro x hx
    induction hx with
    | refl => exact hsrc
    | tail _ hstep _ => exact hstep.2.1
  have hcard : {x | Relation.ReflTransGen (CodeStep A) (startWord A) x}.encard ≤
      2 ^ pspaceWidth A + 1 :=
    (Set.encard_le_encard hsub).trans
      ((Cslib.BitString.encard_setOf_length_eq _).le.trans le_self_add)
  rw [solvePSPACE, Cslib.Reachability.savitch_iff hsrc hdst]
  exact (Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard).symm.trans
    (mem_binaryCarefulSync_iff_reachable A).symm

private theorem table_polyTime :
    ComputableInPolyTime BinaryPFA.table encBinaryPFA
      (encList (encPair (encOption encNat) (encOption encNat))) :=
  .of_eq fun _ => rfl

private theorem numStates_polyTime :
    ComputableInPolyTime (fun A : BinaryPFA => A.table.length) encBinaryPFA encUnary :=
  (ComputableInPolyTime.length_list _).comp table_polyTime

private theorem pspaceWidth_polyTime :
    ComputableInPolyTime pspaceWidth encBinaryPFA encUnary :=
  .unary_add' numStates_polyTime (.const 1)

private theorem startWord_polyTime :
    ComputableInPolyTime startWord encBinaryPFA encBits :=
  .bitsCons (.const false) ((ComputableInPolyTime.bitsReplicate true).comp numStates_polyTime)

private theorem acceptWord_polyTime :
    ComputableInPolyTime acceptWord encBinaryPFA encBits :=
  .bitsCons (.const true) ((ComputableInPolyTime.bitsReplicate false).comp numStates_polyTime)

private theorem stepBit_polyTime (b : Bool) :
    ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => stepBit q.1 b q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encBinaryPFA) encBool := by
  let encE := Cslib.Reachability.encEdgeArgs encBinaryPFA
  let encRow := encPair (encOption encNat) (encOption encNat)
  have hA : ComputableInPolyTime Prod.fst encE encBinaryPFA := by
    unfold encE Cslib.Reachability.encEdgeArgs; fun_prop
  have hu : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.2.1)
      encE encBits := by unfold encE Cslib.Reachability.encEdgeArgs; fun_prop
  have hv : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.2.2)
      encE encBits := by unfold encE Cslib.Reachability.encEdgeArgs; fun_prop
  have htbl : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.1.table)
      encE (encList encRow) := table_polyTime.comp hA
  have hlen : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.1.table.length)
      encE encUnary := numStates_polyTime.comp hA
  have hzip : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => q.1.table.zipIdx)
      encE (encList (encPair encRow encUnary)) :=
    (ComputableInPolyTime.zipIdx encRow).comp htbl
  have hdefAll : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool =>
        q.1.table.zipIdx.all fun p =>
          !(q.2.1.getD p.2 false) ||
            (if b then p.1.2 else p.1.1).elim false (fun j => decide (j < q.1.table.length)))
      encE encBool := by
    apply ComputableInPolyTime.allWithInput hzip
    have hq1 : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ) => x.1)
        (encPair encE (encPair encRow encUnary)) encE := by fun_prop
    have hp1 : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ) => x.2.1)
        (encPair encE (encPair encRow encUnary)) encRow := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ) => x.2.2)
        (encPair encE (encPair encRow encUnary)) encUnary := by fun_prop
    have hbit : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ) =>
          !(x.1.2.1.getD x.2.2 false))
        (encPair encE (encPair encRow encUnary)) encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (hu.comp hq1) hp2 false)
    have hopt : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ) =>
          if b then x.2.1.2 else x.2.1.1)
        (encPair encE (encPair encRow encUnary)) (encOption encNat) := by
      cases b
      · exact (ComputableInPolyTime.fst (encOption encNat) (encOption encNat)).comp hp1
      · exact (ComputableInPolyTime.snd (encOption encNat) (encOption encNat)).comp hp1
    have helim : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ) =>
          (if b then x.2.1.2 else x.2.1.1).elim false (fun j => decide (j < x.1.1.table.length)))
        (encPair encE (encPair encRow encUnary)) encBool := by
      apply ComputableInPolyTime.optionElimWithInput hopt (.const false)
      have hj : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ)) × ℕ => y.2)
          (encPair (encPair encE (encPair encRow encUnary)) encNat) encNat := by fun_prop
      have hn : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ((Option ℕ × Option ℕ) × ℕ)) × ℕ =>
            y.1.1.1.table.length)
          (encPair (encPair encE (encPair encRow encUnary)) encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hlen.comp (hq1.comp (.fst _ _)))
      exact ComputableInPolyTime.binary_lt' hj hn
    exact hbit.bool_or' helim
  have himgEq : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool =>
        (List.range q.1.table.length).all fun k =>
          decide (q.2.2.getD k false = q.1.table.zipIdx.any fun p =>
            q.2.1.getD p.2 false && decide ((if b then p.1.2 else p.1.1) = some k)))
      encE encBool := by
    apply ComputableInPolyTime.allWithInput ((ComputableInPolyTime.range).comp hlen)
    have hq1 : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ℕ => x.1)
        (encPair encE encUnary) encE := by fun_prop
    have hk : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ℕ => x.2)
        (encPair encE encUnary) encUnary := by fun_prop
    have hvbit : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ℕ => x.1.2.2.getD x.2 false)
        (encPair encE encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (hv.comp hq1) hk false
    have hany : ComputableInPolyTime
        (fun x : (BinaryPFA × List Bool × List Bool) × ℕ =>
          x.1.1.table.zipIdx.any fun p =>
            x.1.2.1.getD p.2 false && decide ((if b then p.1.2 else p.1.1) = some x.2))
        (encPair encE encUnary) encBool := by
      apply ComputableInPolyTime.anyWithInput (hzip.comp hq1)
      have hx : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ℕ) × ((Option ℕ × Option ℕ) × ℕ) => y.1)
          (encPair (encPair encE encUnary) (encPair encRow encUnary))
          (encPair encE encUnary) := by fun_prop
      have hp1 : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ℕ) × ((Option ℕ × Option ℕ) × ℕ) =>
            y.2.1)
          (encPair (encPair encE encUnary) (encPair encRow encUnary)) encRow := by fun_prop
      have hp2 : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ℕ) × ((Option ℕ × Option ℕ) × ℕ) =>
            y.2.2)
          (encPair (encPair encE encUnary) (encPair encRow encUnary)) encUnary := by fun_prop
      have hubit : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ℕ) × ((Option ℕ × Option ℕ) × ℕ) =>
            y.1.1.2.1.getD y.2.2 false)
          (encPair (encPair encE encUnary) (encPair encRow encUnary)) encBool :=
        ComputableInPolyTime.bitsGetDWithInput (hu.comp (hq1.comp hx)) hp2 false
      have hopt : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ℕ) × ((Option ℕ × Option ℕ) × ℕ) =>
            if b then y.2.1.2 else y.2.1.1)
          (encPair (encPair encE encUnary) (encPair encRow encUnary)) (encOption encNat) := by
        cases b
        · exact (ComputableInPolyTime.fst (encOption encNat) (encOption encNat)).comp hp1
        · exact (ComputableInPolyTime.snd (encOption encNat) (encOption encNat)).comp hp1
      have hsomek : ComputableInPolyTime
          (fun y : ((BinaryPFA × List Bool × List Bool) × ℕ) × ((Option ℕ × Option ℕ) × ℕ) =>
            some y.1.2)
          (encPair (encPair encE encUnary) (encPair encRow encUnary)) (encOption encNat) :=
        (ComputableInPolyTime.optionSome encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp (hk.comp hx))
      exact hubit.bool_and' (hopt.decide_eq' hsomek)
    exact hvbit.decide_eq' hany
  exact hdefAll.bool_and' himgEq

private theorem wordEdge_polyTime :
    ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => wordEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encBinaryPFA) encBool := by
  let encE := Cslib.Reachability.encEdgeArgs encBinaryPFA
  have hA : ComputableInPolyTime Prod.fst encE encBinaryPFA := by
    unfold encE Cslib.Reachability.encEdgeArgs; fun_prop
  have hx : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.2.1)
      encE encBits := by unfold encE Cslib.Reachability.encEdgeArgs; fun_prop
  have hy : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.2.2)
      encE encBits := by unfold encE Cslib.Reachability.encEdgeArgs; fun_prop
  have hn : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.1.table.length)
      encE encUnary := numStates_polyTime.comp hA
  have hw : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.1.table.length + 1)
      encE encUnary := .unary_add' hn (.const 1)
  have hxtail : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.2.1.tail)
      encE encBits := (ComputableInPolyTime.tail (encA := encBool)).comp hx
  have hytail : ComputableInPolyTime (fun q : BinaryPFA × List Bool × List Bool => q.2.2.tail)
      encE encBits := (ComputableInPolyTime.tail (encA := encBool)).comp hy
  have hlenx : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => decide (q.2.1.length = q.1.table.length + 1))
      encE encBool := (ComputableInPolyTime.length_bits.comp hx).decide_eq' hw
  have hleny : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => decide (q.2.2.length = q.1.table.length + 1))
      encE encBool := (ComputableInPolyTime.length_bits.comp hy).decide_eq' hw
  have hxhd : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => !(q.2.1.headD true)) encE encBool :=
    ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.headD true).comp hx)
  have hyhd : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => q.2.2.headD false) encE encBool :=
    (ComputableInPolyTime.headD false).comp hy
  have hcnt : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => q.2.1.tail.count true) encE encUnary :=
    ComputableInPolyTime.countWithInput
      (ComputableInPolyTime.bitsToList.comp hxtail) (.const true)
  have haccBranch : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool =>
        decide (q.2.2.tail = List.replicate q.1.table.length false) &&
          decide (q.2.1.tail.count true = 1))
      encE encBool :=
    (hytail.decide_eq' ((ComputableInPolyTime.bitsReplicate false).comp hn)).bool_and'
      (hcnt.decide_eq' (.const 1))
  have hpairTail : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool => (q.1, q.2.1.tail, q.2.2.tail))
      encE encE := by
    unfold encE Cslib.Reachability.encEdgeArgs
    exact hA.prod (hxtail.prod hytail)
  have hstepBranch : ComputableInPolyTime
      (fun q : BinaryPFA × List Bool × List Bool =>
        stepBit q.1 false q.2.1.tail q.2.2.tail || stepBit q.1 true q.2.1.tail q.2.2.tail)
      encE encBool :=
    ((stepBit_polyTime false).comp hpairTail).bool_or' ((stepBit_polyTime true).comp hpairTail)
  exact ((hlenx.bool_and' hleny).bool_and' hxhd).bool_and'
    (hyhd.ite haccBranch hstepBranch)

private theorem arguments_polyTime :
    ComputableInPolyTime
      (fun A : BinaryPFA => (A, pspaceWidth A, pspaceWidth A, startWord A, acceptWord A))
      encBinaryPFA (Cslib.Reachability.encArgs encBinaryPFA) := by
  have := pspaceWidth_polyTime
  have := startWord_polyTime
  have := acceptWord_polyTime
  unfold Cslib.Reachability.encArgs
  fun_prop

/-- Checking whether a binary PFA is carefully synchronizing belongs to `PSPACE`. -/
theorem binaryCarefulSync_mem_PSPACE : BinaryCarefulSync ∈ PSPACE encBinaryPFA := by
  obtain ⟨_, _, hspace, hc⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    wordEdge_polyTime arguments_polyTime
    (fun A => by simp [startWord, pspaceWidth])
    (fun A => by simp [acceptWord, pspaceWidth])
  exact mem_PSPACE_of_computableInTimeAndSpace hspace hc fun A =>
    (solvePSPACE_eq_true_iff A).symm

end Papers.arxiv_2302_01225
