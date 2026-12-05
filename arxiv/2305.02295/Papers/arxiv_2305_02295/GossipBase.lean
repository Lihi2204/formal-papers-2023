module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02295.Models
public import Papers.arxiv_2305_02295.GetCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Gossip Simulation Foundations and Two-Round Propagation

Core definitions, 0-fault fair FLP prefix extension, global invariants, and two-round gossip
propagation lemmas for Section 3.2.2 (`FLP ≤ fail-to-receive`, `main.tex:357-366`) of Eli Gafni
and Giuliano Losa, *"Time is not a Healer, but it Sure Makes Hindsight 20:20"*
(`arXiv:2305.02295`).

## Main definitions

- `MsgId`, `TaggedMsg`, `GossipState`, `gossipCompile`: fail-to-receive gossip and output-adoption
  compiler simulating any FLP algorithm (`main.tex:262-264, 357-366`).

## Main results

- `flp_extend_prefix`: every finite valid FLP prefix extends to a 0-fault admissible FLP execution.
- `gossipCompile_global_inv`: global message-uniqueness, output-origin, and delivery invariants.
- `gossip_deliver_of_heard`, `gossip_output_of_heard`: two-round propagation of messages and
  outputs once heard by a second process.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Tagged Messages, State, and Gossip Compiler (`main.tex:357-366`) -/

/-- Globally unique identifier `(src, seq, idx)` for a simulated FLP message sent by `src` on its
`seq`-th simulated FLP step at outgoing-list position `idx`. -/
@[ext] structure MsgId (P : Type u) where
  /-- Sender process. -/
  src : P
  /-- Zero-based step counter of `src` when the message was sent. -/
  seq : ℕ
  /-- Position of the message in the outgoing list of that step. -/
  idx : ℕ
  deriving DecidableEq

/-- A simulated FLP message tagged with its unique `MsgId`. -/
@[ext] structure TaggedMsg (P : Type u) (M : Type*) where
  /-- Unique message identifier. -/
  id : MsgId P
  /-- Destination process. -/
  dest : P
  /-- Message payload. -/
  body : M

/-- Project a tagged message to its underlying FLP message. -/
@[expose] def TaggedMsg.toFlpMsg {P : Type u} {M : Type*} (tm : TaggedMsg P M) : FlpMsg P M :=
  ⟨tm.id.src, tm.dest, tm.body⟩

/-- Local state of the fail-to-receive gossip-and-adoption compiler simulating an FLP algorithm
(`main.tex:262-264, 362-363`). -/
@[ext] structure GossipState (P : Type u) (V : Type v) (S M : Type*) where
  /-- Simulated internal FLP state. -/
  sim : S
  /-- Number of simulated FLP steps executed by this process so far. -/
  stepCount : ℕ
  /-- Native write-once FLP output of this process (before any adoption). -/
  nativeOut : Option V
  /-- Deduplicated list of all tagged simulated FLP messages seen so far. -/
  seen : List (TaggedMsg P M)
  /-- Set of message IDs already delivered to this process. -/
  delivered : Finset (MsgId P)
  /-- List of all native outputs seen so far (for colorless output adoption). -/
  seenOuts : List V

/-- Tag all non-self outgoing messages of one simulated FLP step with unique IDs. -/
@[expose] def tagOutgoing {P : Type u} {M : Type*} [DecidableEq P]
    (src : P) (seq : ℕ) (outgoing : List (P × M)) : List (TaggedMsg P M) :=
  let filtered := outgoing.filter fun pm => decide (pm.1 ≠ src)
  (List.zipIdx filtered).map fun ⟨⟨d, b⟩, idx⟩ => ⟨⟨src, seq, idx⟩, d, b⟩

/-- Multiset of underlying FLP messages of `tagOutgoing` equals `flpOutMsgs`. -/
theorem multiset_map_tagOutgoing {P : Type u} {M : Type*} [DecidableEq P]
    (src : P) (seq : ℕ) (outgoing : List (P × M)) :
    (Multiset.ofList (tagOutgoing src seq outgoing)).map TaggedMsg.toFlpMsg =
      flpOutMsgs src outgoing := by
  have hAux : ∀ (l : List (P × M)) (n : ℕ),
      (Multiset.ofList
        ((List.zipIdx (l.filter fun pm => decide (pm.1 ≠ src)) n).map
          fun ⟨⟨d, b⟩, idx⟩ => (⟨⟨src, seq, idx⟩, d, b⟩ : TaggedMsg P M))).map
        TaggedMsg.toFlpMsg = flpOutMsgs src l := by
    intro l
    induction l with
    | nil => intro _; simp [flpOutMsgs_nil]
    | cons hd tl ih =>
      intro n
      rcases hd with ⟨d, b⟩
      rw [flpOutMsgs_cons]
      by_cases hne : d ≠ src
      · rw [ite_eq_left hne, List.filter_cons, ite_eq_left (decide_eq_true hne), List.zipIdx_cons,
          List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, ih (n + 1)]
        rfl
      · rw [ite_eq_right hne, List.filter_cons, ite_eq_right (by simp [hne])]
        exact ih n
  exact hAux outgoing 0

/-- Append elements of `add` to `base` whose `MsgId` does not already occur in `base`. -/
@[expose] def mergeTagged {P : Type u} {M : Type*} [DecidableEq P]
    (base add : List (TaggedMsg P M)) : List (TaggedMsg P M) :=
  add.foldl (fun acc tm => if acc.any (fun x => decide (x.id = tm.id)) then acc else acc ++ [tm])
    base

private theorem mergeTagged_nodup {P : Type u} {M : Type*} [DecidableEq P]
    {base add : List (TaggedMsg P M)} (hBase : (base.map TaggedMsg.id).Nodup) :
    ((mergeTagged base add).map TaggedMsg.id).Nodup := by
  unfold mergeTagged
  induction add generalizing base with
  | nil => exact hBase
  | cons tm tl ih =>
    simp only [List.foldl_cons]
    by_cases hAny : base.any (fun x => decide (x.id = tm.id)) = true
    · rw [ite_eq_left hAny]
      exact ih hBase
    · rw [ite_eq_right hAny]
      apply ih
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hBase, List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      intro hEq
      subst hEq
      rw [List.mem_map] at ha
      rcases ha with ⟨x, hx, hId⟩
      exact hAny (List.any_eq_true.mpr ⟨x, hx, decide_eq_true hId⟩)

private theorem mem_mergeTagged_subset {P : Type u} {M : Type*} [DecidableEq P]
    (base add : List (TaggedMsg P M)) {tm : TaggedMsg P M} (h : tm ∈ mergeTagged base add) :
    tm ∈ base ∨ tm ∈ add := by
  unfold mergeTagged at h
  induction add generalizing base with
  | nil => exact Or.inl h
  | cons a tl ih =>
    simp only [List.foldl_cons] at h
    by_cases hAny : base.any (fun x => decide (x.id = a.id)) = true
    · rw [ite_eq_left hAny] at h
      rcases ih base h with hb | htl
      · exact Or.inl hb
      · exact Or.inr (List.mem_cons_of_mem _ htl)
    · rw [ite_eq_right hAny] at h
      rcases ih (base ++ [a]) h with hb | htl
      · rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact Or.inl hb
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ htl)

private theorem mem_mergeTagged_of_mem_left {P : Type u} {M : Type*} [DecidableEq P]
    (base add : List (TaggedMsg P M)) {tm : TaggedMsg P M} (h : tm ∈ base) :
    tm ∈ mergeTagged base add := by
  unfold mergeTagged
  induction add generalizing base with
  | nil => exact h
  | cons a tl ih =>
    simp only [List.foldl_cons]
    by_cases hAny : base.any (fun x => decide (x.id = a.id)) = true
    · rw [ite_eq_left hAny]; exact ih base h
    · rw [ite_eq_right hAny]; exact ih (base ++ [a]) (List.mem_append_left _ h)

private theorem id_mem_mergeTagged_iff {P : Type u} {M : Type*} [DecidableEq P]
    (base add : List (TaggedMsg P M)) (id : MsgId P) :
    id ∈ (mergeTagged base add).map TaggedMsg.id ↔
      id ∈ base.map TaggedMsg.id ∨ id ∈ add.map TaggedMsg.id := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨tm, htm, rfl⟩
    rcases mem_mergeTagged_subset base add htm with hb | ha
    · exact Or.inl (List.mem_map_of_mem hb)
    · exact Or.inr (List.mem_map_of_mem ha)
  · rintro (hb | ha)
    · rcases List.mem_map.mp hb with ⟨tm, htm, rfl⟩
      exact List.mem_map_of_mem (mem_mergeTagged_of_mem_left base add htm)
    · rcases List.mem_map.mp ha with ⟨tm, htm, rfl⟩
      clear ha
      unfold mergeTagged
      induction add generalizing base with
      | nil => cases htm
      | cons a tl ih =>
        simp only [List.foldl_cons]
        by_cases hAny : base.any (fun x => decide (x.id = a.id)) = true
        · rw [ite_eq_left hAny]
          rcases List.mem_cons.mp htm with rfl | htl
          · rcases List.any_eq_true.mp hAny with ⟨x, hx, hEq⟩
            have hxId : x.id = tm.id := of_decide_eq_true hEq
            rw [← hxId]
            exact List.mem_map_of_mem (mem_mergeTagged_of_mem_left base tl hx)
          · exact ih base htl
        · rw [ite_eq_right hAny]
          rcases List.mem_cons.mp htm with rfl | htl
          · exact List.mem_map_of_mem
              (mem_mergeTagged_of_mem_left (base ++ [tm]) tl (List.mem_append_right _ (by simp)))
          · exact ih (base ++ [a]) htl

/-- Merge own seen-message list with all received seen-message lists from a fail-to-receive
round. -/
noncomputable def mergeAllSeen {P : Type u} {V : Type v} {M : Type*}
    [Fintype P] [DecidableEq P]
    (own : List (TaggedMsg P M))
    (recv : P → Option (List (TaggedMsg P M) × List V)) : List (TaggedMsg P M) :=
  Finset.univ.toList.foldl
    (fun acc r => match recv r with | none => acc | some pair => mergeTagged acc pair.1)
    own

/-- Merge own seen-outputs list with all received seen-outputs lists. -/
noncomputable def mergeAllOuts {P : Type u} {V : Type v} {M : Type*}
    [Fintype P]
    (own : List V) (recv : P → Option (List (TaggedMsg P M) × List V)) : List V :=
  Finset.univ.toList.foldl
    (fun acc r => match recv r with | none => acc | some pair => acc ++ pair.2)
    own

/-- Execute a single simulated FLP step on local `GossipState`, appending any newly sent tagged
messages and native output. -/
@[expose] def gossipExecOne {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M)
    (msg? : Option (TaggedMsg P M)) : GossipState P V S M :=
  let res := A.step p v st.sim (msg?.map TaggedMsg.toFlpMsg)
  let newTagged := tagOutgoing p st.stepCount res.outgoing
  let nextNative := writeOnce st.nativeOut res.nextOut
  let nextOuts := match nextNative with | some w => st.seenOuts ++ [w] | none => st.seenOuts
  let nextDeliv := match msg? with | some tm => insert tm.id st.delivered | none => st.delivered
  ⟨res.nextInternal, st.stepCount + 1, nextNative, mergeTagged st.seen newTagged,
    nextDeliv, nextOuts⟩

/-- Simulated state projection of `gossipExecOne`. -/
@[simp] theorem gossipExecOne_sim {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M)
    (msg? : Option (TaggedMsg P M)) :
    (gossipExecOne A p v st msg?).sim =
      (A.step p v st.sim (msg?.map TaggedMsg.toFlpMsg)).nextInternal := rfl

/-- Native output projection of `gossipExecOne`. -/
@[simp] theorem gossipExecOne_nativeOut {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M)
    (msg? : Option (TaggedMsg P M)) :
    (gossipExecOne A p v st msg?).nativeOut =
      writeOnce st.nativeOut (A.step p v st.sim (msg?.map TaggedMsg.toFlpMsg)).nextOut := rfl

/-- Delivered set after a `none` step of `gossipExecOne`. -/
@[simp] theorem gossipExecOne_delivered_none {P : Type u} {V : Type v} {S M : Type*}
    [DecidableEq P] (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M) :
    (gossipExecOne A p v st none).delivered = st.delivered := rfl

/-- Delivered set after a `some tm` step of `gossipExecOne`. -/
@[simp] theorem gossipExecOne_delivered_some {P : Type u} {V : Type v} {S M : Type*}
    [DecidableEq P] (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M)
    (tm : TaggedMsg P M) :
    (gossipExecOne A p v st (some tm)).delivered = insert tm.id st.delivered := rfl

/-- If `st.nativeOut = some w`, then `w` lies in `seenOuts` after `gossipExecOne`. -/
theorem mem_gossipExecOne_seenOuts_of_nativeOut {P : Type u} {V : Type v} {S M : Type*}
    [DecidableEq P] (A : FlpAlg P V S M) (p : P) (v : V) {st : GossipState P V S M} {w : V}
    (hw : st.nativeOut = some w) (msg? : Option (TaggedMsg P M)) :
    w ∈ (gossipExecOne A p v st msg?).seenOuts := by
  dsimp only [gossipExecOne]
  rw [hw, writeOnce_some]
  exact List.mem_append_right _ (List.mem_singleton_self w)

/-- Execute a round's batch of simulated FLP steps for process `p`: deliver every currently seen
undelivered message addressed to `p` (immediately, `main.tex:363`), or take one `none`-receive
step if none is pending. -/
@[expose] def gossipExecRound {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M) : GossipState P V S M :=
  let pending := st.seen.filter fun tm => decide (tm.dest = p ∧ tm.id ∉ st.delivered)
  match pending with
  | [] => gossipExecOne A p v st none
  | _ => pending.foldl (fun acc tm => gossipExecOne A p v acc (some tm)) st

/-- List of FLP actions taken by process `p` in `gossipExecRound` (always nonempty). -/
@[expose] def gossipRoundActions {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (p : P) (st : GossipState P V S M) : List (Option (TaggedMsg P M)) :=
  let pending := st.seen.filter fun tm => decide (tm.dest = p ∧ tm.id ∉ st.delivered)
  match pending with
  | [] => [none]
  | _ => pending.map some

/-- Filtering `gossipRoundActions p st` to its `some` elements yields the pending messages. -/
theorem gossipRoundActions_filterMap_id {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (p : P) (st : GossipState P V S M) :
    (gossipRoundActions p st).filterMap id =
      st.seen.filter (fun tm => decide (tm.dest = p ∧ tm.id ∉ st.delivered)) := by
  unfold gossipRoundActions
  cases hF : st.seen.filter (fun tm => decide (tm.dest = p ∧ tm.id ∉ st.delivered)) with
  | nil => rfl
  | cons hd tl => simp [List.filterMap_map]

/-- Membership of `some tm` in `gossipRoundActions p st`. -/
theorem mem_gossipRoundActions_some_iff {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {p : P} {st : GossipState P V S M} {tm : TaggedMsg P M} :
    some tm ∈ gossipRoundActions p st ↔
      tm ∈ st.seen ∧ tm.dest = p ∧ tm.id ∉ st.delivered := by
  unfold gossipRoundActions
  cases hF : st.seen.filter (fun x => decide (x.dest = p ∧ x.id ∉ st.delivered)) with
  | nil =>
    simp only [List.mem_singleton, reduceCtorEq, false_iff]
    rintro ⟨hs, hd, hnd⟩
    have hMem : tm ∈ st.seen.filter (fun x => decide (x.dest = p ∧ x.id ∉ st.delivered)) :=
      List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hd, hnd⟩⟩
    rw [hF] at hMem; cases hMem
  | cons hd tl =>
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, hEq⟩; cases hEq
      have hx' : tm ∈ st.seen.filter (fun y => decide (y.dest = p ∧ y.id ∉ st.delivered)) := by
        rw [hF]; exact hx
      have hCond := of_decide_eq_true (List.mem_filter.mp hx').2
      exact ⟨(List.mem_filter.mp hx').1, hCond.1, hCond.2⟩
    · rintro ⟨hs, hdest, hnd⟩
      have hMem : tm ∈ st.seen.filter (fun y => decide (y.dest = p ∧ y.id ∉ st.delivered)) :=
        List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hdest, hnd⟩⟩
      rw [hF] at hMem
      exact ⟨tm, hMem, rfl⟩

/-- The fail-to-receive gossip-and-adoption compiler simulating any FLP algorithm `A`
(`main.tex:262-264, 357-366`). -/
noncomputable def gossipCompile {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) :
    SyncAlg P V (GossipState P V S M) (List (TaggedMsg P M) × List V) where
  init p v := ⟨A.init p v, 0, none, [], ∅, []⟩
  send _ _ st := (st.seen, st.seenOuts)
  update p v st recv :=
    let stMerged : GossipState P V S M :=
      ⟨st.sim, st.stepCount, st.nativeOut,
        mergeAllSeen st.seen recv, st.delivered, mergeAllOuts st.seenOuts recv⟩
    gossipExecRound A p v stMerged
  output p v st recv :=
    let stMerged : GossipState P V S M :=
      ⟨st.sim, st.stepCount, st.nativeOut,
        mergeAllSeen st.seen recv, st.delivered, mergeAllOuts st.seenOuts recv⟩
    let stNext := gossipExecRound A p v stMerged
    match stNext.nativeOut with
    | some w => some w
    | none => stNext.seenOuts.head?

/-! ### Helper Properties of `mergeAllSeen`, `mergeAllOuts`, and `gossipExecRound` -/

/-- Merging seen-message lists preserves `Nodup` of message IDs. -/
theorem mergeAllSeen_foldl_nodup {P : Type u} {V : Type v} {M : Type*}
    [DecidableEq P] (l : List P) (own : List (TaggedMsg P M))
    (recv : P → Option (List (TaggedMsg P M) × List V))
    (hOwn : (own.map TaggedMsg.id).Nodup) :
    ((l.foldl (fun acc r => match recv r with | none => acc | some pair => mergeTagged acc pair.1)
      own).map TaggedMsg.id).Nodup := by
  induction l generalizing own with
  | nil => exact hOwn
  | cons r tl ih =>
    simp only [List.foldl_cons]
    cases recv r with
    | none => exact ih own hOwn
    | some pair => exact ih (mergeTagged own pair.1) (mergeTagged_nodup hOwn)

/-- Membership characterization for `mergeAllSeen` fold. -/
theorem mem_mergeAllSeen_foldl {P : Type u} {V : Type v} {M : Type*}
    [DecidableEq P] (l : List P) (own : List (TaggedMsg P M))
    (recv : P → Option (List (TaggedMsg P M) × List V)) {tm : TaggedMsg P M}
    (h : tm ∈ l.foldl
      (fun acc r => match recv r with | none => acc | some pair => mergeTagged acc pair.1) own) :
    tm ∈ own ∨ ∃ r ∈ l, ∃ pair, recv r = some pair ∧ tm ∈ pair.1 := by
  induction l generalizing own with
  | nil => exact Or.inl h
  | cons r tl ih =>
    simp only [List.foldl_cons] at h
    cases hr : recv r with
    | none =>
      rw [hr] at h
      rcases ih own h with h0 | ⟨r', hr', pair, hrr', htm⟩
      · exact Or.inl h0
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', pair, hrr', htm⟩
    | some pair =>
      rw [hr] at h
      rcases ih (mergeTagged own pair.1) h with h0 | ⟨r', hr', pair', hrr', htm⟩
      · rcases mem_mergeTagged_subset own pair.1 h0 with ho | hp
        · exact Or.inl ho
        · exact Or.inr ⟨r, List.mem_cons_self .., pair, hr, hp⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', pair', hrr', htm⟩

private theorem id_mem_mergeAllSeen_foldl_iff {P : Type u} {V : Type v} {M : Type*}
    [DecidableEq P] (l : List P) (own : List (TaggedMsg P M))
    (recv : P → Option (List (TaggedMsg P M) × List V)) (id : MsgId P) :
    id ∈ (l.foldl
      (fun acc r => match recv r with | none => acc | some pair => mergeTagged acc pair.1)
      own).map TaggedMsg.id ↔
    id ∈ own.map TaggedMsg.id ∨
      ∃ r ∈ l, ∃ pair, recv r = some pair ∧ id ∈ pair.1.map TaggedMsg.id := by
  induction l generalizing own with
  | nil => simp
  | cons r tl ih =>
    simp only [List.foldl_cons]
    cases hr : recv r with
    | none =>
      rw [ih own]
      constructor
      · rintro (h | ⟨r', hr', pair, hrr', hid⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', pair, hrr', hid⟩
      · rintro (h | ⟨r', hr', pair, hrr', hid⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hr' with rfl | htl
          · simp [hr] at hrr'
          · exact Or.inr ⟨r', htl, pair, hrr', hid⟩
    | some pair =>
      rw [ih (mergeTagged own pair.1), id_mem_mergeTagged_iff]
      constructor
      · rintro ((ho | hp) | ⟨r', hr', pair', hrr', hid⟩)
        · exact Or.inl ho
        · exact Or.inr ⟨r, List.mem_cons_self .., pair, hr, hp⟩
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', pair', hrr', hid⟩
      · rintro (ho | ⟨r', hr', pair', hrr', hid⟩)
        · exact Or.inl (Or.inl ho)
        · rcases List.mem_cons.mp hr' with rfl | htl
          · rw [hr, Option.some.injEq] at hrr'
            subst hrr'
            exact Or.inl (Or.inr hid)
          · exact Or.inr ⟨r', htl, pair', hrr', hid⟩

private theorem mem_mergeAllOuts_foldl_iff {P : Type u} {V : Type v} {M : Type*}
    (l : List P) (own : List V)
    (recv : P → Option (List (TaggedMsg P M) × List V)) (w : V) :
    w ∈ l.foldl
      (fun acc r => match recv r with | none => acc | some pair => acc ++ pair.2) own ↔
    w ∈ own ∨ ∃ r ∈ l, ∃ pair, recv r = some pair ∧ w ∈ pair.2 := by
  induction l generalizing own with
  | nil => simp
  | cons r tl ih =>
    simp only [List.foldl_cons]
    cases hr : recv r with
    | none =>
      rw [ih own]
      constructor
      · rintro (h | ⟨r', hr', pair, hrr', hw⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', pair, hrr', hw⟩
      · rintro (h | ⟨r', hr', pair, hrr', hw⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hr' with rfl | htl
          · simp [hr] at hrr'
          · exact Or.inr ⟨r', htl, pair, hrr', hw⟩
    | some pair =>
      rw [ih (own ++ pair.2), List.mem_append]
      constructor
      · rintro ((ho | hp) | ⟨r', hr', pair', hrr', hw⟩)
        · exact Or.inl ho
        · exact Or.inr ⟨r, List.mem_cons_self .., pair, hr, hp⟩
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', pair', hrr', hw⟩
      · rintro (ho | ⟨r', hr', pair', hrr', hw⟩)
        · exact Or.inl (Or.inl ho)
        · rcases List.mem_cons.mp hr' with rfl | htl
          · rw [hr, Option.some.injEq] at hrr'
            subst hrr'
            exact Or.inl (Or.inr hw)
          · exact Or.inr ⟨r', htl, pair', hrr', hw⟩

/-- `gossipExecRound` unfolds as folding `gossipExecOne` over `gossipRoundActions`. -/
theorem gossipExecRound_eq_foldl {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M) :
    gossipExecRound A p v st =
      (gossipRoundActions p st).foldl (gossipExecOne A p v) st := by
  unfold gossipExecRound gossipRoundActions
  cases h : st.seen.filter (fun tm => decide (tm.dest = p ∧ tm.id ∉ st.delivered)) with
  | nil => rfl
  | cons a tl =>
    simp only [List.map_cons, List.foldl_cons, List.foldl_map]

/-- Every process executes at least one FLP action per gossip round. -/
theorem gossipRoundActions_nonempty {P : Type u} {V : Type v} {S M : Type*}
    [DecidableEq P] (p : P) (st : GossipState P V S M) :
    (gossipRoundActions p st).length ≠ 0 := by
  unfold gossipRoundActions
  cases st.seen.filter (fun tm => decide (tm.dest = p ∧ tm.id ∉ st.delivered)) <;> simp

private theorem gossipExecOne_monotone {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M)
    (msg? : Option (TaggedMsg P M)) :
    (∀ tm ∈ st.seen, tm ∈ (gossipExecOne A p v st msg?).seen) ∧
    (∀ w ∈ st.seenOuts, w ∈ (gossipExecOne A p v st msg?).seenOuts) ∧
    (st.delivered ⊆ (gossipExecOne A p v st msg?).delivered) ∧
    ((st.seen.map TaggedMsg.id).Nodup →
      ((gossipExecOne A p v st msg?).seen.map TaggedMsg.id).Nodup) := by
  refine ⟨fun tm htm => mem_mergeTagged_of_mem_left _ _ htm, fun w hw => ?_, ?_, ?_⟩
  · dsimp only [gossipExecOne]
    cases writeOnce st.nativeOut (A.step p v st.sim (msg?.map TaggedMsg.toFlpMsg)).nextOut with
    | none => exact hw
    | some _ => exact List.mem_append_left _ hw
  · dsimp only [gossipExecOne]
    cases msg? with
    | none => exact Finset.Subset.rfl
    | some tm => exact Finset.subset_insert _ _
  · intro hNodup
    exact mergeTagged_nodup hNodup

/-- Folding `gossipExecOne` is monotone on `seen`, `seenOuts`, and `delivered`. -/
theorem gossipExecFold_monotone {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (acts : List (Option (TaggedMsg P M)))
    (st : GossipState P V S M) :
    (∀ tm ∈ st.seen, tm ∈ (acts.foldl (gossipExecOne A p v) st).seen) ∧
    (∀ w ∈ st.seenOuts, w ∈ (acts.foldl (gossipExecOne A p v) st).seenOuts) ∧
    (st.delivered ⊆ (acts.foldl (gossipExecOne A p v) st).delivered) ∧
    ((st.seen.map TaggedMsg.id).Nodup →
      ((acts.foldl (gossipExecOne A p v) st).seen.map TaggedMsg.id).Nodup) := by
  induction acts generalizing st with
  | nil => exact ⟨fun _ h => h, fun _ h => h, Finset.Subset.rfl, id⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have h1 := gossipExecOne_monotone A p v st a
    have h2 := ih (gossipExecOne A p v st a)
    exact ⟨fun tm htm => h2.1 tm (h1.1 tm htm),
      fun w hw => h2.2.1 w (h1.2.1 w hw),
      h1.2.2.1.trans h2.2.2.1,
      fun hN => h2.2.2.2 (h1.2.2.2 hN)⟩

/-! ### 0-Fault Fair FLP Extension from Any Finite Execution Prefix -/

/-- State of the deterministic 0-fault fair FLP scheduler: a configuration paired with a FIFO
queue `q` whose multiset equals `cfg.pool`. -/
private structure FairExtState (P : Type u) (V : Type v) (S M : Type*) where
  cfg : FlpConfig P V S M
  queue : List (FlpMsg P M)

/-- One step of the deterministic 0-fault fair FLP scheduler (alternating round-robin `none`
steps on even steps and FIFO head delivery on odd steps). -/
private noncomputable def fairExtStep {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] [Nonempty P] (A : FlpAlg P V S M)
    (k : ℕ) (st : FairExtState P V S M) : FlpAction P M × FairExtState P V S M :=
  let procs := Finset.univ.toList
  let p₀ := Classical.arbitrary P
  if k % 2 = 0 then
    let p := procs.getD ((k / 2) % procs.length) p₀
    let res := A.step p (st.cfg.proc p).input (st.cfg.proc p).internal none
    let outList := (res.outgoing.filter fun pm => decide (pm.1 ≠ p)).map fun pm => ⟨p, pm.1, pm.2⟩
    let cfg' : FlpConfig P V S M :=
      ⟨Function.update st.cfg.proc p
          ⟨(st.cfg.proc p).input, res.nextInternal, writeOnce (st.cfg.proc p).out res.nextOut⟩,
        st.cfg.pool + Multiset.ofList outList⟩
    ((p, none), ⟨cfg', st.queue ++ outList⟩)
  else
    match st.queue with
    | [] =>
      let res := A.step p₀ (st.cfg.proc p₀).input (st.cfg.proc p₀).internal none
      let outList :=
        (res.outgoing.filter fun pm => decide (pm.1 ≠ p₀)).map fun pm => ⟨p₀, pm.1, pm.2⟩
      let cfg' : FlpConfig P V S M :=
        ⟨Function.update st.cfg.proc p₀
            ⟨(st.cfg.proc p₀).input, res.nextInternal, writeOnce (st.cfg.proc p₀).out res.nextOut⟩,
          st.cfg.pool + Multiset.ofList outList⟩
      ((p₀, none), ⟨cfg', outList⟩)
    | m :: rest =>
      let p := m.dest
      let res := A.step p (st.cfg.proc p).input (st.cfg.proc p).internal (some m)
      let outList := (res.outgoing.filter fun pm => decide (pm.1 ≠ p)).map fun pm => ⟨p, pm.1, pm.2⟩
      let cfg' : FlpConfig P V S M :=
        ⟨Function.update st.cfg.proc p
            ⟨(st.cfg.proc p).input, res.nextInternal, writeOnce (st.cfg.proc p).out res.nextOut⟩,
          Multiset.ofList rest + Multiset.ofList outList⟩
      ((p, some m), ⟨cfg', rest ++ outList⟩)

/-- Any finite valid FLP execution prefix from `A.initConfig inp` to `cEnd` extends to a 0-fault
admissible infinite FLP execution. -/
theorem flp_extend_prefix {P : Type u} {V : Type v} {S M : Type*}
    [Finite P] [DecidableEq P] [Nonempty P] (A : FlpAlg P V S M) (inp : P → V)
    {N : ℕ} (prefCs : Fin (N + 1) → FlpConfig P V S M) (prefActs : Fin N → FlpAction P M)
    (hInit : prefCs 0 = A.initConfig inp)
    (hPref : ∀ i : Fin N, A.Step (prefActs i) (prefCs i.castSucc) (prefCs i.succ)) :
    ∃ e : FlpExec A inp, e.cs N = prefCs (Fin.last N) := by
  have : Fintype P := Fintype.ofFinite P
  let q₀ : List (FlpMsg P M) := (prefCs (Fin.last N)).pool.toList
  have hq₀ : (prefCs (Fin.last N)).pool = Multiset.ofList q₀ := (Multiset.coe_toList _).symm
  let tailStates : ℕ → FairExtState P V S M :=
    Nat.rec ⟨prefCs (Fin.last N), q₀⟩ (fun k st => (fairExtStep A k st).2)
  let tailActs : ℕ → FlpAction P M := fun k => (fairExtStep A k (tailStates k)).1
  have hQueueInv : ∀ k, (tailStates k).cfg.pool = Multiset.ofList (tailStates k).queue := by
    intro k
    induction k with
    | zero => exact hq₀
    | succ k ih =>
      change (fairExtStep A k (tailStates k)).2.cfg.pool =
        Multiset.ofList (fairExtStep A k (tailStates k)).2.queue
      unfold fairExtStep
      split_ifs with hEven
      · simp [ih, Multiset.coe_add]
      · cases hq : (tailStates k).queue with
        | nil => simp [ih, hq]
        | cons m rest => simp [Multiset.coe_add]
  have hTailStep : ∀ k, A.Step (tailActs k) (tailStates k).cfg (tailStates (k + 1)).cfg := by
    intro k
    change A.Step (fairExtStep A k (tailStates k)).1 (tailStates k).cfg
      (fairExtStep A k (tailStates k)).2.cfg
    unfold fairExtStep
    split_ifs with hEven
    · refine ⟨rfl, ?_⟩
      rfl
    · cases hq : (tailStates k).queue with
      | nil =>
        refine ⟨rfl, ?_⟩
        rfl
      | cons m rest =>
        refine ⟨rfl, rfl, Multiset.ofList rest, ?_, ?_⟩
        · rw [hQueueInv k, hq]; rfl
        · exact Multiset.coe_add _ _
  let cs : Cslib.ωSequence (FlpConfig P V S M) :=
    ⟨fun k => if h : k ≤ N then prefCs ⟨k, Nat.lt_succ_of_le h⟩ else (tailStates (k - N)).cfg⟩
  let acts : Cslib.ωSequence (FlpAction P M) :=
    ⟨fun k => if h : k < N then prefActs ⟨k, h⟩ else tailActs (k - N)⟩
  have hCsN : cs N = prefCs (Fin.last N) := by
    change (if h : N ≤ N then prefCs ⟨N, Nat.lt_succ_of_le h⟩ else _) = prefCs (Fin.last N)
    rw [dite_eq_left le_rfl]; rfl
  have hCsTail : ∀ t, cs (N + t) = (tailStates t).cfg := by
    intro t
    cases t with
    | zero => exact hCsN
    | succ t =>
      change (if h : N + (t + 1) ≤ N then _ else (tailStates (N + (t + 1) - N)).cfg) = _
      have hNot : ¬ (N + (t + 1) ≤ N) := by omega
      rw [dite_eq_right hNot]
      simp
  have hActsTail : ∀ t, acts (N + t) = tailActs t := by
    intro t
    change (if h : N + t < N then _ else tailActs (N + t - N)) = _
    have hNot : ¬ (N + t < N) := by omega
    rw [dite_eq_right hNot]
    simp
  have hAllSteps : ∀ k, A.Step (acts k) (cs k) (cs (k + 1)) := by
    intro k
    by_cases hlt : k < N
    · have h1 : cs k = prefCs ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ := by
        change (if h : k ≤ N then _ else _) = _; rw [dite_eq_left (Nat.le_of_lt hlt)]
      have h2 : cs (k + 1) = prefCs ⟨k + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)⟩ := by
        change (if h : k + 1 ≤ N then _ else _) = _; rw [dite_eq_left (Nat.succ_le_of_lt hlt)]
      have ha : acts k = prefActs ⟨k, hlt⟩ := by
        change (if h : k < N then _ else _) = _; rw [dite_eq_left hlt]
      rw [h1, h2, ha]
      exact hPref ⟨k, hlt⟩
    · have hge : N ≤ k := Nat.le_of_not_lt hlt
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [hActsTail t, hCsTail t, Nat.add_assoc, hCsTail (t + 1)]
      exact hTailStep t
  have hAllLive : ∀ p, FlpLive p acts := by
    intro p k
    let procs : List P := (Finset.univ : Finset P).toList
    rcases List.getElem_of_mem (Finset.mem_toList.mpr (Finset.mem_univ p)) with
      ⟨idx, hIdxLt, hIdxEq⟩
    have hLenPos : 0 < procs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hIdxLt
    let q := k / procs.length + 1
    let t := 2 * (q * procs.length + idx)
    refine ⟨N + t, ?_, ?_⟩
    · have : k < q * procs.length := by
        have hdm := Nat.div_add_mod k procs.length
        have hml := Nat.mod_lt k hLenPos
        have hqmul : q * procs.length = procs.length * (k / procs.length) + procs.length := by
          dsimp only [q]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / procs.length)]
        omega
      omega
    · rw [hActsTail t]
      change (fairExtStep A t (tailStates t)).1.1 = p
      unfold fairExtStep
      have hEven : t % 2 = 0 := by omega
      rw [ite_eq_left hEven]
      have hDiv : t / 2 = q * procs.length + idx := by omega
      have hMod : (t / 2) % procs.length = idx := by
        rw [hDiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hIdxLt]
      change procs.getD ((t / 2) % procs.length) _ = p
      rw [hMod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some,
        hIdxEq]
  have hFair : ∀ p, FlpLive p acts → ∀ m k, m.dest = p → m ∈ (cs k).pool →
      ∃ j, k ≤ j ∧ acts j = (p, some m) := by
    intro p _ m k hmd hmPool
    -- Advance `k` to `N + t₀` (`k ≤ N + t₀`), keeping `m` already delivered or still in pool.
    have hWalk : ∀ k₁ k₂, k₁ ≤ k₂ → m ∈ (cs k₁).pool →
        (∃ j, k₁ ≤ j ∧ j < k₂ ∧ acts j = (p, some m)) ∨ m ∈ (cs k₂).pool := by
      intro k₁ k₂ hle hm₁
      induction hle with
      | refl => exact Or.inr hm₁
      | @step c h1 ih =>
        rcases ih with ⟨j, hj1, hj2, hja⟩ | hmc
        · exact Or.inl ⟨j, hj1, Nat.lt_trans hj2 (Nat.lt_succ_self c), hja⟩
        · by_cases hDel : acts c = (p, some m)
          · exact Or.inl ⟨c, h1, Nat.lt_succ_self c, hDel⟩
          · right
            rcases hAllSteps c with ⟨_, hpool⟩
            cases ha : (acts c).2 with
            | none =>
              rw [ha] at hpool
              rw [hpool, Multiset.mem_add]; exact Or.inl hmc
            | some m' =>
              rw [ha] at hpool
              rcases hpool with ⟨hDest', rest, hCons, hPl⟩
              have hne : m ≠ m' := by
                intro hEq; subst hEq
                exact hDel (Prod.ext (hDest'.symm.trans hmd) ha)
              rw [hCons, Multiset.mem_cons] at hmc
              rcases hmc with rfl | hrest
              · exact absurd rfl hne
              · rw [hPl, Multiset.mem_add]; exact Or.inl hrest
    rcases hWalk k (max k N) (le_max_left _ _) hmPool with ⟨j, hkj, _, hj⟩ | hmMax
    · exact ⟨j, hkj, hj⟩
    · obtain ⟨t₀, ht₀⟩ := Nat.exists_eq_add_of_le (le_max_right k N)
      rw [ht₀, hCsTail t₀, hQueueInv t₀, Multiset.mem_coe] at hmMax
      rcases List.getElem_of_mem hmMax with ⟨d, hdLt, hdEq⟩
      -- Induct on queue position `d`: at each odd step, either `m` is at head (`d = 0`),
      -- or its position strictly decreases by 1.
      have hQueueDeliv : ∀ d t, (h : d < (tailStates t).queue.length) →
          (tailStates t).queue[d] = m →
          ∃ t', t ≤ t' ∧ tailActs t' = (p, some m) := by
        intro d
        induction d with
        | zero =>
          intro t hLt hEq
          by_cases hEven : t % 2 = 0
          · -- Even step appends to tail, so head at `t + 1` is still `m`, and `t + 1` is odd!
            have hOdd : ¬ ((t + 1) % 2 = 0) := by omega
            have hHead1 : ∃ rest, (tailStates (t + 1)).queue = m :: rest := by
              cases hq : (tailStates t).queue with
              | nil => simp [hq] at hLt
              | cons hd tl =>
                have hhd : hd = m := by simpa [hq] using hEq
                rw [hhd] at hq
                change ∃ rest, (fairExtStep A t (tailStates t)).2.queue = m :: rest
                unfold fairExtStep
                rw [ite_eq_left hEven, hq]
                exact ⟨tl ++ _, rfl⟩
            rcases hHead1 with ⟨rest, hq1⟩
            refine ⟨t + 1, Nat.le_succ t, ?_⟩
            change (fairExtStep A (t + 1) (tailStates (t + 1))).1 = (p, some m)
            unfold fairExtStep
            rw [ite_eq_right hOdd, hq1]
            simp [hmd]
          · cases hq : (tailStates t).queue with
            | nil => simp [hq] at hLt
            | cons hd tl =>
              have hhd : hd = m := by simpa [hq] using hEq
              rw [hhd] at hq
              refine ⟨t, le_rfl, ?_⟩
              change (fairExtStep A t (tailStates t)).1 = (p, some m)
              unfold fairExtStep
              rw [ite_eq_right hEven, hq]
              simp [hmd]
        | succ d ihd =>
          intro t hLt hEq
          by_cases hEven : t % 2 = 0
          · -- Even step keeps `m` at `d + 1`; odd step `t + 1` pops head and moves `m` to `d`.
            have hOdd : ¬ ((t + 1) % 2 = 0) := by omega
            have hQ1 : ∃ extra, (tailStates (t + 1)).queue = (tailStates t).queue ++ extra := by
              change ∃ extra, (fairExtStep A t (tailStates t)).2.queue = _
              unfold fairExtStep
              rw [ite_eq_left hEven]
              exact ⟨_, rfl⟩
            rcases hQ1 with ⟨extra, hq1⟩
            cases hq : (tailStates t).queue with
            | nil => simp [hq] at hLt
            | cons hd tl =>
              have hQ2 : ∃ extra2, (tailStates (t + 2)).queue = (tl ++ extra) ++ extra2 := by
                change ∃ extra2, (fairExtStep A (t + 1) (tailStates (t + 1))).2.queue = _
                unfold fairExtStep
                rw [ite_eq_right hOdd, hq1, hq]
                exact ⟨_, rfl⟩
              rcases hQ2 with ⟨extra2, hq2⟩
              have hdLtTl : d < tl.length := by simp [hq] at hLt; omega
              have hEqTl : tl[d] = m := by simpa [hq] using hEq
              have hdLt2 : d < (tailStates (t + 2)).queue.length := by
                rw [hq2, List.length_append, List.length_append]; omega
              have hEq2 : (tailStates (t + 2)).queue[d] = m := by
                simp only [hq2, List.getElem_append_left (by rw [List.length_append]; omega :
                  d < (tl ++ extra).length), List.getElem_append_left hdLtTl, hEqTl]
              rcases ihd (t + 2) hdLt2 hEq2 with ⟨t', ht', hAct⟩
              exact ⟨t', by omega, hAct⟩
          · cases hq : (tailStates t).queue with
            | nil => simp [hq] at hLt
            | cons hd tl =>
              have hQ1 : ∃ extra, (tailStates (t + 1)).queue = tl ++ extra := by
                change ∃ extra, (fairExtStep A t (tailStates t)).2.queue = _
                unfold fairExtStep
                rw [ite_eq_right hEven, hq]
                exact ⟨_, rfl⟩
              rcases hQ1 with ⟨extra, hq1⟩
              have hdLtTl : d < tl.length := by simp [hq] at hLt; omega
              have hEqTl : tl[d] = m := by simpa [hq] using hEq
              have hdLt1 : d < (tailStates (t + 1)).queue.length := by
                rw [hq1, List.length_append]; omega
              have hEq1 : (tailStates (t + 1)).queue[d] = m := by
                simp only [hq1, List.getElem_append_left hdLtTl, hEqTl]
              rcases ihd (t + 1) hdLt1 hEq1 with ⟨t', ht', hAct⟩
              exact ⟨t', by omega, hAct⟩
      rcases hQueueDeliv d t₀ hdLt hdEq with ⟨t', ht', hAct⟩
      refine ⟨N + t', ?_, ?_⟩
      · have hle : k ≤ max k N := le_max_left _ _
        omega
      · rw [hActsTail t', hAct]
  have hCs0 : cs 0 = A.initConfig inp := by
    change (if h : 0 ≤ N then prefCs ⟨0, Nat.lt_succ_of_le h⟩ else (tailStates (0 - N)).cfg) =
      A.initConfig inp
    rw [dite_eq_left (Nat.zero_le N)]
    exact hInit
  exact ⟨⟨cs, acts, ⟨hCs0, hAllSteps, fun p q hp _ => absurd (hAllLive p) hp, hFair⟩⟩, hCsN⟩

/-! ### Global Invariants and Two-Round Gossip Propagation -/

/-- Exact list of tagged messages created by process `p` during round `r` of `gossipCompile A`. -/
@[expose] noncomputable def roundMergedState {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) : GossipState P V S M :=
  let c := (gossipCompile A).ftrExec inp adv r
  let st := (c p).internal
  let recv := (gossipCompile A).ftrRecv (adv r) c p
  ⟨st.sim, st.stepCount, st.nativeOut,
    mergeAllSeen st.seen recv, st.delivered, mergeAllOuts st.seenOuts recv⟩

/-- Projections of `roundMergedState` unchanged by merging. -/
@[simp] theorem roundMergedState_sim {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    (roundMergedState A inp adv r p).sim =
      ((gossipCompile A).ftrExec inp adv r p).internal.sim := rfl

/-- Native output projection of `roundMergedState`. -/
@[simp] theorem roundMergedState_nativeOut {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    (roundMergedState A inp adv r p).nativeOut =
      ((gossipCompile A).ftrExec inp adv r p).internal.nativeOut := rfl

/-- Delivered set projection of `roundMergedState`. -/
@[simp] theorem roundMergedState_delivered {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    (roundMergedState A inp adv r p).delivered =
      ((gossipCompile A).ftrExec inp adv r p).internal.delivered := rfl

/-- List of tagged messages created during a fold of `gossipExecOne`. -/
@[expose] def foldCreated {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) :
    List (Option (TaggedMsg P M)) → GossipState P V S M → List (TaggedMsg P M)
  | [], _ => []
  | msg? :: tl, st =>
    let res := A.step p v st.sim (msg?.map TaggedMsg.toFlpMsg)
    tagOutgoing p st.stepCount res.outgoing ++
      foldCreated A p v tl (gossipExecOne A p v st msg?)

/-- Base equation for `foldCreated` on `[]`. -/
@[simp] theorem foldCreated_nil {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (st : GossipState P V S M) :
    foldCreated A p v [] st = [] := rfl

/-- Step equation for `foldCreated` on `msg? :: tl`. -/
@[simp] theorem foldCreated_cons {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (msg? : Option (TaggedMsg P M))
    (tl : List (Option (TaggedMsg P M))) (st : GossipState P V S M) :
    foldCreated A p v (msg? :: tl) st =
      tagOutgoing p st.stepCount (A.step p v st.sim (msg?.map TaggedMsg.toFlpMsg)).outgoing ++
        foldCreated A p v tl (gossipExecOne A p v st msg?) := rfl

/-- Messages created by process `p` in round `r` of `gossipCompile A`. -/
@[expose] noncomputable def roundCreated {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) : List (TaggedMsg P M) :=
  let stM := roundMergedState A inp adv r p
  foldCreated A p (inp p) (gossipRoundActions p stM) stM

/-- Properties of folding `gossipExecOne`: step counts, created message IDs, and outputs. -/
theorem gossipExec_fold_props {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : FlpAlg P V S M) (p : P) (v : V) (acts : List (Option (TaggedMsg P M)))
    (st : GossipState P V S M) :
    let st' := acts.foldl (gossipExecOne A p v) st
    let cr := foldCreated A p v acts st
    (st'.stepCount = st.stepCount + acts.length) ∧
    (∀ tm ∈ cr, tm.id.src = p ∧ tm.dest ≠ p ∧ st.stepCount ≤ tm.id.seq ∧
      tm.id.seq < st.stepCount + acts.length) ∧
    ((cr.map TaggedMsg.id).Nodup) ∧
    (∀ tm ∈ st'.seen, tm ∈ st.seen ∨ tm ∈ cr) ∧
    (∀ tm ∈ cr, tm.id ∈ st'.seen.map TaggedMsg.id) ∧
    (∀ w ∈ st'.seenOuts, w ∈ st.seenOuts ∨ st'.nativeOut = some w) ∧
    (∀ w, st'.nativeOut = some w → st.nativeOut = some w ∨ w ∈ st'.seenOuts) := by
  induction acts generalizing st with
  | nil =>
    refine ⟨by simp, by simp [foldCreated], by simp [foldCreated], fun _ h => Or.inl h,
      by simp [foldCreated], fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | cons a tl ih =>
    simp only [List.foldl_cons, foldCreated, List.length_cons]
    let st1 := gossipExecOne A p v st a
    have hIh := ih st1
    let res := A.step p v st.sim (a.map TaggedMsg.toFlpMsg)
    let newT := tagOutgoing p st.stepCount res.outgoing
    have hNewProps : ∀ tm ∈ newT, tm.id.src = p ∧ tm.dest ≠ p ∧ tm.id.seq = st.stepCount := by
      intro tm htm
      simp only [newT, tagOutgoing, List.mem_map] at htm
      rcases htm with ⟨⟨⟨d, b⟩, idx⟩, hMem, rfl⟩
      have hFilt : (d, b) ∈ res.outgoing.filter (fun pm => decide (pm.1 ≠ p)) := by
        have := List.mem_zipIdx hMem
        -- `List.of_mem_zipIdx` or direct projection:
        have h1 : (d, b) ∈ (res.outgoing.filter (fun pm => decide (pm.1 ≠ p))).map id := by
          have := List.fst_mem_of_mem_zipIdx hMem
          simpa using this
        simpa using h1
      have hne : d ≠ p := of_decide_eq_true (List.mem_filter.mp hFilt).2
      exact ⟨rfl, hne, rfl⟩
    have hNewNodup : (newT.map TaggedMsg.id).Nodup := by
      simp only [newT, tagOutgoing, List.map_map]
      have hIdxNodup : ∀ (l : List (P × M)) (n : ℕ),
          ((l.zipIdx n).map (fun x => (⟨p, st.stepCount, x.2⟩ : MsgId P))).Nodup := by
        intro l
        induction l with
        | nil => intro n; simp
        | cons hd tl' ih' =>
          intro n
          simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih' (n + 1)⟩
          intro hMem
          rcases List.mem_map.mp hMem with ⟨⟨pair, idx⟩, hIn, hEq⟩
          have hGe : n + 1 ≤ idx := (List.mem_zipIdx hIn).1
          have hIdxEq : idx = n := by
            have := congrArg MsgId.idx hEq
            exact this
          omega
      exact hIdxNodup _ 0
    have hSt1Step : st1.stepCount = st.stepCount + 1 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (List.foldl (gossipExecOne A p v) st1 tl).stepCount = _
      rw [hIh.1, hSt1Step]
      omega
    · intro tm htm
      rw [List.mem_append] at htm
      rcases htm with h1 | h2
      · rcases hNewProps tm h1 with ⟨hs, hd, hseq⟩
        exact ⟨hs, hd, by omega, by omega⟩
      · rcases hIh.2.1 tm h2 with ⟨hs, hd, h1, h2⟩
        exact ⟨hs, hd, by omega, by omega⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hNewNodup, hIh.2.2.1, fun id1 h1 id2 h2 hEq => ?_⟩
      subst hEq
      rcases List.mem_map.mp h1 with ⟨tm1, htm1, rfl⟩
      rcases List.mem_map.mp h2 with ⟨tm2, htm2, hEqId⟩
      have hseq1 := (hNewProps tm1 htm1).2.2
      have hseq2 := (hIh.2.1 tm2 htm2).2.2.1
      have : tm1.id.seq = tm2.id.seq := congrArg MsgId.seq hEqId.symm
      omega
    · intro tm htm
      rcases hIh.2.2.2.1 tm htm with h1 | h2
      · rcases mem_mergeTagged_subset st.seen newT h1 with hs | hn
        · exact Or.inl hs
        · exact Or.inr (List.mem_append_left _ hn)
      · exact Or.inr (List.mem_append_right _ h2)
    · intro tm htm
      rw [List.mem_append] at htm
      rcases htm with h1 | h2
      · have hIn1 : tm.id ∈ st1.seen.map TaggedMsg.id :=
          (id_mem_mergeTagged_iff st.seen newT tm.id).mpr (Or.inr (List.mem_map_of_mem h1))
        rcases List.mem_map.mp hIn1 with ⟨tm', htm', hIdEq⟩
        rw [← hIdEq]
        exact List.mem_map_of_mem ((gossipExecFold_monotone A p v tl st1).1 tm' htm')
      · exact hIh.2.2.2.2.1 tm h2
    · intro w hw
      rcases hIh.2.2.2.2.2.1 w hw with h1 | hNat
      · dsimp only [st1, gossipExecOne] at h1
        cases hN : writeOnce st.nativeOut
            (A.step p v st.sim (a.map TaggedMsg.toFlpMsg)).nextOut with
        | none =>
          rw [hN] at h1; exact Or.inl h1
        | some u =>
          rw [hN, List.mem_append, List.mem_singleton] at h1
          rcases h1 with hs | rfl
          · exact Or.inl hs
          · right
            have hNatMono : ∀ (l : List (Option (TaggedMsg P M))) (s : GossipState P V S M) (u : V),
                s.nativeOut = some u → (l.foldl (gossipExecOne A p v) s).nativeOut = some u := by
              intro l
              induction l with
              | nil => intro s u hu; exact hu
              | cons b bl ihl =>
                intro s u hu
                exact ihl (gossipExecOne A p v s b) u (by simp [gossipExecOne, hu])
            exact hNatMono tl st1 w hN
      · exact Or.inr hNat
    · intro w hw
      rcases hIh.2.2.2.2.2.2 w hw with h1 | hIn
      · dsimp only [st1, gossipExecOne] at h1
        cases hOld : st.nativeOut with
        | some u =>
          rw [hOld, writeOnce_some] at h1
          exact Or.inl h1
        | none =>
          right
          have hIn1 : w ∈ st1.seenOuts := by
            dsimp only [st1, gossipExecOne]
            rw [h1]
            exact List.mem_append_right _ (List.mem_singleton_self w)
          exact (gossipExecFold_monotone A p v tl st1).2.1 w hIn1
      · exact Or.inr hIn

/-- Master round-by-round invariant of `gossipCompile A`:
- `seen` IDs are `Nodup`, every seen message was genuinely created at an earlier round `< r` with
  unique payload determined by its `MsgId`;
- `seenOuts` only contains native outputs already produced by some process by round `r`, and every
  `out = some w` satisfies `w ∈ seenOuts`;
- `stepCount` equals the sum of steps up to round `r`, and every created message at round `< r`
  has `seq < stepCount r src`. -/
theorem gossipCompile_global_inv {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P) :
    let c := (gossipCompile A).ftrExec inp adv
    ∀ r : ℕ,
      (∀ p, (c r p).input = inp p) ∧
      (∀ p, ((c r p).internal.seen.map TaggedMsg.id).Nodup) ∧
      (∀ p tm, tm ∈ (c r p).internal.seen →
        ∃ r' < r, tm ∈ roundCreated A inp adv r' tm.id.src) ∧
      (∀ p r₁ r₂ tm₁ tm₂, r₁ < r → r₂ < r →
        tm₁ ∈ roundCreated A inp adv r₁ p → tm₂ ∈ roundCreated A inp adv r₂ p →
        tm₁.id = tm₂.id → r₁ = r₂ ∧ tm₁ = tm₂) ∧
      (∀ p r' tm, r' < r → tm ∈ roundCreated A inp adv r' p →
        tm.id.seq < (c r p).internal.stepCount) ∧
      (∀ p w, w ∈ (c r p).internal.seenOuts → ∃ q, (c r q).internal.nativeOut = some w) ∧
      (∀ p w, (c r p).out = some w → w ∈ (c r p).internal.seenOuts) ∧
      (∀ p id, id ∈ (c r p).internal.delivered →
        ∃ r' < r, ∃ tm ∈ roundCreated A inp adv r' id.src, tm.id = id ∧ tm.dest = p) := by
  intro c r
  induction r with
  | zero =>
    refine ⟨fun _ => rfl, fun _ => List.nodup_nil, fun _ _ h => by
      simp [c, gossipCompile] at h,
      fun _ _ _ _ _ h1 => absurd h1 (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => by simp [c, gossipCompile] at h,
      fun _ _ h => by simp [c, gossipCompile] at h,
      fun _ _ h => by simp [c, gossipCompile] at h⟩
  | succ r ih =>
    rcases ih with ⟨ihInp, ihNodup, ihSeen, ihUniq, ihSeq, ihOuts, ihOutMem, ihDeliv⟩
    -- Note `(c (r + 1) p).internal = gossipExecRound A p (inp p) (roundMergedState A inp adv r p)`.
    have hNextInt : ∀ p, (c (r + 1) p).internal =
        gossipExecRound A p (inp p) (roundMergedState A inp adv r p) := by
      intro p
      change (gossipCompile A).update p (c r p).input (c r p).internal
        ((gossipCompile A).ftrRecv (adv r) (c r) p) = _
      rw [ihInp p]
      rfl
    have hMergedSeen : ∀ p tm, tm ∈ (roundMergedState A inp adv r p).seen →
        ∃ r' < r, tm ∈ roundCreated A inp adv r' tm.id.src := by
      intro p tm htm
      rcases mem_mergeAllSeen_foldl Finset.univ.toList (c r p).internal.seen
        ((gossipCompile A).ftrRecv (adv r) (c r) p) htm with hOwn | ⟨q, _, pair, hRec, hMem⟩
      · exact ihSeen p tm hOwn
      · have hSend := ((gossipCompile A).ftrRecv_eq_some_iff _ _ p q pair).mp hRec
        have hp1 : pair.1 = (c r q).internal.seen := congrArg Prod.fst hSend.2.2.symm
        rw [hp1] at hMem
        exact ihSeen q tm hMem
    have hMergedOuts : ∀ p w, w ∈ (roundMergedState A inp adv r p).seenOuts →
        ∃ q, (c r q).internal.nativeOut = some w := by
      intro p w hw
      rcases (mem_mergeAllOuts_foldl_iff Finset.univ.toList (c r p).internal.seenOuts
        ((gossipCompile A).ftrRecv (adv r) (c r) p) w).mp hw with hOwn | ⟨q, _, pair, hRec, hMem⟩
      · exact ihOuts p w hOwn
      · have hSend := ((gossipCompile A).ftrRecv_eq_some_iff _ _ p q pair).mp hRec
        have hp2 : pair.2 = (c r q).internal.seenOuts := congrArg Prod.snd hSend.2.2.symm
        rw [hp2] at hMem
        exact ihOuts q w hMem
    have hNatMonoR : ∀ q w, (c r q).internal.nativeOut = some w →
        (c (r + 1) q).internal.nativeOut = some w := by
      intro q w hw
      rw [hNextInt q, gossipExecRound_eq_foldl]
      have hFoldMono : ∀ (l : List (Option (TaggedMsg P M))) (s : GossipState P V S M),
          s.nativeOut = some w → (l.foldl (gossipExecOne A q (inp q)) s).nativeOut = some w := by
        intro l
        induction l with
        | nil => intro s hs; exact hs
        | cons a tl ihl =>
          intro s hs; exact ihl (gossipExecOne A q (inp q) s a) (by simp [gossipExecOne, hs])
      exact hFoldMono _ _ hw
    have hStepGe : ∀ p, (c r p).internal.stepCount ≤ (c (r + 1) p).internal.stepCount := by
      intro p
      rw [hNextInt p, gossipExecRound_eq_foldl]
      have hP := (gossipExec_fold_props A p (inp p)
        (gossipRoundActions p (roundMergedState A inp adv r p))
        (roundMergedState A inp adv r p)).1
      change ((gossipRoundActions p (roundMergedState A inp adv r p)).foldl
        (gossipExecOne A p (inp p)) (roundMergedState A inp adv r p)).stepCount ≥ _
      rw [hP]
      exact Nat.le_add_right _ _
    refine ⟨fun p => ihInp p, fun p => ?_, fun p tm htm => ?_,
      fun p r₁ r₂ tm₁ tm₂ h1 h2 hc1 hc2 hEq => ?_,
      fun p r' tm hr' hcr => ?_, fun p w hw => ?_, fun p w hw => ?_, fun p id hid => ?_⟩
    · rw [hNextInt p, gossipExecRound_eq_foldl]
      exact (gossipExecFold_monotone A p (inp p) _ _).2.2.2
        (mergeAllSeen_foldl_nodup _ _ _ (ihNodup p))
    · rw [hNextInt p, gossipExecRound_eq_foldl] at htm
      have hProps := gossipExec_fold_props A p (inp p)
        (gossipRoundActions p (roundMergedState A inp adv r p))
        (roundMergedState A inp adv r p)
      rcases hProps.2.2.2.1 tm htm with hM | hCr
      · rcases hMergedSeen p tm hM with ⟨r', hr', hrc⟩
        exact ⟨r', Nat.lt_succ_of_lt hr', hrc⟩
      · have hSrc : tm.id.src = p := (hProps.2.1 tm hCr).1
        rw [hSrc]
        exact ⟨r, Nat.lt_succ_self r, hCr⟩
    · have hProps := gossipExec_fold_props A p (inp p)
        (gossipRoundActions p (roundMergedState A inp adv r p))
        (roundMergedState A inp adv r p)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | hr1 <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | hr2
      · exact ihUniq p r₁ r₂ tm₁ tm₂ h1' h2' hc1 hc2 hEq
      · subst r₂
        have hlt := ihSeq p r₁ tm₁ h1' hc1
        have hge := (hProps.2.1 tm₂ hc2).2.2.1
        have : tm₁.id.seq = tm₂.id.seq := congrArg MsgId.seq hEq
        change (c r p).internal.stepCount ≤ tm₂.id.seq at hge
        omega
      · subst r₁
        have hlt := ihSeq p r₂ tm₂ h2' hc2
        have hge := (hProps.2.1 tm₁ hc1).2.2.1
        have : tm₁.id.seq = tm₂.id.seq := congrArg MsgId.seq hEq
        change (c r p).internal.stepCount ≤ tm₁.id.seq at hge
        omega
      · subst r₁; subst r₂
        refine ⟨rfl, ?_⟩
        -- Both in `roundCreated A inp adv r p`, whose `.map TaggedMsg.id` is `Nodup`!
        have hNod := hProps.2.2.1
        have hUniqList : ∀ (l : List (TaggedMsg P M)), (l.map TaggedMsg.id).Nodup →
            ∀ x ∈ l, ∀ y ∈ l, x.id = y.id → x = y := by
          intro l
          induction l with
          | nil => intro _ _ hx; cases hx
          | cons hd tl ihl =>
            intro hN x hx y hy hId
            rw [List.map_cons, List.nodup_cons] at hN
            rcases List.mem_cons.mp hx with rfl | hxt <;>
              rcases List.mem_cons.mp hy with rfl | hyt
            · rfl
            · exact absurd (hId ▸ List.mem_map_of_mem hyt) hN.1
            · exact absurd (hId.symm ▸ List.mem_map_of_mem hxt) hN.1
            · exact ihl hN.2 x hxt y hyt hId
        exact hUniqList _ hNod tm₁ hc1 tm₂ hc2 hEq
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr'' | hrEq
      · exact (ihSeq p r' tm hr'' hcr).trans_le (hStepGe p)
      · subst r'
        rw [hNextInt p, gossipExecRound_eq_foldl]
        have hProps := gossipExec_fold_props A p (inp p)
          (gossipRoundActions p (roundMergedState A inp adv r p))
          (roundMergedState A inp adv r p)
        rw [hProps.1]
        exact (hProps.2.1 tm hcr).2.2.2
    · rw [hNextInt p, gossipExecRound_eq_foldl] at hw
      have hProps := gossipExec_fold_props A p (inp p)
        (gossipRoundActions p (roundMergedState A inp adv r p))
        (roundMergedState A inp adv r p)
      rcases hProps.2.2.2.2.2.1 w hw with hM | hNat
      · rcases hMergedOuts p w hM with ⟨q, hq⟩
        exact ⟨q, hNatMonoR q w hq⟩
      · exact ⟨p, by rw [hNextInt p, gossipExecRound_eq_foldl]; exact hNat⟩
    · change writeOnce (c r p).out ((gossipCompile A).output p (c r p).input (c r p).internal
        ((gossipCompile A).ftrRecv (adv r) (c r) p)) = some w at hw
      cases hOld : (c r p).out with
      | some u =>
        rw [hOld, writeOnce_some, Option.some.injEq] at hw
        subst hw
        have hInR : u ∈ (c r p).internal.seenOuts := ihOutMem p u hOld
        have hInM : u ∈ (roundMergedState A inp adv r p).seenOuts :=
          (mem_mergeAllOuts_foldl_iff _ _ _ u).mpr (Or.inl hInR)
        rw [hNextInt p, gossipExecRound_eq_foldl]
        exact (gossipExecFold_monotone A p (inp p) _ _).2.1 u hInM
      | none =>
        rw [hOld, writeOnce_none] at hw
        have hOutEq : (gossipCompile A).output p (c r p).input (c r p).internal
            ((gossipCompile A).ftrRecv (adv r) (c r) p) =
            match (c (r + 1) p).internal.nativeOut with
            | some u => some u
            | none => (c (r + 1) p).internal.seenOuts.head? := by
          rw [hNextInt p, ihInp p]; rfl
        rw [hOutEq] at hw
        cases hNat : (c (r + 1) p).internal.nativeOut with
        | some u =>
          rw [hNat, Option.some.injEq] at hw
          subst hw
          rw [hNextInt p, gossipExecRound_eq_foldl] at hNat ⊢
          have hProps := gossipExec_fold_props A p (inp p)
            (gossipRoundActions p (roundMergedState A inp adv r p))
            (roundMergedState A inp adv r p)
          rcases hProps.2.2.2.2.2.2 u hNat with hOldNat | hInNext
          · -- `u` was already `nativeOut` at round `r`, so `gossipExecOne` appends `u` on step 1.
            have hNonEmpty := gossipRoundActions_nonempty p (roundMergedState A inp adv r p)
            cases hActs : gossipRoundActions p (roundMergedState A inp adv r p) with
            | nil => simp [hActs] at hNonEmpty
            | cons a tl =>
              simp only [List.foldl_cons]
              have hIn1 :
                  u ∈ (gossipExecOne A p (inp p)
                    (roundMergedState A inp adv r p) a).seenOuts := by
                dsimp only [gossipExecOne]
                rw [hOldNat, writeOnce_some]
                exact List.mem_append_right _ (List.mem_singleton_self u)
              exact (gossipExecFold_monotone A p (inp p) tl _).2.1 u hIn1
          · exact hInNext
        | none =>
          rw [hNat] at hw
          exact List.mem_of_head? hw
    · rw [hNextInt p, gossipExecRound_eq_foldl] at hid
      have hFoldDeliv : ∀ (l : List (Option (TaggedMsg P M))) (s : GossipState P V S M),
          id ∈ (l.foldl (gossipExecOne A p (inp p)) s).delivered →
          id ∈ s.delivered ∨ ∃ tm, some tm ∈ l ∧ tm.id = id := by
        intro l
        induction l with
        | nil => intro s hs; exact Or.inl hs
        | cons a tl ihl =>
          intro s hs
          rcases ihl (gossipExecOne A p (inp p) s a) hs with h1 | ⟨tm, htm, hEq⟩
          · dsimp only [gossipExecOne] at h1
            cases a with
            | none => exact Or.inl h1
            | some tm =>
              rw [Finset.mem_insert] at h1
              rcases h1 with rfl | hs'
              · exact Or.inr ⟨tm, List.mem_cons_self .., rfl⟩
              · exact Or.inl hs'
          · exact Or.inr ⟨tm, List.mem_cons_of_mem _ htm, hEq⟩
      rcases hFoldDeliv _ _ hid with hOld | ⟨tm, hMemA, rfl⟩
      · rcases ihDeliv p id hOld with ⟨r', hr', tm, hrc, h1, h2⟩
        exact ⟨r', Nat.lt_succ_of_lt hr', tm, hrc, h1, h2⟩
      · have hMemFilt : tm ∈ (roundMergedState A inp adv r p).seen.filter
            (fun tm => decide (tm.dest = p ∧
              tm.id ∉ (roundMergedState A inp adv r p).delivered)) := by
          unfold gossipRoundActions at hMemA
          cases hF : (roundMergedState A inp adv r p).seen.filter
              (fun tm => decide (tm.dest = p ∧
                tm.id ∉ (roundMergedState A inp adv r p).delivered)) with
          | nil => rw [hF] at hMemA; simp at hMemA
          | cons hd tl =>
            rw [hF, List.mem_map] at hMemA
            rcases hMemA with ⟨tm', htm', hEq⟩
            cases hEq
            exact htm'
        rcases List.mem_filter.mp hMemFilt with ⟨htmSeen, hCond⟩
        have hDest : tm.dest = p := (of_decide_eq_true hCond).1
        rcases hMergedSeen p tm htmSeen with ⟨r', hr', hrc⟩
        exact ⟨r', Nat.lt_succ_of_lt hr', tm, hrc, rfl, hDest⟩

/-- Two-round gossip propagation for seen message IDs and seen outputs (`main.tex:362-365`). -/
private theorem gossip_two_round_spread {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P) :
    let c := (gossipCompile A).ftrExec inp adv
    (∀ r p q id, id ∈ ((c r p).internal.seen.map TaggedMsg.id) →
      (p = q ∨ p ∈ ftrHeard (adv r) q) →
      id ∈ ((c (r + 1) q).internal.seen.map TaggedMsg.id) ∧
      (∀ tm ∈ (c r p).internal.seen, tm.id = id → tm.dest = q →
        id ∈ (c (r + 1) q).internal.delivered)) ∧
    (∀ r p q w, w ∈ (c r p).internal.seenOuts →
      (p = q ∨ p ∈ ftrHeard (adv r) q) →
      w ∈ (c (r + 1) q).internal.seenOuts ∧ ((c (r + 1) q).out).isSome = true) := by
  intro c
  have hInp := fun r => (gossipCompile_global_inv A inp adv r).1
  have hNextInt : ∀ r q, (c (r + 1) q).internal =
      gossipExecRound A q (inp q) (roundMergedState A inp adv r q) := by
    intro r q
    change (gossipCompile A).update q (c r q).input (c r q).internal
      ((gossipCompile A).ftrRecv (adv r) (c r) q) = _
    rw [hInp r q]; rfl
  constructor
  · intro r p q id hid hpq
    have hInM : id ∈ (roundMergedState A inp adv r q).seen.map TaggedMsg.id := by
      rw [roundMergedState, mergeAllSeen, id_mem_mergeAllSeen_foldl_iff]
      rcases hpq with rfl | hHeard
      · exact Or.inl hid
      · right
        refine ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p),
          ((c r p).internal.seen, (c r p).internal.seenOuts), ?_, hid⟩
        rw [mem_ftrHeard_iff] at hHeard
        exact (gossipCompile A).ftrRecv_of_ne_of_ne_miss _ hHeard.1 hHeard.2
    constructor
    · rcases List.mem_map.mp hInM with ⟨tm, htm, rfl⟩
      rw [hNextInt r q, gossipExecRound_eq_foldl]
      exact List.mem_map_of_mem ((gossipExecFold_monotone A q (inp q) _ _).1 tm htm)
    · intro tm htm hIdEq hDest
      subst hIdEq
      -- In `roundMergedState A inp adv r q`, some `tm'` with `tm'.id = tm.id` lies in `.seen`.
      -- By uniqueness of created messages, `tm' = tm`, hence `tm'.dest = q`!
      rcases List.mem_map.mp hInM with ⟨tm', htm', hId'⟩
      have hInvR := gossipCompile_global_inv A inp adv r
      have hCrTm := hInvR.2.2.1 p tm htm
      have hCrTm' : ∃ r' < r, tm' ∈ roundCreated A inp adv r' tm'.id.src := by
        rcases mem_mergeAllSeen_foldl Finset.univ.toList (c r q).internal.seen
          ((gossipCompile A).ftrRecv (adv r) (c r) q) htm' with hOwn | ⟨s, _, pair, hRec, hMem⟩
        · exact hInvR.2.2.1 q tm' hOwn
        · have hSend := ((gossipCompile A).ftrRecv_eq_some_iff _ _ q s pair).mp hRec
          have hp1 : pair.1 = (c r s).internal.seen := congrArg Prod.fst hSend.2.2.symm
          rw [hp1] at hMem
          exact hInvR.2.2.1 s tm' hMem
      rcases hCrTm with ⟨r₁, hr₁, hc₁⟩
      rcases hCrTm' with ⟨r₂, hr₂, hc₂⟩
      have hSrcEq : tm'.id.src = tm.id.src := congrArg MsgId.src hId'
      rw [hSrcEq] at hc₂
      have hTmEq : tm' = tm := (hInvR.2.2.2.1 tm.id.src r₂ r₁ tm' tm hr₂ hr₁ hc₂ hc₁ hId').2
      subst hTmEq
      rw [hNextInt r q, gossipExecRound_eq_foldl]
      by_cases hAlready : tm'.id ∈ (roundMergedState A inp adv r q).delivered
      · exact (gossipExecFold_monotone A q (inp q) _ _).2.2.1 hAlready
      · have hInActs : some tm' ∈ gossipRoundActions q (roundMergedState A inp adv r q) :=
          mem_gossipRoundActions_some_iff.mpr ⟨htm', hDest, hAlready⟩
        have hFoldIn : ∀ (l : List (Option (TaggedMsg P M))) (s : GossipState P V S M),
            some tm' ∈ l → tm'.id ∈ (l.foldl (gossipExecOne A q (inp q)) s).delivered := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons a tl ihl =>
            intro s h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | htl
            · exact (gossipExecFold_monotone A q (inp q) tl _).2.2.1
                (Finset.mem_insert_self _ _)
            · exact ihl _ htl
        exact hFoldIn _ _ hInActs
  · intro r p q w hw hpq
    have hInM : w ∈ (roundMergedState A inp adv r q).seenOuts := by
      rw [roundMergedState, mergeAllOuts, mem_mergeAllOuts_foldl_iff]
      rcases hpq with rfl | hHeard
      · exact Or.inl hw
      · right
        refine ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p),
          ((c r p).internal.seen, (c r p).internal.seenOuts), ?_, hw⟩
        rw [mem_ftrHeard_iff] at hHeard
        exact (gossipCompile A).ftrRecv_of_ne_of_ne_miss _ hHeard.1 hHeard.2
    have hInNext : w ∈ (c (r + 1) q).internal.seenOuts := by
      rw [hNextInt r q, gossipExecRound_eq_foldl]
      exact (gossipExecFold_monotone A q (inp q) _ _).2.1 w hInM
    refine ⟨hInNext, ?_⟩
    change (writeOnce (c r q).out ((gossipCompile A).output q (c r q).input (c r q).internal
      ((gossipCompile A).ftrRecv (adv r) (c r) q))).isSome = true
    cases hOld : (c r q).out with
    | some _ => simp
    | none =>
      rw [writeOnce_none]
      have hOutEq : (gossipCompile A).output q (c r q).input (c r q).internal
          ((gossipCompile A).ftrRecv (adv r) (c r) q) =
          match (c (r + 1) q).internal.nativeOut with
          | some u => some u
          | none => (c (r + 1) q).internal.seenOuts.head? := by
        rw [hNextInt r q, hInp r q]; rfl
      rw [hOutEq]
      cases (c (r + 1) q).internal.nativeOut with
      | some _ => rfl
      | none =>
        cases hL : (c (r + 1) q).internal.seenOuts with
        | nil => rw [hL] at hInNext; cases hInNext
        | cons _ _ => rfl

/-- Monotonicity of `seen` IDs and `seenOuts` across rounds. -/
private theorem gossip_seen_mono {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (p : P) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (∀ id ∈ ((gossipCompile A).ftrExec inp adv r₁ p).internal.seen.map TaggedMsg.id,
      id ∈ ((gossipCompile A).ftrExec inp adv r₂ p).internal.seen.map TaggedMsg.id) ∧
    (∀ w ∈ ((gossipCompile A).ftrExec inp adv r₁ p).internal.seenOuts,
      w ∈ ((gossipCompile A).ftrExec inp adv r₂ p).internal.seenOuts) := by
  induction hr with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | step _ ih =>
    rename_i r _
    have hSp := gossip_two_round_spread A inp adv
    exact ⟨fun id hid => (hSp.1 r p p id (ih.1 id hid) (Or.inl rfl)).1,
      fun w hw => (hSp.2 r p p w (ih.2 w hw) (Or.inl rfl)).1⟩

/-- If `tm` is in `p`'s `seen` at round `r` and some `q ≠ p` hears from `p` at round `r' ≥ r`,
then `tm.dest` delivers `tm.id` by round `r' + 2`. -/
theorem gossip_deliver_of_heard {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    {r r' : ℕ} (hrr' : r ≤ r') {p q : P} (hpq : p ≠ q)
    (hHeard : p ∈ ftrHeard (adv r') q)
    {tm : TaggedMsg P M} (htm : tm ∈ ((gossipCompile A).ftrExec inp adv r p).internal.seen) :
    tm.id ∈ ((gossipCompile A).ftrExec inp adv (r' + 2) tm.dest).internal.delivered := by
  have hSp := gossip_two_round_spread A inp adv
  have hMonoP := (gossip_seen_mono A inp adv p hrr').1 tm.id (List.mem_map_of_mem htm)
  have hAtP :
      tm.id ∈ ((gossipCompile A).ftrExec inp adv (r' + 1) p).internal.seen.map TaggedMsg.id :=
    (hSp.1 r' p p tm.id hMonoP (Or.inl rfl)).1
  have hAtQ :
      tm.id ∈ ((gossipCompile A).ftrExec inp adv (r' + 1) q).internal.seen.map TaggedMsg.id :=
    (hSp.1 r' p q tm.id hMonoP (Or.inr hHeard)).1
  have hPick : (p = tm.dest ∨ p ∈ ftrHeard (adv (r' + 1)) tm.dest) ∨
      (q = tm.dest ∨ q ∈ ftrHeard (adv (r' + 1)) tm.dest) := by
    by_cases h1 : p = tm.dest
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : q = tm.dest
      · exact Or.inr (Or.inl h2)
      · by_cases hMiss : adv (r' + 1) tm.dest = some p
        · exact Or.inr (Or.inr (mem_ftrHeard_iff.mpr
            ⟨h2, by rw [hMiss]; exact fun h => hpq (Option.some.inj h)⟩))
        · exact Or.inl (Or.inr (mem_ftrHeard_iff.mpr ⟨h1, hMiss⟩))
  have hInv1 := gossipCompile_global_inv A inp adv (r' + 1)
  rcases (gossipCompile_global_inv A inp adv r).2.2.1 p tm htm with ⟨r0, hr0, hcr0⟩
  rcases hPick with hP | hQ
  · rcases List.mem_map.mp hAtP with ⟨tm1, htm1, hId1⟩
    rcases hInv1.2.2.1 p tm1 htm1 with ⟨r1, hr1, hcr1⟩
    rw [congrArg MsgId.src hId1] at hcr1
    have hEq := (hInv1.2.2.2.1 tm.id.src r1 r0 tm1 tm hr1 (by omega) hcr1 hcr0 hId1).2
    subst hEq; exact (hSp.1 (r' + 1) p tm1.dest tm1.id hAtP hP).2 tm1 htm1 rfl rfl
  · rcases List.mem_map.mp hAtQ with ⟨tm1, htm1, hId1⟩
    rcases hInv1.2.2.1 q tm1 htm1 with ⟨r1, hr1, hcr1⟩
    rw [congrArg MsgId.src hId1] at hcr1
    have hEq := (hInv1.2.2.2.1 tm.id.src r1 r0 tm1 tm hr1 (by omega) hcr1 hcr0 hId1).2
    subst hEq; exact (hSp.1 (r' + 1) q tm1.dest tm1.id hAtQ hQ).2 tm1 htm1 rfl rfl

/-- If `w ∈ seenOuts` of `p` at round `r` and some `q ≠ p` hears from `p` at round `r' ≥ r`, then
every process `d` has output by round `r' + 2`. -/
theorem gossip_output_of_heard {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    {r r' : ℕ} (hrr' : r ≤ r') {p q : P} (hpq : p ≠ q)
    (hHeard : p ∈ ftrHeard (adv r') q)
    {w : V} (hw : w ∈ ((gossipCompile A).ftrExec inp adv r p).internal.seenOuts) (d : P) :
    (((gossipCompile A).ftrExec inp adv (r' + 2) d).out).isSome = true := by
  have hSp := gossip_two_round_spread A inp adv
  have hMonoP := (gossip_seen_mono A inp adv p hrr').2 w hw
  have hAtP := (hSp.2 r' p p w hMonoP (Or.inl rfl)).1
  have hAtQ := (hSp.2 r' p q w hMonoP (Or.inr hHeard)).1
  by_cases h1 : p = d
  · exact (hSp.2 (r' + 1) p d w hAtP (Or.inl h1)).2
  · by_cases h2 : q = d
    · exact (hSp.2 (r' + 1) q d w hAtQ (Or.inl h2)).2
    · by_cases hMiss : adv (r' + 1) d = some p
      · exact (hSp.2 (r' + 1) q d w hAtQ (Or.inr (mem_ftrHeard_iff.mpr
          ⟨h2, by rw [hMiss]; exact fun hEq => hpq (Option.some.inj hEq)⟩))).2
      · exact (hSp.2 (r' + 1) p d w hAtP (Or.inr (mem_ftrHeard_iff.mpr ⟨h1, hMiss⟩))).2

/-- Initial internal gossip state at round `0`. -/
theorem gossipCompile_init_internal {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P) (p : P) :
    ((gossipCompile A).ftrExec inp adv 0 p).internal =
      ⟨A.init p (inp p), 0, none, [], ∅, []⟩ := by rfl

/-- One-round internal transition equation for `gossipCompile A`. -/
theorem gossipCompile_next_internal {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    ((gossipCompile A).ftrExec inp adv (r + 1) p).internal =
      gossipExecRound A p (inp p) (roundMergedState A inp adv r p) := by
  change (gossipCompile A).update p ((gossipCompile A).ftrExec inp adv r p).input _ _ = _
  rw [(gossipCompile_global_inv A inp adv r).1 p]; rfl

/-- Output transition equation for `gossipCompile A`. -/
theorem gossipCompile_output_eq {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    (gossipCompile A).output p ((gossipCompile A).ftrExec inp adv r p).input
      ((gossipCompile A).ftrExec inp adv r p).internal
      ((gossipCompile A).ftrRecv (adv r) ((gossipCompile A).ftrExec inp adv r) p) =
      match ((gossipCompile A).ftrExec inp adv (r + 1) p).internal.nativeOut with
      | some u => some u
      | none => ((gossipCompile A).ftrExec inp adv (r + 1) p).internal.seenOuts.head? := by
  rw [gossipCompile_next_internal A inp adv r p]
  change (match (gossipExecRound A p ((gossipCompile A).ftrExec inp adv r p).input _).nativeOut with
    | some u => some u
    | none => (gossipExecRound A p ((gossipCompile A).ftrExec inp adv r p).input _).seenOuts.head?)
    = _
  rw [(gossipCompile_global_inv A inp adv r).1 p]; rfl

/-- Message IDs in `roundMergedState` are duplicate-free. -/
theorem roundMergedState_seen_nodup {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    ((roundMergedState A inp adv r p).seen.map TaggedMsg.id).Nodup :=
  mergeAllSeen_foldl_nodup _ _ _ ((gossipCompile_global_inv A inp adv r).2.1 p)

/-- Every tagged message in `roundMergedState` came from `p`'s own `seen` or a heard sender `q`. -/
theorem mem_roundMergedState_seen {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    {r : ℕ} {p : P} {tm : TaggedMsg P M} (htm : tm ∈ (roundMergedState A inp adv r p).seen) :
    tm ∈ ((gossipCompile A).ftrExec inp adv r p).internal.seen ∨
    ∃ q, q ≠ p ∧ adv r p ≠ some q ∧ tm ∈ ((gossipCompile A).ftrExec inp adv r q).internal.seen := by
  rcases mem_mergeAllSeen_foldl Finset.univ.toList
    ((gossipCompile A).ftrExec inp adv r p).internal.seen _ htm with
    hOwn | ⟨q, _, pair, hRec, hMem⟩
  · exact Or.inl hOwn
  · have hSend := ((gossipCompile A).ftrRecv_eq_some_iff _ _ p q pair).mp hRec
    rw [congrArg Prod.fst hSend.2.2.symm] at hMem
    exact Or.inr ⟨q, hSend.1, hSend.2.1, hMem⟩

end

end Papers.arxiv_2305_02295
