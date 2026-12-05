module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisansala P. Yatapanage, "Rely/Guarantee,
   Refinement and the ABA Problem: Part 1", arXiv:2311.15250, https://arxiv.org/abs/2311.15250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Papers.arxiv_2311_15250.RelyGuarantee
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# The Herlihy–Wing Queue: Non-Fixed Linearisation Points, Retrieve Functions, and Rely/Guarantee

This module formalizes Section 3 (`main.tex:1511-1722`) of Nisansala P. Yatapanage,
*"Rely/Guarantee, Refinement and the ABA Problem: Part 1"* (`arXiv:2311.15250`).

## Main definitions

* `QueueState₀`, `enq₀Post`, `deq₀Post`, `HWQueueOp`, `HWQueueResp`, `hwQueueSeqSpec`: abstract
  FIFO queue specification `Σ₀`, `enq₀`, `deq₀` (`main.tex:1558-1578`) and its canonical
  `Cslib.Distributed.ConcurrentObjects.SeqSpec`.
* `HWPhase`, `HWExecState`, `HWExecStep`, `HWExecReachable`: concrete operational semantics of
  the finite-array Herlihy–Wing queue algorithm (Fig. 3, `main.tex:1515-1539, 1613`).
* `HWState₁`, `invHWState₁`, `noChange`: VDM concrete state `Σ₁`, array-bounds invariant
  `inv-Σ₁`, and unchanged-state predicate `noChange` (`main.tex:1615-1625, 1645-1649`).
* `relyDeq₁Literal`, `guarDeq₁Literal`, `guarDeq₁Repaired`: literal VDM specification `deq₁`
  (`main.tex:1629-1641`) and its transitive repair.
* `firstSlot`, `retrDeqRaw`, `retrDeq`: the helper `first` (`main.tex:1665-1675`) and retrieve
  function `retr-deq` (`main.tex:1657-1660`).
* `HWEnqState`, `relyEnq₁`, `guarEnq₁Literal`, `guarEnq₁Repaired`: literal VDM specification
  `enq₁` (`main.tex:1680-1695`) and its transitive repair accommodating the two-step enqueue
  implementation.

## Main results

* `hw_nonfixed_lp_trace_reachable_and_linearizable`: the paper's non-fixed linearization point
  execution (`main.tex:1544-1550`) is reachable in `HWExecReachable` and linearizable to
  `hwQueueSeqSpec` via the sequential history `[enq(B), enq(A), deq() → B]` (`main.tex:1654`).
* `guarDeq₁Literal_rejects_index0_skip` and `guarDeq₁Literal_allows_index1_deq`: exact contrast
  between invalid `[A, B]` with `index = 0` and valid `[A, B]` with `index = 1`
  (`main.tex:1552-1554, 1651`).
* `guarDeq₁Literal_not_transitive`, `guarDeq₁Literal_last_not_transitive`, and
  `enq_write_violates_relyDeq₁Literal`: Case-1 counterexamples for literal `deq₁`, paired with
  `guarDeq₁Repaired_refl`, `guarDeq₁Repaired_trans`, and `hwDeqStep_satisfies_guarDeq₁Repaired`.
* `firstSlot_spec`, `retrDeqRaw_not_tail_example`, `retrDeq_example_AB_index0`,
  `retrDeq_example_AB_index1`, `retrDeq_example_ABC_index1`, and
  `retrDeq_linearizationStep_refines_deq₀`: `retr-deq` refinement at the linearization step
  (`main.tex:1653-1677`), paired with `deq₁_endToEnd_not_refines_deq₀`.
* `hwEnqReserve_violates_guarEnq₁Literal` and `guarEnq₁Literal_not_transitive`: Case-1
  counterexamples showing literal `guar-enq₁` forbids the slot-reservation step of Fig. 3 and is
  not transitive, paired with `guarEnq₁Repaired_refl`, `guarEnq₁Repaired_trans`,
  `hwEnqReserve_satisfies_guarEnq₁Repaired`, `hwEnqWrite_satisfies_guarEnq₁Repaired`,
  `guarDeq₁Repaired_preserves_relyEnq₁`, `guarEnq₁Repaired_preserves_other_relyEnq₁`, and
  `enq₁_endToEnd_not_refines_enq₀` (`main.tex:1680-1703`).
-/

public section

namespace Papers.arxiv_2311_15250

open Cslib.Distributed.ConcurrentObjects

universe u v

/-! ### Abstract sequential FIFO queue `Σ₀`, `enq₀`, `deq₀` and `SeqSpec` (`main.tex:1558-1578`) -/

/-- Abstract VDM state `Σ₀` for the Herlihy–Wing queue (`main.tex:1559-1561`). -/
@[ext]
structure QueueState₀ (Val : Type u) where
  /-- Abstract FIFO sequence of queued values (head is oldest). -/
  list : List Val
  deriving @[expose] DecidableEq

/-- Postcondition of atomic `enq₀(v)` (`main.tex:1565-1570`): `list' = list ⌢ [v]`. -/
@[expose]
def enq₀Post {Val : Type u} (v : Val) (s s' : QueueState₀ Val) : Prop :=
  s'.list = s.list ++ [v]

/-- Postcondition of atomic `deq₀() x : Val` (`main.tex:1572-1578`): `list' = tl list ∧ x = hd list`
(using `List.head? = some x` to guard empty queues). -/
@[expose]
def deq₀Post {Val : Type u} (s s' : QueueState₀ Val) (x : Val) : Prop :=
  s'.list = s.list.tail ∧ s.list.head? = some x

/-- Operations on the Herlihy–Wing FIFO queue (`enq v`, `deq`). -/
inductive HWQueueOp (Val : Type u) where
  /-- Enqueue value `v` at the back of the queue. -/
  | enq (v : Val)
  /-- Dequeue and return the front value of the queue (blocking/retrying while empty). -/
  | deq
  deriving @[expose] DecidableEq

/-- Responses returned by the Herlihy–Wing FIFO queue (`enqAck`, `deqRet v`). -/
inductive HWQueueResp (Val : Type u) where
  /-- Acknowledge completion of `enq`. -/
  | enqAck
  /-- Return the dequeued value `v`. -/
  | deqRet (v : Val)
  deriving @[expose] DecidableEq

/-- Legal sequential histories of a partial FIFO queue starting from state `q : List Val`
(`enq v` appends `v` returning `enqAck`; `deq` removes and returns the head when non-empty). -/
@[expose]
def evalHWQueue {P : Type u} {Val : Type v} :
    List Val → History P (fun _ : Unit => HWQueueOp Val) (fun _ : Unit => HWQueueResp Val) → Prop
  | _, [] => True
  | _, [.inv _ () _] => True
  | q, .inv p₁ () (.enq v) :: .resp p₂ () .enqAck :: rest =>
    p₁ = p₂ ∧ evalHWQueue (q ++ [v]) rest
  | v :: q, .inv p₁ () .deq :: .resp p₂ () (.deqRet x) :: rest =>
    p₁ = p₂ ∧ x = v ∧ evalHWQueue q rest
  | _, _ => False

private theorem evalHWQueue_isSequential {P : Type u} {Val : Type v} :
    ∀ (q : List Val)
      (H : History P (fun _ : Unit => HWQueueOp Val) (fun _ : Unit => HWQueueResp Val)),
      evalHWQueue q H → History.IsSequential H
  | _, [], _ => trivial
  | _, [.inv _ () _], _ => trivial
  | _, [.resp _ _ _], h => False.elim h
  | _, .inv _ _ _ :: .inv _ _ _ :: _, h => False.elim h
  | _, .resp _ _ _ :: _ :: _, h => False.elim h
  | q, .inv _ () (.enq v) :: .resp _ () .enqAck :: rest, h =>
    ⟨h.1, rfl, evalHWQueue_isSequential (q ++ [v]) rest h.2⟩
  | _, .inv _ () (.enq _) :: .resp _ () (.deqRet _) :: _, h => False.elim h
  | [], .inv _ () .deq :: .resp _ () .enqAck :: _, h => False.elim h
  | [], .inv _ () .deq :: .resp _ () (.deqRet _) :: _, h => False.elim h
  | _ :: _, .inv _ () .deq :: .resp _ () .enqAck :: _, h => False.elim h
  | _ :: q, .inv _ () .deq :: .resp _ () (.deqRet _) :: rest, h =>
    ⟨h.1, rfl, evalHWQueue_isSequential q rest h.2.2⟩

private theorem evalHWQueue_prefix_closed {P : Type u} {Val : Type v} :
    ∀ (q : List Val)
      (H₁ H₂ : History P (fun _ : Unit => HWQueueOp Val) (fun _ : Unit => HWQueueResp Val)),
      H₁ <+: H₂ → evalHWQueue q H₂ → evalHWQueue q H₁
  | _, [], _, _, _ => trivial
  | _, [e₁], H₂, hpre, h₂ => by
    obtain ⟨t, rfl⟩ := hpre
    cases e₁ with
    | inv _ u _ => cases u; trivial
    | resp _ _ _ => cases t <;> exact False.elim h₂
  | q, e₁ :: e₂ :: rest₁, H₂, hpre, h₂ => by
    obtain ⟨t, ht⟩ := hpre
    rcases H₂ with _ | ⟨a, _ | ⟨b, rest₂⟩⟩
    · nomatch ht
    · injection ht with _ htail; nomatch htail
    · injection ht with ha htail
      injection htail with hb hrest
      subst ha hb
      cases e₁ with
      | resp _ _ _ => exact False.elim h₂
      | inv p₁ u₁ op₁ =>
        cases u₁
        cases e₂ with
        | inv _ _ _ => exact False.elim h₂
        | resp p₂ u₂ res₂ =>
          cases u₂
          cases op₁ with
          | enq v =>
            cases res₂ with
            | enqAck =>
              exact ⟨h₂.1, evalHWQueue_prefix_closed (q ++ [v]) rest₁ rest₂ ⟨t, hrest⟩ h₂.2⟩
            | deqRet _ => exact False.elim h₂
          | deq =>
            cases res₂ with
            | enqAck => cases q <;> exact False.elim h₂
            | deqRet x =>
              cases q with
              | nil => exact False.elim h₂
              | cons hd tl =>
                exact ⟨h₂.1, h₂.2.1, evalHWQueue_prefix_closed tl rest₁ rest₂ ⟨t, hrest⟩ h₂.2.2⟩

/-- Canonical `Cslib.Distributed.ConcurrentObjects.SeqSpec` for the FIFO queue
(`main.tex:1558-1578`) initialized to the empty queue `[]`. -/
def hwQueueSeqSpec (P : Type u) (Val : Type v) :
    SeqSpec P (fun _ : Unit => HWQueueOp Val) (fun _ : Unit => HWQueueResp Val) () where
  allowed := { H | evalHWQueue ([] : List Val) H }
  nil_mem := trivial
  obj_eq := fun _ _ _ => rfl
  isSequential := fun h => evalHWQueue_isSequential [] _ h
  prefix_closed := fun hpre h => evalHWQueue_prefix_closed [] _ _ hpre h

/-! ### Concrete operational semantics of the Herlihy–Wing queue (Fig. 3, `main.tex:1515-1539`) -/

/-- Fine-grained local control phase of a process executing Fig. 3 (`HWcode`,
`main.tex:1515-1537`). -/
inductive HWPhase (Val : Type u) where
  /-- Process is idle. -/
  | idle
  /-- Invoked `enq(v)`: ready to execute atomic `<index = last; last = last + 1>`. -/
  | enqReserve (v : Val)
  /-- Reserved slot `idx`: ready to execute `q[idx] = v`. -/
  | enqWrite (v : Val) (idx : ℕ)
  /-- Invoked `deq()`: ready to execute `range = last; index = 0`. -/
  | deqOuter
  /-- Scanning inner loop with upper bound `range` and current slot `idx`. -/
  | deqScan (range idx : ℕ)
  /-- Operation has completed its effect and is ready to return `resp`. -/
  | returning (resp : HWQueueResp Val)
  deriving @[expose] DecidableEq

/-- Global configuration of the finite-array Herlihy–Wing queue (Fig. 3 + footnote
`main.tex:1613`). -/
@[ext]
structure HWExecState (P : Type u) (Val : Type v) where
  /-- Finite array of optional slots of fixed capacity `arr.length`. -/
  arr : List (Option Val)
  /-- Next unallocated slot index (`last ≤ arr.length`). -/
  last : ℕ
  /-- Per-process fine-grained execution phase. -/
  threads : P → HWPhase Val
  /-- External concurrent invocation/response history (`Obj = Unit`). -/
  history : History P (fun _ : Unit => HWQueueOp Val) (fun _ : Unit => HWQueueResp Val)

/-- Initial empty configuration of capacity `cap`. -/
@[expose]
def HWExecState.init (P : Type u) (Val : Type v) (cap : ℕ) : HWExecState P Val where
  arr := List.replicate cap none
  last := 0
  threads := fun _ => .idle
  history := []

/-- Fine-grained atomic transitions of Fig. 3 (`main.tex:1515-1539`). -/
inductive HWExecStep {P : Type u} {Val : Type v} [DecidableEq P] :
    HWExecState P Val → HWExecState P Val → Prop where
  /-- Process `p` invokes `enq(v)`. -/
  | invokeEnq (s : HWExecState P Val) (p : P) (v : Val) (hidle : s.threads p = .idle) :
      HWExecStep s
        { s with
          threads := Function.update s.threads p (.enqReserve v)
          history := s.history ++ [.inv p () (.enq v)] }
  /-- Process `p` invokes `deq()`. -/
  | invokeDeq (s : HWExecState P Val) (p : P) (hidle : s.threads p = .idle) :
      HWExecStep s
        { s with
          threads := Function.update s.threads p .deqOuter
          history := s.history ++ [.inv p () .deq] }
  /-- Atomic `<index = last; last = last + 1>` (bounded by array capacity per footnote
  `main.tex:1613`). -/
  | enqReserve (s : HWExecState P Val) (p : P) (v : Val)
      (hth : s.threads p = .enqReserve v) (hlt : s.last < s.arr.length) :
      HWExecStep s
        { s with
          last := s.last + 1
          threads := Function.update s.threads p (.enqWrite v s.last) }
  /-- Store `q[idx] = v` and prepare to return `enqAck`. -/
  | enqWrite (s : HWExecState P Val) (p : P) (v : Val) (idx : ℕ)
      (hth : s.threads p = .enqWrite v idx) (hlt : idx < s.arr.length) :
      HWExecStep s
        { s with
          arr := s.arr.set idx (some v)
          threads := Function.update s.threads p (.returning .enqAck) }
  /-- Start outer `deq` scan: `range = last; index = 0`. -/
  | deqStartScan (s : HWExecState P Val) (p : P) (hth : s.threads p = .deqOuter) :
      HWExecStep s
        { s with threads := Function.update s.threads p (.deqScan s.last 0) }
  /-- Atomic `swap(q[idx], null)` observes `null` (`idx < range`), advancing `idx := idx + 1`. -/
  | deqSwapNull (s : HWExecState P Val) (p : P) (range idx : ℕ)
      (hth : s.threads p = .deqScan range idx) (hir : idx < range)
      (hnull : (s.arr[idx]?).join = none) :
      HWExecStep s
        { s with threads := Function.update s.threads p (.deqScan range (idx + 1)) }
  /-- Atomic `swap(q[idx], null)` observes `some v` (`idx < range`), clearing `q[idx]` and
  preparing to return `deqRet v`. -/
  | deqSwapVal (s : HWExecState P Val) (p : P) (range idx : ℕ) (v : Val)
      (hth : s.threads p = .deqScan range idx) (hir : idx < range)
      (hlt : idx < s.arr.length) (hval : (s.arr[idx]?).join = some v) :
      HWExecStep s
        { s with
          arr := s.arr.set idx none
          threads := Function.update s.threads p (.returning (.deqRet v)) }
  /-- Inner loop finished (`range ≤ idx`), restarting outer `while (true)` loop. -/
  | deqRestart (s : HWExecState P Val) (p : P) (range idx : ℕ)
      (hth : s.threads p = .deqScan range idx) (hge : range ≤ idx) :
      HWExecStep s
        { s with threads := Function.update s.threads p .deqOuter }
  /-- Emit response event and return to `idle`. -/
  | respond (s : HWExecState P Val) (p : P) (resp : HWQueueResp Val)
      (hth : s.threads p = .returning resp) :
      HWExecStep s
        { s with
          threads := Function.update s.threads p .idle
          history := s.history ++ [.resp p () resp] }

/-- Reachable configurations of the finite-array Herlihy–Wing queue of capacity `cap`. -/
inductive HWExecReachable {P : Type u} {Val : Type v} [DecidableEq P] (cap : ℕ) :
    HWExecState P Val → Prop where
  /-- Initial state is reachable. -/
  | init : HWExecReachable cap (HWExecState.init P Val cap)
  /-- Closure under `HWExecStep`. -/
  | step {s s'} : HWExecReachable cap s → HWExecStep s s' → HWExecReachable cap s'

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p : Fin 3, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- **Non-fixed linearization point trace (`main.tex:1544-1550, 1654`)**: in `HWExecReachable 2`
over three processes (`Fin 3`, with `A = 1`, `B = 2`), `enq(1)` reserves slot 0 and `enq(2)`
reserves slot 1, `deq()` checks slot 0 (sees `null` and advances to 1), `enq(1)` writes `1` into
slot 0, `enq(2)` writes `2` into slot 1, and `deq()` swaps slot 1 returning `2` while leaving
`[some 1, none]`. The resulting concurrent history is provably linearizable to `hwQueueSeqSpec` via
the sequential history `[enq(2), enq(1), deq() → 2]`. -/
theorem hw_nonfixed_lp_trace_reachable_and_linearizable :
    ∃ s : HWExecState (Fin 3) ℕ,
      HWExecReachable 2 s ∧
      s.arr = [some 1, none] ∧
      IsLinearizable (fun _ : Unit => hwQueueSeqSpec (Fin 3) ℕ) s.history := by
  let H : History (Fin 3) (fun _ : Unit => HWQueueOp ℕ) (fun _ : Unit => HWQueueResp ℕ) :=
    [ .inv 0 () (.enq 1), .inv 1 () (.enq 2), .inv 2 () .deq,
      .resp 0 () .enqAck, .resp 1 () .enqAck, .resp 2 () (.deqRet 2) ]
  have hreach : ∃ s : HWExecState (Fin 3) ℕ,
      HWExecReachable 2 s ∧ s.arr = [some 1, none] ∧ s.history = H := by
    have h0 : HWExecReachable 2 (HWExecState.init (Fin 3) ℕ 2) := .init
    have h1 := HWExecReachable.step h0 (HWExecStep.invokeEnq _ 0 1 rfl)
    have h2 := HWExecReachable.step h1 (HWExecStep.enqReserve _ 0 1 rfl (by decide))
    have h3 := HWExecReachable.step h2 (HWExecStep.invokeEnq _ 1 2 rfl)
    have h4 := HWExecReachable.step h3 (HWExecStep.enqReserve _ 1 2 rfl (by decide))
    have h5 := HWExecReachable.step h4 (HWExecStep.invokeDeq _ 2 rfl)
    have h6 := HWExecReachable.step h5 (HWExecStep.deqStartScan _ 2 rfl)
    have h7 := HWExecReachable.step h6 (HWExecStep.deqSwapNull _ 2 2 0 rfl (by decide) rfl)
    have h8 := HWExecReachable.step h7 (HWExecStep.enqWrite _ 0 1 0 rfl (by decide))
    have h9 := HWExecReachable.step h8 (HWExecStep.respond _ 0 .enqAck rfl)
    have h10 := HWExecReachable.step h9 (HWExecStep.enqWrite _ 1 2 1 rfl (by decide))
    have h11 := HWExecReachable.step h10 (HWExecStep.respond _ 1 .enqAck rfl)
    have h12 := HWExecReachable.step h11 (HWExecStep.deqSwapVal _ 2 2 1 2 rfl (by decide)
      (by decide) rfl)
    have h13 := HWExecReachable.step h12 (HWExecStep.respond _ 2 (.deqRet 2) rfl)
    exact ⟨_, h13, rfl, rfl⟩
  obtain ⟨s, hs_reach, hs_arr, hs_hist⟩ := hreach
  refine ⟨s, hs_reach, hs_arr, ?_⟩
  rw [hs_hist]
  let S : History (Fin 3) (fun _ : Unit => HWQueueOp ℕ) (fun _ : Unit => HWQueueResp ℕ) :=
    [ .inv 1 () (.enq 2), .resp 1 () .enqAck,
      .inv 0 () (.enq 1), .resp 0 () .enqAck,
      .inv 2 () .deq, .resp 2 () (.deqRet 2) ]
  have hwfH : History.WellFormed H :=
    fin3_forall
      (by simp [H, History.procSubhistory_cons, History.IsSequential])
      (by simp [H, History.procSubhistory_cons, History.IsSequential])
      (by simp [H, History.procSubhistory_cons, History.IsSequential])
  have heq : History.Equivalent (History.complete H) S := by
    refine fin3_forall ?_ ?_ ?_ <;>
      simp [H, S, History.procSubhistory_cons, History.complete]
  have hprec : ∀ e₀ e₁ : OpId (Fin 3),
      History.IsCompletedOp H e₀ → History.IsCompletedOp H e₁ →
      History.prec H e₀ e₁ → History.prec S e₀ e₁ := by
    rintro ⟨p₀, i₀⟩ ⟨p₁, i₁⟩ hc₀ hc₁ ⟨r₀, k₁, hr₀, hk₁, hlt⟩
    have hidx_zero : ∀ (p : Fin 3) (i : ℕ), History.IsCompletedOp H ⟨p, i⟩ → i = 0 := by
      rintro ⟨p, hp⟩ i hc
      have hlen := (History.isCompletedOp_iff_lt_length H ⟨⟨p, hp⟩, i⟩).mp hc
      rcases p with _ | _ | _ | k
      · simp [H, History.procSubhistory_cons] at hlen; omega
      · simp [H, History.procSubhistory_cons] at hlen; omega
      · simp [H, History.procSubhistory_cons] at hlen; omega
      · omega
    have hi₀ : i₀ = 0 := hidx_zero p₀ i₀ hc₀
    have hi₁ : i₁ = 0 := hidx_zero p₁ i₁ hc₁
    subst hi₀ hi₁
    have hr₀_ge : 3 ≤ r₀ := by
      rcases p₀ with ⟨_ | _ | _ | k, hp⟩
      · simp [H, History.respPos, History.nthProcPos, List.nthFilterPos] at hr₀; omega
      · simp [H, History.respPos, History.nthProcPos, List.nthFilterPos] at hr₀; omega
      · simp [H, History.respPos, History.nthProcPos, List.nthFilterPos] at hr₀; omega
      · omega
    have hk₁_le : k₁ ≤ 2 := by
      rcases p₁ with ⟨_ | _ | _ | k, hp⟩
      · simp [H, History.invPos, History.nthProcPos, List.nthFilterPos] at hk₁; omega
      · simp [H, History.invPos, History.nthProcPos, List.nthFilterPos] at hk₁; omega
      · simp [H, History.invPos, History.nthProcPos, List.nthFilterPos] at hk₁; omega
      · omega
    omega
  refine ⟨H, ⟨[], fun _ hm => False.elim (List.not_mem_nil hm), (List.append_nil H).symm, hwfH⟩,
    S, by simp [S, History.IsSequential], ?_, heq, hprec⟩
  rintro ⟨⟩
  have hobj : History.objSubhistory S () = S := by
    rw [History.objSubhistory_eq_self_of_forall_obj]
    intro _ _
    rfl
  rw [hobj]
  exact ⟨rfl, rfl, rfl, rfl, trivial⟩

/-! ### VDM concrete state `Σ₁`, invariant `inv-Σ₁`, and `noChange` (`main.tex:1615-1649`) -/

/-- Totalized slot read `q(i)` returning `Option Val` (`none` when empty or out of bounds). -/
@[expose]
def slot {Val : Type u} (q : List (Option Val)) (i : ℕ) : Option Val :=
  (q[i]?).join

/-- Concrete VDM state `Σ₁` together with local dequeue completion `flag` (`main.tex:1615-1641`). -/
@[ext]
structure HWState₁ (Val : Type u) where
  /-- Array representation of the queue (`none` denotes `null`). -/
  q : List (Option Val)
  /-- Process-local slot index. -/
  index : ℕ
  /-- Fixed array length `n`. -/
  n : ℕ
  /-- Shared index of the next slot to allocate (`last`). -/
  last : ℕ
  /-- Process-local flag recording whether the operation has linearized. -/
  flag : Bool
  deriving @[expose] DecidableEq

/-- Invariant `inv-Σ₁` (`main.tex:1622-1625`): `0 ≤ index ≤ n ∧ 0 ≤ last ≤ n` with
`q.length = n`. -/
@[expose]
def invHWState₁ {Val : Type u} (s : HWState₁ Val) : Prop :=
  s.index ≤ s.n ∧ s.last ≤ s.n ∧ s.q.length = s.n

/-- Predicate `noChange(s, s')` (`main.tex:1645-1649`): neither `last` nor any queue entry in
`0 .. s.n` changed. -/
@[expose]
def noChange {Val : Type u} (s s' : HWState₁ Val) : Prop :=
  s.last = s'.last ∧ ∀ i ≤ s.n, slot s.q i = slot s'.q i

/-- `noChange` is reflexive. -/
theorem noChange_refl {Val : Type u} (s : HWState₁ Val) : noChange s s :=
  ⟨rfl, fun _ _ => rfl⟩

/-- `noChange` is transitive when array length `n` is preserved. -/
theorem noChange_trans {Val : Type u} {s₀ s₁ s₂ : HWState₁ Val}
    (hn : s₁.n = s₀.n) (h₀₁ : noChange s₀ s₁) (h₁₂ : noChange s₁ s₂) :
    noChange s₀ s₂ :=
  ⟨h₀₁.1.trans h₁₂.1, fun i hi => (h₀₁.2 i hi).trans (h₁₂.2 i (hn ▸ hi))⟩

/-! ### Literal `deq₁`, counterexamples, and transitive repair (`main.tex:1629-1652`) -/

/-- Literal rely condition of `deq₁` (`main.tex:1634`) for non-`nil` `index`:
`flag = false → q'(index) = q(index)`. -/
@[expose]
def relyDeq₁Literal {Val : Type u} (s s' : HWState₁ Val) : Prop :=
  s.flag = false → slot s'.q s.index = slot s.q s.index

/-- Literal five-clause guarantee condition of `deq₁` (`main.tex:1635-1639`). -/
@[expose]
def guarDeq₁Literal {Val : Type u} (s s' : HWState₁ Val) : Prop :=
  (s.flag = true → s'.flag = true ∧ noChange s s') ∧
  (noChange s s' ∧ s.flag = false → s'.flag = false) ∧
  (∀ i, s.index ≤ i → i < s'.index → slot s.q i = none) ∧
  (slot s.q s'.index ≠ slot s'.q s'.index → slot s'.q s'.index = none ∧ s'.flag = true) ∧
  (∀ j ≤ s.n, j ≠ s'.index → slot s.q j = slot s'.q j)

/-- Literal `guarDeq₁Literal` is reflexive. -/
theorem guarDeq₁Literal_refl {Val : Type u} (s : HWState₁ Val) : guarDeq₁Literal s s :=
  ⟨fun hf => ⟨hf, noChange_refl s⟩,
   fun ⟨_, hf⟩ => hf,
   fun _ hle hlt => absurd hle (Nat.not_le_of_lt hlt),
   fun hne => absurd rfl hne,
   fun _ _ _ => rfl⟩

/-- **Invalid skip rejected (`main.tex:1554, 1651`)**: from concrete queue `[A, B]` with
`index = 0`, transitioning to `[A, null]` violates `guarDeq₁Literal` for every `index'` and
`flag'`. -/
theorem guarDeq₁Literal_rejects_index0_skip {Val : Type u} (A B : Val)
    (index' : ℕ) (f f' : Bool) :
    ¬ guarDeq₁Literal
        ⟨[some A, some B], 0, 2, 2, f⟩
        ⟨[some A, none], index', 2, 2, f'⟩ := by
  rintro ⟨_, _, h3, _, h5⟩
  by_cases hi : index' = 0
  · subst hi
    have h1 := h5 1 (by dsimp only; omega) (by dsimp only; omega)
    simp only [slot, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.join_some] at h1
    cases h1
  · have h0 := h3 0 (Nat.zero_le 0) (Nat.pos_of_ne_zero hi)
    simp only [slot, List.getElem?_cons_zero, Option.join_some] at h0
    cases h0

/-- **Valid non-FIFO dequeue allowed (`main.tex:1554, 1651`)**: from concrete queue `[A, B]` with
`index = 1` and `flag = false`, transitioning to `[A, null]` with `index' = 1` and `flag' = true`
satisfies `guarDeq₁Literal`. -/
theorem guarDeq₁Literal_allows_index1_deq {Val : Type u} (A B : Val) :
    guarDeq₁Literal
      ⟨[some A, some B], 1, 2, 2, false⟩
      ⟨[some A, none], 1, 2, 2, true⟩ := by
  refine ⟨fun hf => absurd hf Bool.noConfusion, ?_,
    fun _ hle hlt => by dsimp only at hle hlt; omega, ?_, ?_⟩
  · rintro ⟨⟨_, hq⟩, _⟩
    have h1 := hq 1 (by dsimp only; omega)
    simp only [slot, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.join_some] at h1
    cases h1
  · intro _
    exact ⟨rfl, rfl⟩
  · intro j hj hne
    dsimp only at hj hne
    have : j = 0 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> rfl

/-- **Formalization note (`main.tex:1635-1639`, Case-1 counterexample 1)**: literal
`guarDeq₁Literal` is not transitive because Clause 1 (`flag = true → flag' = true ∧ noChange`)
does not constrain `index' = index`; dequeuing slot 0 and then advancing `index` to 1 produces a
composite transition violating Clauses 3 and 5. -/
theorem guarDeq₁Literal_not_transitive {Val : Type u} (A B : Val) :
    ∃ s₀ s₁ s₂ : HWState₁ Val,
      invHWState₁ s₀ ∧ invHWState₁ s₁ ∧ invHWState₁ s₂ ∧
      guarDeq₁Literal s₀ s₁ ∧ guarDeq₁Literal s₁ s₂ ∧ ¬ guarDeq₁Literal s₀ s₂ := by
  let s₀ : HWState₁ Val := ⟨[some A, some B], 0, 2, 2, false⟩
  let s₁ : HWState₁ Val := ⟨[none, some B], 0, 2, 2, true⟩
  let s₂ : HWState₁ Val := ⟨[none, some B], 1, 2, 2, true⟩
  refine ⟨s₀, s₁, s₂, ⟨Nat.zero_le _, le_rfl, rfl⟩, ⟨Nat.zero_le _, le_rfl, rfl⟩,
    ⟨by dsimp only [s₂]; omega, le_rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨fun h => absurd h Bool.noConfusion, ?_,
      fun _ hle hlt => by dsimp only [s₀, s₁] at hle hlt; omega,
      fun _ => ⟨rfl, rfl⟩, ?_⟩
    · rintro ⟨⟨_, hq⟩, _⟩
      have h0 := hq 0 (Nat.zero_le _)
      simp only [s₀, s₁, slot, List.getElem?_cons_zero, Option.join_some] at h0
      cases h0
    · intro j hj hne
      dsimp only [s₀, s₁] at hj hne
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> rfl
  · refine ⟨fun _ => ⟨rfl, noChange_refl _⟩, fun ⟨_, h⟩ => h, ?_, fun hne => absurd rfl hne,
      fun _ _ _ => rfl⟩
    intro i hle hlt
    dsimp only [s₁, s₂] at hle hlt
    have hi : i = 0 := by omega
    subst hi
    rfl
  · rintro ⟨_, _, h3, _, _⟩
    have h0 := h3 0 (Nat.zero_le 0) (by dsimp only [s₂]; omega)
    simp only [s₀, slot, List.getElem?_cons_zero, Option.join_some] at h0
    cases h0

/-- **Formalization note (`main.tex:1635-1639`, Case-1 counterexample 2)**: without constraining
`last' = last` when `flag = false`, changing `last` from `0` to `1` and back to `0` while flipping
`flag` to `true` breaks transitivity of Clause 2 even when `index` stays fixed. -/
theorem guarDeq₁Literal_last_not_transitive (Val : Type u) :
    ∃ s₀ s₁ s₂ : HWState₁ Val,
      invHWState₁ s₀ ∧ invHWState₁ s₁ ∧ invHWState₁ s₂ ∧
      s₀.index = s₁.index ∧ s₁.index = s₂.index ∧
      guarDeq₁Literal s₀ s₁ ∧ guarDeq₁Literal s₁ s₂ ∧ ¬ guarDeq₁Literal s₀ s₂ := by
  let s₀ : HWState₁ Val := ⟨[none], 0, 1, 0, false⟩
  let s₁ : HWState₁ Val := ⟨[none], 0, 1, 1, false⟩
  let s₂ : HWState₁ Val := ⟨[none], 0, 1, 0, true⟩
  refine ⟨s₀, s₁, s₂, ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩, ⟨Nat.zero_le _, le_rfl, rfl⟩,
    ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨fun h => absurd h Bool.noConfusion, fun ⟨_, hf⟩ => hf,
      fun _ hle hlt => by dsimp only [s₀, s₁] at hle hlt; omega,
      fun hne => absurd rfl hne, fun _ _ _ => rfl⟩
  · refine ⟨fun h => absurd h Bool.noConfusion, fun ⟨⟨hl, _⟩, _⟩ => by simp [s₁, s₂] at hl,
      fun _ hle hlt => by dsimp only [s₁, s₂] at hle hlt; omega,
      fun hne => absurd rfl hne, fun _ _ _ => rfl⟩
  · rintro ⟨_, h2, _, _, _⟩
    have hf := h2 ⟨noChange_refl _, rfl⟩
    exact Bool.noConfusion hf

/-- **Formalization note (`main.tex:1634`, Case-1 counterexample 3)**: a valid concurrent `enq`
write at `deq`'s current `index` violates literal `relyDeq₁Literal`. -/
theorem enq_write_violates_relyDeq₁Literal {Val : Type u} (v : Val) :
    ∃ s s' : HWState₁ Val,
      invHWState₁ s ∧ invHWState₁ s' ∧
      slot s.q s.index = none ∧ slot s'.q s.index = some v ∧
      ¬ relyDeq₁Literal s s' := by
  let s : HWState₁ Val := ⟨[none], 0, 1, 1, false⟩
  let s' : HWState₁ Val := ⟨[some v], 0, 1, 1, false⟩
  refine ⟨s, s', ⟨Nat.zero_le _, le_rfl, rfl⟩, ⟨Nat.zero_le _, le_rfl, rfl⟩, rfl, rfl, ?_⟩
  intro hr
  have h := hr rfl
  simp only [s, s', slot, List.getElem?_cons_zero, Option.join_some] at h
  cases h

/-- **Sharp repaired guarantee `guarDeq₁Repaired`** for `deq₁` (`main.tex:1635-1639`): strengthens
`guarDeq₁Literal` with the three invariants preserved by `HWcode.deq` — constant array capacity
`n' = n`, constant `last' = last`, and `flag = true → index' = index`. -/
@[expose]
def guarDeq₁Repaired {Val : Type u} (s s' : HWState₁ Val) : Prop :=
  guarDeq₁Literal s s' ∧
  s'.n = s.n ∧
  s'.last = s.last ∧
  (s.flag = true → s'.index = s.index)

/-- `guarDeq₁Repaired` strictly refines `guarDeq₁Literal`. -/
theorem guarDeq₁Repaired_imp_literal {Val : Type u} {s s' : HWState₁ Val}
    (h : guarDeq₁Repaired s s') : guarDeq₁Literal s s' :=
  h.1

/-- `guarDeq₁Repaired` is reflexive. -/
theorem guarDeq₁Repaired_refl {Val : Type u} (s : HWState₁ Val) : guarDeq₁Repaired s s :=
  ⟨guarDeq₁Literal_refl s, rfl, rfl, fun _ => rfl⟩

/-- `guarDeq₁Repaired` is transitive on valid `Σ₁` states (`s₂.index ≤ s₂.n`, `main.tex:1329,
1624, 1635-1639`). -/
theorem guarDeq₁Repaired_trans {Val : Type u} {s₀ s₁ s₂ : HWState₁ Val}
    (hidx₂ : s₂.index ≤ s₂.n)
    (h₀₁ : guarDeq₁Repaired s₀ s₁) (h₁₂ : guarDeq₁Repaired s₁ s₂) :
    guarDeq₁Repaired s₀ s₂ := by
  obtain ⟨⟨c1₀, c2₀, c3₀, c4₀, c5₀⟩, hn₀, hl₀, hi₀⟩ := h₀₁
  obtain ⟨⟨c1₁, c2₁, c3₁, c4₁, c5₁⟩, hn₁, hl₁, hi₁⟩ := h₁₂
  have hidx₂_n₀ : s₂.index ≤ s₀.n := by omega
  have hq_of_false : s₁.flag = false → ∀ j ≤ s₀.n, slot s₀.q j = slot s₁.q j := by
    intro hf₁ j hj
    by_cases hji : j = s₁.index
    · subst hji
      by_contra hne
      have hf1t := (c4₀ hne).2
      rw [hf₁] at hf1t
      exact Bool.noConfusion hf1t
    · exact c5₀ j hj hji
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hn₁.trans hn₀, hl₁.trans hl₀, ?_⟩
  · intro hf₀
    obtain ⟨hf₁, hnc₀⟩ := c1₀ hf₀
    obtain ⟨hf₂, hnc₁⟩ := c1₁ hf₁
    exact ⟨hf₂, noChange_trans hn₀ hnc₀ hnc₁⟩
  · rintro ⟨hnc₀₂, hf₀⟩
    cases hf₁ : s₁.flag with
    | false =>
      have hq₀₁ := hq_of_false hf₁
      have hnc₁₂ : noChange s₁ s₂ :=
        ⟨hl₁.symm, fun j hj => (hq₀₁ j (hn₀ ▸ hj)).symm.trans (hnc₀₂.2 j (hn₀ ▸ hj))⟩
      exact c2₁ ⟨hnc₁₂, hf₁⟩
    | true =>
      obtain ⟨_, hnc₁₂⟩ := c1₁ hf₁
      have hnc₀₁ : noChange s₀ s₁ :=
        ⟨hl₀.symm, fun j hj => (hnc₀₂.2 j hj).trans (hnc₁₂.2 j (hn₀.symm ▸ hj)).symm⟩
      have hf1f := c2₀ ⟨hnc₀₁, hf₀⟩
      rw [hf₁] at hf1f
      exact Bool.noConfusion hf1f
  · intro i hle hlt
    cases hf₁ : s₁.flag with
    | true =>
      have hi12 : s₂.index = s₁.index := hi₁ hf₁
      exact c3₀ i hle (hi12 ▸ hlt)
    | false =>
      by_cases hi1 : i < s₁.index
      · exact c3₀ i hle hi1
      · have hq₀₁ := hq_of_false hf₁ i (by omega)
        exact hq₀₁.trans (c3₁ i (by omega) hlt)
  · intro hne
    cases hf₁ : s₁.flag with
    | true =>
      have hi12 : s₂.index = s₁.index := hi₁ hf₁
      obtain ⟨hf₂, hnc₁₂⟩ := c1₁ hf₁
      have hq12 : slot s₁.q s₂.index = slot s₂.q s₂.index := hnc₁₂.2 s₂.index (by omega)
      rw [hi12] at hne hq12 ⊢
      have hne01 : slot s₀.q s₁.index ≠ slot s₁.q s₁.index := by rwa [hq12]
      exact ⟨hq12.symm.trans (c4₀ hne01).1, hf₂⟩
    | false =>
      have hq01 := hq_of_false hf₁ s₂.index hidx₂_n₀
      exact c4₁ (hq01 ▸ hne)
  · intro j hj hne
    cases hf₁ : s₁.flag with
    | true =>
      have hi12 : s₂.index = s₁.index := hi₁ hf₁
      obtain ⟨_, hnc₁₂⟩ := c1₁ hf₁
      exact (c5₀ j hj (hi12 ▸ hne)).trans (hnc₁₂.2 j (hn₀.symm ▸ hj))
    | false =>
      exact (hq_of_false hf₁ j hj).trans (c5₁ j (hn₀.symm ▸ hj) hne)
  · intro hf₀
    exact (hi₁ (c1₀ hf₀).1).trans (hi₀ hf₀)

/-- Project a concrete `HWExecState` to the `HWState₁` view of a scanning/returning `deq` process
with index `idx` and completion flag `flag`. -/
@[expose]
def hwExecToDeqState {P : Type u} {Val : Type v} (s : HWExecState P Val)
    (idx : ℕ) (flag : Bool) : HWState₁ Val where
  q := s.arr
  index := idx
  n := s.arr.length
  last := s.last
  flag := flag

/-- **Concrete `HWcode.deq` steps satisfy `guarDeq₁Repaired` (`main.tex:1522-1533, 1629-1651`)**:
each atomic `deq` transition — scanning a `null` slot (`idx → idx + 1`), swapping out a non-null
element (`q[idx] := null, flag := true`), restarting the outer loop (`idx → 0`), or returning
(`flag = true` stuttering) — satisfies `guarDeq₁Repaired`. -/
theorem hwDeqSteps_satisfy_guarDeq₁Repaired {Val : Type u}
    (arr : List (Option Val)) (last idx : ℕ) :
    -- Case 1: `swap(q[idx], null)` sees `null`, advances `idx → idx + 1`.
    ((slot arr idx = none) →
      guarDeq₁Repaired ⟨arr, idx, arr.length, last, false⟩
        ⟨arr, idx + 1, arr.length, last, false⟩) ∧
    -- Case 2: `swap(q[idx], null)` sees `some v`, sets `q[idx] := none` and `flag := true`.
    (∀ (v : Val), idx < arr.length → slot arr idx = some v →
      guarDeq₁Repaired ⟨arr, idx, arr.length, last, false⟩
        ⟨arr.set idx none, idx, arr.length, last, true⟩) ∧
    -- Case 3: inner loop restarts outer scan (`idx → 0`) while `flag = false`.
    guarDeq₁Repaired ⟨arr, idx, arr.length, last, false⟩
      ⟨arr, 0, arr.length, last, false⟩ ∧
    -- Case 4: post-linearization stuttering / return step (`flag = true`).
    guarDeq₁Repaired ⟨arr, idx, arr.length, last, true⟩
      ⟨arr, idx, arr.length, last, true⟩ := by
  refine ⟨?_, ?_, ?_, guarDeq₁Repaired_refl _⟩
  · intro hnull
    refine ⟨⟨fun h => absurd h Bool.noConfusion, fun _ => rfl, ?_,
      fun hne => absurd rfl hne, fun _ _ _ => rfl⟩, rfl, rfl, fun h => absurd h Bool.noConfusion⟩
    intro i hle hlt
    dsimp only at hle hlt
    have hi : i = idx := by omega
    subst hi
    exact hnull
  · intro v hlt hval
    have hset_self : slot (arr.set idx none) idx = none := by
      simp only [slot, List.getElem?_set_self hlt, Option.join_some]
    have hset_ne : ∀ j, j ≠ idx → slot arr j = slot (arr.set idx none) j := fun j hne => by
      simp only [slot, List.getElem?_set_ne (Ne.symm hne)]
    refine ⟨⟨fun h => absurd h Bool.noConfusion, ?_,
      fun _ hle hlt' => by dsimp only at hle hlt'; omega,
      fun _ => ⟨hset_self, rfl⟩, fun j _ hne => hset_ne j hne⟩,
      rfl, rfl, fun h => absurd h Bool.noConfusion⟩
    rintro ⟨⟨_, hq⟩, _⟩
    have hidx := hq idx (Nat.le_of_lt hlt)
    rw [hval, hset_self] at hidx
    cases hidx
  · refine ⟨⟨fun h => absurd h Bool.noConfusion, fun _ => rfl,
      fun _ _ hlt => by dsimp only at hlt; omega,
      fun hne => absurd rfl hne, fun _ _ _ => rfl⟩, rfl, rfl, fun h => absurd h Bool.noConfusion⟩

/-- Environment rely relation for `deq₁` preserving local state `(flag, index, n)` while allowing
arbitrary concurrent updates to shared `(q, last)`. -/
@[expose]
def relyDeq₁Repaired {Val : Type u} (s s' : HWState₁ Val) : Prop :=
  s'.flag = s.flag ∧ s'.index = s.index ∧ s'.n = s.n

/-- Repaired rely/guarantee specification `deq₁SpecRepaired`. -/
@[expose]
def deq₁SpecRepaired (Val : Type u) : RGSpec (HWState₁ Val) where
  pre := invHWState₁
  rely := relyDeq₁Repaired
  guar := guarDeq₁Repaired
  post := fun _ _ => True

private theorem deq₁Repaired_no_change_when_true {Val : Type u} :
    ∀ (s : HWState₁ Val) (steps : List (StepKind × HWState₁ Val)),
      s.flag = true →
      (∀ t ∈ RGTrace.transitionsGo s steps,
        match t.2.1 with
        | .prog => guarDeq₁Repaired t.1 t.2.2
        | .env => relyDeq₁Repaired t.1 t.2.2) →
      ∀ t ∈ RGTrace.transitionsGo s steps,
        t.1.flag = true ∧ t.2.2.flag = true ∧ (t.2.1 = .prog → noChange t.1 t.2.2)
  | _, [], _, _, _, ht => False.elim (List.not_mem_nil ht)
  | s, (k, s') :: rest, htrue, hsat, t, ht => by
    have hfirst := hsat (s, k, s') List.mem_cons_self
    have ⟨hf', hnc⟩ : s'.flag = true ∧ (k = .prog → noChange s s') := by
      cases k with
      | prog =>
        obtain ⟨hf', hnc⟩ := hfirst.1.1 htrue
        exact ⟨hf', fun _ => hnc⟩
      | env =>
        exact ⟨hfirst.1.trans htrue, fun h => absurd h StepKind.noConfusion⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨htrue, hf', hnc⟩
    · exact deq₁Repaired_no_change_when_true s' rest hf'
        (fun u hu => hsat u (List.mem_cons_of_mem _ hu)) t ht'

private theorem deq₁Repaired_atMostOne_go {Val : Type u} :
    ∀ (s : HWState₁ Val) (steps : List (StepKind × HWState₁ Val)),
      (∀ t ∈ RGTrace.transitionsGo s steps,
        match t.2.1 with
        | .prog => guarDeq₁Repaired t.1 t.2.2
        | .env => relyDeq₁Repaired t.1 t.2.2) →
      ∀ i j : ℕ, (hi : i < (RGTrace.transitionsGo s steps).length) →
        (hj : j < (RGTrace.transitionsGo s steps).length) →
        let ti := (RGTrace.transitionsGo s steps)[i]'hi
        let tj := (RGTrace.transitionsGo s steps)[j]'hj
        ti.2.1 = .prog → ¬ noChange ti.1 ti.2.2 →
        tj.2.1 = .prog → ¬ noChange tj.1 tj.2.2 →
        i = j
  | _, [], _, _, _, hi, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | s, (k, s') :: rest, hsat, i, j, hi, hj, hki, hni, hkj, hnj => by
    have hsat_rest : ∀ t ∈ RGTrace.transitionsGo s' rest,
        match t.2.1 with
        | .prog => guarDeq₁Repaired t.1 t.2.2
        | .env => relyDeq₁Repaired t.1 t.2.2 :=
      fun t ht => hsat t (List.mem_cons_of_mem _ ht)
    have hflip_of_chg : ∀ {a b : HWState₁ Val}, guarDeq₁Repaired a b → ¬ noChange a b →
        b.flag = true := by
      intro a b hg hnc
      by_cases hslot : slot a.q b.index = slot b.q b.index
      · exfalso
        apply hnc
        refine ⟨hg.2.2.1.symm, fun idx hidx => ?_⟩
        by_cases hbi : idx = b.index
        · exact hbi ▸ hslot
        · exact hg.1.2.2.2.2 idx hidx hbi
      · exact (hg.1.2.2.2.1 hslot).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hfirst := hsat (s, k, s') List.mem_cons_self
        have hk : k = .prog := hki
        subst hk
        have hf' : s'.flag = true := hflip_of_chg hfirst hni
        have hmem : (RGTrace.transitionsGo s' rest)[j']'(Nat.lt_of_succ_lt_succ hj) ∈
            RGTrace.transitionsGo s' rest := List.getElem_mem _
        exact absurd ((deq₁Repaired_no_change_when_true s' rest hf' hsat_rest _ hmem).2.2 hkj) hnj
    | succ i' =>
      cases j with
      | zero =>
        have hfirst := hsat (s, k, s') List.mem_cons_self
        have hk : k = .prog := hkj
        subst hk
        have hf' : s'.flag = true := hflip_of_chg hfirst hnj
        have hmem : (RGTrace.transitionsGo s' rest)[i']'(Nat.lt_of_succ_lt_succ hi) ∈
            RGTrace.transitionsGo s' rest := List.getElem_mem _
        exact absurd ((deq₁Repaired_no_change_when_true s' rest hf' hsat_rest _ hmem).2.2 hki) hni
      | succ j' =>
        exact congrArg Nat.succ (deq₁Repaired_atMostOne_go s' rest hsat_rest i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hki hni hkj hnj)

/-- **At-most-one dequeue for `deq₁SpecRepaired` (`main.tex:1635-1651`)**: across arbitrary
interleaved environment steps preserving local `(flag, index, n)`, at most one program step of
`deq₁` modifies the shared queue state. -/
theorem deq₁Repaired_atMostOne_dequeue {Val : Type u} {tr : RGTrace (HWState₁ Val)}
    (hsat : tr.Satisfies (deq₁SpecRepaired Val)) :
    ∀ i j : ℕ, (hi : i < tr.transitions.length) → (hj : j < tr.transitions.length) →
      (tr.transitions[i]'hi).2.1 = .prog →
      ¬ noChange (tr.transitions[i]'hi).1 (tr.transitions[i]'hi).2.2 →
      (tr.transitions[j]'hj).2.1 = .prog →
      ¬ noChange (tr.transitions[j]'hj).1 (tr.transitions[j]'hj).2.2 →
      i = j :=
  deq₁Repaired_atMostOne_go tr.init tr.steps hsat

/-! ### Helper `first` and retrieve function `retr-deq` (`main.tex:1653-1678`) -/

/-- Structurally recursive worker for `firstSlot`: inspects `d` slots starting at `x`. -/
@[expose]
def firstSlotGo {Val : Type u} (q : List (Option Val)) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | d + 1 =>
    match slot q x with
    | none => firstSlotGo q (x + 1) d
    | some _ => x

/-- The helper `first(q, x, n)` (`main.tex:1665-1675`, passing `n` explicitly in the recursive
call): returns the least index `i ∈ [x, n)` with `slot q i ≠ none`, or `n` if all slots in
`[x, n)` are `none` (or `x ≥ n`). -/
@[expose]
def firstSlot {Val : Type u} (q : List (Option Val)) (x n : ℕ) : ℕ :=
  if x ≤ n then firstSlotGo q x (n - x) else n

private theorem firstSlotGo_spec {Val : Type u} (q : List (Option Val)) :
    ∀ (d x : ℕ),
      x ≤ firstSlotGo q x d ∧
      firstSlotGo q x d ≤ x + d ∧
      (∀ i, x ≤ i → i < firstSlotGo q x d → slot q i = none) ∧
      (firstSlotGo q x d < x + d → slot q (firstSlotGo q x d) ≠ none)
  | 0, x => by
    dsimp only [firstSlotGo]
    exact ⟨le_rfl, le_rfl, fun _ h1 h2 => by omega, fun hlt => by omega⟩
  | d + 1, x => by
    dsimp only [firstSlotGo]
    cases hs : slot q x with
    | some v =>
      dsimp only
      exact ⟨le_rfl, by omega, fun _ h1 h2 => by omega,
        fun _ h => by rw [hs] at h; cases h⟩
    | none =>
      dsimp only
      obtain ⟨h1, h2, h3, h4⟩ := firstSlotGo_spec q d (x + 1)
      refine ⟨by omega, by omega, fun i hxi hif => ?_, fun hlt => h4 (by omega)⟩
      by_cases hix : i = x
      · subst hix; exact hs
      · exact h3 i (by omega) hif

/-- Specification of `firstSlot q x n` (`main.tex:1662-1675`): for `x ≤ n`, `firstSlot` returns
the least index `k ∈ [x, n]` such that all slots in `[x, k)` are `none`, and if `k < n` then
`slot q k ≠ none`. -/
theorem firstSlot_spec {Val : Type u} (q : List (Option Val)) (x n : ℕ) (hxn : x ≤ n) :
    x ≤ firstSlot q x n ∧
    firstSlot q x n ≤ n ∧
    (∀ i, x ≤ i → i < firstSlot q x n → slot q i = none) ∧
    (firstSlot q x n < n → slot q (firstSlot q x n) ≠ none) := by
  simp only [firstSlot, hxn, ↓reduceIte]
  obtain ⟨h1, h2, h3, h4⟩ := firstSlotGo_spec q (n - x) x
  exact ⟨h1, by omega, h3, fun hlt => h4 (by omega)⟩

/-- Extract all slot entries of `q` at indices `lo, lo + 1, ..., hi - 1` (preserving `none`). -/
@[expose]
def sliceSlotsRaw {Val : Type u} (q : List (Option Val)) (lo hi : ℕ) : List (Option Val) :=
  (List.range' lo (hi - lo)).map (slot q)

/-- Extract all non-null values of `q` at indices `lo, lo + 1, ..., hi - 1` (`List Val`). -/
@[expose]
def sliceSlots {Val : Type u} (q : List (Option Val)) (lo hi : ℕ) : List Val :=
  (sliceSlotsRaw q lo hi).filterMap id

/-- Slot-retaining (unfiltered) reading of `retr-deq` (`main.tex:1659, 1677`), keeping `none` at
the head position (producing `[none, some A, some C]` in the `main.tex:1677` example). -/
@[expose]
def retrDeqRaw {Val : Type u} (s : HWState₁ Val) : List (Option Val) :=
  slot s.q s.index ::
    sliceSlotsRaw s.q (firstSlot s.q 0 s.n) s.index ++
    sliceSlotsRaw s.q (s.index + 1) s.n

/-- Value-level (`none`-filtering) retrieve function `retr-deq : Σ₁ → Σ₀` (`main.tex:1657-1660`):
places the non-null element at `s.index` (if present) first, followed by non-null elements in
`first(q, 0, n) .. index - 1`, followed by non-null elements in `index + 1 .. n - 1`. -/
@[expose]
def retrDeq {Val : Type u} (s : HWState₁ Val) : List Val :=
  (slot s.q s.index).toList ++
    sliceSlots s.q (firstSlot s.q 0 s.n) s.index ++
    sliceSlots s.q (s.index + 1) s.n

/-- **Formalization note (`main.tex:1677`, Case-1 counterexample)**: if `retr-deq` retains `null`
entries (yielding `[B, A, C]` before and `[-, A, C]` after), the post-state list has length 3 and
does not literally equal `tl [B, A, C] = [A, C]` (length 2). -/
theorem retrDeqRaw_not_tail_example {Val : Type u} (A B C : Val) :
    let s : HWState₁ Val := ⟨[some A, some B, some C], 1, 3, 3, false⟩
    let s' : HWState₁ Val := ⟨[some A, none, some C], 1, 3, 3, true⟩
    retrDeqRaw s = [some B, some A, some C] ∧
    retrDeqRaw s' = [none, some A, some C] ∧
    retrDeqRaw s' ≠ (retrDeqRaw s).tail := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hs : retrDeqRaw ⟨[some A, some B, some C], 1, 3, 3, false⟩ = [some B, some A, some C] := rfl
  have hs' : retrDeqRaw ⟨[some A, none, some C], 1, 3, 3, true⟩ = [none, some A, some C] := rfl
  rw [hs, hs'] at h
  cases h

/-- Concrete `[A, B]` example with `index = 0` (`main.tex:1653`): `retrDeq` yields `[A, B]`. -/
theorem retrDeq_example_AB_index0 {Val : Type u} (A B : Val) :
    retrDeq ⟨[some A, some B], 0, 2, 2, false⟩ = [A, B] := rfl

/-- Concrete `[A, B]` example with `index = 1` (`main.tex:1653`): `retrDeq` yields `[B, A]`. -/
theorem retrDeq_example_AB_index1 {Val : Type u} (A B : Val) :
    retrDeq ⟨[some A, some B], 1, 2, 2, false⟩ = [B, A] := rfl

/-- Concrete `[A, B, C] → [A, -, C]` example with `index = 1` (`main.tex:1677`): `retrDeq` yields
`[B, A, C]` before and `[A, C] = tl [B, A, C]` after, satisfying `deq₀Post`. -/
theorem retrDeq_example_ABC_index1 {Val : Type u} (A B C : Val) :
    let s : HWState₁ Val := ⟨[some A, some B, some C], 1, 3, 3, false⟩
    let s' : HWState₁ Val := ⟨[some A, none, some C], 1, 3, 3, true⟩
    retrDeq s = [B, A, C] ∧
    retrDeq s' = [A, C] ∧
    deq₀Post ⟨retrDeq s⟩ ⟨retrDeq s'⟩ B :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩⟩

private theorem sliceSlots_eq_of_eq_on {Val : Type u} {q₁ q₂ : List (Option Val)} {lo hi : ℕ}
    (heq : ∀ i, lo ≤ i → i < hi → slot q₁ i = slot q₂ i) :
    sliceSlots q₁ lo hi = sliceSlots q₂ lo hi := by
  simp only [sliceSlots, sliceSlotsRaw]
  congr 1
  apply List.map_congr_left
  intro i hi_mem
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi_mem
  exact heq (lo + 1 * k) (by omega) (by omega)

private theorem sliceSlots_zero_eq_first {Val : Type u} (q : List (Option Val)) (idx n : ℕ) :
    sliceSlots q (firstSlot q 0 n) idx = sliceSlots q 0 idx := by
  obtain ⟨_, _, hnone, _⟩ := firstSlot_spec q 0 n (Nat.zero_le n)
  set f := firstSlot q 0 n
  have hprefix_empty : ∀ m : ℕ, (∀ i < m, slot q i = none) →
      sliceSlots q 0 m = [] := by
    intro m hm
    simp only [sliceSlots, sliceSlotsRaw, Nat.sub_zero]
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
    exact hm (0 + 1 * k) (by omega)
  by_cases hfi : f ≤ idx
  · have hrange : List.range' 0 idx = List.range' 0 f ++ List.range' f (idx - f) := by
      have := List.range'_append (s := 0) (m := f) (n := idx - f) (step := 1)
      simpa only [Nat.one_mul, Nat.zero_add, Nat.add_sub_of_le hfi] using this.symm
    have hpre : sliceSlots q 0 f = [] :=
      hprefix_empty f fun i hi => hnone i (Nat.zero_le i) hi
    simp only [sliceSlots, sliceSlotsRaw, Nat.sub_zero] at hpre ⊢
    rw [hrange, List.map_append, List.filterMap_append, hpre, List.nil_append]
  · have hleft : sliceSlots q f idx = [] := by
      simp only [sliceSlots, sliceSlotsRaw, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hfi),
        List.range'_zero, List.map_nil, List.filterMap_nil]
    have hright : sliceSlots q 0 idx = [] :=
      hprefix_empty idx fun i hi => hnone i (Nat.zero_le i) (by omega)
    exact hleft.trans hright.symm

/-- **Linearization-step refinement theorem for `retr-deq` (`main.tex:1657-1677`)**: for ANY states
`s, s'` connected by a `guarDeq₁Repaired` dequeue step at `s'.index = s.index < s.n` removing
`slot s.q s.index = some v` (setting `slot s'.q s.index = none`), the retrieved abstract states
`retrDeq s` and `retrDeq s'` satisfy the atomic `deq₀` postcondition `deq₀Post`. -/
theorem retrDeq_linearizationStep_refines_deq₀ {Val : Type u} {s s' : HWState₁ Val} {v : Val}
    (hg : guarDeq₁Repaired s s')
    (hidx_eq : s'.index = s.index)
    (hidx_lt : s.index < s.n)
    (hbefore : slot s.q s.index = some v)
    (hafter : slot s'.q s.index = none) :
    deq₀Post ⟨retrDeq s⟩ ⟨retrDeq s'⟩ v := by
  have hn_eq : s'.n = s.n := hg.2.1
  have hother : ∀ j ≤ s.n, j ≠ s.index → slot s.q j = slot s'.q j := by
    intro j hj hne
    exact hg.1.2.2.2.2 j hj (hidx_eq.symm ▸ hne)
  have hpre : sliceSlots s.q (firstSlot s.q 0 s.n) s.index =
      sliceSlots s'.q (firstSlot s'.q 0 s'.n) s'.index := by
    rw [sliceSlots_zero_eq_first s.q s.index s.n, hn_eq, hidx_eq,
      sliceSlots_zero_eq_first s'.q s.index s.n]
    exact sliceSlots_eq_of_eq_on fun i _ hilt => hother i (by omega) (by omega)
  have hpost : sliceSlots s.q (s.index + 1) s.n = sliceSlots s'.q (s'.index + 1) s'.n := by
    rw [hn_eq, hidx_eq]
    exact sliceSlots_eq_of_eq_on fun i hilo hilt => hother i (by omega) (by omega)
  have hs_eq : retrDeq s =
      v :: (sliceSlots s.q (firstSlot s.q 0 s.n) s.index ++ sliceSlots s.q (s.index + 1) s.n) := by
    simp only [retrDeq, hbefore, Option.toList_some, List.cons_append, List.nil_append]
  have hs'_eq : retrDeq s' =
      sliceSlots s.q (firstSlot s.q 0 s.n) s.index ++ sliceSlots s.q (s.index + 1) s.n := by
    rw [retrDeq, hpre.symm, hpost.symm, hidx_eq, hafter, Option.toList_none, List.nil_append]
  simp only [deq₀Post, hs_eq, hs'_eq, List.tail_cons, List.head?_cons, and_self]

/-- **End-to-end refinement obstruction for `deq₁` (`main.tex:1677`)**: even after `deq₁` executes
its valid linearization step on `[A, B, C]` at `index = 1`, a subsequent environment step under
`relyDeq₁Repaired` can insert `D` or clear `A`, so end-to-end `(retrDeq init, retrDeq final)` does
not satisfy `deq₀Post`. -/
theorem deq₁_endToEnd_not_refines_deq₀ {Val : Type u} (A B C : Val) :
    ∃ tr : RGTrace (HWState₁ Val),
      tr.init = ⟨[some A, some B, some C], 1, 3, 3, false⟩ ∧
      tr.final = ⟨[none, none, some C], 1, 3, 3, true⟩ ∧
      tr.Satisfies (deq₁SpecRepaired Val) ∧
      ∀ x : Val, ¬ deq₀Post ⟨retrDeq tr.init⟩ ⟨retrDeq tr.final⟩ x := by
  let s₀ : HWState₁ Val := ⟨[some A, some B, some C], 1, 3, 3, false⟩
  let s₁ : HWState₁ Val := ⟨[some A, none, some C], 1, 3, 3, true⟩
  let s₂ : HWState₁ Val := ⟨[none, none, some C], 1, 3, 3, true⟩
  let tr : RGTrace (HWState₁ Val) :=
    ((RGTrace.single s₀).snoc .prog s₁).snoc .env s₂
  refine ⟨tr, rfl, rfl, ?_, ?_⟩
  · have hprog : guarDeq₁Repaired s₀ s₁ :=
      (hwDeqSteps_satisfy_guarDeq₁Repaired [some A, some B, some C] 3 1).2.1 B
        (by simp) rfl
    exact RGTrace.satisfies_snoc_env
      (RGTrace.satisfies_snoc_prog (RGTrace.satisfies_single _ _) hprog) ⟨rfl, rfl, rfl⟩
  · intro x hpost
    have htl : retrDeq s₂ = (retrDeq s₀).tail := hpost.1
    have hs0 : retrDeq s₀ = [B, A, C] := rfl
    have hs2 : retrDeq s₂ = [C] := rfl
    rw [hs0, hs2] at htl
    cases htl

/-! ### Literal `enq₁`, counterexamples, repair, and interference (`main.tex:1679-1704`) -/

/-- Extended concrete VDM state for `enq₁` (`main.tex:1680-1701`), adding local `setInd : Bool`
recording whether `index` has been allocated from `last`. -/
@[ext]
structure HWEnqState (Val : Type u) extends HWState₁ Val where
  /-- Local Boolean recording whether `<index = last; last = last + 1>` has executed. -/
  setInd : Bool
  deriving @[expose] DecidableEq

/-- Rely condition `rely-enq₁` (`main.tex:1684`): while `flag = false` and `index` has been set
(`setInd = true`, representing `index ≠ nil`), the environment preserves `q(index)`. -/
@[expose]
def relyEnq₁ {Val : Type u} (s s' : HWEnqState Val) : Prop :=
  s.flag = false → s.setInd = true → slot s'.q s.index = slot s.q s.index

/-- Literal five-clause guarantee condition of `enq₁(v)` (`main.tex:1685-1693`). -/
@[expose]
def guarEnq₁Literal {Val : Type u} (v : Val) (s s' : HWEnqState Val) : Prop :=
  (s.flag = true → s'.flag = true ∧ noChange s.toHWState₁ s'.toHWState₁) ∧
  (noChange s.toHWState₁ s'.toHWState₁ ∧ s.flag = false → s'.flag = false) ∧
  (s'.last ≠ s.last →
    s'.last = s.last + 1 ∧ s'.index = s.last ∧ s'.setInd = true ∧ s.setInd = false) ∧
  (s.setInd = true →
    (∀ i ≤ s.n, i ≠ s.index → slot s'.q i = slot s.q i) ∧
    ((slot s'.q s.index = some v ∧ s'.flag = true ∧ s'.index = s.index) ∨
     (noChange s.toHWState₁ s'.toHWState₁ ∧ s'.index = s.index))) ∧
  (s.setInd = false →
    (∀ i ≤ s.n, i ≠ s.last → slot s'.q i = slot s.q i) ∧
    ((slot s'.q s.last = some v ∧ s'.flag = true ∧ s'.setInd = true ∧
      s'.index = s.last ∧ s'.last = s.last + 1) ∨
     (noChange s.toHWState₁ s'.toHWState₁ ∧ s'.index = s.index)))

/-- **Formalization note (`main.tex:1690-1692, 1701`, Case-1 counterexample 1)**: the first atomic
step of Fig. 3's `enq(v)` (`<index = last; last = last + 1>` without yet writing `q[index] = v`)
NEVER satisfies literal `guarEnq₁Literal v`, because Clause 5 (`setInd = false`) is conjoined with
Clause 3 and forces either `flag' = true ∧ q'(last) = some v` or `noChange` (contradicting
`last' = last + 1`). -/
theorem hwEnqReserve_violates_guarEnq₁Literal {Val : Type u} (v : Val)
    (q : List (Option Val)) (index n last : ℕ) :
    let s : HWEnqState Val := ⟨⟨q, index, n, last, false⟩, false⟩
    let s' : HWEnqState Val := ⟨⟨q, last, n, last + 1, false⟩, true⟩
    ¬ guarEnq₁Literal v s s' := by
  dsimp only
  rintro ⟨_, _, _, _, c5⟩
  rcases (c5 rfl).2 with ⟨_, hf', _, _, _⟩ | ⟨⟨hlast, _⟩, _⟩
  · exact Bool.noConfusion hf'
  · dsimp only at hlast
    omega

/-- **Formalization note (`main.tex:1685-1693`, Case-1 counterexample 2)**: literal
`guarEnq₁Literal v` is not transitive because Clause 4 (`setInd = true`) does not require
`setInd' = true`; resetting `setInd` to `false` on a `noChange` step and then incrementing `last`
produces a composite transition violating Clauses 3 and 4. -/
theorem guarEnq₁Literal_not_transitive {Val : Type u} (v : Val) :
    ∃ s₀ s₁ s₂ : HWEnqState Val,
      invHWState₁ s₀.toHWState₁ ∧ invHWState₁ s₁.toHWState₁ ∧ invHWState₁ s₂.toHWState₁ ∧
      guarEnq₁Literal v s₀ s₁ ∧ guarEnq₁Literal v s₁ s₂ ∧ ¬ guarEnq₁Literal v s₀ s₂ := by
  let s₀ : HWEnqState Val := ⟨⟨[none, none], 0, 2, 1, false⟩, true⟩
  let s₁ : HWEnqState Val := ⟨⟨[none, none], 0, 2, 1, false⟩, false⟩
  let s₂ : HWEnqState Val := ⟨⟨[none, some v], 1, 2, 2, true⟩, true⟩
  refine ⟨s₀, s₁, s₂, ⟨Nat.zero_le _, by dsimp only [s₀]; omega, rfl⟩,
    ⟨Nat.zero_le _, by dsimp only [s₁]; omega, rfl⟩,
    ⟨by dsimp only [s₂]; omega, le_rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨fun h => absurd h Bool.noConfusion, fun _ => rfl, fun hne => absurd rfl hne,
      fun _ => ⟨fun _ _ _ => rfl, Or.inr ⟨noChange_refl _, rfl⟩⟩,
      fun h => absurd h Bool.noConfusion⟩
  · refine ⟨fun h => absurd h Bool.noConfusion, fun ⟨⟨hl, _⟩, _⟩ => by simp [s₁, s₂] at hl,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h Bool.noConfusion, fun _ => ?_⟩
    refine ⟨fun i hi hne => ?_, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    dsimp only [s₁, s₂] at hi hne
    have : i = 0 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> rfl
  · rintro ⟨_, _, c3, _, _⟩
    have h3 := c3 (by simp [s₀, s₂])
    exact Bool.noConfusion h3.2.2.2

/-- **Sharp repaired guarantee `guarEnq₁Repaired`** for `enq₁(v)` (`main.tex:1685-1693, 1701`):
adds the missing reserve-only disjunct `(∀ i ≤ n, q'(i) = q(i)) ∧ flag' = false ∧ setInd' = true ∧
index' = last ∧ last' = last + 1` to Clause 5 (when `flag = false`), preserves `n' = n`,
monotonicity of `setInd` (`setInd = true → setInd' = true` and `noChange → setInd' = setInd`), and
freezes `index' = index` when `flag = true`. -/
@[expose]
def guarEnq₁Repaired {Val : Type u} (v : Val) (s s' : HWEnqState Val) : Prop :=
  s'.n = s.n ∧
  (s.flag = true → s'.flag = true ∧ noChange s.toHWState₁ s'.toHWState₁ ∧
    s'.index = s.index ∧ s'.setInd = s.setInd) ∧
  (noChange s.toHWState₁ s'.toHWState₁ → s'.flag = s.flag ∧ s'.setInd = s.setInd) ∧
  (s'.last ≠ s.last →
    s'.last = s.last + 1 ∧ s'.index = s.last ∧ s'.setInd = true ∧ s.setInd = false ∧
    s.flag = false) ∧
  (s.setInd = true →
    s'.setInd = true ∧
    s'.index = s.index ∧
    (∀ i ≤ s.n, i ≠ s.index → slot s'.q i = slot s.q i) ∧
    ((slot s'.q s.index = some v ∧ s'.flag = true) ∨ noChange s.toHWState₁ s'.toHWState₁)) ∧
  (s.setInd = false →
    (∀ i ≤ s.n, i ≠ s.last → slot s'.q i = slot s.q i) ∧
    ((slot s'.q s.last = some v ∧ s'.flag = true ∧ s'.setInd = true ∧
      s'.index = s.last ∧ s'.last = s.last + 1 ∧ s.flag = false) ∨
     ((∀ i ≤ s.n, slot s'.q i = slot s.q i) ∧ s'.flag = false ∧ s'.setInd = true ∧
      s'.index = s.last ∧ s'.last = s.last + 1 ∧ s.flag = false) ∨
     (noChange s.toHWState₁ s'.toHWState₁ ∧ s'.index = s.index)))

/-- `guarEnq₁Repaired v` is reflexive. -/
theorem guarEnq₁Repaired_refl {Val : Type u} (v : Val) (s : HWEnqState Val) :
    guarEnq₁Repaired v s s :=
  ⟨rfl,
   fun hf => ⟨hf, noChange_refl _, rfl, rfl⟩,
   fun _ => ⟨rfl, rfl⟩,
   fun hne => absurd rfl hne,
   fun hs => ⟨hs, rfl, fun _ _ _ => rfl, Or.inr (noChange_refl _)⟩,
   fun _ => ⟨fun _ _ _ => rfl, Or.inr (Or.inr ⟨noChange_refl _, rfl⟩)⟩⟩

/-- `guarEnq₁Repaired v` is transitive on valid `Σ₁` states (`invHWState₁ s₀.toHWState₁`,
`main.tex:1329, 1624, 1685-1693`). -/
theorem guarEnq₁Repaired_trans {Val : Type u} (v : Val) {s₀ s₁ s₂ : HWEnqState Val}
    (hinv₀ : invHWState₁ s₀.toHWState₁)
    (h₀₁ : guarEnq₁Repaired v s₀ s₁) (h₁₂ : guarEnq₁Repaired v s₁ s₂) :
    guarEnq₁Repaired v s₀ s₂ := by
  obtain ⟨hn₀, c1₀, c2₀, c3₀, c4₀, c5₀⟩ := h₀₁
  obtain ⟨hn₁, c1₁, c2₁, c3₁, c4₁, c5₁⟩ := h₁₂
  have hlast_of_set : ∀ {a b : HWEnqState Val}, guarEnq₁Repaired v a b → a.setInd = true →
      b.last = a.last := fun h hs => by
    by_contra hne
    have hf := (h.2.2.2.1 hne).2.2.2.1
    rw [hs] at hf
    exact Bool.noConfusion hf
  refine ⟨hn₁.trans hn₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro hf₀
    obtain ⟨hf₁, hnc₀, hi₀, hs₀⟩ := c1₀ hf₀
    obtain ⟨hf₂, hnc₁, hi₁, hs₁⟩ := c1₁ hf₁
    exact ⟨hf₂, noChange_trans hn₀ hnc₀ hnc₁, hi₁.trans hi₀, hs₁.trans hs₀⟩
  · intro hnc₀₂
    by_cases hf₀ : s₀.flag = true
    · obtain ⟨hf₁, _, _, hs₀⟩ := c1₀ hf₀
      obtain ⟨hf₂, _, _, hs₁⟩ := c1₁ hf₁
      exact ⟨hf₂.trans hf₀.symm, hs₁.trans hs₀⟩
    · by_cases hl01 : s₁.last = s₀.last
      · cases hs₀ : s₀.setInd with
        | true =>
          obtain ⟨hs₁, _, _, hbranch₀⟩ := c4₀ hs₀
          have hl12 : s₂.last = s₁.last := hlast_of_set ⟨hn₁, c1₁, c2₁, c3₁, c4₁, c5₁⟩ hs₁
          rcases hbranch₀ with ⟨_, hf₁⟩ | hnc₀₁
          · obtain ⟨hf₂, hnc₁₂, _, hs₂⟩ := c1₁ hf₁
            have hnc01' : noChange s₀.toHWState₁ s₁.toHWState₁ :=
              ⟨hl01.symm, fun i hi => (hnc₀₂.2 i hi).trans (hnc₁₂.2 i (hn₀.symm ▸ hi)).symm⟩
            exact ⟨hf₂.trans (hf₁.symm.trans (c2₀ hnc01').1), hs₂.trans hs₁⟩
          · have hnc₁₂ : noChange s₁.toHWState₁ s₂.toHWState₁ :=
              ⟨hl12.symm, fun i hi => (hnc₀₁.2 i (hn₀ ▸ hi)).symm.trans (hnc₀₂.2 i (hn₀ ▸ hi))⟩
            exact ⟨(c2₁ hnc₁₂).1.trans (c2₀ hnc₀₁).1,
              (c2₁ hnc₁₂).2.trans ((c2₀ hnc₀₁).2.trans hs₀)⟩
        | false =>
          rcases (c5₀ hs₀).2 with
            ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨hnc₀₁, _⟩
          · omega
          · omega
          · have hnc₁₂ : noChange s₁.toHWState₁ s₂.toHWState₁ :=
              ⟨(hnc₀₁.1.symm.trans hnc₀₂.1),
                fun i hi => (hnc₀₁.2 i (hn₀ ▸ hi)).symm.trans (hnc₀₂.2 i (hn₀ ▸ hi))⟩
            exact ⟨(c2₁ hnc₁₂).1.trans (c2₀ hnc₀₁).1,
              (c2₁ hnc₁₂).2.trans ((c2₀ hnc₀₁).2.trans hs₀)⟩
      · obtain ⟨hl1, _, hs₁, _, _⟩ := c3₀ hl01
        have hl12 : s₂.last = s₁.last := hlast_of_set ⟨hn₁, c1₁, c2₁, c3₁, c4₁, c5₁⟩ hs₁
        have := hnc₀₂.1
        omega
  · intro hne
    by_cases hl01 : s₁.last = s₀.last
    · have hl12 : s₂.last ≠ s₁.last := by rwa [hl01]
      obtain ⟨hl2, hi2, hs2, hs1, hf1⟩ := c3₁ hl12
      have hs0 : s₀.setInd = false := by
        cases h : s₀.setInd with
        | false => rfl
        | true =>
          have := (c4₀ h).1
          rw [hs1] at this
          exact Bool.noConfusion this
      rcases (c5₀ hs0).2 with
        ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ | ⟨hnc₀₁, _⟩
      · omega
      · omega
      · exact ⟨hl01 ▸ hl2, hl01 ▸ hi2, hs2, hs0, (c2₀ hnc₀₁).1.symm.trans hf1⟩
    · obtain ⟨hl1, hi1, hs1, hs0, hf0⟩ := c3₀ hl01
      have hl12 : s₂.last = s₁.last := hlast_of_set ⟨hn₁, c1₁, c2₁, c3₁, c4₁, c5₁⟩ hs1
      obtain ⟨hs2, hi2, _, _⟩ := c4₁ hs1
      exact ⟨hl12.trans hl1, hi2.trans hi1, hs2, hs0, hf0⟩
  · intro hs₀
    obtain ⟨hs₁, hi₁, hq₀₁, hbranch₀⟩ := c4₀ hs₀
    obtain ⟨hs₂, hi₂, hq₁₂, hbranch₁⟩ := c4₁ hs₁
    refine ⟨hs₂, hi₂.trans hi₁, fun i hi hne =>
      (hq₁₂ i (hn₀.symm ▸ hi) (hi₁.symm ▸ hne)).trans (hq₀₁ i hi hne), ?_⟩
    rcases hbranch₀ with ⟨hv₁, hf₁⟩ | hnc₀₁
    · obtain ⟨hf₂, hnc₁₂, _, _⟩ := c1₁ hf₁
      exact Or.inl ⟨(hnc₁₂.2 s₀.index (hn₀.symm ▸ hinv₀.1)).symm.trans hv₁, hf₂⟩
    · rcases hbranch₁ with ⟨hv₂, hf₂⟩ | hnc₁₂
      · exact Or.inl ⟨hi₁ ▸ hv₂, hf₂⟩
      · exact Or.inr (noChange_trans hn₀ hnc₀₁ hnc₁₂)
  · intro hs₀
    obtain ⟨hq₀₁, hbranch₀⟩ := c5₀ hs₀
    rcases hbranch₀ with
      ⟨hv₁, hf₁, hs₁, hi₁, hl₁, hf₀⟩ |
      ⟨hq_all, hf₁, hs₁, hi₁, hl₁, hf₀⟩ |
      ⟨hnc₀₁, hi₁⟩
    · obtain ⟨hf₂, hnc₁₂, hi₂, hs₂⟩ := c1₁ hf₁
      have hl12 : s₂.last = s₁.last := hnc₁₂.1.symm
      refine ⟨fun i hi hne => (hnc₁₂.2 i (hn₀.symm ▸ hi)).symm.trans (hq₀₁ i hi hne), Or.inl ?_⟩
      exact ⟨(hnc₁₂.2 s₀.last (hn₀.symm ▸ hinv₀.2.1)).symm.trans hv₁, hf₂, hs₂.trans hs₁,
        hi₂.trans hi₁, hl12.trans hl₁, hf₀⟩
    · obtain ⟨hs₂, hi₂, hq₁₂, hbranch₁⟩ := c4₁ hs₁
      have hl12 : s₂.last = s₁.last := hlast_of_set ⟨hn₁, c1₁, c2₁, c3₁, c4₁, c5₁⟩ hs₁
      refine ⟨fun i hi hne =>
        (hq₁₂ i (hn₀.symm ▸ hi) (hi₁.symm ▸ hne)).trans (hq_all i hi), ?_⟩
      rcases hbranch₁ with ⟨hv₂, hf₂⟩ | hnc₁₂
      · exact Or.inl ⟨hi₁ ▸ hv₂, hf₂, hs₂, hi₂.trans hi₁, hl12.trans hl₁, hf₀⟩
      · exact Or.inr (Or.inl ⟨fun i hi => (hnc₁₂.2 i (hn₀.symm ▸ hi)).symm.trans (hq_all i hi),
          (c2₁ hnc₁₂).1.trans hf₁, hs₂, hi₂.trans hi₁, hl12.trans hl₁, hf₀⟩)
    · obtain ⟨hf₁_eq, hs₁_eq⟩ := c2₀ hnc₀₁
      have hs₁ : s₁.setInd = false := hs₁_eq.trans hs₀
      obtain ⟨hq₁₂, hbranch₁⟩ := c5₁ hs₁
      have hl01 : s₁.last = s₀.last := hnc₀₁.1.symm
      refine ⟨fun i hi hne =>
        (hq₁₂ i (hn₀.symm ▸ hi) (hl01.symm ▸ hne)).trans (hnc₀₁.2 i hi).symm, ?_⟩
      rcases hbranch₁ with
        ⟨hv₂, hf₂, hs₂, hi₂, hl₂, hf₁⟩ |
        ⟨hq_all, hf₂, hs₂, hi₂, hl₂, hf₁⟩ |
        ⟨hnc₁₂, hi₂⟩
      · exact Or.inl ⟨hl01 ▸ hv₂, hf₂, hs₂, hl01 ▸ hi₂, hl01 ▸ hl₂, hf₁_eq.symm.trans hf₁⟩
      · exact Or.inr (Or.inl ⟨fun i hi => (hq_all i (hn₀.symm ▸ hi)).trans (hnc₀₁.2 i hi).symm,
          hf₂, hs₂, hl01 ▸ hi₂, hl01 ▸ hl₂, hf₁_eq.symm.trans hf₁⟩)
      · exact Or.inr (Or.inr ⟨noChange_trans hn₀ hnc₀₁ hnc₁₂, hi₂.trans hi₁⟩)

/-- **Concrete `HWcode.enq` steps satisfy `guarEnq₁Repaired` (`main.tex:1517-1520, 1680-1701`)**:
both Step 1 (atomic `<index = last; last = last + 1>`) and Step 2 (`q[index] = v`) — as well as
their single-step composition and stuttering — satisfy `guarEnq₁Repaired v`. -/
theorem hwEnqSteps_satisfy_guarEnq₁Repaired {Val : Type u} (v : Val)
    (arr : List (Option Val)) (index last : ℕ) :
    -- Step 1: atomic `<index = last; last = last + 1>` (`setInd: false → true`, `flag = false`).
    guarEnq₁Repaired v
      ⟨⟨arr, index, arr.length, last, false⟩, false⟩
      ⟨⟨arr, last, arr.length, last + 1, false⟩, true⟩ ∧
    -- Step 2: `q[index] = v` (`setInd = true`, `flag: false → true`, assuming `q[index] = none`).
    (index < arr.length → slot arr index = none →
      guarEnq₁Repaired v
        ⟨⟨arr, index, arr.length, last, false⟩, true⟩
        ⟨⟨arr.set index (some v), index, arr.length, last, true⟩, true⟩) ∧
    -- Combined Steps 1+2 (`setInd: false → true`, `flag: false → true`).
    (last < arr.length →
      guarEnq₁Repaired v
        ⟨⟨arr, index, arr.length, last, false⟩, false⟩
        ⟨⟨arr.set last (some v), last, arr.length, last + 1, true⟩, true⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, fun h => absurd h Bool.noConfusion,
      fun ⟨hl, _⟩ => by dsimp only at hl; omega,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun h => absurd h Bool.noConfusion,
      fun _ => ⟨fun _ _ _ => rfl, Or.inr (Or.inl ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩⟩
  · intro hlt hnone
    have hset_self : slot (arr.set index (some v)) index = some v := by
      simp only [slot, List.getElem?_set_self hlt, Option.join_some]
    have hset_ne : ∀ i, i ≠ index → slot (arr.set index (some v)) i = slot arr i :=
      fun i hne => by simp only [slot, List.getElem?_set_ne (Ne.symm hne)]
    refine ⟨rfl, fun h => absurd h Bool.noConfusion, ?_, fun hne => absurd rfl hne,
      fun _ => ⟨rfl, rfl, fun i _ hne => hset_ne i hne, Or.inl ⟨hset_self, rfl⟩⟩,
      fun h => absurd h Bool.noConfusion⟩
    rintro ⟨_, hq⟩
    have hidx := hq index (Nat.le_of_lt hlt)
    rw [hnone, hset_self] at hidx
    cases hidx
  · intro hlt
    have hset_self : slot (arr.set last (some v)) last = some v := by
      simp only [slot, List.getElem?_set_self hlt, Option.join_some]
    have hset_ne : ∀ i, i ≠ last → slot (arr.set last (some v)) i = slot arr i :=
      fun i hne => by simp only [slot, List.getElem?_set_ne (Ne.symm hne)]
    refine ⟨rfl, fun h => absurd h Bool.noConfusion,
      fun ⟨hl, _⟩ => by dsimp only at hl; omega,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun h => absurd h Bool.noConfusion,
      fun _ => ⟨fun i _ hne => hset_ne i hne, Or.inl ⟨hset_self, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-- **Interference compatibility (`deq₁` vs `enq₁`, `main.tex:1329, 1684`)**: if an `enq` process's
reserved slot `idx ≤ n` is currently empty (`none`), ANY `guarDeq₁Repaired` step leaves `q[idx]`
unchanged (preserving `relyEnq₁`). -/
theorem guarDeq₁Repaired_preserves_relyEnq₁ {Val : Type u} {s s' : HWState₁ Val} {idx : ℕ}
    (hidx : idx ≤ s.n) (hnone : slot s.q idx = none) (hg : guarDeq₁Repaired s s') :
    slot s'.q idx = slot s.q idx := by
  by_cases hji : idx = s'.index
  · subst hji
    by_contra hne
    have hnull := (hg.1.2.2.2.1 (Ne.symm hne)).1
    exact hne (hnull.trans hnone.symm)
  · exact (hg.1.2.2.2.2 idx hidx hji).symm

/-- **Interference compatibility (`enq₁` vs another `enq₁`, `main.tex:1329, 1684`)**: any
`guarEnq₁Repaired` step by a concurrent `enq` whose target slot (`s.index` when `s.setInd = true`,
or `s.last` when `s.setInd = false`) differs from `idx ≤ s.n` preserves `q[idx]`. -/
theorem guarEnq₁Repaired_preserves_other_relyEnq₁ {Val : Type u} {v : Val}
    {s s' : HWEnqState Val} {idx : ℕ}
    (hidx : idx ≤ s.n) (hg : guarEnq₁Repaired v s s')
    (hdisj : (s.setInd = true → idx ≠ s.index) ∧ (s.setInd = false → idx ≠ s.last)) :
    slot s'.q idx = slot s.q idx := by
  cases hs : s.setInd with
  | true => exact (hg.2.2.2.2.1 hs).2.2.1 idx hidx (hdisj.1 hs)
  | false => exact (hg.2.2.2.2.2 hs).1 idx hidx (hdisj.2 hs)

/-- **End-to-end refinement obstruction for `enq₁` (`main.tex:1703`)**: reproducing the paper's
exact slot-3 / slot-4 scenario — `enq₁` reserves slot 3, `enq₂(v₂)` reserves slot 4 and writes
`v₂`, and `enq₁` writes `v₁` at slot 3 before `enq₂` finishes, so the final non-null queue
contains both `v₁` and `v₂` rather than `list_init ++ [v₂]`. -/
theorem enq₁_endToEnd_not_refines_enq₀ {Val : Type u} (a b c v₁ v₂ : Val) :
    let qInit : List (Option Val) := [some a, some b, some c, none, none]
    let qAfterV2 : List (Option Val) := [some a, some b, some c, none, some v₂]
    let qFinal : List (Option Val) := [some a, some b, some c, some v₁, some v₂]
    let s₀ : HWEnqState Val := ⟨⟨qInit, 4, 5, 5, false⟩, true⟩
    let s₁ : HWEnqState Val := ⟨⟨qAfterV2, 4, 5, 5, true⟩, true⟩
    let s₂ : HWEnqState Val := ⟨⟨qFinal, 4, 5, 5, true⟩, true⟩
    guarEnq₁Repaired v₂ s₀ s₁ ∧
    relyEnq₁ s₁ s₂ ∧
    ¬ enq₀Post v₂ ⟨qInit.filterMap id⟩ ⟨qFinal.filterMap id⟩ := by
  refine ⟨?_, fun h => absurd h Bool.noConfusion, ?_⟩
  · exact (hwEnqSteps_satisfy_guarEnq₁Repaired v₂ [some a, some b, some c, none, none] 4 5).2.1
      (by simp) rfl
  · intro hpost
    have hlen := congrArg List.length hpost
    simp only [List.filterMap_cons, id_eq, List.filterMap_nil, List.length_append,
      List.length_cons, List.length_nil] at hlen
    omega

/-- Concrete non-degenerate joint non-vacuity witness for `HerlihyWingQueue`: demonstrates a
3-slot queue `[some 10, some 20, some 30]` simultaneously satisfying `invHWState₁`,
`guarDeq₁Repaired`, `retrDeq_linearizationStep_refines_deq₀`, and a two-step `enq` composing
via `guarEnq₁Repaired_trans`. -/
theorem herlihyWingQueue_nonvacuity_witness :
    ∃ (sd sd' : HWState₁ ℕ) (se₀ se₁ se₂ : HWEnqState ℕ),
      invHWState₁ sd ∧ invHWState₁ sd' ∧
      guarDeq₁Repaired sd sd' ∧
      deq₀Post ⟨retrDeq sd⟩ ⟨retrDeq sd'⟩ 20 ∧
      invHWState₁ se₀.toHWState₁ ∧
      guarEnq₁Repaired 40 se₀ se₁ ∧
      guarEnq₁Repaired 40 se₁ se₂ ∧
      guarEnq₁Repaired 40 se₀ se₂ := by
  let sd : HWState₁ ℕ := ⟨[some 10, some 20, some 30], 1, 3, 3, false⟩
  let sd' : HWState₁ ℕ := ⟨[some 10, none, some 30], 1, 3, 3, true⟩
  let se₀ : HWEnqState ℕ := ⟨⟨[some 10, none, none], 0, 3, 1, false⟩, false⟩
  let se₁ : HWEnqState ℕ := ⟨⟨[some 10, none, none], 1, 3, 2, false⟩, true⟩
  let se₂ : HWEnqState ℕ := ⟨⟨[some 10, some 40, none], 1, 3, 2, true⟩, true⟩
  have hgd : guarDeq₁Repaired sd sd' :=
    (hwDeqSteps_satisfy_guarDeq₁Repaired [some 10, some 20, some 30] 3 1).2.1 20 (by decide) rfl
  have hge₁ : guarEnq₁Repaired 40 se₀ se₁ :=
    (hwEnqSteps_satisfy_guarEnq₁Repaired 40 [some 10, none, none] 0 1).1
  have hge₂ : guarEnq₁Repaired 40 se₁ se₂ :=
    (hwEnqSteps_satisfy_guarEnq₁Repaired 40 [some 10, none, none] 1 2).2.1 (by decide) rfl
  have hinv_e₀ : invHWState₁ se₀.toHWState₁ := ⟨by decide, by decide, rfl⟩
  exact ⟨sd, sd', se₀, se₁, se₂,
    ⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩, hgd,
    retrDeq_linearizationStep_refines_deq₀ hgd rfl (by decide) rfl rfl,
    hinv_e₀, hge₁, hge₂, guarEnq₁Repaired_trans 40 hinv_e₀ hge₁ hge₂⟩

end Papers.arxiv_2311_15250
