module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Luo, Scott Sallinen, Matei Ripeanu,
   "Maximum Flow on Highly Dynamic Graphs", arXiv:2311.07016, https://arxiv.org/abs/2311.07016.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07016.Invariants

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Shared-Nothing Vertex-Centric Protocol

This module formalizes the asynchronous, shared-nothing, vertex-centric computational model
(Section 3, `main.tex:177-204`) and the distributed dynamic push-relabel protocol
(Sections 4.3–4.5, Algorithms 1–10, `main.tex:264-468`) of Juntong Luo, Scott Sallinen, and
Matei Ripeanu, *"Maximum Flow on Highly Dynamic Graphs"* (`arXiv:2311.07016`).

## Main definitions

- `Papers.arxiv_2311_07016.VertexType`, `VertexState`, `MessagePayload`, `Message`,
  `AsyncConfig`: vertex-local properties (Algorithm 1), message format (Algorithm 2), and
  global asynchronous FIFO-channel configuration.
- `Papers.arxiv_2311_07016.AsyncConfig.initConfig`: initial empty-graph configuration
  (`main.tex:193,271`).
- `Papers.arxiv_2311_07016.execPush`, `execLiftPos`, `execLiftNeg`, `execRestoreHeight`,
  `execNewMaxVertexCount`, `execEdgeChanged`, `execReceiveMessage`: distributed vertex handlers
  corresponding to Algorithms 3–10 (`main.tex:305-468`).
- `Papers.arxiv_2311_07016.AsyncStep` and `AsyncReachable`: arbitrary concurrent interleavings
  of dynamic topology updates, local vertex operations, and FIFO message deliveries.
- `Papers.arxiv_2311_07016.AsyncInv` and `IsQuiescent`: global distributed accounting,
  FIFO height-view freshness, and quiescence predicates.

## Main results

- `Papers.arxiv_2311_07016.asyncInv_init`: the initial configuration satisfies `AsyncInv`.
- `Papers.arxiv_2311_07016.asyncInv_step` and `asyncInv_reachable`: every asynchronous step
  and every reachable execution preserves `AsyncInv`.
- `Papers.arxiv_2311_07016.source_excess_ge_resCapOut`: whenever `s.resCapOut ≥ 0`, the source
  has enough excess to saturate every outgoing edge (`main.tex:401`).
- `Papers.arxiv_2311_07016.quiescent_isMaxFlow`: any reachable quiescent configuration yields
  a valid `Cslib` maximum flow on the current dynamic network (`main.tex:235-240,468`).
-/

public section

namespace Papers.arxiv_2311_07016

open Cslib.Algorithms.Lean.MaxFlow

section DataModel

/-- Role of a vertex in the maximum flow query (`main.tex:275`, Algorithm 1). -/
inductive VertexType
  /-- Source vertex `s`. -/
  | source
  /-- Sink vertex `t`. -/
  | sink
  /-- Intermediate (normal) vertex. -/
  | normal
  deriving DecidableEq, Repr

/-- Vertex-local state stored at each vertex in the shared-nothing model
(`main.tex:273-285`, Algorithm 1). -/
@[ext]
structure VertexState (V : Type*) where
  /-- Vertex role (`Source`, `Sink`, or `Normal`). -/
  vType : VertexType
  /-- Local excess (`incoming flow - outgoing flow`). -/
  excess : ℤ
  /-- Height `h(v)` guiding positive flow. -/
  heightPos : ℕ∞
  /-- Negative height `h_-(v)` guiding negative flow. -/
  heightNeg : ℕ∞
  /-- Local view of outgoing residual capacities `c_f(v, w)`. -/
  resCapOut : V → ℤ
  /-- Cached estimate of each neighbor's positive height `h(w)`. -/
  nbrHeightPos : V → ℕ∞
  /-- Cached estimate of each neighbor's negative height `h_-(w)`. -/
  nbrHeightNeg : V → ℕ∞
  /-- Local view of incoming residual capacities `c_f(w, v)`. -/
  resCapIn : V → ℤ

/-- Payload carried by an asynchronous inter-vertex message (`main.tex:292-297,447`,
Algorithms 2 & 10): either a flow transfer (including `0`-flow height broadcasts) or a capacity
offset notification. -/
inductive MessagePayload
  /-- Signed flow amount transferred from sender to receiver (`0` for pure height updates). -/
  | flow (amount : ℤ)
  /-- Signed capacity change `delta` on `(sender, receiver)`. -/
  | capOffset (delta : ℤ)
  deriving DecidableEq, Repr

/-- Asynchronous one-way message sent along a FIFO channel (`main.tex:292-297`, Algorithm 2). -/
@[ext]
structure Message (V : Type*) where
  /-- Sender vertex identifier. -/
  senderId : V
  /-- Flow transfer or capacity-offset payload. -/
  payload : MessagePayload
  /-- Sender's positive height at the moment of sending. -/
  heightPos : ℕ∞
  /-- Sender's negative height at the moment of sending. -/
  heightNeg : ℕ∞

/-- Flow amount carried by a message (`0` for capacity-offset messages). -/
@[expose] def Message.flowAmount {V : Type*} (m : Message V) : ℤ :=
  match m.payload with
  | .flow a => a
  | .capOffset _ => 0

/-- Capacity offset carried by a message (`0` for flow messages). -/
@[expose] def Message.capOffsetAmount {V : Type*} (m : Message V) : ℤ :=
  match m.payload with
  | .flow _ => 0
  | .capOffset d => d

@[simp]
theorem Message.flowAmount_flow {V : Type*} (u : V) (a : ℤ) (hp hn : ℕ∞) :
    (Message.mk u (.flow a) hp hn).flowAmount = a := by
  rfl

@[simp]
theorem Message.flowAmount_capOffset {V : Type*} (u : V) (d : ℤ) (hp hn : ℕ∞) :
    (Message.mk u (.capOffset d) hp hn).flowAmount = 0 := by
  rfl

@[simp]
theorem Message.capOffsetAmount_flow {V : Type*} (u : V) (a : ℤ) (hp hn : ℕ∞) :
    (Message.mk u (.flow a) hp hn).capOffsetAmount = 0 := by
  rfl

@[simp]
theorem Message.capOffsetAmount_capOffset {V : Type*} (u : V) (d : ℤ) (hp hn : ℕ∞) :
    (Message.mk u (.capOffset d) hp hn).capOffsetAmount = d := by
  rfl

/-- Global configuration of the asynchronous, shared-nothing, vertex-centric system
(`main.tex:180-203`, Section 3). -/
@[ext]
structure AsyncConfig (V : Type*) where
  /-- Source vertex. -/
  s : V
  /-- Sink vertex. -/
  t : V
  /-- Current dynamic graph edge capacities. -/
  cap : V → V → ℕ
  /-- Shared-nothing per-vertex local states. -/
  verts : V → VertexState V
  /-- Directed FIFO message queues `queues u v` from sender `u` to receiver `v`. -/
  queues : V → V → List (Message V)

namespace AsyncConfig

variable {V : Type*}

/-- Current dynamic flow network extracted from `cfg`. -/
@[expose] def toNetwork (cfg : AsyncConfig V) : Network V :=
  ⟨cfg.cap, cfg.s, cfg.t⟩

@[simp]
theorem toNetwork_s (cfg : AsyncConfig V) : cfg.toNetwork.s = cfg.s := by
  rfl

@[simp]
theorem toNetwork_t (cfg : AsyncConfig V) : cfg.toNetwork.t = cfg.t := by
  rfl

@[simp]
theorem toNetwork_cap (cfg : AsyncConfig V) : cfg.toNetwork.cap = cfg.cap := by
  rfl

/-- Effective capacity of `(u, v)` ignoring self-loops, edges into `s`, and edges out of `t`
(`main.tex:397,408`). -/
def effCap [DecidableEq V] (cfg : AsyncConfig V) (u v : V) : ℕ :=
  (effectiveNetwork cfg.toNetwork).cap u v

/-- Evaluation of `effCap`. -/
theorem effCap_eq [DecidableEq V] (cfg : AsyncConfig V) (u v : V) :
    cfg.effCap u v = if IsIgnoredEdge cfg.toNetwork u v then 0 else cfg.cap u v :=
  effectiveNetwork_cap cfg.toNetwork u v

/-- Total in-flight signed flow currently queued on channel `(u, v)`. -/
def inFlightFlow (cfg : AsyncConfig V) (u v : V) : ℤ :=
  ((cfg.queues u v).map Message.flowAmount).sum

/-- Total in-flight signed capacity offset currently queued on channel `(u, v)`. -/
def inFlightCap (cfg : AsyncConfig V) (u v : V) : ℤ :=
  ((cfg.queues u v).map Message.capOffsetAmount).sum

/-- Evaluation of `inFlightFlow`. -/
theorem inFlightFlow_eq (cfg : AsyncConfig V) (u v : V) :
    cfg.inFlightFlow u v = ((cfg.queues u v).map Message.flowAmount).sum := by
  rfl

/-- Evaluation of `inFlightCap`. -/
theorem inFlightCap_eq (cfg : AsyncConfig V) (u v : V) :
    cfg.inFlightCap u v = ((cfg.queues u v).map Message.capOffsetAmount).sum := by
  rfl

/-- Append a message from `u` to `w` carrying `u`'s current heights (`main.tex:290`). -/
@[expose] def sendMsg [DecidableEq V] (cfg : AsyncConfig V) (u w : V) (p : MessagePayload) :
    AsyncConfig V where
  s := cfg.s
  t := cfg.t
  cap := cfg.cap
  verts := cfg.verts
  queues x y :=
    if x = u ∧ y = w then
      cfg.queues x y ++ [⟨u, p, (cfg.verts u).heightPos, (cfg.verts u).heightNeg⟩]
    else cfg.queues x y

/-- Broadcast `u`'s current heights via `0`-flow messages to all other vertices
(`main.tex:369-379`, Algorithm 7 `broadcastHeightIfNeeded`). -/
@[expose] def broadcastHeights [DecidableEq V] (cfg : AsyncConfig V) (u : V) : AsyncConfig V where
  s := cfg.s
  t := cfg.t
  cap := cfg.cap
  verts := cfg.verts
  queues x y :=
    if x = u ∧ y ≠ u then
      cfg.queues x y ++ [⟨u, .flow 0, (cfg.verts u).heightPos, (cfg.verts u).heightNeg⟩]
    else cfg.queues x y

/-- Initial empty-graph configuration (`main.tex:193,271,476`), parameterized by the initial
height `h0` assigned to normal vertices (`0` in baseline Algorithm 1 or `⊤` under Section 4.6
Initial Height optimization). -/
@[expose] def initConfig [Fintype V] [DecidableEq V] (s t : V) (h0 : ℕ∞) : AsyncConfig V where
  s := s
  t := t
  cap _ _ := 0
  verts v :=
    { vType := if v = s then .source else if v = t then .sink else .normal
      excess := 0
      heightPos := if v = t then 0 else if v = s then (Fintype.card V : ℕ∞) else h0
      heightNeg := if v = s then 0 else if v = t then (Fintype.card V : ℕ∞) else h0
      resCapOut := fun _ => 0
      nbrHeightPos := fun w => if w = t then 0 else if w = s then (Fintype.card V : ℕ∞) else h0
      nbrHeightNeg := fun w => if w = s then 0 else if w = t then (Fintype.card V : ℕ∞) else h0
      resCapIn := fun _ => 0 }
  queues _ _ := []

/-- Update vertex `v`'s state in `cfg`. -/
@[expose] def updateVert [DecidableEq V] (cfg : AsyncConfig V) (v : V) (st : VertexState V) :
    AsyncConfig V where
  s := cfg.s
  t := cfg.t
  cap := cfg.cap
  verts := Function.update cfg.verts v st
  queues := cfg.queues

end AsyncConfig

end DataModel

section DistributedOperations

variable {V : Type*}

/-- Send signed flow `amount` from `v` to `w` (`v ≠ w`), updating `v`'s local excess and residual
capacities and enqueuing a flow message on channel `(v, w)` (`main.tex:314-318,455-459`). -/
@[expose] def execSendFlow [DecidableEq V] (cfg : AsyncConfig V) (v w : V) (amount : ℤ) :
    AsyncConfig V :=
  if v = w ∨ amount = 0 then cfg
  else
    let st := cfg.verts v
    let st' : VertexState V :=
      { st with
        excess := st.excess - amount
        resCapOut := Function.update st.resCapOut w (st.resCapOut w - amount)
        resCapIn := Function.update st.resCapIn w (st.resCapIn w + amount) }
    (cfg.updateVert v st').sendMsg v w (.flow amount)

/-- **Algorithm 3 (`push`)** (`main.tex:308-319`):
Attempts to push positive excess downhill in `heightPos` or negative excess downhill in
`heightNeg` from `v` to `w`. -/
@[expose] noncomputable def execPush [DecidableEq V] (cfg : AsyncConfig V) (v w : V) :
    AsyncConfig V :=
  let st := cfg.verts v
  let amount : ℤ :=
    if 0 < st.excess ∧ st.nbrHeightPos w < st.heightPos then
      min st.excess (max (st.resCapOut w) 0)
    else if st.excess < 0 ∧ st.nbrHeightNeg w < st.heightNeg then
      -min (-st.excess) (max (st.resCapIn w) 0)
    else 0
  execSendFlow cfg v w amount

/-- **Algorithm 4 (`liftPos`)** (`main.tex:327-335`):
Lifts a normal vertex `v` with positive excess to `1 + min { nbrHeightPos[w] | resCapOut[w] > 0 }`
and broadcasts the new height. -/
@[expose] noncomputable def execLiftPos [Fintype V] [DecidableEq V] (cfg : AsyncConfig V) (v : V) :
    AsyncConfig V :=
  let st := cfg.verts v
  if st.vType = .normal ∧ 0 < st.excess then
    let newH := (Finset.univ.filter (fun w => 0 < st.resCapOut w)).inf st.nbrHeightPos + 1
    let st' : VertexState V := { st with heightPos := newH }
    (cfg.updateVert v st').broadcastHeights v
  else cfg

/-- **Algorithm 4 (`liftNeg`)** (`main.tex:325-335`):
Lifts a normal vertex `v` with negative excess to `1 + min { nbrHeightNeg[w] | resCapIn[w] > 0 }`
and broadcasts the new height. -/
@[expose] noncomputable def execLiftNeg [Fintype V] [DecidableEq V] (cfg : AsyncConfig V) (v : V) :
    AsyncConfig V :=
  let st := cfg.verts v
  if st.vType = .normal ∧ st.excess < 0 then
    let newH := (Finset.univ.filter (fun w => 0 < st.resCapIn w)).inf st.nbrHeightNeg + 1
    let st' : VertexState V := { st with heightNeg := newH }
    (cfg.updateVert v st').broadcastHeights v
  else cfg

/-- **Algorithm 6 (`restoreHeightInvariant`)** (`main.tex:356-366`):
First executes `push(v, w)`; if `v` is normal, lowers `heightPos` and `heightNeg` as needed to
restore Invariant 2b and the negative-height invariant with neighbor `w`, then broadcasts. -/
@[expose] noncomputable def execRestoreHeight [DecidableEq V] (cfg : AsyncConfig V) (v w : V) :
    AsyncConfig V :=
  let cfg1 := execPush cfg v w
  let st := cfg1.verts v
  if st.vType = .normal then
    let hp' := if 0 < st.resCapOut w then min st.heightPos (st.nbrHeightPos w + 1) else st.heightPos
    let hn' := if 0 < st.resCapIn w then min st.heightNeg (st.nbrHeightNeg w + 1) else st.heightNeg
    let st' : VertexState V := { st with heightPos := hp', heightNeg := hn' }
    (cfg1.updateVert v st').broadcastHeights v
  else cfg1

/-- **Algorithm 8 (`OnNewMaxVertexCount`)** (`main.tex:385-393`):
Updates `s.heightPos` or `t.heightNeg` to `newCount` (when `newCount ≥ |V|`) and broadcasts. -/
@[expose] def execNewMaxVertexCount [Fintype V] [DecidableEq V] (cfg : AsyncConfig V) (v : V)
    (newCount : ℕ) : AsyncConfig V :=
  if Fintype.card V ≤ newCount then
    let st := cfg.verts v
    match st.vType with
    | .source =>
        (cfg.updateVert v { st with heightPos := (newCount : ℕ∞) }).broadcastHeights v
    | .sink =>
        (cfg.updateVert v { st with heightNeg := (newCount : ℕ∞) }).broadcastHeights v
    | .normal => cfg
  else cfg

/-- **Algorithm 9 (`onEdgeChanged`, capacity update & offset dispatch)** (`main.tex:407-424`):
Updates `cap(v, w)` to `newCap`. Self-loops, edges into `s`, and edges out of `t` are ignored;
otherwise `v.resCapOut[w]` (and `s.excess` when `v = s`) shifts by `delta = newCap - oldCap` and
a `capOffset delta` message is enqueued on channel `(v, w)`. -/
@[expose] def execEdgeChanged [DecidableEq V] (cfg : AsyncConfig V) (v w : V) (newCap : ℕ) :
    AsyncConfig V :=
  let delta : ℤ := (newCap : ℤ) - (cfg.cap v w : ℤ)
  let cap' : V → V → ℕ := fun x y => if x = v ∧ y = w then newCap else cfg.cap x y
  if IsIgnoredEdge cfg.toNetwork v w then
    { cfg with cap := cap' }
  else
    let st := cfg.verts v
    let st' : VertexState V :=
      { st with
        excess := if st.vType = .source then st.excess + delta else st.excess
        resCapOut := Function.update st.resCapOut w (st.resCapOut w + delta) }
    let cfg1 : AsyncConfig V :=
      { cfg with cap := cap', verts := Function.update cfg.verts v st' }
    cfg1.sendMsg v w (.capOffset delta)

/-- First stage of **Algorithm 10 (`onMessageReceived`)** (`main.tex:439-453`):
Pops the head message `m` from FIFO channel `(w, v)` (`w ≠ v`), updates `v`'s cached neighbor
heights for `w`, and applies either the capacity offset or the signed flow transfer `m.Flow`. -/
@[expose] def execDeliverHead [DecidableEq V] (cfg : AsyncConfig V) (w v : V) : AsyncConfig V :=
  if w = v then cfg
  else
    match cfg.queues w v with
    | [] => cfg
    | m :: rest =>
        let st := cfg.verts v
        let st1 : VertexState V :=
          match m.payload with
          | .capOffset d =>
              { st with
                nbrHeightPos := Function.update st.nbrHeightPos w m.heightPos
                nbrHeightNeg := Function.update st.nbrHeightNeg w m.heightNeg
                resCapIn := Function.update st.resCapIn w (st.resCapIn w + d) }
          | .flow amt =>
              { st with
                nbrHeightPos := Function.update st.nbrHeightPos w m.heightPos
                nbrHeightNeg := Function.update st.nbrHeightNeg w m.heightNeg
                resCapOut := Function.update st.resCapOut w (st.resCapOut w + amt)
                resCapIn := Function.update st.resCapIn w (st.resCapIn w - amt)
                excess := st.excess + amt }
        { cfg with
          verts := Function.update cfg.verts v st1
          queues := fun x y => if x = w ∧ y = v then rest else cfg.queues x y }

/-- Second stage of **Algorithm 10** (`main.tex:252,454-459`):
If `v.resCapIn[w] < 0`, forces `v` to send `flow = -v.resCapIn[w]` units of flow back to `w`,
restoring `v.resCapIn[w] = 0`. -/
@[expose] def execForceReturn [DecidableEq V] (cfg : AsyncConfig V) (v w : V) : AsyncConfig V :=
  let r := (cfg.verts v).resCapIn w
  if r < 0 then execSendFlow cfg v w (-r) else cfg

/-- Third stage of **Algorithm 10** (`main.tex:260,463-464`):
If a normal vertex `v` ends up with negative excess `e(v) < 0`, sets `v.heightPos = 0` and
broadcasts the height update. -/
@[expose] def execZeroHeightIfDeficit [DecidableEq V] (cfg : AsyncConfig V) (v : V) :
    AsyncConfig V :=
  let st := cfg.verts v
  if st.vType = .normal ∧ st.excess < 0 then
    (cfg.updateVert v { st with heightPos := 0 }).broadcastHeights v
  else cfg

/-- Full **Algorithm 10 (`onMessageReceived`)** (`main.tex:439-467`):
Delivers the head message on FIFO channel `(w, v)`, forces reverse flow if `v.resCapIn[w] < 0`,
restores height invariants with `w`, and sets `v.heightPos = 0` if `v` is normal with negative
excess. -/
@[expose] noncomputable def execReceiveMessage [DecidableEq V] (cfg : AsyncConfig V) (w v : V) :
    AsyncConfig V :=
  let cfg1 := execDeliverHead cfg w v
  let cfg2 := execForceReturn cfg1 v w
  let cfg3 := execRestoreHeight cfg2 v w
  execZeroHeightIfDeficit cfg3 v

/-- Single atomic transition of the asynchronous distributed dynamic max-flow protocol
(`main.tex:186-203,305-468`). -/
inductive AsyncStep [Fintype V] [DecidableEq V] : AsyncConfig V → AsyncConfig V → Prop
  /-- Local push from `v` to `w` (Algorithm 3). -/
  | push (cfg : AsyncConfig V) (v w : V) : AsyncStep cfg (execPush cfg v w)
  /-- Local positive lift at `v` (Algorithm 4). -/
  | liftPos (cfg : AsyncConfig V) (v : V) : AsyncStep cfg (execLiftPos cfg v)
  /-- Local negative lift at `v` (Algorithm 4). -/
  | liftNeg (cfg : AsyncConfig V) (v : V) : AsyncStep cfg (execLiftNeg cfg v)
  /-- Local height invariant restoration at `v` against `w` (Algorithm 6). -/
  | restoreHeight (cfg : AsyncConfig V) (v w : V) : AsyncStep cfg (execRestoreHeight cfg v w)
  /-- Height broadcast from `v` (Algorithm 7). -/
  | broadcast (cfg : AsyncConfig V) (v : V) : AsyncStep cfg (cfg.broadcastHeights v)
  /-- New historical/projected maximum vertex count update (Algorithm 8). -/
  | newMaxVertexCount (cfg : AsyncConfig V) (v : V) (newCount : ℕ) :
      AsyncStep cfg (execNewMaxVertexCount cfg v newCount)
  /-- Dynamic edge addition, deletion, or capacity modification (Algorithm 9). -/
  | edgeChanged (cfg : AsyncConfig V) (v w : V) (newCap : ℕ) :
      AsyncStep cfg (execEdgeChanged cfg v w newCap)
  /-- Asynchronous FIFO message delivery and handling (Algorithm 10). -/
  | receiveMessage (cfg : AsyncConfig V) (w v : V) :
      AsyncStep cfg (execReceiveMessage cfg w v)

/-- Multi-step asynchronous execution relation (reflexive transitive closure of `AsyncStep`). -/
def AsyncReachable [Fintype V] [DecidableEq V] (cfg₁ cfg₂ : AsyncConfig V) : Prop :=
  Relation.ReflTransGen AsyncStep cfg₁ cfg₂

/-- Reflexivity of `AsyncReachable`. -/
theorem AsyncReachable.refl [Fintype V] [DecidableEq V] (cfg : AsyncConfig V) :
    AsyncReachable cfg cfg :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion into `AsyncReachable`. -/
theorem AsyncReachable.single [Fintype V] [DecidableEq V] {cfg₁ cfg₂ : AsyncConfig V}
    (h : AsyncStep cfg₁ cfg₂) : AsyncReachable cfg₁ cfg₂ :=
  Relation.ReflTransGen.single h

/-- Append a single `AsyncStep` to an `AsyncReachable` execution. -/
theorem AsyncReachable.tail [Fintype V] [DecidableEq V] {cfg₁ cfg₂ cfg₃ : AsyncConfig V}
    (h : AsyncReachable cfg₁ cfg₂) (hs : AsyncStep cfg₂ cfg₃) : AsyncReachable cfg₁ cfg₃ :=
  Relation.ReflTransGen.tail h hs

/-- Transitivity of `AsyncReachable`. -/
theorem AsyncReachable.trans [Fintype V] [DecidableEq V] {cfg₁ cfg₂ cfg₃ : AsyncConfig V}
    (h₁ : AsyncReachable cfg₁ cfg₂) (h₂ : AsyncReachable cfg₂ cfg₃) : AsyncReachable cfg₁ cfg₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `execPush` sends positive flow when excess is positive and `v`'s height exceeds `w`'s. -/
theorem execPush_pos_eq [DecidableEq V] (cfg : AsyncConfig V) (v w : V)
    (hex : 0 < (cfg.verts v).excess)
    (hgt : (cfg.verts v).nbrHeightPos w < (cfg.verts v).heightPos) :
    execPush cfg v w =
      execSendFlow cfg v w (min (cfg.verts v).excess (max ((cfg.verts v).resCapOut w) 0)) := by
  unfold execPush; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hex, hgt⟩)]

/-- `execPush` sends negative flow when excess is negative and `v`'s negative height exceeds
`w`'s. -/
theorem execPush_neg_eq [DecidableEq V] (cfg : AsyncConfig V) (v w : V)
    (hex : (cfg.verts v).excess < 0)
    (hgt : (cfg.verts v).nbrHeightNeg w < (cfg.verts v).heightNeg) :
    execPush cfg v w =
      execSendFlow cfg v w (-min (-(cfg.verts v).excess) (max ((cfg.verts v).resCapIn w) 0)) := by
  unfold execPush; dsimp only
  have hnot :
      ¬ (0 < (cfg.verts v).excess ∧ (cfg.verts v).nbrHeightPos w < (cfg.verts v).heightPos) :=
    fun h => by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_true ⟨hex, hgt⟩)]

/-- `execPush` is a no-op when neither positive nor negative push preconditions hold. -/
theorem execPush_noop [DecidableEq V] (cfg : AsyncConfig V) (v w : V)
    (hpos : 0 < (cfg.verts v).excess → ¬ (cfg.verts v).nbrHeightPos w < (cfg.verts v).heightPos)
    (hneg : (cfg.verts v).excess < 0 → ¬ (cfg.verts v).nbrHeightNeg w < (cfg.verts v).heightNeg) :
    execPush cfg v w = cfg := by
  unfold execPush; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hpos h.1 h.2),
    ite_eq_right_of_eq_false _ _ (eq_false fun h => hneg h.1 h.2)]
  simp [execSendFlow]

/-- Explicit update form of `execLiftPos` on an active normal vertex. -/
theorem execLiftPos_eq [Fintype V] [DecidableEq V] (cfg : AsyncConfig V) (v : V) (m : ℕ∞)
    (hnorm : (cfg.verts v).vType = .normal) (hpos : 0 < (cfg.verts v).excess)
    (hinf : (Finset.univ.filter (fun w => 0 < (cfg.verts v).resCapOut w)).inf
      (cfg.verts v).nbrHeightPos = m) :
    execLiftPos cfg v =
      (cfg.updateVert v { cfg.verts v with heightPos := m + 1 }).broadcastHeights v := by
  unfold execLiftPos; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnorm, hpos⟩), hinf]

/-- Explicit update form of `execLiftNeg` on a deficit normal vertex. -/
theorem execLiftNeg_eq [Fintype V] [DecidableEq V] (cfg : AsyncConfig V) (v : V) (m : ℕ∞)
    (hnorm : (cfg.verts v).vType = .normal) (hneg : (cfg.verts v).excess < 0)
    (hinf : (Finset.univ.filter (fun w => 0 < (cfg.verts v).resCapIn w)).inf
      (cfg.verts v).nbrHeightNeg = m) :
    execLiftNeg cfg v =
      (cfg.updateVert v { cfg.verts v with heightNeg := m + 1 }).broadcastHeights v := by
  unfold execLiftNeg; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnorm, hneg⟩), hinf]

/-- `execRestoreHeight` only broadcasts when `push` is a no-op and local height invariants hold. -/
theorem execRestoreHeight_normal_noop [DecidableEq V] (cfg : AsyncConfig V) (v w : V)
    (hp : execPush cfg v w = cfg) (hnorm : (cfg.verts v).vType = .normal)
    (hpos : 0 < (cfg.verts v).resCapOut w →
      (cfg.verts v).heightPos ≤ (cfg.verts v).nbrHeightPos w + 1)
    (hneg : 0 < (cfg.verts v).resCapIn w →
      (cfg.verts v).heightNeg ≤ (cfg.verts v).nbrHeightNeg w + 1) :
    execRestoreHeight cfg v w = cfg.broadcastHeights v := by
  unfold execRestoreHeight; dsimp only; rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnorm)]
  have h1 : (if 0 < (cfg.verts v).resCapOut w then
      min (cfg.verts v).heightPos ((cfg.verts v).nbrHeightPos w + 1)
    else (cfg.verts v).heightPos) = (cfg.verts v).heightPos := by
    by_cases hrc : 0 < (cfg.verts v).resCapOut w
    · simp only [hrc, ↓reduceIte]; exact min_eq_left (hpos hrc)
    · simp only [hrc, ↓reduceIte]
  have h2 : (if 0 < (cfg.verts v).resCapIn w then
      min (cfg.verts v).heightNeg ((cfg.verts v).nbrHeightNeg w + 1)
    else (cfg.verts v).heightNeg) = (cfg.verts v).heightNeg := by
    by_cases hrc : 0 < (cfg.verts v).resCapIn w
    · simp only [hrc, ↓reduceIte]; exact min_eq_left (hneg hrc)
    · simp only [hrc, ↓reduceIte]
  rw [h1, h2]
  exact congrArg (fun c : AsyncConfig V => c.broadcastHeights v)
    (by ext <;> simp [AsyncConfig.updateVert])

/-- `execRestoreHeight` reduces to `execPush` at terminal vertices. -/
theorem execRestoreHeight_nonnormal [DecidableEq V] (cfg : AsyncConfig V) (v w : V)
    (hnn : ((execPush cfg v w).verts v).vType ≠ .normal) :
    execRestoreHeight cfg v w = execPush cfg v w := by
  unfold execRestoreHeight; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false hnn)]

/-- `execForceReturn` is a no-op when `v.resCapIn w ≥ 0`. -/
theorem execForceReturn_of_nonneg [DecidableEq V] (cfg : AsyncConfig V) (v w : V)
    (hres : 0 ≤ (cfg.verts v).resCapIn w) : execForceReturn cfg v w = cfg := by
  unfold execForceReturn; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- `execZeroHeightIfDeficit` resets `heightPos` to `0` and broadcasts on a deficit normal
vertex. -/
theorem execZeroHeightIfDeficit_of_cond [DecidableEq V] (cfg : AsyncConfig V) (v : V)
    (hnorm : (cfg.verts v).vType = .normal) (hneg : (cfg.verts v).excess < 0) :
    execZeroHeightIfDeficit cfg v =
      (cfg.updateVert v { cfg.verts v with heightPos := 0 }).broadcastHeights v := by
  unfold execZeroHeightIfDeficit; dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnorm, hneg⟩)]

/-- `execZeroHeightIfDeficit` is a no-op when `v` is non-normal or has non-negative excess. -/
theorem execZeroHeightIfDeficit_of_not [DecidableEq V] (cfg : AsyncConfig V) (v : V)
    (hnot : ¬ ((cfg.verts v).vType = .normal ∧ (cfg.verts v).excess < 0)) :
    execZeroHeightIfDeficit cfg v = cfg := by
  unfold execZeroHeightIfDeficit; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- Compositional characterization of `execReceiveMessage`. -/
theorem execReceiveMessage_eq [DecidableEq V] (cfg : AsyncConfig V) (w v : V) :
    execReceiveMessage cfg w v =
      execZeroHeightIfDeficit
        (execRestoreHeight (execForceReturn (execDeliverHead cfg w v) v w) v w) v := by
  rfl

private theorem update_field_eq {α : Type*} [DecidableEq V] (verts : V → VertexState V) (u : V)
    (st' : VertexState V) (f : VertexState V → α) (hf : f st' = f (verts u)) (x : V) :
    f (Function.update verts u st' x) = f (verts x) := by
  by_cases hx : x = u <;> simp [hx, hf]

private theorem update_entry_eq {α : Type*} [DecidableEq V] (verts : V → VertexState V) (v w : V)
    (st' : VertexState V) (f : VertexState V → V → α) (a : α)
    (hf : f st' = Function.update (f (verts v)) w a) (x y : V) :
    f (Function.update verts v st' x) y = if x = v ∧ y = w then a else f (verts x) y := by
  by_cases hx : x = v
  · subst hx; simp only [Function.update_self, hf, true_and]
    by_cases hy : y = w <;> simp [hy]
  · simp [hx]

private theorem update_entry_add_eq [DecidableEq V] (verts : V → VertexState V) (v w : V)
    (st' : VertexState V) (f : VertexState V → V → ℤ) (d : ℤ)
    (hf : f st' = Function.update (f (verts v)) w (f (verts v) w + d)) (x y : V) :
    f (Function.update verts v st' x) y = f (verts x) y + if x = v ∧ y = w then d else 0 := by
  rw [update_entry_eq verts v w st' f _ hf x y]
  split_ifs with h
  · rw [h.1, h.2]
  · ring

end DistributedOperations

section DistributedInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Global Distributed Invariant `AsyncInv`** preserved across arbitrary concurrent topology
updates, local operations, and FIFO message deliveries:
1. Vertex types accurately classify `s`, `t`, and normal vertices (`s ≠ t`).
2. Terminal height bounds: `t.heightPos = 0`, `s.heightPos ≥ |V|`, `s.heightNeg = 0`,
   `t.heightNeg ≥ |V|`.
3. Diagonal hygiene: zero self-loop residual capacities and empty self-channels.
4. Residual-capacity sum conservation:
   `u.resCapOut v + u.resCapIn v = effCap u v + effCap v u - inFlightCap v u`.
5. Cross-vertex residual-capacity accounting:
   `u.resCapOut v - inFlightCap u v + inFlightFlow u v + inFlightFlow v u = v.resCapIn u`.
6. Excess accounting: `u.excess = ∑ w, (u.resCapOut w - effCap u w)` for `u ≠ s`, and
   `s.excess = ∑ w, s.resCapOut w` (`main.tex:401`).
7. FIFO height-view freshness: every channel `(w, v)` (`w ≠ v`) has its latest heights matching
   `w`'s current heights (either in `v`'s cache when empty, or on the tail message). -/
structure AsyncInv (cfg : AsyncConfig V) : Prop where
  /-- Source and sink are distinct. -/
  s_ne_t : cfg.s ≠ cfg.t
  /-- Vertex types match `s`, `t`, and normal vertices. -/
  vType_spec : ∀ v, (cfg.verts v).vType =
    if v = cfg.s then .source else if v = cfg.t then .sink else .normal
  /-- Sink positive height is `0`. -/
  sink_heightPos : (cfg.verts cfg.t).heightPos = 0
  /-- Source positive height is at least `|V|`. -/
  source_heightPos : (Fintype.card V : ℕ∞) ≤ (cfg.verts cfg.s).heightPos
  /-- Source negative height is `0`. -/
  source_heightNeg : (cfg.verts cfg.s).heightNeg = 0
  /-- Sink negative height is at least `|V|`. -/
  sink_heightNeg : (Fintype.card V : ℕ∞) ≤ (cfg.verts cfg.t).heightNeg
  /-- Diagonal residual capacities and self-queues vanish. -/
  diag_zero : ∀ u, (cfg.verts u).resCapOut u = 0 ∧ (cfg.verts u).resCapIn u = 0 ∧
    cfg.queues u u = []
  /-- Local residual-capacity sum conservation on all distinct pairs. -/
  resCap_sum : ∀ u v, u ≠ v →
    (cfg.verts u).resCapOut v + (cfg.verts u).resCapIn v =
      (cfg.effCap u v : ℤ) + (cfg.effCap v u : ℤ) - cfg.inFlightCap v u
  /-- Cross-vertex residual-capacity consistency accounting for in-flight messages. -/
  cross_resCap : ∀ u v, u ≠ v →
    (cfg.verts u).resCapOut v - cfg.inFlightCap u v +
        cfg.inFlightFlow u v + cfg.inFlightFlow v u =
      (cfg.verts v).resCapIn u
  /-- Excess accounting at every non-source vertex. -/
  excess_non_source : ∀ u, u ≠ cfg.s →
    (cfg.verts u).excess = ∑ w, ((cfg.verts u).resCapOut w - (cfg.effCap u w : ℤ))
  /-- Excess accounting at the source (`main.tex:401`). -/
  excess_source :
    (cfg.verts cfg.s).excess = ∑ w, (cfg.verts cfg.s).resCapOut w
  /-- FIFO height-view freshness across every channel `(w, v)` (`w ≠ v`). -/
  fifo_heights : ∀ w v, w ≠ v →
    match (cfg.queues w v).getLast? with
    | none =>
        (cfg.verts v).nbrHeightPos w = (cfg.verts w).heightPos ∧
          (cfg.verts v).nbrHeightNeg w = (cfg.verts w).heightNeg
    | some m =>
        m.heightPos = (cfg.verts w).heightPos ∧ m.heightNeg = (cfg.verts w).heightNeg

/-- **Source Saturation Sufficiency** (`main.tex:401`, Section 4.5 `onEdgeChanged`):
Under `AsyncInv`, whenever the source's outgoing residual capacities are non-negative, the source
has sufficient excess to saturate every outgoing edge (`s.resCapOut w ≤ s.excess`). -/
theorem source_excess_ge_resCapOut {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (hnonneg : ∀ w, 0 ≤ (cfg.verts cfg.s).resCapOut w) (w : V) :
    (cfg.verts cfg.s).resCapOut w ≤ (cfg.verts cfg.s).excess := by
  rw [hInv.excess_source]
  exact Finset.single_le_sum (fun x _ => hnonneg x) (Finset.mem_univ w)

/-- The initial empty-graph configuration satisfies `AsyncInv` whenever `s ≠ t`
(`main.tex:193,271,476`). -/
theorem asyncInv_init {s t : V} (hst : s ≠ t) (h0 : ℕ∞) :
    AsyncInv (AsyncConfig.initConfig s t h0) := by
  refine ⟨hst, fun v => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [AsyncConfig.initConfig]
  · simp [AsyncConfig.initConfig, hst]
  · simp [AsyncConfig.initConfig]
  · simp [AsyncConfig.initConfig, hst.symm]
  · intro u; simp [AsyncConfig.initConfig]
  · intro u v _; simp [AsyncConfig.initConfig, AsyncConfig.effCap_eq, AsyncConfig.inFlightCap_eq]
  · intro u v _
    simp [AsyncConfig.initConfig, AsyncConfig.inFlightCap_eq, AsyncConfig.inFlightFlow_eq]
  · intro u _; simp [AsyncConfig.initConfig, AsyncConfig.effCap_eq]
  · simp [AsyncConfig.initConfig]
  · intro w v _; simp [AsyncConfig.initConfig]

private theorem normal_ne_terminals {cfg : AsyncConfig V} (hInv : AsyncInv cfg) {v : V}
    (hv : (cfg.verts v).vType = .normal) : v ≠ cfg.s ∧ v ≠ cfg.t := by
  have hspec := hInv.vType_spec v
  rw [hv] at hspec
  refine ⟨?_, ?_⟩
  · intro h; subst h; simp at hspec
  · intro h; subst h
    have hts : cfg.t ≠ cfg.s := hInv.s_ne_t.symm
    simp [hts] at hspec

private theorem fifo_heights_of_send {cfg cfg' : AsyncConfig V} (hInv : AsyncInv cfg)
    (v w : V) (p : MessagePayload)
    (hhp : ∀ x, (cfg'.verts x).heightPos = (cfg.verts x).heightPos)
    (hhn : ∀ x, (cfg'.verts x).heightNeg = (cfg.verts x).heightNeg)
    (hnp : ∀ x y, (cfg'.verts x).nbrHeightPos y = (cfg.verts x).nbrHeightPos y)
    (hnn : ∀ x y, (cfg'.verts x).nbrHeightNeg y = (cfg.verts x).nbrHeightNeg y)
    (hq : ∀ x y, cfg'.queues x y =
      if x = v ∧ y = w then
        cfg.queues x y ++ [⟨v, p, (cfg.verts v).heightPos, (cfg.verts v).heightNeg⟩]
      else cfg.queues x y) :
    ∀ x y, x ≠ y →
      match (cfg'.queues x y).getLast? with
      | none =>
          (cfg'.verts y).nbrHeightPos x = (cfg'.verts x).heightPos ∧
            (cfg'.verts y).nbrHeightNeg x = (cfg'.verts x).heightNeg
      | some m =>
          m.heightPos = (cfg'.verts x).heightPos ∧ m.heightNeg = (cfg'.verts x).heightNeg := by
  intro x y hxy
  rw [hq]
  by_cases h1 : x = v ∧ y = w
  · rw [h1.1, h1.2]
    simp only [and_self, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rw [hhp, hhn]
    exact ⟨rfl, rfl⟩
  · simp only [h1, ↓reduceIte]
    have hf := hInv.fifo_heights x y hxy
    cases hlast : (cfg.queues x y).getLast? with
    | none =>
        rw [hlast] at hf
        rw [hnp, hnn, hhp, hhn]
        exact hf
    | some m =>
        rw [hlast] at hf
        rw [hhp, hhn]
        exact hf

private theorem fifo_heights_of_pop {cfg cfg' : AsyncConfig V} (hInv : AsyncInv cfg)
    {w v : V} (hwv : w ≠ v) {m : Message V} {rest : List (Message V)}
    (hq_old : cfg.queues w v = m :: rest)
    (hhp : ∀ x, (cfg'.verts x).heightPos = (cfg.verts x).heightPos)
    (hhn : ∀ x, (cfg'.verts x).heightNeg = (cfg.verts x).heightNeg)
    (hnp : ∀ x y, (cfg'.verts x).nbrHeightPos y =
      if x = v ∧ y = w then m.heightPos else (cfg.verts x).nbrHeightPos y)
    (hnn : ∀ x y, (cfg'.verts x).nbrHeightNeg y =
      if x = v ∧ y = w then m.heightNeg else (cfg.verts x).nbrHeightNeg y)
    (hq : ∀ x y, cfg'.queues x y = if x = w ∧ y = v then rest else cfg.queues x y) :
    ∀ x y, x ≠ y →
      match (cfg'.queues x y).getLast? with
      | none =>
          (cfg'.verts y).nbrHeightPos x = (cfg'.verts x).heightPos ∧
            (cfg'.verts y).nbrHeightNeg x = (cfg'.verts x).heightNeg
      | some m' =>
          m'.heightPos = (cfg'.verts x).heightPos ∧ m'.heightNeg = (cfg'.verts x).heightNeg := by
  intro x y hxy
  rw [hq]
  by_cases h1 : x = w ∧ y = v
  · rw [h1.1, h1.2]
    simp only [and_self, ↓reduceIte, hhp, hhn]
    have hf := hInv.fifo_heights w v hwv
    rw [hq_old] at hf
    cases rest with
    | nil =>
        simp only [List.getLast?_singleton] at hf
        rw [hnp, hnn]
        simpa using hf
    | cons m2 rest2 =>
        simp only [List.getLast?_cons_cons] at hf
        exact hf
  · simp only [h1, ↓reduceIte, hhp, hhn]
    have hf := hInv.fifo_heights x y hxy
    cases hlast : (cfg.queues x y).getLast? with
    | none =>
        rw [hlast] at hf
        have h1' : ¬(y = v ∧ x = w) := fun h => h1 ⟨h.2, h.1⟩
        rw [hnp, hnn]
        simpa [h1'] using hf
    | some m' =>
        rw [hlast] at hf
        exact hf

private theorem broadcastHeights_preserves_asyncInv {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (u : V) : AsyncInv (cfg.broadcastHeights u) := by
  have hfl : ∀ x y, (cfg.broadcastHeights u).inFlightFlow x y = cfg.inFlightFlow x y := by
    intro x y; simp only [AsyncConfig.inFlightFlow_eq, AsyncConfig.broadcastHeights]
    split_ifs <;> simp
  have hcp : ∀ x y, (cfg.broadcastHeights u).inFlightCap x y = cfg.inFlightCap x y := by
    intro x y; simp only [AsyncConfig.inFlightCap_eq, AsyncConfig.broadcastHeights]
    split_ifs <;> simp
  refine ⟨hInv.s_ne_t, hInv.vType_spec, hInv.sink_heightPos, hInv.source_heightPos,
    hInv.source_heightNeg, hInv.sink_heightNeg, ?_, ?_, ?_, hInv.excess_non_source,
    hInv.excess_source, ?_⟩
  · intro x
    refine ⟨(hInv.diag_zero x).1, (hInv.diag_zero x).2.1, ?_⟩
    simp [AsyncConfig.broadcastHeights, (hInv.diag_zero x).2.2]
  · intro x y hxy; rw [hcp]; exact hInv.resCap_sum x y hxy
  · intro x y hxy; rw [hcp, hfl, hfl]; exact hInv.cross_resCap x y hxy
  · intro w v hwv
    by_cases hw : w = u
    · subst hw
      have hq : (cfg.broadcastHeights w).queues w v =
          cfg.queues w v ++ [⟨w, .flow 0, (cfg.verts w).heightPos, (cfg.verts w).heightNeg⟩] := by
        simp [AsyncConfig.broadcastHeights, hwv.symm]
      rw [hq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact ⟨rfl, rfl⟩
    · have hq : (cfg.broadcastHeights u).queues w v = cfg.queues w v := by
        simp [AsyncConfig.broadcastHeights, hw]
      rw [hq]; exact hInv.fifo_heights w v hwv

private theorem sum_ite_and (x v w : V) (d : ℤ) :
    (∑ y : V, if x = v ∧ y = w then d else 0) = if x = v then d else 0 := by
  by_cases hx : x = v <;> simp [hx]

private theorem updateHeights_broadcast_preserves_asyncInv {cfg : AsyncConfig V}
    (hInv : AsyncInv cfg) (u : V) (hp hn : ℕ∞)
    (hs_hp : u = cfg.s → (Fintype.card V : ℕ∞) ≤ hp)
    (ht_hp : u = cfg.t → hp = 0)
    (hs_hn : u = cfg.s → hn = 0)
    (ht_hn : u = cfg.t → (Fintype.card V : ℕ∞) ≤ hn) :
    AsyncInv ((cfg.updateVert u
      { cfg.verts u with heightPos := hp, heightNeg := hn }).broadcastHeights u) := by
  let st' : VertexState V := { cfg.verts u with heightPos := hp, heightNeg := hn }
  let cfg1 := cfg.updateVert u st'
  let cfg' := cfg1.broadcastHeights u
  change AsyncInv cfg'
  have hfl : ∀ x y, cfg'.inFlightFlow x y = cfg.inFlightFlow x y := by
    intro x y; simp only [AsyncConfig.inFlightFlow_eq, cfg', cfg1,
      AsyncConfig.broadcastHeights, AsyncConfig.updateVert]
    split_ifs <;> simp
  have hcp : ∀ x y, cfg'.inFlightCap x y = cfg.inFlightCap x y := by
    intro x y; simp only [AsyncConfig.inFlightCap_eq, cfg', cfg1,
      AsyncConfig.broadcastHeights, AsyncConfig.updateVert]
    split_ifs <;> simp
  have hvt : ∀ x, (cfg'.verts x).vType = (cfg.verts x).vType :=
    update_field_eq cfg.verts u st' (·.vType) rfl
  have hrco : ∀ x y, (cfg'.verts x).resCapOut y = (cfg.verts x).resCapOut y :=
    fun x y => update_field_eq cfg.verts u st' (fun s => s.resCapOut y) rfl x
  have hrci : ∀ x y, (cfg'.verts x).resCapIn y = (cfg.verts x).resCapIn y :=
    fun x y => update_field_eq cfg.verts u st' (fun s => s.resCapIn y) rfl x
  have hexc : ∀ x, (cfg'.verts x).excess = (cfg.verts x).excess :=
    update_field_eq cfg.verts u st' (·.excess) rfl
  have hnbrP : ∀ x y, (cfg'.verts x).nbrHeightPos y = (cfg.verts x).nbrHeightPos y :=
    fun x y => update_field_eq cfg.verts u st' (fun s => s.nbrHeightPos y) rfl x
  have hnbrN : ∀ x y, (cfg'.verts x).nbrHeightNeg y = (cfg.verts x).nbrHeightNeg y :=
    fun x y => update_field_eq cfg.verts u st' (fun s => s.nbrHeightNeg y) rfl x
  refine ⟨hInv.s_ne_t, fun x => by rw [hvt]; exact hInv.vType_spec x, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · change (Function.update cfg.verts u st' cfg.t).heightPos = 0
    by_cases htu : cfg.t = u
    · rw [htu, Function.update_self]; exact ht_hp htu.symm
    · rw [Function.update_of_ne htu]; exact hInv.sink_heightPos
  · change (Fintype.card V : ℕ∞) ≤ (Function.update cfg.verts u st' cfg.s).heightPos
    by_cases hsu : cfg.s = u
    · rw [hsu, Function.update_self]; exact hs_hp hsu.symm
    · rw [Function.update_of_ne hsu]; exact hInv.source_heightPos
  · change (Function.update cfg.verts u st' cfg.s).heightNeg = 0
    by_cases hsu : cfg.s = u
    · rw [hsu, Function.update_self]; exact hs_hn hsu.symm
    · rw [Function.update_of_ne hsu]; exact hInv.source_heightNeg
  · change (Fintype.card V : ℕ∞) ≤ (Function.update cfg.verts u st' cfg.t).heightNeg
    by_cases htu : cfg.t = u
    · rw [htu, Function.update_self]; exact ht_hn htu.symm
    · rw [Function.update_of_ne htu]; exact hInv.sink_heightNeg
  · intro x
    refine ⟨by rw [hrco]; exact (hInv.diag_zero x).1,
      by rw [hrci]; exact (hInv.diag_zero x).2.1, ?_⟩
    simp [cfg', cfg1, AsyncConfig.broadcastHeights, AsyncConfig.updateVert,
      (hInv.diag_zero x).2.2]
  · intro x y hxy; rw [hrco, hrci, hcp]; exact hInv.resCap_sum x y hxy
  · intro x y hxy; rw [hrco, hrci, hcp, hfl, hfl]; exact hInv.cross_resCap x y hxy
  · intro x hxs; rw [hexc]; simp_rw [hrco]; exact hInv.excess_non_source x hxs
  · rw [hexc]; simp_rw [hrco]; exact hInv.excess_source
  · intro w v hwv
    by_cases hw : w = u
    · subst hw
      have hq : cfg'.queues w v = cfg.queues w v ++ [⟨w, .flow 0, hp, hn⟩] := by
        simp only [cfg', cfg1, AsyncConfig.broadcastHeights, AsyncConfig.updateVert,
          Function.update_self, hwv.symm, ne_eq, not_false_eq_true, and_self, ↓reduceIte, st']
      rw [hq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      change hp = (Function.update cfg.verts w st' w).heightPos ∧
        hn = (Function.update cfg.verts w st' w).heightNeg
      simp [st']
    · have hq : cfg'.queues w v = cfg.queues w v := by
        simp [cfg', cfg1, AsyncConfig.broadcastHeights, AsyncConfig.updateVert, hw]
      rw [hq]
      have hwp : (cfg'.verts w).heightPos = (cfg.verts w).heightPos := by
        change (Function.update cfg.verts u st' w).heightPos = _; rw [Function.update_of_ne hw]
      have hwn : (cfg'.verts w).heightNeg = (cfg.verts w).heightNeg := by
        change (Function.update cfg.verts u st' w).heightNeg = _; rw [Function.update_of_ne hw]
      have hf := hInv.fifo_heights w v hwv
      cases hlast : (cfg.queues w v).getLast? with
      | none => rw [hlast] at hf; rw [hnbrP, hnbrN, hwp, hwn]; exact hf
      | some m => rw [hlast] at hf; rw [hwp, hwn]; exact hf

private theorem execSendFlow_preserves_asyncInv {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (v w : V) (amount : ℤ) : AsyncInv (execSendFlow cfg v w amount) := by
  unfold execSendFlow
  by_cases hskip : v = w ∨ amount = 0
  · simp only [hskip, ↓reduceIte]; exact hInv
  · simp only [hskip, ↓reduceIte]
    push Not at hskip
    obtain ⟨hvw, _⟩ := hskip
    let st := cfg.verts v
    let st' : VertexState V :=
      { st with
        excess := st.excess - amount
        resCapOut := Function.update st.resCapOut w (st.resCapOut w - amount)
        resCapIn := Function.update st.resCapIn w (st.resCapIn w + amount) }
    let cfg' := (cfg.updateVert v st').sendMsg v w (.flow amount)
    change AsyncInv cfg'
    have hs : cfg'.s = cfg.s := rfl
    have heff : ∀ x y, cfg'.effCap x y = cfg.effCap x y := fun _ _ => rfl
    have hfl : ∀ x y, cfg'.inFlightFlow x y =
        cfg.inFlightFlow x y + if x = v ∧ y = w then amount else 0 := by
      intro x y; simp only [AsyncConfig.inFlightFlow_eq, cfg', AsyncConfig.sendMsg,
        AsyncConfig.updateVert]; split_ifs <;> simp
    have hcp : ∀ x y, cfg'.inFlightCap x y = cfg.inFlightCap x y := by
      intro x y; simp only [AsyncConfig.inFlightCap_eq, cfg', AsyncConfig.sendMsg,
        AsyncConfig.updateVert]; split_ifs <;> simp
    have hhp : ∀ x, (cfg'.verts x).heightPos = (cfg.verts x).heightPos :=
      update_field_eq cfg.verts v st' (·.heightPos) rfl
    have hhn : ∀ x, (cfg'.verts x).heightNeg = (cfg.verts x).heightNeg :=
      update_field_eq cfg.verts v st' (·.heightNeg) rfl
    have hvt : ∀ x, (cfg'.verts x).vType = (cfg.verts x).vType :=
      update_field_eq cfg.verts v st' (·.vType) rfl
    have hnbrP : ∀ x y, (cfg'.verts x).nbrHeightPos y = (cfg.verts x).nbrHeightPos y :=
      fun x y => update_field_eq cfg.verts v st' (fun s => s.nbrHeightPos y) rfl x
    have hnbrN : ∀ x y, (cfg'.verts x).nbrHeightNeg y = (cfg.verts x).nbrHeightNeg y :=
      fun x y => update_field_eq cfg.verts v st' (fun s => s.nbrHeightNeg y) rfl x
    have hrco : ∀ x y, (cfg'.verts x).resCapOut y =
        (cfg.verts x).resCapOut y - if x = v ∧ y = w then amount else 0 := by
      intro x y
      have h := update_entry_add_eq cfg.verts v w st' (·.resCapOut) (-amount)
        (by simp [st', st, sub_eq_add_neg]) x y
      change (Function.update cfg.verts v st' x).resCapOut y = _; rw [h]
      split_ifs <;> ring
    have hrci : ∀ x y, (cfg'.verts x).resCapIn y =
        (cfg.verts x).resCapIn y + if x = v ∧ y = w then amount else 0 :=
      update_entry_add_eq cfg.verts v w st' (·.resCapIn) amount rfl
    have hexc : ∀ x, (cfg'.verts x).excess =
        (cfg.verts x).excess - if x = v then amount else 0 := by
      intro x; change (Function.update cfg.verts v st' x).excess = _
      by_cases hx : x = v <;> simp [hx, st', st]
    refine ⟨hInv.s_ne_t, fun x => by rw [hvt]; exact hInv.vType_spec x,
      by rw [hhp]; exact hInv.sink_heightPos, by rw [hhp]; exact hInv.source_heightPos,
      by rw [hhn]; exact hInv.source_heightNeg, by rw [hhn]; exact hInv.sink_heightNeg,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hne : ¬(x = v ∧ x = w) := fun h => hvw (h.1.symm.trans h.2)
      refine ⟨by rw [hrco]; simp [hne, (hInv.diag_zero x).1],
        by rw [hrci]; simp [hne, (hInv.diag_zero x).2.1], ?_⟩
      simp [cfg', AsyncConfig.sendMsg, AsyncConfig.updateVert, hne, (hInv.diag_zero x).2.2]
    · intro x y hxy; rw [hrco, hrci, heff, heff, hcp]
      have h := hInv.resCap_sum x y hxy; linarith
    · intro x y hxy; rw [hrco, hrci, hcp, hfl, hfl]
      have h := hInv.cross_resCap x y hxy; linarith
    · intro x hxs
      rw [hexc, hInv.excess_non_source x (by simpa [hs] using hxs)]
      simp only [hrco, heff, sub_right_comm, Finset.sum_sub_distrib, sum_ite_and]
    · rw [hs, hexc, hInv.excess_source]
      simp only [hrco, Finset.sum_sub_distrib, sum_ite_and]
    · exact fifo_heights_of_send hInv v w (.flow amount) hhp hhn hnbrP hnbrN (fun x y => by
        simp only [cfg', AsyncConfig.sendMsg, AsyncConfig.updateVert,
          Function.update_self, st', st])

private theorem execEdgeChanged_preserves_asyncInv {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (v w : V) (newCap : ℕ) : AsyncInv (execEdgeChanged cfg v w newCap) := by
  unfold execEdgeChanged
  dsimp only
  let cap' : V → V → ℕ := fun x y => if x = v ∧ y = w then newCap else cfg.cap x y
  by_cases hign : IsIgnoredEdge cfg.toNetwork v w
  · simp only [hign, ↓reduceIte]
    let cfg' : AsyncConfig V := { cfg with cap := cap' }
    change AsyncInv cfg'
    have hiff : ∀ x y, IsIgnoredEdge cfg'.toNetwork x y ↔ IsIgnoredEdge cfg.toNetwork x y := by
      intro x y; simp [isIgnoredEdge_iff, cfg']
    have heff : ∀ x y, cfg'.effCap x y = cfg.effCap x y := by
      intro x y
      rw [AsyncConfig.effCap_eq, AsyncConfig.effCap_eq]
      simp only [hiff]
      by_cases hxy : x = v ∧ y = w
      · rw [hxy.1, hxy.2]; simp [hign]
      · simp [cfg', cap', hxy]
    refine ⟨hInv.s_ne_t, hInv.vType_spec, hInv.sink_heightPos, hInv.source_heightPos,
      hInv.source_heightNeg, hInv.sink_heightNeg, hInv.diag_zero, ?_, hInv.cross_resCap, ?_,
      hInv.excess_source, hInv.fifo_heights⟩
    · intro x y hxy; rw [heff, heff]; exact hInv.resCap_sum x y hxy
    · intro x hxs; simp_rw [heff]; exact hInv.excess_non_source x hxs
  · simp only [hign, ↓reduceIte]
    have hnot : v ≠ w ∧ w ≠ cfg.s ∧ v ≠ cfg.t := by
      rw [isIgnoredEdge_iff] at hign; push Not at hign; exact ⟨hign.1, hign.2.1, hign.2.2⟩
    let delta : ℤ := (newCap : ℤ) - (cfg.cap v w : ℤ)
    let st := cfg.verts v
    let st' : VertexState V :=
      { st with
        excess := if st.vType = .source then st.excess + delta else st.excess
        resCapOut := Function.update st.resCapOut w (st.resCapOut w + delta) }
    let cfg1 : AsyncConfig V :=
      { cfg with cap := cap', verts := Function.update cfg.verts v st' }
    let cfg' := cfg1.sendMsg v w (.capOffset delta)
    change AsyncInv cfg'
    have hs : cfg'.s = cfg.s := rfl
    have hiff : ∀ x y, IsIgnoredEdge cfg'.toNetwork x y ↔ IsIgnoredEdge cfg.toNetwork x y := by
      intro x y; simp [isIgnoredEdge_iff, cfg', cfg1, AsyncConfig.sendMsg]
    have heff : ∀ x y, (cfg'.effCap x y : ℤ) =
        (cfg.effCap x y : ℤ) + if x = v ∧ y = w then delta else 0 := by
      intro x y
      rw [AsyncConfig.effCap_eq, AsyncConfig.effCap_eq]
      simp only [hiff]
      by_cases hxy : x = v ∧ y = w
      · rw [hxy.1, hxy.2]
        simp only [hign, ↓reduceIte, cfg', cfg1, AsyncConfig.sendMsg, cap', and_self, delta]
        ring
      · simp [cfg', cfg1, AsyncConfig.sendMsg, cap', hxy]
    have hfl : ∀ x y, cfg'.inFlightFlow x y = cfg.inFlightFlow x y := by
      intro x y; simp only [AsyncConfig.inFlightFlow_eq, cfg', cfg1, AsyncConfig.sendMsg]
      split_ifs <;> simp
    have hcp : ∀ x y, cfg'.inFlightCap x y =
        cfg.inFlightCap x y + if x = v ∧ y = w then delta else 0 := by
      intro x y; simp only [AsyncConfig.inFlightCap_eq, cfg', cfg1, AsyncConfig.sendMsg]
      split_ifs <;> simp
    have hhp : ∀ x, (cfg'.verts x).heightPos = (cfg.verts x).heightPos :=
      update_field_eq cfg.verts v st' (·.heightPos) rfl
    have hhn : ∀ x, (cfg'.verts x).heightNeg = (cfg.verts x).heightNeg :=
      update_field_eq cfg.verts v st' (·.heightNeg) rfl
    have hvt : ∀ x, (cfg'.verts x).vType = (cfg.verts x).vType :=
      update_field_eq cfg.verts v st' (·.vType) rfl
    have hnbrP : ∀ x y, (cfg'.verts x).nbrHeightPos y = (cfg.verts x).nbrHeightPos y :=
      fun x y => update_field_eq cfg.verts v st' (fun s => s.nbrHeightPos y) rfl x
    have hnbrN : ∀ x y, (cfg'.verts x).nbrHeightNeg y = (cfg.verts x).nbrHeightNeg y :=
      fun x y => update_field_eq cfg.verts v st' (fun s => s.nbrHeightNeg y) rfl x
    have hrco : ∀ x y, (cfg'.verts x).resCapOut y =
        (cfg.verts x).resCapOut y + if x = v ∧ y = w then delta else 0 :=
      update_entry_add_eq cfg.verts v w st' (·.resCapOut) delta rfl
    have hrci : ∀ x y, (cfg'.verts x).resCapIn y = (cfg.verts x).resCapIn y :=
      fun x y => update_field_eq cfg.verts v st' (fun s => s.resCapIn y) rfl x
    have hsvt : st.vType = .source ↔ v = cfg.s := by
      have hspec := hInv.vType_spec v
      change st.vType = _ at hspec; rw [hspec]
      by_cases hvs : v = cfg.s
      · simp [hvs]
      · by_cases hvt' : v = cfg.t <;> simp [hvs, hvt']
    have hexc : ∀ x, (cfg'.verts x).excess =
        (cfg.verts x).excess + if x = v ∧ v = cfg.s then delta else 0 := by
      intro x; change (Function.update cfg.verts v st' x).excess = _
      by_cases hx : x = v
      · subst hx; simp only [Function.update_self, st', st, hsvt, true_and]
        split_ifs <;> simp
      · simp [hx]
    refine ⟨hInv.s_ne_t, fun x => by rw [hvt]; exact hInv.vType_spec x,
      by rw [hhp]; exact hInv.sink_heightPos, by rw [hhp]; exact hInv.source_heightPos,
      by rw [hhn]; exact hInv.source_heightNeg, by rw [hhn]; exact hInv.sink_heightNeg,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hne : ¬(x = v ∧ x = w) := fun h => hnot.1 (h.1.symm.trans h.2)
      refine ⟨by rw [hrco]; simp [hne, (hInv.diag_zero x).1],
        by rw [hrci]; exact (hInv.diag_zero x).2.1, ?_⟩
      simp [cfg', cfg1, AsyncConfig.sendMsg, hne, (hInv.diag_zero x).2.2]
    · intro x y hxy; rw [hrco, hrci, heff, heff, hcp]
      have h := hInv.resCap_sum x y hxy; linarith
    · intro x y hxy; rw [hrco, hrci, hcp, hfl, hfl]
      have h := hInv.cross_resCap x y hxy; linarith
    · intro x hxs
      have hxs' : x ≠ cfg.s := by simpa [hs] using hxs
      have hno : ¬(x = v ∧ v = cfg.s) := fun h => hxs' (h.1.trans h.2)
      rw [hexc]; simp only [hno, ↓reduceIte, add_zero]
      have hterm : ∀ y : V, (cfg'.verts x).resCapOut y - (cfg'.effCap x y : ℤ) =
          (cfg.verts x).resCapOut y - (cfg.effCap x y : ℤ) := by
        intro y; rw [hrco, heff]; ring
      simp_rw [hterm]
      exact hInv.excess_non_source x hxs'
    · rw [hs, hexc]
      have hsum : ∑ y : V, (cfg'.verts cfg.s).resCapOut y =
          (∑ y : V, (cfg.verts cfg.s).resCapOut y) + if cfg.s = v then delta else 0 := by
        simp_rw [hrco, Finset.sum_add_distrib]
        congr 1; by_cases hsv : cfg.s = v <;> simp [hsv]
      rw [hsum, hInv.excess_source]
      by_cases hsv : cfg.s = v <;> simp [hsv]
    · exact fifo_heights_of_send hInv v w (.capOffset delta) hhp hhn hnbrP hnbrN (fun x y => by
        simp only [cfg', cfg1, AsyncConfig.sendMsg, Function.update_self, st', st])

/-- Delivering the head message from a FIFO channel preserves `AsyncInv`. -/
theorem execDeliverHead_preserves_asyncInv {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (w v : V) : AsyncInv (execDeliverHead cfg w v) := by
  unfold execDeliverHead
  by_cases hwv : w = v
  · simp only [hwv, ↓reduceIte]; exact hInv
  · simp only [hwv, ↓reduceIte]
    cases hq : cfg.queues w v with
    | nil => exact hInv
    | cons m rest =>
        dsimp only
        let st := cfg.verts v
        cases hpay : m.payload with
        | capOffset d =>
            dsimp only
            let st1 : VertexState V :=
              { st with
                nbrHeightPos := Function.update st.nbrHeightPos w m.heightPos
                nbrHeightNeg := Function.update st.nbrHeightNeg w m.heightNeg
                resCapIn := Function.update st.resCapIn w (st.resCapIn w + d) }
            let cfg' : AsyncConfig V :=
              { cfg with
                verts := Function.update cfg.verts v st1
                queues := fun x y => if x = w ∧ y = v then rest else cfg.queues x y }
            change AsyncInv cfg'
            have hfl : ∀ x y, cfg'.inFlightFlow x y = cfg.inFlightFlow x y := by
              intro x y; simp only [AsyncConfig.inFlightFlow_eq, cfg']
              by_cases h1 : x = w ∧ y = v
              · rw [h1.1, h1.2]; simp [hq, Message.flowAmount, hpay]
              · simp [h1]
            have hcp : ∀ x y, cfg'.inFlightCap x y =
                cfg.inFlightCap x y - if x = w ∧ y = v then d else 0 := by
              intro x y; simp only [AsyncConfig.inFlightCap_eq, cfg']
              by_cases h1 : x = w ∧ y = v
              · rw [h1.1, h1.2]; simp [hq, Message.capOffsetAmount, hpay]
              · simp [h1]
            have hhp : ∀ x, (cfg'.verts x).heightPos = (cfg.verts x).heightPos :=
              update_field_eq cfg.verts v st1 (·.heightPos) rfl
            have hhn : ∀ x, (cfg'.verts x).heightNeg = (cfg.verts x).heightNeg :=
              update_field_eq cfg.verts v st1 (·.heightNeg) rfl
            have hvt : ∀ x, (cfg'.verts x).vType = (cfg.verts x).vType :=
              update_field_eq cfg.verts v st1 (·.vType) rfl
            have hrco : ∀ x y, (cfg'.verts x).resCapOut y = (cfg.verts x).resCapOut y :=
              fun x y => update_field_eq cfg.verts v st1 (fun s => s.resCapOut y) rfl x
            have hrci : ∀ x y, (cfg'.verts x).resCapIn y =
                (cfg.verts x).resCapIn y + if x = v ∧ y = w then d else 0 :=
              update_entry_add_eq cfg.verts v w st1 (·.resCapIn) d rfl
            have hexc : ∀ x, (cfg'.verts x).excess = (cfg.verts x).excess :=
              update_field_eq cfg.verts v st1 (·.excess) rfl
            refine ⟨hInv.s_ne_t, fun x => by rw [hvt]; exact hInv.vType_spec x,
              by rw [hhp]; exact hInv.sink_heightPos, by rw [hhp]; exact hInv.source_heightPos,
              by rw [hhn]; exact hInv.source_heightNeg, by rw [hhn]; exact hInv.sink_heightNeg,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x
              have hne1 : ¬(x = v ∧ x = w) := fun h => hwv (h.2.symm.trans h.1)
              have hne2 : ¬(x = w ∧ x = v) := fun h => hwv (h.1.symm.trans h.2)
              refine ⟨by rw [hrco]; exact (hInv.diag_zero x).1,
                by rw [hrci]; simp [hne1, (hInv.diag_zero x).2.1],
                by simp [cfg', hne2, (hInv.diag_zero x).2.2]⟩
            · intro x y hxy; rw [hrco, hrci, hcp]
              have h := hInv.resCap_sum x y hxy
              have hiff : (x = v ∧ y = w) ↔ (y = w ∧ x = v) := and_comm
              change (cfg.verts x).resCapOut y +
                ((cfg.verts x).resCapIn y + if x = v ∧ y = w then d else 0) =
                (cfg.effCap x y : ℤ) + (cfg.effCap y x : ℤ) -
                  (cfg.inFlightCap y x - if y = w ∧ x = v then d else 0)
              simp only [hiff]; linarith
            · intro x y hxy; rw [hrco, hrci, hcp, hfl, hfl]
              have h := hInv.cross_resCap x y hxy
              have hiff : (x = w ∧ y = v) ↔ (y = v ∧ x = w) := and_comm
              simp only [hiff]; linarith
            · intro x hxs; rw [hexc]; simp_rw [hrco]; exact hInv.excess_non_source x hxs
            · rw [hexc]; simp_rw [hrco]; exact hInv.excess_source
            · exact fifo_heights_of_pop hInv hwv hq hhp hhn
                (update_entry_eq cfg.verts v w st1 (·.nbrHeightPos) m.heightPos rfl)
                (update_entry_eq cfg.verts v w st1 (·.nbrHeightNeg) m.heightNeg rfl)
                (fun _ _ => rfl)
        | flow amt =>
            dsimp only
            let st1 : VertexState V :=
              { st with
                nbrHeightPos := Function.update st.nbrHeightPos w m.heightPos
                nbrHeightNeg := Function.update st.nbrHeightNeg w m.heightNeg
                resCapOut := Function.update st.resCapOut w (st.resCapOut w + amt)
                resCapIn := Function.update st.resCapIn w (st.resCapIn w - amt)
                excess := st.excess + amt }
            let cfg' : AsyncConfig V :=
              { cfg with
                verts := Function.update cfg.verts v st1
                queues := fun x y => if x = w ∧ y = v then rest else cfg.queues x y }
            change AsyncInv cfg'
            have hs : cfg'.s = cfg.s := rfl
            have heff : ∀ x y, cfg'.effCap x y = cfg.effCap x y := fun _ _ => rfl
            have hfl : ∀ x y, cfg'.inFlightFlow x y =
                cfg.inFlightFlow x y - if x = w ∧ y = v then amt else 0 := by
              intro x y; simp only [AsyncConfig.inFlightFlow_eq, cfg']
              by_cases h1 : x = w ∧ y = v
              · rw [h1.1, h1.2]; simp [hq, Message.flowAmount, hpay]
              · simp [h1]
            have hcp : ∀ x y, cfg'.inFlightCap x y = cfg.inFlightCap x y := by
              intro x y; simp only [AsyncConfig.inFlightCap_eq, cfg']
              by_cases h1 : x = w ∧ y = v
              · rw [h1.1, h1.2]; simp [hq, Message.capOffsetAmount, hpay]
              · simp [h1]
            have hhp : ∀ x, (cfg'.verts x).heightPos = (cfg.verts x).heightPos :=
              update_field_eq cfg.verts v st1 (·.heightPos) rfl
            have hhn : ∀ x, (cfg'.verts x).heightNeg = (cfg.verts x).heightNeg :=
              update_field_eq cfg.verts v st1 (·.heightNeg) rfl
            have hvt : ∀ x, (cfg'.verts x).vType = (cfg.verts x).vType :=
              update_field_eq cfg.verts v st1 (·.vType) rfl
            have hrco : ∀ x y, (cfg'.verts x).resCapOut y =
                (cfg.verts x).resCapOut y + if x = v ∧ y = w then amt else 0 :=
              update_entry_add_eq cfg.verts v w st1 (·.resCapOut) amt rfl
            have hrci : ∀ x y, (cfg'.verts x).resCapIn y =
                (cfg.verts x).resCapIn y - if x = v ∧ y = w then amt else 0 := by
              intro x y
              have h := update_entry_add_eq cfg.verts v w st1 (·.resCapIn) (-amt)
                (by simp [st1, st, sub_eq_add_neg]) x y
              change (Function.update cfg.verts v st1 x).resCapIn y = _; rw [h]
              split_ifs <;> ring
            have hexc : ∀ x, (cfg'.verts x).excess =
                (cfg.verts x).excess + if x = v then amt else 0 := by
              intro x; change (Function.update cfg.verts v st1 x).excess = _
              by_cases hx : x = v <;> simp [hx, st1, st]
            refine ⟨hInv.s_ne_t, fun x => by rw [hvt]; exact hInv.vType_spec x,
              by rw [hhp]; exact hInv.sink_heightPos, by rw [hhp]; exact hInv.source_heightPos,
              by rw [hhn]; exact hInv.source_heightNeg, by rw [hhn]; exact hInv.sink_heightNeg,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x
              have hne1 : ¬(x = v ∧ x = w) := fun h => hwv (h.2.symm.trans h.1)
              have hne2 : ¬(x = w ∧ x = v) := fun h => hwv (h.1.symm.trans h.2)
              refine ⟨by rw [hrco]; simp [hne1, (hInv.diag_zero x).1],
                by rw [hrci]; simp [hne1, (hInv.diag_zero x).2.1],
                by simp [cfg', hne2, (hInv.diag_zero x).2.2]⟩
            · intro x y hxy; rw [hrco, hrci, heff, heff, hcp]
              have h := hInv.resCap_sum x y hxy; linarith
            · intro x y hxy; rw [hrco, hrci, hcp, hfl, hfl]
              have h := hInv.cross_resCap x y hxy
              have hiff1 : (y = w ∧ x = v) ↔ (x = v ∧ y = w) := and_comm
              have hiff2 : (x = w ∧ y = v) ↔ (y = v ∧ x = w) := and_comm
              simp only [hiff1, hiff2]; linarith
            · intro x hxs
              rw [hexc, hInv.excess_non_source x (by simpa [hs] using hxs)]
              simp only [hrco, heff, add_sub_right_comm, Finset.sum_add_distrib, sum_ite_and]
            · rw [hs, hexc, hInv.excess_source]
              simp only [hrco, Finset.sum_add_distrib, sum_ite_and]
            · exact fifo_heights_of_pop hInv hwv hq hhp hhn
                (update_entry_eq cfg.verts v w st1 (·.nbrHeightPos) m.heightPos rfl)
                (update_entry_eq cfg.verts v w st1 (·.nbrHeightNeg) m.heightNeg rfl)
                (fun _ _ => rfl)

private theorem execRestoreHeight_preserves_asyncInv {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (v w : V) : AsyncInv (execRestoreHeight cfg v w) := by
  unfold execRestoreHeight
  have h1 : AsyncInv (execPush cfg v w) := execSendFlow_preserves_asyncInv hInv v w _
  dsimp only
  by_cases hnorm : ((execPush cfg v w).verts v).vType = .normal
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnorm)]
    obtain ⟨hvs, hvt⟩ := normal_ne_terminals h1 hnorm
    exact updateHeights_broadcast_preserves_asyncInv h1 v _ _
      (fun h => absurd h hvs) (fun h => absurd h hvt)
      (fun h => absurd h hvs) (fun h => absurd h hvt)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnorm)]
    exact h1

/-- **Single-Step Preservation of `AsyncInv`** (`main.tex:305-468`):
Every atomic transition of the asynchronous distributed protocol preserves `AsyncInv`. -/
theorem asyncInv_step {cfg₁ cfg₂ : AsyncConfig V} (hInv : AsyncInv cfg₁)
    (hstep : AsyncStep cfg₁ cfg₂) : AsyncInv cfg₂ := by
  cases hstep with
  | push v w => exact execSendFlow_preserves_asyncInv hInv v w _
  | liftPos v =>
      unfold execLiftPos
      dsimp only
      by_cases hcond : (cfg₁.verts v).vType = .normal ∧ 0 < (cfg₁.verts v).excess
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        obtain ⟨hvs, hvt⟩ := normal_ne_terminals hInv hcond.1
        exact updateHeights_broadcast_preserves_asyncInv hInv v _ _
          (fun h => absurd h hvs) (fun h => absurd h hvt)
          (fun h => absurd h hvs) (fun h => absurd h hvt)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]; exact hInv
  | liftNeg v =>
      unfold execLiftNeg
      dsimp only
      by_cases hcond : (cfg₁.verts v).vType = .normal ∧ (cfg₁.verts v).excess < 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        obtain ⟨hvs, hvt⟩ := normal_ne_terminals hInv hcond.1
        exact updateHeights_broadcast_preserves_asyncInv hInv v _ _
          (fun h => absurd h hvs) (fun h => absurd h hvt)
          (fun h => absurd h hvs) (fun h => absurd h hvt)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]; exact hInv
  | restoreHeight v w => exact execRestoreHeight_preserves_asyncInv hInv v w
  | broadcast v => exact broadcastHeights_preserves_asyncInv hInv v
  | newMaxVertexCount v newCount =>
      unfold execNewMaxVertexCount
      by_cases hge : Fintype.card V ≤ newCount
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
        have hspec := hInv.vType_spec v
        cases hv : (cfg₁.verts v).vType with
        | source =>
            have hvs : v = cfg₁.s := by
              by_contra hne
              rw [hv] at hspec
              simp only [hne, ↓reduceIte] at hspec
              split_ifs at hspec
            have hvt : v ≠ cfg₁.t := hvs ▸ hInv.s_ne_t
            simpa only [hv] using updateHeights_broadcast_preserves_asyncInv hInv v
              (newCount : ℕ∞) (cfg₁.verts v).heightNeg
              (fun _ => Nat.cast_le.mpr hge) (fun h => absurd h hvt)
              (fun h => by rw [h]; exact hInv.source_heightNeg) (fun h => absurd h hvt)
        | sink =>
            have hvt : v = cfg₁.t := by
              by_contra hne
              rw [hv] at hspec
              by_cases hvs : v = cfg₁.s
              · simp only [hvs, ↓reduceIte] at hspec; cases hspec
              · simp only [hvs, hne, ↓reduceIte] at hspec; cases hspec
            have hvs : v ≠ cfg₁.s := hvt ▸ hInv.s_ne_t.symm
            simpa only [hv] using updateHeights_broadcast_preserves_asyncInv hInv v
              (cfg₁.verts v).heightPos (newCount : ℕ∞)
              (fun h => absurd h hvs) (fun h => by rw [h]; exact hInv.sink_heightPos)
              (fun h => absurd h hvs) (fun _ => Nat.cast_le.mpr hge)
        | normal =>
            dsimp only
            rw [hv]
            exact hInv
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]; exact hInv
  | edgeChanged v w newCap => exact execEdgeChanged_preserves_asyncInv hInv v w newCap
  | receiveMessage w v =>
      unfold execReceiveMessage
      have h1 := execDeliverHead_preserves_asyncInv hInv w v
      have h2 : AsyncInv (execForceReturn (execDeliverHead cfg₁ w v) v w) := by
        unfold execForceReturn
        dsimp only
        by_cases hr : ((execDeliverHead cfg₁ w v).verts v).resCapIn w < 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
          exact execSendFlow_preserves_asyncInv h1 v w _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]; exact h1
      have h3 := execRestoreHeight_preserves_asyncInv h2 v w
      unfold execZeroHeightIfDeficit
      dsimp only
      let cfg3 := execRestoreHeight (execForceReturn (execDeliverHead cfg₁ w v) v w) v w
      change AsyncInv (if (cfg3.verts v).vType = .normal ∧ (cfg3.verts v).excess < 0 then
        (cfg3.updateVert v { cfg3.verts v with heightPos := 0 }).broadcastHeights v else cfg3)
      by_cases hcond : (cfg3.verts v).vType = .normal ∧ (cfg3.verts v).excess < 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        obtain ⟨hvs, hvt⟩ := normal_ne_terminals h3 hcond.1
        exact updateHeights_broadcast_preserves_asyncInv h3 v _ _
          (fun h => absurd h hvs) (fun h => absurd h hvt)
          (fun h => absurd h hvs) (fun h => absurd h hvt)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]; exact h3

/-- **Multi-Step Preservation of `AsyncInv`**:
Any configuration reachable from an `AsyncInv`-satisfying configuration (in particular, from
`initConfig s t h0`) satisfies `AsyncInv`. -/
theorem asyncInv_reachable {cfg₁ cfg₂ : AsyncConfig V} (hInv : AsyncInv cfg₁)
    (hreach : AsyncReachable cfg₁ cfg₂) : AsyncInv cfg₂ := by
  induction hreach with
  | refl => exact hInv
  | tail _ hstep ih => exact asyncInv_step ih hstep

end DistributedInvariants

section QuiescenceCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Quiescence Predicate** (`main.tex:188,222-233`):
An asynchronous configuration is quiescent when all FIFO message channels are empty and every
vertex satisfies its local invariants (non-negative outgoing residual capacities, zero excess on
normal vertices, and local height invariant against cached neighbor heights). -/
structure IsQuiescent (cfg : AsyncConfig V) : Prop where
  /-- No unprocessed messages remain in any FIFO channel. -/
  queues_empty : ∀ u v, cfg.queues u v = []
  /-- Local Invariant 1a: every vertex's outgoing residual capacities are non-negative. -/
  local_resCap_nonneg : ∀ u v, 0 ≤ (cfg.verts u).resCapOut v
  /-- Local Invariant 1b: every normal vertex has excess `0`. -/
  local_normal_excess_zero : ∀ v, (cfg.verts v).vType = .normal → (cfg.verts v).excess = 0
  /-- Local Invariant 2b: every vertex satisfies `h(v) ≤ nbrHeightPos[w] + 1` on positive-residual
  outgoing arcs. -/
  local_height_invar : ∀ v w, 0 < (cfg.verts v).resCapOut w →
    (cfg.verts v).heightPos ≤ (cfg.verts v).nbrHeightPos w + 1

/-- Implicit skew-symmetric `DynamicPreflow` on `effectiveNetwork cfg.toNetwork` induced by a
quiescent configuration satisfying `AsyncInv`: `f(u, v) = effCap(u, v) - u.resCapOut(v)`
(`main.tex:267`). -/
def AsyncConfig.toDynamicPreflow {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (hQ : IsQuiescent cfg) : DynamicPreflow (effectiveNetwork cfg.toNetwork) where
  toFun u v := (cfg.effCap u v : ℤ) - (cfg.verts u).resCapOut v
  skew_symm u v := by
    by_cases huv : u = v
    · subst huv
      have hign : IsIgnoredEdge cfg.toNetwork u u := (isIgnoredEdge_iff _ _ _).mpr (Or.inl rfl)
      simp [AsyncConfig.effCap_eq, hign, (hInv.diag_zero u).1]
    · have hfl_uv : cfg.inFlightFlow u v = 0 := by
        simp [AsyncConfig.inFlightFlow_eq, hQ.queues_empty u v]
      have hfl_vu : cfg.inFlightFlow v u = 0 := by
        simp [AsyncConfig.inFlightFlow_eq, hQ.queues_empty v u]
      have hcp_uv : cfg.inFlightCap u v = 0 := by
        simp [AsyncConfig.inFlightCap_eq, hQ.queues_empty u v]
      have hcross := hInv.cross_resCap u v huv
      rw [hcp_uv, hfl_uv, hfl_vu] at hcross
      have hsum := hInv.resCap_sum v u (Ne.symm huv)
      rw [hcp_uv] at hsum
      linarith

/-- At quiescence under `AsyncInv`, the implicit dynamic preflow and vertex positive heights
satisfy all four Vertex-Local Invariants on `effectiveNetwork cfg.toNetwork`
(`main.tex:222-240`). -/
theorem AsyncConfig.vertexLocalInvariants_of_quiescent {cfg : AsyncConfig V}
    (hInv : AsyncInv cfg) (hQ : IsQuiescent cfg) :
    VertexLocalInvariants (cfg.toDynamicPreflow hInv hQ) (fun v => (cfg.verts v).heightPos) := by
  have hres : ∀ u v, (cfg.toDynamicPreflow hInv hQ).resCap u v = (cfg.verts u).resCapOut v := by
    intro u v
    rw [DynamicPreflow.resCap_eq]
    change (cfg.effCap u v : ℤ) - ((cfg.effCap u v : ℤ) - (cfg.verts u).resCapOut v) = _
    ring
  refine ⟨invariant1a_iff.mpr ?_, invariant1b_iff.mpr ?_, invariant2a_iff.mpr ?_,
    invariant2b_iff.mpr ?_⟩
  · intro u v
    rw [hres]
    exact hQ.local_resCap_nonneg u v
  · intro v hv
    have hvs : v ≠ cfg.s := by simpa [effectiveNetwork_s] using hv.ne_source
    have hvt : v ≠ cfg.t := by simpa [effectiveNetwork_t] using hv.ne_sink
    have hvtype : (cfg.verts v).vType = .normal := by
      have h := hInv.vType_spec v
      simp only [hvs, hvt, ↓reduceIte] at h
      exact h
    rw [DynamicPreflow.excess_eq_neg_sum_out]
    have hneg : -∑ w : V, (cfg.toDynamicPreflow hInv hQ) v w = (cfg.verts v).excess := by
      rw [hInv.excess_non_source v hvs, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      change -((cfg.effCap v w : ℤ) - (cfg.verts v).resCapOut w) = _
      ring
    rw [hneg]
    exact hQ.local_normal_excess_zero v hvtype
  · exact ⟨by simpa [effectiveNetwork_t] using hInv.sink_heightPos,
      by simpa [effectiveNetwork_s] using hInv.source_heightPos⟩
  · intro v w hpos
    rw [hres] at hpos
    have hvw : v ≠ w := by
      intro heq
      subst heq
      have h0 := (hInv.diag_zero v).1
      omega
    have hloc := hQ.local_height_invar v w hpos
    have hfifo := hInv.fifo_heights w v hvw.symm
    rw [hQ.queues_empty w v] at hfifo
    simpa only [hfifo.1] using hloc

/-- Valid flow on the full dynamic network `cfg.toNetwork` extracted from a quiescent
`AsyncInv` configuration. -/
def AsyncConfig.toFlow {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (hQ : IsQuiescent cfg) : cfg.toNetwork.Flow :=
  let H := cfg.vertexLocalInvariants_of_quiescent hInv hQ
  liftFlowFromEffective ((cfg.toDynamicPreflow hInv hQ).toFlow H.invar1a H.invar1b)

/-- At quiescence under `AsyncInv`, the value of the extracted maximum flow equals the sink's
local excess `(cfg.verts cfg.t).excess` (`main.tex:140,267`). -/
theorem AsyncConfig.value_toFlow_eq_excess_sink {cfg : AsyncConfig V} (hInv : AsyncInv cfg)
    (hQ : IsQuiescent cfg) :
    (cfg.toFlow hInv hQ).value = (cfg.verts cfg.t).excess := by
  have H := cfg.vertexLocalInvariants_of_quiescent hInv hQ
  have hst' : (effectiveNetwork cfg.toNetwork).s ≠ (effectiveNetwork cfg.toNetwork).t := by
    simpa only [effectiveNetwork_s, effectiveNetwork_t,
      AsyncConfig.toNetwork_s, AsyncConfig.toNetwork_t] using hInv.s_ne_t
  change (liftFlowFromEffective ((cfg.toDynamicPreflow hInv hQ).toFlow H.invar1a H.invar1b)).value =
    (cfg.verts cfg.t).excess
  rw [value_liftFlowFromEffective,
    DynamicPreflow.value_toFlow_eq_excess_sink _ H.invar1a H.invar1b hst',
    effectiveNetwork_t, DynamicPreflow.excess_eq_neg_sum_out,
    hInv.excess_non_source cfg.t hInv.s_ne_t.symm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  change -((cfg.effCap cfg.t w : ℤ) - (cfg.verts cfg.t).resCapOut w) = _
  ring

/-- **End-to-End Distributed Dynamic Max-Flow Correctness** (`main.tex:235-240,397,468`):
Starting from the empty-graph configuration `initConfig s t h0` (`s ≠ t`), after ANY finite
interleaving of dynamic edge additions/deletions/capacity changes, vertex-count updates, local
push/lift/restore/broadcast actions, and FIFO message deliveries, if the configuration reaches
quiescence, its extracted flow `cfg.toFlow` is a valid **maximum flow** on the current dynamic
network `cfg.toNetwork` (and achieves the capacity of a minimum `s`-`t` cut). -/
theorem quiescent_isMaxFlow {s t : V} (hst : s ≠ t) (h0 : ℕ∞)
    {cfg : AsyncConfig V} (hreach : AsyncReachable (AsyncConfig.initConfig s t h0) cfg)
    (hQ : IsQuiescent cfg) :
    let hInv := asyncInv_reachable (asyncInv_init hst h0) hreach
    (cfg.toFlow hInv hQ).IsMaxFlow ∧
      ∃ S : Finset V, cfg.toNetwork.IsCut S ∧ cfg.toNetwork.IsMinCut S ∧
        (cfg.toFlow hInv hQ).value = (cfg.toNetwork.cutCapacity S : ℤ) := by
  have hInv := asyncInv_reachable (asyncInv_init hst h0) hreach
  have H := cfg.vertexLocalInvariants_of_quiescent hInv hQ
  have hmaxEff := isMaxFlow_of_vertexLocalInvariants H
  have hmax : (cfg.toFlow hInv hQ).IsMaxFlow :=
    isMaxFlow_liftFlowFromEffective hInv.s_ne_t hmaxEff
  obtain ⟨S, hS, hval⟩ :=
    (Network.Flow.isMaxFlow_iff_exists_cut_value_eq _ hInv.s_ne_t).mp hmax
  exact ⟨hmax, S, hS, Network.Flow.isMinCut_of_value_eq_cutCapacity _ hS hval, hval⟩

end QuiescenceCorrectness

end Papers.arxiv_2311_07016
