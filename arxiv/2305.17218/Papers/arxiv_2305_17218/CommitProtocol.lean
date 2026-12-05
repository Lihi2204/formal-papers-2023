module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.RhoNormalForm
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Generic Commit-Protocol Compilation and Forward Simulation

This module defines the shared ρ-calculus / rholang commit-protocol compiler used by both
Theorem 1 (§7.1–§7.2, `MeTTa2rho correctness`) and Theorem 2 (§7.3–§7.4,
`Resource-bounded MeTTa2rho correctness`) of Meredith, Goertzel, Warrell, and Vandervorst,
"Meta-MeTTa: an operational semantics for MeTTa" (`arXiv:2305.17218`), and proves channel hygiene,
barb preservation, protocol reachability, and forward simulation.

## Main definitions

- `ProtocolAction`: unified descriptor of a compiled transition branch (linear-join guard,
  optional `ite` balance check, `new sync` read-restore pairs, `kbDels`, `finalSends`, `target`).
- `ProtocolSpec`: specification of a source barbed system and its commit-protocol compilation.
- `ProtocolSpec.compileConfig` / `ProtocolSpec.compileDefs` / `ProtocolSpec.compileState`:
  compiled configuration `⟦S⟧_C`, evaluator `⟦S⟧_E`, and full process `⟦S⟧_M = ⟦S⟧_C | call S`.
- `ProtocolSpec.Ready` / `ProtocolSpec.Proto`: bridging bisimulation invariants.

## Main results

- `ProtocolSpec.closedDefs`, `ProtocolSpec.noOtherNew_defs`: channel & scope hygiene.
- `ProtocolSpec.barb_iff_of_ready`, `ProtocolSpec.proto_barb`: immediate barb preservation.
- `ProtocolSpec.proto_reach`: protocol completion to `compileState`.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w b

/-- Unified protocol action compiled into a single guarded branch of `⟦S⟧_E` (§7.1.2 and §7.3.2).
-/
@[ext]
structure ProtocolAction (Chan : Type u) (Z : Type v) (State : Type w) : Type (max u v w) where
  /-- Linear-join guard sends consumed in step 1. -/
  guard : List (Chan × Z)
  /-- Whether step 1 enters an `if true { iteSends | ... } else { iteElse }` check (§7.3.2). -/
  useIte : Bool
  /-- Sends emitted immediately upon taking the `ite true` branch. -/
  iteSends : List (Chan × Z)
  /-- Fallback `else` branch of `ite` (§7.3.2). -/
  iteElse : RhoProc Chan Z State
  /-- `(kVal, wOut)` pairs read from `kbReg`, forwarded to `workReg`, and restored via `new sync`.
  -/
  kbReads : List (Z × Z)
  /-- Knowledge-base terms consumed from `kbReg`. -/
  kbDels : List Z
  /-- Final sends emitted on commit (`kbAdds` on `kbReg` and `outAdds` on `outReg`). -/
  finalSends : List (Chan × Z)
  /-- Post-transition source state `S'`. -/
  target : State

namespace Protocol

variable {Chan : Type u} {Z : Type v} {State : Type w}

/-- Encode a `(channel, ground value)` pair as a ground output process `c!(z)`. -/
@[expose]
def sendGround (e : Chan × Z) : RhoProc Chan Z State :=
  .send e.1 (.ground e.2)

/-- Lift a multiset of `(channel, ground value)` entries to a multiset of atomic sends. -/
@[expose]
def sendsMset (m : Multiset (Chan × Z)) : Multiset (RhoProc Chan Z State) :=
  m.map sendGround

/-- Parallel composition of a list of ground sends `c_1!(z_1) | ... | c_k!(z_k)`. -/
@[expose]
def groundParSends (l : List (Chan × Z)) : RhoProc Chan Z State :=
  RhoProc.parSends (l.map fun e ↦ (e.1, .ground e.2))

/-- Single knowledge-base reader worker `for(kVal <- k){ w!(wOut) | sync!(kVal) }` (§7.1.2). -/
@[expose]
def readWorker (kbReg workReg sync : Chan) (rw : Z × Z) : RhoProc Chan Z State :=
  RhoProc.forOne kbReg (some (.ground rw.1))
    (.par (.send workReg (.ground rw.2)) (.send sync (.ground rw.1)))

/-- Post-read deletion and commit continuation: consumes `kbDels` from `kbReg` (when non-empty),
emits `finalSends`, and recursively invokes `call target`. -/
@[expose]
def delAndFinish (kbReg : Chan) (kbDels : List Z) (finalSends : List (Chan × Z))
    (target : State) : RhoProc Chan Z State :=
  match kbDels with
  | [] => .par (groundParSends finalSends) (.call target)
  | _ :: _ =>
      RhoProc.forJoin (kbDels.map fun d ↦ (kbReg, some (.ground d)))
        (.par (groundParSends finalSends) (.call target))

/-- Linear synchronization join `for(r_1 <- sync & ... & r_n <- sync){ Π k!(r_j) | cont }`
restoring all read knowledge-base entries before continuing with `cont` (§7.1.2). -/
@[expose]
def readJoin (kbReg sync : Chan) (n : ℕ) (cont : RhoProc Chan Z State) : RhoProc Chan Z State :=
  RhoProc.forJoin (List.replicate n (sync, none)) (.par (RhoProc.sendVars kbReg 0 n) cont)

/-- Protocol body following the optional `ite` check. -/
@[expose]
def afterIteBody (kbReg workReg sync : Chan) (act : ProtocolAction Chan Z State) :
    RhoProc Chan Z State :=
  match act.kbReads with
  | [] => delAndFinish kbReg act.kbDels act.finalSends act.target
  | _ :: _ =>
      .new sync
        (.par
          (RhoProc.parList (act.kbReads.map (readWorker kbReg workReg sync)))
          (readJoin kbReg sync act.kbReads.length
            (delAndFinish kbReg act.kbDels act.finalSends act.target)))

/-- Full continuation body executed after step 1 consumes `act.guard`. -/
@[expose]
def actionBody (kbReg workReg sync : Chan) (act : ProtocolAction Chan Z State) :
    RhoProc Chan Z State :=
  if act.useIte then
    .ite true (.par (groundParSends act.iteSends) (afterIteBody kbReg workReg sync act)) act.iteElse
  else
    afterIteBody kbReg workReg sync act

/-- Compile one `ProtocolAction` into a guarded branch `(guard, body)` of `⟦S⟧_E`. -/
@[expose]
def compileBranch (kbReg workReg sync : Chan) (act : ProtocolAction Chan Z State) :
    List (Chan × Option (RhoProc Chan Z State)) × RhoProc Chan Z State :=
  (act.guard.map fun e ↦ (e.1, some (.ground e.2)), actionBody kbReg workReg sync act)

theorem sendGround_inj :
    Function.Injective (sendGround (Chan := Chan) (Z := Z) (State := State)) := by
  intro a b h
  rcases a with ⟨c₁, z₁⟩
  rcases b with ⟨c₂, z₂⟩
  simp only [sendGround, RhoProc.send.injEq, RhoProc.ground.injEq] at h
  exact Prod.ext h.1 h.2

theorem sendsMset_add (m₁ m₂ : Multiset (Chan × Z)) :
    sendsMset (State := State) (m₁ + m₂) = sendsMset m₁ + sendsMset m₂ :=
  Multiset.map_add _ _ _

@[simp] theorem sendsMset_zero :
    sendsMset (Chan := Chan) (Z := Z) (State := State) 0 = 0 := rfl

@[simp] theorem sendsMset_cons (e : Chan × Z) (m : Multiset (Chan × Z)) :
    sendsMset (State := State) (e ::ₘ m) = .send e.1 (.ground e.2) ::ₘ sendsMset m :=
  Multiset.map_cons _ _ _

@[simp] theorem sendsMset_singleton (e : Chan × Z) :
    sendsMset (State := State) {e} = {.send e.1 (.ground e.2)} := rfl

theorem sendsMset_coe (l : List (Chan × Z)) :
    sendsMset (State := State) (l : Multiset (Chan × Z)) =
      Multiset.ofList (l.map fun e ↦ RhoProc.send (ProcId := State) e.1 (.ground e.2)) := rfl

theorem sendsMset_map {α : Type*} (f : α → Chan × Z) (m : Multiset α) :
    sendsMset (State := State) (m.map f) = m.map (fun x ↦ .send (f x).1 (.ground (f x).2)) :=
  Multiset.map_map _ _ _

@[simp] theorem freeChans_sendGround [DecidableEq Chan] (callFree : State → Finset Chan)
    (e : Chan × Z) :
    RhoProc.freeChans callFree (sendGround e) = {e.1} := by
  simp [sendGround]

@[simp] theorem groundParSends_nil :
    groundParSends (Chan := Chan) (Z := Z) (State := State) [] = .nil := rfl

@[simp] theorem groundParSends_cons (e : Chan × Z) (rest : List (Chan × Z)) :
    groundParSends (State := State) (e :: rest) =
      .par (.send e.1 (.ground e.2)) (groundParSends rest) := rfl

theorem groundParSends_eq_parSends (l : List (Chan × Z)) :
    groundParSends (State := State) l = RhoProc.parSends (l.map fun e ↦ (e.1, .ground e.2)) := rfl

@[simp] theorem exposedSends_groundParSends [DecidableEq Chan] (callFree : State → Finset Chan)
    (l : List (Chan × Z)) :
    RhoProc.exposedSends callFree (groundParSends l) =
      ((l.map fun e ↦ (e.1, RhoProc.ground e.2) :
        List (Chan × RhoProc Chan Z State)) : Multiset _) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
      simp only [groundParSends_cons, RhoProc.exposedSends_par, RhoProc.exposedSends_send, ih,
        List.map_cons, Multiset.cons_coe, Multiset.singleton_add]

@[simp] theorem scopeView_readWorker [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg workReg sync : Chan) (rw : Z × Z) :
    RhoProc.scopeView callFree sync (readWorker kbReg workReg sync rw) =
      ({readWorker kbReg workReg sync rw}, 0) := rfl

@[simp] theorem scopeView_readJoin [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg sync : Chan) (n : ℕ) (cont : RhoProc Chan Z State) :
    RhoProc.scopeView callFree sync (readJoin kbReg sync n cont) =
      ({readJoin kbReg sync n cont}, 0) := rfl

@[simp] theorem exposedSends_readWorker [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg workReg sync : Chan) (rw : Z × Z) :
    RhoProc.exposedSends callFree (readWorker kbReg workReg sync rw) = 0 := rfl

@[simp] theorem exposedSends_readJoin [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg sync : Chan) (n : ℕ) (cont : RhoProc Chan Z State) :
    RhoProc.exposedSends callFree (readJoin kbReg sync n cont) = 0 := rfl

theorem readWorker_eq_choice (kbReg workReg sync : Chan) (rw : Z × Z) :
    readWorker (State := State) kbReg workReg sync rw =
      .choice [([(kbReg, some (.ground rw.1))],
        .par (.send workReg (.ground rw.2)) (.send sync (.ground rw.1)))] := rfl

theorem readJoin_eq_choice (kbReg sync : Chan) (n : ℕ) (cont : RhoProc Chan Z State) :
    readJoin kbReg sync n cont =
      .choice [(List.replicate n (sync, none), .par (RhoProc.sendVars kbReg 0 n) cont)] := rfl

@[simp] theorem delAndFinish_nil (kbReg : Chan) (finalSends : List (Chan × Z)) (target : State) :
    delAndFinish kbReg [] finalSends target = .par (groundParSends finalSends) (.call target) :=
  rfl

theorem delAndFinish_cons_eq_choice (kbReg : Chan) (d : Z) (ds : List Z)
    (finalSends : List (Chan × Z)) (target : State) :
    delAndFinish kbReg (d :: ds) finalSends target =
      .choice [(((d :: ds).map fun x ↦ (kbReg, some (.ground x))),
        .par (groundParSends finalSends) (.call target))] := rfl

@[simp] theorem scopeView_delAndFinish_cons [DecidableEq Chan] (callFree : State → Finset Chan)
    (sync kbReg : Chan) (d : Z) (ds : List Z) (finalSends : List (Chan × Z)) (target : State) :
    RhoProc.scopeView callFree sync (delAndFinish kbReg (d :: ds) finalSends target) =
      ({delAndFinish kbReg (d :: ds) finalSends target}, 0) := rfl

@[simp] theorem delAndFinish_cons_ne_send (kbReg : Chan) (d : Z) (ds : List Z)
    (finalSends : List (Chan × Z)) (target : State) (c : Chan) (m : RhoProc Chan Z State) :
    delAndFinish kbReg (d :: ds) finalSends target ≠ .send c m := by
  simp [delAndFinish, RhoProc.forJoin_eq_choice]

@[simp] theorem delAndFinish_cons_ne_call (kbReg : Chan) (d : Z) (ds : List Z)
    (finalSends : List (Chan × Z)) (target S' : State) :
    delAndFinish kbReg (d :: ds) finalSends target ≠ .call S' := by
  simp [delAndFinish, RhoProc.forJoin_eq_choice]

@[simp] theorem delAndFinish_cons_ne_ite (kbReg : Chan) (d : Z) (ds : List Z)
    (finalSends : List (Chan × Z)) (target : State) (b : Bool) (p q : RhoProc Chan Z State) :
    delAndFinish kbReg (d :: ds) finalSends target ≠ .ite b p q := by
  simp [delAndFinish, RhoProc.forJoin_eq_choice]

@[simp] theorem delAndFinish_cons_ne_drop (kbReg : Chan) (d : Z) (ds : List Z)
    (finalSends : List (Chan × Z)) (target : State) (p : RhoProc Chan Z State) :
    delAndFinish kbReg (d :: ds) finalSends target ≠ .drop p := by
  simp [delAndFinish, RhoProc.forJoin_eq_choice]

@[simp] theorem afterIteBody_nil (kbReg workReg sync : Chan)
    (act : ProtocolAction Chan Z State) (h : act.kbReads = []) :
    afterIteBody kbReg workReg sync act =
      delAndFinish kbReg act.kbDels act.finalSends act.target := by
  simp [afterIteBody, h]

theorem afterIteBody_cons (kbReg workReg sync : Chan)
    (act : ProtocolAction Chan Z State) (r : Z × Z) (rs : List (Z × Z))
    (h : act.kbReads = r :: rs) :
    afterIteBody kbReg workReg sync act =
      .new sync
        (.par
          (RhoProc.parList ((r :: rs).map (readWorker kbReg workReg sync)))
          (readJoin kbReg sync (r :: rs).length
            (delAndFinish kbReg act.kbDels act.finalSends act.target))) := by
  simp [afterIteBody, h]

@[simp] theorem actionBody_true (kbReg workReg sync : Chan)
    (act : ProtocolAction Chan Z State) (h : act.useIte = true) :
    actionBody kbReg workReg sync act =
      .ite true (.par (groundParSends act.iteSends) (afterIteBody kbReg workReg sync act))
        act.iteElse := by
  simp [actionBody, h]

@[simp] theorem actionBody_false (kbReg workReg sync : Chan)
    (act : ProtocolAction Chan Z State) (h : act.useIte = false) :
    actionBody kbReg workReg sync act = afterIteBody kbReg workReg sync act := by
  simp [actionBody, h]

theorem compileBranch_eq (kbReg workReg sync : Chan) (act : ProtocolAction Chan Z State) :
    compileBranch kbReg workReg sync act =
      (act.guard.map fun e ↦ (e.1, some (.ground e.2)), actionBody kbReg workReg sync act) := rfl

theorem sendGround_eq (e : Chan × Z) :
    sendGround (State := State) e = .send e.1 (.ground e.2) := rfl

theorem mem_sendsMset_iff {m : Multiset (Chan × Z)} {p : RhoProc Chan Z State} :
    p ∈ sendsMset m ↔ ∃ e ∈ m, p = sendGround e := by
  simp [sendsMset, eq_comm]

theorem sendGround_mem_sendsMset_iff {m : Multiset (Chan × Z)} {e : Chan × Z} :
    sendGround (State := State) e ∈ sendsMset m ↔ e ∈ m := by
  simp only [sendsMset, Multiset.mem_map]
  exact ⟨fun ⟨_, he', hEq⟩ ↦ sendGround_inj hEq ▸ he', fun h ↦ ⟨e, h, rfl⟩⟩

theorem scopeView_groundParSends [DecidableEq Chan] (callFree : State → Finset Chan)
    (sync : Chan) (l : List (Chan × Z)) :
    RhoProc.scopeView callFree sync (groundParSends l) = (sendsMset (l : Multiset _), 0) := by
  simp only [groundParSends, RhoProc.scopeView_parSends, sendsMset]
  refine Prod.ext ?_ rfl
  rw [Multiset.map_coe, List.map_map]
  rfl

theorem noFreeVars_groundParSends (depth : ℕ) (l : List (Chan × Z)) :
    RhoProc.noFreeVars (ProcId := State) depth (groundParSends l) := by
  refine RhoProc.noFreeVars_parSends fun e he ↦ ?_
  rcases List.mem_map.mp he with ⟨_, _, rfl⟩
  trivial

theorem noFreeVars_delAndFinish (kbReg : Chan) (kbDels : List Z)
    (finalSends : List (Chan × Z)) (target : State) (depth : ℕ) :
    RhoProc.noFreeVars depth (delAndFinish kbReg kbDels finalSends target) := by
  cases kbDels with
  | nil => exact ⟨noFreeVars_groundParSends depth finalSends, trivial⟩
  | cons d ds =>
      refine ⟨?_, ⟨noFreeVars_groundParSends _ finalSends, trivial⟩, trivial⟩
      suffices ∀ l : List Z,
          RhoProc.noFreeVars.noFreeVarsGuard (ProcId := State) depth
            (l.map fun x ↦ (kbReg, some (.ground x))) from this (d :: ds)
      intro l
      induction l with
      | nil => trivial
      | cons _ _ ih => exact ⟨trivial, ih⟩

theorem noOtherNew_groundParSends (sync : Chan) (l : List (Chan × Z)) :
    RhoProc.NoOtherNew (ProcId := State) sync (groundParSends l) := by
  refine RhoProc.noOtherNew_parSends fun e he ↦ ?_
  rcases List.mem_map.mp he with ⟨_, _, rfl⟩
  trivial

theorem noOtherNew_delAndFinish (sync kbReg : Chan) (kbDels : List Z)
    (finalSends : List (Chan × Z)) (target : State) :
    RhoProc.NoOtherNew sync (delAndFinish kbReg kbDels finalSends target) := by
  cases kbDels with
  | nil => exact ⟨noOtherNew_groundParSends sync finalSends, trivial⟩
  | cons d ds =>
      refine ⟨?_, ⟨noOtherNew_groundParSends sync finalSends, trivial⟩, trivial⟩
      suffices ∀ l : List Z,
          RhoProc.NoOtherNew.NoOtherNewGuard (ProcId := State) sync
            (l.map fun x ↦ (kbReg, some (.ground x))) from this (d :: ds)
      intro l
      induction l with
      | nil => trivial
      | cons _ _ ih => exact ⟨trivial, ih⟩

theorem noOtherNew_readWorker (sync kbReg workReg : Chan) (rw : Z × Z) :
    RhoProc.NoOtherNew (ProcId := State) sync (readWorker kbReg workReg sync rw) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem noOtherNew_readJoin (sync kbReg : Chan) (n : ℕ)
    {cont : RhoProc Chan Z State} (hcont : RhoProc.NoOtherNew sync cont) :
    RhoProc.NoOtherNew sync (readJoin kbReg sync n cont) := by
  refine ⟨?_, ⟨RhoProc.noOtherNew_sendVars sync kbReg 0 n, hcont⟩, trivial⟩
  induction n with
  | zero => trivial
  | succ k ih => simpa [List.replicate_succ, RhoProc.NoOtherNew.NoOtherNewGuard] using ih

theorem noOtherNew_afterIteBody (kbReg workReg sync : Chan)
    (act : ProtocolAction Chan Z State) :
    RhoProc.NoOtherNew sync (afterIteBody kbReg workReg sync act) := by
  unfold afterIteBody
  cases h : act.kbReads with
  | nil => exact noOtherNew_delAndFinish sync kbReg act.kbDels act.finalSends act.target
  | cons r rs =>
      refine ⟨rfl, ?_, noOtherNew_readJoin sync kbReg _
        (noOtherNew_delAndFinish sync kbReg act.kbDels act.finalSends act.target)⟩
      refine RhoProc.noOtherNew_parList fun p hp ↦ ?_
      rcases List.mem_map.mp hp with ⟨rw, _, rfl⟩
      exact noOtherNew_readWorker sync kbReg workReg rw

theorem freeChans_groundParSends [DecidableEq Chan] (callFree : State → Finset Chan)
    (l : List (Chan × Z)) {x : Chan} :
    x ∈ RhoProc.freeChans callFree (groundParSends l) ↔ ∃ e ∈ l, x = e.1 := by
  rw [groundParSends, RhoProc.freeChans_parSends]
  constructor
  · rintro ⟨e, he, hx⟩
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    rcases hx with rfl | hx'
    · exact ⟨e', he', rfl⟩
    · simp at hx'
  · rintro ⟨e, he, rfl⟩
    exact ⟨(e.1, .ground e.2), List.mem_map.mpr ⟨e, he, rfl⟩, Or.inl rfl⟩

theorem sync_mem_freeChans_readWorker [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg workReg sync : Chan) (rw : Z × Z) :
    sync ∈ RhoProc.freeChans callFree (readWorker kbReg workReg sync rw) := by
  simp [readWorker]

theorem sync_mem_freeChans_readJoin [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg sync : Chan) {n : ℕ} (hn : 0 < n) (cont : RhoProc Chan Z State) :
    sync ∈ RhoProc.freeChans callFree (readJoin kbReg sync n cont) := by
  cases n with
  | zero => omega
  | succ k =>
      simp [readJoin, List.replicate_succ]

private theorem mem_freeChansGuard_kbDels [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg : Chan) (l : List Z) {x : Chan}
    (h : x ∈ RhoProc.freeChans.freeChansGuard callFree
      (l.map fun y ↦ (kbReg, some (RhoProc.ground y)))) : x = kbReg := by
  induction l with
  | nil => simp at h
  | cons _ _ ih =>
      simp only [List.map_cons, RhoProc.freeChansGuard_cons_some, RhoProc.freeChans_ground,
        Finset.empty_union, Finset.mem_insert] at h
      exact h.elim id ih

private theorem mem_freeChansGuard_replicate [DecidableEq Chan] (callFree : State → Finset Chan)
    (sync : Chan) (k : ℕ) {x : Chan}
    (h : x ∈ RhoProc.freeChans.freeChansGuard callFree
      (List.replicate k (sync, (none : Option (RhoProc Chan Z State))))) : x = sync := by
  induction k with
  | zero => simp at h
  | succ k ih =>
      simp only [List.replicate_succ, RhoProc.freeChansGuard_cons_none, Finset.mem_insert] at h
      exact h.elim id ih

theorem freeChans_delAndFinish_subset [DecidableEq Chan] (callFree : State → Finset Chan)
    (nonSync : Finset Chan) (kbReg : Chan) (kbDels : List Z) (finalSends : List (Chan × Z))
    (target : State) (hcall : callFree target ⊆ nonSync) (hkb : kbReg ∈ nonSync)
    (hfin : ∀ e ∈ finalSends, e.1 ∈ nonSync) :
    RhoProc.freeChans callFree (delAndFinish kbReg kbDels finalSends target) ⊆ nonSync := by
  intro x hx
  cases kbDels with
  | nil =>
      simp only [delAndFinish_nil, RhoProc.freeChans_par, RhoProc.freeChans_call,
        Finset.mem_union] at hx
      rcases hx with h1 | h2
      · rcases (freeChans_groundParSends callFree finalSends).mp h1 with ⟨e, he, rfl⟩
        exact hfin e he
      · exact hcall h2
  | cons d ds =>
      simp only [delAndFinish, RhoProc.freeChans_forJoin, RhoProc.freeChans_par,
        RhoProc.freeChans_call, Finset.mem_union] at hx
      rcases hx with hg | (hfin_x | htar)
      · rw [mem_freeChansGuard_kbDels callFree kbReg (d :: ds) hg]; exact hkb
      · rcases (freeChans_groundParSends callFree finalSends).mp hfin_x with ⟨e, he, rfl⟩
        exact hfin e he
      · exact hcall htar

theorem freeChans_afterIteBody_subset [DecidableEq Chan] (callFree : State → Finset Chan)
    (nonSync : Finset Chan) (kbReg workReg sync : Chan)
    (act : ProtocolAction Chan Z State)
    (hcall : callFree act.target ⊆ nonSync)
    (hkb : kbReg ∈ nonSync) (hwork : workReg ∈ nonSync)
    (hfin : ∀ e ∈ act.finalSends, e.1 ∈ nonSync) :
    RhoProc.freeChans callFree (afterIteBody kbReg workReg sync act) ⊆ nonSync := by
  intro x hx
  unfold afterIteBody at hx
  cases h : act.kbReads with
  | nil =>
      rw [h] at hx
      exact freeChans_delAndFinish_subset callFree nonSync kbReg act.kbDels act.finalSends
        act.target hcall hkb hfin hx
  | cons r rs =>
      rw [h] at hx
      simp only [RhoProc.freeChans_new, RhoProc.freeChans_par, Finset.mem_erase,
        Finset.mem_union] at hx
      rcases hx with ⟨hxs, hworkers | hjoin⟩
      · rw [RhoProc.freeChans_parList] at hworkers
        rcases hworkers with ⟨p, hp, hxp⟩
        rcases List.mem_map.mp hp with ⟨rw, _, rfl⟩
        simp only [readWorker, RhoProc.freeChans_forOne_some, RhoProc.freeChans_ground,
          RhoProc.freeChans_par, RhoProc.freeChans_send, Finset.mem_union, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hxp
        rcases hxp with rfl | rfl | rfl
        · exact hkb
        · exact hwork
        · exact False.elim (hxs rfl)
      · simp only [readJoin, RhoProc.freeChans_forJoin, RhoProc.freeChans_par,
          Finset.mem_union] at hjoin
        rcases hjoin with hg | (hvars | hdel)
        · exact False.elim (hxs (mem_freeChansGuard_replicate callFree sync _ hg))
        · have hsub := RhoProc.freeChans_sendVars_subset callFree kbReg 0 (r :: rs).length hvars
          simp only [Finset.mem_singleton] at hsub
          rw [hsub]; exact hkb
        · exact freeChans_delAndFinish_subset callFree nonSync kbReg act.kbDels act.finalSends
            act.target hcall hkb hfin hdel

theorem scopeView_delAndFinish_noSync [DecidableEq Chan] (callFree : State → Finset Chan)
    (sync kbReg : Chan) (kbDels : List Z) (finalSends : List (Chan × Z)) (target : State)
    (hcall : sync ∉ callFree target) (hkb : kbReg ≠ sync)
    (hfin : ∀ e ∈ finalSends, e.1 ≠ sync) :
    ∀ a ∈ (RhoProc.scopeView callFree sync (delAndFinish kbReg kbDels finalSends target)).1,
      sync ∉ RhoProc.freeChans callFree a := by
  intro a ha hs
  have hmem := RhoProc.mem_freeChans_sync_of_mem_scopeView_fst callFree sync _ a ha hs
  cases kbDels with
  | nil =>
      simp only [delAndFinish_nil, RhoProc.freeChans_par, RhoProc.freeChans_call,
        Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · rcases (freeChans_groundParSends callFree finalSends).mp h1 with ⟨e, he, hEq⟩
        exact hfin e he hEq.symm
      · exact hcall h2
  | cons d ds =>
      simp only [delAndFinish, RhoProc.freeChans_forJoin, RhoProc.freeChans_par,
        RhoProc.freeChans_call, Finset.mem_union] at hmem
      rcases hmem with hg | (hfin_s | htar)
      · exact hkb (mem_freeChansGuard_kbDels callFree kbReg (d :: ds) hg).symm
      · rcases (freeChans_groundParSends callFree finalSends).mp hfin_s with ⟨e, he, hEq⟩
        exact hfin e he hEq.symm
      · exact hcall htar

theorem scopeView_delAndFinish_snd [DecidableEq Chan] (callFree : State → Finset Chan)
    (sync kbReg : Chan) (kbDels : List Z) (finalSends : List (Chan × Z)) (target : State) :
    (RhoProc.scopeView callFree sync (delAndFinish kbReg kbDels finalSends target)).2 = 0 := by
  cases kbDels <;> simp [delAndFinish, scopeView_groundParSends]

theorem scopeView_parList_readWorkers [DecidableEq Chan] (callFree : State → Finset Chan)
    (kbReg workReg sync : Chan) (rs : List (Z × Z)) :
    RhoProc.scopeView callFree sync
      (RhoProc.parList (rs.map (readWorker (State := State) kbReg workReg sync))) =
      ((rs.map (readWorker (State := State) kbReg workReg sync) :
        Multiset (RhoProc Chan Z State)), 0) := by
  induction rs with
  | nil => simp
  | cons rw rest ih =>
      simp only [List.map_cons, RhoProc.parList_cons, RhoProc.scopeView_par, scopeView_readWorker,
        ih, add_zero, Multiset.cons_coe, Multiset.singleton_add]

theorem scopeView_parList_sends [DecidableEq Chan] (callFree : State → Finset Chan)
    (sync c : Chan) (ms : List (RhoProc Chan Z State)) :
    RhoProc.scopeView callFree sync (RhoProc.parList (ms.map (RhoProc.send c))) =
      ((ms.map (RhoProc.send c) : Multiset (RhoProc Chan Z State)), 0) := by
  induction ms with
  | nil => simp
  | cons m rest ih =>
      simp only [List.map_cons, RhoProc.parList_cons, RhoProc.scopeView_par, RhoProc.scopeView_send,
        ih, add_zero, Multiset.cons_coe, Multiset.singleton_add]

theorem not_baseStep_of_all_sends {defs : State → RhoProc Chan Z State}
    {lhs : Multiset (RhoProc Chan Z State)} {rhs : RhoProc Chan Z State}
    (hb : RhoProc.BaseStep defs lhs rhs)
    (hall : ∀ a ∈ lhs, ∃ c m, a = .send c m) : False := by
  cases hb with
  | comm _hmem _hm =>
      rename_i branches g body sends env
      rcases hall (.choice branches) (by simp) with ⟨_, _, h⟩
      cases h
  | iteTrue _ =>
      rename_i q
      rcases hall (.ite true rhs q) (by simp) with ⟨_, _, h⟩
      cases h
  | iteFalse _ =>
      rename_i p
      rcases hall (.ite false p rhs) (by simp) with ⟨_, _, h⟩
      cases h
  | callUnfold id =>
      rcases hall (.call id) (by simp) with ⟨_, _, h⟩
      cases h
  | dropQuote =>
      rcases hall (.drop rhs) (by simp) with ⟨_, _, h⟩
      cases h

end Protocol

/-- Specification of a source barbed system and its commit-protocol compilation to ρ-calculus /
rholang (§7.1–§7.4). -/
structure ProtocolSpec (Chan : Type u) (Z : Type v) (State : Type w) (Barb : Type b)
    [DecidableEq Chan] [DecidableEq Z] [DecidableEq State] where
  /-- Source barbed reduction system. -/
  srcSys : BarbedSystem State Barb
  /-- Knowledge-base channel `k`. -/
  kbReg : Chan
  /-- Workspace channel `w`. -/
  workReg : Chan
  /-- Private synchronization channel `s`. -/
  sync : Chan
  /-- Finite channel interface of recursive calls. -/
  nonSyncChans : Finset Chan
  /-- `kbReg` belongs to `nonSyncChans`. -/
  kbReg_mem : kbReg ∈ nonSyncChans
  /-- `workReg` belongs to `nonSyncChans`. -/
  workReg_mem : workReg ∈ nonSyncChans
  /-- `sync` is disjoint from `nonSyncChans`. -/
  sync_not_mem : sync ∉ nonSyncChans
  /-- Multiset of `(channel, ground value)` messages representing `⟦S⟧_C`. -/
  configMset : State → Multiset (Chan × Z)
  /-- All configuration channels lie in `nonSyncChans`. -/
  config_mem_nonSync : ∀ S e, e ∈ configMset S → e.1 ∈ nonSyncChans
  /-- Embedding of observable barbs into `(channel, ground value)` pairs. -/
  barbToSend : Barb → Chan × Z
  /-- Observable barbs never live on `kbReg`. -/
  barb_ne_kbReg : ∀ μ, (barbToSend μ).1 ≠ kbReg
  /-- Observable barbs lie in `nonSyncChans`. -/
  barb_mem_nonSync : ∀ μ, (barbToSend μ).1 ∈ nonSyncChans
  /-- Source immediate barbs coincide with membership in `configMset`. -/
  barb_iff_mem_config : ∀ S μ, srcSys.barb S μ ↔ barbToSend μ ∈ configMset S
  /-- Finite list of enabled protocol actions out of each source state `S`. -/
  actions : State → List (ProtocolAction Chan Z State)
  /-- Exact 1-to-1 correspondence between source steps and enabled protocol actions. -/
  step_iff_exists_action : ∀ S S', srcSys.Step S S' ↔ ∃ act ∈ actions S, act.target = S'
  /-- Well-formedness and multiset accounting invariants for every enabled protocol action. -/
  action_spec : ∀ S act, act ∈ actions S →
    (∀ e ∈ act.guard, e.1 ∈ nonSyncChans) ∧
    (act.useIte = false → act.iteSends = []) ∧
    (∀ e ∈ act.iteSends, e.1 ∈ nonSyncChans) ∧
    RhoProc.NoOtherNew sync act.iteElse ∧
    RhoProc.freeChans (fun _ ↦ nonSyncChans) act.iteElse ⊆ nonSyncChans ∧
    (∀ e ∈ act.finalSends, e.1 ∈ nonSyncChans) ∧
    ∃ rem : Multiset (Chan × Z),
      configMset S =
        (act.guard : Multiset _) +
        ((act.kbReads.map fun rw ↦ (kbReg, rw.1) : List _) : Multiset _) +
        ((act.kbDels.map fun d ↦ (kbReg, d) : List _) : Multiset _) + rem ∧
      configMset act.target =
        (act.iteSends : Multiset _) +
        ((act.kbReads.map fun rw ↦ (kbReg, rw.1) : List _) : Multiset _) +
        ((act.kbReads.map fun rw ↦ (workReg, rw.2) : List _) : Multiset _) +
        (act.finalSends : Multiset _) + rem

namespace ProtocolSpec

variable {Chan : Type u} {Z : Type v} {State : Type w} {Barb : Type b}
variable [DecidableEq Chan] [DecidableEq Z] [DecidableEq State]
variable (spec : ProtocolSpec Chan Z State Barb)

/-- Constant free-channel interface `callFree` for recursive state evaluators. -/
@[expose]
def callFree (_ : State) : Finset Chan :=
  spec.nonSyncChans

/-- Compiled space configuration `⟦S⟧_C` as a parallel composition of ground sends. -/
@[expose]
noncomputable def compileConfig (S : State) : RhoProc Chan Z State :=
  RhoProc.parOfMultiset (Protocol.sendsMset (spec.configMset S))

/-- Compiled space evaluator `⟦S⟧_E = Σ_r ⟦S⟧_r` as a guarded summation of compiled actions. -/
@[expose]
def compileDefs (S : State) : RhoProc Chan Z State :=
  .choice ((spec.actions S).map (Protocol.compileBranch spec.kbReg spec.workReg spec.sync))

/-- Compiled full process `⟦S⟧_M = ⟦S⟧_C | call S`. -/
@[expose]
noncomputable def compileState (S : State) : RhoProc Chan Z State :=
  .par (spec.compileConfig S) (.call S)

/-- Target ρ-calculus / rholang barbed reduction system observing `spec.barbToSend`. -/
@[expose]
def targetSys : BarbedSystem (RhoProc Chan Z State) Barb :=
  BarbedSystem.ofStep
    (RhoProc.RhoStep spec.compileDefs spec.callFree)
    (fun P μ ↦
      RhoProc.RhoBarb spec.callFree (spec.barbToSend μ).1 (.ground (spec.barbToSend μ).2) P)

theorem kbReg_ne_sync : spec.kbReg ≠ spec.sync :=
  fun h ↦ spec.sync_not_mem (h ▸ spec.kbReg_mem)

theorem workReg_ne_sync : spec.workReg ≠ spec.sync :=
  fun h ↦ spec.sync_not_mem (h ▸ spec.workReg_mem)

theorem closedDefs : RhoProc.ClosedDefs spec.compileDefs spec.callFree := by
  intro S x hx
  simp only [compileDefs, RhoProc.freeChans_choice] at hx
  have hmem : ∀ bs : List (ProtocolAction Chan Z State),
      (∀ act ∈ bs, act ∈ spec.actions S) →
      x ∈ RhoProc.freeChans.freeChansBranches spec.callFree
        (bs.map (Protocol.compileBranch spec.kbReg spec.workReg spec.sync)) →
      x ∈ spec.nonSyncChans := by
    intro bs hbs hxb
    induction bs with
    | nil => simp at hxb
    | cons act rest ih =>
        have hact := spec.action_spec S act (hbs act (by simp))
        simp only [List.map_cons, Protocol.compileBranch, RhoProc.freeChansBranches_cons,
          Finset.mem_union] at hxb
        rcases hxb with (hg | hbody) | hrest
        · suffices ∀ l : List (Chan × Z), (∀ e ∈ l, e.1 ∈ spec.nonSyncChans) →
              x ∈ RhoProc.freeChans.freeChansGuard spec.callFree
                (l.map fun e ↦ (e.1, some (.ground e.2))) →
              x ∈ spec.nonSyncChans from this act.guard hact.1 hg
          intro l hl hgl
          induction l with
          | nil => simp at hgl
          | cons e es ihl =>
              simp only [List.map_cons, RhoProc.freeChansGuard_cons_some, RhoProc.freeChans_ground,
                Finset.empty_union, Finset.mem_insert] at hgl
              exact hgl.elim (fun hEq ↦ hEq ▸ hl e (by simp))
                (ihl fun e' he' ↦ hl e' (by simp [he']))
        · unfold Protocol.actionBody at hbody
          split_ifs at hbody
          · simp only [RhoProc.freeChans_ite, RhoProc.freeChans_par, Finset.mem_union] at hbody
            rcases hbody with (hite | hafter) | helse
            · rcases (Protocol.freeChans_groundParSends spec.callFree act.iteSends).mp hite with
                ⟨e, he, rfl⟩
              exact hact.2.2.1 e he
            · exact Protocol.freeChans_afterIteBody_subset spec.callFree spec.nonSyncChans
                spec.kbReg spec.workReg spec.sync act (Finset.Subset.refl _) spec.kbReg_mem
                spec.workReg_mem hact.2.2.2.2.2.1 hafter
            · exact hact.2.2.2.2.1 helse
          · exact Protocol.freeChans_afterIteBody_subset spec.callFree spec.nonSyncChans
              spec.kbReg spec.workReg spec.sync act (Finset.Subset.refl _) spec.kbReg_mem
              spec.workReg_mem hact.2.2.2.2.2.1 hbody
        · exact ih (fun a ha ↦ hbs a (by simp [ha])) hrest
  exact hmem (spec.actions S) (fun _ h ↦ h) hx

theorem noOtherNew_defs (S : State) : RhoProc.NoOtherNew spec.sync (spec.compileDefs S) := by
  simp only [compileDefs, RhoProc.noOtherNew_choice]
  suffices ∀ bs : List (ProtocolAction Chan Z State), (∀ act ∈ bs, act ∈ spec.actions S) →
      RhoProc.NoOtherNew.NoOtherNewBranches spec.sync
        (bs.map (Protocol.compileBranch spec.kbReg spec.workReg spec.sync)) from
    this (spec.actions S) (fun _ h ↦ h)
  intro bs hbs
  induction bs with
  | nil => trivial
  | cons act rest ih =>
      have hact := spec.action_spec S act (hbs act (by simp))
      refine ⟨?_, ?_, ih (fun a ha ↦ hbs a (by simp [ha]))⟩
      · suffices ∀ l : List (Chan × Z),
            RhoProc.NoOtherNew.NoOtherNewGuard (ProcId := State) spec.sync
              (l.map fun e ↦ (e.1, some (.ground e.2))) from this act.guard
        intro l
        induction l with
        | nil => trivial
        | cons _ _ ihl => exact ⟨trivial, ihl⟩
      · unfold Protocol.actionBody
        split_ifs
        · exact ⟨⟨Protocol.noOtherNew_groundParSends spec.sync act.iteSends,
            Protocol.noOtherNew_afterIteBody spec.kbReg spec.workReg spec.sync act⟩,
            hact.2.2.2.1⟩
        · exact Protocol.noOtherNew_afterIteBody spec.kbReg spec.workReg spec.sync act

theorem noOtherNew_parOfMultiset_sends (m : Multiset (Chan × Z)) :
    RhoProc.NoOtherNew spec.sync
      (RhoProc.parOfMultiset (Protocol.sendsMset (State := State) m)) := by
  refine RhoProc.noOtherNew_parOfMultiset _ fun p hp ↦ ?_
  rcases Protocol.mem_sendsMset_iff.mp hp with ⟨_, _, rfl⟩
  trivial

theorem scopeView_parOfMultiset_sends (m : Multiset (Chan × Z)) :
    RhoProc.scopeView spec.callFree spec.sync
      (RhoProc.parOfMultiset (Protocol.sendsMset (State := State) m)) =
      (Protocol.sendsMset m, 0) := by
  refine RhoProc.scopeView_parOfMultiset_atomic spec.callFree spec.sync _ fun p hp ↦ ?_
  rcases Protocol.mem_sendsMset_iff.mp hp with ⟨_, _, rfl⟩
  rfl

theorem scopeView_compileConfig (S : State) :
    RhoProc.scopeView spec.callFree spec.sync (spec.compileConfig S) =
      (Protocol.sendsMset (spec.configMset S), 0) :=
  spec.scopeView_parOfMultiset_sends (spec.configMset S)

@[simp] theorem scopeView_compileDefs (S : State) :
    RhoProc.scopeView spec.callFree spec.sync (spec.compileDefs S) =
      ({spec.compileDefs S}, 0) := rfl

theorem compileDefs_eq_choice (S : State) :
    spec.compileDefs S =
      .choice ((spec.actions S).map (Protocol.compileBranch spec.kbReg spec.workReg spec.sync)) :=
  rfl

@[simp] theorem compileDefs_ne_send (S : State) (c : Chan) (m : RhoProc Chan Z State) :
    spec.compileDefs S ≠ .send c m := by
  simp [compileDefs]

@[simp] theorem compileDefs_ne_call (S S' : State) :
    spec.compileDefs S ≠ .call S' := by
  simp [compileDefs]

@[simp] theorem compileDefs_ne_ite (S : State) (b : Bool) (p q : RhoProc Chan Z State) :
    spec.compileDefs S ≠ .ite b p q := by
  simp [compileDefs]

@[simp] theorem compileDefs_ne_drop (S : State) (p : RhoProc Chan Z State) :
    spec.compileDefs S ≠ .drop p := by
  simp [compileDefs]

theorem scopeView_compileState (S : State) :
    RhoProc.scopeView spec.callFree spec.sync (spec.compileState S) =
      (Protocol.sendsMset (spec.configMset S) + {.call S}, 0) := by
  simp [compileState, spec.scopeView_compileConfig]

theorem noDeepOtherNew_compileState (S : State) :
    RhoProc.NoDeepOtherNew spec.callFree spec.sync (spec.compileState S) :=
  ⟨(spec.noOtherNew_parOfMultiset_sends (spec.configMset S)).toNoDeepOtherNew, trivial⟩

/-- Ready relation: `P` has `NoDeepOtherNew` and its `scopeView` represents `compileState S`
either before or after unfolding `call S` into `compileDefs S`. -/
@[expose]
def Ready (S : State) (P : RhoProc Chan Z State) : Prop :=
  RhoProc.NoDeepOtherNew spec.callFree spec.sync P ∧
    (RhoProc.scopeView spec.callFree spec.sync P =
        (Protocol.sendsMset (spec.configMset S) + {.call S}, 0) ∨
     RhoProc.scopeView spec.callFree spec.sync P =
        (Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S}, 0))

/-- Intermediate protocol relation `Proto S' P`: `P` has committed to target state `S'` and sits
in Phase 0 (`ite`), Phase 1 (`new sync` read-restore), or Phase 2 (`kbDels` deletion). -/
inductive Proto (S' : State) (P : RhoProc Chan Z State) : Prop where
  | itePhase (act : ProtocolAction Chan Z State) (rem : Multiset (Chan × Z))
      (hno : RhoProc.NoDeepOtherNew spec.callFree spec.sync P)
      (htar : act.target = S')
      (huse : act.useIte = true)
      (hiteSends : ∀ e ∈ act.iteSends, e.1 ∈ spec.nonSyncChans)
      (hiteElse : RhoProc.NoOtherNew spec.sync act.iteElse)
      (hfin : ∀ e ∈ act.finalSends, e.1 ∈ spec.nonSyncChans)
      (hrem : ∀ e ∈ rem, e.1 ∈ spec.nonSyncChans)
      (hcfg : spec.configMset S' =
        (act.iteSends : Multiset _) +
        ((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
        ((act.kbReads.map fun rw ↦ (spec.workReg, rw.2) : List _) : Multiset _) +
        (act.finalSends : Multiset _) + rem)
      (hview : RhoProc.scopeView spec.callFree spec.sync P =
        (Protocol.sendsMset
            (((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
             ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + rem) +
          {.ite true (.par (Protocol.groundParSends act.iteSends)
              (Protocol.afterIteBody spec.kbReg spec.workReg spec.sync act)) act.iteElse},
         0)) : Proto S' P
  | readPhase (n : ℕ) (hn : 0 < n)
      (pendingReads : Multiset (Z × Z)) (onSync : Multiset Z) (doneWork : Multiset Z)
      (kbDels : List Z) (finalSends : List (Chan × Z)) (baseSends : Multiset (Chan × Z))
      (hno : RhoProc.NoDeepOtherNew spec.callFree spec.sync P)
      (hcard : pendingReads.card + onSync.card = n)
      (hfin : ∀ e ∈ finalSends, e.1 ∈ spec.nonSyncChans)
      (hbase : ∀ e ∈ baseSends, e.1 ∈ spec.nonSyncChans)
      (hcfg : spec.configMset S' =
        (pendingReads.map fun rw ↦ (spec.kbReg, rw.1)) +
        (onSync.map fun v ↦ (spec.kbReg, v)) +
        (pendingReads.map fun rw ↦ (spec.workReg, rw.2)) +
        (doneWork.map fun w ↦ (spec.workReg, w)) +
        (finalSends : Multiset _) + baseSends)
      (hview : RhoProc.scopeView spec.callFree spec.sync P =
        (Protocol.sendsMset
            ((pendingReads.map fun rw ↦ (spec.kbReg, rw.1)) +
             ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
             (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends),
         {(pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
           (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
           {Protocol.readJoin spec.kbReg spec.sync n
              (Protocol.delAndFinish spec.kbReg kbDels finalSends S')}})) : Proto S' P
  | delPhase (kbDels : List Z) (hne : kbDels ≠ [])
      (finalSends : List (Chan × Z)) (baseSends : Multiset (Chan × Z))
      (hno : RhoProc.NoDeepOtherNew spec.callFree spec.sync P)
      (hfin : ∀ e ∈ finalSends, e.1 ∈ spec.nonSyncChans)
      (hbase : ∀ e ∈ baseSends, e.1 ∈ spec.nonSyncChans)
      (hcfg : spec.configMset S' = (finalSends : Multiset _) + baseSends)
      (hview : RhoProc.scopeView spec.callFree spec.sync P =
        (Protocol.sendsMset
            (((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + baseSends) +
          {Protocol.delAndFinish spec.kbReg kbDels finalSends S'},
         0)) : Proto S' P

theorem ready_compileState (S : State) : spec.Ready S (spec.compileState S) :=
  ⟨spec.noDeepOtherNew_compileState S, Or.inl (spec.scopeView_compileState S)⟩

theorem barb_iff_of_ready {S : State} {P : RhoProc Chan Z State}
    (hR : spec.Ready S P) (μ : Barb) :
    spec.srcSys.barb S μ ↔ spec.targetSys.barb P μ := by
  rw [spec.barb_iff_mem_config S μ]
  change _ ↔ RhoProc.RhoBarb spec.callFree (spec.barbToSend μ).1 (.ground (spec.barbToSend μ).2) P
  rw [RhoProc.rhoBarb_iff_mem_exposedSends, RhoProc.exposedSends_eq_of_scopeView hR.1]
  rcases hR.2 with h1 | h2
  · rw [h1]
    simp only [Multiset.mem_add, Multiset.mem_singleton, reduceCtorEq, or_false]
    exact Protocol.sendGround_mem_sendsMset_iff.symm
  · rw [h2]
    simp only [Multiset.mem_add, Multiset.mem_singleton, reduceCtorEq, or_false, compileDefs]
    exact Protocol.sendGround_mem_sendsMset_iff.symm

theorem barb_compileState (S : State) (μ : Barb) :
    spec.srcSys.barb S μ ↔ spec.targetSys.barb (spec.compileState S) μ :=
  spec.barb_iff_of_ready (spec.ready_compileState S) μ

theorem proto_barb {S' : State} {P : RhoProc Chan Z State}
    (hP : spec.Proto S' P) (μ : Barb) (hμ : spec.targetSys.barb P μ) :
    spec.srcSys.barb S' μ := by
  rw [spec.barb_iff_mem_config S' μ]
  change RhoProc.RhoBarb spec.callFree (spec.barbToSend μ).1 (.ground (spec.barbToSend μ).2) P at hμ
  rw [RhoProc.rhoBarb_iff_mem_exposedSends] at hμ
  have hneKb := spec.barb_ne_kbReg μ
  cases hP with
  | itePhase act rem hno _ _ _ _ _ _ hcfg hview =>
      rw [RhoProc.exposedSends_eq_of_scopeView hno, hview] at hμ
      simp only [Multiset.mem_add, Multiset.mem_singleton, reduceCtorEq, or_false] at hμ
      have hmem := Protocol.sendGround_mem_sendsMset_iff.mp hμ
      simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hmem
      rw [hcfg]
      rcases hmem with (⟨rw, _, hEq⟩ | ⟨d, _, hEq⟩) | hrem
      · exact False.elim (hneKb (congrArg Prod.fst hEq).symm)
      · exact False.elim (hneKb (congrArg Prod.fst hEq).symm)
      · simp [hrem]
  | readPhase n _ pendingReads onSync doneWork kbDels finalSends baseSends hno _ _ _ hcfg hview =>
      rw [RhoProc.exposedSends_eq_of_scopeView hno, hview] at hμ
      have hmem := Protocol.sendGround_mem_sendsMset_iff.mp hμ
      simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_coe, List.mem_map] at hmem
      rw [hcfg]
      rcases hmem with ((⟨rw, _, hEq⟩ | ⟨d, _, hEq⟩) | ⟨w, hw, hEq⟩) | hbase
      · exact False.elim (hneKb (congrArg Prod.fst hEq).symm)
      · exact False.elim (hneKb (congrArg Prod.fst hEq).symm)
      · rw [← hEq]
        simp only [Multiset.mem_add, Multiset.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩))
      · simp [hbase]
  | delPhase kbDels hne finalSends baseSends hno _ _ hcfg hview =>
      rw [RhoProc.exposedSends_eq_of_scopeView hno, hview] at hμ
      have hnotSend : ∀ c v,
          Protocol.delAndFinish spec.kbReg kbDels finalSends S' ≠ .send c v := by
        cases kbDels with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => intro c v h; cases h
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hμ
      rcases hμ with hsend | hdel
      · have hmem := Protocol.sendGround_mem_sendsMset_iff.mp hsend
        simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hmem
        rw [hcfg]
        rcases hmem with ⟨d, _, hEq⟩ | hbase
        · exact False.elim (hneKb (congrArg Prod.fst hEq).symm)
        · simp [hbase]
      · exact False.elim (hnotSend _ _ hdel.symm)

theorem cong_of_scopeView_eq {P Q : RhoProc Chan Z State}
    (hP : RhoProc.NoDeepOtherNew spec.callFree spec.sync P)
    (hQ : RhoProc.NoDeepOtherNew spec.callFree spec.sync Q)
    (heq : RhoProc.scopeView spec.callFree spec.sync P =
      RhoProc.scopeView spec.callFree spec.sync Q) :
    RhoProc.RhoCong spec.callFree P Q := by
  have h1 := RhoProc.cong_reconstruct hP
  have h2 := RhoProc.cong_reconstruct hQ
  rw [heq] at h1
  exact .trans h1 (.symm h2)

theorem scopeView_new_readInit (r : Z × Z) (rs : List (Z × Z)) (kbDels : List Z)
    (finalSends : List (Chan × Z)) (target : State) :
    RhoProc.scopeView spec.callFree spec.sync
      (.new spec.sync
        (.par
          (RhoProc.parList ((r :: rs).map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)))
          (Protocol.readJoin spec.kbReg spec.sync (r :: rs).length
            (Protocol.delAndFinish spec.kbReg kbDels finalSends target)))) =
      (0,
       {(((r :: rs : Multiset (Z × Z)).map
            (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
          ((0 : Multiset Z).map fun v ↦ RhoProc.send spec.sync (.ground v)) +
          {Protocol.readJoin spec.kbReg spec.sync (r :: rs).length
            (Protocol.delAndFinish spec.kbReg kbDels finalSends target)})}) := by
  have hn : 0 < (r :: rs).length := Nat.succ_pos _
  set B0 : Multiset (RhoProc Chan Z State) :=
    (((r :: rs).map (Protocol.readWorker (State := State) spec.kbReg spec.workReg spec.sync) :
      List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) +
    {Protocol.readJoin spec.kbReg spec.sync (r :: rs).length
      (Protocol.delAndFinish spec.kbReg kbDels finalSends target)}
  have hallB0 : ∀ a ∈ B0, spec.sync ∈ RhoProc.freeChans spec.callFree a := by
    intro a ha
    simp only [B0, Multiset.mem_add, Multiset.mem_coe, List.mem_map, Multiset.mem_singleton] at ha
    rcases ha with ⟨rw, _, rfl⟩ | rfl
    · exact Protocol.sync_mem_freeChans_readWorker spec.callFree spec.kbReg spec.workReg
        spec.sync rw
    · exact Protocol.sync_mem_freeChans_readJoin spec.callFree spec.kbReg spec.sync hn _
  have hne : B0 ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; simp [B0] at this
  simp only [RhoProc.scopeView_new_self, RhoProc.scopeView_par,
    Protocol.scopeView_parList_readWorkers, Protocol.scopeView_readJoin, add_zero]
  rw [show (((r :: rs).map
        (Protocol.readWorker (State := State) spec.kbReg spec.workReg spec.sync) :
      List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) +
      {Protocol.readJoin spec.kbReg spec.sync (r :: rs).length
        (Protocol.delAndFinish spec.kbReg kbDels finalSends target)} = B0 from rfl,
    RhoProc.bindSync_of_all_sync spec.callFree spec.sync B0 hne hallB0]
  simp only [Multiset.map_zero, add_zero, B0, Multiset.map_coe]

private theorem weakStep_delPhase_to_compile {S' : State} {P : RhoProc Chan Z State}
    {kbDels : List Z} (hne : kbDels ≠ [])
    {finalSends : List (Chan × Z)} {baseSends : Multiset (Chan × Z)}
    (hno : RhoProc.NoDeepOtherNew spec.callFree spec.sync P)
    (hcfg : spec.configMset S' = (finalSends : Multiset _) + baseSends)
    (hview : RhoProc.scopeView spec.callFree spec.sync P =
      (Protocol.sendsMset
          (((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + baseSends) +
        {Protocol.delAndFinish spec.kbReg kbDels finalSends S'},
       0)) :
    spec.targetSys.WeakStep P (spec.compileState S') := by
  cases kbDels with
  | nil => exact False.elim (hne rfl)
  | cons d ds =>
      set delPairs : List (Chan × Z) := (d :: ds).map fun x ↦ (spec.kbReg, x)
      set delProc := Protocol.delAndFinish spec.kbReg (d :: ds) finalSends S'
      let P' := RhoProc.par
        (RhoProc.par (Protocol.groundParSends delPairs) delProc)
        (RhoProc.parOfMultiset (Protocol.sendsMset baseSends))
      have hnoP' : RhoProc.NoDeepOtherNew spec.callFree spec.sync P' :=
        ⟨⟨(Protocol.noOtherNew_groundParSends spec.sync delPairs).toNoDeepOtherNew,
          (Protocol.noOtherNew_delAndFinish spec.sync spec.kbReg (d :: ds)
            finalSends S').toNoDeepOtherNew⟩,
          (spec.noOtherNew_parOfMultiset_sends baseSends).toNoDeepOtherNew⟩
      have hviewP' : RhoProc.scopeView spec.callFree spec.sync P' =
          RhoProc.scopeView spec.callFree spec.sync P := by
        rw [hview]
        simp only [P', RhoProc.scopeView_par, Protocol.scopeView_groundParSends,
          spec.scopeView_parOfMultiset_sends, Protocol.sendsMset_add, add_zero, delProc,
          Protocol.scopeView_delAndFinish_cons]
        refine Prod.ext ?_ rfl
        ac_rfl
      have hcong1 := spec.cong_of_scopeView_eq hno hnoP' hviewP'.symm
      have hmatch : RhoProc.MatchGuard (ProcId := State)
          ((d :: ds).map fun x ↦ (spec.kbReg, some (.ground x)))
          (delPairs.map fun e ↦ (e.1, .ground e.2)) [] := by
        have hmap :
            ((d :: ds).map fun x ↦ (spec.kbReg, some (RhoProc.ground (ProcId := State) x))) =
            (delPairs.map fun e ↦ (e.1, RhoProc.ground (ProcId := State) e.2)).map
              fun (e : Chan × RhoProc Chan Z State) ↦ (e.1, some e.2) := by
          simp [delPairs, List.map_map, Function.comp_def]
        rw [hmap]
        exact RhoProc.MatchGuard.exact_list
      have hcomm : RhoProc.RhoStep spec.compileDefs spec.callFree
          (.par (Protocol.groundParSends delPairs) delProc)
          (.par (Protocol.groundParSends finalSends) (.call S')) := by
        have hst := RhoProc.RhoStep.comm (defs := spec.compileDefs) (callFree := spec.callFree)
          (List.mem_singleton_self
            ((d :: ds).map fun x ↦ (spec.kbReg, some (.ground x)),
              .par (Protocol.groundParSends finalSends) (.call S'))) hmatch
        simpa [delProc, Protocol.delAndFinish_cons_eq_choice, Protocol.groundParSends_eq_parSends,
          RhoProc.substAt_nil] using hst
      let Q := RhoProc.par (.par (Protocol.groundParSends finalSends) (.call S'))
        (RhoProc.parOfMultiset (Protocol.sendsMset baseSends))
      have hnoQ : RhoProc.NoDeepOtherNew spec.callFree spec.sync Q :=
        ⟨⟨(Protocol.noOtherNew_groundParSends spec.sync finalSends).toNoDeepOtherNew, trivial⟩,
          (spec.noOtherNew_parOfMultiset_sends baseSends).toNoDeepOtherNew⟩
      have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
          RhoProc.scopeView spec.callFree spec.sync (spec.compileState S') := by
        rw [spec.scopeView_compileState, hcfg]
        simp only [Q, RhoProc.scopeView_par, RhoProc.scopeView_call,
          Protocol.scopeView_groundParSends, spec.scopeView_parOfMultiset_sends,
          Protocol.sendsMset_add, add_zero]
        refine Prod.ext ?_ rfl
        ac_rfl
      exact BarbedSystem.weakStep_single
        (.struct hcong1 (.par hcomm)
          (spec.cong_of_scopeView_eq hnoQ (spec.noDeepOtherNew_compileState S') hviewQ))

private theorem weakStep_readPhase_to_compile {S' : State} {n : ℕ} (hn : 0 < n)
    {kbDels : List Z} {finalSends : List (Chan × Z)} {baseSends : Multiset (Chan × Z)}
    (hfin : ∀ e ∈ finalSends, e.1 ∈ spec.nonSyncChans)
    (hbase : ∀ e ∈ baseSends, e.1 ∈ spec.nonSyncChans) :
    ∀ (k : ℕ) (pendingReads : Multiset (Z × Z)) (onSync : Multiset Z) (doneWork : Multiset Z)
      (P : RhoProc Chan Z State),
      pendingReads.card = k →
      pendingReads.card + onSync.card = n →
      RhoProc.NoDeepOtherNew spec.callFree spec.sync P →
      spec.configMset S' =
        (pendingReads.map fun rw ↦ (spec.kbReg, rw.1)) +
        (onSync.map fun v ↦ (spec.kbReg, v)) +
        (pendingReads.map fun rw ↦ (spec.workReg, rw.2)) +
        (doneWork.map fun w ↦ (spec.workReg, w)) +
        (finalSends : Multiset _) + baseSends →
      RhoProc.scopeView spec.callFree spec.sync P =
        (Protocol.sendsMset
            ((pendingReads.map fun rw ↦ (spec.kbReg, rw.1)) +
             ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
             (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends),
         {(pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
           (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
           {Protocol.readJoin spec.kbReg spec.sync n
              (Protocol.delAndFinish spec.kbReg kbDels finalSends S')}}) →
      spec.targetSys.WeakStep P (spec.compileState S')
  | 0, pendingReads, onSync, doneWork, P, hk0, hcard, hno, hcfg, hview => by
      have hpend0 : pendingReads = 0 := Multiset.card_eq_zero.mp hk0
      subst hpend0
      have honCard : onSync.card = n := by simpa using hcard
      set envList : List Z := onSync.toList
      have henvLen : envList.length = n := by
        rw [← Multiset.coe_card, Multiset.coe_toList]; exact honCard
      set outerMset : Multiset (Chan × Z) :=
        ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
        (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends
      set cont := Protocol.delAndFinish spec.kbReg kbDels finalSends S'
      let P' := RhoProc.par
        (RhoProc.parOfMultiset (Protocol.sendsMset outerMset))
        (.new spec.sync
          (.par
            (RhoProc.parSends (envList.map fun v ↦ (spec.sync, RhoProc.ground v)))
            (Protocol.readJoin spec.kbReg spec.sync n cont)))
      have hnoP' : RhoProc.NoDeepOtherNew spec.callFree spec.sync P' := by
        refine ⟨(spec.noOtherNew_parOfMultiset_sends outerMset).toNoDeepOtherNew, Or.inl rfl,
          ?_, (Protocol.noOtherNew_readJoin spec.sync spec.kbReg n
            (Protocol.noOtherNew_delAndFinish spec.sync spec.kbReg kbDels finalSends
              S')).toNoDeepOtherNew⟩
        refine (RhoProc.noOtherNew_parSends fun e he ↦ ?_).toNoDeepOtherNew
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        trivial
      have hviewP' : RhoProc.scopeView spec.callFree spec.sync P' =
          RhoProc.scopeView spec.callFree spec.sync P := by
        rw [hview]
        set B1 : Multiset (RhoProc Chan Z State) :=
          (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
          {Protocol.readJoin spec.kbReg spec.sync n cont}
        have hsyncList :
            ((envList.map fun v ↦ RhoProc.send spec.sync (.ground v) :
              List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) =
            onSync.map fun v ↦ RhoProc.send spec.sync (.ground v) := by
          rw [← Multiset.map_coe, Multiset.coe_toList]
        have hallB1 : ∀ a ∈ B1, spec.sync ∈ RhoProc.freeChans spec.callFree a := by
          intro a ha
          simp only [B1, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at ha
          rcases ha with ⟨_, _, rfl⟩ | rfl
          · simp
          · exact Protocol.sync_mem_freeChans_readJoin spec.callFree spec.kbReg spec.sync hn cont
        have hB1_ne : B1 ≠ 0 := by
          intro h0; have := congrArg Multiset.card h0; simp [B1] at this
        simp only [P', RhoProc.scopeView_par, RhoProc.scopeView_new_self,
          spec.scopeView_parOfMultiset_sends, RhoProc.scopeView_parSends, List.map_map,
          Function.comp_def, hsyncList, Protocol.scopeView_readJoin, add_zero]
        rw [show (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
            {Protocol.readJoin spec.kbReg spec.sync n cont} = B1 from rfl,
          RhoProc.bindSync_of_all_sync spec.callFree spec.sync B1 hB1_ne hallB1]
        simp only [B1, outerMset, add_zero, Multiset.map_zero, zero_add]
      have hcong1 := spec.cong_of_scopeView_eq hno hnoP' hviewP'.symm
      have hmatch : RhoProc.MatchGuard (ProcId := State) (List.replicate n (spec.sync, none))
          (envList.map fun v ↦ (spec.sync, RhoProc.ground v))
          (envList.map RhoProc.ground) := by
        have hlen' : (envList.map RhoProc.ground : List (RhoProc Chan Z State)).length = n := by
          simpa using henvLen
        rw [← hlen']
        simpa [List.map_map, Function.comp_def] using
          RhoProc.MatchGuard.replicate_none (c := spec.sync)
            (ms := envList.map (RhoProc.ground (Chan := Chan) (ProcId := State)))
      have hsubst : RhoProc.substAt 0 (envList.map RhoProc.ground)
          (.par (RhoProc.sendVars spec.kbReg 0 n) cont) =
          .par (RhoProc.parList ((envList.map RhoProc.ground).map (RhoProc.send spec.kbReg)))
            cont := by
        have hlen' : (envList.map RhoProc.ground : List (RhoProc Chan Z State)).length = n := by
          simpa using henvLen
        simp only [RhoProc.substAt_par]
        rw [← hlen', RhoProc.substAt_sendVars_zero,
          RhoProc.substAt_of_noFreeVars (Protocol.noFreeVars_delAndFinish spec.kbReg kbDels
            finalSends S' 0)]
      have hinner : RhoProc.RhoStep spec.compileDefs spec.callFree
          (.par
            (RhoProc.parSends (envList.map fun v ↦ (spec.sync, RhoProc.ground v)))
            (Protocol.readJoin spec.kbReg spec.sync n cont))
          (.par (RhoProc.parList ((envList.map RhoProc.ground).map (RhoProc.send spec.kbReg)))
            cont) := by
        have hst := RhoProc.RhoStep.comm (defs := spec.compileDefs) (callFree := spec.callFree)
          (List.mem_singleton_self
            (List.replicate n (spec.sync, none), .par (RhoProc.sendVars spec.kbReg 0 n) cont))
          hmatch
        rw [hsubst] at hst; exact hst
      let Q := RhoProc.par
        (RhoProc.parOfMultiset (Protocol.sendsMset outerMset))
        (.new spec.sync
          (.par (RhoProc.parList ((envList.map RhoProc.ground).map (RhoProc.send spec.kbReg)))
            cont))
      have hstep1 : RhoProc.RhoStep spec.compileDefs spec.callFree P Q :=
        .struct hcong1 (.struct (.par_comm _ _) (.par (.new hinner)) (.par_comm _ _)) (.refl Q)
      have hnoQ : RhoProc.NoDeepOtherNew spec.callFree spec.sync Q := by
        refine ⟨(spec.noOtherNew_parOfMultiset_sends outerMset).toNoDeepOtherNew, Or.inl rfl,
          ?_, (Protocol.noOtherNew_delAndFinish spec.sync spec.kbReg kbDels finalSends
            S').toNoDeepOtherNew⟩
        refine (RhoProc.noOtherNew_parList fun p hp ↦ ?_).toNoDeepOtherNew
        rcases List.mem_map.mp hp with ⟨_, hm, rfl⟩
        rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
        trivial
      have hkbEq :
          (((envList.map RhoProc.ground).map (RhoProc.send spec.kbReg) :
            List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) =
          Protocol.sendsMset (onSync.map fun v ↦ (spec.kbReg, v)) := by
        rw [Protocol.sendsMset, Multiset.map_map, ← Multiset.coe_toList onSync, Multiset.map_coe,
          List.map_map]
        rfl
      have hsyncNotFree : ∀ a ∈
          (((envList.map RhoProc.ground).map (RhoProc.send spec.kbReg) :
            List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) +
          (RhoProc.scopeView spec.callFree spec.sync cont).1,
          spec.sync ∉ RhoProc.freeChans spec.callFree a := by
        intro a ha
        simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map] at ha
        rcases ha with ⟨_, ⟨_, _, rfl⟩, rfl⟩ | hcont_a
        · simp [spec.kbReg_ne_sync.symm]
        · exact Protocol.scopeView_delAndFinish_noSync spec.callFree spec.sync spec.kbReg kbDels
            finalSends S' spec.sync_not_mem spec.kbReg_ne_sync
            (fun e he hEq ↦ spec.sync_not_mem (hEq ▸ hfin e he)) a hcont_a
      have hcont2 : (RhoProc.scopeView spec.callFree spec.sync cont).2 = 0 :=
        Protocol.scopeView_delAndFinish_snd spec.callFree spec.sync spec.kbReg kbDels finalSends S'
      have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
          (Protocol.sendsMset
              (outerMset + (onSync.map fun v ↦ (spec.kbReg, v))) +
            (RhoProc.scopeView spec.callFree spec.sync cont).1, 0) := by
        simp only [Q, RhoProc.scopeView_par, RhoProc.scopeView_new_self,
          spec.scopeView_parOfMultiset_sends, Protocol.scopeView_parList_sends, hcont2, add_zero]
        rw [RhoProc.bindSync_of_no_sync spec.callFree spec.sync _ hsyncNotFree, hkbEq]
        refine Prod.ext ?_ rfl
        dsimp only
        simp only [Protocol.sendsMset_add]
        ac_rfl
      cases hkb : kbDels with
      | nil =>
          have hviewQ' : RhoProc.scopeView spec.callFree spec.sync Q =
              RhoProc.scopeView spec.callFree spec.sync (spec.compileState S') := by
            rw [hviewQ, spec.scopeView_compileState, hcfg]
            simp only [cont, hkb, Protocol.delAndFinish_nil, RhoProc.scopeView_par,
              RhoProc.scopeView_call, Protocol.scopeView_groundParSends, outerMset, List.map_nil,
              Multiset.coe_nil, zero_add, Multiset.map_zero, Protocol.sendsMset_add]
            refine Prod.ext ?_ rfl
            ac_rfl
          exact BarbedSystem.weakStep_single
            (.struct (.refl P) hstep1
              (spec.cong_of_scopeView_eq hnoQ (spec.noDeepOtherNew_compileState S') hviewQ'))
      | cons d ds =>
          have hdel_base : spec.configMset S' = (finalSends : Multiset _) +
              ((onSync.map fun v ↦ (spec.kbReg, v)) +
                (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends) := by
            rw [hcfg]; simp only [Multiset.map_zero, zero_add]; ac_rfl
          have hviewQ_del : RhoProc.scopeView spec.callFree spec.sync Q =
              (Protocol.sendsMset
                  ((((d :: ds).map fun x ↦ (spec.kbReg, x) : List _) : Multiset _) +
                    ((onSync.map fun v ↦ (spec.kbReg, v)) +
                      (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends)) +
                {Protocol.delAndFinish spec.kbReg (d :: ds) finalSends S'}, 0) := by
            rw [hviewQ]
            simp only [cont, hkb, Protocol.scopeView_delAndFinish_cons, outerMset,
              Protocol.sendsMset_add]
            refine Prod.ext ?_ rfl
            ac_rfl
          exact spec.targetSys.weakStep_trans (BarbedSystem.weakStep_single hstep1)
            (spec.weakStep_delPhase_to_compile (List.cons_ne_nil d ds) hnoQ hdel_base hviewQ_del)
  | k + 1, pendingReads, onSync, doneWork, P, hk, hcard, hno, hcfg, hview => by
      have hne : pendingReads ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hk; omega
      obtain ⟨rw0, hrw0⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨pending', rfl⟩ := Multiset.exists_cons_of_mem hrw0
      rcases rw0 with ⟨kVal, wOut⟩
      have hk' : pending'.card = k := by simpa using hk
      have hcard' : pending'.card + (kVal ::ₘ onSync).card = n := by
        simp only [Multiset.card_cons] at hcard ⊢; omega
      set outerRem : Multiset (Chan × Z) :=
        (pending'.map fun x ↦ (spec.kbReg, x.1)) +
        ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
        (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends
      set cont := Protocol.delAndFinish spec.kbReg kbDels finalSends S'
      set syncRest : Multiset (RhoProc Chan Z State) :=
        (pending'.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
        (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
        {Protocol.readJoin spec.kbReg spec.sync n cont}
      have hnoSyncRest : RhoProc.NoOtherNew spec.sync (RhoProc.parOfMultiset syncRest) := by
        refine RhoProc.noOtherNew_parOfMultiset _ fun a ha ↦ ?_
        simp only [syncRest, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at ha
        rcases ha with (⟨x, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl
        · exact Protocol.noOtherNew_readWorker spec.sync spec.kbReg spec.workReg x
        · trivial
        · exact Protocol.noOtherNew_readJoin spec.sync spec.kbReg n
            (Protocol.noOtherNew_delAndFinish spec.sync spec.kbReg kbDels finalSends S')
      have hviewSyncRest : RhoProc.scopeView spec.callFree spec.sync
          (RhoProc.parOfMultiset syncRest) = (syncRest, 0) := by
        refine RhoProc.scopeView_parOfMultiset_atomic spec.callFree spec.sync _ fun a ha ↦ ?_
        simp only [syncRest, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at ha
        rcases ha with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> rfl
      have hallSyncRest : ∀ a ∈ syncRest, spec.sync ∈ RhoProc.freeChans spec.callFree a := by
        intro a ha
        simp only [syncRest, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at ha
        rcases ha with (⟨x, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl
        · exact Protocol.sync_mem_freeChans_readWorker spec.callFree spec.kbReg spec.workReg
            spec.sync x
        · simp
        · exact Protocol.sync_mem_freeChans_readJoin spec.callFree spec.kbReg spec.sync hn cont
      let P' := RhoProc.par
        (RhoProc.parOfMultiset (Protocol.sendsMset outerRem))
        (.new spec.sync
          (.par
            (.par (.send spec.kbReg (.ground kVal))
              (Protocol.readWorker spec.kbReg spec.workReg spec.sync (kVal, wOut)))
            (RhoProc.parOfMultiset syncRest)))
      have hnoP' : RhoProc.NoDeepOtherNew spec.callFree spec.sync P' :=
        ⟨(spec.noOtherNew_parOfMultiset_sends outerRem).toNoDeepOtherNew, Or.inl rfl,
          ⟨⟨trivial, (Protocol.noOtherNew_readWorker spec.sync spec.kbReg spec.workReg
            (kVal, wOut)).toNoDeepOtherNew⟩, hnoSyncRest.toNoDeepOtherNew⟩⟩
      have hviewP' : RhoProc.scopeView spec.callFree spec.sync P' =
          RhoProc.scopeView spec.callFree spec.sync P := by
        rw [hview]
        set wProc := Protocol.readWorker spec.kbReg spec.workReg spec.sync (kVal, wOut)
        have hF : ∀ a ∈ ({RhoProc.send spec.kbReg (.ground kVal)} :
            Multiset (RhoProc Chan Z State)), spec.sync ∉ RhoProc.freeChans spec.callFree a := by
          intro a ha; simp only [Multiset.mem_singleton] at ha; subst ha
          simp [spec.kbReg_ne_sync.symm]
        have hB : ∀ a ∈ ({wProc} + syncRest : Multiset (RhoProc Chan Z State)),
            spec.sync ∈ RhoProc.freeChans spec.callFree a := by
          intro a ha; simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
          rcases ha with rfl | hr
          · exact Protocol.sync_mem_freeChans_readWorker spec.callFree spec.kbReg spec.workReg
              spec.sync (kVal, wOut)
          · exact hallSyncRest a hr
        simp only [P', RhoProc.scopeView_par, RhoProc.scopeView_new_self, RhoProc.scopeView_send,
          spec.scopeView_parOfMultiset_sends, hviewSyncRest, Protocol.scopeView_readWorker,
          add_zero]
        rw [show ({RhoProc.send spec.kbReg (.ground kVal)} + {wProc}) + syncRest =
            {RhoProc.send spec.kbReg (.ground kVal)} + ({wProc} + syncRest) by ac_rfl,
          RhoProc.bindSync_split spec.callFree spec.sync _ _ hF hB (by simp)]
        refine Prod.ext ?_ ?_
        · dsimp only
          simp only [outerRem, Protocol.sendsMset, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton, Protocol.sendGround]
          rw [add_comm _ {RhoProc.send spec.kbReg (.ground kVal)}]
          simp only [add_assoc]
        · dsimp only
          simp only [zero_add, syncRest, wProc, Multiset.map_cons, Multiset.cons_add,
            Multiset.singleton_add]
      have hcong1 := spec.cong_of_scopeView_eq hno hnoP' hviewP'.symm
      have hcomm : RhoProc.RhoStep spec.compileDefs spec.callFree
          (.par (.send spec.kbReg (.ground kVal))
            (Protocol.readWorker spec.kbReg spec.workReg spec.sync (kVal, wOut)))
          (.par (.send spec.workReg (.ground wOut)) (.send spec.sync (.ground kVal))) := by
        have hst := RhoProc.RhoStep.comm (defs := spec.compileDefs) (callFree := spec.callFree)
          (List.mem_singleton_self
            ([(spec.kbReg, some (.ground kVal))],
              .par (.send spec.workReg (.ground wOut)) (.send spec.sync (.ground kVal))))
          (RhoProc.MatchGuard.exact .nil)
        simpa [Protocol.readWorker_eq_choice, RhoProc.substAt_nil] using
          RhoProc.RhoStep.struct (.par_congr (.symm (.par_nil _)) (.refl _)) hst (.refl _)
      let Q := RhoProc.par
        (RhoProc.parOfMultiset (Protocol.sendsMset outerRem))
        (.new spec.sync
          (.par
            (.par (.send spec.workReg (.ground wOut)) (.send spec.sync (.ground kVal)))
            (RhoProc.parOfMultiset syncRest)))
      have hstep1 : RhoProc.RhoStep spec.compileDefs spec.callFree P Q :=
        .struct hcong1 (.struct (.par_comm _ _) (.par (.new (.par hcomm))) (.par_comm _ _))
          (.refl Q)
      have hnoQ : RhoProc.NoDeepOtherNew spec.callFree spec.sync Q :=
        ⟨(spec.noOtherNew_parOfMultiset_sends outerRem).toNoDeepOtherNew, Or.inl rfl,
          ⟨⟨trivial, trivial⟩, hnoSyncRest.toNoDeepOtherNew⟩⟩
      have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
          (Protocol.sendsMset
              ((pending'.map fun x ↦ (spec.kbReg, x.1)) +
               ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
               ((wOut ::ₘ doneWork).map fun w ↦ (spec.workReg, w)) + baseSends),
           {(pending'.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
             ((kVal ::ₘ onSync).map fun v ↦ RhoProc.send spec.sync (.ground v)) +
             {Protocol.readJoin spec.kbReg spec.sync n cont}}) := by
        have hF : ∀ a ∈ ({RhoProc.send spec.workReg (.ground wOut)} :
            Multiset (RhoProc Chan Z State)), spec.sync ∉ RhoProc.freeChans spec.callFree a := by
          intro a ha; simp only [Multiset.mem_singleton] at ha; subst ha
          simp [spec.workReg_ne_sync.symm]
        have hB : ∀ a ∈ ({RhoProc.send spec.sync (.ground kVal)} + syncRest :
            Multiset (RhoProc Chan Z State)), spec.sync ∈ RhoProc.freeChans spec.callFree a := by
          intro a ha; simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
          rcases ha with rfl | hr
          · simp
          · exact hallSyncRest a hr
        simp only [Q, RhoProc.scopeView_par, RhoProc.scopeView_new_self, RhoProc.scopeView_send,
          spec.scopeView_parOfMultiset_sends, hviewSyncRest, add_zero]
        rw [show ({RhoProc.send spec.workReg (.ground wOut)} +
              {RhoProc.send spec.sync (.ground kVal)}) + syncRest =
            {RhoProc.send spec.workReg (.ground wOut)} +
              ({RhoProc.send spec.sync (.ground kVal)} + syncRest) by ac_rfl,
          RhoProc.bindSync_split spec.callFree spec.sync _ _ hF hB (by simp)]
        refine Prod.ext ?_ ?_
        · dsimp only
          simp only [outerRem, Protocol.sendsMset, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton, Protocol.sendGround]
          ac_rfl
        · dsimp only
          simp only [zero_add, syncRest, ← Multiset.singleton_add, Multiset.map_add,
            Multiset.map_singleton]
          congr 1
          ac_rfl
      have hcfg' : spec.configMset S' =
          (pending'.map fun rw ↦ (spec.kbReg, rw.1)) +
          ((kVal ::ₘ onSync).map fun v ↦ (spec.kbReg, v)) +
          (pending'.map fun rw ↦ (spec.workReg, rw.2)) +
          ((wOut ::ₘ doneWork).map fun w ↦ (spec.workReg, w)) +
          (finalSends : Multiset _) + baseSends := by
        rw [hcfg]; simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
      exact spec.targetSys.weakStep_trans (BarbedSystem.weakStep_single hstep1)
        (weakStep_readPhase_to_compile hn hfin hbase k pending' (kVal ::ₘ onSync)
          (wOut ::ₘ doneWork) Q hk' hcard' hnoQ hcfg' hviewQ)

theorem proto_reach {S' : State} {P : RhoProc Chan Z State}
    (hP : spec.Proto S' P) : spec.targetSys.WeakStep P (spec.compileState S') := by
  cases hP with
  | itePhase act rem hno htar _ hiteSends hiteElse hfin hrem hcfg hview =>
      subst htar
      set preMset : Multiset (Chan × Z) :=
        ((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
        ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + rem
      let P' := RhoProc.par
        (RhoProc.parOfMultiset (Protocol.sendsMset preMset))
        (.ite true (.par (Protocol.groundParSends act.iteSends)
          (Protocol.afterIteBody spec.kbReg spec.workReg spec.sync act)) act.iteElse)
      have hnoIte : RhoProc.NoDeepOtherNew spec.callFree spec.sync
          (.ite true (.par (Protocol.groundParSends act.iteSends)
            (Protocol.afterIteBody spec.kbReg spec.workReg spec.sync act)) act.iteElse) :=
        ⟨⟨Protocol.noOtherNew_groundParSends spec.sync act.iteSends,
          Protocol.noOtherNew_afterIteBody spec.kbReg spec.workReg spec.sync act⟩, hiteElse⟩
      have hnoP' : RhoProc.NoDeepOtherNew spec.callFree spec.sync P' :=
        ⟨(spec.noOtherNew_parOfMultiset_sends preMset).toNoDeepOtherNew, hnoIte⟩
      have hviewP' : RhoProc.scopeView spec.callFree spec.sync P' =
          RhoProc.scopeView spec.callFree spec.sync P := by
        rw [hview]
        simp [P', spec.scopeView_parOfMultiset_sends]
      have hcong1 := spec.cong_of_scopeView_eq hno hnoP' hviewP'.symm
      let Q := RhoProc.par
        (RhoProc.parOfMultiset (Protocol.sendsMset preMset))
        (.par (Protocol.groundParSends act.iteSends)
          (Protocol.afterIteBody spec.kbReg spec.workReg spec.sync act))
      have hstep1 : RhoProc.RhoStep spec.compileDefs spec.callFree P Q :=
        .struct hcong1 (.struct (.par_comm _ _) (.par (.iteTrue _ _)) (.par_comm _ _)) (.refl Q)
      have hnoQ : RhoProc.NoDeepOtherNew spec.callFree spec.sync Q :=
        ⟨(spec.noOtherNew_parOfMultiset_sends preMset).toNoDeepOtherNew,
          (Protocol.noOtherNew_groundParSends spec.sync act.iteSends).toNoDeepOtherNew,
          (Protocol.noOtherNew_afterIteBody spec.kbReg spec.workReg spec.sync act).toNoDeepOtherNew⟩
      cases hreads : act.kbReads with
      | nil =>
          cases hdels : act.kbDels with
          | nil =>
              have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
                  RhoProc.scopeView spec.callFree spec.sync (spec.compileState act.target) := by
                rw [spec.scopeView_compileState, hcfg]
                simp only [Q, RhoProc.scopeView_par, RhoProc.scopeView_call,
                  spec.scopeView_parOfMultiset_sends, Protocol.scopeView_groundParSends,
                  Protocol.afterIteBody_nil _ _ _ _ hreads, hdels, Protocol.delAndFinish_nil,
                  add_zero]
                simp only [preMset, hreads, hdels, List.map_nil, Multiset.coe_nil, zero_add,
                  Protocol.sendsMset_add]
                refine Prod.ext ?_ rfl
                ac_rfl
              exact BarbedSystem.weakStep_single
                (.struct (.refl P) hstep1
                  (spec.cong_of_scopeView_eq hnoQ (spec.noDeepOtherNew_compileState act.target)
                    hviewQ))
          | cons d ds =>
              have hcfgDel : spec.configMset act.target =
                  (act.finalSends : Multiset _) + ((act.iteSends : Multiset _) + rem) := by
                rw [hcfg, hreads]; simp only [List.map_nil, Multiset.coe_nil, add_zero]; ac_rfl
              have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
                  (Protocol.sendsMset
                      ((((d :: ds).map fun x ↦ (spec.kbReg, x) : List _) : Multiset _) +
                        ((act.iteSends : Multiset _) + rem)) +
                    {Protocol.delAndFinish spec.kbReg (d :: ds) act.finalSends act.target}, 0) := by
                simp only [Q, RhoProc.scopeView_par, spec.scopeView_parOfMultiset_sends,
                  Protocol.scopeView_groundParSends, Protocol.afterIteBody_nil _ _ _ _ hreads,
                  hdels, Protocol.scopeView_delAndFinish_cons, add_zero]
                simp only [preMset, hreads, hdels, List.map_nil, Multiset.coe_nil, zero_add,
                  Protocol.sendsMset_add]
                refine Prod.ext ?_ rfl
                ac_rfl
              exact spec.targetSys.weakStep_trans (BarbedSystem.weakStep_single hstep1)
                (spec.weakStep_delPhase_to_compile (List.cons_ne_nil d ds) hnoQ hcfgDel hviewQ)
      | cons r rs =>
          have hn : 0 < (r :: rs).length := Nat.succ_pos _
          have hbase : ∀ e ∈ (act.iteSends : Multiset _) + rem, e.1 ∈ spec.nonSyncChans := by
            intro e he
            simp only [Multiset.mem_add, Multiset.mem_coe] at he
            exact he.elim (hiteSends e) (hrem e)
          have hcfgRead : spec.configMset act.target =
              (((r :: rs : Multiset (Z × Z))).map fun rw ↦ (spec.kbReg, rw.1)) +
              ((0 : Multiset Z).map fun v ↦ (spec.kbReg, v)) +
              (((r :: rs : Multiset (Z × Z))).map fun rw ↦ (spec.workReg, rw.2)) +
              ((0 : Multiset Z).map fun w ↦ (spec.workReg, w)) +
              (act.finalSends : Multiset _) + ((act.iteSends : Multiset _) + rem) := by
            rw [hcfg, hreads]
            simp only [Multiset.map_zero, add_zero, Multiset.map_coe]
            ac_rfl
          have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
              (Protocol.sendsMset
                  (((r :: rs : Multiset (Z × Z)).map fun rw ↦ (spec.kbReg, rw.1)) +
                   ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
                   ((0 : Multiset Z).map fun w ↦ (spec.workReg, w)) +
                   ((act.iteSends : Multiset _) + rem)),
               {((r :: rs : Multiset (Z × Z)).map
                    (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
                  ((0 : Multiset Z).map fun v ↦ RhoProc.send spec.sync (.ground v)) +
                  {Protocol.readJoin spec.kbReg spec.sync (r :: rs).length
                    (Protocol.delAndFinish spec.kbReg act.kbDels act.finalSends act.target)}}) := by
            simp only [Q, RhoProc.scopeView_par, spec.scopeView_parOfMultiset_sends,
              Protocol.scopeView_groundParSends,
              Protocol.afterIteBody_cons _ _ _ _ r rs hreads,
              spec.scopeView_new_readInit, add_zero, zero_add]
            simp only [preMset, hreads, Protocol.sendsMset_add, Multiset.map_zero,
              Multiset.map_coe, add_zero]
            refine Prod.ext ?_ rfl
            dsimp only
            rw [add_assoc, add_assoc, add_comm (Protocol.sendsMset rem), ← add_assoc]
          exact spec.targetSys.weakStep_trans (BarbedSystem.weakStep_single hstep1)
            (spec.weakStep_readPhase_to_compile hn hfin hbase (r :: rs).length
              (r :: rs : Multiset _) 0 0 Q (by simp) (by simp) hnoQ hcfgRead hviewQ)
  | readPhase n hn pendingReads onSync doneWork kbDels finalSends baseSends hno hcard hfin hbase
      hcfg hview =>
      exact spec.weakStep_readPhase_to_compile hn hfin hbase pendingReads.card pendingReads onSync
        doneWork P rfl hcard hno hcfg hview
  | delPhase kbDels hne finalSends baseSends hno _ _ hcfg hview =>
      exact spec.weakStep_delPhase_to_compile hne hno hcfg hview

end ProtocolSpec

end Papers.arxiv_2305_17218
