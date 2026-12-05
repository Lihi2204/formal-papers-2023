module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cruz-Filipe, Fabrizio Montesi, "Now It
   Compiles! Certified Automatic Repair of Uncompilable Protocols", arXiv:2302.14622,
   https://arxiv.org/abs/2302.14622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Languages.Mech.LocalComputation
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Core Choreographies (CC): Syntax, Well-Formedness, and Semantics

This module formalizes the syntax, well-formedness, and labelled transition system (LTS) of
Core Choreographies (CC) from Cruz-Filipe and Montesi,
*Now It Compiles! Certified Automatic Repair of Uncompilable Protocols* (`arXiv:2302.14622`, §2.1).

## Main definitions

- `Label`: binary selection labels (`left` and `right`).
- `Choreography`: inductive syntax of CC (`com`, `sel`, `cond`, `call`, `rtCall`, `nil`).
- `DefSet`, `CCProgram`, `State`, `CCConfig`: procedure tables, programs, stores
  (reusing `Cslib.Mech.GlobalStore`), and configurations.
- `TransitionLabel`: observable transition labels (`com`, `sel`, `tau`).
- `Choreography.WF`, `ProgramWF`: syntactic and reachable-procedure well-formedness.
- `CCTr`, `ccLTS`, `CCMTr`: labelled transition system and multistep closure
  (via `Cslib.LTS` and `Cslib.LTS.MTr`).

## Main results

- `state_subst_self`, `state_subst_ne_var`, `state_subst_ne_pid`, `state_subst_comm`: store
  update laws.
- `ccTr_frame`, `ccTr_local`: store framing and locality of CC transitions.
- `mem_usedProcs_of_ccTr`, `mem_ccpPn_of_reachable`: process-usage invariants.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

/-! ## Syntax and Stores -/

/-- Binary selection labels communicated between processes (`left` and `right`). -/
inductive Label : Type where
  /-- The left branch label. -/
  | left
  /-- The right branch label. -/
  | right
  deriving DecidableEq, Repr

/-- Syntax of Core Choreographies (`CC`). -/
inductive Choreography (Pid Var Expr BExpr RecVar : Type*) where
  /-- Value communication `p.e --> q.x; c`. -/
  | com (p : Pid) (e : Expr) (q : Pid) (x : Var)
      (c : Choreography Pid Var Expr BExpr RecVar)
  /-- Label selection `p --> q[l]; c`. -/
  | sel (p : Pid) (q : Pid) (l : Label)
      (c : Choreography Pid Var Expr BExpr RecVar)
  /-- Conditional `If p.b Then c₁ Else c₂`. -/
  | cond (p : Pid) (b : BExpr)
      (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar)
  /-- Procedure call `Call X`. -/
  | call (X : RecVar)
  /-- Runtime procedure-entry term `RT_Call X ps c`, where `ps` are the processes that still
  need to enter procedure `X`. -/
  | rtCall (X : RecVar) (ps : List Pid)
      (c : Choreography Pid Var Expr BExpr RecVar)
  /-- Terminated choreography `End`. -/
  | nil
  deriving DecidableEq

/-- A set of CC procedure definitions mapping each procedure name to its list of participating
processes and its body choreography. -/
abbrev DefSet (Pid Var Expr BExpr RecVar : Type*) :=
  RecVar → List Pid × Choreography Pid Var Expr BExpr RecVar

/-- A choreographic program pairing procedure definitions with a main choreography. -/
@[ext]
structure CCProgram (Pid Var Expr BExpr RecVar : Type*) where
  /-- The procedure definitions of the program. -/
  procs : DefSet Pid Var Expr BExpr RecVar
  /-- The main (running) choreography. -/
  main : Choreography Pid Var Expr BExpr RecVar

/-- Local memory state of a single process (reusing `Cslib.Mech.LocalStore`). -/
abbrev LocalState (Var Val : Type*) := Cslib.Mech.LocalStore Var Val

/-- Global memory state mapping each process to its local store
(reusing `Cslib.Mech.GlobalStore`). -/
abbrev State (Pid Var Val : Type*) := Cslib.Mech.GlobalStore Pid Var Val

/-- A CC execution configuration consisting of procedure definitions, a choreography, and a
global memory state. -/
@[ext]
structure CCConfig (Pid Var Val Expr BExpr RecVar : Type*) where
  /-- The set of procedure definitions. -/
  defs : DefSet Pid Var Expr BExpr RecVar
  /-- The current choreography. -/
  chor : Choreography Pid Var Expr BExpr RecVar
  /-- The current global memory state. -/
  state : State Pid Var Val

/-- Observable transition labels shared by CC and Stateful Processes (SP). -/
inductive TransitionLabel (Pid Val : Type*) where
  /-- Value communication from `p` to `q` carrying `v`. -/
  | com (p : Pid) (v : Val) (q : Pid)
  /-- Label selection of `l` from `p` to `q`. -/
  | sel (p : Pid) (q : Pid) (l : Label)
  /-- Internal action (`τ`) performed by `p`. -/
  | tau (p : Pid)
  deriving DecidableEq

section StoreLemmas

variable {Pid Var Val : Type*} [DecidableEq Pid] [DecidableEq Var]

/-- Reading the updated variable at the updated process returns the new value. -/
@[simp]
theorem state_subst_self (s : State Pid Var Val) (p : Pid) (x : Var) (v : Val) :
    s[(p, x) := v] p x = v := by
  simp [HasSubstitution.subst]

/-- Reading a different variable at the updated process leaves its value unchanged. -/
theorem state_subst_ne_var (s : State Pid Var Val) (p : Pid) {x y : Var} (h : y ≠ x) (v : Val) :
    s[(p, x) := v] p y = s p y := by
  simp [HasSubstitution.subst, Function.update_of_ne h]

/-- Updating a variable at `q` leaves every other process `p ≠ q` completely unchanged. -/
theorem state_subst_ne_pid (s : State Pid Var Val) {p q : Pid} (h : p ≠ q) (x : Var) (v : Val) :
    s[(q, x) := v] p = s p := by
  simp [HasSubstitution.subst, Function.update_of_ne h]

/-- Updating variable `x` at process `p` updates only `p`'s local store via `Function.update`. -/
theorem state_subst_same_pid (s : State Pid Var Val) (p : Pid) (x : Var) (v : Val) :
    s[(p, x) := v] p = Function.update (s p) x v := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [state_subst_self]
  · rw [state_subst_ne_var s p hz v, Function.update_of_ne hz]

/-- Updates at distinct processes commute. -/
theorem state_subst_comm (s : State Pid Var Val) {p q : Pid} (h : p ≠ q)
    (x y : Var) (v₁ v₂ : Val) :
    s[(p, x) := v₁][(q, y) := v₂] = s[(q, y) := v₂][(p, x) := v₁] := by
  funext r
  by_cases hrq : r = q
  · subst hrq
    rw [state_subst_same_pid, state_subst_ne_pid _ h.symm, state_subst_ne_pid _ h.symm,
      state_subst_same_pid]
  · by_cases hrp : r = p
    · subst hrp
      rw [state_subst_ne_pid _ h, state_subst_same_pid, state_subst_same_pid,
        state_subst_ne_pid _ h]
    · rw [state_subst_ne_pid _ hrq, state_subst_ne_pid _ hrp,
        state_subst_ne_pid _ hrp, state_subst_ne_pid _ hrq]

end StoreLemmas

/-! ## Process Names, Calls, and Well-Formedness -/

section WellFormedness

variable {Pid Var Val Expr BExpr RecVar : Type*}

/-- Predicate stating that process `r` is involved in transition label `t`. -/
@[expose]
def inLabel (r : Pid) : TransitionLabel Pid Val → Prop
  | .com p _ q => r = p ∨ r = q
  | .sel p q _ => r = p ∨ r = q
  | .tau p => r = p

/-- Computable decidability of `inLabel`. -/
instance instDecidableInLabel [DecidableEq Pid] (r : Pid) (t : TransitionLabel Pid Val) :
    Decidable (inLabel r t) := by
  cases t <;> dsimp [inLabel] <;> infer_instance

/-- Characterization of `inLabel` on a communication label. -/
theorem inLabel_com (r p q : Pid) (v : Val) : inLabel r (.com p v q) ↔ r = p ∨ r = q := Iff.rfl

/-- Characterization of `inLabel` on a selection label. -/
theorem inLabel_sel (r p q : Pid) (l : Label) :
    inLabel r (TransitionLabel.sel (Val := Val) p q l) ↔ r = p ∨ r = q := Iff.rfl

/-- Characterization of `inLabel` on an internal `tau` label. -/
theorem inLabel_tau (r p : Pid) :
    inLabel r (TransitionLabel.tau (Val := Val) p) ↔ r = p := Iff.rfl

/-- Process names occurring syntactically in a choreography. -/
@[expose]
def Choreography.pn : Choreography Pid Var Expr BExpr RecVar → List Pid
  | .com p _ q _ c => p :: q :: c.pn
  | .sel p q _ c => p :: q :: c.pn
  | .cond p _ c₁ c₂ => p :: (c₁.pn ++ c₂.pn)
  | .call _ => []
  | .rtCall _ qs c => qs ++ c.pn
  | .nil => []

/-- Procedure names occurring in `call` or `rtCall` nodes of a choreography. -/
@[expose]
def Choreography.calls : Choreography Pid Var Expr BExpr RecVar → List RecVar
  | .com _ _ _ _ c => c.calls
  | .sel _ _ _ c => c.calls
  | .cond _ _ c₁ c₂ => c₁.calls ++ c₂.calls
  | .call X => [X]
  | .rtCall X _ c => X :: c.calls
  | .nil => []

/-- All processes used by a choreography `c` in the context of procedure definitions `D`,
including declared participants of called procedures. -/
@[expose]
def Choreography.usedProcs (D : DefSet Pid Var Expr BExpr RecVar) :
    Choreography Pid Var Expr BExpr RecVar → List Pid
  | .com p _ q _ c => p :: q :: c.usedProcs D
  | .sel p q _ c => p :: q :: c.usedProcs D
  | .cond p _ c₁ c₂ => p :: (c₁.usedProcs D ++ c₂.usedProcs D)
  | .call X => (D X).1
  | .rtCall X qs c => qs ++ (D X).1 ++ c.usedProcs D
  | .nil => []

/-- The list of processes used by a choreographic program (`CCP_pn` in the paper). -/
@[expose]
def CCProgram.ccpPn (P : CCProgram Pid Var Expr BExpr RecVar) : List Pid :=
  P.main.usedProcs P.procs

/-- Predicate stating that a choreography contains no runtime `rtCall` terms. -/
@[expose]
def Choreography.NoRTCall : Choreography Pid Var Expr BExpr RecVar → Prop
  | .com _ _ _ _ c => c.NoRTCall
  | .sel _ _ _ c => c.NoRTCall
  | .cond _ _ c₁ c₂ => c₁.NoRTCall ∧ c₂.NoRTCall
  | .call _ => True
  | .rtCall _ _ _ => False
  | .nil => True

/-- Syntactic well-formedness of a choreography (`Choreography_WF` in the paper): no
self-communications or self-selections, and every runtime call has a nonempty duplicate-free
waiting list. -/
@[expose]
def Choreography.WF : Choreography Pid Var Expr BExpr RecVar → Prop
  | .com p _ q _ c => p ≠ q ∧ c.WF
  | .sel p q _ c => p ≠ q ∧ c.WF
  | .cond _ _ c₁ c₂ => c₁.WF ∧ c₂.WF
  | .call _ => True
  | .rtCall _ qs c => qs ≠ [] ∧ qs.Nodup ∧ c.WF
  | .nil => True

/-- Procedure calls of a value communication equal those of its continuation. -/
theorem Choreography.calls_com (p : Pid) (e : Expr) (q : Pid) (x : Var)
    (c : Choreography Pid Var Expr BExpr RecVar) : (Choreography.com p e q x c).calls = c.calls :=
  rfl

/-- Procedure calls of a selection equal those of its continuation. -/
theorem Choreography.calls_sel (p q : Pid) (l : Label)
    (c : Choreography Pid Var Expr BExpr RecVar) : (Choreography.sel p q l c).calls = c.calls :=
  rfl

/-- Procedure calls of a conditional append those of its two branches. -/
theorem Choreography.calls_cond (p : Pid) (b : BExpr)
    (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.cond p b c₁ c₂).calls = c₁.calls ++ c₂.calls := rfl

/-- Procedure calls of a direct call `call X` are `[X]`. -/
theorem Choreography.calls_call (X : RecVar) :
    (Choreography.call X : Choreography Pid Var Expr BExpr RecVar).calls = [X] := rfl

/-- Procedure calls of a runtime call prepend `X` to the residual body's calls. -/
theorem Choreography.calls_rtCall (X : RecVar) (qs : List Pid)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.rtCall X qs c).calls = X :: c.calls := rfl

/-- Terminated choreography `nil` makes no procedure calls. -/
theorem Choreography.calls_nil :
    (Choreography.nil : Choreography Pid Var Expr BExpr RecVar).calls = [] := rfl

/-- Used processes of a value communication prepend sender and receiver. -/
theorem Choreography.usedProcs_com (D : DefSet Pid Var Expr BExpr RecVar)
    (p : Pid) (e : Expr) (q : Pid) (x : Var) (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.com p e q x c).usedProcs D = p :: q :: c.usedProcs D := rfl

/-- Used processes of a selection prepend sender and receiver. -/
theorem Choreography.usedProcs_sel (D : DefSet Pid Var Expr BExpr RecVar)
    (p q : Pid) (l : Label) (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.sel p q l c).usedProcs D = p :: q :: c.usedProcs D := rfl

/-- Used processes of a conditional combine the guard evaluator with both branches. -/
theorem Choreography.usedProcs_cond (D : DefSet Pid Var Expr BExpr RecVar)
    (p : Pid) (b : BExpr) (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.cond p b c₁ c₂).usedProcs D = p :: (c₁.usedProcs D ++ c₂.usedProcs D) := rfl

/-- Used processes of `call X` are the declared participants `(D X).1`. -/
theorem Choreography.usedProcs_call (D : DefSet Pid Var Expr BExpr RecVar) (X : RecVar) :
    (Choreography.call X).usedProcs D = (D X).1 := rfl

/-- Used processes of `rtCall X qs c` combine waiting processes, `(D X).1`, and `c`. -/
theorem Choreography.usedProcs_rtCall (D : DefSet Pid Var Expr BExpr RecVar) (X : RecVar)
    (qs : List Pid) (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.rtCall X qs c).usedProcs D = qs ++ (D X).1 ++ c.usedProcs D := rfl

/-- Terminated choreography `nil` uses no processes. -/
theorem Choreography.usedProcs_nil (D : DefSet Pid Var Expr BExpr RecVar) :
    (Choreography.nil).usedProcs D = [] := rfl

/-- `P.ccpPn` is `P.main.usedProcs P.procs`. -/
theorem CCProgram.ccpPn_eq (P : CCProgram Pid Var Expr BExpr RecVar) :
    P.ccpPn = P.main.usedProcs P.procs := rfl

/-- `NoRTCall` on value communication reduces to its continuation. -/
theorem Choreography.noRTCall_com (p : Pid) (e : Expr) (q : Pid) (x : Var)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.com p e q x c).NoRTCall ↔ c.NoRTCall := Iff.rfl

/-- `NoRTCall` on selection reduces to its continuation. -/
theorem Choreography.noRTCall_sel (p q : Pid) (l : Label)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.sel p q l c).NoRTCall ↔ c.NoRTCall := Iff.rfl

/-- `NoRTCall` on a conditional holds iff both branches satisfy `NoRTCall`. -/
theorem Choreography.noRTCall_cond (p : Pid) (b : BExpr)
    (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.cond p b c₁ c₂).NoRTCall ↔ c₁.NoRTCall ∧ c₂.NoRTCall := Iff.rfl

/-- `NoRTCall` holds trivially on `call X`. -/
theorem Choreography.noRTCall_call (X : RecVar) :
    (Choreography.call X : Choreography Pid Var Expr BExpr RecVar).NoRTCall := trivial

/-- `NoRTCall` holds trivially on `nil`. -/
theorem Choreography.noRTCall_nil :
    (Choreography.nil : Choreography Pid Var Expr BExpr RecVar).NoRTCall := trivial

/-- `WF` on a value communication requires `p ≠ q` and `c.WF`. -/
theorem Choreography.wf_com (p : Pid) (e : Expr) (q : Pid) (x : Var)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.com p e q x c).WF ↔ p ≠ q ∧ c.WF := Iff.rfl

/-- `WF` on a selection requires `p ≠ q` and `c.WF`. -/
theorem Choreography.wf_sel (p q : Pid) (l : Label)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.sel p q l c).WF ↔ p ≠ q ∧ c.WF := Iff.rfl

/-- `WF` on a conditional holds iff both branches are well-formed. -/
theorem Choreography.wf_cond (p : Pid) (b : BExpr)
    (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    (Choreography.cond p b c₁ c₂).WF ↔ c₁.WF ∧ c₂.WF := Iff.rfl

/-- `WF` holds trivially on `call X`. -/
theorem Choreography.wf_call (X : RecVar) :
    (Choreography.call X : Choreography Pid Var Expr BExpr RecVar).WF := trivial

/-- `WF` holds trivially on `nil`. -/
theorem Choreography.wf_nil :
    (Choreography.nil : Choreography Pid Var Expr BExpr RecVar).WF := trivial

/-- Procedures transitively reachable from a choreography `C` under definitions `D`. -/
inductive ReachableProc (D : DefSet Pid Var Expr BExpr RecVar)
    (C : Choreography Pid Var Expr BExpr RecVar) : RecVar → Prop
  /-- A procedure directly referenced in `C` is reachable. -/
  | direct {X : RecVar} (h : X ∈ C.calls) : ReachableProc D C X
  /-- A procedure referenced in the body of a reachable procedure is reachable. -/
  | step {X Y : RecVar} (hX : ReachableProc D C X) (hY : Y ∈ (D X).2.calls) :
      ReachableProc D C Y

/-- Well-formedness of runtime `rtCall` subterms relative to `D`: waiting processes and all
processes used in the residual body belong to the procedure's declared participant list. -/
@[expose]
def RTCallWF (D : DefSet Pid Var Expr BExpr RecVar) :
    Choreography Pid Var Expr BExpr RecVar → Prop
  | .com _ _ _ _ c => RTCallWF D c
  | .sel _ _ _ c => RTCallWF D c
  | .cond _ _ c₁ c₂ => RTCallWF D c₁ ∧ RTCallWF D c₂
  | .call _ => True
  | .rtCall X qs c =>
      (∀ q ∈ qs, q ∈ (D X).1) ∧ (∀ r ∈ c.usedProcs D, r ∈ (D X).1) ∧ RTCallWF D c
  | .nil => True

/-- Well-formedness of a choreographic program (`Program_WF` in the paper). -/
@[expose]
def ProgramWF (P : CCProgram Pid Var Expr BExpr RecVar) : Prop :=
  P.main.WF ∧ RTCallWF P.procs P.main ∧
    ∀ X, ReachableProc P.procs P.main X →
      (P.procs X).2.WF ∧ (P.procs X).1 ≠ [] ∧ (P.procs X).1.Nodup ∧
      (P.procs X).2.NoRTCall ∧
      ∀ r ∈ (P.procs X).2.usedProcs P.procs, r ∈ (P.procs X).1

/-- Any `NoRTCall` choreography automatically satisfies `RTCallWF`. -/
theorem rtCallWF_of_noRTCall {D : DefSet Pid Var Expr BExpr RecVar}
    {C : Choreography Pid Var Expr BExpr RecVar} (h : C.NoRTCall) : RTCallWF D C := by
  induction C with
  | com _ _ _ _ c ih => exact ih h
  | sel _ _ _ c ih => exact ih h
  | cond _ _ c₁ c₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | call _ => trivial
  | rtCall _ _ _ => exact False.elim h
  | nil => trivial

/-- Reachability is monotone with respect to inclusion of direct procedure calls. -/
theorem reachableProc_mono {D : DefSet Pid Var Expr BExpr RecVar}
    {C₁ C₂ : Choreography Pid Var Expr BExpr RecVar}
    (hsub : ∀ X ∈ C₁.calls, ReachableProc D C₂ X) {Y : RecVar}
    (hY : ReachableProc D C₁ Y) : ReachableProc D C₂ Y := by
  induction hY with
  | direct h => exact hsub _ h
  | step _ hY' ih => exact .step ih hY'

/-- Well-formedness transfers from `com p e q x c` to its continuation `c`. -/
theorem programWF_of_com {D : DefSet Pid Var Expr BExpr RecVar} {p q : Pid} {e : Expr} {x : Var}
    {c : Choreography Pid Var Expr BExpr RecVar} (hwf : ProgramWF ⟨D, .com p e q x c⟩) :
    ProgramWF ⟨D, c⟩ :=
  ⟨hwf.1.2, hwf.2.1, fun X hX =>
    hwf.2.2 X (reachableProc_mono (C₁ := c) (C₂ := .com p e q x c)
      (fun _ h => .direct h) hX)⟩

/-- Well-formedness transfers from `sel p q l c` to its continuation `c`. -/
theorem programWF_of_sel {D : DefSet Pid Var Expr BExpr RecVar} {p q : Pid} {l : Label}
    {c : Choreography Pid Var Expr BExpr RecVar} (hwf : ProgramWF ⟨D, .sel p q l c⟩) :
    ProgramWF ⟨D, c⟩ :=
  ⟨hwf.1.2, hwf.2.1, fun X hX =>
    hwf.2.2 X (reachableProc_mono (C₁ := c) (C₂ := .sel p q l c)
      (fun _ h => .direct h) hX)⟩

/-- Well-formedness transfers from `cond p b ca cb` to `ca`. -/
theorem programWF_of_cond_left {D : DefSet Pid Var Expr BExpr RecVar} {p : Pid} {b : BExpr}
    {ca cb : Choreography Pid Var Expr BExpr RecVar} (hwf : ProgramWF ⟨D, .cond p b ca cb⟩) :
    ProgramWF ⟨D, ca⟩ :=
  ⟨hwf.1.1, hwf.2.1.1, fun X hX =>
    hwf.2.2 X (reachableProc_mono (C₁ := ca) (C₂ := .cond p b ca cb)
      (fun _ h => .direct (List.mem_append_left _ h)) hX)⟩

/-- Well-formedness transfers from `cond p b ca cb` to `cb`. -/
theorem programWF_of_cond_right {D : DefSet Pid Var Expr BExpr RecVar} {p : Pid} {b : BExpr}
    {ca cb : Choreography Pid Var Expr BExpr RecVar} (hwf : ProgramWF ⟨D, .cond p b ca cb⟩) :
    ProgramWF ⟨D, cb⟩ :=
  ⟨hwf.1.2, hwf.2.1.2, fun X hX =>
    hwf.2.2 X (reachableProc_mono (C₁ := cb) (C₂ := .cond p b ca cb)
      (fun _ h => .direct (List.mem_append_right _ h)) hX)⟩

/-- Well-formedness transfers from `rtCall X qs c` to its residual body `c`. -/
theorem programWF_of_rtCall {D : DefSet Pid Var Expr BExpr RecVar} {X : RecVar} {qs : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} (hwf : ProgramWF ⟨D, .rtCall X qs c⟩) :
    ProgramWF ⟨D, c⟩ :=
  ⟨hwf.1.2.2, hwf.2.1.2.2, fun Y hY =>
    hwf.2.2 Y (reachableProc_mono (C₁ := c) (C₂ := .rtCall X qs c)
      (fun _ h => .direct (List.mem_cons_of_mem _ h)) hY)⟩

/-- Every process syntactically present in `C` is in `C.usedProcs D`. -/
theorem mem_usedProcs_of_mem_pn {D : DefSet Pid Var Expr BExpr RecVar}
    {C : Choreography Pid Var Expr BExpr RecVar} {r : Pid} (h : r ∈ C.pn) :
    r ∈ C.usedProcs D := by
  induction C with
  | com p _ q _ c ih =>
    simp only [Choreography.pn, Choreography.usedProcs, List.mem_cons] at h ⊢
    rcases h with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih h))
  | sel p q _ c ih =>
    simp only [Choreography.pn, Choreography.usedProcs, List.mem_cons] at h ⊢
    rcases h with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih h))
  | cond p _ c₁ c₂ ih₁ ih₂ =>
    simp only [Choreography.pn, Choreography.usedProcs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))
  | call _ => cases h
  | rtCall X qs c ih =>
    simp only [Choreography.pn, Choreography.usedProcs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (ih h)
  | nil => cases h

/-- If `X ∈ C.calls`, then every declared participant of `X` lies in `C.usedProcs D`. -/
theorem mem_usedProcs_of_mem_calls {D : DefSet Pid Var Expr BExpr RecVar}
    {C : Choreography Pid Var Expr BExpr RecVar} {X : RecVar} {r : Pid}
    (hX : X ∈ C.calls) (hr : r ∈ (D X).1) : r ∈ C.usedProcs D := by
  induction C with
  | com _ _ _ _ c ih =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hX))
  | sel _ _ _ c ih =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hX))
  | cond _ _ c₁ c₂ ih₁ ih₂ =>
    simp only [Choreography.calls, List.mem_append] at hX
    simp only [Choreography.usedProcs, List.mem_cons, List.mem_append]
    rcases hX with h₁ | h₂
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | call Y =>
    simp only [Choreography.calls, List.mem_singleton] at hX
    subst hX
    exact hr
  | rtCall Y qs c ih =>
    simp only [Choreography.calls, List.mem_cons] at hX
    simp only [Choreography.usedProcs, List.mem_append]
    rcases hX with rfl | hc
    · exact Or.inl (Or.inr hr)
    · exact Or.inr (ih hc)
  | nil => cases hX

/-- In a well-formed program, every participant of every reachable procedure lies in `ccpPn`. -/
theorem mem_ccpPn_of_reachable {P : CCProgram Pid Var Expr BExpr RecVar}
    (hwf : ProgramWF P) {X : RecVar} (hX : ReachableProc P.procs P.main X) {r : Pid}
    (hr : r ∈ (P.procs X).1) : r ∈ P.ccpPn := by
  induction hX with
  | direct h => exact mem_usedProcs_of_mem_calls h hr
  | step hprev hcall ih =>
    have hbody := (hwf.2.2 _ hprev).2.2.2.2
    exact ih (hbody _ (mem_usedProcs_of_mem_calls hcall hr))

/-- `usedProcs` depends only on the participant-list component `fun X ↦ (D X).1` of `D`. -/
theorem usedProcs_congr_fst {D₁ D₂ : DefSet Pid Var Expr BExpr RecVar}
    (hfst : ∀ X, (D₁ X).1 = (D₂ X).1) (C : Choreography Pid Var Expr BExpr RecVar) :
    C.usedProcs D₁ = C.usedProcs D₂ := by
  induction C with
  | com p e q x c ih => simp [Choreography.usedProcs, ih]
  | sel p q l c ih => simp [Choreography.usedProcs, ih]
  | cond p b c₁ c₂ ih₁ ih₂ => simp [Choreography.usedProcs, ih₁, ih₂]
  | call X => exact hfst X
  | rtCall X qs c ih => simp [Choreography.usedProcs, hfst X, ih]
  | nil => rfl

end WellFormedness

/-! ## Operational Semantics (LTS) -/

section Semantics

variable {Pid Var Val Expr BExpr RecVar : Type*} [DecidableEq Pid] [DecidableEq Var]
variable (eval : Expr → LocalState Var Val → Val) (beval : BExpr → LocalState Var Val → Bool)

/-- Single-step labelled transition relation for Core Choreographies (Figure 1 of the paper,
extended with procedure-call and runtime-call unfolding rules). -/
inductive CCTr :
    CCConfig Pid Var Val Expr BExpr RecVar → TransitionLabel Pid Val →
    CCConfig Pid Var Val Expr BExpr RecVar → Prop where
  /-- Rule `CC_Com`: value communication from `p` to `q`. -/
  | com (D p e q x c s) :
      CCTr ⟨D, .com p e q x c, s⟩ (.com p (eval e (s p)) q)
        ⟨D, c, s[(q, x) := eval e (s p)]⟩
  /-- Rule `CC_Sel`: label selection from `p` to `q`. -/
  | sel (D p q l c s) :
      CCTr ⟨D, .sel p q l c, s⟩ (.sel p q l) ⟨D, c, s⟩
  /-- Rule `CC_Then`: conditional evaluating to `true`. -/
  | condThen (D p b c₁ c₂ s) (hb : beval b (s p) = true) :
      CCTr ⟨D, .cond p b c₁ c₂, s⟩ (.tau p) ⟨D, c₁, s⟩
  /-- Rule `C_Else`: conditional evaluating to `false`. -/
  | condElse (D p b c₁ c₂ s) (hb : beval b (s p) = false) :
      CCTr ⟨D, .cond p b c₁ c₂, s⟩ (.tau p) ⟨D, c₂, s⟩
  /-- Unfolding a single-participant procedure call directly to its body. -/
  | callLast (D X p s) (hp : p ∈ (D X).1) (he : (D X).1.erase p = []) :
      CCTr ⟨D, .call X, s⟩ (.tau p) ⟨D, (D X).2, s⟩
  /-- First participant entering a multi-participant procedure call. -/
  | callStep (D X p s) (hp : p ∈ (D X).1) (hne : (D X).1.erase p ≠ []) :
      CCTr ⟨D, .call X, s⟩ (.tau p) ⟨D, .rtCall X ((D X).1.erase p) (D X).2, s⟩
  /-- Final waiting participant entering a runtime procedure call. -/
  | rtCallLast (D X qs c p s) (hp : p ∈ qs) (he : qs.erase p = []) :
      CCTr ⟨D, .rtCall X qs c, s⟩ (.tau p) ⟨D, c, s⟩
  /-- Non-final waiting participant entering a runtime procedure call. -/
  | rtCallStep (D X qs c p s) (hp : p ∈ qs) (hne : qs.erase p ≠ []) :
      CCTr ⟨D, .rtCall X qs c, s⟩ (.tau p) ⟨D, .rtCall X (qs.erase p) c, s⟩
  /-- Rule `CC_Delay_Eta` for value communication. -/
  | delayCom {D p e q x c c' s s' t}
      (hp : ¬ inLabel p t) (hq : ¬ inLabel q t)
      (htr : CCTr ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
      CCTr ⟨D, .com p e q x c, s⟩ t ⟨D, .com p e q x c', s'⟩
  /-- Rule `CC_Delay_Eta` for label selection. -/
  | delaySel {D p q l c c' s s' t}
      (hp : ¬ inLabel p t) (hq : ¬ inLabel q t)
      (htr : CCTr ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
      CCTr ⟨D, .sel p q l c, s⟩ t ⟨D, .sel p q l c', s'⟩
  /-- Rule `CC_Delay_Cond`: out-of-order execution across a conditional. -/
  | delayCond {D p b c₁ c₂ c₁' c₂' s s' t}
      (hp : ¬ inLabel p t)
      (h₁ : CCTr ⟨D, c₁, s⟩ t ⟨D, c₁', s'⟩)
      (h₂ : CCTr ⟨D, c₂, s⟩ t ⟨D, c₂', s'⟩) :
      CCTr ⟨D, .cond p b c₁ c₂, s⟩ t ⟨D, .cond p b c₁' c₂', s'⟩
  /-- Out-of-order execution inside a runtime procedure call by processes already inside. -/
  | delayRTCall {D X qs c c' s s' t}
      (hqs : ∀ q ∈ qs, ¬ inLabel q t)
      (htr : CCTr ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
      CCTr ⟨D, .rtCall X qs c, s⟩ t ⟨D, .rtCall X qs c', s'⟩

/-- The `Cslib.LTS` instance for Core Choreographies. -/
@[expose]
def ccLTS :
    LTS (CCConfig Pid Var Val Expr BExpr RecVar) (TransitionLabel Pid Val) :=
  ⟨CCTr eval beval⟩

/-- Multistep transition relation for Core Choreographies (via `Cslib.LTS.MTr`). -/
abbrev CCMTr := (ccLTS (Pid := Pid) (Var := Var) (Val := Val) (Expr := Expr)
    (BExpr := BExpr) (RecVar := RecVar) eval beval).MTr

variable {eval beval}

/-- `CCTr` never changes the procedure definition table `defs`. -/
theorem ccTr_defs_eq {cfg cfg' : CCConfig Pid Var Val Expr BExpr RecVar}
    {t : TransitionLabel Pid Val} (h : CCTr eval beval cfg t cfg') :
    cfg'.defs = cfg.defs := by
  cases h <;> rfl

/-- `CCMTr` never changes the procedure definition table `defs`. -/
theorem ccMTr_defs_eq {cfg cfg' : CCConfig Pid Var Val Expr BExpr RecVar}
    {tl : List (TransitionLabel Pid Val)} (h : CCMTr eval beval cfg tl cfg') :
    cfg'.defs = cfg.defs := by
  induction h with
  | refl => rfl
  | stepL hstep _ ih => exact ih.trans (ccTr_defs_eq hstep)

/-- The terminated choreography `nil` has no outgoing transitions. -/
theorem not_ccTr_nil {D : DefSet Pid Var Expr BExpr RecVar} {s : State Pid Var Val}
    {t : TransitionLabel Pid Val} {cfg' : CCConfig Pid Var Val Expr BExpr RecVar} :
    ¬ CCTr eval beval ⟨D, .nil, s⟩ t cfg' := by
  intro h
  cases h

/-- Any multistep transition from `nil` has empty trace and identical endpoint. -/
theorem ccMTr_nil_eq {D : DefSet Pid Var Expr BExpr RecVar} {s : State Pid Var Val}
    {tl : List (TransitionLabel Pid Val)} {cfg' : CCConfig Pid Var Val Expr BExpr RecVar}
    (h : CCMTr eval beval ⟨D, .nil, s⟩ tl cfg') :
    tl = [] ∧ cfg' = ⟨D, .nil, s⟩ := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | stepL hstep _ => exact False.elim (not_ccTr_nil hstep)

/-- Frame property: a transition `t` leaves the local store of every process `r` not mentioned
in `t` completely unchanged. -/
theorem ccTr_frame {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) {r : Pid} (hr : ¬ inLabel r t) :
    s' r = s r := by
  generalize hcfg₁ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at h
  generalize hcfg₂ : (⟨D, c', s'⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at h
  induction h generalizing c c' s s' with
  | com D₀ p e q x c₀ s₀ =>
    cases hcfg₁; cases hcfg₂
    have hrq : r ≠ q := fun hEq => hr (Or.inr hEq)
    exact state_subst_ne_pid s₀ hrq x (eval e (s₀ p))
  | sel => cases hcfg₁; cases hcfg₂; rfl
  | condThen => cases hcfg₁; cases hcfg₂; rfl
  | condElse => cases hcfg₁; cases hcfg₂; rfl
  | callLast => cases hcfg₁; cases hcfg₂; rfl
  | callStep => cases hcfg₁; cases hcfg₂; rfl
  | rtCallLast => cases hcfg₁; cases hcfg₂; rfl
  | rtCallStep => cases hcfg₁; cases hcfg₂; rfl
  | delayCom _ _ _ ih => cases hcfg₁; cases hcfg₂; exact ih hr rfl rfl
  | delaySel _ _ _ ih => cases hcfg₁; cases hcfg₂; exact ih hr rfl rfl
  | delayCond _ _ _ ih₁ _ => cases hcfg₁; cases hcfg₂; exact ih₁ hr rfl rfl
  | delayRTCall _ _ ih => cases hcfg₁; cases hcfg₂; exact ih hr rfl rfl

/-- Locality property: if `s₁` agrees with `s` on all processes involved in `t`, then the
same transition `t` is enabled from `s₁`, modifying only processes in `t`. -/
theorem ccTr_local {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' s₁ : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩)
    (hagree : ∀ r, inLabel r t → s₁ r = s r) :
    CCTr eval beval ⟨D, c, s₁⟩ t ⟨D, c', fun r => if inLabel r t then s' r else s₁ r⟩ := by
  generalize hcfg₁ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at h
  generalize hcfg₂ : (⟨D, c', s'⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at h
  induction h generalizing c c' s s' with
  | com D₀ p e q x c₀ s₀ =>
    cases hcfg₁; cases hcfg₂
    have hp : s₁ p = s₀ p := hagree p (Or.inl rfl)
    have hq : s₁ q = s₀ q := hagree q (Or.inr rfl)
    have hstep := CCTr.com (eval := eval) (beval := beval) D p e q x c₀ s₁
    rw [hp] at hstep
    have hEq :
        (fun r => if inLabel r (.com p (eval e (s₀ p)) q) then s₀[(q, x) := eval e (s₀ p)] r
          else s₁ r) = s₁[(q, x) := eval e (s₀ p)] := by
      funext r
      by_cases hrq : r = q
      · subst hrq
        simp only [inLabel, or_true, ↓reduceIte]
        rw [state_subst_same_pid, state_subst_same_pid, hq]
      · by_cases hrp : r = p
        · subst hrp
          simp only [inLabel, true_or, ↓reduceIte]
          rw [state_subst_ne_pid s₀ hrq, state_subst_ne_pid s₁ hrq, hp]
        · simp only [inLabel, hrp, hrq, or_self, ↓reduceIte]
          rw [state_subst_ne_pid s₁ hrq]
    rw [hEq]
    exact hstep
  | sel D₀ p q l c₀ s₀ =>
    cases hcfg₁; cases hcfg₂
    have hEq :
        (fun r => if inLabel r (TransitionLabel.sel (Val := Val) p q l) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.sel D p q l c₀ s₁
  | condThen D₀ p b c₁ c₂ s₀ hb =>
    cases hcfg₁; cases hcfg₂
    have hp : s₁ p = s₀ p := hagree p rfl
    have hEq :
        (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.condThen D p b c₁ c₂ s₁ (by rw [hp]; exact hb)
  | condElse D₀ p b c₁ c₂ s₀ hb =>
    cases hcfg₁; cases hcfg₂
    have hp : s₁ p = s₀ p := hagree p rfl
    have hEq :
        (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.condElse D p b c₁ c₂ s₁ (by rw [hp]; exact hb)
  | callLast D₀ X p s₀ hp he =>
    cases hcfg₁; cases hcfg₂
    have hEq :
        (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.callLast D X p s₁ hp he
  | callStep D₀ X p s₀ hp hne =>
    cases hcfg₁; cases hcfg₂
    have hEq :
        (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.callStep D X p s₁ hp hne
  | rtCallLast D₀ X qs c₀ p s₀ hp he =>
    cases hcfg₁; cases hcfg₂
    have hEq :
        (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.rtCallLast D X qs c₀ p s₁ hp he
  | rtCallStep D₀ X qs c₀ p s₀ hp hne =>
    cases hcfg₁; cases hcfg₂
    have hEq :
        (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p) then s₀ r else s₁ r) =
          s₁ := by
      funext r; split_ifs with hr
      · exact (hagree r hr).symm
      · rfl
    rw [hEq]
    exact CCTr.rtCallStep D X qs c₀ p s₁ hp hne
  | delayCom hp hq _ ih =>
    cases hcfg₁; cases hcfg₂
    exact CCTr.delayCom hp hq (ih hagree rfl rfl)
  | delaySel hp hq _ ih =>
    cases hcfg₁; cases hcfg₂
    exact CCTr.delaySel hp hq (ih hagree rfl rfl)
  | delayCond hp _ _ ih₁ ih₂ =>
    cases hcfg₁; cases hcfg₂
    exact CCTr.delayCond hp (ih₁ hagree rfl rfl) (ih₂ hagree rfl rfl)
  | delayRTCall hqs _ ih =>
    cases hcfg₁; cases hcfg₂
    exact CCTr.delayRTCall hqs (ih hagree rfl rfl)

/-- Every process involved in a transition label `t` lies in `c.usedProcs D`. -/
theorem mem_usedProcs_of_ccTr {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val} (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩)
    {r : Pid} (hr : inLabel r t) : r ∈ c.usedProcs D := by
  generalize hcfg₁ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at h
  generalize hcfg₂ : (⟨D, c', s'⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at h
  induction h generalizing c c' s s' with
  | com =>
    cases hcfg₁; cases hcfg₂
    rcases hr with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  | sel =>
    cases hcfg₁; cases hcfg₂
    rcases hr with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  | condThen => cases hcfg₁; cases hcfg₂; cases hr; exact List.mem_cons_self
  | condElse => cases hcfg₁; cases hcfg₂; cases hr; exact List.mem_cons_self
  | callLast _ _ _ _ hp _ => cases hcfg₁; cases hcfg₂; cases hr; exact hp
  | callStep _ _ _ _ hp _ => cases hcfg₁; cases hcfg₂; cases hr; exact hp
  | rtCallLast _ _ _ _ _ _ hp _ =>
    cases hcfg₁; cases hcfg₂; cases hr
    exact List.mem_append_left _ (List.mem_append_left _ hp)
  | rtCallStep _ _ _ _ _ _ hp _ =>
    cases hcfg₁; cases hcfg₂; cases hr
    exact List.mem_append_left _ (List.mem_append_left _ hp)
  | delayCom _ _ _ ih =>
    cases hcfg₁; cases hcfg₂
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hr rfl rfl))
  | delaySel _ _ _ ih =>
    cases hcfg₁; cases hcfg₂
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hr rfl rfl))
  | delayCond _ _ _ ih₁ _ =>
    cases hcfg₁; cases hcfg₂
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ hr rfl rfl))
  | delayRTCall _ _ ih =>
    cases hcfg₁; cases hcfg₂
    exact List.mem_append_right _ (ih hr rfl rfl)

end Semantics

end Papers.arxiv_2302_14622
