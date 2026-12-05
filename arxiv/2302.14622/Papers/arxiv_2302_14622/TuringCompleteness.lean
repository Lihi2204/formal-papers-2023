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

public import Papers.arxiv_2302_14622.Amendment
public import Papers.arxiv_2302_14622.EPPCorrespondence
public import Papers.arxiv_2302_14622.RegisterMachine

/-!
# Implications of Amendment: Turing Completeness of CC, Projectable CC, and SP

This module formalizes Section 4 of Cruz-Filipe and Montesi,
*Now It Compiles! Certified Automatic Repair of Uncompilable Protocols* (`arXiv:2302.14622`),
proving that amendment and endpoint projection preserve function implementation and deriving
Turing completeness of Core Choreographies (CC), projectable Core Choreographies, and Stateful
Processes (SP) for all partial recursive functions (`Partrec` / `Nat.Partrec'`).

## Main definitions

- `TCVar`, `TCExpr`, `TCBExpr`, `tcEval`, `tcBEval`: minimal signature for Turing completeness
  over `Pid = ℕ`, `Val = ℕ`, `RecVar = ℕ` (zero, variable lookup, successor, and equality test).
- `vecOneToN`: input process vector `[1, ..., n]` (`vec_1_to_n`).
- `Implements`, `SPImplements`: strong termination, final-state correctness, and divergence
  specifications for CC and SP programs computing partial functions `List.Vector ℕ n →. ℕ`.
- `rmToCC`: compiler from well-formed register-machine programs (`RMProg`) to CC programs.

## Main results

- `amend_implements`: amending a well-formed CC program preserves function implementation.
- `epp_implements`: endpoint projection preserves function implementation on projectable
  well-formed source programs.
- `cc_turing_complete` (`CC_Turing_Complete`): every `Partrec` function is implemented by a
  well-formed CC program on input processes `1, ..., n` and output process `0`.
- `projCC_turing_complete` (`projCC_Turing_Complete`): every `Partrec` function is implemented by
  a well-formed, projectable CC program.
- `sp_turing_complete` (`SP_Turing_Complete`): every `Partrec` function is implemented by a
  well-formed SP program.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

/-! ## Generic Implementation Predicates and Preservation Theorems (§4) -/

section GenericImplements

variable {Pid Var Expr BExpr RecVar : Type*}
variable [DecidableEq Pid] [DecidableEq Var]

/-- A CC program `P` implements the `n`-ary partial function `f : List.Vector ℕ n →. ℕ` with input
processes `ps`, output process `q`, and designated register variable `x₀` when, for every initial
state `s` storing `args` at `(ps.get i, x₀)`:
1. if `w ∈ f args`, every execution terminates (`Acc`), a terminating execution to `nil` exists,
   and every terminating execution ends with `s' q x₀ = w`;
2. if `¬ (f args).Dom`, no execution ever reaches `nil`. -/
@[expose]
def Implements (eval : Expr → LocalState Var ℕ → ℕ) (beval : BExpr → LocalState Var ℕ → Bool)
    (x₀ : Var) {n : ℕ} (P : CCProgram Pid Var Expr BExpr RecVar)
    (f : List.Vector ℕ n →. ℕ) (ps : List.Vector Pid n) (q : Pid) : Prop :=
  ∀ (s : State Pid Var ℕ) (args : List.Vector ℕ n),
    (∀ i : Fin n, s (ps.get i) x₀ = args.get i) →
    (∀ w, w ∈ f args →
      Acc (fun cfg' cfg => ∃ t, CCTr eval beval cfg t cfg') ⟨P.procs, P.main, s⟩ ∧
      (∃ tl s', CCMTr eval beval ⟨P.procs, P.main, s⟩ tl ⟨P.procs, .nil, s'⟩ ∧ s' q x₀ = w) ∧
      (∀ tl s', CCMTr eval beval ⟨P.procs, P.main, s⟩ tl ⟨P.procs, .nil, s'⟩ → s' q x₀ = w)) ∧
    (¬ (f args).Dom →
      ∀ tl s', ¬ CCMTr eval beval ⟨P.procs, P.main, s⟩ tl ⟨P.procs, .nil, s'⟩)

/-- An SP program `P` implements the `n`-ary partial function `f : List.Vector ℕ n →. ℕ` with input
processes `ps`, output process `q`, and register variable `x₀` (`SP_implements` in §4). -/
@[expose]
def SPImplements (eval : Expr → LocalState Var ℕ → ℕ) (beval : BExpr → LocalState Var ℕ → Bool)
    (x₀ : Var) {n : ℕ} (P : SPProgram Pid Var Expr BExpr RecVar)
    (f : List.Vector ℕ n →. ℕ) (ps : List.Vector Pid n) (q : Pid) : Prop :=
  ∀ (s : State Pid Var ℕ) (args : List.Vector ℕ n),
    (∀ i : Fin n, s (ps.get i) x₀ = args.get i) →
    (∀ w, w ∈ f args →
      Acc (fun cfg' cfg => ∃ t, SPTr eval beval cfg t cfg') ⟨P.procs, P.net, s⟩ ∧
      (∃ tl s', SPMTr eval beval ⟨P.procs, P.net, s⟩ tl ⟨P.procs, netZero, s'⟩ ∧ s' q x₀ = w) ∧
      (∀ tl s', SPMTr eval beval ⟨P.procs, P.net, s⟩ tl ⟨P.procs, netZero, s'⟩ → s' q x₀ = w)) ∧
    (¬ (f args).Dom →
      ∀ tl s', ¬ SPMTr eval beval ⟨P.procs, P.net, s⟩ tl ⟨P.procs, netZero, s'⟩)

variable [DecidableEq Expr] [DecidableEq BExpr] [DecidableEq RecVar]

/-- Amending a well-formed CC program preserves function implementation (`amend_implements`, §4
of the paper). -/
theorem amend_implements {eval : Expr → LocalState Var ℕ → ℕ}
    {beval : BExpr → LocalState Var ℕ → Bool} {x₀ : Var}
    {n : ℕ} {P : CCProgram Pid Var Expr BExpr RecVar}
    {f : List.Vector ℕ n →. ℕ} {ps : List.Vector Pid n} {q : Pid}
    (hwf : ProgramWF P) (himp : Implements eval beval x₀ P f ps q) :
    Implements eval beval x₀ (amendP P) f ps q := by
  intro s args hargs
  obtain ⟨hconv, hdiv⟩ := himp s args hargs
  constructor
  · intro w hw
    obtain ⟨_, ⟨tl, s', hcc, hout⟩, _⟩ := hconv w hw
    obtain ⟨tl', tl'', c'', s'', _, hcc_end, ham⟩ :=
      amend_complete_many (ps := P.ccpPn) hwf hcc
    obtain ⟨_, hcfg⟩ := ccMTr_nil_eq hcc_end
    cases hcfg
    change CCMTr eval beval ⟨(amendP P).procs, (amendP P).main, s⟩ tl''
      ⟨(amendP P).procs, .nil, s'⟩ at ham
    refine ⟨ccTr_acc_of_terminates ham, ⟨tl'', s', ham, hout⟩, ?_⟩
    intro tl₁ s₁ ham₁
    have hsEq : s₁ = s' := ccMTr_nil_state_unique ham₁ ham
    rw [hsEq, hout]
  · intro hnd tl s' ham
    obtain ⟨tl', tl'', c'', s'', ham_end, hcc, _⟩ :=
      amend_sound_many (ps := P.ccpPn) hwf ham
    obtain ⟨_, hcfg⟩ := ccMTr_nil_eq ham_end
    have hnil : amend P.procs P.ccpPn c'' = .nil := congrArg CCConfig.chor hcfg
    have hc'' : c'' = .nil := amend_eq_nil_iff.1 hnil
    subst hc''
    exact hdiv hnd tl'' s'' hcc

/-- Strong termination transfers from a CC configuration to any `GoodProj`-related SP network. -/
theorem spTr_acc_of_goodProj {eval : Expr → LocalState Var ℕ → ℕ}
    {beval : BExpr → LocalState Var ℕ → Bool}
    {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar}
    {N : Network Pid Var Expr BExpr RecVar}
    {s : State Pid Var ℕ}
    (hg : GoodProj D c N)
    (hacc : Acc (fun cfg' cfg => ∃ t, CCTr eval beval cfg t cfg') ⟨D, c, s⟩) :
    Acc (fun cfg' cfg => ∃ t, SPTr eval beval cfg t cfg') ⟨eppD D, N, s⟩ := by
  generalize hcfg : (⟨D, c, s⟩ : CCConfig Pid Var ℕ Expr BExpr RecVar) = cfg at hacc
  induction hacc generalizing c N s with
  | intro _ _ ih =>
    subst hcfg
    refine Acc.intro _ (fun cfg' hstep => ?_)
    obtain ⟨t, hsp⟩ := hstep
    obtain ⟨DB', N', s'⟩ := cfg'
    have hDB : DB' = eppD D := spTr_defs_eq hsp
    subst hDB
    obtain ⟨c', hcc, hg'⟩ := epp_sound hg hsp
    exact ih ⟨D, c', s'⟩ ⟨t, hcc⟩ hg' rfl

/-- Endpoint projection of a well-formed, projectable source CC program implements the same
function (`epp_implements`, §4 of the paper). -/
theorem epp_implements {eval : Expr → LocalState Var ℕ → ℕ}
    {beval : BExpr → LocalState Var ℕ → Bool} {x₀ : Var}
    {n : ℕ} {P : CCProgram Pid Var Expr BExpr RecVar}
    {f : List.Vector ℕ n →. ℕ} {ps : List.Vector Pid n} {q : Pid}
    (hwf : ProgramWF P) (hnrt : P.main.NoRTCall) (hproj : ProjectableP P)
    (himp : Implements eval beval x₀ P f ps q) :
    SPImplements eval beval x₀ (epp P hproj) f ps q := by
  have hg0 : GoodProj P.procs P.main (epp P hproj).net :=
    goodProj_of_projectableP hwf hnrt hproj
  intro s args hargs
  obtain ⟨hconv, hdiv⟩ := himp s args hargs
  constructor
  · intro w hw
    obtain ⟨hacc, ⟨tl, s', hcc, hout⟩, hall⟩ := hconv w hw
    obtain ⟨N', hsp, hg'⟩ := epp_complete_many hg0 hcc
    have hN' : N' = netZero := (goodProj_nil_iff_netZero hg').1 rfl
    subst hN'
    refine ⟨spTr_acc_of_goodProj hg0 hacc, ⟨tl, s', hsp, hout⟩, ?_⟩
    intro tl₁ s₁ hsp₁
    obtain ⟨c₁, hcc₁, hg₁⟩ := epp_sound_many hg0 hsp₁
    have hc₁ : c₁ = .nil := (goodProj_nil_iff_netZero hg₁).2 rfl
    subst hc₁
    exact hall tl₁ s₁ hcc₁
  · intro hnd tl s' hsp
    obtain ⟨c', hcc, hg'⟩ := epp_sound_many hg0 hsp
    have hc' : c' = .nil := (goodProj_nil_iff_netZero hg').2 rfl
    subst hc'
    exact hdiv hnd tl s' hcc

end GenericImplements

/-! ## Minimal Signature and Register-Machine Compiler for Section 4 -/

/-- Local variables for Turing completeness: primary register `x` and comparison scratch `y`. -/
inductive TCVar : Type where
  /-- Primary register variable holding a process's natural-number value. -/
  | x
  /-- Scratch variable used when comparing two processes' registers. -/
  | y
  deriving DecidableEq, Repr

/-- Minimal local expressions for Turing completeness: constant zero, variable read, and
successor. -/
inductive TCExpr : Type where
  /-- Constant `0`. -/
  | zero
  /-- Read local variable `v`. -/
  | var (v : TCVar)
  /-- Successor `v + 1` of local variable `v`. -/
  | succ (v : TCVar)
  deriving DecidableEq, Repr

/-- Minimal local boolean expression for Turing completeness: equality of `x` and `y`. -/
inductive TCBExpr : Type where
  /-- Test whether local variables `x` and `y` hold equal natural numbers. -/
  | eqXY
  deriving DecidableEq, Repr

/-- Evaluator for `TCExpr`. -/
@[expose]
def tcEval : TCExpr → LocalState TCVar ℕ → ℕ
  | .zero, _ => 0
  | .var v, ls => ls v
  | .succ v, ls => ls v + 1

/-- Evaluator for `TCBExpr`. -/
@[expose]
def tcBEval : TCBExpr → LocalState TCVar ℕ → Bool
  | .eqXY, ls => decide (ls .x = ls .y)

/-- CC program specialized to the Turing-completeness signature (`Pid = ℕ`, `RecVar = ℕ`). -/
abbrev TCProgram := CCProgram ℕ TCVar TCExpr TCBExpr ℕ

/-- SP program specialized to the Turing-completeness signature (`Pid = ℕ`, `RecVar = ℕ`). -/
abbrev TCSPProgram := SPProgram ℕ TCVar TCExpr TCBExpr ℕ

/-- Input process vector `[1, 2, ..., n]` (`vec_1_to_n` in §4 of the paper). -/
@[expose]
def vecOneToN (n : ℕ) : List.Vector ℕ n :=
  List.Vector.ofFn (fun i : Fin n => i.val + 1)

/-- Continuation choreography jumping to instruction `k` if `k < progLen`, else terminating. -/
@[expose]
def rmNextChor (progLen k : ℕ) : Choreography ℕ TCVar TCExpr TCBExpr ℕ :=
  if k < progLen then .call k else .nil

/-- Compiles a single register-machine instruction into a CC choreography using helper process
`R`. -/
@[expose]
def rmInstrBody (progLen R : ℕ) : RMInstr → Choreography ℕ TCVar TCExpr TCBExpr ℕ
  | .zero r next => .com R .zero r .x (rmNextChor progLen next)
  | .copy src dst next => .com src (.var .x) dst .x (rmNextChor progLen next)
  | .inc r next =>
      .com r (.succ .x) R .x (.com R (.var .x) r .x (rmNextChor progLen next))
  | .jeq r₁ r₂ n₁ n₂ =>
      .com r₂ (.var .x) r₁ .y (.cond r₁ .eqXY (rmNextChor progLen n₁) (rmNextChor progLen n₂))

/-- Compiles a register-machine program `prog` (with registers `< R`) into a CC procedure table
where every active procedure declares participants `List.range (R + 1)`. -/
@[expose]
def rmToCCDefs (prog : RMProg) (R : ℕ) : DefSet ℕ TCVar TCExpr TCBExpr ℕ :=
  fun X =>
    match prog[X]? with
    | some instr => (List.range (R + 1), rmInstrBody prog.length R instr)
    | none => ([], .nil)

/-- Compiles a register-machine program `prog` (with registers `< R`) into a CC program. -/
@[expose]
def rmToCC (prog : RMProg) (R : ℕ) : TCProgram :=
  ⟨rmToCCDefs prog R, rmNextChor prog.length 0⟩

private theorem rmNextChor_wf (progLen k : ℕ) : (rmNextChor progLen k).WF := by
  unfold rmNextChor; split_ifs <;> trivial

private theorem rmNextChor_noRTCall (progLen k : ℕ) : (rmNextChor progLen k).NoRTCall := by
  unfold rmNextChor; split_ifs <;> trivial

private theorem rmNextChor_calls_lt {progLen k X : ℕ}
    (hX : X ∈ (rmNextChor progLen k).calls) : X < progLen := by
  unfold rmNextChor at hX
  split_ifs at hX with hk
  · simp only [Choreography.calls_call, List.mem_singleton] at hX; subst hX; exact hk
  · rw [Choreography.calls_nil] at hX; cases hX

private theorem rmNextChor_usedProcs_subset {prog : RMProg} {R k p : ℕ}
    (hp : p ∈ (rmNextChor prog.length k).usedProcs (rmToCCDefs prog R)) :
    p ∈ List.range (R + 1) := by
  unfold rmNextChor at hp
  split_ifs at hp with hk
  · simp only [Choreography.usedProcs_call, rmToCCDefs, List.getElem?_eq_getElem hk] at hp
    exact hp
  · rw [Choreography.usedProcs_nil] at hp; cases hp

private theorem rmInstrBody_calls_lt {progLen R X : ℕ} {instr : RMInstr}
    (hX : X ∈ (rmInstrBody progLen R instr).calls) : X < progLen := by
  cases instr with
  | zero _ next => exact rmNextChor_calls_lt hX
  | copy _ _ next => exact rmNextChor_calls_lt hX
  | inc _ next => exact rmNextChor_calls_lt hX
  | jeq _ _ n₁ n₂ =>
    simp only [rmInstrBody, Choreography.calls_com, Choreography.calls_cond, List.mem_append] at hX
    rcases hX with h | h
    · exact rmNextChor_calls_lt h
    · exact rmNextChor_calls_lt h

private theorem rmToCC_reachable_lt {prog : RMProg} {R X : ℕ}
    (hX : ReachableProc (rmToCCDefs prog R) (rmNextChor prog.length 0) X) :
    X < prog.length := by
  induction hX with
  | direct h => exact rmNextChor_calls_lt h
  | @step Y Z _ hcall ih =>
    simp only [rmToCCDefs, List.getElem?_eq_getElem ih] at hcall
    exact rmInstrBody_calls_lt hcall

/-- Compilation of any well-formed register-machine program yields a well-formed CC program. -/
theorem rmToCC_programWF {prog : RMProg} {R : ℕ} (hwf : RMProg.WF R prog) :
    ProgramWF (rmToCC prog R) := by
  refine ⟨rmNextChor_wf prog.length 0, rtCallWF_of_noRTCall (rmNextChor_noRTCall _ _), ?_⟩
  intro X hX
  have hXlt : X < prog.length := rmToCC_reachable_lt hX
  have hget : prog[X]? = some prog[X] := List.getElem?_eq_getElem hXlt
  have hiwf : prog[X].WF R prog.length := hwf prog[X] (List.getElem_mem hXlt)
  simp only [rmToCC, rmToCCDefs, hget]
  refine ⟨?_, List.range_ne_nil.2 (Nat.succ_ne_zero R), List.nodup_range, ?_, ?_⟩
  · cases hi : prog[X] with
    | zero r next =>
      rw [hi] at hiwf
      exact ⟨by have := hiwf.1; omega, rmNextChor_wf _ _⟩
    | copy s d next =>
      rw [hi] at hiwf
      exact ⟨hiwf.2.2.1, rmNextChor_wf _ _⟩
    | inc r next =>
      rw [hi] at hiwf
      exact ⟨by have := hiwf.1; omega, by have := hiwf.1; omega, rmNextChor_wf _ _⟩
    | jeq r₁ r₂ n₁ n₂ =>
      rw [hi] at hiwf
      exact ⟨hiwf.2.2.1.symm, rmNextChor_wf _ _, rmNextChor_wf _ _⟩
  · cases prog[X] <;>
      simp [rmInstrBody, Choreography.noRTCall_com, Choreography.noRTCall_cond, rmNextChor_noRTCall]
  · intro p hp
    cases hi : prog[X] with
    | zero r next =>
      rw [hi] at hiwf hp
      simp only [rmInstrBody, Choreography.usedProcs_com, List.mem_cons] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_self R)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.1)
      · exact rmNextChor_usedProcs_subset hp
    | copy s d next =>
      rw [hi] at hiwf hp
      simp only [rmInstrBody, Choreography.usedProcs_com, List.mem_cons] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.1)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.2.1)
      · exact rmNextChor_usedProcs_subset hp
    | inc r next =>
      rw [hi] at hiwf hp
      simp only [rmInstrBody, Choreography.usedProcs_com, List.mem_cons] at hp
      rcases hp with hp | hp | hp | hp | hp
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.1)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_self R)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_self R)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.1)
      · exact rmNextChor_usedProcs_subset hp
    | jeq r₁ r₂ n₁ n₂ =>
      rw [hi] at hiwf hp
      simp only [rmInstrBody, Choreography.usedProcs_com, Choreography.usedProcs_cond,
        List.mem_cons, List.mem_append] at hp
      rcases hp with hp | hp | hp | hp | hp
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.2.1)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.1)
      · rw [hp]; exact List.mem_range.2 (Nat.lt_succ_of_lt hiwf.1)
      · exact rmNextChor_usedProcs_subset hp
      · exact rmNextChor_usedProcs_subset hp

/-- `rmToCC prog R` has no runtime calls in its main choreography. -/
theorem rmToCC_noRTCall (prog : RMProg) (R : ℕ) : (rmToCC prog R).main.NoRTCall :=
  rmNextChor_noRTCall prog.length 0

/-- Amending `rmToCC prog R` yields a projectable CC program (`ProjectableP`). -/
theorem rmToCC_amendP_projectableP (prog : RMProg) (R : ℕ) :
    ProjectableP (amendP (rmToCC prog R)) := by
  let P := rmToCC prog R
  constructor
  · intro r hr
    exact amend_projectableC P.procs P.ccpPn P.main r (amend_usedProcs_subset P.main hr)
  · intro X r hr
    by_cases hlen : 0 < prog.length
    · have hccp : P.ccpPn = List.range (R + 1) := by
        simp [P, CCProgram.ccpPn_eq, rmToCC, rmNextChor, hlen, Choreography.usedProcs_call,
          rmToCCDefs]
      by_cases hX : X < prog.length
      · have hXps : ((amendP P).procs X).1 = P.ccpPn := by
          rw [hccp, amendP_procs, amendD_apply]
          simp [P, rmToCC, rmToCCDefs, List.getElem?_eq_getElem hX]
        have hr' : r ∈ P.ccpPn := hXps ▸ hr
        exact amend_projectableC P.procs P.ccpPn (P.procs X).2 r hr'
      · rw [amendP_procs, amendD_apply] at hr
        simp [rmToCC, rmToCCDefs, List.getElem?_eq_none (Nat.le_of_not_lt hX)] at hr
    · have hXge : prog.length ≤ X := by omega
      rw [amendP_procs, amendD_apply] at hr
      simp [rmToCC, rmToCCDefs, List.getElem?_eq_none hXge] at hr

/-- Agreement between a CC state `s` and a register-machine memory `mem` on all registers `< R`. -/
@[expose]
def StateAgree (R : ℕ) (s : State ℕ TCVar ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ r < R, s r .x = mem r

/-- Single-step forward simulation of `rmStep` by `rmToCC prog R` in at least one CC transition. -/
theorem rmStep_sim_cc {prog : RMProg} {R pc pc' : ℕ} {mem mem' : ℕ → ℕ}
    {s : State ℕ TCVar ℕ}
    (hwf : RMProg.WF R prog) (hagree : StateAgree R s mem)
    (hstep : rmStep prog pc mem = some (pc', mem')) :
    ∃ tl s',
      CCMTr tcEval tcBEval ⟨rmToCCDefs prog R, rmNextChor prog.length pc, s⟩ tl
        ⟨rmToCCDefs prog R, rmNextChor prog.length pc', s'⟩ ∧
      1 ≤ tl.length ∧ StateAgree R s' mem' := by
  have hlt : pc < prog.length := lt_length_of_rmStep_some hstep
  have hget : prog[pc]? = some prog[pc] := List.getElem?_eq_getElem hlt
  have hiwf : prog[pc].WF R prog.length := hwf prog[pc] (List.getElem_mem hlt)
  have hnext : rmNextChor prog.length pc = .call pc := by simp [rmNextChor, hlt]
  rw [hnext]
  have hDpc : rmToCCDefs prog R pc = (List.range (R + 1), rmInstrBody prog.length R prog[pc]) := by
    simp [rmToCCDefs, hget]
  have hunfold :
      CCMTr tcEval tcBEval ⟨rmToCCDefs prog R, .call pc, s⟩
        ((List.range (R + 1)).map .tau)
        ⟨rmToCCDefs prog R, rmInstrBody prog.length R prog[pc], s⟩ := by
    have h := ccMTr_call_unfold (eval := tcEval) (beval := tcBEval) (rmToCCDefs prog R) pc s
      (by rw [hDpc]; exact List.range_ne_nil.2 (Nat.succ_ne_zero R))
    simpa [hDpc] using h
  cases hi : prog[pc] with
  | zero r next =>
    rw [hi] at hget hiwf
    rw [rmStep_of_zero hget] at hstep
    cases hstep
    let s₁ := s[(r, TCVar.x) := tcEval .zero (s R)]
    have hcom : CCTr tcEval tcBEval
        ⟨rmToCCDefs prog R, rmInstrBody prog.length R (.zero r pc'), s⟩
        (.com R 0 r) ⟨rmToCCDefs prog R, rmNextChor prog.length pc', s₁⟩ :=
      .com (rmToCCDefs prog R) R .zero r .x (rmNextChor prog.length pc') s
    refine ⟨(List.range (R + 1)).map .tau ++ [.com R 0 r], s₁,
      hunfold.comp _ (by rw [hi]; exact LTS.MTr.single _ hcom), by simp, ?_⟩
    intro r' hr'
    by_cases hrr : r' = r
    · subst hrr; simp [s₁, tcEval]
    · dsimp only [s₁]; rw [state_subst_ne_pid s hrr, hagree r' hr', Function.update_of_ne hrr]
  | copy src dst next =>
    rw [hi] at hget hiwf
    rw [rmStep_of_copy hget] at hstep
    cases hstep
    let s₁ := s[(dst, TCVar.x) := tcEval (.var .x) (s src)]
    have hcom : CCTr tcEval tcBEval
        ⟨rmToCCDefs prog R, rmInstrBody prog.length R (.copy src dst pc'), s⟩
        (.com src (s src .x) dst) ⟨rmToCCDefs prog R, rmNextChor prog.length pc', s₁⟩ :=
      .com (rmToCCDefs prog R) src (.var .x) dst .x (rmNextChor prog.length pc') s
    refine ⟨(List.range (R + 1)).map .tau ++ [.com src (s src .x) dst], s₁,
      hunfold.comp _ (by rw [hi]; exact LTS.MTr.single _ hcom), by simp, ?_⟩
    intro r' hr'
    by_cases hrd : r' = dst
    · subst hrd; simp [s₁, tcEval, hagree src hiwf.1]
    · dsimp only [s₁]; rw [state_subst_ne_pid s hrd, hagree r' hr', Function.update_of_ne hrd]
  | inc r next =>
    rw [hi] at hget hiwf
    rw [rmStep_of_inc hget] at hstep
    cases hstep
    let s₁ := s[(R, TCVar.x) := tcEval (.succ .x) (s r)]
    let s₂ := s₁[(r, TCVar.x) := tcEval (.var .x) (s₁ R)]
    have hcom₁ : CCTr tcEval tcBEval
        ⟨rmToCCDefs prog R, rmInstrBody prog.length R (.inc r pc'), s⟩
        (.com r (s r .x + 1) R)
        ⟨rmToCCDefs prog R, .com R (.var .x) r .x (rmNextChor prog.length pc'), s₁⟩ :=
      .com (rmToCCDefs prog R) r (.succ .x) R .x
        (.com R (.var .x) r .x (rmNextChor prog.length pc')) s
    have hcom₂ : CCTr tcEval tcBEval
        ⟨rmToCCDefs prog R, .com R (.var .x) r .x (rmNextChor prog.length pc'), s₁⟩
        (.com R (s₁ R .x) r) ⟨rmToCCDefs prog R, rmNextChor prog.length pc', s₂⟩ :=
      .com (rmToCCDefs prog R) R (.var .x) r .x (rmNextChor prog.length pc') s₁
    refine ⟨(List.range (R + 1)).map .tau ++ [.com r (s r .x + 1) R, .com R (s₁ R .x) r], s₂,
      hunfold.comp _ (by rw [hi]; exact .stepL hcom₁ (LTS.MTr.single _ hcom₂)), by simp, ?_⟩
    intro r' hr'
    have hneR : r' ≠ R := by omega
    by_cases hrr : r' = r
    · subst hrr; simp [s₂, s₁, tcEval, hagree r' hr']
    · dsimp only [s₂, s₁]
      rw [state_subst_ne_pid _ hrr, state_subst_ne_pid s hneR, hagree r' hr',
        Function.update_of_ne hrr]
  | jeq r₁ r₂ n₁ n₂ =>
    rw [hi] at hget hiwf
    rw [rmStep_of_jeq hget] at hstep
    cases hstep
    let s₁ := s[(r₁, TCVar.y) := tcEval (.var .x) (s r₂)]
    have hcom : CCTr tcEval tcBEval
        ⟨rmToCCDefs prog R, rmInstrBody prog.length R (.jeq r₁ r₂ n₁ n₂), s⟩
        (.com r₂ (s r₂ .x) r₁)
        ⟨rmToCCDefs prog R, .cond r₁ .eqXY (rmNextChor prog.length n₁) (rmNextChor prog.length n₂),
          s₁⟩ :=
      .com (rmToCCDefs prog R) r₂ (.var .x) r₁ .y
        (.cond r₁ .eqXY (rmNextChor prog.length n₁) (rmNextChor prog.length n₂)) s
    have hagree₁ : StateAgree R s₁ mem := by
      intro r' hr'
      by_cases hrr : r' = r₁
      · subst hrr; simp [s₁, state_subst_ne_var, hagree r' hr']
      · dsimp only [s₁]; rw [state_subst_ne_pid s hrr, hagree r' hr']
    have hs₁x : s₁ r₁ .x = mem r₁ := hagree₁ r₁ hiwf.1
    have hs₁y : s₁ r₁ .y = mem r₂ := by simp [s₁, tcEval, hagree r₂ hiwf.2.1]
    by_cases heq : mem r₁ = mem r₂
    · have hb : tcBEval .eqXY (s₁ r₁) = true := by simp [tcBEval, hs₁x, hs₁y, heq]
      have hcond : CCTr tcEval tcBEval
          ⟨rmToCCDefs prog R, .cond r₁ .eqXY (rmNextChor prog.length n₁)
            (rmNextChor prog.length n₂), s₁⟩
          (.tau r₁) ⟨rmToCCDefs prog R, rmNextChor prog.length n₁, s₁⟩ :=
        .condThen (rmToCCDefs prog R) r₁ .eqXY _ _ s₁ hb
      have hbody : CCMTr tcEval tcBEval
          ⟨rmToCCDefs prog R, rmInstrBody prog.length R prog[pc], s⟩
          [.com r₂ (s r₂ .x) r₁, .tau r₁]
          ⟨rmToCCDefs prog R, rmNextChor prog.length (if mem r₁ = mem r₂ then n₁ else n₂), s₁⟩ := by
        rw [hi]; simp only [heq, ↓reduceIte]
        exact .stepL hcom (LTS.MTr.single _ hcond)
      refine ⟨(List.range (R + 1)).map .tau ++ [.com r₂ (s r₂ .x) r₁, .tau r₁], s₁,
        hunfold.comp _ hbody, by simp, hagree₁⟩
    · have hb : tcBEval .eqXY (s₁ r₁) = false := by simp [tcBEval, hs₁x, hs₁y, heq]
      have hcond : CCTr tcEval tcBEval
          ⟨rmToCCDefs prog R, .cond r₁ .eqXY (rmNextChor prog.length n₁)
            (rmNextChor prog.length n₂), s₁⟩
          (.tau r₁) ⟨rmToCCDefs prog R, rmNextChor prog.length n₂, s₁⟩ :=
        .condElse (rmToCCDefs prog R) r₁ .eqXY _ _ s₁ hb
      have hbody : CCMTr tcEval tcBEval
          ⟨rmToCCDefs prog R, rmInstrBody prog.length R prog[pc], s⟩
          [.com r₂ (s r₂ .x) r₁, .tau r₁]
          ⟨rmToCCDefs prog R, rmNextChor prog.length (if mem r₁ = mem r₂ then n₁ else n₂), s₁⟩ := by
        rw [hi]; simp only [heq, ↓reduceIte]
        exact .stepL hcom (LTS.MTr.single _ hcond)
      refine ⟨(List.range (R + 1)).map .tau ++ [.com r₂ (s r₂ .x) r₁, .tau r₁], s₁,
        hunfold.comp _ hbody, by simp, hagree₁⟩

/-- Multi-step forward simulation of `rmRun` by `rmToCC prog R`, executing at least `k` CC
transitions for a `k`-step register-machine run. -/
theorem rmRun_sim_cc {prog : RMProg} {R k pc pc' : ℕ} {mem mem' : ℕ → ℕ}
    {s : State ℕ TCVar ℕ}
    (hwf : RMProg.WF R prog) (hagree : StateAgree R s mem)
    (hrun : rmRun prog k pc mem = some (pc', mem')) :
    ∃ tl s',
      CCMTr tcEval tcBEval ⟨rmToCCDefs prog R, rmNextChor prog.length pc, s⟩ tl
        ⟨rmToCCDefs prog R, rmNextChor prog.length pc', s'⟩ ∧
      k ≤ tl.length ∧ StateAgree R s' mem' := by
  induction k generalizing pc mem s with
  | zero =>
    rw [rmRun_zero] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨[], s, .refl, le_refl 0, hagree⟩
  | succ k ih =>
    rw [rmRun_succ] at hrun
    cases hs : rmStep prog pc mem with
    | none => rw [hs] at hrun; cases hrun
    | some p =>
      rw [hs, Option.bind_some] at hrun
      obtain ⟨tl₁, s₁, hcc₁, hlen₁, hagree₁⟩ := rmStep_sim_cc hwf hagree hs
      obtain ⟨tl₂, s₂, hcc₂, hlen₂, hagree₂⟩ := ih hagree₁ hrun
      refine ⟨tl₁ ++ tl₂, s₂, hcc₁.comp _ hcc₂, ?_, hagree₂⟩
      rw [List.length_append]
      omega

/-- Any register program computing `f` compiles via `rmToCC` to a CC program implementing `f`. -/
theorem rmToCC_implements {m : ℕ} {prog : RMProg} {R : ℕ} {f : List.Vector ℕ m →. ℕ}
    {ins : List.Vector ℕ m} {out fresh : ℕ}
    (hio : ValidIO ins out fresh) (hcomp : RMComputes prog R f ins out fresh) :
    Implements tcEval tcBEval .x (rmToCC prog R) f ins out := by
  obtain ⟨hwf, hR, hspec⟩ := hcomp
  intro s args hargs
  let mem : ℕ → ℕ := fun r => s r .x
  have hagree : StateAgree R s mem := fun _ _ => rfl
  have hmem_args : ∀ i : Fin m, mem (ins.get i) = args.get i := hargs
  obtain ⟨hconv, hdiv⟩ := hspec mem args hmem_args
  constructor
  · intro w hw
    obtain ⟨mem', ⟨k, hk⟩, hout, _⟩ := hconv w hw
    obtain ⟨tl, s', hcc, _, hagree'⟩ := rmRun_sim_cc hwf hagree hk
    have hnil : rmNextChor prog.length prog.length = .nil := by simp [rmNextChor]
    rw [hnil] at hcc
    have hs'out : s' out .x = w := by
      rw [hagree' out (lt_of_lt_of_le hio.2.2.2 hR), hout]
    refine ⟨ccTr_acc_of_terminates hcc, ⟨tl, s', hcc, hs'out⟩, ?_⟩
    intro tl₁ s₁ hcc₁
    have hsEq : s₁ = s' := ccMTr_nil_state_unique hcc₁ hcc
    rw [hsEq, hs'out]
  · intro hnd tl₀ s₀ hfin
    obtain ⟨pc, _, mem', hk⟩ := hdiv hnd (tl₀.length + 1)
    obtain ⟨tl₁, s₁, hrun₁, hlen₁, _⟩ := rmRun_sim_cc hwf hagree hk
    obtain ⟨tl', _, hsum⟩ := ccMTr_to_nil_of_reach hfin hrun₁
    omega

/-! ## Headline Turing Completeness Theorems (§4) -/

private theorem validIO_vecOneToN (n : ℕ) : ValidIO (vecOneToN n) 0 (n + 1) := by
  refine ⟨?_, ?_, ?_, Nat.zero_lt_succ n⟩
  · intro i j hij h
    simp only [vecOneToN, List.Vector.get_ofFn] at h
    exact hij (Fin.ext (by omega))
  · intro i
    simp only [vecOneToN, List.Vector.get_ofFn]
    exact Nat.add_lt_add_right i.isLt 1
  · intro i
    simp only [vecOneToN, List.Vector.get_ofFn]
    omega

/-- Turing completeness of Core Choreographies (`CC_Turing_Complete`, §4 of the paper): every
partial recursive function `f : List.Vector ℕ n →. ℕ` is implemented by a well-formed CC program
with input processes `1, ..., n` and output process `0`. -/
theorem cc_turing_complete (n : ℕ) (f : List.Vector ℕ n →. ℕ) (hf : Partrec f) :
    ∃ P : TCProgram, ProgramWF P ∧ Implements tcEval tcBEval .x P f (vecOneToN n) 0 := by
  obtain ⟨prog, R, hcomp⟩ := rm_compile_partrec hf (vecOneToN n) 0 (n + 1) (validIO_vecOneToN n)
  exact ⟨rmToCC prog R, rmToCC_programWF hcomp.1, rmToCC_implements (validIO_vecOneToN n) hcomp⟩

/-- Projectable, source-level (`NoRTCall`) Turing completeness of Core Choreographies. -/
theorem projCC_turing_complete_initial (n : ℕ) (f : List.Vector ℕ n →. ℕ) (hf : Partrec f) :
    ∃ P : TCProgram, ProgramWF P ∧ P.main.NoRTCall ∧ ProjectableP P ∧
      Implements tcEval tcBEval .x P f (vecOneToN n) 0 := by
  obtain ⟨prog, R, hcomp⟩ := rm_compile_partrec hf (vecOneToN n) 0 (n + 1) (validIO_vecOneToN n)
  let P := rmToCC prog R
  have hwf : ProgramWF P := rmToCC_programWF hcomp.1
  have himp : Implements tcEval tcBEval .x P f (vecOneToN n) 0 :=
    rmToCC_implements (validIO_vecOneToN n) hcomp
  exact ⟨amendP P, amend_programWF hwf, amend_noRTCall (rmToCC_noRTCall prog R),
    rmToCC_amendP_projectableP prog R, amend_implements hwf himp⟩

/-- Turing completeness of projectable Core Choreographies (`projCC_Turing_Complete`, §4 of the
paper). -/
theorem projCC_turing_complete (n : ℕ) (f : List.Vector ℕ n →. ℕ) (hf : Partrec f) :
    ∃ P : TCProgram, ProgramWF P ∧ ProjectableP P ∧
      Implements tcEval tcBEval .x P f (vecOneToN n) 0 := by
  obtain ⟨P, hwf, _, hproj, himp⟩ := projCC_turing_complete_initial n f hf
  exact ⟨P, hwf, hproj, himp⟩

/-- Turing completeness of Stateful Processes (`SP_Turing_Complete`, §4 of the paper). -/
theorem sp_turing_complete (n : ℕ) (f : List.Vector ℕ n →. ℕ) (hf : Partrec f) :
    ∃ P : TCSPProgram, NetworkWF P.net ∧ SPImplements tcEval tcBEval .x P f (vecOneToN n) 0 := by
  obtain ⟨P, hwf, hnrt, hproj, himp⟩ := projCC_turing_complete_initial n f hf
  exact ⟨epp P hproj, epp_networkWF hwf hproj, epp_implements hwf hnrt hproj himp⟩

end Papers.arxiv_2302_14622
