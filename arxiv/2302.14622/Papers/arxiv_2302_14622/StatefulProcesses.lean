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

public import Papers.arxiv_2302_14622.CoreChoreographies

/-!
# Stateful Processes (SP)

This module formalizes the syntax, network combinators, well-formedness, and labelled transition
system (LTS) of Stateful Processes (SP) from Cruz-Filipe and Montesi,
*Now It Compiles! Certified Automatic Repair of Uncompilable Protocols* (`arXiv:2302.14622`, §2.2).

## Main definitions

- `Behaviour`: local process behaviours (`send`, `recv`, `sel`, `branch`, `cond`, `call`, `nil`).
- `Network`, `DefSetB`, `SPProgram`, `SPConfig`: process networks, procedure tables, programs,
  and execution configurations.
- `netZero`, `netSingle`, `netRemove`, `netPar`: standard network operations.
- `Behaviour.WF`, `NetworkWF`, `SPProgramWF`: absence of self-communications/selections.
- `SPTr`, `spLTS`, `SPMTr`: operational semantics and multistep transitions (via `Cslib.LTS`).

## Main results

- `spTr_defs_eq`, `spMTr_defs_eq`: invariance of procedure definitions.
- `not_spTr_zero`, `spMTr_zero_eq`: terminality of the zero network `netZero`.
- `spTr_frame_net`, `spTr_frame_state`, `spTr_local_net`: framing and locality of SP transitions.
- `spTr_det`: per-label determinism of SP transitions.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

/-! ## Syntax and Networks -/

/-- Local process behaviours in Stateful Processes (`SP`). -/
inductive Behaviour (Pid Var Expr BExpr RecVar : Type*) where
  /-- Send the evaluation of `e` to process `p` and continue as `b` (`p!e; b`). -/
  | send (p : Pid) (e : Expr) (b : Behaviour Pid Var Expr BExpr RecVar)
  /-- Receive a value from process `p`, store it in `x`, and continue as `b` (`p?x; b`). -/
  | recv (p : Pid) (x : Var) (b : Behaviour Pid Var Expr BExpr RecVar)
  /-- Send selection label `l` to process `p` and continue as `b` (`p+l; b`). -/
  | sel (p : Pid) (l : Label) (b : Behaviour Pid Var Expr BExpr RecVar)
  /-- Branch on a label received from `p` (`p & mLeft // mRight`). -/
  | branch (p : Pid) (mLeft mRight : Option (Behaviour Pid Var Expr BExpr RecVar))
  /-- Local conditional (`If g Then b₁ Else b₂`). -/
  | cond (g : BExpr) (b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar)
  /-- Local procedure call (`Call X`). -/
  | call (X : RecVar)
  /-- Terminated behaviour (`End`). -/
  | nil

/-- A network maps each process identifier to its local behaviour. -/
abbrev Network (Pid Var Expr BExpr RecVar : Type*) :=
  Pid → Behaviour Pid Var Expr BExpr RecVar

/-- A set of SP procedure definitions mapping each procedure name and process to its local
behaviour body. -/
abbrev DefSetB (Pid Var Expr BExpr RecVar : Type*) :=
  RecVar → Pid → Behaviour Pid Var Expr BExpr RecVar

/-- An SP program pairing procedure definitions with a network. -/
@[ext]
structure SPProgram (Pid Var Expr BExpr RecVar : Type*) where
  /-- The procedure definitions of the SP program. -/
  procs : DefSetB Pid Var Expr BExpr RecVar
  /-- The running network of processes (`Net P` in the paper). -/
  net : Network Pid Var Expr BExpr RecVar

/-- An SP execution configuration consisting of procedure definitions, a network, and a global
memory state. -/
@[ext]
structure SPConfig (Pid Var Val Expr BExpr RecVar : Type*) where
  /-- The procedure definitions. -/
  defs : DefSetB Pid Var Expr BExpr RecVar
  /-- The current network. -/
  net : Network Pid Var Expr BExpr RecVar
  /-- The current global memory state. -/
  state : State Pid Var Val

section NetworkOps

variable {Pid Var Expr BExpr RecVar : Type*}

/-- The terminated network mapping every process to `Behaviour.nil`. -/
@[expose]
def netZero : Network Pid Var Expr BExpr RecVar :=
  fun _ => .nil

/-- Singleton network `p[b]` mapping `p` to `b` and every other process to `nil`. -/
@[expose]
def netSingle [DecidableEq Pid] (p : Pid) (b : Behaviour Pid Var Expr BExpr RecVar) :
    Network Pid Var Expr BExpr RecVar :=
  fun q => if q = p then b else .nil

/-- Network `N \\ p` obtained by resetting process `p` to `nil`. -/
@[expose]
def netRemove [DecidableEq Pid] (N : Network Pid Var Expr BExpr RecVar) (p : Pid) :
    Network Pid Var Expr BExpr RecVar :=
  Function.update N p .nil

/-- Parallel composition `N₁ | N₂` of networks (as in §2.2 of the paper). -/
@[expose]
def netPar (N₁ N₂ : Network Pid Var Expr BExpr RecVar) :
    Network Pid Var Expr BExpr RecVar :=
  fun p => match N₁ p with
    | .nil => N₂ p
    | b => b

/-- Well-formedness of a behaviour located at process `p`: never communicates with `p` itself. -/
@[expose]
def Behaviour.WF (p : Pid) : Behaviour Pid Var Expr BExpr RecVar → Prop
  | .send q _ b => p ≠ q ∧ b.WF p
  | .recv q _ b => p ≠ q ∧ b.WF p
  | .sel q _ b => p ≠ q ∧ b.WF p
  | .branch q mL mR =>
      p ≠ q ∧ (∀ bL, mL = some bL → bL.WF p) ∧ (∀ bR, mR = some bR → bR.WF p)
  | .cond _ b₁ b₂ => b₁.WF p ∧ b₂.WF p
  | .call _ => True
  | .nil => True

/-- Well-formedness of `send q e b` at `p`. -/
theorem Behaviour.wf_send (p q : Pid) (e : Expr) (b : Behaviour Pid Var Expr BExpr RecVar) :
    (Behaviour.send q e b).WF p ↔ p ≠ q ∧ b.WF p := by
  simp only [Behaviour.WF]

/-- Well-formedness of `recv q x b` at `p`. -/
theorem Behaviour.wf_recv (p q : Pid) (x : Var) (b : Behaviour Pid Var Expr BExpr RecVar) :
    (Behaviour.recv q x b).WF p ↔ p ≠ q ∧ b.WF p := by
  simp only [Behaviour.WF]

/-- Well-formedness of `sel q l b` at `p`. -/
theorem Behaviour.wf_sel (p q : Pid) (l : Label) (b : Behaviour Pid Var Expr BExpr RecVar) :
    (Behaviour.sel q l b).WF p ↔ p ≠ q ∧ b.WF p := by
  simp only [Behaviour.WF]

/-- Well-formedness of `branch q mL mR` at `p`. -/
theorem Behaviour.wf_branch (p q : Pid)
    (mL mR : Option (Behaviour Pid Var Expr BExpr RecVar)) :
    (Behaviour.branch q mL mR).WF p ↔
      p ≠ q ∧ (∀ bL, mL = some bL → bL.WF p) ∧ (∀ bR, mR = some bR → bR.WF p) := by
  simp only [Behaviour.WF]

/-- Well-formedness of `cond g b₁ b₂` at `p`. -/
theorem Behaviour.wf_cond (p : Pid) (g : BExpr)
    (b₁ b₂ : Behaviour Pid Var Expr BExpr RecVar) :
    (Behaviour.cond g b₁ b₂).WF p ↔ b₁.WF p ∧ b₂.WF p := by
  simp only [Behaviour.WF]

/-- `call X` is always well-formed at `p`. -/
theorem Behaviour.wf_call (p : Pid) (X : RecVar) :
    (Behaviour.call X : Behaviour Pid Var Expr BExpr RecVar).WF p := by
  simp only [Behaviour.WF]

/-- `nil` is always well-formed at `p`. -/
theorem Behaviour.wf_nil (p : Pid) :
    (Behaviour.nil : Behaviour Pid Var Expr BExpr RecVar).WF p := by
  simp only [Behaviour.WF]

/-- Well-formedness of a network (`Network_WF` in the paper): every process behaviour is
well-formed at its own process identifier. -/
@[expose]
def NetworkWF (N : Network Pid Var Expr BExpr RecVar) : Prop :=
  ∀ p, (N p).WF p

/-- Well-formedness of an SP program: both the running network and all procedure bodies are
well-formed. -/
@[expose]
def SPProgramWF (P : SPProgram Pid Var Expr BExpr RecVar) : Prop :=
  NetworkWF P.net ∧ ∀ X p, (P.procs X p).WF p

end NetworkOps

/-! ## Operational Semantics (LTS) -/

section Semantics

variable {Pid Var Val Expr BExpr RecVar : Type*} [DecidableEq Pid] [DecidableEq Var]
variable (eval : Expr → LocalState Var Val → Val) (beval : BExpr → LocalState Var Val → Bool)

/-- Single-step labelled transition relation for Stateful Processes (Figure 2 of the paper,
plus `condElse` and `call`). -/
inductive SPTr :
    SPConfig Pid Var Val Expr BExpr RecVar → TransitionLabel Pid Val →
    SPConfig Pid Var Val Expr BExpr RecVar → Prop where
  /-- Rule `SP_Com`: synchronized value communication between `p` and `q`. -/
  | com {D N s p q e x b₁ b₂}
      (hp : N p = .send q e b₁) (hq : N q = .recv p x b₂) :
      SPTr ⟨D, N, s⟩ (.com p (eval e (s p)) q)
        ⟨D, Function.update (Function.update N p b₁) q b₂, s[(q, x) := eval e (s p)]⟩
  /-- Rule `SP_LSel`: synchronized left-label selection from `p` to `q`. -/
  | selLeft {D N s p q b₁ bL mR}
      (hp : N p = .sel q .left b₁) (hq : N q = .branch p (some bL) mR) :
      SPTr ⟨D, N, s⟩ (.sel p q .left)
        ⟨D, Function.update (Function.update N p b₁) q bL, s⟩
  /-- Rule `SP_RSel`: synchronized right-label selection from `p` to `q`. -/
  | selRight {D N s p q b₁ mL bR}
      (hp : N p = .sel q .right b₁) (hq : N q = .branch p mL (some bR)) :
      SPTr ⟨D, N, s⟩ (.sel p q .right)
        ⟨D, Function.update (Function.update N p b₁) q bR, s⟩
  /-- Rule `SP_Then`: local conditional evaluating to `true`. -/
  | condThen {D N s p g b₁ b₂}
      (hp : N p = .cond g b₁ b₂) (hb : beval g (s p) = true) :
      SPTr ⟨D, N, s⟩ (.tau p) ⟨D, Function.update N p b₁, s⟩
  /-- Local conditional evaluating to `false`. -/
  | condElse {D N s p g b₁ b₂}
      (hp : N p = .cond g b₁ b₂) (hb : beval g (s p) = false) :
      SPTr ⟨D, N, s⟩ (.tau p) ⟨D, Function.update N p b₂, s⟩
  /-- Local procedure call unfolding at process `p`. -/
  | call {D N s p X}
      (hp : N p = .call X) :
      SPTr ⟨D, N, s⟩ (.tau p) ⟨D, Function.update N p (D X p), s⟩

/-- The `Cslib.LTS` instance for Stateful Processes. -/
@[expose]
def spLTS :
    LTS (SPConfig Pid Var Val Expr BExpr RecVar) (TransitionLabel Pid Val) :=
  ⟨SPTr eval beval⟩

/-- Multistep transition relation for Stateful Processes (via `Cslib.LTS.MTr`). -/
abbrev SPMTr := (spLTS (Pid := Pid) (Var := Var) (Val := Val) (Expr := Expr)
    (BExpr := BExpr) (RecVar := RecVar) eval beval).MTr

variable {eval beval}

/-- `SPTr` never modifies the procedure definitions `defs`. -/
theorem spTr_defs_eq {cfg cfg' : SPConfig Pid Var Val Expr BExpr RecVar}
    {t : TransitionLabel Pid Val} (h : SPTr eval beval cfg t cfg') :
    cfg'.defs = cfg.defs := by
  cases h <;> rfl

/-- `SPMTr` never modifies the procedure definitions `defs`. -/
theorem spMTr_defs_eq {cfg cfg' : SPConfig Pid Var Val Expr BExpr RecVar}
    {tl : List (TransitionLabel Pid Val)} (h : SPMTr eval beval cfg tl cfg') :
    cfg'.defs = cfg.defs := by
  induction h with
  | refl => rfl
  | stepL hstep _ ih => exact ih.trans (spTr_defs_eq hstep)

/-- The terminated network `netZero` has no outgoing transitions. -/
theorem not_spTr_zero {D : DefSetB Pid Var Expr BExpr RecVar} {s : State Pid Var Val}
    {t : TransitionLabel Pid Val} {cfg' : SPConfig Pid Var Val Expr BExpr RecVar} :
    ¬ SPTr eval beval ⟨D, netZero, s⟩ t cfg' := by
  intro h
  cases h <;> simp [netZero] at *

/-- Any multistep SP transition from `netZero` is empty and preserves the configuration. -/
theorem spMTr_zero_eq {D : DefSetB Pid Var Expr BExpr RecVar} {s : State Pid Var Val}
    {tl : List (TransitionLabel Pid Val)} {cfg' : SPConfig Pid Var Val Expr BExpr RecVar}
    (h : SPMTr eval beval ⟨D, netZero, s⟩ tl cfg') :
    tl = [] ∧ cfg' = ⟨D, netZero, s⟩ := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | stepL hstep _ => exact False.elim (not_spTr_zero hstep)

/-- Frame property for networks: an SP transition `t` leaves the behaviour of every process
`r` not in `t` unchanged. -/
theorem spTr_frame_net {D : DefSetB Pid Var Expr BExpr RecVar}
    {N N' : Network Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h : SPTr eval beval ⟨D, N, s⟩ t ⟨D, N', s'⟩) {r : Pid} (hr : ¬ inLabel r t) :
    N' r = N r := by
  cases h with
  | com =>
    have hrp : r ≠ _ := fun hEq => hr (Or.inl hEq)
    have hrq : r ≠ _ := fun hEq => hr (Or.inr hEq)
    simp [Function.update_of_ne hrq, Function.update_of_ne hrp]
  | selLeft =>
    have hrp : r ≠ _ := fun hEq => hr (Or.inl hEq)
    have hrq : r ≠ _ := fun hEq => hr (Or.inr hEq)
    simp [Function.update_of_ne hrq, Function.update_of_ne hrp]
  | selRight =>
    have hrp : r ≠ _ := fun hEq => hr (Or.inl hEq)
    have hrq : r ≠ _ := fun hEq => hr (Or.inr hEq)
    simp [Function.update_of_ne hrq, Function.update_of_ne hrp]
  | condThen =>
    have hrp : r ≠ _ := fun hEq => hr hEq
    simp [Function.update_of_ne hrp]
  | condElse =>
    have hrp : r ≠ _ := fun hEq => hr hEq
    simp [Function.update_of_ne hrp]
  | call =>
    have hrp : r ≠ _ := fun hEq => hr hEq
    simp [Function.update_of_ne hrp]

/-- Frame property for states: an SP transition `t` leaves the store of every process `r` not
in `t` unchanged. -/
theorem spTr_frame_state {D : DefSetB Pid Var Expr BExpr RecVar}
    {N N' : Network Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h : SPTr eval beval ⟨D, N, s⟩ t ⟨D, N', s'⟩) {r : Pid} (hr : ¬ inLabel r t) :
    s' r = s r := by
  cases h with
  | com =>
    have hrq : r ≠ _ := fun hEq => hr (Or.inr hEq)
    exact state_subst_ne_pid s hrq _ _
  | selLeft => rfl
  | selRight => rfl
  | condThen => rfl
  | condElse => rfl
  | call => rfl

/-- Locality of SP transitions with respect to the network: if `N₁` agrees with `N` on all
processes mentioned in `t`, then `N₁` performs the exact same transition `t`, changing only
the behaviours of processes in `t`. -/
theorem spTr_local_net {D : DefSetB Pid Var Expr BExpr RecVar}
    {N N' N₁ : Network Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h : SPTr eval beval ⟨D, N, s⟩ t ⟨D, N', s'⟩)
    (hagree : ∀ r, inLabel r t → N₁ r = N r) :
    SPTr eval beval ⟨D, N₁, s⟩ t ⟨D, fun r => if inLabel r t then N' r else N₁ r, s'⟩ := by
  cases h with
  | @com _ _ _ p q e x b₁ b₂ hp hq =>
    have hpq : p ≠ q := by intro hEq; subst hEq; rw [hp] at hq; cases hq
    have hp₁ : N₁ p = .send q e b₁ := (hagree p (Or.inl rfl)).trans hp
    have hq₁ : N₁ q = .recv p x b₂ := (hagree q (Or.inr rfl)).trans hq
    convert SPTr.com (eval := eval) (beval := beval) hp₁ hq₁ using 2
    funext r
    by_cases hrq : r = q
    · subst hrq; simp [inLabel_com]
    · by_cases hrp : r = p
      · subst hrp; simp [inLabel_com, Function.update_of_ne hpq]
      · simp [inLabel_com, hrp, hrq]
  | @selLeft _ _ _ p q b₁ bL mR hp hq =>
    have hpq : p ≠ q := by intro hEq; subst hEq; rw [hp] at hq; cases hq
    have hp₁ : N₁ p = .sel q .left b₁ := (hagree p (Or.inl rfl)).trans hp
    have hq₁ : N₁ q = .branch p (some bL) mR := (hagree q (Or.inr rfl)).trans hq
    convert SPTr.selLeft (eval := eval) (beval := beval) hp₁ hq₁ using 2
    funext r
    by_cases hrq : r = q
    · subst hrq; simp [inLabel_sel]
    · by_cases hrp : r = p
      · subst hrp; simp [inLabel_sel, Function.update_of_ne hpq]
      · simp [inLabel_sel, hrp, hrq]
  | @selRight _ _ _ p q b₁ mL bR hp hq =>
    have hpq : p ≠ q := by intro hEq; subst hEq; rw [hp] at hq; cases hq
    have hp₁ : N₁ p = .sel q .right b₁ := (hagree p (Or.inl rfl)).trans hp
    have hq₁ : N₁ q = .branch p mL (some bR) := (hagree q (Or.inr rfl)).trans hq
    convert SPTr.selRight (eval := eval) (beval := beval) hp₁ hq₁ using 2
    funext r
    by_cases hrq : r = q
    · subst hrq; simp [inLabel_sel]
    · by_cases hrp : r = p
      · subst hrp; simp [inLabel_sel, Function.update_of_ne hpq]
      · simp [inLabel_sel, hrp, hrq]
  | @condThen _ _ _ p g b₁ b₂ hp hb =>
    have hp₁ : N₁ p = .cond g b₁ b₂ := (hagree p rfl).trans hp
    convert SPTr.condThen (eval := eval) (beval := beval) hp₁ hb using 2
    funext r
    by_cases hrp : r = p
    · subst hrp; simp [inLabel_tau]
    · simp [inLabel_tau, hrp]
  | @condElse _ _ _ p g b₁ b₂ hp hb =>
    have hp₁ : N₁ p = .cond g b₁ b₂ := (hagree p rfl).trans hp
    convert SPTr.condElse (eval := eval) (beval := beval) hp₁ hb using 2
    funext r
    by_cases hrp : r = p
    · subst hrp; simp [inLabel_tau]
    · simp [inLabel_tau, hrp]
  | @call _ _ _ p X hp =>
    have hp₁ : N₁ p = .call X := (hagree p rfl).trans hp
    convert SPTr.call (eval := eval) (beval := beval) hp₁ using 2
    funext r
    by_cases hrp : r = p
    · subst hrp; simp [inLabel_tau]
    · simp [inLabel_tau, hrp]

/-- `SPTr` is deterministic given the source configuration and transition label. -/
theorem spTr_det {D : DefSetB Pid Var Expr BExpr RecVar}
    {N N₁ N₂ : Network Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h₁ : SPTr eval beval ⟨D, N, s⟩ t ⟨D, N₁, s₁⟩)
    (h₂ : SPTr eval beval ⟨D, N, s⟩ t ⟨D, N₂, s₂⟩) :
    N₁ = N₂ ∧ s₁ = s₂ := by
  generalize ht : t = t' at h₂
  cases h₁ with
  | @com _ _ _ p q e x b₁ b₂ hp₁ hq₁ =>
    cases h₂ with
    | com hp₂ hq₂ =>
      injection ht with hpe hv hqe
      subst hpe; subst hqe
      rw [hp₁] at hp₂; cases hp₂
      rw [hq₁] at hq₂; cases hq₂
      exact ⟨rfl, rfl⟩
    | selLeft => cases ht
    | selRight => cases ht
    | condThen => cases ht
    | condElse => cases ht
    | call => cases ht
  | selLeft hp₁ hq₁ =>
    cases h₂ with
    | com => cases ht
    | selLeft hp₂ hq₂ =>
      cases ht
      rw [hp₁] at hp₂; cases hp₂
      rw [hq₁] at hq₂; cases hq₂
      exact ⟨rfl, rfl⟩
    | selRight => cases ht
    | condThen => cases ht
    | condElse => cases ht
    | call => cases ht
  | selRight hp₁ hq₁ =>
    cases h₂ with
    | com => cases ht
    | selLeft => cases ht
    | selRight hp₂ hq₂ =>
      cases ht
      rw [hp₁] at hp₂; cases hp₂
      rw [hq₁] at hq₂; cases hq₂
      exact ⟨rfl, rfl⟩
    | condThen => cases ht
    | condElse => cases ht
    | call => cases ht
  | condThen hp₁ hb₁ =>
    cases h₂ with
    | com => cases ht
    | selLeft => cases ht
    | selRight => cases ht
    | condThen hp₂ _ =>
      cases ht; rw [hp₁] at hp₂; cases hp₂; exact ⟨rfl, rfl⟩
    | condElse hp₂ hb₂ =>
      cases ht; rw [hp₁] at hp₂; cases hp₂; rw [hb₁] at hb₂; cases hb₂
    | call hp₂ =>
      cases ht; rw [hp₁] at hp₂; cases hp₂
  | condElse hp₁ hb₁ =>
    cases h₂ with
    | com => cases ht
    | selLeft => cases ht
    | selRight => cases ht
    | condThen hp₂ hb₂ =>
      cases ht; rw [hp₁] at hp₂; cases hp₂; rw [hb₁] at hb₂; cases hb₂
    | condElse hp₂ _ =>
      cases ht; rw [hp₁] at hp₂; cases hp₂; exact ⟨rfl, rfl⟩
    | call hp₂ =>
      cases ht; rw [hp₁] at hp₂; cases hp₂
  | call hp₁ =>
    cases h₂ with
    | com => cases ht
    | selLeft => cases ht
    | selRight => cases ht
    | condThen hp₂ => cases ht; rw [hp₁] at hp₂; cases hp₂
    | condElse hp₂ => cases ht; rw [hp₁] at hp₂; cases hp₂
    | call hp₂ => cases ht; rw [hp₁] at hp₂; cases hp₂; exact ⟨rfl, rfl⟩

end Semantics

end Papers.arxiv_2302_14622
