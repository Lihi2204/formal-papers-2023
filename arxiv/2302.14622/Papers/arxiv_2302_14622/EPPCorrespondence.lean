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

public import Papers.arxiv_2302_14622.EPP

/-!
# Endpoint Projection (EPP): Operational Correspondence

This module proves the full operational correspondence (EPP completeness and EPP soundness)
between well-formed projectable Core Choreographies and their Stateful Processes projections
used in §4 of Cruz-Filipe and Montesi,
*Now It Compiles! Certified Automatic Repair of Uncompilable Protocols* (`arXiv:2302.14622`).

## Main definitions

- `EppRel`, `RTCallProjInv`, `GoodProj`: runtime simulation invariant between CC choreographies
  and SP networks under `MoreBranches`.

## Main results

- `bproj_mono_of_ccTr`: monotonicity of projection along disjoint CC transitions.
- `goodProj_of_projectableP`: initial satisfaction of `GoodProj` for `epp P hproj`.
- `epp_complete`, `epp_complete_many`: 1-step and multi-step completeness of EPP.
- `epp_sound`, `epp_sound_many`: 1-step and multi-step soundness of EPP.
- `goodProj_nil_iff_netZero`: termination correspondence between `Choreography.nil` and `netZero`.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

section SimulationInvariants

variable {Pid Var Expr BExpr RecVar : Type*}

/-- Pointwise simulation relation between a CC choreography `c` and an SP network `N`: for
every process `p`, `c` projects to some `b` with `MoreBranches b (N p)`. -/
@[expose]
def EppRel (D : DefSet Pid Var Expr BExpr RecVar)
    (c : Choreography Pid Var Expr BExpr RecVar)
    (N : Network Pid Var Expr BExpr RecVar) : Prop :=
  ∀ p, ∃ b, BProj D c p b ∧ MoreBranches b (N p)

/-- Runtime-call projection invariant: for every waiting process `q ∈ qs` in `rtCall X qs c`,
`c`'s projection on `q` sits below `(D X).2`'s projection on `q` under `MoreBranches`. -/
@[expose]
def RTCallProjInv (D : DefSet Pid Var Expr BExpr RecVar) :
    Choreography Pid Var Expr BExpr RecVar → Prop
  | .com _ _ _ _ c => RTCallProjInv D c
  | .sel _ _ _ c => RTCallProjInv D c
  | .cond _ _ c₁ c₂ => RTCallProjInv D c₁ ∧ RTCallProjInv D c₂
  | .call _ => True
  | .rtCall X qs c =>
      RTCallProjInv D c ∧
      ∀ q ∈ qs, ∃ b b₀, BProj D c q b ∧ BProj D (D X).2 q b₀ ∧ MoreBranches b b₀
  | .nil => True

/-- Combined runtime EPP invariant relating CC choreography `(D, c)` and SP network `N`. -/
@[expose]
def GoodProj (D : DefSet Pid Var Expr BExpr RecVar)
    (c : Choreography Pid Var Expr BExpr RecVar)
    (N : Network Pid Var Expr BExpr RecVar) : Prop :=
  ProgramWF ⟨D, c⟩ ∧
  (∀ X, ReachableProc D c X → ∀ p, ProjectableB D (D X).2 p) ∧
  RTCallProjInv D c ∧
  EppRel D c N

/-- Any `NoRTCall` choreography trivially satisfies `RTCallProjInv`. -/
theorem rtCallProjInv_of_noRTCall {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} (h : c.NoRTCall) : RTCallProjInv D c := by
  induction c with
  | com _ _ _ _ c₀ ih => exact ih h
  | sel _ _ _ c₀ ih => exact ih h
  | cond _ _ ca cb iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | call _ => trivial
  | rtCall _ _ _ => exact False.elim h
  | nil => trivial

/-- Under `GoodProj`, the choreography is `nil` if and only if the SP network is `netZero`. -/
theorem goodProj_nil_iff_netZero {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {N : Network Pid Var Expr BExpr RecVar}
    (hg : GoodProj D c N) :
    c = .nil ↔ N = netZero := by
  constructor
  · rintro rfl
    funext r
    obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
    cases hb
    exact eq_nil_of_moreBranches_nil hle
  · intro hN
    subst hN
    cases c with
    | com p e q x c₀ =>
      obtain ⟨b, hb, hle⟩ := hg.2.2.2 p
      cases hb with
      | send _ => obtain ⟨_, hEq, _⟩ := moreBranches_send_inv hle; cases hEq
      | recv hne => exact False.elim (hne rfl)
      | comOther hp => exact False.elim (hp rfl)
    | sel p q l c₀ =>
      obtain ⟨b, hb, hle⟩ := hg.2.2.2 p
      cases hb with
      | pick _ => obtain ⟨_, hEq, _⟩ := moreBranches_sel_inv hle; cases hEq
      | left hne => exact False.elim (hne rfl)
      | right hne => exact False.elim (hne rfl)
      | selOther hp => exact False.elim (hp rfl)
    | cond p g ca cb =>
      obtain ⟨b, hb, hle⟩ := hg.2.2.2 p
      cases hb with
      | condGuard _ _ => obtain ⟨_, _, hEq, _, _⟩ := moreBranches_cond_inv hle; cases hEq
      | condOther hne => exact False.elim (hne rfl)
    | call X =>
      have hX := hg.1.2.2 X (.direct (List.mem_singleton_self X))
      cases hps : (D X).1 with
      | nil => exact False.elim (hX.2.1 hps)
      | cons p ps =>
        obtain ⟨b, hb, hle⟩ := hg.2.2.2 p
        have hp : p ∈ (D X).1 := by rw [hps]; exact List.mem_cons_self
        cases hb with
        | callIn _ => have hEq := moreBranches_call_inv hle; cases hEq
        | callOut hnr => exact False.elim (hnr hp)
    | rtCall X qs c₀ =>
      cases qs with
      | nil => exact False.elim (hg.1.1.1 rfl)
      | cons q rest =>
        obtain ⟨b, hb, hle⟩ := hg.2.2.2 q
        cases hb with
        | rtCallIn _ => have hEq := moreBranches_call_inv hle; cases hEq
        | rtCallOut hnr => exact False.elim (hnr List.mem_cons_self)
    | nil => rfl

end SimulationInvariants

section ProjectionMonotonicity

variable {Pid Var Val Expr BExpr RecVar : Type*} [DecidableEq Pid] [DecidableEq Var]
variable {eval : Expr → LocalState Var Val → Val} {beval : BExpr → LocalState Var Val → Bool}

/-- Projection monotonicity along disjoint CC transitions: a transition not involving `r`
preserves projectability on `r` and shrinks `r`'s projection under `MoreBranches`. -/
theorem bproj_mono_of_ccTr {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val} {r : Pid} {b : Behaviour Pid Var Expr BExpr RecVar}
    (hwf : ProgramWF ⟨D, c⟩)
    (htr : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩)
    (hnr : ¬ inLabel r t) (hb : BProj D c r b) :
    ∃ b', BProj D c' r b' ∧ MoreBranches b' b := by
  induction c generalizing c' s s' b with
  | com p e q x c₀ ih =>
    cases htr with
    | com =>
      have hrp : p ≠ r := fun h => hnr (Or.inl h.symm)
      have hrq : q ≠ r := fun h => hnr (Or.inr h.symm)
      cases hb with
      | send => exact False.elim (hrp rfl)
      | recv => exact False.elim (hrq rfl)
      | comOther _ _ hb₀ => exact ⟨b, hb₀, moreBranches_refl b⟩
    | delayCom _ _ htr₀ =>
      cases hb with
      | send hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_com hwf) htr₀ hb₀
        exact ⟨.send q e b', .send hb', .send hle⟩
      | recv hne hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_com hwf) htr₀ hb₀
        exact ⟨.recv p x b', .recv hne hb', .recv hle⟩
      | comOther hp hq hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_com hwf) htr₀ hb₀
        exact ⟨b', .comOther hp hq hb', hle⟩
  | sel p q l c₀ ih =>
    cases htr with
    | sel =>
      have hrp : p ≠ r := fun h => hnr (Or.inl h.symm)
      have hrq : q ≠ r := fun h => hnr (Or.inr h.symm)
      cases hb with
      | pick => exact False.elim (hrp rfl)
      | left => exact False.elim (hrq rfl)
      | right => exact False.elim (hrq rfl)
      | selOther _ _ hb₀ => exact ⟨b, hb₀, moreBranches_refl b⟩
    | delaySel _ _ htr₀ =>
      cases hb with
      | pick hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_sel hwf) htr₀ hb₀
        exact ⟨.sel q l b', .pick hb', .sel hle⟩
      | left hne hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_sel hwf) htr₀ hb₀
        exact ⟨.branch p (some b') none, .left hne hb', .branch (.someSome hle) .noneNone⟩
      | right hne hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_sel hwf) htr₀ hb₀
        exact ⟨.branch p none (some b'), .right hne hb', .branch .noneNone (.someSome hle)⟩
      | selOther hp hq hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_sel hwf) htr₀ hb₀
        exact ⟨b', .selOther hp hq hb', hle⟩
  | cond p g ca cb iha ihb =>
    cases htr with
    | condThen =>
      have hpr : p ≠ r := fun h => hnr h.symm
      cases hb with
      | condGuard => exact False.elim (hpr rfl)
      | condOther _ ha _ hm => exact ⟨_, ha, merge_moreBranches_left hm⟩
    | condElse =>
      have hpr : p ≠ r := fun h => hnr h.symm
      cases hb with
      | condGuard => exact False.elim (hpr rfl)
      | condOther _ _ hb' hm => exact ⟨_, hb', merge_moreBranches_right hm⟩
    | delayCond _ ha hb' =>
      cases hb with
      | condGuard hpa hpb =>
        obtain ⟨ba', hba', hlea⟩ := iha (programWF_of_cond_left hwf) ha hpa
        obtain ⟨bb', hbb', hleb⟩ := ihb (programWF_of_cond_right hwf) hb' hpb
        exact ⟨.cond g ba' bb', .condGuard hba' hbb', .cond hlea hleb⟩
      | condOther hne hpa hpb hm =>
        obtain ⟨ba', hba', hlea⟩ := iha (programWF_of_cond_left hwf) ha hpa
        obtain ⟨bb', hbb', hleb⟩ := ihb (programWF_of_cond_right hwf) hb' hpb
        have hlea' := moreBranches_trans hlea (merge_moreBranches_left hm)
        have hleb' := moreBranches_trans hleb (merge_moreBranches_right hm)
        obtain ⟨bm, hmm, hlem⟩ := merge_exists_of_moreBranches hlea' hleb'
        exact ⟨bm, .condOther hne hba' hbb' hmm, hlem⟩
  | call X =>
    have hX := hwf.2.2 X (.direct (List.mem_singleton_self X))
    cases htr with
    | callLast _ _ p _ hp he =>
      have hrp : r ≠ p := fun h => hnr h
      cases hb with
      | callIn hr =>
        have hmem : r ∈ (D X).1.erase p := (List.mem_erase_of_ne hrp).2 hr
        rw [he] at hmem; cases hmem
      | callOut hnr' =>
        have hnot : r ∉ (D X).2.usedProcs D := fun h => hnr' (hX.2.2.2.2 r h)
        exact ⟨.nil, bproj_nil_of_not_mem_usedProcs hnot, .nil⟩
    | callStep _ _ p _ hp _ =>
      have hrp : r ≠ p := fun h => hnr h
      cases hb with
      | callIn hr =>
        have hmem : r ∈ (D X).1.erase p := (List.mem_erase_of_ne hrp).2 hr
        exact ⟨.call X, .rtCallIn hmem, .call⟩
      | callOut hnr' =>
        have hnotq : r ∉ (D X).1.erase p := fun h => hnr' (List.mem_of_mem_erase h)
        have hnot : r ∉ (D X).2.usedProcs D := fun h => hnr' (hX.2.2.2.2 r h)
        exact ⟨.nil, .rtCallOut hnotq (bproj_nil_of_not_mem_usedProcs hnot), .nil⟩
  | rtCall X qs c₀ ih =>
    cases htr with
    | rtCallLast _ _ _ _ p _ hp he =>
      have hrp : r ≠ p := fun h => hnr h
      cases hb with
      | rtCallIn hr =>
        have hmem : r ∈ qs.erase p := (List.mem_erase_of_ne hrp).2 hr
        rw [he] at hmem; cases hmem
      | rtCallOut _ hb₀ => exact ⟨b, hb₀, moreBranches_refl b⟩
    | rtCallStep _ _ _ _ p _ hp _ =>
      have hrp : r ≠ p := fun h => hnr h
      cases hb with
      | rtCallIn hr =>
        have hmem : r ∈ qs.erase p := (List.mem_erase_of_ne hrp).2 hr
        exact ⟨.call X, .rtCallIn hmem, .call⟩
      | rtCallOut hnr' hb₀ =>
        have hnot : r ∉ qs.erase p := fun h => hnr' (List.mem_of_mem_erase h)
        exact ⟨b, .rtCallOut hnot hb₀, moreBranches_refl b⟩
    | delayRTCall _ htr₀ =>
      cases hb with
      | rtCallIn hr => exact ⟨.call X, .rtCallIn hr, .call⟩
      | rtCallOut hnr' hb₀ =>
        obtain ⟨b', hb', hle⟩ := ih (programWF_of_rtCall hwf) htr₀ hb₀
        exact ⟨b', .rtCallOut hnr' hb', hle⟩
  | nil => cases htr

end ProjectionMonotonicity

section OperationalCorrespondence

variable {Pid Var Val Expr BExpr RecVar : Type*}
variable [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar]
variable {eval : Expr → LocalState Var Val → Val} {beval : BExpr → LocalState Var Val → Bool}

/-- A well-formed, `NoRTCall`, projectable CC program satisfies `GoodProj` with its EPP. -/
theorem goodProj_of_projectableP {P : CCProgram Pid Var Expr BExpr RecVar}
    (hwf : ProgramWF P) (hnrt : P.main.NoRTCall) (hproj : ProjectableP P) :
    GoodProj P.procs P.main (epp P hproj).net := by
  refine ⟨hwf, fun X hX r => projectableB_proc_all_of_projectableP hwf hproj hX r,
    rtCallProjInv_of_noRTCall hnrt, fun r => ?_⟩
  obtain ⟨b, hb⟩ := projectableB_all_of_projectableP hproj r
  refine ⟨b, hb, ?_⟩
  change MoreBranches b (eppNet P.procs P.main r)
  rw [eppNet_eq_of_bproj hb]
  exact moreBranches_refl b

private theorem goodProj_of_com {D : DefSet Pid Var Expr BExpr RecVar}
    {p q : Pid} {e : Expr} {x : Var} {c₀ : Choreography Pid Var Expr BExpr RecVar}
    {N : Network Pid Var Expr BExpr RecVar}
    (hg : GoodProj D (.com p e q x c₀) N) :
    GoodProj D c₀ (fun r => if r = p ∨ r = q then eppNet D c₀ r else N r) := by
  refine ⟨programWF_of_com hg.1,
    fun X hX => hg.2.1 X (reachableProc_mono (C₁ := c₀) (C₂ := .com p e q x c₀)
      (fun _ h => .direct h) hX),
    hg.2.2.1, fun r => ?_⟩
  obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
  by_cases hrp : r = p
  · subst hrp
    cases hb with
    | send hb₀ =>
      refine ⟨_, hb₀, ?_⟩; simp [eppNet_eq_of_bproj hb₀, moreBranches_refl]
    | recv hne => exact False.elim (hne rfl)
    | comOther hp => exact False.elim (hp rfl)
  · by_cases hrq : r = q
    · subst hrq
      cases hb with
      | send => exact False.elim (hrp rfl)
      | recv _ hb₀ =>
        refine ⟨_, hb₀, ?_⟩; simp [eppNet_eq_of_bproj hb₀, moreBranches_refl]
      | comOther _ hq => exact False.elim (hq rfl)
    · cases hb with
      | send => exact False.elim (hrp rfl)
      | recv => exact False.elim (hrq rfl)
      | comOther _ _ hb₀ => exact ⟨b, hb₀, by simp [hrp, hrq, hle]⟩

private theorem goodProj_of_sel {D : DefSet Pid Var Expr BExpr RecVar}
    {p q : Pid} {l : Label} {c₀ : Choreography Pid Var Expr BExpr RecVar}
    {N : Network Pid Var Expr BExpr RecVar}
    (hg : GoodProj D (.sel p q l c₀) N) :
    GoodProj D c₀ (fun r => if r = p ∨ r = q then eppNet D c₀ r else N r) := by
  refine ⟨programWF_of_sel hg.1,
    fun X hX => hg.2.1 X (reachableProc_mono (C₁ := c₀) (C₂ := .sel p q l c₀)
      (fun _ h => .direct h) hX),
    hg.2.2.1, fun r => ?_⟩
  obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
  by_cases hrp : r = p
  · subst hrp
    cases hb with
    | pick hb₀ =>
      refine ⟨_, hb₀, ?_⟩; simp [eppNet_eq_of_bproj hb₀, moreBranches_refl]
    | left hne => exact False.elim (hne rfl)
    | right hne => exact False.elim (hne rfl)
    | selOther hp => exact False.elim (hp rfl)
  · by_cases hrq : r = q
    · subst hrq
      cases hb with
      | pick => exact False.elim (hrp rfl)
      | left _ hb₀ =>
        refine ⟨_, hb₀, ?_⟩; simp [eppNet_eq_of_bproj hb₀, moreBranches_refl]
      | right _ hb₀ =>
        refine ⟨_, hb₀, ?_⟩; simp [eppNet_eq_of_bproj hb₀, moreBranches_refl]
      | selOther _ hq => exact False.elim (hq rfl)
    · cases hb with
      | pick => exact False.elim (hrp rfl)
      | left => exact False.elim (hrq rfl)
      | right => exact False.elim (hrq rfl)
      | selOther _ _ hb₀ => exact ⟨b, hb₀, by simp [hrp, hrq, hle]⟩

private theorem goodProj_of_cond_left {D : DefSet Pid Var Expr BExpr RecVar}
    {p : Pid} {g : BExpr} {ca cb : Choreography Pid Var Expr BExpr RecVar}
    {N : Network Pid Var Expr BExpr RecVar}
    (hg : GoodProj D (.cond p g ca cb) N) :
    GoodProj D ca (fun r => if r = p then eppNet D ca r else N r) := by
  refine ⟨programWF_of_cond_left hg.1,
    fun X hX => hg.2.1 X (reachableProc_mono (C₁ := ca) (C₂ := .cond p g ca cb)
      (fun _ h => .direct (List.mem_append_left _ h)) hX),
    hg.2.2.1.1, fun r => ?_⟩
  obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
  by_cases hrp : r = p
  · subst hrp
    cases hb with
    | condGuard ha _ =>
      refine ⟨_, ha, ?_⟩; simp [eppNet_eq_of_bproj ha, moreBranches_refl]
    | condOther hne => exact False.elim (hne rfl)
  · cases hb with
    | condGuard => exact False.elim (hrp rfl)
    | condOther _ ha _ hm =>
      exact ⟨_, ha, by simp [hrp, moreBranches_trans (merge_moreBranches_left hm) hle]⟩

private theorem goodProj_of_cond_right {D : DefSet Pid Var Expr BExpr RecVar}
    {p : Pid} {g : BExpr} {ca cb : Choreography Pid Var Expr BExpr RecVar}
    {N : Network Pid Var Expr BExpr RecVar}
    (hg : GoodProj D (.cond p g ca cb) N) :
    GoodProj D cb (fun r => if r = p then eppNet D cb r else N r) := by
  refine ⟨programWF_of_cond_right hg.1,
    fun X hX => hg.2.1 X (reachableProc_mono (C₁ := cb) (C₂ := .cond p g ca cb)
      (fun _ h => .direct (List.mem_append_right _ h)) hX),
    hg.2.2.1.2, fun r => ?_⟩
  obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
  by_cases hrp : r = p
  · subst hrp
    cases hb with
    | condGuard _ hb' =>
      refine ⟨_, hb', ?_⟩; simp [eppNet_eq_of_bproj hb', moreBranches_refl]
    | condOther hne => exact False.elim (hne rfl)
  · cases hb with
    | condGuard => exact False.elim (hrp rfl)
    | condOther _ _ hb' hm =>
      exact ⟨_, hb', by simp [hrp, moreBranches_trans (merge_moreBranches_right hm) hle]⟩

private theorem goodProj_of_rtCall {D : DefSet Pid Var Expr BExpr RecVar}
    {X : RecVar} {qs : List Pid} {c₀ : Choreography Pid Var Expr BExpr RecVar}
    {N : Network Pid Var Expr BExpr RecVar}
    (hg : GoodProj D (.rtCall X qs c₀) N) :
    GoodProj D c₀ (fun r => if r ∈ qs then eppNet D c₀ r else N r) := by
  refine ⟨programWF_of_rtCall hg.1,
    fun Y hY => hg.2.1 Y (reachableProc_mono (C₁ := c₀) (C₂ := .rtCall X qs c₀)
      (fun _ h => .direct (List.mem_cons_of_mem _ h)) hY),
    hg.2.2.1.1, fun r => ?_⟩
  by_cases hr : r ∈ qs
  · obtain ⟨b, _, hb, _, _⟩ := hg.2.2.1.2 r hr
    refine ⟨b, hb, ?_⟩; simp [hr, eppNet_eq_of_bproj hb, moreBranches_refl]
  · obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
    cases hb with
    | rtCallIn h => exact False.elim (hr h)
    | rtCallOut _ hb₀ => exact ⟨b, hb₀, by simp [hr, hle]⟩

/-- EPP Completeness (1-step): every transition of a well-formed projected choreography is
matched in 1 step by the SP network with the exact same label and state, preserving
`GoodProj`. -/
theorem epp_complete {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {N : Network Pid Var Expr BExpr RecVar}
    {s s' : State Pid Var Val} {t : TransitionLabel Pid Val}
    (hg : GoodProj D c N)
    (htr : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
    ∃ N', SPTr eval beval ⟨eppD D, N, s⟩ t ⟨eppD D, N', s'⟩ ∧ GoodProj D c' N' := by
  induction c generalizing c' N s s' with
  | com p e q x c₀ ih =>
    have hpq : p ≠ q := hg.1.1.1
    cases htr with
    | com =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      obtain ⟨bq, hbq, hleq⟩ := hg.2.2.2 q
      cases hbp with
      | send hbp₀ =>
        obtain ⟨bp', hNp, hlep'⟩ := moreBranches_send_inv hlep
        cases hbq with
        | send => exact False.elim (hpq rfl)
        | recv _ hbq₀ =>
          obtain ⟨bq', hNq, hleq'⟩ := moreBranches_recv_inv hleq
          refine ⟨Function.update (Function.update N p bp') q bq',
            SPTr.com hNp hNq,
            ccTr_programWF hg.1 (CCTr.com (eval := eval) (beval := beval) D p e q x c₀ s),
            fun X hX => hg.2.1 X
              (ccTr_reachableProc (CCTr.com (eval := eval) (beval := beval) D p e q x c₀ s) hX),
            hg.2.2.1, fun r => ?_⟩
          by_cases hrq : r = q
          · subst hrq; simp only [Function.update_self]; exact ⟨_, hbq₀, hleq'⟩
          · by_cases hrp : r = p
            · subst hrp
              simp only [Function.update_of_ne hrq, Function.update_self]
              exact ⟨_, hbp₀, hlep'⟩
            · simp only [Function.update_of_ne hrq, Function.update_of_ne hrp]
              obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
              cases hbr with
              | send => exact False.elim (hrp rfl)
              | recv => exact False.elim (hrq rfl)
              | comOther _ _ hbr₀ => exact ⟨br, hbr₀, hler⟩
        | comOther _ hq => exact False.elim (hq rfl)
      | recv hne => exact False.elim (hne rfl)
      | comOther hp => exact False.elim (hp rfl)
    | delayCom hp hq htr₀ =>
      let N₁ : Network Pid Var Expr BExpr RecVar :=
        fun r => if r = p ∨ r = q then eppNet D c₀ r else N r
      obtain ⟨N₁', hsp₁, hg₁'⟩ := ih (goodProj_of_com hg) htr₀
      have hagree : ∀ r, inLabel r t → N r = N₁ r := by
        intro r hr
        have hrp : r ≠ p := fun h => hp (h ▸ hr)
        have hrq : r ≠ q := fun h => hq (h ▸ hr)
        simp [N₁, hrp, hrq]
      have hsp := spTr_local_net hsp₁ hagree
      refine ⟨fun r => if inLabel r t then N₁' r else N r, hsp,
        ccTr_programWF hg.1 (.delayCom hp hq htr₀),
        fun X hX => hg.2.1 X (ccTr_reachableProc (.delayCom hp hq htr₀) hX),
        hg₁'.2.2.1, fun r => ?_⟩
      by_cases hrt : inLabel r t
      · have hrp : r ≠ p := fun h => hp (h ▸ hrt)
        have hrq : r ≠ q := fun h => hq (h ▸ hrt)
        obtain ⟨b', hb', hle'⟩ := hg₁'.2.2.2 r
        exact ⟨b', .comOther (Ne.symm hrp) (Ne.symm hrq) hb', by simp [hrt, hle']⟩
      · simp only [hrt, ↓reduceIte]
        obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
        obtain ⟨b', hb', hle'⟩ := bproj_mono_of_ccTr hg.1 (.delayCom hp hq htr₀) hrt hb
        exact ⟨b', hb', moreBranches_trans hle' hle⟩
  | sel p q l c₀ ih =>
    have hpq : p ≠ q := hg.1.1.1
    cases htr with
    | sel =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      obtain ⟨bq, hbq, hleq⟩ := hg.2.2.2 q
      cases hbp with
      | pick hbp₀ =>
        obtain ⟨bp', hNp, hlep'⟩ := moreBranches_sel_inv hlep
        cases l with
        | left =>
          cases hbq with
          | pick => exact False.elim (hpq rfl)
          | left _ hbq₀ =>
            obtain ⟨bL', mR, hNq, hleq'⟩ := moreBranches_branch_left_inv hleq
            refine ⟨Function.update (Function.update N p bp') q bL',
              SPTr.selLeft hNp hNq,
              ccTr_programWF hg.1 (CCTr.sel (eval := eval) (beval := beval) D p q .left c₀ s),
              fun X hX => hg.2.1 X
                (ccTr_reachableProc (CCTr.sel (eval := eval) (beval := beval) D p q .left c₀ s) hX),
              hg.2.2.1, fun r => ?_⟩
            by_cases hrq : r = q
            · subst hrq; simp only [Function.update_self]; exact ⟨_, hbq₀, hleq'⟩
            · by_cases hrp : r = p
              · subst hrp
                simp only [Function.update_of_ne hrq, Function.update_self]
                exact ⟨_, hbp₀, hlep'⟩
              · simp only [Function.update_of_ne hrq, Function.update_of_ne hrp]
                obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
                cases hbr with
                | pick => exact False.elim (hrp rfl)
                | left => exact False.elim (hrq rfl)
                | selOther _ _ hbr₀ => exact ⟨br, hbr₀, hler⟩
          | selOther _ hq => exact False.elim (hq rfl)
        | right =>
          cases hbq with
          | pick => exact False.elim (hpq rfl)
          | right _ hbq₀ =>
            obtain ⟨mL, bR', hNq, hleq'⟩ := moreBranches_branch_right_inv hleq
            refine ⟨Function.update (Function.update N p bp') q bR',
              SPTr.selRight hNp hNq,
              ccTr_programWF hg.1 (CCTr.sel (eval := eval) (beval := beval) D p q .right c₀ s),
              fun X hX => hg.2.1 X (ccTr_reachableProc
                (CCTr.sel (eval := eval) (beval := beval) D p q .right c₀ s) hX),
              hg.2.2.1, fun r => ?_⟩
            by_cases hrq : r = q
            · subst hrq; simp only [Function.update_self]; exact ⟨_, hbq₀, hleq'⟩
            · by_cases hrp : r = p
              · subst hrp
                simp only [Function.update_of_ne hrq, Function.update_self]
                exact ⟨_, hbp₀, hlep'⟩
              · simp only [Function.update_of_ne hrq, Function.update_of_ne hrp]
                obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
                cases hbr with
                | pick => exact False.elim (hrp rfl)
                | right => exact False.elim (hrq rfl)
                | selOther _ _ hbr₀ => exact ⟨br, hbr₀, hler⟩
          | selOther _ hq => exact False.elim (hq rfl)
      | left hne => exact False.elim (hne rfl)
      | right hne => exact False.elim (hne rfl)
      | selOther hp => exact False.elim (hp rfl)
    | delaySel hp hq htr₀ =>
      let N₁ : Network Pid Var Expr BExpr RecVar :=
        fun r => if r = p ∨ r = q then eppNet D c₀ r else N r
      obtain ⟨N₁', hsp₁, hg₁'⟩ := ih (goodProj_of_sel hg) htr₀
      have hagree : ∀ r, inLabel r t → N r = N₁ r := by
        intro r hr
        have hrp : r ≠ p := fun h => hp (h ▸ hr)
        have hrq : r ≠ q := fun h => hq (h ▸ hr)
        simp [N₁, hrp, hrq]
      have hsp := spTr_local_net hsp₁ hagree
      refine ⟨fun r => if inLabel r t then N₁' r else N r, hsp,
        ccTr_programWF hg.1 (.delaySel hp hq htr₀),
        fun X hX => hg.2.1 X (ccTr_reachableProc (.delaySel hp hq htr₀) hX),
        hg₁'.2.2.1, fun r => ?_⟩
      by_cases hrt : inLabel r t
      · have hrp : r ≠ p := fun h => hp (h ▸ hrt)
        have hrq : r ≠ q := fun h => hq (h ▸ hrt)
        obtain ⟨b', hb', hle'⟩ := hg₁'.2.2.2 r
        exact ⟨b', .selOther (Ne.symm hrp) (Ne.symm hrq) hb', by simp [hrt, hle']⟩
      · simp only [hrt, ↓reduceIte]
        obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
        obtain ⟨b', hb', hle'⟩ := bproj_mono_of_ccTr hg.1 (.delaySel hp hq htr₀) hrt hb
        exact ⟨b', hb', moreBranches_trans hle' hle⟩
  | cond p g ca cb iha ihb =>
    cases htr with
    | condThen _ _ _ _ _ _ hb =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      cases hbp with
      | condGuard hpa _ =>
        obtain ⟨bt', be', hNp, hlt, _⟩ := moreBranches_cond_inv hlep
        refine ⟨Function.update N p bt', SPTr.condThen hNp hb,
          ccTr_programWF hg.1 (CCTr.condThen (eval := eval) (beval := beval) D p g ca cb s hb),
          fun X hX => hg.2.1 X (ccTr_reachableProc
            (CCTr.condThen (eval := eval) (beval := beval) D p g ca cb s hb) hX),
          hg.2.2.1.1, fun r => ?_⟩
        by_cases hrp : r = p
        · subst hrp; simp only [Function.update_self]; exact ⟨_, hpa, hlt⟩
        · simp only [Function.update_of_ne hrp]
          obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
          cases hbr with
          | condGuard => exact False.elim (hrp rfl)
          | condOther _ ha _ hm =>
            exact ⟨_, ha, moreBranches_trans (merge_moreBranches_left hm) hler⟩
      | condOther hne => exact False.elim (hne rfl)
    | condElse _ _ _ _ _ _ hb =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      cases hbp with
      | condGuard _ hpb =>
        obtain ⟨bt', be', hNp, _, hle⟩ := moreBranches_cond_inv hlep
        refine ⟨Function.update N p be', SPTr.condElse hNp hb,
          ccTr_programWF hg.1 (CCTr.condElse (eval := eval) (beval := beval) D p g ca cb s hb),
          fun X hX => hg.2.1 X (ccTr_reachableProc
            (CCTr.condElse (eval := eval) (beval := beval) D p g ca cb s hb) hX),
          hg.2.2.1.2, fun r => ?_⟩
        by_cases hrp : r = p
        · subst hrp; simp only [Function.update_self]; exact ⟨_, hpb, hle⟩
        · simp only [Function.update_of_ne hrp]
          obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
          cases hbr with
          | condGuard => exact False.elim (hrp rfl)
          | condOther _ _ hb' hm =>
            exact ⟨_, hb', moreBranches_trans (merge_moreBranches_right hm) hler⟩
      | condOther hne => exact False.elim (hne rfl)
    | delayCond hp ha hb =>
      let Na : Network Pid Var Expr BExpr RecVar := fun r => if r = p then eppNet D ca r else N r
      let Nb : Network Pid Var Expr BExpr RecVar := fun r => if r = p then eppNet D cb r else N r
      obtain ⟨Na', hspa, hga'⟩ := iha (goodProj_of_cond_left hg) ha
      obtain ⟨Nb', hspb, hgb'⟩ := ihb (goodProj_of_cond_right hg) hb
      have hagreeA : ∀ r, inLabel r t → N r = Na r := fun r hr => by
        have hrp : r ≠ p := fun h => hp (h ▸ hr)
        simp [Na, hrp]
      have hagreeB : ∀ r, inLabel r t → N r = Nb r := fun r hr => by
        have hrp : r ≠ p := fun h => hp (h ▸ hr)
        simp [Nb, hrp]
      have hspA := spTr_local_net hspa hagreeA
      have hspB := spTr_local_net hspb hagreeB
      obtain ⟨hNetEq, _⟩ := spTr_det hspA hspB
      refine ⟨fun r => if inLabel r t then Na' r else N r, hspA,
        ccTr_programWF hg.1 (.delayCond hp ha hb),
        fun X hX => hg.2.1 X (ccTr_reachableProc (.delayCond hp ha hb) hX),
        ⟨hga'.2.2.1, hgb'.2.2.1⟩, fun r => ?_⟩
      by_cases hrt : inLabel r t
      · have hrp : r ≠ p := fun h => hp (h ▸ hrt)
        obtain ⟨ba', hba', hlea'⟩ := hga'.2.2.2 r
        obtain ⟨bb', hbb', hleb'⟩ := hgb'.2.2.2 r
        have hN_eq : Nb' r = Na' r := by
          have := congrFun hNetEq r
          simp only [hrt, ↓reduceIte] at this
          exact this.symm
        rw [hN_eq] at hleb'
        obtain ⟨bm, hmm, hlem⟩ := merge_exists_of_moreBranches hlea' hleb'
        exact ⟨bm, .condOther (Ne.symm hrp) hba' hbb' hmm, by simp [hrt, hlem]⟩
      · simp only [hrt, ↓reduceIte]
        obtain ⟨b, hb₀, hle⟩ := hg.2.2.2 r
        obtain ⟨b', hb', hle'⟩ := bproj_mono_of_ccTr hg.1 (.delayCond hp ha hb) hrt hb₀
        exact ⟨b', hb', moreBranches_trans hle' hle⟩
  | call X =>
    have hX := hg.1.2.2 X (.direct (List.mem_singleton_self X))
    have hXproj := hg.2.1 X (.direct (List.mem_singleton_self X))
    cases htr with
    | callLast _ _ p _ hp he =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      cases hbp with
      | callIn _ =>
        have hNp := moreBranches_call_inv hlep
        refine ⟨Function.update N p (eppD D X p), SPTr.call hNp,
          ccTr_programWF hg.1 (CCTr.callLast (eval := eval) (beval := beval) D X p s hp he),
          fun Y hY => hg.2.1 Y (ccTr_reachableProc
            (CCTr.callLast (eval := eval) (beval := beval) D X p s hp he) hY),
          rtCallProjInv_of_noRTCall hX.2.2.2.1, fun r => ?_⟩
        by_cases hrp : r = p
        · subst hrp
          obtain ⟨b₀, hb₀⟩ := hXproj r
          simp only [Function.update_self, eppD_eq_of_bproj hb₀]
          exact ⟨b₀, hb₀, moreBranches_refl b₀⟩
        · simp only [Function.update_of_ne hrp]
          have hrnot : r ∉ (D X).1 := fun hr => by
            have hmem : r ∈ (D X).1.erase p := (List.mem_erase_of_ne hrp).2 hr
            rw [he] at hmem; cases hmem
          obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
          cases hbr with
          | callIn hr => exact False.elim (hrnot hr)
          | callOut _ =>
            have hnot : r ∉ (D X).2.usedProcs D := fun h => hrnot (hX.2.2.2.2 r h)
            exact ⟨.nil, bproj_nil_of_not_mem_usedProcs hnot, hler⟩
      | callOut hnr => exact False.elim (hnr hp)
    | callStep _ _ p _ hp hne =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      cases hbp with
      | callIn _ =>
        have hNp := moreBranches_call_inv hlep
        refine ⟨Function.update N p (eppD D X p), SPTr.call hNp,
          ccTr_programWF hg.1 (CCTr.callStep (eval := eval) (beval := beval) D X p s hp hne),
          fun Y hY => hg.2.1 Y (ccTr_reachableProc
            (CCTr.callStep (eval := eval) (beval := beval) D X p s hp hne) hY),
          ⟨rtCallProjInv_of_noRTCall hX.2.2.2.1, fun q _ => by
            obtain ⟨b₀, hb₀⟩ := hXproj q
            exact ⟨b₀, b₀, hb₀, hb₀, moreBranches_refl b₀⟩⟩,
          fun r => ?_⟩
        by_cases hrp : r = p
        · subst hrp
          obtain ⟨b₀, hb₀⟩ := hXproj r
          have hrnot : r ∉ (D X).1.erase r := hX.2.2.1.not_mem_erase
          simp only [Function.update_self, eppD_eq_of_bproj hb₀]
          exact ⟨b₀, .rtCallOut hrnot hb₀, moreBranches_refl b₀⟩
        · simp only [Function.update_of_ne hrp]
          obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
          cases hbr with
          | callIn hr =>
            have hmem : r ∈ (D X).1.erase p := (List.mem_erase_of_ne hrp).2 hr
            exact ⟨.call X, .rtCallIn hmem, hler⟩
          | callOut hnr =>
            have hnotq : r ∉ (D X).1.erase p := fun h => hnr (List.mem_of_mem_erase h)
            have hnot : r ∉ (D X).2.usedProcs D := fun h => hnr (hX.2.2.2.2 r h)
            exact ⟨.nil, .rtCallOut hnotq (bproj_nil_of_not_mem_usedProcs hnot), hler⟩
      | callOut hnr => exact False.elim (hnr hp)
  | rtCall X qs c₀ ih =>
    cases htr with
    | rtCallLast _ _ _ _ p _ hp he =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      cases hbp with
      | rtCallIn _ =>
        have hNp := moreBranches_call_inv hlep
        obtain ⟨b, b₀, hb, hb₀, hle⟩ := hg.2.2.1.2 p hp
        refine ⟨Function.update N p (eppD D X p), SPTr.call hNp,
          ccTr_programWF hg.1
            (CCTr.rtCallLast (eval := eval) (beval := beval) D X qs c₀ p s hp he),
          fun Y hY => hg.2.1 Y (ccTr_reachableProc
            (CCTr.rtCallLast (eval := eval) (beval := beval) D X qs c₀ p s hp he) hY),
          hg.2.2.1.1, fun r => ?_⟩
        by_cases hrp : r = p
        · subst hrp
          simp only [Function.update_self, eppD_eq_of_bproj hb₀]
          exact ⟨b, hb, hle⟩
        · simp only [Function.update_of_ne hrp]
          have hrnot : r ∉ qs := fun hr => by
            have hmem : r ∈ qs.erase p := (List.mem_erase_of_ne hrp).2 hr
            rw [he] at hmem; cases hmem
          obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
          cases hbr with
          | rtCallIn hr => exact False.elim (hrnot hr)
          | rtCallOut _ hbr₀ => exact ⟨br, hbr₀, hler⟩
      | rtCallOut hnr => exact False.elim (hnr hp)
    | rtCallStep _ _ _ _ p _ hp hne =>
      obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
      cases hbp with
      | rtCallIn _ =>
        have hNp := moreBranches_call_inv hlep
        obtain ⟨b, b₀, hb, hb₀, hle⟩ := hg.2.2.1.2 p hp
        refine ⟨Function.update N p (eppD D X p), SPTr.call hNp,
          ccTr_programWF hg.1
            (CCTr.rtCallStep (eval := eval) (beval := beval) D X qs c₀ p s hp hne),
          fun Y hY => hg.2.1 Y (ccTr_reachableProc
            (CCTr.rtCallStep (eval := eval) (beval := beval) D X qs c₀ p s hp hne) hY),
          ⟨hg.2.2.1.1, fun q hq => hg.2.2.1.2 q (List.mem_of_mem_erase hq)⟩,
          fun r => ?_⟩
        by_cases hrp : r = p
        · subst hrp
          have hnot : r ∉ qs.erase r := hg.1.1.2.1.not_mem_erase
          simp only [Function.update_self, eppD_eq_of_bproj hb₀]
          exact ⟨b, .rtCallOut hnot hb, hle⟩
        · simp only [Function.update_of_ne hrp]
          obtain ⟨br, hbr, hler⟩ := hg.2.2.2 r
          cases hbr with
          | rtCallIn hr =>
            exact ⟨.call X, .rtCallIn ((List.mem_erase_of_ne hrp).2 hr), hler⟩
          | rtCallOut hnr hbr₀ =>
            exact ⟨br, .rtCallOut (fun h => hnr (List.mem_of_mem_erase h)) hbr₀, hler⟩
      | rtCallOut hnr => exact False.elim (hnr hp)
    | delayRTCall hqs htr₀ =>
      let N₁ : Network Pid Var Expr BExpr RecVar :=
        fun r => if r ∈ qs then eppNet D c₀ r else N r
      obtain ⟨N₁', hsp₁, hg₁'⟩ := ih (goodProj_of_rtCall hg) htr₀
      have hagree : ∀ r, inLabel r t → N r = N₁ r := fun r hr => by
        have hnot : r ∉ qs := fun hq => hqs r hq hr
        simp [N₁, hnot]
      have hsp := spTr_local_net hsp₁ hagree
      refine ⟨fun r => if inLabel r t then N₁' r else N r, hsp,
        ccTr_programWF hg.1 (.delayRTCall hqs htr₀),
        fun Y hY => hg.2.1 Y (ccTr_reachableProc (.delayRTCall hqs htr₀) hY),
        ⟨hg₁'.2.2.1, fun q hq => by
          obtain ⟨b, b₀, hb, hb₀, hle⟩ := hg.2.2.1.2 q hq
          obtain ⟨b', hb', hle'⟩ := bproj_mono_of_ccTr (programWF_of_rtCall hg.1) htr₀
            (hqs q hq) hb
          exact ⟨b', b₀, hb', hb₀, moreBranches_trans hle' hle⟩⟩,
        fun r => ?_⟩
      by_cases hrt : inLabel r t
      · have hnot : r ∉ qs := fun hq => hqs r hq hrt
        obtain ⟨b', hb', hle'⟩ := hg₁'.2.2.2 r
        exact ⟨b', .rtCallOut hnot hb', by simp [hrt, hle']⟩
      · simp only [hrt, ↓reduceIte]
        obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
        obtain ⟨b', hb', hle'⟩ := bproj_mono_of_ccTr hg.1 (.delayRTCall hqs htr₀) hrt hb
        exact ⟨b', hb', moreBranches_trans hle' hle⟩
  | nil => cases htr

/-- EPP Completeness (multi-step): every multistep CC execution is matched by the projected
SP network with the exact same trace and state. -/
theorem epp_complete_many {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {N : Network Pid Var Expr BExpr RecVar}
    {s s' : State Pid Var Val} {tl : List (TransitionLabel Pid Val)}
    (hg : GoodProj D c N)
    (hmtr : CCMTr eval beval ⟨D, c, s⟩ tl ⟨D, c', s'⟩) :
    ∃ N', SPMTr eval beval ⟨eppD D, N, s⟩ tl ⟨eppD D, N', s'⟩ ∧ GoodProj D c' N' := by
  generalize hcfg₁ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at hmtr
  generalize hcfg₂ : (⟨D, c', s'⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at hmtr
  induction hmtr generalizing c N s with
  | refl => cases hcfg₁; cases hcfg₂; exact ⟨N, .refl, hg⟩
  | @stepL cfgA t cfgM tl' cfgB hstep _ ih =>
    cases hcfg₁; cases hcfg₂
    obtain ⟨DM, cM, sM⟩ := cfgM
    have hDM : DM = D := ccTr_defs_eq hstep
    subst hDM
    obtain ⟨NM, hsp, hgM⟩ := epp_complete hg hstep
    obtain ⟨N', hsp', hg'⟩ := ih hgM rfl rfl
    exact ⟨N', .stepL hsp hsp', hg'⟩

/-- EPP Soundness (1-step): every SP transition of a projected network is matched in 1 step
by the source CC choreography with the exact same label and state, preserving `GoodProj`. -/
theorem epp_sound {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {N N' : Network Pid Var Expr BExpr RecVar}
    {s s' : State Pid Var Val} {t : TransitionLabel Pid Val}
    (hg : GoodProj D c N)
    (hsp : SPTr eval beval ⟨eppD D, N, s⟩ t ⟨eppD D, N', s'⟩) :
    ∃ c', CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩ ∧ GoodProj D c' N' := by
  suffices hstep : ∃ c', CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩ by
    obtain ⟨c', hcc⟩ := hstep
    obtain ⟨N'', hsp'', hg'⟩ := epp_complete hg hcc
    obtain ⟨hNeq, _⟩ := spTr_det hsp'' hsp
    subst hNeq
    exact ⟨c', hcc, hg'⟩
  induction c generalizing N N' with
  | com p e q x c₀ ih =>
    obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
    obtain ⟨bq, hbq, hleq⟩ := hg.2.2.2 q
    have hpq : p ≠ q := hg.1.1.1
    cases hbp with
    | send hbp₀ =>
      obtain ⟨bp', hNp, _⟩ := moreBranches_send_inv hlep
      cases hbq with
      | send => exact False.elim (hpq rfl)
      | recv _ hbq₀ =>
        obtain ⟨bq', hNq, _⟩ := moreBranches_recv_inv hleq
        by_cases hpt : inLabel p t
        · cases hsp with
          | @com _ _ _ p' q' e' x' b₁' b₂' hp' hq' =>
            rcases hpt with rfl | rfl
            · rw [hNp] at hp'; cases hp'
              rw [hNq] at hq'; cases hq'
              exact ⟨c₀, .com D p e q x c₀ s⟩
            · rw [hNp] at hq'; cases hq'
          | @selLeft _ _ _ p' q' _ _ _ hp' hq' =>
            rcases hpt with rfl | rfl
            · rw [hNp] at hp'; cases hp'
            · rw [hNp] at hq'; cases hq'
          | @selRight _ _ _ p' q' _ _ _ hp' hq' =>
            rcases hpt with rfl | rfl
            · rw [hNp] at hp'; cases hp'
            · rw [hNp] at hq'; cases hq'
          | condThen hp' => cases hpt; rw [hNp] at hp'; cases hp'
          | condElse hp' => cases hpt; rw [hNp] at hp'; cases hp'
          | call hp' => cases hpt; rw [hNp] at hp'; cases hp'
        · by_cases hqt : inLabel q t
          · cases hsp with
            | @com _ _ _ p' q' e' x' b₁' b₂' hp' hq' =>
              rcases hqt with rfl | rfl
              · rw [hNq] at hp'; cases hp'
              · rw [hNq] at hq'; cases hq'
                exact False.elim (hpt (Or.inl rfl))
            | @selLeft _ _ _ p' q' _ _ _ hp' hq' =>
              rcases hqt with rfl | rfl
              · rw [hNq] at hp'; cases hp'
              · rw [hNq] at hq'; cases hq'
            | @selRight _ _ _ p' q' _ _ _ hp' hq' =>
              rcases hqt with rfl | rfl
              · rw [hNq] at hp'; cases hp'
              · rw [hNq] at hq'; cases hq'
            | condThen hp' => cases hqt; rw [hNq] at hp'; cases hp'
            | condElse hp' => cases hqt; rw [hNq] at hp'; cases hp'
            | call hp' => cases hqt; rw [hNq] at hp'; cases hp'
          · let N₁ : Network Pid Var Expr BExpr RecVar :=
              fun r => if r = p ∨ r = q then eppNet D c₀ r else N r
            have hagree : ∀ r, inLabel r t → N₁ r = N r := fun r hr => by
              have hrp : r ≠ p := fun h => hpt (h ▸ hr)
              have hrq : r ≠ q := fun h => hqt (h ▸ hr)
              simp [N₁, hrp, hrq]
            obtain ⟨c₀', hcc₀⟩ := ih (goodProj_of_com hg) (spTr_local_net hsp hagree)
            exact ⟨.com p e q x c₀', .delayCom hpt hqt hcc₀⟩
      | comOther _ hq => exact False.elim (hq rfl)
    | recv hne => exact False.elim (hne rfl)
    | comOther hp => exact False.elim (hp rfl)
  | sel p q l c₀ ih =>
    obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
    obtain ⟨bq, hbq, hleq⟩ := hg.2.2.2 q
    have hpq : p ≠ q := hg.1.1.1
    cases hbp with
    | pick hbp₀ =>
      obtain ⟨bp', hNp, _⟩ := moreBranches_sel_inv hlep
      have hNq_branch : ∃ mL mR, N q = .branch p mL mR := by
        cases l with
        | left =>
          cases hbq with
          | pick => exact False.elim (hpq rfl)
          | left _ _ =>
            obtain ⟨bL', mR, hNq, _⟩ := moreBranches_branch_left_inv hleq
            exact ⟨some bL', mR, hNq⟩
          | selOther _ hq => exact False.elim (hq rfl)
        | right =>
          cases hbq with
          | pick => exact False.elim (hpq rfl)
          | right _ _ =>
            obtain ⟨mL, bR', hNq, _⟩ := moreBranches_branch_right_inv hleq
            exact ⟨mL, some bR', hNq⟩
          | selOther _ hq => exact False.elim (hq rfl)
      obtain ⟨mL, mR, hNq⟩ := hNq_branch
      by_cases hpt : inLabel p t
      · cases hsp with
        | @com _ _ _ p' q' _ _ _ _ hp' hq' =>
          rcases hpt with rfl | rfl
          · rw [hNp] at hp'; cases hp'
          · rw [hNp] at hq'; cases hq'
        | @selLeft _ _ _ p' q' _ _ _ hp' hq' =>
          rcases hpt with rfl | rfl
          · rw [hNp] at hp'; cases hp'; exact ⟨c₀, .sel D p q .left c₀ s⟩
          · rw [hNp] at hq'; cases hq'
        | @selRight _ _ _ p' q' _ _ _ hp' hq' =>
          rcases hpt with rfl | rfl
          · rw [hNp] at hp'; cases hp'; exact ⟨c₀, .sel D p q .right c₀ s⟩
          · rw [hNp] at hq'; cases hq'
        | condThen hp' => cases hpt; rw [hNp] at hp'; cases hp'
        | condElse hp' => cases hpt; rw [hNp] at hp'; cases hp'
        | call hp' => cases hpt; rw [hNp] at hp'; cases hp'
      · by_cases hqt : inLabel q t
        · cases hsp with
          | @com _ _ _ p' q' _ _ _ _ hp' hq' =>
            rcases hqt with rfl | rfl
            · rw [hNq] at hp'; cases hp'
            · rw [hNq] at hq'; cases hq'
          | @selLeft _ _ _ p' q' _ _ _ hp' hq' =>
            rcases hqt with rfl | rfl
            · rw [hNq] at hp'; cases hp'
            · rw [hNq] at hq'; cases hq'; exact False.elim (hpt (Or.inl rfl))
          | @selRight _ _ _ p' q' _ _ _ hp' hq' =>
            rcases hqt with rfl | rfl
            · rw [hNq] at hp'; cases hp'
            · rw [hNq] at hq'; cases hq'; exact False.elim (hpt (Or.inl rfl))
          | condThen hp' => cases hqt; rw [hNq] at hp'; cases hp'
          | condElse hp' => cases hqt; rw [hNq] at hp'; cases hp'
          | call hp' => cases hqt; rw [hNq] at hp'; cases hp'
        · let N₁ : Network Pid Var Expr BExpr RecVar :=
            fun r => if r = p ∨ r = q then eppNet D c₀ r else N r
          have hagree : ∀ r, inLabel r t → N₁ r = N r := fun r hr => by
            have hrp : r ≠ p := fun h => hpt (h ▸ hr)
            have hrq : r ≠ q := fun h => hqt (h ▸ hr)
            simp [N₁, hrp, hrq]
          obtain ⟨c₀', hcc₀⟩ := ih (goodProj_of_sel hg) (spTr_local_net hsp hagree)
          exact ⟨.sel p q l c₀', .delaySel hpt hqt hcc₀⟩
    | left hne => exact False.elim (hne rfl)
    | right hne => exact False.elim (hne rfl)
    | selOther hp => exact False.elim (hp rfl)
  | cond p g ca cb iha ihb =>
    obtain ⟨bp, hbp, hlep⟩ := hg.2.2.2 p
    cases hbp with
    | condGuard _ _ =>
      obtain ⟨bt', be', hNp, _, _⟩ := moreBranches_cond_inv hlep
      by_cases hpt : inLabel p t
      · cases hsp with
        | @com _ _ _ p' q' _ _ _ _ hp' hq' =>
          rcases hpt with rfl | rfl
          · rw [hNp] at hp'; cases hp'
          · rw [hNp] at hq'; cases hq'
        | @selLeft _ _ _ p' q' _ _ _ hp' hq' =>
          rcases hpt with rfl | rfl
          · rw [hNp] at hp'; cases hp'
          · rw [hNp] at hq'; cases hq'
        | @selRight _ _ _ p' q' _ _ _ hp' hq' =>
          rcases hpt with rfl | rfl
          · rw [hNp] at hp'; cases hp'
          · rw [hNp] at hq'; cases hq'
        | condThen hp' hb =>
          cases hpt; rw [hNp] at hp'; cases hp'; exact ⟨ca, .condThen D p g ca cb s hb⟩
        | condElse hp' hb =>
          cases hpt; rw [hNp] at hp'; cases hp'; exact ⟨cb, .condElse D p g ca cb s hb⟩
        | call hp' => cases hpt; rw [hNp] at hp'; cases hp'
      · let Na : Network Pid Var Expr BExpr RecVar :=
          fun r => if r = p then eppNet D ca r else N r
        let Nb : Network Pid Var Expr BExpr RecVar :=
          fun r => if r = p then eppNet D cb r else N r
        have hagreeA : ∀ r, inLabel r t → Na r = N r := fun r hr => by
          have hrp : r ≠ p := fun h => hpt (h ▸ hr)
          simp [Na, hrp]
        have hagreeB : ∀ r, inLabel r t → Nb r = N r := fun r hr => by
          have hrp : r ≠ p := fun h => hpt (h ▸ hr)
          simp [Nb, hrp]
        obtain ⟨ca', hcca⟩ := iha (goodProj_of_cond_left hg) (spTr_local_net hsp hagreeA)
        obtain ⟨cb', hccb⟩ := ihb (goodProj_of_cond_right hg) (spTr_local_net hsp hagreeB)
        exact ⟨.cond p g ca' cb', .delayCond hpt hcca hccb⟩
    | condOther hne => exact False.elim (hne rfl)
  | call X =>
    have hN_shape : ∀ r, (r ∈ (D X).1 ∧ N r = .call X) ∨ (r ∉ (D X).1 ∧ N r = .nil) := by
      intro r
      obtain ⟨b, hb, hle⟩ := hg.2.2.2 r
      cases hb with
      | callIn hr => exact Or.inl ⟨hr, moreBranches_call_inv hle⟩
      | callOut hnr => exact Or.inr ⟨hnr, eq_nil_of_moreBranches_nil hle⟩
    cases hsp with
    | @com _ _ _ p' _ _ _ _ _ hp' _ =>
      rcases hN_shape p' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hp' <;> cases hp'
    | @selLeft _ _ _ p' _ _ _ _ hp' _ =>
      rcases hN_shape p' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hp' <;> cases hp'
    | @selRight _ _ _ p' _ _ _ _ hp' _ =>
      rcases hN_shape p' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hp' <;> cases hp'
    | @condThen _ _ _ p' _ _ _ hp' _ =>
      rcases hN_shape p' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hp' <;> cases hp'
    | @condElse _ _ _ p' _ _ _ hp' _ =>
      rcases hN_shape p' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hp' <;> cases hp'
    | @call _ _ _ p' Y hp' =>
      rcases hN_shape p' with ⟨hp, h⟩ | ⟨_, h⟩
      · rw [h] at hp'; cases hp'
        by_cases he : (D X).1.erase p' = []
        · exact ⟨(D X).2, .callLast D X p' s hp he⟩
        · exact ⟨.rtCall X ((D X).1.erase p') (D X).2, .callStep D X p' s hp he⟩
      · rw [h] at hp'; cases hp'
  | rtCall X qs c₀ ih =>
    by_cases hex : ∃ q ∈ qs, inLabel q t
    · obtain ⟨q, hq, hqt⟩ := hex
      obtain ⟨bq, hbq, hleq⟩ := hg.2.2.2 q
      cases hbq with
      | rtCallIn _ =>
        have hNq := moreBranches_call_inv hleq
        cases hsp with
        | @com _ _ _ p' q' _ _ _ _ hp' hq' =>
          rcases hqt with rfl | rfl
          · rw [hNq] at hp'; cases hp'
          · rw [hNq] at hq'; cases hq'
        | @selLeft _ _ _ p' q' _ _ _ hp' hq' =>
          rcases hqt with rfl | rfl
          · rw [hNq] at hp'; cases hp'
          · rw [hNq] at hq'; cases hq'
        | @selRight _ _ _ p' q' _ _ _ hp' hq' =>
          rcases hqt with rfl | rfl
          · rw [hNq] at hp'; cases hp'
          · rw [hNq] at hq'; cases hq'
        | condThen hp' => cases hqt; rw [hNq] at hp'; cases hp'
        | condElse hp' => cases hqt; rw [hNq] at hp'; cases hp'
        | call hp' =>
          cases hqt; rw [hNq] at hp'; cases hp'
          by_cases he : qs.erase q = []
          · exact ⟨c₀, .rtCallLast D X qs c₀ q s hq he⟩
          · exact ⟨.rtCall X (qs.erase q) c₀, .rtCallStep D X qs c₀ q s hq he⟩
      | rtCallOut hnr => exact False.elim (hnr hq)
    · have hqs : ∀ q ∈ qs, ¬ inLabel q t := fun q hq hqt => hex ⟨q, hq, hqt⟩
      let N₁ : Network Pid Var Expr BExpr RecVar :=
        fun r => if r ∈ qs then eppNet D c₀ r else N r
      have hagree : ∀ r, inLabel r t → N₁ r = N r := fun r hr => by
        have hnot : r ∉ qs := fun hq => hqs r hq hr
        simp [N₁, hnot]
      obtain ⟨c₀', hcc₀⟩ := ih (goodProj_of_rtCall hg) (spTr_local_net hsp hagree)
      exact ⟨.rtCall X qs c₀', .delayRTCall hqs hcc₀⟩
  | nil =>
    have hzero : N = netZero := (goodProj_nil_iff_netZero hg).1 rfl
    subst hzero
    exact False.elim (not_spTr_zero hsp)

/-- EPP Soundness (multi-step): every multistep SP execution of a projected network is matched
by the source CC choreography with the exact same trace and state. -/
theorem epp_sound_many {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {N N' : Network Pid Var Expr BExpr RecVar}
    {s s' : State Pid Var Val} {tl : List (TransitionLabel Pid Val)}
    (hg : GoodProj D c N)
    (hmtr : SPMTr eval beval ⟨eppD D, N, s⟩ tl ⟨eppD D, N', s'⟩) :
    ∃ c', CCMTr eval beval ⟨D, c, s⟩ tl ⟨D, c', s'⟩ ∧ GoodProj D c' N' := by
  generalize hcfg₁ : (⟨eppD D, N, s⟩ : SPConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at hmtr
  generalize hcfg₂ : (⟨eppD D, N', s'⟩ : SPConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at hmtr
  induction hmtr generalizing c N s with
  | refl => cases hcfg₁; cases hcfg₂; exact ⟨c, .refl, hg⟩
  | @stepL cfgA t cfgM tl' cfgB hstep _ ih =>
    cases hcfg₁; cases hcfg₂
    obtain ⟨DM, NM, sM⟩ := cfgM
    have hDM : DM = eppD D := spTr_defs_eq hstep
    subst hDM
    obtain ⟨cM, hcc, hgM⟩ := epp_sound hg hstep
    obtain ⟨c', hcc', hg'⟩ := ih hgM rfl rfl
    exact ⟨c', .stepL hcc hcc', hg'⟩

end OperationalCorrespondence

end Papers.arxiv_2302_14622
