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
# Choreography Amendment: Syntactic and Semantic Properties

This module formalizes the automatic amendment procedure and all of its syntactic and semantic
properties from Cruz-Filipe and Montesi,
*Now It Compiles! Certified Automatic Repair of Uncompilable Protocols* (`arXiv:2302.14622`, §3).

## Main definitions

- `upList`: computes the list of processes needing knowledge of choice at a conditional (`up_list`).
- `addSels`: prepends selections from a guard process to a list of recipients (`add_sels`).
- `amend`, `amendD`, `amendP`: choreography, procedure-table, and program amendment.
- `SelExp`: selection-expansion relation on transition label traces (`sel_exp`).

## Main results

- `amend_choreographyWF`: amendment preserves `Choreography.WF` (`amend_Choreography_WF`).
- `amend_programWF`: amendment preserves `ProgramWF` (`amend_Program_WF`).
- `amend_projectableC`: amending for `ps` makes the output projectable on `ps`
  (`amend_projectable_C`).
- `amend_complete`, `amend_complete_many`: 1-step and multi-step completeness of amendment
  up to `SelExp`.
- `amend_sound`, `amend_sound_many`: 1-step and multi-step soundness of amendment up to `SelExp`.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

section AmendmentDefs

variable {Pid Var Val Expr BExpr RecVar : Type*}
variable [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar]

/-- Processes in `ps` (other than `p`) for which `If p.b Then c₁ Else c₂` is unprojectable
(`up_list` in §3.1 of the paper). -/
@[expose]
def upList (D : DefSet Pid Var Expr BExpr RecVar) (p : Pid) (b : BExpr)
    (ps : List Pid) (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) : List Pid :=
  match ps with
  | [] => []
  | r :: ps' =>
    let ps'' := upList D p b ps' c₁ c₂
    if r = p then ps''
    else if projectableBDec D (.cond p b c₁ c₂) r then ps''
    else r :: ps''

/-- Prepends selections of label `l` from process `p` to every process in `ps`
(`add_sels` in §3.1 of the paper). -/
@[expose]
def addSels (p : Pid) (l : Label) (ps : List Pid)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    Choreography Pid Var Expr BExpr RecVar :=
  match ps with
  | [] => c
  | r :: ps' => .sel p r l (addSels p l ps' c)

/-- Recursively amends a choreography for the process list `ps` (`amend` in §3.1 of the paper). -/
@[expose]
def amend (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid) :
    Choreography Pid Var Expr BExpr RecVar → Choreography Pid Var Expr BExpr RecVar
  | .com p e q x c => .com p e q x (amend D ps c)
  | .sel p q l c => .sel p q l (amend D ps c)
  | .cond p b c₁ c₂ =>
    let a₁ := amend D ps c₁
    let a₂ := amend D ps c₂
    let l := upList D p b ps a₁ a₂
    .cond p b (addSels p .left l a₁) (addSels p .right l a₂)
  | .call X => .call X
  | .rtCall X qs c => .rtCall X qs (amend D ps c)
  | .nil => .nil

/-- Pointwise amendment of a set of procedure definitions (`amend_D` in §3.1 of the paper). -/
@[expose]
def amendD (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid) :
    DefSet Pid Var Expr BExpr RecVar :=
  fun X => ((D X).1, amend D ps (D X).2)

/-- Program amendment instantiating `ps` with `CCP_pn P` (`amend_P` in §3.1 of the paper). -/
@[expose]
def amendP (P : CCProgram Pid Var Expr BExpr RecVar) :
    CCProgram Pid Var Expr BExpr RecVar :=
  ⟨amendD P.procs P.ccpPn, amend P.procs P.ccpPn P.main⟩

/-- `upList` on the empty process list is empty. -/
theorem upList_nil (D : DefSet Pid Var Expr BExpr RecVar) (p : Pid) (b : BExpr)
    (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    upList D p b [] c₁ c₂ = [] := rfl

/-- `upList` skips the guard evaluator `p`. -/
theorem upList_cons_self (D : DefSet Pid Var Expr BExpr RecVar) (p : Pid) (b : BExpr)
    (ps : List Pid) (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    upList D p b (p :: ps) c₁ c₂ = upList D p b ps c₁ c₂ := by
  simp [upList]

/-- `upList` skips a process `r ≠ p` when `If p.b Then c₁ Else c₂` is projectable on `r`. -/
theorem upList_cons_of_projectableB {D : DefSet Pid Var Expr BExpr RecVar} {p r : Pid} {b : BExpr}
    {ps : List Pid} {c₁ c₂ : Choreography Pid Var Expr BExpr RecVar}
    (hproj : ProjectableB D (.cond p b c₁ c₂) r) :
    upList D p b (r :: ps) c₁ c₂ = upList D p b ps c₁ c₂ := by
  by_cases hrp : r = p
  · subst hrp; exact upList_cons_self ..
  · simp [upList, hrp, projectableBDec_eq_true_iff.2 hproj]

/-- `upList` retains a process `r ≠ p` when `If p.b Then c₁ Else c₂` is not projectable on `r`. -/
theorem upList_cons_of_not_projectableB {D : DefSet Pid Var Expr BExpr RecVar} {p r : Pid}
    {b : BExpr} {ps : List Pid} {c₁ c₂ : Choreography Pid Var Expr BExpr RecVar}
    (hne : r ≠ p) (hnp : ¬ ProjectableB D (.cond p b c₁ c₂) r) :
    upList D p b (r :: ps) c₁ c₂ = r :: upList D p b ps c₁ c₂ := by
  have hdec : projectableBDec D (.cond p b c₁ c₂) r = false := by
    cases h : projectableBDec D (.cond p b c₁ c₂) r
    · rfl
    · exact False.elim (hnp (projectableBDec_eq_true_iff.1 h))
  simp [upList, hne, hdec]

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- `addSels` on an empty recipient list returns the choreography unchanged. -/
theorem addSels_nil (p : Pid) (l : Label) (c : Choreography Pid Var Expr BExpr RecVar) :
    addSels p l [] c = c := rfl

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- `addSels` on a nonempty recipient list prepends one selection. -/
theorem addSels_cons (p r : Pid) (l : Label) (ps : List Pid)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    addSels p l (r :: ps) c = .sel p r l (addSels p l ps c) := rfl

/-- `amend` on a value communication recurses into its continuation. -/
theorem amend_com (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid)
    (p : Pid) (e : Expr) (q : Pid) (x : Var) (c : Choreography Pid Var Expr BExpr RecVar) :
    amend D ps (.com p e q x c) = .com p e q x (amend D ps c) := rfl

/-- `amend` on a selection recurses into its continuation. -/
theorem amend_sel (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid)
    (p q : Pid) (l : Label) (c : Choreography Pid Var Expr BExpr RecVar) :
    amend D ps (.sel p q l c) = .sel p q l (amend D ps c) := rfl

/-- `amend` on a conditional amends both branches and prepends selections to `upList`. -/
theorem amend_cond (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid)
    (p : Pid) (b : BExpr) (c₁ c₂ : Choreography Pid Var Expr BExpr RecVar) :
    amend D ps (.cond p b c₁ c₂) =
      .cond p b
        (addSels p .left (upList D p b ps (amend D ps c₁) (amend D ps c₂)) (amend D ps c₁))
        (addSels p .right (upList D p b ps (amend D ps c₁) (amend D ps c₂)) (amend D ps c₂)) :=
  rfl

/-- `amend` leaves `call X` unchanged. -/
theorem amend_call (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid) (X : RecVar) :
    amend D ps (.call X) = .call X := rfl

/-- `amend` leaves `nil` unchanged. -/
theorem amend_nil (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid) :
    amend D ps .nil = .nil := rfl

/-- Procedure lookup in `amendD D ps`. -/
theorem amendD_apply (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid) (X : RecVar) :
    amendD D ps X = ((D X).1, amend D ps (D X).2) := rfl

/-- Procedure table of `amendP P`. -/
theorem amendP_procs (P : CCProgram Pid Var Expr BExpr RecVar) :
    (amendP P).procs = amendD P.procs P.ccpPn := rfl

/-- Main choreography of `amendP P`. -/
theorem amendP_main (P : CCProgram Pid Var Expr BExpr RecVar) :
    (amendP P).main = amend P.procs P.ccpPn P.main := rfl

/-- Characterization of membership in `upList`. -/
theorem mem_upList_iff {D : DefSet Pid Var Expr BExpr RecVar} {p r : Pid} {b : BExpr}
    {ps : List Pid} {c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} :
    r ∈ upList D p b ps c₁ c₂ ↔
      r ∈ ps ∧ r ≠ p ∧ ¬ ProjectableB D (.cond p b c₁ c₂) r := by
  induction ps with
  | nil => simp [upList]
  | cons q ps' ih =>
    simp only [upList]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨hq, hne, hnp⟩; exact ⟨Or.inr hq, hne, hnp⟩
      · rintro ⟨rfl | hq, hne, hnp⟩
        · exact False.elim (hne rfl)
        · exact ⟨hq, hne, hnp⟩
    · simp only [hqp, ↓reduceIte]
      by_cases hproj : projectableBDec D (.cond p b c₁ c₂) q = true
      · simp only [hproj, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro ⟨hq, hne, hnp⟩; exact ⟨Or.inr hq, hne, hnp⟩
        · rintro ⟨rfl | hq, hne, hnp⟩
          · exact False.elim (hnp (projectableBDec_eq_true_iff.1 hproj))
          · exact ⟨hq, hne, hnp⟩
      · have hprojF : projectableBDec D (.cond p b c₁ c₂) q = false := by
          cases h : projectableBDec D (.cond p b c₁ c₂) q <;> [rfl; exact False.elim (hproj h)]
        simp only [hprojF, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hq, hne, hnp⟩)
          · refine ⟨Or.inl rfl, hqp, fun hp => ?_⟩
            rw [projectableBDec_eq_true_iff.2 hp] at hprojF
            cases hprojF
          · exact ⟨Or.inr hq, hne, hnp⟩
        · rintro ⟨rfl | hq, hne, hnp⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hne, hnp⟩

/-- The guard evaluator `p` never belongs to `upList`. -/
theorem not_mem_upList_self {D : DefSet Pid Var Expr BExpr RecVar} {p : Pid} {b : BExpr}
    {ps : List Pid} {c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} :
    p ∉ upList D p b ps c₁ c₂ := by
  intro h
  exact (mem_upList_iff.1 h).2.1 rfl

/-- Any process added by `upList` must already be used in one of the branches. -/
theorem mem_usedProcs_of_mem_upList {D : DefSet Pid Var Expr BExpr RecVar} {p r : Pid} {b : BExpr}
    {ps : List Pid} {c₁ c₂ : Choreography Pid Var Expr BExpr RecVar}
    (hr : r ∈ upList D p b ps c₁ c₂) :
    r ∈ c₁.usedProcs D ∨ r ∈ c₂.usedProcs D := by
  obtain ⟨_, hne, hnp⟩ := mem_upList_iff.1 hr
  by_contra hnot
  push Not at hnot
  have h₁ := bproj_nil_of_not_mem_usedProcs hnot.1
  have h₂ := bproj_nil_of_not_mem_usedProcs hnot.2
  exact hnp ⟨.nil, .condOther hne.symm h₁ h₂ .nil⟩

/-! ## Syntactic Properties of Amendment (§3.2) -/

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- `addSels` preserves syntactic well-formedness when `p ∉ qs`. -/
theorem addSels_wf {p : Pid} {l : Label} {qs : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar}
    (hnp : p ∉ qs) (hwf : c.WF) : (addSels p l qs c).WF := by
  induction qs with
  | nil => exact hwf
  | cons q rest ih =>
    simp only [List.mem_cons, not_or] at hnp
    exact ⟨hnp.1, ih hnp.2⟩

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- `addSels` preserves `NoRTCall`. -/
theorem addSels_noRTCall {p : Pid} {l : Label} {qs : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar}
    (h : c.NoRTCall) : (addSels p l qs c).NoRTCall := by
  induction qs with
  | nil => exact h
  | cons _ _ ih => exact ih

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- `addSels` preserves `RTCallWF`. -/
theorem addSels_rtCallWF {D : DefSet Pid Var Expr BExpr RecVar} {p : Pid} {l : Label}
    {qs : List Pid} {c : Choreography Pid Var Expr BExpr RecVar}
    (h : RTCallWF D c) : RTCallWF D (addSels p l qs c) := by
  induction qs with
  | nil => exact h
  | cons _ _ ih => exact ih

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- `addSels` does not change direct procedure calls. -/
theorem addSels_calls {p : Pid} {l : Label} {qs : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} :
    (addSels p l qs c).calls = c.calls := by
  induction qs with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
/-- Processes used by `addSels p l qs c` come from `p`, `qs`, or `c`. -/
theorem mem_usedProcs_addSels {D : DefSet Pid Var Expr BExpr RecVar} {p r : Pid} {l : Label}
    {qs : List Pid} {c : Choreography Pid Var Expr BExpr RecVar}
    (hr : r ∈ (addSels p l qs c).usedProcs D) :
    r = p ∨ r ∈ qs ∨ r ∈ c.usedProcs D := by
  induction qs with
  | nil => exact Or.inr (Or.inr hr)
  | cons q rest ih =>
    simp only [addSels, Choreography.usedProcs_sel, List.mem_cons] at hr ⊢
    rcases hr with rfl | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl rfl))
    · rcases ih hr with rfl | hrest | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr hrest))
      · exact Or.inr (Or.inr hc)

/-- `amend` preserves syntactic well-formedness (`amend_Choreography_WF`, §3.2 of the paper). -/
theorem amend_choreographyWF {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} (hwf : c.WF) :
    (amend D ps c).WF := by
  induction c with
  | com p e q x c₀ ih => exact ⟨hwf.1, ih hwf.2⟩
  | sel p q l c₀ ih => exact ⟨hwf.1, ih hwf.2⟩
  | cond p b ca cb iha ihb =>
    exact ⟨addSels_wf not_mem_upList_self (iha hwf.1),
      addSels_wf not_mem_upList_self (ihb hwf.2)⟩
  | call _ => trivial
  | rtCall X qs c₀ ih => exact ⟨hwf.1, hwf.2.1, ih hwf.2.2⟩
  | nil => trivial

/-- `amend` preserves `NoRTCall`. -/
theorem amend_noRTCall {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} (h : c.NoRTCall) :
    (amend D ps c).NoRTCall := by
  induction c with
  | com _ _ _ _ c₀ ih => exact ih h
  | sel _ _ _ c₀ ih => exact ih h
  | cond _ _ ca cb iha ihb =>
    exact ⟨addSels_noRTCall (iha h.1), addSels_noRTCall (ihb h.2)⟩
  | call _ => trivial
  | rtCall _ _ _ => exact False.elim h
  | nil => trivial

/-- `amend` preserves the list of directly called procedures. -/
theorem amend_calls {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    (c : Choreography Pid Var Expr BExpr RecVar) :
    (amend D ps c).calls = c.calls := by
  induction c with
  | com _ _ _ _ c₀ ih => exact ih
  | sel _ _ _ c₀ ih => exact ih
  | cond _ _ ca cb iha ihb =>
    simp only [amend, Choreography.calls_cond, addSels_calls, iha, ihb]
  | call _ => rfl
  | rtCall X qs c₀ ih => simp only [amend, Choreography.calls_rtCall, ih]
  | nil => rfl

/-- `amend` preserves `ReachableProc`. -/
theorem reachableProc_amend_iff {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} {X : RecVar} :
    ReachableProc (amendD D ps) (amend D ps c) X ↔ ReachableProc D c X := by
  constructor <;> intro h
  · induction h with
    | direct hmem => exact .direct (amend_calls c ▸ hmem)
    | step _ hcall ih => exact .step ih (amend_calls (D := D) (ps := ps) _ ▸ hcall)
  · induction h with
    | direct hmem => exact .direct ((amend_calls c).symm ▸ hmem)
    | step _ hcall ih => exact .step ih ((amend_calls (D := D) (ps := ps) _).symm ▸ hcall)

/-- `amend` never introduces processes outside `c.usedProcs D`. -/
theorem amend_usedProcs_subset {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    (c : Choreography Pid Var Expr BExpr RecVar) {r : Pid}
    (hr : r ∈ (amend D ps c).usedProcs (amendD D ps)) : r ∈ c.usedProcs D := by
  rw [usedProcs_congr_fst (D₁ := amendD D ps) (D₂ := D) (fun _ => rfl)] at hr
  induction c with
  | com p e q x c₀ ih =>
    simp only [amend, Choreography.usedProcs_com, List.mem_cons] at hr ⊢
    rcases hr with rfl | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih hr))
  | sel p q l c₀ ih =>
    simp only [amend, Choreography.usedProcs_sel, List.mem_cons] at hr ⊢
    rcases hr with rfl | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih hr))
  | cond p b ca cb iha ihb =>
    simp only [amend, Choreography.usedProcs_cond, List.mem_cons, List.mem_append] at hr ⊢
    rcases hr with rfl | hleft | hright
    · exact Or.inl rfl
    · rcases mem_usedProcs_addSels hleft with rfl | hup | ha
      · exact Or.inl rfl
      · rcases mem_usedProcs_of_mem_upList hup with ha | hb
        · exact Or.inr (Or.inl (iha ha))
        · exact Or.inr (Or.inr (ihb hb))
      · exact Or.inr (Or.inl (iha ha))
    · rcases mem_usedProcs_addSels hright with rfl | hup | hb
      · exact Or.inl rfl
      · rcases mem_usedProcs_of_mem_upList hup with ha | hb
        · exact Or.inr (Or.inl (iha ha))
        · exact Or.inr (Or.inr (ihb hb))
      · exact Or.inr (Or.inr (ihb hb))
  | call X => exact hr
  | rtCall X qs c₀ ih =>
    simp only [amend, Choreography.usedProcs_rtCall, List.mem_append] at hr ⊢
    rcases hr with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (ih h)
  | nil => cases hr

private theorem amend_rtCallWF {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} (h : RTCallWF D c) :
    RTCallWF (amendD D ps) (amend D ps c) := by
  induction c with
  | com _ _ _ _ c₀ ih => exact ih h
  | sel _ _ _ c₀ ih => exact ih h
  | cond _ _ ca cb iha ihb =>
    exact ⟨addSels_rtCallWF (iha h.1), addSels_rtCallWF (ihb h.2)⟩
  | call _ => trivial
  | rtCall X qs c₀ ih =>
    exact ⟨h.1, fun r hr => h.2.1 r (amend_usedProcs_subset c₀ hr), ih h.2.2⟩
  | nil => trivial

/-- `amend` preserves program well-formedness (`amend_Program_WF`, §3.2 of the paper). -/
theorem amend_programWF {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar}
    (hwf : ProgramWF ⟨D, c⟩) :
    ProgramWF ⟨amendD D ps, amend D ps c⟩ := by
  refine ⟨amend_choreographyWF hwf.1, amend_rtCallWF hwf.2.1, fun X hX => ?_⟩
  have hX' := hwf.2.2 X (reachableProc_amend_iff.1 hX)
  exact ⟨amend_choreographyWF hX'.1, hX'.2.1, hX'.2.2.1, amend_noRTCall hX'.2.2.2.1,
    fun r hr => hX'.2.2.2.2 r (amend_usedProcs_subset _ hr)⟩

/-- `amend D ps c = .nil` if and only if `c = .nil`. -/
theorem amend_eq_nil_iff {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} :
    amend D ps c = .nil ↔ c = .nil := by
  cases c <;> simp [amend]

/-- `BProj` is invariant under replacing `D` with `amendD D ps`. -/
theorem bproj_amendD_iff {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c : Choreography Pid Var Expr BExpr RecVar} {r : Pid}
    {b : Behaviour Pid Var Expr BExpr RecVar} :
    BProj (amendD D ps) c r b ↔ BProj D c r b :=
  bproj_congr_fst (D₁ := amendD D ps) (D₂ := D) (fun _ => rfl)

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
private theorem bproj_addSels_of_not_mem {D : DefSet Pid Var Expr BExpr RecVar}
    {p r : Pid} {l : Label} {qs : List Pid} {c : Choreography Pid Var Expr BExpr RecVar}
    {b : Behaviour Pid Var Expr BExpr RecVar}
    (hne : p ≠ r) (hnot : r ∉ qs) :
    BProj D (addSels p l qs c) r b ↔ BProj D c r b := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.mem_cons, not_or] at hnot
    constructor
    · intro h
      cases h with
      | pick => exact False.elim (hne rfl)
      | left => exact False.elim (hnot.1 rfl)
      | right => exact False.elim (hnot.1 rfl)
      | selOther _ _ h' => exact (ih hnot.2).1 h'
    · intro h
      exact .selOther hne (Ne.symm hnot.1) ((ih hnot.2).2 h)

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
private theorem projectableB_addSels_self {D : DefSet Pid Var Expr BExpr RecVar}
    {p : Pid} {l : Label} {qs : List Pid} {c : Choreography Pid Var Expr BExpr RecVar}
    (h : ProjectableB D c p) :
    ProjectableB D (addSels p l qs c) p := by
  induction qs with
  | nil => exact h
  | cons q rest ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨.sel q l b, .pick hb⟩

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
private theorem bproj_addSels_left_of_mem {D : DefSet Pid Var Expr BExpr RecVar}
    {p r : Pid} {qs : List Pid} {c : Choreography Pid Var Expr BExpr RecVar}
    (hne : p ≠ r) (hmem : r ∈ qs) (hproj : ProjectableB D c r) :
    ∃ b', BProj D (addSels p .left qs c) r (.branch p (some b') none) := by
  classical
  induction qs with
  | nil => cases hmem
  | cons q rest ih =>
    by_cases hrq : r = q
    · subst hrq
      have hrest : ProjectableB D (addSels p .left rest c) r := by
        by_cases hmem' : r ∈ rest
        · obtain ⟨b', hb'⟩ := ih hmem'
          exact ⟨_, hb'⟩
        · obtain ⟨b, hb⟩ := hproj
          exact ⟨b, (bproj_addSels_of_not_mem hne hmem').2 hb⟩
      obtain ⟨b', hb'⟩ := hrest
      exact ⟨b', .left hne hb'⟩
    · simp only [List.mem_cons, hrq, false_or] at hmem
      obtain ⟨b', hb'⟩ := ih hmem
      exact ⟨b', .selOther hne (Ne.symm hrq) hb'⟩

omit [DecidableEq Pid] [DecidableEq Var] [DecidableEq Expr] [DecidableEq BExpr]
  [DecidableEq RecVar] in
private theorem bproj_addSels_right_of_mem {D : DefSet Pid Var Expr BExpr RecVar}
    {p r : Pid} {qs : List Pid} {c : Choreography Pid Var Expr BExpr RecVar}
    (hne : p ≠ r) (hmem : r ∈ qs) (hproj : ProjectableB D c r) :
    ∃ b', BProj D (addSels p .right qs c) r (.branch p none (some b')) := by
  classical
  induction qs with
  | nil => cases hmem
  | cons q rest ih =>
    by_cases hrq : r = q
    · subst hrq
      have hrest : ProjectableB D (addSels p .right rest c) r := by
        by_cases hmem' : r ∈ rest
        · obtain ⟨b', hb'⟩ := ih hmem'
          exact ⟨_, hb'⟩
        · obtain ⟨b, hb⟩ := hproj
          exact ⟨b, (bproj_addSels_of_not_mem hne hmem').2 hb⟩
      obtain ⟨b', hb'⟩ := hrest
      exact ⟨b', .right hne hb'⟩
    · simp only [List.mem_cons, hrq, false_or] at hmem
      obtain ⟨b', hb'⟩ := ih hmem
      exact ⟨b', .selOther hne (Ne.symm hrq) hb'⟩

/-- Amending a choreography for processes `ps` makes the result projectable on every process
in `ps` (`amend_projectable_C`, §3.2 of the paper). -/
theorem amend_projectableC (D : DefSet Pid Var Expr BExpr RecVar) (ps : List Pid)
    (c : Choreography Pid Var Expr BExpr RecVar) :
    ProjectableC (amendD D ps) (amend D ps c) ps := by
  intro r hr
  suffices ProjectableB D (amend D ps c) r by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, bproj_amendD_iff.2 hb⟩
  induction c with
  | com p e q x c₀ ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases hrp : r = p
    · subst hrp; exact ⟨.send q e b, .send hb⟩
    · by_cases hrq : r = q
      · subst hrq; exact ⟨.recv p x b, .recv (Ne.symm hrp) hb⟩
      · exact ⟨b, .comOther (Ne.symm hrp) (Ne.symm hrq) hb⟩
  | sel p q l c₀ ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases hrp : r = p
    · subst hrp; exact ⟨.sel q l b, .pick hb⟩
    · by_cases hrq : r = q
      · subst hrq
        cases l with
        | left => exact ⟨.branch p (some b) none, .left (Ne.symm hrp) hb⟩
        | right => exact ⟨.branch p none (some b), .right (Ne.symm hrp) hb⟩
      · exact ⟨b, .selOther (Ne.symm hrp) (Ne.symm hrq) hb⟩
  | cond p g ca cb iha ihb =>
    dsimp only [amend]
    set a₁ := amend D ps ca
    set a₂ := amend D ps cb
    set l := upList D p g ps a₁ a₂
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨b₁, hb₁⟩ := projectableB_addSels_self (l := .left) (qs := l) iha
      obtain ⟨b₂, hb₂⟩ := projectableB_addSels_self (l := .right) (qs := l) ihb
      exact ⟨.cond g b₁ b₂, .condGuard hb₁ hb₂⟩
    · by_cases hrl : r ∈ l
      · obtain ⟨b₁, hb₁⟩ := bproj_addSels_left_of_mem (Ne.symm hrp) hrl iha
        obtain ⟨b₂, hb₂⟩ := bproj_addSels_right_of_mem (Ne.symm hrp) hrl ihb
        refine ⟨.branch p (some b₁) (some b₂), .condOther (Ne.symm hrp) hb₁ hb₂ ?_⟩
        exact .branch .someNone .noneSome
      · have hproj : ProjectableB D (.cond p g a₁ a₂) r := by
          by_contra hnp
          exact hrl (mem_upList_iff.2 ⟨hr, hrp, hnp⟩)
        obtain ⟨b, hb⟩ := hproj
        cases hb with
        | condGuard => exact False.elim (hrp rfl)
        | condOther hne ha₁ hb₂ hm =>
          exact ⟨b, .condOther hne
            ((bproj_addSels_of_not_mem hne hrl).2 ha₁)
            ((bproj_addSels_of_not_mem hne hrl).2 hb₂) hm⟩
  | call X =>
    by_cases hmem : r ∈ (D X).1
    · exact ⟨.call X, .callIn hmem⟩
    · exact ⟨.nil, .callOut hmem⟩
  | rtCall X qs c₀ ih =>
    by_cases hmem : r ∈ qs
    · exact ⟨.call X, .rtCallIn hmem⟩
    · obtain ⟨b, hb⟩ := ih
      exact ⟨b, .rtCallOut hmem hb⟩
  | nil => exact ⟨.nil, .nil⟩

/-! ## Selection Expansion (`SelExp`) and Semantic Correspondence (§3.3) -/

/-- Selection expansion relation on lists of transition labels (`sel_exp`, §3.3 of the paper):
`SelExp tl tl'` holds when `tl'` is obtained from a permutation of `tl` by inserting zero or
more selection labels `TransitionLabel.sel p q l` at arbitrary positions. -/
inductive SelExp :
    List (TransitionLabel Pid Val) → List (TransitionLabel Pid Val) → Prop where
  /-- Base case: `tl'` is a permutation of `tl`. -/
  | base {tl tl'} (h : List.Perm tl tl') : SelExp tl tl'
  /-- Inductive case: inserting one selection label and permuting. -/
  | extra {p q l tl tl' tl''} (h : SelExp tl tl')
      (hp : List.Perm (.sel p q l :: tl') tl'') : SelExp tl tl''

omit [DecidableEq Pid] in
/-- `SelExp` is reflexive. -/
theorem selExp_refl (tl : List (TransitionLabel Pid Val)) : SelExp tl tl :=
  .base (List.Perm.refl tl)

omit [DecidableEq Pid] in
/-- `SelExp` is closed under permutation on the right. -/
theorem selExp_perm_right {tl₁ tl₂ tl₃ : List (TransitionLabel Pid Val)}
    (h : SelExp tl₁ tl₂) (hp : List.Perm tl₂ tl₃) : SelExp tl₁ tl₃ := by
  cases h with
  | base h' => exact .base (h'.trans hp)
  | extra h' hp' => exact .extra h' (hp'.trans hp)

omit [DecidableEq Pid] in
/-- `SelExp` is closed under permutation on the left. -/
theorem selExp_perm_left {tl₁ tl₂ tl₃ : List (TransitionLabel Pid Val)}
    (hp : List.Perm tl₁ tl₂) (h : SelExp tl₂ tl₃) : SelExp tl₁ tl₃ := by
  induction h with
  | base h' => exact .base (hp.trans h')
  | extra _ hp' ih => exact .extra (ih hp) hp'

omit [DecidableEq Pid] in
/-- Prepending the same label to both sides preserves `SelExp`. -/
theorem selExp_cons (t : TransitionLabel Pid Val)
    {tl₁ tl₂ : List (TransitionLabel Pid Val)} (h : SelExp tl₁ tl₂) :
    SelExp (t :: tl₁) (t :: tl₂) := by
  induction h with
  | base h' => exact .base (h'.cons t)
  | @extra p q l _ _ _ _ hp' ih =>
    refine .extra (p := p) (q := q) (l := l) ih ?_
    exact (List.Perm.swap _ _ _).trans (hp'.cons t)

omit [DecidableEq Pid] in
/-- Appending two `SelExp`-related traces preserves `SelExp`. -/
theorem selExp_append {tl₁ tl₁' tl₂ tl₂' : List (TransitionLabel Pid Val)}
    (h₁ : SelExp tl₁ tl₁') (h₂ : SelExp tl₂ tl₂') :
    SelExp (tl₁ ++ tl₂) (tl₁' ++ tl₂') := by
  induction h₁ with
  | base hp =>
    suffices ∀ a b c, SelExp b c → SelExp (a ++ b) (a ++ c) by
      exact selExp_perm_left (hp.append_right tl₂) (this _ _ _ h₂)
    intro a b c hbc
    induction a with
    | nil => exact hbc
    | cons x xs iha => exact selExp_cons x iha
  | @extra p q l _ _ _ _ hp ih =>
    refine .extra (p := p) (q := q) (l := l) ih ?_
    exact hp.append_right tl₂'

omit [DecidableEq Pid] in
/-- Prepending any list of selection labels to the right-hand trace preserves `SelExp`. -/
theorem selExp_addSels (p : Pid) (l : Label) (qs : List Pid)
    {tl₁ tl₂ : List (TransitionLabel Pid Val)} (h : SelExp tl₁ tl₂) :
    SelExp tl₁ ((qs.map fun r => .sel p r l) ++ tl₂) := by
  induction qs with
  | nil => exact h
  | cons q rest ih => exact .extra ih (List.Perm.refl _)

section SemanticCorrespondence

variable {eval : Expr → LocalState Var Val → Val} {beval : BExpr → LocalState Var Val → Bool}

omit [DecidableEq Expr] [DecidableEq BExpr] [DecidableEq RecVar] in
/-- Executing all prepended selections in `addSels p l qs c` reaches `c` without modifying the
store. -/
theorem ccMTr_addSels (D : DefSet Pid Var Expr BExpr RecVar) (p : Pid) (l : Label)
    (qs : List Pid) (c : Choreography Pid Var Expr BExpr RecVar) (s : State Pid Var Val) :
    CCMTr eval beval ⟨D, addSels p l qs c, s⟩ (qs.map fun r => .sel p r l) ⟨D, c, s⟩ := by
  induction qs with
  | nil => exact .refl
  | cons q rest ih =>
    exact .stepL (.sel D p q l (addSels p l rest c) s) ih

omit [DecidableEq Expr] [DecidableEq BExpr] [DecidableEq RecVar] in
/-- Any transition of `addSels p l qs c` not involving `p` must come from `c` via repeated
`delaySel`. -/
theorem ccTr_addSels_of_disjoint {D : DefSet Pid Var Expr BExpr RecVar} {p : Pid} {l : Label}
    {qs : List Pid} {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hp : ¬ inLabel p t) (h : CCTr eval beval ⟨D, addSels p l qs c, s⟩ t ⟨D, c', s'⟩) :
    ∃ c₀', c' = addSels p l qs c₀' ∧ CCTr eval beval ⟨D, c, s⟩ t ⟨D, c₀', s'⟩ := by
  induction qs generalizing c' with
  | nil => exact ⟨c', rfl, h⟩
  | cons q rest ih =>
    cases h with
    | sel => exact False.elim (hp (Or.inl rfl))
    | delaySel _ _ htr =>
      obtain ⟨c₀', rfl, hcc⟩ := ih htr
      exact ⟨c₀', rfl, hcc⟩

/-- 1-step completeness of amendment (§3.3 of the paper, diagram at lines 892–904). -/
theorem amend_complete {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
    ∃ tl' tl'' c'' s'',
      SelExp (t :: tl') tl'' ∧
      CCMTr eval beval ⟨D, c', s'⟩ tl' ⟨D, c'', s''⟩ ∧
      CCMTr eval beval ⟨amendD D ps, amend D ps c, s⟩ tl''
        ⟨amendD D ps, amend D ps c'', s''⟩ := by
  induction c generalizing c' s s' with
  | com p e q x c₀ ih =>
    cases h with
    | com =>
      exact ⟨[], [.com p (eval e (s p)) q], c₀, s[(q, x) := eval e (s p)],
        selExp_refl _, .refl, LTS.MTr.single _ (.com (amendD D ps) p e q x (amend D ps c₀) s)⟩
    | @delayCom _ _ _ _ _ _ c₀' _ _ _ hp hq htr =>
      have hsp : s' p = s p := ccTr_frame htr hp
      have hagree : ∀ r, inLabel r t → s[(q, x) := eval e (s p)] r = s r := by
        intro r hr
        have hrq : r ≠ q := fun hEq => hq (hEq ▸ hr)
        exact state_subst_ne_pid s hrq x (eval e (s p))
      have hloc := ccTr_local htr hagree
      have hstate :
          (fun r => if inLabel r t then s' r else s[(q, x) := eval e (s p)] r) =
            s'[(q, x) := eval e (s p)] := by
        funext r
        by_cases hrt : inLabel r t
        · have hrq : r ≠ q := fun hEq => hq (hEq ▸ hrt)
          simp only [hrt, ↓reduceIte]
          exact (state_subst_ne_pid s' hrq x (eval e (s p))).symm
        · simp only [hrt, ↓reduceIte]
          by_cases hrq : r = q
          · subst hrq
            have hsq : s' r = s r := ccTr_frame htr hq
            rw [state_subst_same_pid, state_subst_same_pid, hsq]
          · rw [state_subst_ne_pid s hrq, state_subst_ne_pid s' hrq]
            exact (ccTr_frame htr hrt).symm
      rw [hstate] at hloc
      obtain ⟨tl', tl'', c'', s'', hse, hcc, ham⟩ := ih (programWF_of_com hwf) hloc
      have hstep₁ : CCTr eval beval ⟨D, .com p e q x c₀', s'⟩ (.com p (eval e (s p)) q)
          ⟨D, c₀', s'[(q, x) := eval e (s p)]⟩ := by
        simpa [hsp] using CCTr.com (eval := eval) (beval := beval) D p e q x c₀' s'
      have hstep₂ : CCTr eval beval ⟨amendD D ps, .com p e q x (amend D ps c₀), s⟩
          (.com p (eval e (s p)) q) ⟨amendD D ps, amend D ps c₀, s[(q, x) := eval e (s p)]⟩ :=
        .com (amendD D ps) p e q x (amend D ps c₀) s
      refine ⟨.com p (eval e (s p)) q :: tl', .com p (eval e (s p)) q :: tl'', c'', s'', ?_,
        .stepL hstep₁ hcc, .stepL hstep₂ ham⟩
      exact selExp_perm_left (List.Perm.swap _ _ _) (selExp_cons _ hse)
  | sel p q l c₀ ih =>
    cases h with
    | sel =>
      exact ⟨[], [.sel p q l], c₀, s, selExp_refl _, .refl,
        LTS.MTr.single _ (.sel (amendD D ps) p q l (amend D ps c₀) s)⟩
    | delaySel hp hq htr =>
      obtain ⟨tl', tl'', c'', s'', hse, hcc, ham⟩ := ih (programWF_of_sel hwf) htr
      refine ⟨.sel p q l :: tl', .sel p q l :: tl'', c'', s'', ?_,
        .stepL (.sel D p q l _ s') hcc,
        .stepL (.sel (amendD D ps) p q l (amend D ps c₀) s) ham⟩
      exact selExp_perm_left (List.Perm.swap _ _ _) (selExp_cons _ hse)
  | cond p g ca cb iha ihb =>
    cases h with
    | condThen _ _ _ _ _ _ hb =>
      let ls := upList D p g ps (amend D ps ca) (amend D ps cb)
      refine ⟨[], .tau p :: (ls.map fun r => .sel p r .left), ca, s, ?_, .refl, ?_⟩
      · simpa using selExp_cons (.tau p) (selExp_addSels p .left ls (selExp_refl []))
      · exact .stepL (.condThen (amendD D ps) p g _ _ s hb)
          (ccMTr_addSels (amendD D ps) p .left ls (amend D ps ca) s)
    | condElse _ _ _ _ _ _ hb =>
      let ls := upList D p g ps (amend D ps ca) (amend D ps cb)
      refine ⟨[], .tau p :: (ls.map fun r => .sel p r .right), cb, s, ?_, .refl, ?_⟩
      · simpa using selExp_cons (.tau p) (selExp_addSels p .right ls (selExp_refl []))
      · exact .stepL (.condElse (amendD D ps) p g _ _ s hb)
          (ccMTr_addSels (amendD D ps) p .right ls (amend D ps cb) s)
    | delayCond hp ha hb =>
      have hsp : s' p = s p := ccTr_frame ha hp
      let ls := upList D p g ps (amend D ps ca) (amend D ps cb)
      cases hval : beval g (s p)
      · obtain ⟨tl', tl'', c'', s'', hse, hcc, ham⟩ := ihb (programWF_of_cond_right hwf) hb
        have hval' : beval g (s' p) = false := by rw [hsp]; exact hval
        refine ⟨.tau p :: tl', .tau p :: ((ls.map fun r => .sel p r .right) ++ tl''), c'', s'',
          ?_, .stepL (.condElse D p g _ _ s' hval') hcc,
          .stepL (.condElse (amendD D ps) p g _ _ s hval)
            ((ccMTr_addSels (amendD D ps) p .right ls (amend D ps cb) s).comp _ ham)⟩
        exact selExp_perm_left (List.Perm.swap _ _ _)
          (selExp_cons (.tau p) (selExp_addSels p .right ls hse))
      · obtain ⟨tl', tl'', c'', s'', hse, hcc, ham⟩ := iha (programWF_of_cond_left hwf) ha
        have hval' : beval g (s' p) = true := by rw [hsp]; exact hval
        refine ⟨.tau p :: tl', .tau p :: ((ls.map fun r => .sel p r .left) ++ tl''), c'', s'',
          ?_, .stepL (.condThen D p g _ _ s' hval') hcc,
          .stepL (.condThen (amendD D ps) p g _ _ s hval)
            ((ccMTr_addSels (amendD D ps) p .left ls (amend D ps ca) s).comp _ ham)⟩
        exact selExp_perm_left (List.Perm.swap _ _ _)
          (selExp_cons (.tau p) (selExp_addSels p .left ls hse))
  | call X =>
    cases h with
    | callLast _ _ p _ hp he =>
      exact ⟨[], [.tau p], (D X).2, s, selExp_refl _, .refl,
        LTS.MTr.single _ (.callLast (amendD D ps) X p s hp he)⟩
    | callStep _ _ p _ hp hne =>
      exact ⟨[], [.tau p], .rtCall X ((D X).1.erase p) (D X).2, s, selExp_refl _, .refl,
        LTS.MTr.single _ (.callStep (amendD D ps) X p s hp hne)⟩
  | rtCall X qs c₀ ih =>
    cases h with
    | rtCallLast _ _ _ _ p _ hp he =>
      exact ⟨[], [.tau p], c₀, s, selExp_refl _, .refl,
        LTS.MTr.single _ (.rtCallLast (amendD D ps) X qs (amend D ps c₀) p s hp he)⟩
    | rtCallStep _ _ _ _ p _ hp hne =>
      exact ⟨[], [.tau p], .rtCall X (qs.erase p) c₀, s, selExp_refl _, .refl,
        LTS.MTr.single _ (.rtCallStep (amendD D ps) X qs (amend D ps c₀) p s hp hne)⟩
    | delayRTCall _ htr =>
      obtain ⟨tl', tl'', c'', s'', hse, hcc, ham⟩ := ih (programWF_of_rtCall hwf) htr
      have hqsne : qs ≠ [] := hwf.1.1
      refine ⟨qs.map .tau ++ tl', qs.map .tau ++ tl'', c'', s'', ?_,
        (ccMTr_rtCall_drain D X qs _ s' hqsne).comp _ hcc, ?_⟩
      · have hperm : List.Perm (t :: (qs.map .tau ++ tl')) (qs.map .tau ++ (t :: tl')) :=
          (List.perm_middle (a := t) (l₁ := qs.map .tau) (l₂ := tl')).symm
        exact selExp_perm_left hperm (selExp_append (selExp_refl _) hse)
      · exact (ccMTr_rtCall_drain (amendD D ps) X qs (amend D ps c₀) s hqsne).comp _ ham
  | nil => cases h

/-- Multi-step completeness of amendment (`amend_complete_many`, §3.3 of the paper). -/
theorem amend_complete_many {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {tl : List (TransitionLabel Pid Val)}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCMTr eval beval ⟨D, c, s⟩ tl ⟨D, c', s'⟩) :
    ∃ tl' tl'' c'' s'',
      SelExp (tl ++ tl') tl'' ∧
      CCMTr eval beval ⟨D, c', s'⟩ tl' ⟨D, c'', s''⟩ ∧
      CCMTr eval beval ⟨amendD D ps, amend D ps c, s⟩ tl''
        ⟨amendD D ps, amend D ps c'', s''⟩ := by
  suffices ∀ n (c c' : Choreography Pid Var Expr BExpr RecVar) (s s' : State Pid Var Val)
      (tl : List (TransitionLabel Pid Val)),
      tl.length = n → ProgramWF ⟨D, c⟩ → CCMTr eval beval ⟨D, c, s⟩ tl ⟨D, c', s'⟩ →
      ∃ tl' tl'' c'' s'',
        SelExp (tl ++ tl') tl'' ∧
        CCMTr eval beval ⟨D, c', s'⟩ tl' ⟨D, c'', s''⟩ ∧
        CCMTr eval beval ⟨amendD D ps, amend D ps c, s⟩ tl''
          ⟨amendD D ps, amend D ps c'', s''⟩ from
    this tl.length c c' s s' tl rfl hwf h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c c' s s' tl hlen hwf hrun
    cases hrun with
    | refl => exact ⟨[], [], c, s, selExp_refl [], .refl, .refl⟩
    | @stepL _ t cfgM tl_rest _ hstep hrest =>
      obtain ⟨DM, cM, sM⟩ := cfgM
      have hDM : DM = D := ccTr_defs_eq hstep
      rw [hDM] at hstep hrest
      obtain ⟨tl₁', tl₁'', c₂, s₂, hse₁, hcc₁, ham₁⟩ := amend_complete (ps := ps) hwf hstep
      obtain ⟨tl_a, tl_b, c₃, s₃, hcc_a, hcc_b, hperm, _, hlen_b⟩ := ccMTr_diamond hrest hcc₁
      have hwf₂ : ProgramWF ⟨D, c₂⟩ := ccMTr_programWF (ccTr_programWF hwf hstep) hcc₁
      have hlt : tl_b.length < n := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨tl₂', tl₂'', c'', s'', hse₂, hcc₂, ham₂⟩ :=
        ih tl_b.length hlt c₂ c₃ s₂ s₃ tl_b rfl hwf₂ hcc_b
      refine ⟨tl_a ++ tl₂', tl₁'' ++ tl₂'', c'', s'', ?_,
        hcc_a.comp _ hcc₂, ham₁.comp _ ham₂⟩
      have hperm' : List.Perm ((t :: tl_rest) ++ (tl_a ++ tl₂'))
          ((t :: tl₁') ++ (tl_b ++ tl₂')) := by
        have hp1 : List.Perm ((tl_rest ++ tl_a) ++ tl₂') ((tl₁' ++ tl_b) ++ tl₂') :=
          hperm.append_right tl₂'
        simpa [List.cons_append, List.append_assoc] using hp1.cons t
      exact selExp_perm_left hperm' (selExp_append hse₁ hse₂)

/-- 1-step soundness of amendment (§3.3 of the paper). -/
theorem amend_sound {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c a' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCTr eval beval ⟨amendD D ps, amend D ps c, s⟩ t ⟨amendD D ps, a', s'⟩) :
    ∃ tl' tl'' c'' s'',
      CCMTr eval beval ⟨amendD D ps, a', s'⟩ tl' ⟨amendD D ps, amend D ps c'', s''⟩ ∧
      CCMTr eval beval ⟨D, c, s⟩ tl'' ⟨D, c'', s''⟩ ∧
      SelExp tl'' (t :: tl') := by
  induction c generalizing a' s s' with
  | com p e q x c₀ ih =>
    cases h with
    | com =>
      exact ⟨[], [.com p (eval e (s p)) q], c₀, s[(q, x) := eval e (s p)],
        .refl, LTS.MTr.single _ (.com D p e q x c₀ s), selExp_refl _⟩
    | @delayCom _ _ _ _ _ _ c₀' _ _ _ hp hq htr =>
      have hsp : s' p = s p := ccTr_frame htr hp
      have hagree : ∀ r, inLabel r t → s[(q, x) := eval e (s p)] r = s r := by
        intro r hr
        have hrq : r ≠ q := fun hEq => hq (hEq ▸ hr)
        exact state_subst_ne_pid s hrq x (eval e (s p))
      have hloc := ccTr_local htr hagree
      have hstate :
          (fun r => if inLabel r t then s' r else s[(q, x) := eval e (s p)] r) =
            s'[(q, x) := eval e (s p)] := by
        funext r
        by_cases hrt : inLabel r t
        · have hrq : r ≠ q := fun hEq => hq (hEq ▸ hrt)
          simp only [hrt, ↓reduceIte]
          exact (state_subst_ne_pid s' hrq x (eval e (s p))).symm
        · simp only [hrt, ↓reduceIte]
          by_cases hrq : r = q
          · subst hrq
            have hsq : s' r = s r := ccTr_frame htr hq
            rw [state_subst_same_pid, state_subst_same_pid, hsq]
          · rw [state_subst_ne_pid s hrq, state_subst_ne_pid s' hrq]
            exact (ccTr_frame htr hrt).symm
      rw [hstate] at hloc
      obtain ⟨tl', tl'', c'', s'', ham, hcc, hse⟩ := ih (programWF_of_com hwf) hloc
      have hstep₁ : CCTr eval beval ⟨amendD D ps, .com p e q x c₀', s'⟩ (.com p (eval e (s p)) q)
          ⟨amendD D ps, c₀', s'[(q, x) := eval e (s p)]⟩ := by
        simpa [hsp] using CCTr.com (eval := eval) (beval := beval) (amendD D ps) p e q x c₀' s'
      have hstep₂ : CCTr eval beval ⟨D, .com p e q x c₀, s⟩ (.com p (eval e (s p)) q)
          ⟨D, c₀, s[(q, x) := eval e (s p)]⟩ :=
        .com D p e q x c₀ s
      refine ⟨.com p (eval e (s p)) q :: tl', .com p (eval e (s p)) q :: tl'', c'', s'',
        .stepL hstep₁ ham, .stepL hstep₂ hcc, ?_⟩
      exact selExp_perm_right (selExp_cons _ hse) (List.Perm.swap _ _ _)
  | sel p q l c₀ ih =>
    cases h with
    | sel =>
      exact ⟨[], [.sel p q l], c₀, s, .refl, LTS.MTr.single _ (.sel D p q l c₀ s), selExp_refl _⟩
    | delaySel hp hq htr =>
      obtain ⟨tl', tl'', c'', s'', ham, hcc, hse⟩ := ih (programWF_of_sel hwf) htr
      refine ⟨.sel p q l :: tl', .sel p q l :: tl'', c'', s'',
        .stepL (.sel (amendD D ps) p q l _ s') ham,
        .stepL (.sel D p q l c₀ s) hcc, ?_⟩
      exact selExp_perm_right (selExp_cons _ hse) (List.Perm.swap _ _ _)
  | cond p g ca cb iha ihb =>
    let ls := upList D p g ps (amend D ps ca) (amend D ps cb)
    cases h with
    | condThen _ _ _ _ _ _ hb =>
      refine ⟨ls.map fun r => .sel p r .left, [.tau p], ca, s,
        ccMTr_addSels (amendD D ps) p .left ls (amend D ps ca) s,
        LTS.MTr.single _ (.condThen D p g ca cb s hb), ?_⟩
      simpa using selExp_cons (.tau p) (selExp_addSels p .left ls (selExp_refl []))
    | condElse _ _ _ _ _ _ hb =>
      refine ⟨ls.map fun r => .sel p r .right, [.tau p], cb, s,
        ccMTr_addSels (amendD D ps) p .right ls (amend D ps cb) s,
        LTS.MTr.single _ (.condElse D p g ca cb s hb), ?_⟩
      simpa using selExp_cons (.tau p) (selExp_addSels p .right ls (selExp_refl []))
    | delayCond hp ha hb =>
      obtain ⟨aa', rfl, ha'⟩ := ccTr_addSels_of_disjoint hp ha
      obtain ⟨bb', rfl, hb'⟩ := ccTr_addSels_of_disjoint hp hb
      have hsp : s' p = s p := ccTr_frame ha' hp
      cases hval : beval g (s p)
      · obtain ⟨tl', tl'', c'', s'', ham, hcc, hse⟩ := ihb (programWF_of_cond_right hwf) hb'
        have hval' : beval g (s' p) = false := by rw [hsp]; exact hval
        refine ⟨.tau p :: ((ls.map fun r => .sel p r .right) ++ tl'), .tau p :: tl'', c'', s'',
          .stepL (.condElse (amendD D ps) p g _ _ s' hval')
            ((ccMTr_addSels (amendD D ps) p .right ls bb' s').comp _ ham),
          .stepL (.condElse D p g ca cb s hval) hcc, ?_⟩
        have hse' : SelExp (.tau p :: tl'')
            (.tau p :: ((ls.map fun r => .sel p r .right) ++ (t :: tl'))) :=
          selExp_cons (.tau p) (selExp_addSels p .right ls hse)
        have hperm : List.Perm (.tau p :: ((ls.map fun r => .sel p r .right) ++ (t :: tl')))
            (t :: .tau p :: ((ls.map fun r => .sel p r .right) ++ tl')) := by
          have hp1 : List.Perm ((ls.map fun r => .sel p r .right) ++ (t :: tl'))
              (t :: ((ls.map fun r => .sel p r .right) ++ tl')) :=
            List.perm_middle (a := t) (l₁ := ls.map fun r => .sel p r .right) (l₂ := tl')
          exact (hp1.cons (.tau p)).trans (List.Perm.swap _ _ _)
        exact selExp_perm_right hse' hperm
      · obtain ⟨tl', tl'', c'', s'', ham, hcc, hse⟩ := iha (programWF_of_cond_left hwf) ha'
        have hval' : beval g (s' p) = true := by rw [hsp]; exact hval
        refine ⟨.tau p :: ((ls.map fun r => .sel p r .left) ++ tl'), .tau p :: tl'', c'', s'',
          .stepL (.condThen (amendD D ps) p g _ _ s' hval')
            ((ccMTr_addSels (amendD D ps) p .left ls aa' s').comp _ ham),
          .stepL (.condThen D p g ca cb s hval) hcc, ?_⟩
        have hse' : SelExp (.tau p :: tl'')
            (.tau p :: ((ls.map fun r => .sel p r .left) ++ (t :: tl'))) :=
          selExp_cons (.tau p) (selExp_addSels p .left ls hse)
        have hperm : List.Perm (.tau p :: ((ls.map fun r => .sel p r .left) ++ (t :: tl')))
            (t :: .tau p :: ((ls.map fun r => .sel p r .left) ++ tl')) := by
          have hp1 : List.Perm ((ls.map fun r => .sel p r .left) ++ (t :: tl'))
              (t :: ((ls.map fun r => .sel p r .left) ++ tl')) :=
            List.perm_middle (a := t) (l₁ := ls.map fun r => .sel p r .left) (l₂ := tl')
          exact (hp1.cons (.tau p)).trans (List.Perm.swap _ _ _)
        exact selExp_perm_right hse' hperm
  | call X =>
    cases h with
    | callLast _ _ p _ hp he =>
      exact ⟨[], [.tau p], (D X).2, s, .refl,
        LTS.MTr.single _ (.callLast D X p s hp he), selExp_refl _⟩
    | callStep _ _ p _ hp hne =>
      exact ⟨[], [.tau p], .rtCall X ((D X).1.erase p) (D X).2, s, .refl,
        LTS.MTr.single _ (.callStep D X p s hp hne), selExp_refl _⟩
  | rtCall X qs c₀ ih =>
    cases h with
    | rtCallLast _ _ _ _ p _ hp he =>
      exact ⟨[], [.tau p], c₀, s, .refl,
        LTS.MTr.single _ (.rtCallLast D X qs c₀ p s hp he), selExp_refl _⟩
    | rtCallStep _ _ _ _ p _ hp hne =>
      exact ⟨[], [.tau p], .rtCall X (qs.erase p) c₀, s, .refl,
        LTS.MTr.single _ (.rtCallStep D X qs c₀ p s hp hne), selExp_refl _⟩
    | delayRTCall _ htr =>
      obtain ⟨tl', tl'', c'', s'', ham, hcc, hse⟩ := ih (programWF_of_rtCall hwf) htr
      have hqsne : qs ≠ [] := hwf.1.1
      refine ⟨qs.map .tau ++ tl', qs.map .tau ++ tl'', c'', s'',
        (ccMTr_rtCall_drain (amendD D ps) X qs _ s' hqsne).comp _ ham,
        (ccMTr_rtCall_drain D X qs c₀ s hqsne).comp _ hcc, ?_⟩
      have hperm : List.Perm (qs.map .tau ++ (t :: tl')) (t :: (qs.map .tau ++ tl')) :=
        List.perm_middle (a := t) (l₁ := qs.map .tau) (l₂ := tl')
      exact selExp_perm_right (selExp_append (selExp_refl _) hse) hperm
  | nil => cases h

/-- Multi-step soundness of amendment (`amend_sound_many`, §3.3 of the paper). -/
theorem amend_sound_many {D : DefSet Pid Var Expr BExpr RecVar} {ps : List Pid}
    {c a' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {tl : List (TransitionLabel Pid Val)}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCMTr eval beval ⟨amendD D ps, amend D ps c, s⟩ tl ⟨amendD D ps, a', s'⟩) :
    ∃ tl' tl'' c'' s'',
      CCMTr eval beval ⟨amendD D ps, a', s'⟩ tl' ⟨amendD D ps, amend D ps c'', s''⟩ ∧
      CCMTr eval beval ⟨D, c, s⟩ tl'' ⟨D, c'', s''⟩ ∧
      SelExp tl'' (tl ++ tl') := by
  suffices ∀ n (c a' : Choreography Pid Var Expr BExpr RecVar) (s s' : State Pid Var Val)
      (tl : List (TransitionLabel Pid Val)),
      tl.length = n → ProgramWF ⟨D, c⟩ →
      CCMTr eval beval ⟨amendD D ps, amend D ps c, s⟩ tl ⟨amendD D ps, a', s'⟩ →
      ∃ tl' tl'' c'' s'',
        CCMTr eval beval ⟨amendD D ps, a', s'⟩ tl' ⟨amendD D ps, amend D ps c'', s''⟩ ∧
        CCMTr eval beval ⟨D, c, s⟩ tl'' ⟨D, c'', s''⟩ ∧
        SelExp tl'' (tl ++ tl') from
    this tl.length c a' s s' tl rfl hwf h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c a' s s' tl hlen hwf hrun
    cases hrun with
    | refl => exact ⟨[], [], c, s, .refl, .refl, selExp_refl []⟩
    | @stepL _ t cfgM tl_rest _ hstep hrest =>
      obtain ⟨DM, aM, sM⟩ := cfgM
      have hDM : DM = amendD D ps := ccTr_defs_eq hstep
      subst hDM
      obtain ⟨tl₁', tl₁'', c₂, s₂, ham₁, hcc₁, hse₁⟩ := amend_sound hwf hstep
      obtain ⟨tl_a, tl_b, a₃, s₃, ham_a, ham_b, hperm, _, hlen_b⟩ := ccMTr_diamond hrest ham₁
      have hwf₂ : ProgramWF ⟨D, c₂⟩ := ccMTr_programWF hwf hcc₁
      have hlt : tl_b.length < n := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨tl₂', tl₂'', c'', s'', ham₂, hcc₂, hse₂⟩ :=
        ih tl_b.length hlt c₂ a₃ s₂ s₃ tl_b rfl hwf₂ ham_b
      refine ⟨tl_a ++ tl₂', tl₁'' ++ tl₂'', c'', s'',
        ham_a.comp _ ham₂, hcc₁.comp _ hcc₂, ?_⟩
      have hperm' : List.Perm ((t :: tl₁') ++ (tl_b ++ tl₂'))
          ((t :: tl_rest) ++ (tl_a ++ tl₂')) := by
        have hp1 : List.Perm ((tl₁' ++ tl_b) ++ tl₂') ((tl_rest ++ tl_a) ++ tl₂') :=
          hperm.symm.append_right tl₂'
        simpa [List.cons_append, List.append_assoc] using hp1.cons t
      exact selExp_perm_right (selExp_append hse₁ hse₂) hperm'

end SemanticCorrespondence

end AmendmentDefs

end Papers.arxiv_2302_14622
