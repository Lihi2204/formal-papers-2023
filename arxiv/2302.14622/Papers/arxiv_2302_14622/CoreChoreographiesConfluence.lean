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
import Mathlib.Data.List.Nodup

/-!
# Core Choreographies (CC): Confluence, Deadlock-Freedom, and Invariance

This module establishes the structural metatheory of Core Choreographies (CC) needed for
amendment soundness/completeness and Turing completeness in `arXiv:2302.14622`.

## Main results

- `ccTr_det`, `ccTr_disjoint_of_ne`: per-label determinism and disjointness of distinct
  concurrent transitions.
- `ccTr_diamond`, `ccMTr_strip`, `ccMTr_diamond`: strong 1-step diamond property and
  multi-step confluence up to `List.Perm` with exact length conservation.
- `ccMTr_to_nil_of_reach`, `ccMTr_nil_state_unique`, `ccTr_acc_of_terminates`: confluence of
  termination and equivalence between existence of a terminating run and strong termination.
- `ccTr_programWF`, `ccMTr_programWF`: invariance of `ProgramWF` under execution.
- `ccTr_exists_of_ne_nil`: deadlock-freedom of well-formed non-terminated choreographies.
- `ccMTr_rtCall_drain`, `ccMTr_call_unfold`: complete unfolding of procedure calls.
-/

public section

namespace Papers.arxiv_2302_14622

open Cslib

section Confluence

variable {Pid Var Val Expr BExpr RecVar : Type*} [DecidableEq Pid] [DecidableEq Var]
variable {eval : Expr → LocalState Var Val → Val} {beval : BExpr → LocalState Var Val → Bool}

/-- `CCTr` is deterministic given the source configuration and transition label. -/
theorem ccTr_det {D : DefSet Pid Var Expr BExpr RecVar}
    {c c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h₁ : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c₁, s₁⟩)
    (h₂ : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c₂, s₂⟩) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  induction c generalizing c₁ c₂ s₁ s₂ with
  | com p e q x c₀ ih =>
    cases h₁ with
    | com =>
      cases h₂ with
      | com => exact ⟨rfl, rfl⟩
      | delayCom hp => exact False.elim (hp (Or.inl rfl))
    | delayCom hp hq htr₁ =>
      cases h₂ with
      | com => exact False.elim (hp (Or.inl rfl))
      | delayCom _ _ htr₂ =>
        obtain ⟨hc, hs⟩ := ih htr₁ htr₂
        exact ⟨congrArg _ hc, hs⟩
  | sel p q l c₀ ih =>
    cases h₁ with
    | sel =>
      cases h₂ with
      | sel => exact ⟨rfl, rfl⟩
      | delaySel hp => exact False.elim (hp (Or.inl rfl))
    | delaySel hp hq htr₁ =>
      cases h₂ with
      | sel => exact False.elim (hp (Or.inl rfl))
      | delaySel _ _ htr₂ =>
        obtain ⟨hc, hs⟩ := ih htr₁ htr₂
        exact ⟨congrArg _ hc, hs⟩
  | cond p b ca cb iha ihb =>
    cases h₁ with
    | condThen _ _ _ _ _ _ hb₁ =>
      cases h₂ with
      | condThen => exact ⟨rfl, rfl⟩
      | condElse _ _ _ _ _ _ hb₂ => rw [hb₁] at hb₂; cases hb₂
      | delayCond hp => exact False.elim (hp rfl)
    | condElse _ _ _ _ _ _ hb₁ =>
      cases h₂ with
      | condThen _ _ _ _ _ _ hb₂ => rw [hb₁] at hb₂; cases hb₂
      | condElse => exact ⟨rfl, rfl⟩
      | delayCond hp => exact False.elim (hp rfl)
    | delayCond hp ha₁ hb₁ =>
      cases h₂ with
      | condThen => exact False.elim (hp rfl)
      | condElse => exact False.elim (hp rfl)
      | delayCond _ ha₂ hb₂ =>
        obtain ⟨hca, hs⟩ := iha ha₁ ha₂
        obtain ⟨hcb, _⟩ := ihb hb₁ hb₂
        exact ⟨by rw [hca, hcb], hs⟩
  | call X =>
    cases h₁ with
    | callLast _ _ _ _ _ he₁ =>
      cases h₂ with
      | callLast => exact ⟨rfl, rfl⟩
      | callStep _ _ _ _ _ hne₂ => exact False.elim (hne₂ he₁)
    | callStep _ _ _ _ _ hne₁ =>
      cases h₂ with
      | callLast _ _ _ _ _ he₂ => exact False.elim (hne₁ he₂)
      | callStep => exact ⟨rfl, rfl⟩
  | rtCall X qs c₀ ih =>
    cases h₁ with
    | rtCallLast _ _ _ _ _ _ hp₁ he₁ =>
      cases h₂ with
      | rtCallLast => exact ⟨rfl, rfl⟩
      | rtCallStep _ _ _ _ _ _ _ hne₂ => exact False.elim (hne₂ he₁)
      | delayRTCall hqs => exact False.elim (hqs _ hp₁ rfl)
    | rtCallStep _ _ _ _ _ _ hp₁ hne₁ =>
      cases h₂ with
      | rtCallLast _ _ _ _ _ _ _ he₂ => exact False.elim (hne₁ he₂)
      | rtCallStep => exact ⟨rfl, rfl⟩
      | delayRTCall hqs => exact False.elim (hqs _ hp₁ rfl)
    | delayRTCall hqs htr₁ =>
      cases h₂ with
      | rtCallLast _ _ _ _ _ _ hp₂ => exact False.elim (hqs _ hp₂ rfl)
      | rtCallStep _ _ _ _ _ _ hp₂ => exact False.elim (hqs _ hp₂ rfl)
      | delayRTCall _ htr₂ =>
        obtain ⟨hc, hs⟩ := ih htr₁ htr₂
        exact ⟨congrArg _ hc, hs⟩
  | nil => cases h₁

/-- Distinct transitions enabled from the same CC configuration involve disjoint processes. -/
theorem ccTr_disjoint_of_ne {D : DefSet Pid Var Expr BExpr RecVar}
    {c c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {t₁ t₂ : TransitionLabel Pid Val}
    (h₁ : CCTr eval beval ⟨D, c, s⟩ t₁ ⟨D, c₁, s₁⟩)
    (h₂ : CCTr eval beval ⟨D, c, s⟩ t₂ ⟨D, c₂, s₂⟩)
    (hne : t₁ ≠ t₂) : ∀ r, ¬ (inLabel r t₁ ∧ inLabel r t₂) := by
  induction c generalizing c₁ c₂ s₁ s₂ with
  | com p e q x c₀ ih =>
    cases h₁ with
    | com =>
      cases h₂ with
      | com => exact False.elim (hne rfl)
      | delayCom hp hq =>
        intro r ⟨hr₁, hr₂⟩
        rcases hr₁ with rfl | rfl
        · exact hp hr₂
        · exact hq hr₂
    | delayCom hp hq htr₁ =>
      cases h₂ with
      | com =>
        intro r ⟨hr₁, hr₂⟩
        rcases hr₂ with rfl | rfl
        · exact hp hr₁
        · exact hq hr₁
      | delayCom _ _ htr₂ => exact ih htr₁ htr₂
  | sel p q l c₀ ih =>
    cases h₁ with
    | sel =>
      cases h₂ with
      | sel => exact False.elim (hne rfl)
      | delaySel hp hq =>
        intro r ⟨hr₁, hr₂⟩
        rcases hr₁ with rfl | rfl
        · exact hp hr₂
        · exact hq hr₂
    | delaySel hp hq htr₁ =>
      cases h₂ with
      | sel =>
        intro r ⟨hr₁, hr₂⟩
        rcases hr₂ with rfl | rfl
        · exact hp hr₁
        · exact hq hr₁
      | delaySel _ _ htr₂ => exact ih htr₁ htr₂
  | cond p b ca cb iha _ =>
    cases h₁ with
    | condThen =>
      cases h₂ with
      | condThen => exact False.elim (hne rfl)
      | condElse => exact False.elim (hne rfl)
      | delayCond hp =>
        intro r ⟨hr₁, hr₂⟩; cases hr₁; exact hp hr₂
    | condElse =>
      cases h₂ with
      | condThen => exact False.elim (hne rfl)
      | condElse => exact False.elim (hne rfl)
      | delayCond hp =>
        intro r ⟨hr₁, hr₂⟩; cases hr₁; exact hp hr₂
    | delayCond hp ha₁ _ =>
      cases h₂ with
      | condThen => intro r ⟨hr₁, hr₂⟩; cases hr₂; exact hp hr₁
      | condElse => intro r ⟨hr₁, hr₂⟩; cases hr₂; exact hp hr₁
      | delayCond _ ha₂ _ => exact iha ha₁ ha₂
  | call X =>
    cases h₁ <;> cases h₂ <;> (
      intro r ⟨hr₁, hr₂⟩
      cases hr₁; cases hr₂
      exact hne rfl)
  | rtCall X qs c₀ ih =>
    cases h₁ with
    | rtCallLast _ _ _ _ p₁ _ hp₁ _ =>
      cases h₂ with
      | rtCallLast => intro r ⟨hr₁, hr₂⟩; cases hr₁; cases hr₂; exact hne rfl
      | rtCallStep => intro r ⟨hr₁, hr₂⟩; cases hr₁; cases hr₂; exact hne rfl
      | delayRTCall hqs => intro r ⟨hr₁, hr₂⟩; cases hr₁; exact hqs _ hp₁ hr₂
    | rtCallStep _ _ _ _ p₁ _ hp₁ _ =>
      cases h₂ with
      | rtCallLast => intro r ⟨hr₁, hr₂⟩; cases hr₁; cases hr₂; exact hne rfl
      | rtCallStep => intro r ⟨hr₁, hr₂⟩; cases hr₁; cases hr₂; exact hne rfl
      | delayRTCall hqs => intro r ⟨hr₁, hr₂⟩; cases hr₁; exact hqs _ hp₁ hr₂
    | delayRTCall hqs htr₁ =>
      cases h₂ with
      | rtCallLast _ _ _ _ _ _ hp₂ => intro r ⟨hr₁, hr₂⟩; cases hr₂; exact hqs _ hp₂ hr₁
      | rtCallStep _ _ _ _ _ _ hp₂ => intro r ⟨hr₁, hr₂⟩; cases hr₂; exact hqs _ hp₂ hr₁
      | delayRTCall _ htr₂ => exact ih htr₁ htr₂
  | nil => cases h₁

private theorem list_erase_comm {α : Type*} [DecidableEq α] (l : List α) (a b : α) :
    (l.erase a).erase b = (l.erase b).erase a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      by_cases hab : x = b
      · subst hab; rfl
      · simp [hab]
    · by_cases hxb : x = b
      · subst hxb
        simp [hxa]
      · simp [hxa, hxb, ih]

omit [DecidableEq Var] in
/-- Symmetry of state patching for disjoint concurrent transitions. -/
private theorem patchState_symm {s s₁ s₂ : State Pid Var Val}
    {t₁ t₂ : TransitionLabel Pid Val}
    (hdisj : ∀ r, ¬ (inLabel r t₁ ∧ inLabel r t₂))
    (hf₁ : ∀ r, ¬ inLabel r t₁ → s₁ r = s r)
    (hf₂ : ∀ r, ¬ inLabel r t₂ → s₂ r = s r) :
    (fun r => if inLabel r t₂ then s₂ r else s₁ r) =
    (fun r => if inLabel r t₁ then s₁ r else s₂ r) := by
  funext r
  by_cases h1 : inLabel r t₁
  · have h2 : ¬ inLabel r t₂ := fun h2 => hdisj r ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : inLabel r t₂
    · simp [h1, h2]
    · simp [h1, h2, hf₁ r h1, hf₂ r h2]

/-- Strong diamond property (1-step confluence) for Core Choreographies: any two distinct
transitions from the same configuration commute in one step into the exact same patched
state `fun r ↦ if inLabel r t₂ then s₂ r else s₁ r`. -/
theorem ccTr_diamond {D : DefSet Pid Var Expr BExpr RecVar}
    {c c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {t₁ t₂ : TransitionLabel Pid Val}
    (h₁ : CCTr eval beval ⟨D, c, s⟩ t₁ ⟨D, c₁, s₁⟩)
    (h₂ : CCTr eval beval ⟨D, c, s⟩ t₂ ⟨D, c₂, s₂⟩)
    (hne : t₁ ≠ t₂) :
    ∃ c₃,
      CCTr eval beval ⟨D, c₁, s₁⟩ t₂ ⟨D, c₃, fun r => if inLabel r t₂ then s₂ r else s₁ r⟩ ∧
      CCTr eval beval ⟨D, c₂, s₂⟩ t₁ ⟨D, c₃, fun r => if inLabel r t₂ then s₂ r else s₁ r⟩ := by
  induction c generalizing c₁ c₂ s₁ s₂ with
  | com p e q x c₀ ih =>
    have hdisj := ccTr_disjoint_of_ne h₁ h₂ hne
    have hsymm := patchState_symm hdisj (fun _ hr => ccTr_frame h₁ hr)
      (fun _ hr => ccTr_frame h₂ hr)
    have hagree₁ : ∀ r, inLabel r t₂ → s₁ r = s r := fun r hr =>
      ccTr_frame h₁ (fun h1 => hdisj r ⟨h1, hr⟩)
    have hagree₂ : ∀ r, inLabel r t₁ → s₂ r = s r := fun r hr =>
      ccTr_frame h₂ (fun h2 => hdisj r ⟨hr, h2⟩)
    cases h₁ with
    | com =>
      cases h₂ with
      | com => exact False.elim (hne rfl)
      | delayCom hp hq htr₂ =>
        refine ⟨_, ccTr_local htr₂ hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local (CCTr.com D p e q x _ s) hagree₂
    | delayCom hp hq htr₁ =>
      cases h₂ with
      | com =>
        refine ⟨_, ccTr_local (CCTr.com D p e q x _ s) hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local htr₁ hagree₂
      | delayCom hp₂ hq₂ htr₂ =>
        obtain ⟨c₃, h₁', h₂'⟩ := ih htr₁ htr₂
        exact ⟨.com p e q x c₃, .delayCom hp₂ hq₂ h₁', .delayCom hp hq h₂'⟩
  | sel p q l c₀ ih =>
    have hdisj := ccTr_disjoint_of_ne h₁ h₂ hne
    have hsymm := patchState_symm hdisj (fun _ hr => ccTr_frame h₁ hr)
      (fun _ hr => ccTr_frame h₂ hr)
    have hagree₁ : ∀ r, inLabel r t₂ → s₁ r = s r := fun r hr =>
      ccTr_frame h₁ (fun h1 => hdisj r ⟨h1, hr⟩)
    have hagree₂ : ∀ r, inLabel r t₁ → s₂ r = s r := fun r hr =>
      ccTr_frame h₂ (fun h2 => hdisj r ⟨hr, h2⟩)
    cases h₁ with
    | sel =>
      cases h₂ with
      | sel => exact False.elim (hne rfl)
      | delaySel hp hq htr₂ =>
        refine ⟨_, ccTr_local htr₂ hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local (CCTr.sel D p q l _ s) hagree₂
    | delaySel hp hq htr₁ =>
      cases h₂ with
      | sel =>
        refine ⟨_, ccTr_local (CCTr.sel D p q l _ s) hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local htr₁ hagree₂
      | delaySel hp₂ hq₂ htr₂ =>
        obtain ⟨c₃, h₁', h₂'⟩ := ih htr₁ htr₂
        exact ⟨.sel p q l c₃, .delaySel hp₂ hq₂ h₁', .delaySel hp hq h₂'⟩
  | cond p b ca cb iha ihb =>
    have hdisj := ccTr_disjoint_of_ne h₁ h₂ hne
    have hsymm := patchState_symm hdisj (fun _ hr => ccTr_frame h₁ hr)
      (fun _ hr => ccTr_frame h₂ hr)
    have hagree₁ : ∀ r, inLabel r t₂ → s₁ r = s r := fun r hr =>
      ccTr_frame h₁ (fun h1 => hdisj r ⟨h1, hr⟩)
    have hagree₂ : ∀ r, inLabel r t₁ → s₂ r = s r := fun r hr =>
      ccTr_frame h₂ (fun h2 => hdisj r ⟨hr, h2⟩)
    cases h₁ with
    | condThen _ _ _ _ _ _ hb =>
      cases h₂ with
      | condThen => exact False.elim (hne rfl)
      | condElse => exact False.elim (hne rfl)
      | delayCond hp ha₂ _ =>
        refine ⟨_, ccTr_local ha₂ hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local (CCTr.condThen D p b _ _ s hb) hagree₂
    | condElse _ _ _ _ _ _ hb =>
      cases h₂ with
      | condThen => exact False.elim (hne rfl)
      | condElse => exact False.elim (hne rfl)
      | delayCond hp _ hb₂ =>
        refine ⟨_, ccTr_local hb₂ hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local (CCTr.condElse D p b _ _ s hb) hagree₂
    | delayCond hp₁ ha₁ hb₁ =>
      cases h₂ with
      | condThen _ _ _ _ _ _ hb =>
        refine ⟨_, ccTr_local (CCTr.condThen D p b _ _ s hb) hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local ha₁ hagree₂
      | condElse _ _ _ _ _ _ hb =>
        refine ⟨_, ccTr_local (CCTr.condElse D p b _ _ s hb) hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local hb₁ hagree₂
      | delayCond hp₂ ha₂ hb₂ =>
        obtain ⟨ca₃, ha₁', ha₂'⟩ := iha ha₁ ha₂
        obtain ⟨cb₃, hb₁', hb₂'⟩ := ihb hb₁ hb₂
        exact ⟨.cond p b ca₃ cb₃, .delayCond hp₂ ha₁' hb₁', .delayCond hp₁ ha₂' hb₂'⟩
  | call X =>
    have hsp : (fun r => if inLabel r t₂ then s r else s r) = s := by funext r; simp
    cases h₁ with
    | callLast _ _ p₁ _ hp₁ he₁ =>
      cases h₂ with
      | callLast _ _ p₂ _ hp₂ _ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hmem : p₂ ∈ (D X).1.erase p₁ := (List.mem_erase_of_ne hne'.symm).2 hp₂
        rw [he₁] at hmem; cases hmem
      | callStep _ _ p₂ _ hp₂ _ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hmem : p₂ ∈ (D X).1.erase p₁ := (List.mem_erase_of_ne hne'.symm).2 hp₂
        rw [he₁] at hmem; cases hmem
    | callStep _ _ p₁ _ hp₁ _ =>
      cases h₂ with
      | callLast _ _ p₂ _ hp₂ he₂ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hmem : p₁ ∈ (D X).1.erase p₂ := (List.mem_erase_of_ne hne').2 hp₁
        rw [he₂] at hmem; cases hmem
      | callStep _ _ p₂ _ hp₂ _ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hp₂' : p₂ ∈ (D X).1.erase p₁ := (List.mem_erase_of_ne hne'.symm).2 hp₂
        have hp₁' : p₁ ∈ (D X).1.erase p₂ := (List.mem_erase_of_ne hne').2 hp₁
        have hcomm := list_erase_comm (D X).1 p₁ p₂
        rw [hsp]
        by_cases hem : ((D X).1.erase p₁).erase p₂ = []
        · refine ⟨(D X).2, .rtCallLast _ _ _ _ _ _ hp₂' hem,
            .rtCallLast _ _ _ _ _ _ hp₁' (hcomm ▸ hem)⟩
        · refine ⟨.rtCall X (((D X).1.erase p₁).erase p₂) (D X).2,
            .rtCallStep _ _ _ _ _ _ hp₂' hem, ?_⟩
          rw [hcomm]
          exact .rtCallStep _ _ _ _ _ _ hp₁' (hcomm ▸ hem)
  | rtCall X qs c₀ ih =>
    have hdisj := ccTr_disjoint_of_ne h₁ h₂ hne
    have hsymm := patchState_symm hdisj (fun _ hr => ccTr_frame h₁ hr)
      (fun _ hr => ccTr_frame h₂ hr)
    have hagree₁ : ∀ r, inLabel r t₂ → s₁ r = s r := fun r hr =>
      ccTr_frame h₁ (fun h1 => hdisj r ⟨h1, hr⟩)
    have hagree₂ : ∀ r, inLabel r t₁ → s₂ r = s r := fun r hr =>
      ccTr_frame h₂ (fun h2 => hdisj r ⟨hr, h2⟩)
    cases h₁ with
    | rtCallLast _ _ _ _ p₁ _ hp₁ he₁ =>
      cases h₂ with
      | rtCallLast _ _ _ _ p₂ _ hp₂ _ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hmem : p₂ ∈ qs.erase p₁ := (List.mem_erase_of_ne hne'.symm).2 hp₂
        rw [he₁] at hmem; cases hmem
      | rtCallStep _ _ _ _ p₂ _ hp₂ _ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hmem : p₂ ∈ qs.erase p₁ := (List.mem_erase_of_ne hne'.symm).2 hp₂
        rw [he₁] at hmem; cases hmem
      | delayRTCall hqs htr₂ =>
        refine ⟨_, ccTr_local htr₂ hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local (CCTr.rtCallLast D X qs _ p₁ s hp₁ he₁) hagree₂
    | rtCallStep _ _ _ _ p₁ _ hp₁ hne₁ =>
      cases h₂ with
      | rtCallLast _ _ _ _ p₂ _ hp₂ he₂ =>
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hmem : p₁ ∈ qs.erase p₂ := (List.mem_erase_of_ne hne').2 hp₁
        rw [he₂] at hmem; cases hmem
      | rtCallStep _ _ _ _ p₂ _ hp₂ _ =>
        have hsp :
            (fun r => if inLabel r (TransitionLabel.tau (Val := Val) p₂) then s r else s r) = s :=
          by funext r; simp
        have hne' : p₁ ≠ p₂ := fun h => hne (congrArg _ h)
        have hp₂' : p₂ ∈ qs.erase p₁ := (List.mem_erase_of_ne hne'.symm).2 hp₂
        have hp₁' : p₁ ∈ qs.erase p₂ := (List.mem_erase_of_ne hne').2 hp₁
        have hcomm := list_erase_comm qs p₁ p₂
        rw [hsp]
        by_cases hem : (qs.erase p₁).erase p₂ = []
        · exact ⟨c₀, .rtCallLast _ _ _ _ _ _ hp₂' hem,
            .rtCallLast _ _ _ _ _ _ hp₁' (hcomm ▸ hem)⟩
        · refine ⟨.rtCall X ((qs.erase p₁).erase p₂) c₀,
            .rtCallStep _ _ _ _ _ _ hp₂' hem, ?_⟩
          rw [hcomm]
          exact .rtCallStep _ _ _ _ _ _ hp₁' (hcomm ▸ hem)
      | delayRTCall hqs htr₂ =>
        refine ⟨.rtCall X (qs.erase p₁) _,
          .delayRTCall (fun q hq => hqs q (List.mem_of_mem_erase hq)) (ccTr_local htr₂ hagree₁),
          ?_⟩
        rw [hsymm]
        exact ccTr_local (CCTr.rtCallStep D X qs _ p₁ s hp₁ hne₁) hagree₂
    | delayRTCall hqs₁ htr₁ =>
      cases h₂ with
      | rtCallLast _ _ _ _ p₂ _ hp₂ he₂ =>
        refine ⟨_, ccTr_local (CCTr.rtCallLast D X qs _ p₂ s hp₂ he₂) hagree₁, ?_⟩
        rw [hsymm]
        exact ccTr_local htr₁ hagree₂
      | rtCallStep _ _ _ _ p₂ _ hp₂ hne₂ =>
        refine ⟨.rtCall X (qs.erase p₂) _,
          ccTr_local (CCTr.rtCallStep D X qs _ p₂ s hp₂ hne₂) hagree₁, ?_⟩
        rw [hsymm]
        exact .delayRTCall (fun q hq => hqs₁ q (List.mem_of_mem_erase hq))
          (ccTr_local htr₁ hagree₂)
      | delayRTCall hqs₂ htr₂ =>
        obtain ⟨c₃, h₁', h₂'⟩ := ih htr₁ htr₂
        exact ⟨.rtCall X qs c₃, .delayRTCall hqs₂ h₁', .delayRTCall hqs₁ h₂'⟩
  | nil => cases h₁

/-- Strip lemma: one transition commutes with a multistep transition up to `List.Perm`,
preserving trace-length bounds. -/
theorem ccMTr_strip {D : DefSet Pid Var Expr BExpr RecVar}
    {c c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {t₁ : TransitionLabel Pid Val} {tl₂ : List (TransitionLabel Pid Val)}
    (h₁ : CCTr eval beval ⟨D, c, s⟩ t₁ ⟨D, c₁, s₁⟩)
    (h₂ : CCMTr eval beval ⟨D, c, s⟩ tl₂ ⟨D, c₂, s₂⟩) :
    ∃ tl₁' tl₂' c₃ s₃,
      CCMTr eval beval ⟨D, c₁, s₁⟩ tl₁' ⟨D, c₃, s₃⟩ ∧
      CCMTr eval beval ⟨D, c₂, s₂⟩ tl₂' ⟨D, c₃, s₃⟩ ∧
      List.Perm (t₁ :: tl₁') (tl₂ ++ tl₂') ∧
      tl₁'.length ≤ tl₂.length ∧
      tl₂'.length ≤ 1 := by
  generalize hcfg₀ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₀ at h₂
  generalize hcfg₂ : (⟨D, c₂, s₂⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at h₂
  induction h₂ generalizing c c₁ s s₁ with
  | refl =>
    cases hcfg₀; cases hcfg₂
    exact ⟨[], [t₁], c₁, s₁, .refl, LTS.MTr.single _ h₁, List.Perm.refl _, Nat.le_refl _,
      Nat.le_refl _⟩
  | @stepL cfgA t₂ cfgM tl₂' cfgB hstep hrest ih =>
    cases hcfg₀; cases hcfg₂
    obtain ⟨DM, cM, sM⟩ := cfgM
    have hDM : DM = D := ccTr_defs_eq hstep
    subst hDM
    by_cases heq : t₁ = t₂
    · subst heq
      obtain ⟨hc, hs⟩ := ccTr_det h₁ hstep
      subst hc; subst hs
      exact ⟨tl₂', [], c₂, s₂, hrest, .refl, by simp, Nat.le_succ _, Nat.zero_le _⟩
    · obtain ⟨c₃, h₁', h₂'⟩ := ccTr_diamond h₁ hstep heq
      obtain ⟨tlA, tlB, c₄, s₄, hm₁, hm₂, hperm, hlenA, hlenB⟩ := ih h₂' rfl rfl
      refine ⟨t₂ :: tlA, tlB, c₄, s₄, .stepL h₁' hm₁, hm₂, ?_, ?_, hlenB⟩
      · exact (List.Perm.swap t₂ t₁ tlA).trans (hperm.cons t₂)
      · exact Nat.succ_le_succ hlenA

/-- Full multi-step confluence (Church-Rosser) for Core Choreographies: any two multistep
executions from the same configuration rejoin with permuted total traces and bounded
extension lengths. -/
theorem ccMTr_diamond {D : DefSet Pid Var Expr BExpr RecVar}
    {c c₁ c₂ : Choreography Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {tl₁ tl₂ : List (TransitionLabel Pid Val)}
    (h₁ : CCMTr eval beval ⟨D, c, s⟩ tl₁ ⟨D, c₁, s₁⟩)
    (h₂ : CCMTr eval beval ⟨D, c, s⟩ tl₂ ⟨D, c₂, s₂⟩) :
    ∃ tl₁' tl₂' c₃ s₃,
      CCMTr eval beval ⟨D, c₁, s₁⟩ tl₁' ⟨D, c₃, s₃⟩ ∧
      CCMTr eval beval ⟨D, c₂, s₂⟩ tl₂' ⟨D, c₃, s₃⟩ ∧
      List.Perm (tl₁ ++ tl₁') (tl₂ ++ tl₂') ∧
      tl₁'.length ≤ tl₂.length ∧
      tl₂'.length ≤ tl₁.length := by
  generalize hcfg₀ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₀ at h₁
  generalize hcfg₁ : (⟨D, c₁, s₁⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at h₁
  induction h₁ generalizing c c₂ s s₂ tl₂ with
  | refl =>
    cases hcfg₀; cases hcfg₁
    exact ⟨tl₂, [], c₂, s₂, h₂, .refl, by simp, Nat.le_refl _, Nat.zero_le _⟩
  | @stepL cfgA t₁ cfgM tl₁_rest cfgB hstep hrest ih =>
    cases hcfg₀; cases hcfg₁
    obtain ⟨DM, cM, sM⟩ := cfgM
    have hDM : DM = D := ccTr_defs_eq hstep
    subst hDM
    obtain ⟨tlM, tl₂a, cM', sM', hmM, hm₂a, hperm₁, hlenM, hlen₂a⟩ := ccMTr_strip hstep h₂
    obtain ⟨tl₁', tl₂b, c₃, s₃, hm₁, hm₂b, hperm₂, hlen₁', hlen₂b⟩ := ih hmM rfl rfl
    refine ⟨tl₁', tl₂a ++ tl₂b, c₃, s₃, hm₁, hm₂a.comp _ hm₂b, ?_, ?_, ?_⟩
    · have h1 : List.Perm ((t₁ :: tl₁_rest) ++ tl₁') (t₁ :: (tlM ++ tl₂b)) :=
        hperm₂.cons t₁
      have h2 : List.Perm ((t₁ :: tlM) ++ tl₂b) ((tl₂ ++ tl₂a) ++ tl₂b) :=
        hperm₁.append_right tl₂b
      rw [List.append_assoc] at h2
      exact h1.trans h2
    · exact le_trans hlen₁' hlenM
    · rw [List.length_append, List.length_cons]
      omega

/-- Confluence of termination: if a configuration reaches `nil` along `tl₁` with state `s₁`,
then every reachable configuration can reach `(D, nil, s₁)` with total trace length equal to
`tl₁.length`. -/
theorem ccMTr_to_nil_of_reach {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s₁ s' : State Pid Var Val}
    {tl₁ tl : List (TransitionLabel Pid Val)}
    (hend : CCMTr eval beval ⟨D, c, s⟩ tl₁ ⟨D, .nil, s₁⟩)
    (hreach : CCMTr eval beval ⟨D, c, s⟩ tl ⟨D, c', s'⟩) :
    ∃ tl', CCMTr eval beval ⟨D, c', s'⟩ tl' ⟨D, .nil, s₁⟩ ∧
      tl.length + tl'.length = tl₁.length := by
  obtain ⟨tl₁', tl', c₃, s₃, hm₁, hm₂, hperm, _, _⟩ := ccMTr_diamond hend hreach
  obtain ⟨htl₁', hcfg₃⟩ := ccMTr_nil_eq hm₁
  subst htl₁'
  cases hcfg₃
  refine ⟨tl', hm₂, ?_⟩
  have hlen := hperm.length_eq
  simp only [List.append_nil, List.length_append] at hlen
  exact hlen.symm

/-- Determinism of final state: any two terminating executions from the same configuration
end in the exact same state. -/
theorem ccMTr_nil_state_unique {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {s s₁ s₂ : State Pid Var Val}
    {tl₁ tl₂ : List (TransitionLabel Pid Val)}
    (h₁ : CCMTr eval beval ⟨D, c, s⟩ tl₁ ⟨D, .nil, s₁⟩)
    (h₂ : CCMTr eval beval ⟨D, c, s⟩ tl₂ ⟨D, .nil, s₂⟩) :
    s₁ = s₂ := by
  obtain ⟨tl', hm', _⟩ := ccMTr_to_nil_of_reach h₁ h₂
  obtain ⟨_, hcfg⟩ := ccMTr_nil_eq hm'
  cases hcfg
  rfl

/-- Strong termination from a single terminating run: if a CC configuration has any execution
to `nil`, then the converse single-step transition relation is accessible (no infinite
executions exist). -/
theorem ccTr_acc_of_terminates {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} {s s₁ : State Pid Var Val}
    {tl₁ : List (TransitionLabel Pid Val)}
    (hend : CCMTr eval beval ⟨D, c, s⟩ tl₁ ⟨D, .nil, s₁⟩) :
    Acc (fun cfg' cfg => ∃ t, CCTr eval beval cfg t cfg') ⟨D, c, s⟩ := by
  suffices ∀ n (c' : Choreography Pid Var Expr BExpr RecVar) (s' : State Pid Var Val)
      (tl : List (TransitionLabel Pid Val)),
      tl.length = n → CCMTr eval beval ⟨D, c', s'⟩ tl ⟨D, .nil, s₁⟩ →
      Acc (fun cfg' cfg => ∃ t, CCTr eval beval cfg t cfg') ⟨D, c', s'⟩ from
    this tl₁.length c s tl₁ rfl hend
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c' s' tl hlen hrun
    refine Acc.intro _ ?_
    rintro ⟨D'', c'', s''⟩ ⟨t, hstep⟩
    have hD'' : D'' = D := ccTr_defs_eq hstep
    subst hD''
    obtain ⟨tl', hrem, hsum⟩ := ccMTr_to_nil_of_reach hrun (LTS.MTr.single _ hstep)
    simp only [List.length_singleton] at hsum
    exact ih tl'.length (by omega) c'' s'' tl' rfl hrem

/-! ## Invariance of `ProgramWF`, Deadlock-Freedom, and Call Unfolding -/

/-- `CCTr` never introduces new used processes. -/
theorem ccTr_usedProcs_subset {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
    ∀ r ∈ c'.usedProcs D, r ∈ c.usedProcs D := by
  induction c generalizing c' s s' with
  | com p e q x c₀ ih =>
    cases h with
    | com =>
      intro r hr; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
    | delayCom _ _ htr =>
      intro r hr
      simp only [Choreography.usedProcs_com, List.mem_cons] at hr ⊢
      rcases hr with rfl | rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih (programWF_of_com hwf) htr r hr))
  | sel p q l c₀ ih =>
    cases h with
    | sel =>
      intro r hr; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
    | delaySel _ _ htr =>
      intro r hr
      simp only [Choreography.usedProcs_sel, List.mem_cons] at hr ⊢
      rcases hr with rfl | rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih (programWF_of_sel hwf) htr r hr))
  | cond p b ca cb iha ihb =>
    cases h with
    | condThen =>
      intro r hr; exact List.mem_cons_of_mem _ (List.mem_append_left _ hr)
    | condElse =>
      intro r hr; exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)
    | delayCond _ ha hb =>
      intro r hr
      simp only [Choreography.usedProcs_cond, List.mem_cons, List.mem_append] at hr ⊢
      rcases hr with rfl | hr | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (iha (programWF_of_cond_left hwf) ha r hr))
      · exact Or.inr (Or.inr (ihb (programWF_of_cond_right hwf) hb r hr))
  | call X =>
    have hX := hwf.2.2 X (.direct (List.mem_singleton_self X))
    cases h with
    | callLast => exact hX.2.2.2.2
    | callStep =>
      intro r hr
      simp only [Choreography.usedProcs_rtCall, Choreography.usedProcs_call,
        List.mem_append] at hr ⊢
      rcases hr with (hr | hr) | hr
      · exact List.mem_of_mem_erase hr
      · exact hr
      · exact hX.2.2.2.2 r hr
  | rtCall X qs c₀ ih =>
    cases h with
    | rtCallLast =>
      intro r hr; exact List.mem_append_right _ hr
    | rtCallStep =>
      intro r hr
      simp only [Choreography.usedProcs_rtCall, List.mem_append] at hr ⊢
      rcases hr with (hr | hr) | hr
      · exact Or.inl (Or.inl (List.mem_of_mem_erase hr))
      · exact Or.inl (Or.inr hr)
      · exact Or.inr hr
    | delayRTCall _ htr =>
      intro r hr
      simp only [Choreography.usedProcs_rtCall, List.mem_append] at hr ⊢
      rcases hr with (hr | hr) | hr
      · exact Or.inl (Or.inl hr)
      · exact Or.inl (Or.inr hr)
      · exact Or.inr (ih (programWF_of_rtCall hwf) htr r hr)
  | nil => cases h

/-- `CCTr` never introduces newly reachable procedures. -/
theorem ccTr_reachableProc {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) {Y : RecVar}
    (hY : ReachableProc D c' Y) : ReachableProc D c Y := by
  refine reachableProc_mono ?_ hY
  clear hY Y
  induction c generalizing c' s s' with
  | com p e q x c₀ ih =>
    cases h with
    | com => intro Z hZ; exact .direct hZ
    | delayCom _ _ htr =>
      intro Z hZ
      exact reachableProc_mono (C₁ := c₀) (C₂ := .com p e q x c₀)
        (fun _ hz => .direct hz) (ih htr Z hZ)
  | sel p q l c₀ ih =>
    cases h with
    | sel => intro Z hZ; exact .direct hZ
    | delaySel _ _ htr =>
      intro Z hZ
      exact reachableProc_mono (C₁ := c₀) (C₂ := .sel p q l c₀)
        (fun _ hz => .direct hz) (ih htr Z hZ)
  | cond p b ca cb iha ihb =>
    cases h with
    | condThen => intro Z hZ; exact .direct (List.mem_append_left _ hZ)
    | condElse => intro Z hZ; exact .direct (List.mem_append_right _ hZ)
    | delayCond _ ha hb =>
      intro Z hZ
      simp only [Choreography.calls_cond, List.mem_append] at hZ
      rcases hZ with hZa | hZb
      · exact reachableProc_mono (C₁ := ca) (C₂ := .cond p b ca cb)
          (fun _ hz => .direct (List.mem_append_left _ hz)) (iha ha Z hZa)
      · exact reachableProc_mono (C₁ := cb) (C₂ := .cond p b ca cb)
          (fun _ hz => .direct (List.mem_append_right _ hz)) (ihb hb Z hZb)
  | call X =>
    cases h with
    | callLast => intro Z hZ; exact .step (.direct (List.mem_singleton_self X)) hZ
    | callStep =>
      intro Z hZ
      simp only [Choreography.calls_rtCall, List.mem_cons] at hZ
      rcases hZ with rfl | hZ
      · exact .direct (List.mem_singleton_self _)
      · exact .step (.direct (List.mem_singleton_self _)) hZ
  | rtCall X qs c₀ ih =>
    cases h with
    | rtCallLast => intro Z hZ; exact .direct (List.mem_cons_of_mem _ hZ)
    | rtCallStep => intro Z hZ; exact .direct hZ
    | delayRTCall _ htr =>
      intro Z hZ
      simp only [Choreography.calls_rtCall, List.mem_cons] at hZ
      rcases hZ with rfl | hZ
      · exact .direct List.mem_cons_self
      · exact reachableProc_mono (C₁ := c₀) (C₂ := .rtCall X qs c₀)
          (fun _ hz => .direct (List.mem_cons_of_mem _ hz)) (ih htr Z hZ)
  | nil => cases h

private theorem ccTr_choreographyWF {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) : c'.WF := by
  induction c generalizing c' s s' with
  | com p e q x c₀ ih =>
    cases h with
    | com => exact hwf.1.2
    | delayCom _ _ htr => exact ⟨hwf.1.1, ih (programWF_of_com hwf) htr⟩
  | sel p q l c₀ ih =>
    cases h with
    | sel => exact hwf.1.2
    | delaySel _ _ htr => exact ⟨hwf.1.1, ih (programWF_of_sel hwf) htr⟩
  | cond p b ca cb iha ihb =>
    cases h with
    | condThen => exact hwf.1.1
    | condElse => exact hwf.1.2
    | delayCond _ ha hb =>
      exact ⟨iha (programWF_of_cond_left hwf) ha, ihb (programWF_of_cond_right hwf) hb⟩
  | call X =>
    have hX := hwf.2.2 X (.direct (List.mem_singleton_self X))
    cases h with
    | callLast => exact hX.1
    | callStep _ _ _ _ _ hne => exact ⟨hne, hX.2.2.1.erase _, hX.1⟩
  | rtCall X qs c₀ ih =>
    cases h with
    | rtCallLast => exact hwf.1.2.2
    | rtCallStep _ _ _ _ _ _ _ hne => exact ⟨hne, hwf.1.2.1.erase _, hwf.1.2.2⟩
    | delayRTCall _ htr => exact ⟨hwf.1.1, hwf.1.2.1, ih (programWF_of_rtCall hwf) htr⟩
  | nil => cases h

private theorem ccTr_rtCallWF {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) : RTCallWF D c' := by
  induction c generalizing c' s s' with
  | com p e q x c₀ ih =>
    cases h with
    | com => exact hwf.2.1
    | delayCom _ _ htr =>
      have hres := ih (programWF_of_com hwf) htr
      exact hres
  | sel p q l c₀ ih =>
    cases h with
    | sel => exact hwf.2.1
    | delaySel _ _ htr =>
      have hres := ih (programWF_of_sel hwf) htr
      exact hres
  | cond p b ca cb iha ihb =>
    cases h with
    | condThen => exact hwf.2.1.1
    | condElse => exact hwf.2.1.2
    | delayCond _ ha hb =>
      exact ⟨iha (programWF_of_cond_left hwf) ha, ihb (programWF_of_cond_right hwf) hb⟩
  | call X =>
    have hX := hwf.2.2 X (.direct (List.mem_singleton_self X))
    cases h with
    | callLast => exact rtCallWF_of_noRTCall hX.2.2.2.1
    | callStep =>
      exact ⟨fun _ hq => List.mem_of_mem_erase hq, hX.2.2.2.2,
        rtCallWF_of_noRTCall hX.2.2.2.1⟩
  | rtCall X qs c₀ ih =>
    cases h with
    | rtCallLast => exact hwf.2.1.2.2
    | rtCallStep =>
      exact ⟨fun q hq => hwf.2.1.1 q (List.mem_of_mem_erase hq), hwf.2.1.2.1, hwf.2.1.2.2⟩
    | delayRTCall _ htr =>
      exact ⟨hwf.2.1.1, fun r hr =>
        hwf.2.1.2.1 r (ccTr_usedProcs_subset (programWF_of_rtCall hwf) htr r hr),
        ih (programWF_of_rtCall hwf) htr⟩
  | nil => cases h

/-- `ProgramWF` is preserved by single-step CC transitions. -/
theorem ccTr_programWF {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {t : TransitionLabel Pid Val}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩) :
    ProgramWF ⟨D, c'⟩ :=
  ⟨ccTr_choreographyWF hwf h, ccTr_rtCallWF hwf h,
    fun X hX => hwf.2.2 X (ccTr_reachableProc h hX)⟩

/-- `ProgramWF` is preserved by multistep CC transitions. -/
theorem ccMTr_programWF {D : DefSet Pid Var Expr BExpr RecVar}
    {c c' : Choreography Pid Var Expr BExpr RecVar} {s s' : State Pid Var Val}
    {tl : List (TransitionLabel Pid Val)}
    (hwf : ProgramWF ⟨D, c⟩)
    (h : CCMTr eval beval ⟨D, c, s⟩ tl ⟨D, c', s'⟩) :
    ProgramWF ⟨D, c'⟩ := by
  generalize hcfg₁ : (⟨D, c, s⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₁ at h
  generalize hcfg₂ : (⟨D, c', s'⟩ : CCConfig Pid Var Val Expr BExpr RecVar) = cfg₂ at h
  induction h generalizing c s with
  | refl => cases hcfg₁; cases hcfg₂; exact hwf
  | @stepL cfgA t cfgM tl' cfgB hstep _ ih =>
    cases hcfg₁; cases hcfg₂
    obtain ⟨DM, cM, sM⟩ := cfgM
    have hDM : DM = D := ccTr_defs_eq hstep
    subst hDM
    exact ih (ccTr_programWF hwf hstep) rfl rfl

/-- Deadlock-freedom of CC: every well-formed non-terminated choreography can make a transition. -/
theorem ccTr_exists_of_ne_nil {D : DefSet Pid Var Expr BExpr RecVar}
    {c : Choreography Pid Var Expr BExpr RecVar} (s : State Pid Var Val)
    (hwf : ProgramWF ⟨D, c⟩) (hne : c ≠ .nil) :
    ∃ t c' s', CCTr eval beval ⟨D, c, s⟩ t ⟨D, c', s'⟩ := by
  cases c with
  | com p e q x c₀ => exact ⟨_, _, _, .com D p e q x c₀ s⟩
  | sel p q l c₀ => exact ⟨_, _, _, .sel D p q l c₀ s⟩
  | cond p b c₁ c₂ =>
    cases hb : beval b (s p)
    · exact ⟨_, _, _, .condElse D p b c₁ c₂ s hb⟩
    · exact ⟨_, _, _, .condThen D p b c₁ c₂ s hb⟩
  | call X =>
    have hX := hwf.2.2 X (.direct (List.mem_singleton_self X))
    cases hps : (D X).1 with
    | nil => exact False.elim (hX.2.1 hps)
    | cons p ps =>
      have hp : p ∈ (D X).1 := by rw [hps]; exact List.mem_cons_self
      by_cases he : (D X).1.erase p = []
      · exact ⟨_, _, _, .callLast D X p s hp he⟩
      · exact ⟨_, _, _, .callStep D X p s hp he⟩
  | rtCall X qs c₀ =>
    cases qs with
    | nil => exact False.elim (hwf.1.1 rfl)
    | cons q qs' =>
      have hq : q ∈ q :: qs' := List.mem_cons_self
      by_cases he : (q :: qs').erase q = []
      · exact ⟨_, _, _, .rtCallLast D X (q :: qs') c₀ q s hq he⟩
      · exact ⟨_, _, _, .rtCallStep D X (q :: qs') c₀ q s hq he⟩
  | nil => exact False.elim (hne rfl)

/-- Draining a nonempty runtime call waiting list `qs` reaches the body `c` in `qs.length`
internal steps without modifying the store. -/
theorem ccMTr_rtCall_drain (D : DefSet Pid Var Expr BExpr RecVar) (X : RecVar)
    (qs : List Pid) (c : Choreography Pid Var Expr BExpr RecVar) (s : State Pid Var Val)
    (hne : qs ≠ []) :
    CCMTr eval beval ⟨D, .rtCall X qs c, s⟩ (qs.map .tau) ⟨D, c, s⟩ := by
  induction qs with
  | nil => exact False.elim (hne rfl)
  | cons q rest ih =>
    simp only [List.map_cons]
    cases rest with
    | nil =>
      exact LTS.MTr.single _ (.rtCallLast D X [q] c q s List.mem_cons_self
        (by simp [List.erase_cons_head]))
    | cons q' rest' =>
      have hstep : CCTr eval beval ⟨D, .rtCall X (q :: q' :: rest') c, s⟩ (.tau q)
          ⟨D, .rtCall X (q' :: rest') c, s⟩ := by
        simpa [List.erase_cons_head] using
          CCTr.rtCallStep (eval := eval) (beval := beval) D X (q :: q' :: rest') c q s
            List.mem_cons_self (by simp [List.erase_cons_head])
      exact .stepL hstep (ih (List.cons_ne_nil _ _))

/-- Unfolding `call X` completely reaches `(D X).2` in `(D X).1.length` internal steps
without modifying the store. -/
theorem ccMTr_call_unfold (D : DefSet Pid Var Expr BExpr RecVar) (X : RecVar)
    (s : State Pid Var Val) (hne : (D X).1 ≠ []) :
    CCMTr eval beval ⟨D, .call X, s⟩ ((D X).1.map .tau) ⟨D, (D X).2, s⟩ := by
  cases hps : (D X).1 with
  | nil => exact False.elim (hne hps)
  | cons p rest =>
    have hp : p ∈ (D X).1 := by rw [hps]; exact List.mem_cons_self
    have her : (D X).1.erase p = rest := by rw [hps, List.erase_cons_head]
    cases rest with
    | nil =>
      simpa [hps] using LTS.MTr.single (ccLTS eval beval)
        (.callLast D X p s hp her)
    | cons p' rest' =>
      have hstep : CCTr eval beval ⟨D, .call X, s⟩ (.tau p)
          ⟨D, .rtCall X (p' :: rest') (D X).2, s⟩ := by
        simpa [her] using
          CCTr.callStep (eval := eval) (beval := beval) D X p s hp (by rw [her]; simp)
      exact .stepL hstep (ccMTr_rtCall_drain D X (p' :: rest') (D X).2 s (List.cons_ne_nil _ _))

end Confluence

end Papers.arxiv_2302_14622
