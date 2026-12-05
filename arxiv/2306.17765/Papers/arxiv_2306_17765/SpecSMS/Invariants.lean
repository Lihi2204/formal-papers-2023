module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.SpecSMS.System
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Invariant Preservation for `specSMS`

This module proves that every transition of `specSMS` (`SpecStep`) preserves the global inductive
invariant `SpecInv` (`SpecStep.inv`).

## Main results

* `SpecStep.inv`: every `specSMS` transition preserves `SpecInv`.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section InvariantPreservation

variable {V : Type*}

private theorem nodup_map_fst_eq {l : List (Literal V)} (hnd : (l.map Prod.fst).Nodup)
    {u w : Literal V} (hu : u ∈ l) (hw : w ∈ l) (hfst : u.1 = w.1) : u = w := by
  induction l with
  | nil => simp at hu
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hu hw
    rcases hu with rfl | hu' <;> rcases hw with rfl | hw'
    · rfl
    · exfalso; exact hnd.1 (hfst ▸ List.mem_map.2 ⟨w, hw', rfl⟩)
    · exfalso; exact hnd.1 (hfst.symm ▸ List.mem_map.2 ⟨u, hu', rfl⟩)
    · exact ih hnd.2 hu' hw'

private theorem no_falsify_append_S {I : V → Bool} {V_all : List V} {dbS dbM φ : CNF V}
    {pre suf : JointTrail V} (hwf : TrailWF I V_all dbS dbM (pre ++ suf))
    (hno : ∀ c ∈ φ, ¬ FalsifiesS suf c) (htot : ∀ v ∈ φ.vars, v ∈ varsS suf) :
    (∀ c ∈ φ, ¬ FalsifiesS (pre ++ suf) c) ∧ (∀ v ∈ φ.vars, v ∈ varsS (pre ++ suf)) := by
  refine ⟨fun c hc hF => hno c hc fun x hx => ?_, fun v hv => by
    rw [varsS_append, List.mem_append]
    exact Or.inr (htot v hv)⟩
  have hxV : x.1 ∈ varsS suf := htot x.1 (CNF.mem_vars.2 ⟨c, hc, x.2, hx⟩)
  obtain ⟨u, huS, hufst⟩ := List.mem_map.1 hxV
  have huFull : u ∈ litsS (pre ++ suf) := by
    rw [litsS_append, List.mem_append]; exact Or.inr huS
  have hEq : u = x.negate := nodup_map_fst_eq hwf.nodupS huFull (hF x hx)
    (by simpa [Std.Sat.Literal.negate] using hufst)
  exact hEq ▸ huS

private theorem no_falsify_append_M {I : V → Bool} {V_all : List V} {dbS dbM φ : CNF V}
    {pre suf : JointTrail V} (hwf : TrailWF I V_all dbS dbM (pre ++ suf))
    (hno : ∀ c ∈ φ, ¬ FalsifiesM suf c) (htot : ∀ v ∈ φ.vars, v ∈ varsM suf) :
    (∀ c ∈ φ, ¬ FalsifiesM (pre ++ suf) c) ∧ (∀ v ∈ φ.vars, v ∈ varsM (pre ++ suf)) := by
  refine ⟨fun c hc hF => hno c hc fun x hx => ?_, fun v hv => by
    rw [varsM_append, List.mem_append]
    exact Or.inr (htot v hv)⟩
  have hxV : x.1 ∈ varsM suf := htot x.1 (CNF.mem_vars.2 ⟨c, hc, x.2, hx⟩)
  obtain ⟨u, huM, hufst⟩ := List.mem_map.1 hxV
  have huFull : u ∈ litsM (pre ++ suf) := by
    rw [litsM_append, List.mem_append]; exact Or.inr huM
  have hEq : u = x.negate := nodup_map_fst_eq hwf.nodupM huFull (hF x hx)
    (by simpa [Std.Sat.Literal.negate] using hufst)
  exact hEq ▸ huM

variable [DecidableEq V]

private theorem NormalConflictStep.inv {Φs Φm : CNF V} {I : V → Bool}
    {dbS dbM : CNF V} {T_base : JointTrail V} {log : List (ModDRUPStep V)} {C : Clause V}
    {st' : SpecSMSState V}
    (hI : ValidInterface Φs Φm I)
    (hΦs : ∀ c ∈ Φs, c ∈ dbS) (hΦm : ∀ c ∈ Φm, c ∈ dbM)
    (hdbSV : ∀ c ∈ dbS, ∀ l ∈ c, l.1 ∈ (Φs ++ Φm).vars ∧ (I l.1 = false → l.1 ∈ Φs.vars))
    (hdbMV : ∀ c ∈ dbM, ∀ l ∈ c, l.1 ∈ (Φs ++ Φm).vars ∧ (I l.1 = false → l.1 ∈ Φm.vars))
    (hlocM : ∀ x ∈ varsM T_base, I x = false → x ∈ Φm.vars)
    (hlocS : ∀ x ∈ varsS T_base, I x = false → x ∈ Φs.vars)
    (hπ : ValidModDRUPPrefix Φs Φm I log)
    (hactS : ∀ c ∈ dbS, c ∈ modActiveClauses log .s)
    (hactM : ∀ c ∈ dbM, c ∈ modActiveClauses log .m)
    (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T_base)
    (hnoS : ∀ e ∈ T_base, ∀ l b, e ≠ .decideS l b)
    (hrupC : IsRUP dbM C) (hFC : FalsifiesM T_base C)
    (hstep : NormalConflictStep Φs Φm I dbS dbM T_base log C st') :
    SpecInv Φs Φm I st' := by
  have hspec := resolveInterModM_spec (keep := []) hwf hnoS hπ hactS hactM hrupC
    (fun x hx => Or.inr (hFC x hx)) (fun _ h => by simp at h)
  have hdbV := resolveInterModM_db_vars (C := C) (π := log) hwf hnoS hdbSV hdbMV
  cases hstep with
  | @unsat C_m dbS' dbM' π' hres hmax0 =>
    simp only [hres] at hspec
    obtain ⟨hπ', _, _, _, hactM', hrup', hall⟩ := hspec
    have hnil : C_m = [] := by
      cases hEq : C_m with
      | nil => rfl
      | cons x xs =>
        exfalso
        rcases hall x (hEq ▸ List.mem_cons_self) with h1 | ⟨b, hb⟩
        · simp at h1
        · have hgt : 0 < litLevelM T_base x.negate := by
            have := litLevelM_gt_of_mem_decideM_append (pre := T_base) (suf := [])
              (by simpa using hwf.nodupM) hb
            simpa using this
          have hle := litLevelM_le_maxLevelM (T := T_base) (hEq ▸ List.mem_cons_self)
          omega
    rw [hnil] at hrup'
    exact hπ'.finish_rup_m (hrup'.mono hactM')
  | @backjump C_m dbS' dbM' π' x₀ target hres _ hx₀ _ hnotM hfalse =>
    simp only [hres] at hspec hdbV
    obtain ⟨hπ', hsubS, hsubM, hactS', hactM', hrup', hall⟩ := hspec
    obtain ⟨hdbSV', hdbMV'⟩ := hdbV
    have hCm_vars : ∀ x ∈ C_m,
        x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φm.vars) := by
      intro x hx
      rcases hall x hx with h1 | ⟨b, hb⟩
      · simp at h1
      · have hmem : x.negate ∈ litsM T_base := List.mem_filterMap.2 ⟨.decideM x.negate b, hb, rfl⟩
        have hv : x.1 ∈ varsM T_base := by
          simpa [Std.Sat.Literal.negate] using mem_varsM_of_mem_litsM hmem
        exact ⟨hwf.varsM_sub x.1 hv, hlocM x.1 hv⟩
    have hx₀V := hCm_vars x₀ hx₀
    have hπ'' := hπ'.append_rup (hrup'.mono hactM')
    have hwf_tr : TrailWF I (Φs ++ Φm).vars dbS' (C_m :: dbM') (truncate T_base target) :=
      (hwf.truncate_wf target).mono_db hsubS (fun c hc => List.mem_cons_of_mem _ (hsubM c hc))
    have hlocS_tr : ∀ x ∈ varsS (truncate T_base target), I x = false → x ∈ Φs.vars := by
      intro x hx hIx
      apply hlocS x _ hIx
      rw [← aboveLevel_append_truncate T_base target]
      rw [varsS_append, List.mem_append]
      exact Or.inr hx
    have hlocM_tr : ∀ x ∈ varsM (truncate T_base target), I x = false → x ∈ Φm.vars := by
      intro x hx hIx
      apply hlocM x _ hIx
      rw [← aboveLevel_append_truncate T_base target]
      rw [varsM_append, List.mem_append]
      exact Or.inr hx
    have hwf_new := hwf_tr.cons_propM List.mem_cons_self hx₀ hfalse hx₀V.1 hnotM (fun hIx hxS => by
      have h1 := hx₀V.2 hIx; have h2 := hlocS_tr x₀.1 hxS hIx
      have h3 := hI x₀.1 h2 h1; rw [h3] at hIx; cases hIx)
    refine ⟨fun c hc => hsubS c (hΦs c hc),
      fun c hc => List.mem_cons_of_mem _ (hsubM c (hΦm c hc)),
      hdbSV',
      fun c hc => by cases hc with | head => exact hCm_vars | tail _ ht => exact hdbMV' c ht,
      ?_, ?_, hπ'', ?_, ?_, hwf_new, ?_⟩
    · intro x hx hIx
      rw [varsM_cons_propM, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hx₀V.2 hIx
      · exact hlocM_tr x hx' hIx
    · intro x hx hIx
      cases hIx₀ : I x₀.1 with
      | false =>
        rw [hIx₀, varsS_cons_propM_false] at hx
        exact hlocS_tr x hx hIx
      | true =>
        rw [hIx₀, varsS_cons_propM_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIx₀] at hIx; cases hIx
        · exact hlocS_tr x hx' hIx
    · intro c hc
      exact modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s c (hactS' c hc)
    · intro c hc
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hc with
      | head => exact Or.inl rfl
      | tail _ ht => exact Or.inr (hactM' c ht)
    · intro e he l b
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · intro h; cases h
      · exact hnoS e (by rw [← aboveLevel_append_truncate T_base target]
                         exact List.mem_append_right _ he') l b

private theorem SpecSConflictStep.inv {Φs Φm : CNF V} {I : V → Bool} {iLen : ℕ}
    {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)} {C : Clause V}
    {st' : SpecSMSState V}
    (hI : ValidInterface Φs Φm I)
    (hΦs : ∀ c ∈ Φs, c ∈ dbS) (hΦm : ∀ c ∈ Φm, c ∈ dbM)
    (hdbSV : ∀ c ∈ dbS, ∀ l ∈ c, l.1 ∈ (Φs ++ Φm).vars ∧ (I l.1 = false → l.1 ∈ Φs.vars))
    (hdbMV : ∀ c ∈ dbM, ∀ l ∈ c, l.1 ∈ (Φs ++ Φm).vars ∧ (I l.1 = false → l.1 ∈ Φm.vars))
    (hlocM : ∀ x ∈ varsM T, I x = false → x ∈ Φm.vars)
    (hlocS : ∀ x ∈ varsS T, I x = false → x ∈ Φs.vars)
    (hπ : ValidModDRUPPrefix Φs Φm I log)
    (hactS : ∀ c ∈ dbS, c ∈ modActiveClauses log .s)
    (hactM : ∀ c ∈ dbM, c ∈ modActiveClauses log .m)
    (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T)
    (hiLen : iLen ≤ T.length)
    (hnoS_base : ∀ e ∈ baseTrail T iLen, ∀ l b, e ≠ .decideS l b)
    (hnoM_ab : ∀ e ∈ aboveBase T iLen, ∀ l b, e ≠ .decideM l b)
    (hquiesc : NoConflictOrUnitM dbM (baseTrail T iLen))
    (hrupC : IsRUP dbS C) (hFC : FalsifiesS T C)
    (hstep : SpecSConflictStep Φs Φm I iLen dbS dbM T log C st') :
    SpecInv Φs Φm I st' := by
  have hsplit := aboveBase_append_baseTrail T iLen
  have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
    rwa [hsplit]
  have hspec := resolveSpecS_spec (I := I) (keep := []) hwf_sp hnoM_ab hπ hactS hactM hrupC
    (fun x hx => Or.inr (by rw [hsplit]; exact hFC x hx)) (fun _ h => by simp at h)
  have hdbV_sp := resolveSpecS_db_vars (I := I) (C := C) (π := log) hwf_sp hdbSV hdbMV
  have hwf_Ti : TrailWF I (Φs ++ Φm).vars dbS dbM (baseTrail T iLen) := hwf_sp.of_append_right
  have hlocM_Ti : ∀ x ∈ varsM (baseTrail T iLen), I x = false → x ∈ Φm.vars := fun x hx =>
    hlocM x (by rw [← hsplit]; rw [varsM_append, List.mem_append]; exact Or.inr hx)
  have hlocS_Ti : ∀ x ∈ varsS (baseTrail T iLen), I x = false → x ∈ Φs.vars := fun x hx =>
    hlocS x (by rw [← hsplit]; rw [varsS_append, List.mem_append]; exact Or.inr hx)
  cases hstep with
  | @refine lit dbS' π' hres =>
    rw [hres] at hspec hdbV_sp
    obtain ⟨hπ', hsubS, hactS', hactM', hIlit, hlitV, hnotTi⟩ := hspec
    have hIneg : I lit.negate.1 = true := by simpa [Std.Sat.Literal.negate] using hIlit
    have hwf_new : TrailWF I (Φs ++ Φm).vars dbS' dbM
        (.decideM lit.negate true :: baseTrail T iLen) := by
      have h1 := (hwf_Ti.mono_db hsubS (fun _ h => h)).cons_decideM (l := lit.negate)
        (by simpa [Std.Sat.Literal.negate] using hlitV)
        (by simpa [Std.Sat.Literal.negate] using hnotTi)
        (fun h => by rw [hIneg] at h; cases h)
      rwa [hIneg] at h1
    refine ⟨fun c hc => hsubS c (hΦs c hc), hΦm, hdbV_sp, hdbMV, ?_, ?_, hπ', hactS', hactM',
      hwf_new, ?_⟩
    · intro x hx hIx
      rw [varsM_cons_decideM, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rw [hIneg] at hIx; cases hIx
      · exact hlocM_Ti x hx' hIx
    · intro x hx hIx
      rw [varsS_cons_decideM_true, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rw [hIneg] at hIx; cases hIx
      · exact hlocS_Ti x hx' hIx
    · intro e he l b
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · intro h; cases h
      · exact hnoS_base e he' l b
  | @backjumpS C'' dbS' π' x₀ target hres _ hx₀ hle _ hnotS hfalse =>
    rw [hres] at hspec hdbV_sp
    obtain ⟨hπ', hsubS, hactS', hactM', hrup'', hall⟩ := hspec
    have hC''_vars : ∀ x ∈ C'',
        x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars) := by
      intro x hx
      have hmemS : x.negate ∈ litsS T := by
        rcases hall x hx with h1 | hTi | ⟨b, hb⟩
        · simp at h1
        · rw [← hsplit]; rw [litsS_append, List.mem_append]; exact Or.inr hTi
        · rw [← hsplit]; rw [litsS_append, List.mem_append]
          exact Or.inl (List.mem_filterMap.2 ⟨.decideS x.negate b, hb, rfl⟩)
      have hv : x.1 ∈ varsS T := by
        simpa [Std.Sat.Literal.negate] using mem_varsS_of_mem_litsS hmemS
      exact ⟨hwf.varsS_sub x.1 hv, hlocS x.1 hv⟩
    have hx₀V := hC''_vars x₀ hx₀
    have hπ'' := hπ'.append_rup (hrup''.mono hactS')
    have hwf_tr : TrailWF I (Φs ++ Φm).vars (C'' :: dbS') dbM (truncate T target) :=
      (hwf.truncate_wf target).mono_db (fun c hc => List.mem_cons_of_mem _ (hsubS c hc))
        (fun _ h => h)
    have hlocM_tr : ∀ x ∈ varsM (truncate T target), I x = false → x ∈ Φm.vars := fun x hx =>
      hlocM x (by rw [← aboveLevel_append_truncate T target]
                  rw [varsM_append, List.mem_append]
                  exact Or.inr hx)
    have hlocS_tr : ∀ x ∈ varsS (truncate T target), I x = false → x ∈ Φs.vars := fun x hx =>
      hlocS x (by rw [← aboveLevel_append_truncate T target]
                  rw [varsS_append, List.mem_append]
                  exact Or.inr hx)
    have hwf_new := hwf_tr.cons_propS List.mem_cons_self hx₀ hfalse hx₀V.1 hnotS (fun hIx hxM => by
      have h1 := hx₀V.2 hIx; have h2 := hlocM_tr x₀.1 hxM hIx
      have h3 := hI x₀.1 h1 h2; rw [h3] at hIx; cases hIx)
    obtain ⟨hiTr, hbaseTr, habTr⟩ := baseTrail_truncate hiLen hle
    refine ⟨fun c hc => List.mem_cons_of_mem _ (hsubS c (hΦs c hc)), hΦm,
      fun c hc => by cases hc with | head => exact hC''_vars | tail _ ht => exact hdbV_sp c ht,
      hdbMV, ?_, ?_, hπ'', ?_, ?_, hwf_new, ?_⟩
    · intro x hx hIx
      cases hIx₀ : I x₀.1 with
      | false =>
        rw [hIx₀, varsM_cons_propS_false] at hx
        exact hlocM_tr x hx hIx
      | true =>
        rw [hIx₀, varsM_cons_propS_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIx₀] at hIx; cases hIx
        · exact hlocM_tr x hx' hIx
    · intro x hx hIx
      rw [varsS_cons_propS, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hx₀V.2 hIx
      · exact hlocS_tr x hx' hIx
    · intro c hc
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hc with
      | head => exact Or.inl rfl
      | tail _ ht => exact Or.inr (hactS' c ht)
    · intro c hc
      exact modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .m c (hactM' c hc)
    · refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · rw [baseTrail_cons hiTr, hbaseTr]; exact hnoS_base
      · rw [aboveBase_cons hiTr]
        intro e he l b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact hnoM_ab e (habTr e he') l b
      · rw [baseTrail_cons hiTr, hbaseTr]; exact hquiesc
  | @exitNormal C'' dbS' π' st' hres hle hnorm =>
    rw [hres] at hspec hdbV_sp
    obtain ⟨hπ', hsubS, hactS', hactM', hrup'', hall⟩ := hspec
    have hFTi : FalsifiesS (baseTrail T iLen) C'' := by
      intro x hx
      rcases hall x hx with h1 | hTi | ⟨b, hb⟩
      · simp at h1
      · exact hTi
      · exfalso
        have hgt := litLevelS_gt_of_mem_decideS_append (suf := baseTrail T iLen)
          (by rw [hsplit]; exact hwf.nodupS) hb
        rw [hsplit] at hgt
        have hmx := litLevelS_le_maxLevelS (T := T) hx
        omega
    have hwf_Ti' : TrailWF I (Φs ++ Φm).vars dbS' dbM (baseTrail T iLen) :=
      hwf_Ti.mono_db hsubS (fun _ h => h)
    have hwf_Ti'_nil : TrailWF I (Φs ++ Φm).vars dbS' dbM (baseTrail T iLen ++ []) := by
      simpa using hwf_Ti'
    set C_if := analyzeFinalS (baseTrail T iLen) C''
    have hCif_rup : IsRUP dbS' C_if := analyzeFinalS_isRUP hwf_Ti'_nil hrup''
    obtain ⟨hCif_I, hCif_FM⟩ := analyzeFinalS_interface_of_noDecS hwf_Ti' hnoS_base hFTi
    have hCif_V : ∀ x ∈ C_if, x.1 ∈ (Φs ++ Φm).vars := fun x hx => by
      have hv : x.1 ∈ varsM (baseTrail T iLen) := by
        simpa [Std.Sat.Literal.negate] using mem_varsM_of_mem_litsM (hCif_FM x hx)
      exact hwf_Ti'.varsM_sub x.1 hv
    have hπ1 := hπ'.append_rup (hCif_rup.mono hactS')
    have hCif_actS : C_if ∈ modActiveClauses (π' ++ [.rup .s C_if]) .s := by
      rw [modActiveClauses_append_singleton]; simp
    have hπ2 : ValidModDRUPPrefix Φs Φm I (π' ++ [.rup .s C_if, .cp .s .m C_if]) := by
      have hEq : π' ++ [.rup .s C_if, .cp .s .m C_if] =
          (π' ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq]; exact hπ1.append_cp hCif_actS hCif_I
    have hactS2 : ∀ c ∈ C_if :: dbS',
        c ∈ modActiveClauses (π' ++ [.rup .s C_if, .cp .s .m C_if]) .s := by
      intro c hc
      have hEq : π' ++ [.rup .s C_if, .cp .s .m C_if] =
          (π' ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq]
      refine modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s c ?_
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hc with | head => exact Or.inl rfl | tail _ ht => exact Or.inr (hactS' c ht)
    have hactM2 : ∀ c ∈ C_if :: dbM,
        c ∈ modActiveClauses (π' ++ [.rup .s C_if, .cp .s .m C_if]) .m := by
      intro c hc
      have hEq : π' ++ [.rup .s C_if, .cp .s .m C_if] =
          (π' ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq, modActiveClauses_append_singleton]
      simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
      cases hc with
      | head => exact Or.inl rfl
      | tail _ ht =>
        exact Or.inr (modActiveClauses_mono_of_append_noDel
          (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .m c (hactM' c ht))
    exact hnorm.inv hI
      (fun c hc => List.mem_cons_of_mem _ (hsubS c (hΦs c hc)))
      (fun c hc => List.mem_cons_of_mem _ (hΦm c hc))
      (fun c hc => by
        cases hc with
        | head => exact fun x hx => ⟨hCif_V x hx, fun h => by rw [hCif_I x hx] at h; cases h⟩
        | tail _ ht => exact hdbV_sp c ht)
      (fun c hc => by
        cases hc with
        | head => exact fun x hx => ⟨hCif_V x hx, fun h => by rw [hCif_I x hx] at h; cases h⟩
        | tail _ ht => exact hdbMV c ht)
      hlocM_Ti hlocS_Ti hπ2 hactS2 hactM2
      (hwf_Ti'.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h))
      hnoS_base (isRUP_of_mem List.mem_cons_self) hCif_FM

/-- Every `specSMS` transition preserves `SpecInv`. -/
theorem SpecStep.inv {Φs Φm : CNF V} {I : V → Bool} {st st' : SpecSMSState V}
    (hI : ValidInterface Φs Φm I) (hinv : SpecInv Φs Φm I st)
    (hstep : SpecStep Φs Φm I st st') : SpecInv Φs Φm I st' := by
  cases hstep with
  | @propM mode dbS dbM T log r l hmode hr hlr hnotM hfalse =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hmi⟩ := hinv
    have hlV := hdbMV r hr l hlr
    have hwf' := hwf.cons_propM hr hlr hfalse hlV.1 hnotM (fun hIx hxS => by
      have h1 := hlV.2 hIx; have h2 := hlocS l.1 hxS hIx
      have h3 := hI l.1 h2 h1; rw [h3] at hIx; cases hIx)
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, ?_, ?_, hπ, hactS, hactM, hwf', ?_⟩
    · intro x hx hIx
      rw [varsM_cons_propM, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hlV.2 hIx
      · exact hlocM x hx' hIx
    · intro x hx hIx
      cases hIl : I l.1 with
      | false =>
        rw [hIl, varsS_cons_propM_false] at hx
        exact hlocS x hx hIx
      | true =>
        rw [hIl, varsS_cons_propM_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIl] at hIx; cases hIx
        · exact hlocS x hx' hIx
    · rcases hmode with rfl | ⟨i, rfl⟩ | ⟨i, m, rfl⟩
      · intro e he l' b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact hmi e he' l' b
      · obtain ⟨hi, h1, h2, h3⟩ := hmi
        refine ⟨by simp; omega, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hi]; exact h1
        · rw [aboveBase_cons hi]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h2 e he' l' b
        · rw [baseTrail_cons hi]; exact h3
      · obtain ⟨him, hmT, h1, h2, h3, h4, h5, h6⟩ := hmi
        have hiT : i ≤ T.length := Nat.le_trans him hmT
        refine ⟨him, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hiT]; exact h1
        · rw [baseTrail_cons hmT]; exact h2
        · rw [aboveBase_cons hmT]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h3 e he' l' b
        · rw [aboveBase_cons hmT]
          intro e he l' r' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h4 e he' l' r' b
        · rw [baseTrail_cons hmT]; exact h5
        · rw [baseTrail_cons hmT]; exact h6
  | @propS mode dbS dbM T log r l hmode hr hlr hnotS hfalse =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hmi⟩ := hinv
    have hlV := hdbSV r hr l hlr
    have hwf' := hwf.cons_propS hr hlr hfalse hlV.1 hnotS (fun hIx hxM => by
      have h1 := hlV.2 hIx; have h2 := hlocM l.1 hxM hIx
      have h3 := hI l.1 h1 h2; rw [h3] at hIx; cases hIx)
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, ?_, ?_, hπ, hactS, hactM, hwf', ?_⟩
    · intro x hx hIx
      cases hIl : I l.1 with
      | false =>
        rw [hIl, varsM_cons_propS_false] at hx
        exact hlocM x hx hIx
      | true =>
        rw [hIl, varsM_cons_propS_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIl] at hIx; cases hIx
        · exact hlocM x hx' hIx
    · intro x hx hIx
      rw [varsS_cons_propS, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hlV.2 hIx
      · exact hlocS x hx' hIx
    · rcases hmode with rfl | ⟨i, rfl⟩ | ⟨n, rfl⟩
      · intro e he l' b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact hmi e he' l' b
      · obtain ⟨hi, h1, h2, h3⟩ := hmi
        refine ⟨by simp; omega, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hi]; exact h1
        · rw [aboveBase_cons hi]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h2 e he' l' b
        · rw [baseTrail_cons hi]; exact h3
      · obtain ⟨hn, h1, h2, h3, h4, h5⟩ := hmi
        refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hn]; exact h1
        · rw [aboveBase_cons hn]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h2 e he' l' b
        · rw [aboveBase_cons hn]
          intro e he l' r' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h3 e he' l' r' b
        · rw [baseTrail_cons hn]; exact h4
        · rw [baseTrail_cons hn]; exact h5
  | @decideM mode dbS dbM T log l hmode hlV hloc hnotM =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hmi⟩ := hinv
    have hwf' := hwf.cons_decideM hlV hnotM (fun hIx hxS => by
      have h1 := hloc hIx; have h2 := hlocS l.1 hxS hIx
      have h3 := hI l.1 h2 h1; rw [h3] at hIx; cases hIx)
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, ?_, ?_, hπ, hactS, hactM, hwf', ?_⟩
    · intro x hx hIx
      rw [varsM_cons_decideM, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hloc hIx
      · exact hlocM x hx' hIx
    · intro x hx hIx
      cases hIl : I l.1 with
      | false =>
        rw [hIl, varsS_cons_decideM_false] at hx
        exact hlocS x hx hIx
      | true =>
        rw [hIl, varsS_cons_decideM_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIl] at hIx; cases hIx
        · exact hlocS x hx' hIx
    · rcases hmode with rfl | ⟨i, m, rfl⟩
      · intro e he l' b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact hmi e he' l' b
      · obtain ⟨him, hmT, h1, h2, h3, h4, h5, h6⟩ := hmi
        have hiT : i ≤ T.length := Nat.le_trans him hmT
        refine ⟨him, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hiT]; exact h1
        · rw [baseTrail_cons hmT]; exact h2
        · rw [aboveBase_cons hmT]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h3 e he' l' b
        · rw [aboveBase_cons hmT]
          intro e he l' r' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h4 e he' l' r' b
        · rw [baseTrail_cons hmT]; exact h5
        · rw [baseTrail_cons hmT]; exact h6
  | @decideS mode dbS dbM T log l hmode hlV hloc hnotS =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hmi⟩ := hinv
    have hwf' := hwf.cons_decideS hlV hnotS (fun hIx hxM => by
      have h1 := hloc hIx; have h2 := hlocM l.1 hxM hIx
      have h3 := hI l.1 h1 h2; rw [h3] at hIx; cases hIx)
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, ?_, ?_, hπ, hactS, hactM, hwf', ?_⟩
    · intro x hx hIx
      cases hIl : I l.1 with
      | false =>
        rw [hIl, varsM_cons_decideS_false] at hx
        exact hlocM x hx hIx
      | true =>
        rw [hIl, varsM_cons_decideS_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIl] at hIx; cases hIx
        · exact hlocM x hx' hIx
    · intro x hx hIx
      rw [varsS_cons_decideS, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hloc hIx
      · exact hlocS x hx' hIx
    · rcases hmode with ⟨i, rfl⟩ | ⟨n, rfl⟩
      · obtain ⟨hi, h1, h2, h3⟩ := hmi
        refine ⟨by simp; omega, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hi]; exact h1
        · rw [aboveBase_cons hi]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h2 e he' l' b
        · rw [baseTrail_cons hi]; exact h3
      · obtain ⟨hn, h1, h2, h3, h4, h5⟩ := hmi
        refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [baseTrail_cons hn]; exact h1
        · rw [aboveBase_cons hn]
          intro e he l' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h2 e he' l' b
        · rw [aboveBase_cons hn]
          intro e he l' r' b
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · intro h; cases h
          · exact h3 e he' l' r' b
        · rw [baseTrail_cons hn]; exact h4
        · rw [baseTrail_cons hn]; exact h5
  | speculate hquiesc =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hmi⟩ := hinv
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      Nat.le_refl _, ?_, ?_, ?_⟩
    · rw [baseTrail_self]; exact hmi
    · rw [aboveBase_self]; intro _ h; simp at h
    · rw [baseTrail_self]; exact hquiesc
  | finishM hno htot =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hmi⟩ := hinv
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseTrail_self]; exact hmi
    · rw [aboveBase_self]; intro _ h; simp at h
    · rw [aboveBase_self]; intro _ h; simp at h
    · rw [baseTrail_self]; exact hno
    · rw [baseTrail_self]; exact htot
  | finishS_to_validate hno htot =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hi, h1, h2, _⟩ := hinv
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      hi, Nat.le_refl _, h1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseTrail_self]; exact h2
    · rw [aboveBase_self]; intro _ h; simp at h
    · rw [aboveBase_self]; intro _ h; simp at h
    · rw [baseTrail_self]; exact hno
    · rw [baseTrail_self]; exact htot
  | @finishS_to_sat nLen dbS dbM T log hnoS htotS =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, _, _, _, _,
      hnoM, htotM⟩ := hinv
    have hsplit := aboveBase_append_baseTrail T nLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T nLen ++ baseTrail T nLen) := by
      rwa [hsplit]
    obtain ⟨hnoM', htotM'⟩ := no_falsify_append_M hwf_sp hnoM htotM
    rw [hsplit] at hnoM' htotM'
    exact ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hnoS, htotS, hnoM', htotM'⟩
  | @finishV_to_sat iLen mLen dbS dbM T log hnoM htotM =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, _, _, _, _, _, _,
      hnoS, htotS⟩ := hinv
    have hsplit := aboveBase_append_baseTrail T mLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T mLen ++ baseTrail T mLen) := by
      rwa [hsplit]
    obtain ⟨hnoS', htotS'⟩ := no_falsify_append_S hwf_sp hnoS htotS
    rw [hsplit] at hnoS' htotS'
    exact ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hnoS', htotS', hnoM, htotM⟩
  | conflictNormalM hc hF hnorm =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hnoS⟩ := hinv
    exact hnorm.inv hI hΦs hΦm hdbSV hdbMV hlocM hlocS hπ hactS hactM hwf hnoS
      (isRUP_of_mem hc) hF
  | @conflictNormalS dbS dbM T log c st' hc hF hnorm =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf, hnoS⟩ := hinv
    have hwf_nil : TrailWF I (Φs ++ Φm).vars dbS dbM (T ++ []) := by simpa using hwf
    set C_if := analyzeFinalS T c
    have hCif_rup : IsRUP dbS C_if := analyzeFinalS_isRUP hwf_nil (isRUP_of_mem hc)
    obtain ⟨hCif_I, hCif_FM⟩ := analyzeFinalS_interface_of_noDecS hwf hnoS hF
    have hCif_V : ∀ x ∈ C_if, x.1 ∈ (Φs ++ Φm).vars := fun x hx => by
      have hv : x.1 ∈ varsM T := by
        simpa [Std.Sat.Literal.negate] using mem_varsM_of_mem_litsM (hCif_FM x hx)
      exact hwf.varsM_sub x.1 hv
    have hπ1 := hπ.append_rup (hCif_rup.mono hactS)
    have hact1 : C_if ∈ modActiveClauses (log ++ [.rup .s C_if]) .s := by
      rw [modActiveClauses_append_singleton]; simp
    have hπ2 : ValidModDRUPPrefix Φs Φm I (log ++ [.rup .s C_if, .cp .s .m C_if]) := by
      have hEq : log ++ [.rup .s C_if, .cp .s .m C_if] =
          (log ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq]; exact hπ1.append_cp hact1 hCif_I
    have hactS2 : ∀ d ∈ C_if :: dbS,
        d ∈ modActiveClauses (log ++ [.rup .s C_if, .cp .s .m C_if]) .s := by
      intro d hd
      have hEq : log ++ [.rup .s C_if, .cp .s .m C_if] =
          (log ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq]
      refine modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s d ?_
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hd with | head => exact Or.inl rfl | tail _ ht => exact Or.inr (hactS d ht)
    have hactM2 : ∀ d ∈ C_if :: dbM,
        d ∈ modActiveClauses (log ++ [.rup .s C_if, .cp .s .m C_if]) .m := by
      intro d hd
      have hEq : log ++ [.rup .s C_if, .cp .s .m C_if] =
          (log ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq, modActiveClauses_append_singleton]
      simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
      cases hd with
      | head => exact Or.inl rfl
      | tail _ ht =>
        exact Or.inr (modActiveClauses_mono_of_append_noDel
          (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .m d (hactM d ht))
    exact hnorm.inv hI
      (fun d hd => List.mem_cons_of_mem _ (hΦs d hd))
      (fun d hd => List.mem_cons_of_mem _ (hΦm d hd))
      (fun d hd => by
        cases hd with
        | head => exact fun x hx => ⟨hCif_V x hx, fun h => by rw [hCif_I x hx] at h; cases h⟩
        | tail _ ht => exact hdbSV d ht)
      (fun d hd => by
        cases hd with
        | head => exact fun x hx => ⟨hCif_V x hx, fun h => by rw [hCif_I x hx] at h; cases h⟩
        | tail _ ht => exact hdbMV d ht)
      hlocM hlocS hπ2 hactS2 hactM2
      (hwf.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h))
      hnoS (isRUP_of_mem List.mem_cons_self) hCif_FM
  | conflictSpecS hc hF hsp =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      hi, hnoS, hnoM, hq⟩ := hinv
    exact hsp.inv hI hΦs hΦm hdbSV hdbMV hlocM hlocS hπ hactS hactM hwf hi hnoS hnoM hq
      (isRUP_of_mem hc) hF
  | @conflictSpecM_refine iLen dbS dbM T log c x hc hF _ hx hIx hnotTi =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      hi, hnoS, _, _⟩ := hinv
    have hsplit := aboveBase_append_baseTrail T iLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
      rwa [hsplit]
    have hxV : x.1 ∈ (Φs ++ Φm).vars :=
      analyzeFinalM_vars_pred hwf_sp (fun d hd l hl => (hdbMV d hd l hl).1)
        (fun l hl => (hdbMV c hc l hl).1) x hx
    have hwf_Ti := hwf_sp.of_append_right
    have hwf_new : TrailWF I (Φs ++ Φm).vars dbS dbM (.decideM x true :: baseTrail T iLen) := by
      have h1 := hwf_Ti.cons_decideM hxV hnotTi (fun h => by rw [hIx] at h; cases h)
      rwa [hIx] at h1
    have hlocM_Ti : ∀ v ∈ varsM (baseTrail T iLen), I v = false → v ∈ Φm.vars := fun v hv =>
      hlocM v (by rw [← hsplit]; rw [varsM_append, List.mem_append]; exact Or.inr hv)
    have hlocS_Ti : ∀ v ∈ varsS (baseTrail T iLen), I v = false → v ∈ Φs.vars := fun v hv =>
      hlocS v (by rw [← hsplit]; rw [varsS_append, List.mem_append]; exact Or.inr hv)
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, ?_, ?_, hπ, hactS, hactM, hwf_new, ?_⟩
    · intro v hv hIv
      rw [varsM_cons_decideM, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rw [hIx] at hIv; cases hIv
      · exact hlocM_Ti v hv' hIv
    · intro v hv hIv
      rw [varsS_cons_decideM_true, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rw [hIx] at hIv; cases hIv
      · exact hlocS_Ti v hv' hIv
    · intro e he l b
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · intro h; cases h
      · exact hnoS e he' l b
  | @conflictSpecM_copy iLen dbS dbM T log c st' hc hF hallI hsp =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      hi, hnoS, hnoM, hq⟩ := hinv
    have hsplit := aboveBase_append_baseTrail T iLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
      rwa [hsplit]
    set C' := analyzeFinalM (aboveBase T iLen) c
    have hC'_rup : IsRUP dbM C' := analyzeFinalM_isRUP hwf_sp (isRUP_of_mem hc)
    obtain ⟨hC'_spec, _⟩ := analyzeFinalM_prefix_spec (keep := []) hwf_sp
      (fun x hx => Or.inr (by rw [hsplit]; exact hF x hx)) (fun _ h => by simp at h)
    have hC'_FS : FalsifiesS T C' := by
      intro x hx
      have hM : x.negate ∈ litsM T := by
        rcases hC'_spec x hx with h1 | hTi | hnp
        · simp at h1
        · rw [← hsplit]; rw [litsM_append, List.mem_append]; exact Or.inr hTi
        · rw [← hsplit]; rw [litsM_append, List.mem_append]
          rcases hnp with ⟨b, hb⟩ | hs | ⟨r, hr⟩
          · exact Or.inl (List.mem_filterMap.2 ⟨.decideM x.negate b, hb, rfl⟩)
          · exact Or.inl (List.mem_filterMap.2 ⟨.decideS x.negate true, hs, rfl⟩)
          · exact Or.inl (List.mem_filterMap.2 ⟨.propS x.negate r true, hr, rfl⟩)
      exact (hwf.mem_litsM_iff_mem_litsS_of_shared
        (by simpa [Std.Sat.Literal.negate] using hallI x hx)).1 hM
    have hC'_V : ∀ x ∈ C', x.1 ∈ (Φs ++ Φm).vars :=
      analyzeFinalM_vars_pred hwf_sp (fun d hd l hl => (hdbMV d hd l hl).1)
        (fun l hl => (hdbMV c hc l hl).1)
    have hπ1 := hπ.append_rup (hC'_rup.mono hactM)
    have hact1 : C' ∈ modActiveClauses (log ++ [.rup .m C']) .m := by
      rw [modActiveClauses_append_singleton]; simp
    have hπ2 : ValidModDRUPPrefix Φs Φm I (log ++ [.rup .m C', .cp .m .s C']) := by
      have hEq : log ++ [.rup .m C', .cp .m .s C'] = (log ++ [.rup .m C']) ++ [.cp .m .s C'] := by
        simp [List.append_assoc]
      rw [hEq]; exact hπ1.append_cp hact1 hallI
    have hactS2 : ∀ d ∈ C' :: dbS,
        d ∈ modActiveClauses (log ++ [.rup .m C', .cp .m .s C']) .s := by
      intro d hd
      have hEq : log ++ [.rup .m C', .cp .m .s C'] = (log ++ [.rup .m C']) ++ [.cp .m .s C'] := by
        simp [List.append_assoc]
      rw [hEq, modActiveClauses_append_singleton]
      simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
      cases hd with
      | head => exact Or.inl rfl
      | tail _ ht =>
        exact Or.inr (modActiveClauses_mono_of_append_noDel
          (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s d (hactS d ht))
    have hactM2 : ∀ d ∈ dbM, d ∈ modActiveClauses (log ++ [.rup .m C', .cp .m .s C']) .m := by
      intro d hd
      exact modActiveClauses_mono_of_append_noDel
        (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> rfl) .m d (hactM d hd)
    exact hsp.inv hI
      (fun d hd => List.mem_cons_of_mem _ (hΦs d hd)) hΦm
      (fun d hd => by
        cases hd with
        | head => exact fun x hx => ⟨hC'_V x hx, fun h => by rw [hallI x hx] at h; cases h⟩
        | tail _ ht => exact hdbSV d ht)
      hdbMV hlocM hlocS hπ2 hactS2 hactM2
      (hwf.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))
      hi hnoS hnoM hq (isRUP_of_mem List.mem_cons_self) hC'_FS
  | @conflictValidate_backjumpV iLen mLen dbS dbM T log c x₀ target hc hF _ hx₀ hle _
      hnotM hfalse =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      him, hmT, h1, h2, h3, h4, h5, h6⟩ := hinv
    have hsplitM := aboveBase_append_baseTrail T mLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T mLen ++ baseTrail T mLen) := by
      rwa [hsplitM]
    set C₁ := analyzeFinalM (aboveBase T mLen) c
    have hC₁_rup : IsRUP dbM C₁ := analyzeFinalM_isRUP hwf_sp (isRUP_of_mem hc)
    obtain ⟨hC₁_spec, _⟩ := analyzeFinalM_prefix_spec (keep := []) hwf_sp
      (fun x hx => Or.inr (by rw [hsplitM]; exact hF x hx)) (fun _ h => by simp at h)
    have hC₁_vars : ∀ x ∈ C₁, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φm.vars) := by
      intro x hx
      have hM : x.negate ∈ litsM T := by
        rcases hC₁_spec x hx with h0 | hTM | hnp
        · simp at h0
        · rw [← hsplitM]
          rw [litsM_append, List.mem_append]
          exact Or.inr hTM
        · rw [← hsplitM]; rw [litsM_append, List.mem_append]
          rcases hnp with ⟨b, hb⟩ | hs | ⟨r, hr⟩
          · exact Or.inl (List.mem_filterMap.2 ⟨.decideM x.negate b, hb, rfl⟩)
          · exact absurd rfl (h3 _ hs _ true)
          · exact absurd rfl (h4 _ hr _ r true)
      have hv : x.1 ∈ varsM T := by simpa [Std.Sat.Literal.negate] using mem_varsM_of_mem_litsM hM
      exact ⟨hwf.varsM_sub x.1 hv, hlocM x.1 hv⟩
    have hx₀V := hC₁_vars x₀ hx₀
    have hπ' := hπ.append_rup (hC₁_rup.mono hactM)
    have hwf_tr : TrailWF I (Φs ++ Φm).vars dbS (C₁ :: dbM) (truncate T target) :=
      (hwf.truncate_wf target).mono_db (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
    have hlocM_tr : ∀ x ∈ varsM (truncate T target), I x = false → x ∈ Φm.vars := fun x hx =>
      hlocM x (by rw [← aboveLevel_append_truncate T target]
                  rw [varsM_append, List.mem_append]
                  exact Or.inr hx)
    have hlocS_tr : ∀ x ∈ varsS (truncate T target), I x = false → x ∈ Φs.vars := fun x hx =>
      hlocS x (by rw [← aboveLevel_append_truncate T target]
                  rw [varsS_append, List.mem_append]
                  exact Or.inr hx)
    have hwf_new := hwf_tr.cons_propM List.mem_cons_self hx₀ hfalse hx₀V.1 hnotM (fun hIx hxS => by
      have ha := hx₀V.2 hIx; have hb := hlocS_tr x₀.1 hxS hIx
      have h3' := hI x₀.1 hb ha; rw [h3'] at hIx; cases hIx)
    obtain ⟨hmTr, hbaseM, habM⟩ := baseTrail_truncate hmT hle
    have hiTr : iLen ≤ (truncate T target).length := Nat.le_trans him hmTr
    have hbaseI : baseTrail (truncate T target) iLen = baseTrail T iLen := by
      rw [← baseTrail_baseTrail him hmTr, hbaseM, baseTrail_baseTrail him hmT]
    refine ⟨hΦs, fun d hd => List.mem_cons_of_mem _ (hΦm d hd), hdbSV,
      fun d hd => by cases hd with | head => exact hC₁_vars | tail _ ht => exact hdbMV d ht,
      ?_, ?_, hπ', ?_, ?_, hwf_new, ?_⟩
    · intro x hx hIx
      rw [varsM_cons_propM, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hx₀V.2 hIx
      · exact hlocM_tr x hx' hIx
    · intro x hx hIx
      cases hIx₀ : I x₀.1 with
      | false =>
        rw [hIx₀, varsS_cons_propM_false] at hx
        exact hlocS_tr x hx hIx
      | true =>
        rw [hIx₀, varsS_cons_propM_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIx₀] at hIx; cases hIx
        · exact hlocS_tr x hx' hIx
    · intro d hd
      exact modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s d (hactS d hd)
    · intro d hd
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hd with | head => exact Or.inl rfl | tail _ ht => exact Or.inr (hactM d ht)
    · refine ⟨him, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [baseTrail_cons hiTr, hbaseI]; exact h1
      · rw [baseTrail_cons hmTr, hbaseM]; exact h2
      · rw [aboveBase_cons hmTr]
        intro e he l b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact h3 e (habM e he') l b
      · rw [aboveBase_cons hmTr]
        intro e he l r' b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact h4 e (habM e he') l r' b
      · rw [baseTrail_cons hmTr, hbaseM]; exact h5
      · rw [baseTrail_cons hmTr, hbaseM]; exact h6
  | @conflictValidate_refine iLen mLen dbS dbM T log c x hc hF hleM hxC₂ hxnotTi =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      him, hmT, h1, h2, h3, h4, _, _⟩ := hinv
    have hsplitM := aboveBase_append_baseTrail T mLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T mLen ++ baseTrail T mLen) := by
      rwa [hsplitM]
    set C₁ := analyzeFinalM (aboveBase T mLen) c
    obtain ⟨hC₁_spec, _⟩ := analyzeFinalM_prefix_spec (keep := []) hwf_sp
      (fun u hu => Or.inr (by rw [hsplitM]; exact hF u hu)) (fun _ h => by simp at h)
    have hFTM : FalsifiesM (baseTrail T mLen) C₁ := by
      intro u hu
      rcases hC₁_spec u hu with h0 | hTM | hnp
      · simp at h0
      · exact hTM
      · rcases hnp with ⟨b, hb⟩ | hs | ⟨r, hr⟩
        · exfalso
          have hgt := litLevelM_gt_of_mem_decideM_append (suf := baseTrail T mLen)
            (by rw [hsplitM]; exact hwf.nodupM) hb
          rw [hsplitM] at hgt
          have hmx := litLevelM_le_maxLevelM (T := T) hu
          omega
        · exact absurd rfl (h3 _ hs _ true)
        · exact absurd rfl (h4 _ hr _ r true)
    have hwf_TM : TrailWF I (Φs ++ Φm).vars dbS dbM (baseTrail T mLen) := hwf_sp.of_append_right
    have hsplitI := aboveBase_append_baseTrail (baseTrail T mLen) iLen
    have hbaseEq : baseTrail (baseTrail T mLen) iLen = baseTrail T iLen :=
      baseTrail_baseTrail him hmT
    have hwf_MI : TrailWF I (Φs ++ Φm).vars dbS dbM
        (aboveBase (baseTrail T mLen) iLen ++ baseTrail T iLen) := by
      rw [← hbaseEq, hsplitI]; exact hwf_TM
    obtain ⟨hC₂_spec, _⟩ := analyzeFinalM_prefix_spec (keep := []) hwf_MI
      (fun u hu => Or.inr (by rw [← hbaseEq, hsplitI]; exact hFTM u hu)) (fun _ h => by simp at h)
    have hnpX : JointEntry.decideS x.negate true ∈ aboveBase (baseTrail T mLen) iLen ∨
        ∃ r, JointEntry.propS x.negate r true ∈ aboveBase (baseTrail T mLen) iLen := by
      rcases hC₂_spec x hxC₂ with h0 | hTi | hnp
      · simp at h0
      · exact absurd hTi hxnotTi
      · rcases hnp with ⟨b, hb⟩ | hs | ⟨r, hr⟩
        · exact absurd rfl (h2 _ hb _ b)
        · exact Or.inl hs
        · exact Or.inr ⟨r, hr⟩
    have hIx : I x.1 = true := by
      rcases hnpX with hs | ⟨r, hr⟩
      · have hsh := hwf_MI.shared_ok _ (List.mem_append_left _ hs)
        simpa [Std.Sat.Literal.negate] using hsh.symm
      · have hsh := hwf_MI.shared_ok _ (List.mem_append_left _ hr)
        simpa [Std.Sat.Literal.negate] using hsh.symm
    have hxM_ab : x.negate ∈ litsM (aboveBase (baseTrail T mLen) iLen) := by
      rcases hnpX with hs | ⟨r, hr⟩
      · exact List.mem_filterMap.2 ⟨.decideS x.negate true, hs, rfl⟩
      · exact List.mem_filterMap.2 ⟨.propS x.negate r true, hr, rfl⟩
    have hxVars_ab : x.1 ∈ varsM (aboveBase (baseTrail T mLen) iLen) := by
      simpa [Std.Sat.Literal.negate] using mem_varsM_of_mem_litsM hxM_ab
    have hxV : x.1 ∈ (Φs ++ Φm).vars := by
      have hv : x.1 ∈ varsM (aboveBase (baseTrail T mLen) iLen ++ baseTrail T iLen) := by
        have hEq : varsM (aboveBase (baseTrail T mLen) iLen ++ baseTrail T iLen) =
            varsM (aboveBase (baseTrail T mLen) iLen) ++ varsM (baseTrail T iLen) := by
          simp
        rw [hEq]
        exact List.mem_append_left _ hxVars_ab
      exact hwf_MI.varsM_sub x.1 hv
    have hxnotVarsTi : x.1 ∉ varsM (baseTrail T iLen) := by
      have hnd := hwf_MI.nodupM
      have hEq : varsM (aboveBase (baseTrail T mLen) iLen ++ baseTrail T iLen) =
          varsM (aboveBase (baseTrail T mLen) iLen) ++ varsM (baseTrail T iLen) := by
        simp
      rw [hEq, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 x.1 hxVars_ab x.1 hmem rfl
    have hwf_Ti := hwf_MI.of_append_right
    have hwf_new : TrailWF I (Φs ++ Φm).vars dbS dbM (.decideM x true :: baseTrail T iLen) := by
      have h' := hwf_Ti.cons_decideM hxV hxnotVarsTi (fun h => by rw [hIx] at h; cases h)
      rwa [hIx] at h'
    have hsplitTi := aboveBase_append_baseTrail T iLen
    have hlocM_Ti : ∀ v ∈ varsM (baseTrail T iLen), I v = false → v ∈ Φm.vars := fun v hv =>
      hlocM v (by rw [← hsplitTi]; rw [varsM_append, List.mem_append]; exact Or.inr hv)
    have hlocS_Ti : ∀ v ∈ varsS (baseTrail T iLen), I v = false → v ∈ Φs.vars := fun v hv =>
      hlocS v (by rw [← hsplitTi]; rw [varsS_append, List.mem_append]; exact Or.inr hv)
    refine ⟨hΦs, hΦm, hdbSV, hdbMV, ?_, ?_, hπ, hactS, hactM, hwf_new, ?_⟩
    · intro v hv hIv
      rw [varsM_cons_decideM, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rw [hIx] at hIv; cases hIv
      · exact hlocM_Ti v hv' hIv
    · intro v hv hIv
      rw [varsS_cons_decideM_true, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rw [hIx] at hIv; cases hIv
      · exact hlocS_Ti v hv' hIv
    · intro e he l b
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · intro h; cases h
      · exact h1 e he' l b
  | @conflictValidate_exit iLen mLen dbS dbM T log c st' hc hF _ hFTi hnorm =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      him, hmT, h1, _, _, _, _, _⟩ := hinv
    have hsplitM := aboveBase_append_baseTrail T mLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T mLen ++ baseTrail T mLen) := by
      rwa [hsplitM]
    have hC₁_rup : IsRUP dbM (analyzeFinalM (aboveBase T mLen) c) :=
      analyzeFinalM_isRUP hwf_sp (isRUP_of_mem hc)
    have hwf_TM : TrailWF I (Φs ++ Φm).vars dbS dbM (baseTrail T mLen) := hwf_sp.of_append_right
    have hsplitI := aboveBase_append_baseTrail (baseTrail T mLen) iLen
    have hbaseEq : baseTrail (baseTrail T mLen) iLen = baseTrail T iLen :=
      baseTrail_baseTrail him hmT
    have hwf_MI : TrailWF I (Φs ++ Φm).vars dbS dbM
        (aboveBase (baseTrail T mLen) iLen ++ baseTrail T iLen) := by
      rw [← hbaseEq, hsplitI]; exact hwf_TM
    have hC₂_rup : IsRUP dbM (analyzeFinalM (aboveBase (baseTrail T mLen) iLen)
        (analyzeFinalM (aboveBase T mLen) c)) :=
      analyzeFinalM_isRUP hwf_MI hC₁_rup
    have hsplitTi := aboveBase_append_baseTrail T iLen
    have hlocM_Ti : ∀ v ∈ varsM (baseTrail T iLen), I v = false → v ∈ Φm.vars := fun v hv =>
      hlocM v (by rw [← hsplitTi]; rw [varsM_append, List.mem_append]; exact Or.inr hv)
    have hlocS_Ti : ∀ v ∈ varsS (baseTrail T iLen), I v = false → v ∈ Φs.vars := fun v hv =>
      hlocS v (by rw [← hsplitTi]; rw [varsS_append, List.mem_append]; exact Or.inr hv)
    exact hnorm.inv hI hΦs hΦm hdbSV hdbMV hlocM_Ti hlocS_Ti hπ hactS hactM
      hwf_MI.of_append_right h1 hC₂_rup hFTi
  | @conflictFinishS_backjumpS nLen dbS dbM T log c x₀ target hc hF _ hx₀ hle _
      hnotS hfalse =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      hnT, h1, h2, h3, h4, h5⟩ := hinv
    have hsplitN := aboveBase_append_baseTrail T nLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T nLen ++ baseTrail T nLen) := by
      rwa [hsplitN]
    set C₁ := analyzeFinalS (aboveBase T nLen) c
    have hC₁_rup : IsRUP dbS C₁ := analyzeFinalS_isRUP hwf_sp (isRUP_of_mem hc)
    obtain ⟨hC₁_spec, _⟩ := analyzeFinalS_prefix_spec (keep := []) hwf_sp
      (fun x hx => Or.inr (by rw [hsplitN]; exact hF x hx)) (fun _ h => by simp at h)
    have hC₁_vars : ∀ x ∈ C₁, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars) := by
      intro x hx
      have hS : x.negate ∈ litsS T := by
        rcases hC₁_spec x hx with h0 | hTN | hnp
        · simp at h0
        · rw [← hsplitN]
          rw [litsS_append, List.mem_append]
          exact Or.inr hTN
        · rw [← hsplitN]; rw [litsS_append, List.mem_append]
          rcases hnp with ⟨b, hb⟩ | hm | ⟨r, hr⟩
          · exact Or.inl (List.mem_filterMap.2 ⟨.decideS x.negate b, hb, rfl⟩)
          · exact absurd rfl (h2 _ hm _ true)
          · exact absurd rfl (h3 _ hr _ r true)
      have hv : x.1 ∈ varsS T := by simpa [Std.Sat.Literal.negate] using mem_varsS_of_mem_litsS hS
      exact ⟨hwf.varsS_sub x.1 hv, hlocS x.1 hv⟩
    have hx₀V := hC₁_vars x₀ hx₀
    have hπ' := hπ.append_rup (hC₁_rup.mono hactS)
    have hwf_tr : TrailWF I (Φs ++ Φm).vars (C₁ :: dbS) dbM (truncate T target) :=
      (hwf.truncate_wf target).mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
    have hlocM_tr : ∀ x ∈ varsM (truncate T target), I x = false → x ∈ Φm.vars := fun x hx =>
      hlocM x (by rw [← aboveLevel_append_truncate T target]
                  rw [varsM_append, List.mem_append]
                  exact Or.inr hx)
    have hlocS_tr : ∀ x ∈ varsS (truncate T target), I x = false → x ∈ Φs.vars := fun x hx =>
      hlocS x (by rw [← aboveLevel_append_truncate T target]
                  rw [varsS_append, List.mem_append]
                  exact Or.inr hx)
    have hwf_new := hwf_tr.cons_propS List.mem_cons_self hx₀ hfalse hx₀V.1 hnotS (fun hIx hxM => by
      have ha := hx₀V.2 hIx; have hb := hlocM_tr x₀.1 hxM hIx
      have h3' := hI x₀.1 ha hb; rw [h3'] at hIx; cases hIx)
    obtain ⟨hnTr, hbaseN, habN⟩ := baseTrail_truncate hnT hle
    refine ⟨fun d hd => List.mem_cons_of_mem _ (hΦs d hd), hΦm,
      fun d hd => by cases hd with | head => exact hC₁_vars | tail _ ht => exact hdbSV d ht,
      hdbMV, ?_, ?_, hπ', ?_, ?_, hwf_new, ?_⟩
    · intro x hx hIx
      cases hIx₀ : I x₀.1 with
      | false =>
        rw [hIx₀, varsM_cons_propS_false] at hx
        exact hlocM_tr x hx hIx
      | true =>
        rw [hIx₀, varsM_cons_propS_true, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · rw [hIx₀] at hIx; cases hIx
        · exact hlocM_tr x hx' hIx
    · intro x hx hIx
      rw [varsS_cons_propS, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hx₀V.2 hIx
      · exact hlocS_tr x hx' hIx
    · intro d hd
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hd with | head => exact Or.inl rfl | tail _ ht => exact Or.inr (hactS d ht)
    · intro d hd
      exact modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .m d (hactM d hd)
    · refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [baseTrail_cons hnTr, hbaseN]; exact h1
      · rw [aboveBase_cons hnTr]
        intro e he l b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact h2 e (habN e he') l b
      · rw [aboveBase_cons hnTr]
        intro e he l r' b
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · intro h; cases h
        · exact h3 e (habN e he') l r' b
      · rw [baseTrail_cons hnTr, hbaseN]; exact h4
      · rw [baseTrail_cons hnTr, hbaseN]; exact h5
  | @conflictFinishS_exit nLen dbS dbM T log c st' hc hF hleN hnorm =>
    obtain ⟨hΦs, hΦm, hdbSV, hdbMV, hlocM, hlocS, hπ, hactS, hactM, hwf,
      hnT, h1, h2, h3, _, _⟩ := hinv
    have hsplitN := aboveBase_append_baseTrail T nLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T nLen ++ baseTrail T nLen) := by
      rwa [hsplitN]
    set C₁ := analyzeFinalS (aboveBase T nLen) c
    have hC₁_rup : IsRUP dbS C₁ := analyzeFinalS_isRUP hwf_sp (isRUP_of_mem hc)
    obtain ⟨hC₁_spec, _⟩ := analyzeFinalS_prefix_spec (keep := []) hwf_sp
      (fun u hu => Or.inr (by rw [hsplitN]; exact hF u hu)) (fun _ h => by simp at h)
    have hFTN : FalsifiesS (baseTrail T nLen) C₁ := by
      intro u hu
      rcases hC₁_spec u hu with h0 | hTN | hnp
      · simp at h0
      · exact hTN
      · rcases hnp with ⟨b, hb⟩ | hm | ⟨r, hr⟩
        · exfalso
          have hgt := litLevelS_gt_of_mem_decideS_append (suf := baseTrail T nLen)
            (by rw [hsplitN]; exact hwf.nodupS) hb
          rw [hsplitN] at hgt
          have hmx := litLevelS_le_maxLevelS (T := T) hu
          omega
        · exact absurd rfl (h2 _ hm _ true)
        · exact absurd rfl (h3 _ hr _ r true)
    have hwf_TN : TrailWF I (Φs ++ Φm).vars dbS dbM (baseTrail T nLen) := hwf_sp.of_append_right
    have hwf_TN_nil : TrailWF I (Φs ++ Φm).vars dbS dbM (baseTrail T nLen ++ []) := by
      simpa using hwf_TN
    set C_if := analyzeFinalS (baseTrail T nLen) C₁
    have hCif_rup : IsRUP dbS C_if := analyzeFinalS_isRUP hwf_TN_nil hC₁_rup
    obtain ⟨hCif_I, hCif_FM⟩ := analyzeFinalS_interface_of_noDecS hwf_TN h1 hFTN
    have hCif_V : ∀ x ∈ C_if, x.1 ∈ (Φs ++ Φm).vars := fun x hx => by
      have hv : x.1 ∈ varsM (baseTrail T nLen) := by
        simpa [Std.Sat.Literal.negate] using mem_varsM_of_mem_litsM (hCif_FM x hx)
      exact hwf_TN.varsM_sub x.1 hv
    have hπ1 := hπ.append_rup (hCif_rup.mono hactS)
    have hact1 : C_if ∈ modActiveClauses (log ++ [.rup .s C_if]) .s := by
      rw [modActiveClauses_append_singleton]; simp
    have hπ2 : ValidModDRUPPrefix Φs Φm I (log ++ [.rup .s C_if, .cp .s .m C_if]) := by
      have hEq : log ++ [.rup .s C_if, .cp .s .m C_if] =
          (log ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq]; exact hπ1.append_cp hact1 hCif_I
    have hactS2 : ∀ d ∈ C_if :: dbS,
        d ∈ modActiveClauses (log ++ [.rup .s C_if, .cp .s .m C_if]) .s := by
      intro d hd
      have hEq : log ++ [.rup .s C_if, .cp .s .m C_if] =
          (log ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq]
      refine modActiveClauses_mono_of_append_noDel
        (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s d ?_
      rw [modActiveClauses_append_singleton]
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons]
      cases hd with | head => exact Or.inl rfl | tail _ ht => exact Or.inr (hactS d ht)
    have hactM2 : ∀ d ∈ C_if :: dbM,
        d ∈ modActiveClauses (log ++ [.rup .s C_if, .cp .s .m C_if]) .m := by
      intro d hd
      have hEq : log ++ [.rup .s C_if, .cp .s .m C_if] =
          (log ++ [.rup .s C_if]) ++ [.cp .s .m C_if] := by simp [List.append_assoc]
      rw [hEq, modActiveClauses_append_singleton]
      simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
      cases hd with
      | head => exact Or.inl rfl
      | tail _ ht =>
        exact Or.inr (modActiveClauses_mono_of_append_noDel
          (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .m d (hactM d ht))
    have hlocM_TN : ∀ v ∈ varsM (baseTrail T nLen), I v = false → v ∈ Φm.vars := fun v hv =>
      hlocM v (by rw [← hsplitN]; rw [varsM_append, List.mem_append]; exact Or.inr hv)
    have hlocS_TN : ∀ v ∈ varsS (baseTrail T nLen), I v = false → v ∈ Φs.vars := fun v hv =>
      hlocS v (by rw [← hsplitN]; rw [varsS_append, List.mem_append]; exact Or.inr hv)
    exact hnorm.inv hI
      (fun d hd => List.mem_cons_of_mem _ (hΦs d hd))
      (fun d hd => List.mem_cons_of_mem _ (hΦm d hd))
      (fun d hd => by
        cases hd with
        | head => exact fun x hx => ⟨hCif_V x hx, fun h => by rw [hCif_I x hx] at h; cases h⟩
        | tail _ ht => exact hdbSV d ht)
      (fun d hd => by
        cases hd with
        | head => exact fun x hx => ⟨hCif_V x hx, fun h => by rw [hCif_I x hx] at h; cases h⟩
        | tail _ ht => exact hdbMV d ht)
      hlocM_TN hlocS_TN hπ2 hactS2 hactM2
      (hwf_TN.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h))
      h1 (isRUP_of_mem List.mem_cons_self) hCif_FM

end InvariantPreservation

end Papers.arxiv_2306_17765
