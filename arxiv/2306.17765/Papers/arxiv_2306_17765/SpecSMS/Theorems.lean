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

public import Papers.arxiv_2306_17765.SpecSMS.Termination
public import Papers.arxiv_2306_17765.Interpolation
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Soundness, Progress, Proof Generation, Interpolation, and Solver Callbacks for `specSMS`

This module proves the main soundness, completeness, modular DRUP proof-generation, and
end-to-end interpolation theorems for `specSMS` (*Speculative SAT Modulo SAT*, `arXiv:2306.17765`),
together with the Section 5 (`sec:api`) solver callback guidance API (`NextSplit` / `isFixed`).

## Main definitions

* `isFixed`, `NextSplit`, `GuidedStep`: Section 5 (`sec:api`, `main.tex:854-910`) callback guidance
  interface allowing users to control speculation switches and decision variables.
* `example5NextSplit`, `example6NextSplit`: the two callback guidance strategies from Section 5
  (`main.tex:882, 903-907`).

## Main results

* `SpecInv.exists_step`: progress — every non-terminal invariant state admits a `SpecStep`.
* `specsms_reaches_terminal`: every reachable configuration extends to a terminal configuration.
* `SpecInv.sat_sound`, `SpecInv.unsat_sound`: soundness of `⟨F, F⟩` (via `joinTrails`) and `unsat`.
* `theorem_specsms` (**Theorem 1 `thm:specsms`, `main.tex:578-581`**): termination, SAT soundness
  with `joinTrails`, and UNSAT soundness.
* `specsms_produces_modDRUP` (**Theorem 3, `main.tex:657-659`**): on any unsatisfiable modular
  query `Φ_s ∧ Φ_m`, `specSMS` terminates at `unsat` and produces a strict valid modular DRUP
  proof with interface-only copy steps.
* `specsms_produces_interpolant`: end-to-end `specSMS` → Algorithm 2 (`trimModDRUP`) →
  Algorithm 3 (`interpolateModDRUP`) Craig interpolation theorem.
* `guidedStep_sub_specStep`, `guided_specsms_terminates`: callback-guided runs inherit termination,
  soundness, modular DRUP proof generation, and Craig interpolation.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section ProgressAndSoundness

variable {V : Type*} [DecidableEq V]

private theorem exists_normalConflictStep {Φs Φm : CNF V} {I : V → Bool}
    {dbS dbM : CNF V} {T_base : JointTrail V} {log : List (ModDRUPStep V)} {C : Clause V}
    (hπ : ValidModDRUPPrefix Φs Φm I log)
    (hactS : ∀ c ∈ dbS, c ∈ modActiveClauses log .s)
    (hactM : ∀ c ∈ dbM, c ∈ modActiveClauses log .m)
    (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T_base)
    (hnoS : ∀ e ∈ T_base, ∀ l b, e ≠ .decideS l b)
    (hrupC : IsRUP dbM C) (hFC : FalsifiesM T_base C) :
    ∃ st', NormalConflictStep Φs Φm I dbS dbM T_base log C st' := by
  have hspec := resolveInterModM_spec (keep := []) hwf hnoS hπ hactS hactM hrupC
    (fun x hx => Or.inr (hFC x hx)) (fun _ h => by simp at h)
  cases hres : resolveInterModM T_base C dbS dbM log with
  | mk C_m rest1 =>
    rcases rest1 with ⟨dbS', dbM', π'⟩
    simp only [hres] at hspec
    obtain ⟨_, _, _, _, _, _, hall⟩ := hspec
    by_cases hmax : maxLevelM T_base C_m = 0
    · exact ⟨.unsat (π' ++ [.rup .m []]), NormalConflictStep.unsat hres hmax⟩
    · have hpos : 0 < maxLevelM T_base C_m := Nat.pos_of_ne_zero hmax
      have hC_all : ∀ x ∈ C_m, x.negate ∈ litsM (truncate T_base 0) ∨
          ∃ b, JointEntry.decideM x.negate b ∈ aboveLevel T_base 0 := by
        intro x hx
        rcases hall x hx with h1 | ⟨b, hb⟩
        · simp at h1
        · right
          refine ⟨b, ?_⟩
          have h := mem_aboveLevel_of_mem_decideM_append (pre := T_base) (suf := []) hb
          simpa using h
      obtain ⟨x₀, target, hx₀, _, hlt, _, hnotM, hfalse⟩ :=
        exists_asserting_of_allDecM hwf hC_all hpos
      exact ⟨_, NormalConflictStep.backjump hres hpos hx₀ hlt hnotM hfalse⟩

private theorem exists_specSConflictStep {Φs Φm : CNF V} {I : V → Bool} {iLen : ℕ}
    {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)} {C : Clause V}
    (hπ : ValidModDRUPPrefix Φs Φm I log)
    (hactS : ∀ c ∈ dbS, c ∈ modActiveClauses log .s)
    (hactM : ∀ c ∈ dbM, c ∈ modActiveClauses log .m)
    (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T)
    (hiLen : iLen ≤ T.length)
    (hnoS_base : ∀ e ∈ baseTrail T iLen, ∀ l b, e ≠ .decideS l b)
    (hnoM_ab : ∀ e ∈ aboveBase T iLen, ∀ l b, e ≠ .decideM l b)
    (hrupC : IsRUP dbS C) (hFC : FalsifiesS T C) :
    ∃ st', SpecSConflictStep Φs Φm I iLen dbS dbM T log C st' := by
  have hsplit := aboveBase_append_baseTrail T iLen
  have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
    rwa [hsplit]
  have hspec := resolveSpecS_spec (I := I) (keep := []) hwf_sp hnoM_ab hπ hactS hactM hrupC
    (fun x hx => Or.inr (by rw [hsplit]; exact hFC x hx)) (fun _ h => by simp at h)
  cases hres : resolveSpecS I (aboveBase T iLen) (baseTrail T iLen) C dbS log with
  | refine lit dbS' π' =>
    exact ⟨_, SpecSConflictStep.refine hres⟩
  | resolved C'' dbS' π' =>
    rw [hres] at hspec
    obtain ⟨hπ', hsubS, hactS', hactM', hrup'', hall⟩ := hspec
    by_cases hgt : level (baseTrail T iLen) < maxLevelS T C''
    · have hC_all : ∀ x ∈ C'', x.negate ∈ litsS (truncate T (level (baseTrail T iLen))) ∨
          ∃ b, JointEntry.decideS x.negate b ∈ aboveLevel T (level (baseTrail T iLen)) := by
        intro x hx
        rcases hall x hx with h0 | hTi | ⟨b, hb⟩
        · simp at h0
        · exact Or.inl (mem_litsS_truncate_of_mem_baseTrail hiLen hTi)
        · right
          refine ⟨b, ?_⟩
          have h := mem_aboveLevel_of_mem_decideS_append (suf := baseTrail T iLen) hb
          rwa [hsplit] at h
      obtain ⟨x₀, target, hx₀, hle, hlt, _, hnotS, hfalse⟩ :=
        exists_asserting_of_allDecS hwf hC_all hgt
      exact ⟨_, SpecSConflictStep.backjumpS hres hgt hx₀ hle hlt hnotS hfalse⟩
    · have hle : maxLevelS T C'' ≤ level (baseTrail T iLen) := Nat.le_of_not_lt hgt
      have hFTi : FalsifiesS (baseTrail T iLen) C'' := by
        intro x hx
        rcases hall x hx with h0 | hTi | ⟨b, hb⟩
        · simp at h0
        · exact hTi
        · exfalso
          have hltS := litLevelS_gt_of_mem_decideS_append (suf := baseTrail T iLen)
            (by rw [hsplit]; exact hwf.nodupS) hb
          rw [hsplit] at hltS
          have hmx := litLevelS_le_maxLevelS (T := T) hx
          omega
      have hwf_Ti' : TrailWF I (Φs ++ Φm).vars dbS' dbM (baseTrail T iLen) :=
        hwf_sp.of_append_right.mono_db hsubS (fun _ h => h)
      have hwf_Ti'_nil : TrailWF I (Φs ++ Φm).vars dbS' dbM (baseTrail T iLen ++ []) := by
        simpa using hwf_Ti'
      set C_if := analyzeFinalS (baseTrail T iLen) C''
      have hCif_rup : IsRUP dbS' C_if := analyzeFinalS_isRUP hwf_Ti'_nil hrup''
      obtain ⟨hCif_I, hCif_FM⟩ := analyzeFinalS_interface_of_noDecS hwf_Ti' hnoS_base hFTi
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
      obtain ⟨st', hnorm⟩ := exists_normalConflictStep hπ2 hactS2 hactM2
        (hwf_Ti'.mono_db (fun _ h => List.mem_cons_of_mem _ h)
          (fun _ h => List.mem_cons_of_mem _ h))
        hnoS_base (isRUP_of_mem List.mem_cons_self) hCif_FM
      exact ⟨st', SpecSConflictStep.exitNormal hres hle hnorm⟩

/-- **Progress**: every non-terminal configuration satisfying `SpecInv` admits at least one legal
`specSMS` transition (zero deadlocks). -/
theorem SpecInv.exists_step {Φs Φm : CNF V} {I : V → Bool} {st : SpecSMSState V}
    (hinv : SpecInv Φs Φm I st) (hnt : ¬ st.isTerminal) :
    ∃ st', SpecStep Φs Φm I st st' := by
  cases st with
  | unsat _ => exact absurd trivial hnt
  | running mode dbS dbM T log =>
    cases mode with
    | sat => exact absurd trivial hnt
    | normal =>
      obtain ⟨hΦs, hΦm, _, _, _, _, hπ, hactS, hactM, hwf, hnoS⟩ := hinv
      by_cases hconfM : ∃ c ∈ dbM, FalsifiesM T c
      · obtain ⟨c, hc, hF⟩ := hconfM
        obtain ⟨st', hnorm⟩ := exists_normalConflictStep hπ hactS hactM hwf hnoS
          (isRUP_of_mem hc) hF
        exact ⟨st', SpecStep.conflictNormalM hc hF hnorm⟩
      · by_cases htotM : ∀ v ∈ Φm.vars, v ∈ varsM T
        · exact ⟨_, SpecStep.finishM (fun c hc => fun hF => hconfM ⟨c, hΦm c hc, hF⟩) htotM⟩
        · push Not at htotM
          obtain ⟨v, hvΦm, hvnotM⟩ := htotM
          have hvAll : v ∈ (Φs ++ Φm).vars := by
            obtain ⟨c, hc, pol, hlc⟩ := CNF.mem_vars.1 hvΦm
            exact CNF.mem_vars.2 ⟨c, List.mem_append_right _ hc, pol, hlc⟩
          exact ⟨_, SpecStep.decideM (l := (v, true)) (Or.inl rfl) hvAll (fun _ => hvΦm) hvnotM⟩
    | speculate iLen =>
      obtain ⟨hΦs, hΦm, _, _, _, _, hπ, hactS, hactM, hwf, hi, hnoS, hnoM, hquiesc⟩ := hinv
      by_cases hconfM : ∃ c ∈ dbM, FalsifiesM T c
      · obtain ⟨c, hc, hF⟩ := hconfM
        have hsplit := aboveBase_append_baseTrail T iLen
        have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
          rwa [hsplit]
        set C' := analyzeFinalM (aboveBase T iLen) c
        by_cases hallI : ∀ y ∈ C', I y.1 = true
        · have hC'_rup : IsRUP dbM C' := analyzeFinalM_isRUP hwf_sp (isRUP_of_mem hc)
          obtain ⟨hC'_spec, _⟩ := analyzeFinalM_prefix_spec (keep := []) hwf_sp
            (fun x hx => Or.inr (by rw [hsplit]; exact hF x hx)) (fun _ h => by simp at h)
          have hC'_FS : FalsifiesS T C' := by
            intro x hx
            have hM : x.negate ∈ litsM T := by
              rcases hC'_spec x hx with h0 | hTi | hnp
              · simp at h0
              · rw [← hsplit, litsM_append, List.mem_append]
                exact Or.inr hTi
              · rw [← hsplit, litsM_append, List.mem_append]
                rcases hnp with ⟨b, hb⟩ | hs | ⟨r, hr⟩
                · exact Or.inl (List.mem_filterMap.2 ⟨.decideM x.negate b, hb, rfl⟩)
                · exact Or.inl (List.mem_filterMap.2 ⟨.decideS x.negate true, hs, rfl⟩)
                · exact Or.inl (List.mem_filterMap.2 ⟨.propS x.negate r true, hr, rfl⟩)
            exact (hwf.mem_litsM_iff_mem_litsS_of_shared
              (by simpa [Std.Sat.Literal.negate] using hallI x hx)).1 hM
          have hπ1 := hπ.append_rup (hC'_rup.mono hactM)
          have hact1 : C' ∈ modActiveClauses (log ++ [.rup .m C']) .m := by
            rw [modActiveClauses_append_singleton]; simp
          have hπ2 : ValidModDRUPPrefix Φs Φm I (log ++ [.rup .m C', .cp .m .s C']) := by
            have hEq : log ++ [.rup .m C', .cp .m .s C'] =
                (log ++ [.rup .m C']) ++ [.cp .m .s C'] := by simp [List.append_assoc]
            rw [hEq]; exact hπ1.append_cp hact1 hallI
          have hactS2 : ∀ d ∈ C' :: dbS,
              d ∈ modActiveClauses (log ++ [.rup .m C', .cp .m .s C']) .s := by
            intro d hd
            have hEq : log ++ [.rup .m C', .cp .m .s C'] =
                (log ++ [.rup .m C']) ++ [.cp .m .s C'] := by simp [List.append_assoc]
            rw [hEq, modActiveClauses_append_singleton]
            simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
            cases hd with
            | head => exact Or.inl rfl
            | tail _ ht =>
              exact Or.inr (modActiveClauses_mono_of_append_noDel
                (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .s d
                (hactS d ht))
          have hactM2 : ∀ d ∈ dbM,
              d ∈ modActiveClauses (log ++ [.rup .m C', .cp .m .s C']) .m := by
            intro d hd
            exact modActiveClauses_mono_of_append_noDel
              (fun s hs => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl <;> rfl) .m d (hactM d hd)
          obtain ⟨st', hsp⟩ := exists_specSConflictStep hπ2 hactS2 hactM2
            (hwf.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))
            hi hnoS hnoM (isRUP_of_mem List.mem_cons_self) hC'_FS
          exact ⟨st', SpecStep.conflictSpecM_copy hc hF hallI hsp⟩
        · push Not at hallI
          obtain ⟨y, hyC', hyI⟩ := hallI
          have hyFalse : I y.1 = false := Bool.eq_false_iff.2 hyI
          have hexAbove : ∃ x ∈ c, x.negate ∉ litsM (baseTrail T iLen) := by
            by_contra hnone
            push Not at hnone
            exact hquiesc.1 c hc hnone
          obtain ⟨x, hxC', _, hIx, hxnotTi⟩ := analyzeFinalM_exists_ext_above hwf_sp hquiesc hnoM
            (by rw [hsplit]; exact hF) hexAbove
          exact ⟨_, SpecStep.conflictSpecM_refine hc hF ⟨y, hyC', hyFalse⟩ hxC' hIx hxnotTi⟩
      · by_cases hconfS : ∃ c ∈ dbS, FalsifiesS T c
        · obtain ⟨c, hc, hF⟩ := hconfS
          obtain ⟨st', hsp⟩ := exists_specSConflictStep hπ hactS hactM hwf hi hnoS hnoM
            (isRUP_of_mem hc) hF
          exact ⟨st', SpecStep.conflictSpecS hc hF hsp⟩
        · by_cases htotS : ∀ v ∈ Φs.vars, v ∈ varsS T
          · exact ⟨_, SpecStep.finishS_to_validate
              (fun c hc => fun hF => hconfS ⟨c, hΦs c hc, hF⟩) htotS⟩
          · push Not at htotS
            obtain ⟨v, hvΦs, hvnotS⟩ := htotS
            have hvAll : v ∈ (Φs ++ Φm).vars := by
              obtain ⟨c, hc, pol, hlc⟩ := CNF.mem_vars.1 hvΦs
              exact CNF.mem_vars.2 ⟨c, List.mem_append_left _ hc, pol, hlc⟩
            exact ⟨_, SpecStep.decideS (l := (v, true)) (Or.inl ⟨iLen, rfl⟩)
              hvAll (fun _ => hvΦs) hvnotS⟩
    | validate iLen mLen =>
      obtain ⟨hΦs, hΦm, _, _, _, _, hπ, hactS, hactM, hwf,
        him, hmT, h1, _, h3, h4, _, _⟩ := hinv
      by_cases hconfM : ∃ c ∈ dbM, FalsifiesM T c
      · obtain ⟨c, hc, hF⟩ := hconfM
        have hsplitM := aboveBase_append_baseTrail T mLen
        have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T mLen ++ baseTrail T mLen) := by
          rwa [hsplitM]
        set C₁ := analyzeFinalM (aboveBase T mLen) c
        obtain ⟨hC₁_spec, _⟩ := analyzeFinalM_prefix_spec (keep := []) hwf_sp
          (fun x hx => Or.inr (by rw [hsplitM]; exact hF x hx)) (fun _ h => by simp at h)
        by_cases hgt : level (baseTrail T mLen) < maxLevelM T C₁
        · have hC_all : ∀ x ∈ C₁, x.negate ∈ litsM (truncate T (level (baseTrail T mLen))) ∨
              ∃ b, JointEntry.decideM x.negate b ∈ aboveLevel T (level (baseTrail T mLen)) := by
            intro x hx
            rcases hC₁_spec x hx with h0 | hTM | hnp
            · simp at h0
            · exact Or.inl (mem_litsM_truncate_of_mem_baseTrail hmT hTM)
            · rcases hnp with ⟨b, hb⟩ | hs | ⟨r, hr⟩
              · right
                refine ⟨b, ?_⟩
                have h := mem_aboveLevel_of_mem_decideM_append (suf := baseTrail T mLen) hb
                rwa [hsplitM] at h
              · exact absurd rfl (h3 _ hs _ true)
              · exact absurd rfl (h4 _ hr _ r true)
          obtain ⟨x₀, target, hx₀, hle, hlt, _, hnotM, hfalse⟩ :=
            exists_asserting_of_allDecM hwf hC_all hgt
          exact ⟨_, SpecStep.conflictValidate_backjumpV hc hF hgt hx₀ hle hlt hnotM hfalse⟩
        · have hle : maxLevelM T C₁ ≤ level (baseTrail T mLen) := Nat.le_of_not_lt hgt
          set C₂ := analyzeFinalM (aboveBase (baseTrail T mLen) iLen) C₁
          by_cases hFTi : FalsifiesM (baseTrail T iLen) C₂
          · have hC₁_rup : IsRUP dbM C₁ := analyzeFinalM_isRUP hwf_sp (isRUP_of_mem hc)
            have hwf_TM := hwf_sp.of_append_right
            have hsplitI := aboveBase_append_baseTrail (baseTrail T mLen) iLen
            have hbaseEq : baseTrail (baseTrail T mLen) iLen = baseTrail T iLen :=
              baseTrail_baseTrail him hmT
            have hwf_MI : TrailWF I (Φs ++ Φm).vars dbS dbM
                (aboveBase (baseTrail T mLen) iLen ++ baseTrail T iLen) := by
              rw [← hbaseEq, hsplitI]; exact hwf_TM
            have hC₂_rup : IsRUP dbM C₂ := analyzeFinalM_isRUP hwf_MI hC₁_rup
            obtain ⟨st', hnorm⟩ := exists_normalConflictStep hπ hactS hactM
              hwf_MI.of_append_right h1 hC₂_rup hFTi
            exact ⟨st', SpecStep.conflictValidate_exit hc hF hle hFTi hnorm⟩
          · rw [falsifiesM_iff] at hFTi; push Not at hFTi
            obtain ⟨x, hxC₂, hxnotTi⟩ := hFTi
            exact ⟨_, SpecStep.conflictValidate_refine hc hF hle hxC₂ hxnotTi⟩
      · by_cases htotM : ∀ v ∈ Φm.vars, v ∈ varsM T
        · exact ⟨_, SpecStep.finishV_to_sat (fun c hc => fun hF => hconfM ⟨c, hΦm c hc, hF⟩) htotM⟩
        · push Not at htotM
          obtain ⟨v, hvΦm, hvnotM⟩ := htotM
          have hvAll : v ∈ (Φs ++ Φm).vars := by
            obtain ⟨c, hc, pol, hlc⟩ := CNF.mem_vars.1 hvΦm
            exact CNF.mem_vars.2 ⟨c, List.mem_append_right _ hc, pol, hlc⟩
          exact ⟨_, SpecStep.decideM (l := (v, true)) (Or.inr ⟨iLen, mLen, rfl⟩)
            hvAll (fun _ => hvΦm) hvnotM⟩
    | finishS nLen =>
      obtain ⟨hΦs, hΦm, _, _, _, _, hπ, hactS, hactM, hwf, hnT, h1, h2, h3, _, _⟩ := hinv
      by_cases hconfS : ∃ c ∈ dbS, FalsifiesS T c
      · obtain ⟨c, hc, hF⟩ := hconfS
        have hsplitN := aboveBase_append_baseTrail T nLen
        have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T nLen ++ baseTrail T nLen) := by
          rwa [hsplitN]
        set C₁ := analyzeFinalS (aboveBase T nLen) c
        obtain ⟨hC₁_spec, _⟩ := analyzeFinalS_prefix_spec (keep := []) hwf_sp
          (fun x hx => Or.inr (by rw [hsplitN]; exact hF x hx)) (fun _ h => by simp at h)
        by_cases hgt : level (baseTrail T nLen) < maxLevelS T C₁
        · have hC_all : ∀ x ∈ C₁, x.negate ∈ litsS (truncate T (level (baseTrail T nLen))) ∨
              ∃ b, JointEntry.decideS x.negate b ∈ aboveLevel T (level (baseTrail T nLen)) := by
            intro x hx
            rcases hC₁_spec x hx with h0 | hTN | hnp
            · simp at h0
            · exact Or.inl (mem_litsS_truncate_of_mem_baseTrail hnT hTN)
            · rcases hnp with ⟨b, hb⟩ | hm | ⟨r, hr⟩
              · right
                refine ⟨b, ?_⟩
                have h := mem_aboveLevel_of_mem_decideS_append (suf := baseTrail T nLen) hb
                rwa [hsplitN] at h
              · exact absurd rfl (h2 _ hm _ true)
              · exact absurd rfl (h3 _ hr _ r true)
          obtain ⟨x₀, target, hx₀, hle, hlt, _, hnotS, hfalse⟩ :=
            exists_asserting_of_allDecS hwf hC_all hgt
          exact ⟨_, SpecStep.conflictFinishS_backjumpS hc hF hgt hx₀ hle hlt hnotS hfalse⟩
        · have hle : maxLevelS T C₁ ≤ level (baseTrail T nLen) := Nat.le_of_not_lt hgt
          have hFTN : FalsifiesS (baseTrail T nLen) C₁ := by
            intro u hu
            rcases hC₁_spec u hu with h0 | hTN | hnp
            · simp at h0
            · exact hTN
            · rcases hnp with ⟨b, hb⟩ | hm | ⟨r, hr⟩
              · exfalso
                have hltS := litLevelS_gt_of_mem_decideS_append (suf := baseTrail T nLen)
                  (by rw [hsplitN]; exact hwf.nodupS) hb
                rw [hsplitN] at hltS
                have hmx := litLevelS_le_maxLevelS (T := T) hu
                omega
              · exact absurd rfl (h2 _ hm _ true)
              · exact absurd rfl (h3 _ hr _ r true)
          have hC₁_rup : IsRUP dbS C₁ := analyzeFinalS_isRUP hwf_sp (isRUP_of_mem hc)
          have hwf_TN := hwf_sp.of_append_right
          have hwf_TN_nil : TrailWF I (Φs ++ Φm).vars dbS dbM (baseTrail T nLen ++ []) := by
            simpa using hwf_TN
          set C_if := analyzeFinalS (baseTrail T nLen) C₁
          have hCif_rup : IsRUP dbS C_if := analyzeFinalS_isRUP hwf_TN_nil hC₁_rup
          obtain ⟨hCif_I, hCif_FM⟩ := analyzeFinalS_interface_of_noDecS hwf_TN h1 hFTN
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
                (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) .m d
                (hactM d ht))
          obtain ⟨st', hnorm⟩ := exists_normalConflictStep hπ2 hactS2 hactM2
            (hwf_TN.mono_db (fun _ h => List.mem_cons_of_mem _ h)
              (fun _ h => List.mem_cons_of_mem _ h))
            h1 (isRUP_of_mem List.mem_cons_self) hCif_FM
          exact ⟨st', SpecStep.conflictFinishS_exit hc hF hle hnorm⟩
      · by_cases htotS : ∀ v ∈ Φs.vars, v ∈ varsS T
        · exact ⟨_, SpecStep.finishS_to_sat (fun c hc => fun hF => hconfS ⟨c, hΦs c hc, hF⟩) htotS⟩
        · push Not at htotS
          obtain ⟨v, hvΦs, hvnotS⟩ := htotS
          have hvAll : v ∈ (Φs ++ Φm).vars := by
            obtain ⟨c, hc, pol, hlc⟩ := CNF.mem_vars.1 hvΦs
            exact CNF.mem_vars.2 ⟨c, List.mem_append_left _ hc, pol, hlc⟩
          exact ⟨_, SpecStep.decideS (l := (v, true)) (Or.inr ⟨nLen, rfl⟩)
            hvAll (fun _ => hvΦs) hvnotS⟩

/-- Every reachable `specSMS` configuration can be extended to a terminal configuration
(`⟨F, F⟩` or `unsat`). -/
theorem specsms_reaches_terminal_from {Φs Φm : CNF V} {I : V → Bool}
    (hI : ValidInterface Φs Φm I) :
    ∀ {st : SpecSMSState V}, SpecReachable Φs Φm I st →
      ∃ st', Relation.ReflTransGen (SpecStep Φs Φm I) st st' ∧ st'.isTerminal := by
  intro st hreach
  induction hacc : specRank Φs Φm st using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    by_cases ht : st.isTerminal
    · exact ⟨st, .refl, ht⟩
    · obtain ⟨st₁, hstep⟩ := (hreach.inv hI).exists_step ht
      have hlt : specRank Φs Φm st₁ < k := hacc ▸ hstep.rank_lt hI (hreach.inv hI)
      obtain ⟨st', hrun, ht'⟩ := ih (specRank Φs Φm st₁) hlt (hreach.tail hstep) rfl
      exact ⟨st', Relation.ReflTransGen.head hstep hrun, ht'⟩

/-- Starting from `initSpecSMS Φs Φm`, `specSMS` always reaches a terminal configuration. -/
theorem specsms_reaches_terminal {Φs Φm : CNF V} {I : V → Bool}
    (hI : ValidInterface Φs Φm I) :
    ∃ st, SpecReachable Φs Φm I st ∧ st.isTerminal :=
  specsms_reaches_terminal_from hI .refl

/-- SAT soundness: if `⟨F, F⟩` satisfies `SpecInv`, then `joinTrails (trailS T) (trailM T)`
satisfies `Φs ++ Φm`. -/
theorem SpecInv.sat_sound {Φs Φm : CNF V} {I : V → Bool}
    {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
    (hinv : SpecInv Φs Φm I (.running .sat dbS dbM T log)) :
    (Φs ++ Φm).eval (joinTrails (trailS T) (trailM T)) = true ∧ (Φs ++ Φm).Satisfiable := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwf, hnoS, htotS, hnoM, htotM⟩ := hinv
  have hS := hwf.eval_joinTrails_of_complete_S hnoS htotS
  have hM := hwf.eval_joinTrails_of_complete_M hnoM htotM
  have hev : (Φs ++ Φm).eval (joinTrails (trailS T) (trailM T)) = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_append.1 hc with hcS | hcM
    · exact (CNF.eval_eq_true_iff _ _).1 hS c hcS
    · exact (CNF.eval_eq_true_iff _ _).1 hM c hcM
  exact ⟨hev, ⟨joinTrails (trailS T) (trailM T), hev⟩⟩

/-- UNSAT soundness: if `.unsat log` satisfies `SpecInv`, then `log` is a strict valid modular DRUP
proof of unsatisfiability of `Φs ++ Φm` with interface-only copy steps, and `Φs ++ Φm` is
unsatisfiable. -/
theorem SpecInv.unsat_sound {Φs Φm : CNF V} {I : V → Bool} {log : List (ModDRUPStep V)}
    (hinv : SpecInv Φs Φm I (.unsat log)) :
    IsStrictModDRUPProofOf Φs Φm log ∧
      CopyOverInterface (fun v => I v = true) log ∧
      ¬ (Φs ++ Φm).Satisfiable :=
  ⟨hinv.1, hinv.2, unsat_of_isModDRUPProofOf hinv.1.toModDRUP⟩

end ProgressAndSoundness

section HeadlineTheorems

variable {V : Type*} [DecidableEq V]

/-- **Theorem 1 (`thm:specsms`, `main.tex:578-581`)**:
For any modular SAT query `⟨Φ_s, Φ_m⟩` with valid interface `I`:
1. `specSMS` terminates (well-foundedness of reachable transitions; no infinite runs exist);
2. every run extends to a terminal configuration (`⟨F, F⟩` or `unsat`);
3. if `specSMS` reaches `⟨F, F⟩`, then `Φ_s ∧ Φ_m` is satisfiable and the join of the trails
   `joinTrails (trailS T) (trailM T)` is a satisfying assignment;
4. if `specSMS` reaches `unsat`, then `Φ_s ∧ Φ_m` is unsatisfiable. -/
theorem theorem_specsms {Φs Φm : CNF V} {I : V → Bool} (hI : ValidInterface Φs Φm I) :
    WellFounded (fun st' st => SpecReachable Φs Φm I st ∧ SpecStep Φs Φm I st st') ∧
    (∃ st, SpecReachable Φs Φm I st ∧ st.isTerminal) ∧
    (∀ dbS dbM T log, SpecReachable Φs Φm I (.running .sat dbS dbM T log) →
      (Φs ++ Φm).eval (joinTrails (trailS T) (trailM T)) = true ∧ (Φs ++ Φm).Satisfiable) ∧
    (∀ log, SpecReachable Φs Φm I (.unsat log) → ¬ (Φs ++ Φm).Satisfiable) := by
  refine ⟨specsms_terminates hI, specsms_reaches_terminal hI, ?_, ?_⟩
  · intro dbS dbM T log hreach
    exact (hreach.inv hI).sat_sound
  · intro log hreach
    exact (hreach.inv hI).unsat_sound.2.2

/-- **Theorem 3 (`main.tex:657-659`)**:
Let `Φ_s` and `Φ_m` be two Boolean formulas such that `Φ_s ∧ Φ_m ⊨ ⊥` (with valid interface `I`).
Then `specSMS` terminates at `unsat` and produces a valid modular DRUP proof (in fact a strict
valid modular DRUP proof with interface-only copy steps) for the unsatisfiability of `Φ_s ∧ Φ_m`,
and every `unsat` state reached by `specSMS` carries such a proof. -/
theorem specsms_produces_modDRUP {Φs Φm : CNF V} {I : V → Bool}
    (hI : ValidInterface Φs Φm I) (hunsat : ¬ (Φs ++ Φm).Satisfiable) :
    (∃ log, SpecReachable Φs Φm I (.unsat log) ∧
      IsStrictModDRUPProofOf Φs Φm log ∧
      IsModDRUPProofOf Φs Φm log ∧
      CopyOverInterface (fun v => I v = true) log) ∧
    (∀ log, SpecReachable Φs Φm I (.unsat log) →
      IsStrictModDRUPProofOf Φs Φm log ∧
      IsModDRUPProofOf Φs Φm log ∧
      CopyOverInterface (fun v => I v = true) log) := by
  constructor
  · obtain ⟨st, hreach, hterm⟩ := specsms_reaches_terminal hI
    cases st with
    | unsat log =>
      obtain ⟨hstrict, hcopy, _⟩ := (hreach.inv hI).unsat_sound
      exact ⟨log, hreach, hstrict, hstrict.toModDRUP, hcopy⟩
    | running mode dbS dbM T log =>
      cases mode with
      | sat => exact absurd (hreach.inv hI).sat_sound.2 hunsat
      | normal | speculate _ | validate _ _ | finishS _ => cases hterm
  · intro log hreach
    obtain ⟨hstrict, hcopy, _⟩ := (hreach.inv hI).unsat_sound
    exact ⟨hstrict, hstrict.toModDRUP, hcopy⟩

/-- End-to-end `specSMS` → Algorithm 2 (`trimModDRUP`) → Algorithm 3 (`interpolateModDRUP`)
Craig interpolation theorem combining Theorems 3, 4, and 5: on any unsatisfiable modular query
`⟨Φ_s, Φ_m⟩` with valid interface `I`, `specSMS` produces a modular DRUP proof `log` whose
trimmed interpolant `interpolateModDRUP (trimModDRUP log)` is a Craig interpolant in
`Cslib.Logic.PL.Proposition V`. -/
theorem specsms_produces_interpolant {Φs Φm : CNF V} {I : V → Bool}
    (hI : ValidInterface Φs Φm I) (hunsat : ¬ (Φs ++ Φm).Satisfiable) :
    ∃ log, SpecReachable Φs Φm I (.unsat log) ∧
      IsInterpolant (fun v => I v = true) Φs Φm (interpolateModDRUP (trimModDRUP log)) := by
  obtain ⟨⟨log, hreach, hstrict, _, hcopy⟩, _⟩ := specsms_produces_modDRUP hI hunsat
  exact ⟨log, hreach, trim_then_interpolate_isInterpolant hstrict hcopy⟩

end HeadlineTheorems

section SolverCallbacks

variable {V : Type*} [DecidableEq V]

/-- Section 5 (`sec:api`, `main.tex:864`) `fixed(v)` query: returns `true` iff variable `v` is
currently assigned on either solver's trail. -/
@[expose] def isFixed (T : JointTrail V) (v : V) : Bool :=
  decide (v ∈ varsM T ∨ v ∈ varsS T)

/-- Section 5 (`sec:api`, `main.tex:862-864`) `NextSplit` user callback: given the current `fixed`
predicate, returns either `none` (fall back to default solver heuristics) or
`some (ch_mode, vars)` where `ch_mode = true` requests switching to speculation mode and `vars`
lists preferred decision variables. -/
abbrev NextSplit (V : Type*) := (V → Bool) → Option (Bool × List V)

/-- Callback-guided `specSMS` transition relation (`sec:api`, `main.tex:862-864`): whenever `cb`
returns `some (ch_mode, vars)`, `decideM` / `decideS` restrict to variables in `vars` (when
non-empty and containing an unassigned variable), and `speculate` requires `ch_mode = true`. -/
inductive GuidedStep (Φs Φm : CNF V) (I : V → Bool) (cb : NextSplit V) :
    SpecSMSState V → SpecSMSState V → Prop where
  /-- Any `SpecStep` guided by `cb`: decisions respect `cb (isFixed T)` when it specifies
  non-empty available variables, and speculation respects `ch_mode = true` when `cb` returns
  `some`. -/
  | step {st st' : SpecSMSState V} (h : SpecStep Φs Φm I st st')
      (hguide : match st, st' with
        | .running .normal _ _ T _, .running (.speculate _) _ _ _ _ =>
          match cb (isFixed T) with
          | none => True
          | some (chMode, _) => chMode = true
        | .running .normal _ _ T _, .running .normal _ _ (.decideM l _ :: _) _ =>
          match cb (isFixed T) with
          | none => True
          | some (chMode, vs) =>
            chMode = false ∧ ((∃ v ∈ vs, v ∉ varsM T) → l.1 ∈ vs)
        | .running (.speculate _) _ _ T _, .running (.speculate _) _ _ (.decideS l _ :: _) _ =>
          match cb (isFixed T) with
          | none => True
          | some (_, vs) => (∃ v ∈ vs, v ∉ varsS T) → l.1 ∈ vs
        | _, _ => True) :
      GuidedStep Φs Φm I cb st st'

/-- Every callback-guided `specSMS` step is a valid `SpecStep`. -/
theorem guidedStep_sub_specStep {Φs Φm : CNF V} {I : V → Bool} {cb : NextSplit V}
    {st st' : SpecSMSState V} (h : GuidedStep Φs Φm I cb st st') :
    SpecStep Φs Φm I st st' := by
  cases h with | step h _ => exact h

/-- Every configuration reachable under any `NextSplit` callback is `SpecReachable`. -/
theorem guidedReachable_specReachable {Φs Φm : CNF V} {I : V → Bool} {cb : NextSplit V}
    {st : SpecSMSState V}
    (h : Relation.ReflTransGen (GuidedStep Φs Φm I cb) (initSpecSMS Φs Φm) st) :
    SpecReachable Φs Φm I st := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (guidedStep_sub_specStep hs)

/-- Every callback-guided `specSMS` run terminates (inherits Theorem 1 termination). -/
theorem guided_specsms_terminates {Φs Φm : CNF V} {I : V → Bool} (hI : ValidInterface Φs Φm I)
    (cb : NextSplit V) :
    WellFounded (fun st' st =>
      Relation.ReflTransGen (GuidedStep Φs Φm I cb) (initSpecSMS Φs Φm) st ∧
      GuidedStep Φs Φm I cb st st') :=
  Subrelation.wf
    (fun ⟨hr, hs⟩ => ⟨guidedReachable_specReachable hr, guidedStep_sub_specStep hs⟩)
    (specsms_terminates hI)

/-- Callback from Example 5 (`ex:experiments`, `main.tex:882`):
`NextSplit() := (true, ℓ)` — immediately switch to speculation and branch on variables `lVars`. -/
@[expose] def example5NextSplit (lVars : List V) : NextSplit V :=
  fun _ => some (true, lVars)

/-- Callback from Example 6 (`main.tex:903-907`):
`if ¬fixed(x) then (false, x) else if ¬fixed(ℓ) then (true, ℓ) else none` — first decide `xVars`
in the main solver, then switch to speculation and decide `lVars`. -/
@[expose] def example6NextSplit (xVars lVars : List V) : NextSplit V :=
  fun fixed =>
    if !xVars.all fixed then some (false, xVars)
    else if !lVars.all fixed then some (true, lVars)
    else none

end SolverCallbacks

end Papers.arxiv_2306_17765
