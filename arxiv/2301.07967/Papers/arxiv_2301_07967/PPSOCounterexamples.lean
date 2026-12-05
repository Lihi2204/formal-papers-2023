module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "View-Based
   Axiomatic Reasoning for PSO (Extended Version)", arXiv:2301.07967,
   https://arxiv.org/abs/2301.07967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07967.PPSO

import Mathlib.Tactic.NormNum

/-!
# Formalization Notes Counterexamples for Prophetic PSO

This module provides compiling counterexample theorems under standard Lean axioms documenting
the discrepancies in Figure 9 and Appendix A.2 of Lara Bargmann and Heike Wehrheim,
*View-Based Axiomatic Reasoning for PSO (Extended Version)* (`arXiv:2301.07967`), whose sharp
repairs are verified in `Papers.arxiv_2301_07967.PPSO`:

- `not_sv1_interfPPLiteral_reachable`: the literal Figure 9 interference relation
  `interf_{PP}(t, wr(x, v)) = T_{PP}(t, wr(x, v)) ⨾ FL_{PP}` (`main.tex:653`) violates axiom
  **SV1** (`main.tex:924-928`) on a reachable state.
- `not_rw1_interfPPLiteral_reachable`: the literal Figure 9 interference relation violates axiom
  **RW1** (`main.tex:934-942`) on a reachable state.
- `not_c2_raw_pp`: the unguarded raw state space `Σ_{PP}` (including unreachable duplicate-timestamp
  states) violates axiom **C2** (`main.tex:907-911`).
-/

public section

namespace Papers.arxiv_2301_07967

section PPSOCounterexamples

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- Shared reachable state for the **SV1** counterexample: starting from `s = 0` and empty buffers,
thread `1` writes `x := 2` (ts `30`) and `y := 1` (ts `40`). -/
private def ceState : PPState (Fin 2) (Fin 2) ℤ :=
  ⟨fun _ ↦ 0,
    updateBuf (updateBuf (fun _ _ ↦ []) 1 0 [(2, 30)]) 1 1 [(1, 40)]⟩

private theorem ceState_reachable : (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).Reachable ceState := by
  let σ₀ : PPState (Fin 2) (Fin 2) ℤ := ⟨fun _ ↦ 0, fun _ _ ↦ []⟩
  let σ₁ : PPState (Fin 2) (Fin 2) ℤ :=
    ⟨fun _ ↦ 0, updateBuf (fun _ _ ↦ []) 1 0 [(2, 30)]⟩
  have hT1 : (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 1 (.wr 0 2) σ₀ σ₁ := by
    refine (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₀, flPP_refl σ₀, ?_⟩
    have hf : fresh σ₀ 1 0 30 :=
      (fresh_iff).mpr ⟨fun _ _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩
    exact PPActStep.write hf
  have hT2 : (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 1 (.wr 1 1) σ₁ ceState := by
    refine (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₁, flPP_refl σ₁, ?_⟩
    have hf : fresh σ₁ 1 1 40 := by
      rw [fresh_iff]
      refine ⟨fun t' x' v' hmem ↦ ?_, fun v' q' hmem ↦ ?_⟩
      · by_cases h : t' = 1 ∧ x' = 0
        · rcases h with ⟨rfl, rfl⟩
          simp only [σ₁, updateBuf_self, List.mem_singleton, Prod.mk.injEq] at hmem
          norm_num at hmem
        · simp only [σ₁, updateBuf_of_ne _ _ (not_and_or.mp h)] at hmem
          cases hmem
      · simp only [σ₁, updateBuf_of_ne _ _ (Or.inr (by decide : (1 : Fin 2) ≠ 0))] at hmem
        cases hmem
    have hupd : (⟨σ₁.s, updateBuf σ₁.wb 1 1 (σ₁.wb 1 1 ++ [(1, 40)])⟩ :
        PPState (Fin 2) (Fin 2) ℤ) = ceState := by
      refine PPState.ext rfl (funext fun t' ↦ funext fun x' ↦ ?_)
      by_cases h : t' = 1 ∧ x' = 1
      · rcases h with ⟨rfl, rfl⟩
        simp [ceState, σ₁, updateBuf_of_ne _ _ (Or.inr (by decide : (1 : Fin 2) ≠ 0))]
      · simp [ceState, σ₁, updateBuf_of_ne _ _ (not_and_or.mp h)]
    rw [← hupd]
    exact PPActStep.write hf
  have hinit : σ₀ ∈ (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).init := by
    rw [tsPP_init_eq, mem_ppInit_iff]
    exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).reachable_iff ceState).mpr
    ⟨σ₀, hinit, [.wr 0 2, .wr 1 1], ?_⟩
  rw [(tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).exec_cons_iff]
  refine ⟨1, σ₁, hT1, ?_⟩
  rw [(tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).exec_cons_iff]
  exact ⟨1, ceState, hT2, (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).exec_nil ceState⟩

/-- Helper: from a state with all buffers empty, `interfPPLiteral 0 (wr 0 1)` cannot reach a state
with all buffers empty and `s 0 = 2`. -/
private theorem not_interfPPLiteral_empty_same_val
    {σm σf : PPState (Fin 2) (Fin 2) ℤ}
    (hm_empty : ∀ t x, σm.wb t x = [])
    (hf_empty : ∀ t x, σf.wb t x = [])
    (hf_s0 : σf.s 0 = 2) :
    ¬ interfPPLiteral (VarL := Fin 2) (0 : Fin 2) (.wr (0 : Fin 2) (1 : ℤ)) σm σf := by
  intro hI
  rw [interfPPLiteral_wr_iff] at hI
  obtain ⟨σ₁, hT, hfl₂⟩ := hI
  obtain ⟨σm', hfl₁, hact⟩ := (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2)
    (Val := ℤ)).mp hT
  have hσm' : σm' = σm := by
    clear hact hfl₂
    rw [flPP_iff] at hfl₁
    induction hfl₁ with
    | refl => rfl
    | tail _ hs ih =>
      subst ih
      obtain ⟨t', hflush⟩ := hs
      cases hflush with
      | @flush x' _ _ _ hwb _ => rw [hm_empty t' x'] at hwb; cases hwb
  subst σm'
  cases hact with
  | @write _ _ q _ =>
    have hother : ∀ {a : PPState (Fin 2) (Fin 2) ℤ},
        flPP ⟨σm.s, updateBuf σm.wb 0 0 (σm.wb 0 0 ++ [(1, q)])⟩ a →
        ∀ t₁ x₁, (t₁ ≠ 0 ∨ x₁ ≠ 0) → a.wb t₁ x₁ = [] := by
      intro a ha
      rw [flPP_iff] at ha
      induction ha with
      | refl =>
        intro t₁ x₁ hne
        simp [updateBuf_of_ne _ _ hne, hm_empty t₁ x₁]
      | tail _ hs' ih' =>
        intro t₁ x₁ hne
        obtain ⟨t₂, hf'⟩ := hs'
        cases hf' with
        | @flush x₂ _ _ _ hwb₂ _ =>
          by_cases h : t₁ = t₂ ∧ x₁ = x₂
          · rcases h with ⟨rfl, rfl⟩
            rw [ih' t₁ x₁ hne] at hwb₂; cases hwb₂
          · simp only [updateBuf_of_ne _ _ (not_and_or.mp h)]
            exact ih' t₁ x₁ hne
    have hstep_check : ∀ {b : PPState (Fin 2) (Fin 2) ℤ},
        flPP ⟨σm.s, updateBuf σm.wb 0 0 (σm.wb 0 0 ++ [(1, q)])⟩ b →
        b.wb 0 0 = [(1, q)] ∨ (b.s 0 = 1 ∧ ∀ t x, b.wb t x = []) := by
      intro b hfl
      rw [flPP_iff] at hfl
      induction hfl with
      | refl => left; simp [hm_empty 0 0]
      | @tail c d hfl_c hs ih =>
        obtain ⟨t', hflush⟩ := hs
        rcases ih with hc_buf | ⟨_, hc_empty⟩
        · cases hflush with
          | @flush x' v' q' w' hwb _ =>
            by_cases htx : t' = 0 ∧ x' = 0
            · rcases htx with ⟨rfl, rfl⟩
              rw [hc_buf] at hwb
              rcases List.cons.inj hwb with ⟨hpair, hw'⟩
              have hv' : v' = 1 := (Prod.mk.inj hpair).1.symm
              have hw'' : w' = [] := hw'.symm
              subst hv'; subst hw''
              right
              refine ⟨by simp, fun t'' x'' ↦ ?_⟩
              by_cases htx' : t'' = 0 ∧ x'' = 0
              · rcases htx' with ⟨rfl, rfl⟩; simp
              · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx')]
                exact hother (flPP_iff.mpr hfl_c) t'' x'' (not_and_or.mp htx')
            · rw [hother (flPP_iff.mpr hfl_c) t' x' (not_and_or.mp htx)] at hwb
              cases hwb
        · cases hflush with
          | @flush x' _ _ _ hwb _ => rw [hc_empty t' x'] at hwb; cases hwb
    rcases hstep_check hfl₂ with hf_buf | ⟨hf_s1, _⟩
    · rw [hf_empty 0 0] at hf_buf; cases hf_buf
    · omega

/-- **Formalization Note 3a witness (`main.tex:653, 924-928`)**:
The literal Figure 9 interference relation
`interf_{PP}(t, wr(x, v)) = T_{PP}(t, wr(x, v)) ⨾ FL_{PP}`
violates axiom **SV1** on the reachable state `ceState` (with `a = rd(1, 0, 1)` and `b = wr(0, 1)`
on disjoint variables `1 ≠ 0`). -/
theorem not_sv1_interfPPLiteral_reachable :
    ∃ (σ σf : PPState (Fin 2) (Fin 2) ℤ),
      (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).Reachable σ ∧
      (Act.rd (1 : Fin 2) (0 : Fin 2) (1 : ℤ)).disjointVar (.wr 0 1) ∧
      Relation.Comp (interfPPLiteral (VarL := Fin 2) 0 (.wr 0 1))
        ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.rd 1 0 1)) σ σf ∧
      ¬ Relation.Comp ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.rd 1 0 1))
        (interfPPLiteral (VarL := Fin 2) 0 (.wr 0 1)) σ σf := by
  let s_final : Fin 2 → ℤ := Function.update (Function.update (fun _ ↦ 0) 0 2) 1 1
  let σf : PPState (Fin 2) (Fin 2) ℤ := ⟨s_final, fun _ _ ↦ []⟩
  refine ⟨ceState, σf, ceState_reachable, ?_, ?_, ?_⟩
  · rw [Act.disjointVar_iff]
    intro z hz hEq
    simp only [Act.var_rd, Act.var_wr, Option.some.injEq] at hz hEq
    exact (by decide : (1 : Fin 2) ≠ 0) (hz.trans hEq.symm)
  · let σ₁ : PPState (Fin 2) (Fin 2) ℤ :=
      ⟨ceState.s, updateBuf ceState.wb 0 0 (ceState.wb 0 0 ++ [(1, 20)])⟩
    have hfresh20 : fresh ceState 0 0 20 := by
      rw [fresh_iff]
      refine ⟨fun t' x' v' hmem ↦ ?_, fun v' q' hmem ↦ ?_⟩
      · rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl <;>
          simp [ceState, updateBuf_eq_ite] at hmem
      · simp [ceState, updateBuf_eq_ite] at hmem
    have hwb₁_00 : σ₁.wb 0 0 = [(1, 20)] := by simp [σ₁, ceState, updateBuf_eq_ite]
    have hnf₁ : nextFlush σ₁ 0 0 := by
      rw [nextFlush_iff]
      refine ⟨1, 20, [], hwb₁_00, fun t' x' v' q' hmem hne ↦ ?_⟩
      rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
      · simp at hne
      · simp [σ₁, ceState, updateBuf_eq_ite] at hmem
      · have hq : q' = 30 :=
          (by simpa [σ₁, ceState, updateBuf_eq_ite] using hmem : v' = 2 ∧ q' = 30).2
        rw [hq]; norm_num
      · have hq : q' = 40 :=
          (by simpa [σ₁, ceState, updateBuf_eq_ite] using hmem : v' = 1 ∧ q' = 40).2
        rw [hq]; norm_num
    let σ₂ : PPState (Fin 2) (Fin 2) ℤ := ⟨Function.update σ₁.s 0 1, updateBuf σ₁.wb 0 0 []⟩
    have hf₁ : PPFlushStep σ₁ 0 σ₂ := PPFlushStep.flush hwb₁_00 hnf₁
    have hwb₂_10 : σ₂.wb 1 0 = [(2, 30)] := by simp [σ₂, σ₁, ceState, updateBuf_eq_ite]
    have hnf₂ : nextFlush σ₂ 1 0 := by
      rw [nextFlush_iff]
      refine ⟨2, 30, [], hwb₂_10, fun t' x' v' q' hmem hne ↦ ?_⟩
      rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
      · simp [σ₂, σ₁, ceState, updateBuf_eq_ite] at hmem
      · simp [σ₂, σ₁, ceState, updateBuf_eq_ite] at hmem
      · simp at hne
      · have hq : q' = 40 :=
          (by simpa [σ₂, σ₁, ceState, updateBuf_eq_ite] using hmem : v' = 1 ∧ q' = 40).2
        rw [hq]; norm_num
    let σ₃ : PPState (Fin 2) (Fin 2) ℤ := ⟨Function.update σ₂.s 0 2, updateBuf σ₂.wb 1 0 []⟩
    have hf₂ : PPFlushStep σ₂ 1 σ₃ := PPFlushStep.flush hwb₂_10 hnf₂
    have hwb₃_11 : σ₃.wb 1 1 = [(1, 40)] := by simp [σ₃, σ₂, σ₁, ceState, updateBuf_eq_ite]
    have hnf₃ : nextFlush σ₃ 1 1 := by
      rw [nextFlush_iff]
      refine ⟨1, 40, [], hwb₃_11, fun t' x' v' q' hmem hne ↦ ?_⟩
      rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
      · simp [σ₃, σ₂, σ₁, ceState, updateBuf_eq_ite] at hmem
      · simp [σ₃, σ₂, σ₁, ceState, updateBuf_eq_ite] at hmem
      · simp [σ₃, σ₂, σ₁, ceState, updateBuf_eq_ite] at hmem
      · simp at hne
    have hfl₃_eq : (⟨Function.update σ₃.s 1 1, updateBuf σ₃.wb 1 1 []⟩ :
        PPState (Fin 2) (Fin 2) ℤ) = σf := by
      refine PPState.ext (funext fun y ↦ ?_) (funext fun t' ↦ funext fun x' ↦ ?_)
      · rcases fin2_cases y with rfl | rfl <;> simp [σf, s_final, σ₃, σ₂, σ₁, ceState]
      · rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl <;>
          simp [σf, σ₃, σ₂, σ₁, ceState, updateBuf_eq_ite]
    have hf₃ : PPFlushStep σ₃ 1 σf := hfl₃_eq ▸ PPFlushStep.flush hwb₃_11 hnf₃
    refine ⟨σ₂, ?_, ?_⟩
    · rw [interfPPLiteral_wr_iff]
      exact ⟨σ₁, (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
        ⟨ceState, flPP_refl ceState, PPActStep.write hfresh20⟩, flPP_single hf₁⟩
    · refine (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
        ⟨σf, flPP_trans (flPP_single hf₂) (flPP_single hf₃), PPActStep.read ?_⟩
      rw [ppVal_of_nil rfl]
      simp [σf, s_final]
  · rintro ⟨σm, hT_rd, hI_wr⟩
    obtain ⟨σm', hfl_m, hact_rd⟩ := (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2)
      (VarL := Fin 2) (Val := ℤ)).mp hT_rd
    cases hact_rd with
    | read hv =>
      have hreach3 : ∀ {b : PPState (Fin 2) (Fin 2) ℤ}, flPP ceState b →
          b = ceState ∨
          (b.s 1 = 0 ∧ b.wb 0 1 = [] ∧ b.wb 1 1 = [(1, 40)] ∧ b.wb 1 0 = [] ∧
            b.wb 0 0 = []) ∨
          (∀ t x, b.wb t x = []) := by
        intro b hfl
        rw [flPP_iff] at hfl
        induction hfl with
        | refl => left; rfl
        | tail _ hs ih =>
          obtain ⟨t', hflush⟩ := hs
          rcases ih with rfl | ⟨_, h01, h11, h10, h00⟩ | hempty
          · cases hflush with
            | @flush x' v' q' w' hwb hnf =>
              rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
              · simp [ceState, updateBuf_eq_ite] at hwb
              · simp [ceState, updateBuf_eq_ite] at hwb
              · have hwb' : (v', q') = (2, 30) ∧ w' = [] := by
                  simpa [ceState, updateBuf_eq_ite] using hwb.symm
                rcases hwb' with ⟨hpair, rfl⟩
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                right; left
                refine ⟨by simp [ceState], ?_, ?_, ?_, ?_⟩ <;> simp [ceState, updateBuf_eq_ite]
              · exfalso
                obtain ⟨v₁, q₁, w₁, hwb₁, hlt₁⟩ := nextFlush_iff.mp hnf
                have hq₁ : q₁ = 40 := by
                  have h' : (1, 40) = (v₁, q₁) ∧ [] = w₁ := by simpa [ceState] using hwb₁
                  exact (Prod.mk.inj h'.1).2.symm
                have hlt := hlt₁ 1 0 2 30 (by simp [ceState, updateBuf_eq_ite])
                  (Or.inr (by decide))
                rw [hq₁] at hlt; norm_num at hlt
          · cases hflush with
            | @flush x' v' q' w' hwb _ =>
              rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
              · rw [h00] at hwb; cases hwb
              · rw [h01] at hwb; cases hwb
              · rw [h10] at hwb; cases hwb
              · rw [h11] at hwb
                have hw' : w' = [] := (List.cons.inj hwb).2.symm
                subst hw'
                right; right
                intro t₁ x₁
                rcases fin2_cases t₁ with rfl | rfl <;> rcases fin2_cases x₁ with rfl | rfl
                · simp [updateBuf_eq_ite, h00]
                · simp [updateBuf_eq_ite, h01]
                · simp [updateBuf_eq_ite, h10]
                · simp
          · cases hflush with
            | @flush x' _ _ _ hwb _ => rw [hempty t' x'] at hwb; cases hwb
      rcases hreach3 hfl_m with rfl | ⟨hs1, h01, _, _, _⟩ | hempty
      · rw [ppVal_of_nil (by simp [ceState, updateBuf_eq_ite])] at hv
        simp [ceState] at hv
      · rw [ppVal_of_nil h01, hs1] at hv
        norm_num at hv
      · exact not_interfPPLiteral_empty_same_val hempty (fun _ _ ↦ rfl) (by simp [σf, s_final])
          hI_wr

/-- **Formalization Note 3b witness (`main.tex:653, 934-942`)**:
The literal Figure 9 interference relation
`interf_{PP}(t, wr(x, v)) = T_{PP}(t, wr(x, v)) ⨾ FL_{PP}`
violates axiom **RW1** on a reachable state (with `a_w = wr(0, 1)` and `a_r = rd(0, 0, 2)` on the
same variable `0`, where `rdval(a_r) = 2 ≠ 1 = wrval(a_w)`). -/
theorem not_rw1_interfPPLiteral_reachable :
    ∃ (σ σf : PPState (Fin 2) (Fin 2) ℤ),
      (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).Reachable σ ∧
      (Act.rd (0 : Fin 2) (0 : Fin 2) (2 : ℤ)) ∈ Act.rdOn 0 ∧
      (Act.wr (0 : Fin 2) (1 : ℤ) : Act (Fin 2) (Fin 2) ℤ) ∈ Act.wrOn 0 ∧
      (Act.rd (0 : Fin 2) (0 : Fin 2) (2 : ℤ)).rdval ≠
        (Act.wr (0 : Fin 2) (1 : ℤ) : Act (Fin 2) (Fin 2) ℤ).wrval ∧
      Relation.Comp (interfPPLiteral (VarL := Fin 2) 0 (.wr 0 1))
        ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.rd 0 0 2)) σ σf ∧
      ¬ Relation.Comp ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.rd 0 0 2))
        (interfPPLiteral (VarL := Fin 2) 0 (.wr 0 1)) σ σf := by
  let σ₀_x : PPState (Fin 2) (Fin 2) ℤ :=
    ⟨fun _ ↦ 0, updateBuf (fun _ _ ↦ []) 1 0 [(2, 30)]⟩
  let σf : PPState (Fin 2) (Fin 2) ℤ :=
    ⟨Function.update (fun _ ↦ 0) 0 2, fun _ _ ↦ []⟩
  have hreach_σ₀ : (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).Reachable σ₀_x := by
    let init0 : PPState (Fin 2) (Fin 2) ℤ := ⟨fun _ ↦ 0, fun _ _ ↦ []⟩
    have hf : fresh init0 1 0 30 :=
      (fresh_iff).mpr ⟨fun _ _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩
    have hT : (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 1 (.wr 0 2) init0 σ₀_x :=
      (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
        ⟨init0, flPP_refl init0, PPActStep.write hf⟩
    have hinit : init0 ∈ (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).init := by
      rw [tsPP_init_eq, mem_ppInit_iff]
      exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    refine ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).reachable_iff σ₀_x).mpr
      ⟨init0, hinit, [.wr 0 2], ?_⟩
    rw [(tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).exec_cons_iff]
    exact ⟨1, σ₀_x, hT, (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).exec_nil σ₀_x⟩
  refine ⟨σ₀_x, σf, hreach_σ₀, Act.rd_mem_rdOn 0 0 2, Act.wr_mem_wrOn 0 1, by simp, ?_, ?_⟩
  · have hf20 : fresh σ₀_x 0 0 20 := by
      rw [fresh_iff]
      refine ⟨fun t' x' v' hmem ↦ ?_, fun v' q' hmem ↦ ?_⟩
      · rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl <;>
          simp [σ₀_x, updateBuf_eq_ite] at hmem
      · simp [σ₀_x, updateBuf_eq_ite] at hmem
    let σ₁ : PPState (Fin 2) (Fin 2) ℤ :=
      ⟨σ₀_x.s, updateBuf σ₀_x.wb 0 0 (σ₀_x.wb 0 0 ++ [(1, 20)])⟩
    have hwb₁_00 : σ₁.wb 0 0 = [(1, 20)] := by simp [σ₁, σ₀_x, updateBuf_eq_ite]
    have hnf₁ : nextFlush σ₁ 0 0 := by
      rw [nextFlush_iff]
      refine ⟨1, 20, [], hwb₁_00, fun t' x' v' q' hmem hne ↦ ?_⟩
      rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
      · simp at hne
      · simp [σ₁, σ₀_x, updateBuf_eq_ite] at hmem
      · have hq : q' = 30 :=
          (by simpa [σ₁, σ₀_x, updateBuf_eq_ite] using hmem : v' = 2 ∧ q' = 30).2
        rw [hq]; norm_num
      · simp [σ₁, σ₀_x, updateBuf_eq_ite] at hmem
    let σ₂ : PPState (Fin 2) (Fin 2) ℤ := ⟨Function.update σ₁.s 0 1, updateBuf σ₁.wb 0 0 []⟩
    have hf₁ : PPFlushStep σ₁ 0 σ₂ := PPFlushStep.flush hwb₁_00 hnf₁
    have hwb₂_10 : σ₂.wb 1 0 = [(2, 30)] := by simp [σ₂, σ₁, σ₀_x, updateBuf_eq_ite]
    have hnf₂ : nextFlush σ₂ 1 0 := by
      rw [nextFlush_iff]
      refine ⟨2, 30, [], hwb₂_10, fun t' x' v' q' hmem hne ↦ ?_⟩
      rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
      · simp [σ₂, σ₁, σ₀_x, updateBuf_eq_ite] at hmem
      · simp [σ₂, σ₁, σ₀_x, updateBuf_eq_ite] at hmem
      · simp at hne
      · simp [σ₂, σ₁, σ₀_x, updateBuf_eq_ite] at hmem
    have hfl₂_eq : (⟨Function.update σ₂.s 0 2, updateBuf σ₂.wb 1 0 []⟩ :
        PPState (Fin 2) (Fin 2) ℤ) = σf := by
      refine PPState.ext (funext fun y ↦ ?_) (funext fun t' ↦ funext fun x' ↦ ?_)
      · rcases fin2_cases y with rfl | rfl <;> simp [σf, σ₂, σ₁, σ₀_x]
      · rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl <;>
          simp [σf, σ₂, σ₁, σ₀_x, updateBuf_eq_ite]
    have hf₂ : PPFlushStep σ₂ 1 σf := hfl₂_eq ▸ PPFlushStep.flush hwb₂_10 hnf₂
    refine ⟨σ₂, ?_, ?_⟩
    · rw [interfPPLiteral_wr_iff]
      exact ⟨σ₁, (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
        ⟨σ₀_x, flPP_refl σ₀_x, PPActStep.write hf20⟩, flPP_single hf₁⟩
    · refine (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
        ⟨σf, flPP_single hf₂, PPActStep.read ?_⟩
      rw [ppVal_of_nil rfl]
      simp [σf]
  · rintro ⟨σm, hT_rd, hI_wr⟩
    obtain ⟨σm', hfl_m, hact_rd⟩ := (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2)
      (VarL := Fin 2) (Val := ℤ)).mp hT_rd
    cases hact_rd with
    | read hv =>
      have hreach2 : ∀ {b : PPState (Fin 2) (Fin 2) ℤ}, flPP σ₀_x b →
          b = σ₀_x ∨ (∀ t x, b.wb t x = []) := by
        intro b hfl
        rw [flPP_iff] at hfl
        induction hfl with
        | refl => left; rfl
        | tail _ hs ih =>
          obtain ⟨t', hflush⟩ := hs
          rcases ih with rfl | hempty
          · cases hflush with
            | @flush x' v' q' w' hwb _ =>
              rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
              · simp [σ₀_x, updateBuf_eq_ite] at hwb
              · simp [σ₀_x, updateBuf_eq_ite] at hwb
              · have hwb' : (v', q') = (2, 30) ∧ w' = [] := by simpa [σ₀_x] using hwb.symm
                rcases hwb' with ⟨hpair, rfl⟩
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                right
                intro t₁ x₁
                rcases fin2_cases t₁ with rfl | rfl <;> rcases fin2_cases x₁ with rfl | rfl <;>
                  simp [σ₀_x, updateBuf_eq_ite]
              · simp [σ₀_x, updateBuf_eq_ite] at hwb
          · cases hflush with
            | @flush x' _ _ _ hwb _ => rw [hempty t' x'] at hwb; cases hwb
      rcases hreach2 hfl_m with rfl | hempty
      · rw [ppVal_of_nil (by simp [σ₀_x, updateBuf_eq_ite])] at hv
        simp [σ₀_x] at hv
      · exact not_interfPPLiteral_empty_same_val hempty (fun _ _ ↦ rfl) (by simp [σf]) hI_wr

/-- **Formalization Note 3c witness (`main.tex:907-911`)**:
On raw `tsPP` (including unreachable states with duplicate timestamps across buffers), axiom **C2**
fails because duplicate minimum timestamps block `nextFlush` permanently. -/
theorem not_c2_raw_pp :
    ¬ (∀ σ σ' t t' a, σ ∈ vmaxPP t a →
        (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T t a σ σ' →
        ∃ τ, vps (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ) vmaxPP σ' τ ∧
          Relation.Comp ((tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T t' a)
            (vps (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ) vmaxPP) σ τ) := by
  intro hc2
  let σ : PPState (Fin 2) (Fin 2) ℤ :=
    ⟨fun _ ↦ 0, updateBuf (updateBuf (fun _ _ ↦ []) 0 0 [(1, 10)]) 1 1 [(2, 10)]⟩
  have hvm : σ ∈ vmaxPP (0 : Fin 2) (.rd (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) := by
    rw [vmaxPP_rd, mem_maxTS_iff]
    left
    have hne : σ.wb 0 0 ≠ [] := by simp [σ, updateBuf_eq_ite]
    refine ⟨hne, fun t' v' q' hmem ↦ ?_⟩
    rcases fin2_cases t' with rfl | rfl
    · have hq : q' = 10 := (by simpa [σ, updateBuf_eq_ite] using hmem : v' = 1 ∧ q' = 10).2
      have hlast : (σ.wb 0 0).getLast hne = (1, 10) := by simp [σ, updateBuf_eq_ite]
      rw [hq, hlast]
    · simp [σ, updateBuf_eq_ite] at hmem
  have hT0 : (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.rd 0 0 1) σ σ := by
    refine (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ, flPP_refl σ, PPActStep.read ?_⟩
    have hbuf : σ.wb 0 0 = [] ++ [(1, 10)] := by simp [σ, updateBuf_eq_ite]
    rw [ppVal_of_append_singleton hbuf]
  obtain ⟨τ, _, σ₁, hT1, _⟩ := hc2 σ σ 0 1 (.rd 0 0 1) hvm hT0
  obtain ⟨σm, hfl, hact⟩ := (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2)
    (Val := ℤ)).mp hT1
  have hσm : σm = σ := by
    clear hact
    rw [flPP_iff] at hfl
    induction hfl with
    | refl => rfl
    | tail _ hs ih =>
      subst ih
      obtain ⟨t', hflush⟩ := hs
      cases hflush with
      | @flush x' v' q' w' hwb hnf =>
        obtain ⟨v₁, q₁, w₁, hwb₁, hlt₁⟩ := nextFlush_iff.mp hnf
        rcases fin2_cases t' with rfl | rfl <;> rcases fin2_cases x' with rfl | rfl
        · have hq₁ : q₁ = 10 := by
            have h' : (1, 10) = (v₁, q₁) ∧ [] = w₁ := by simpa [σ, updateBuf_eq_ite] using hwb₁
            exact (Prod.mk.inj h'.1).2.symm
          have hlt := hlt₁ 1 1 2 10 (by simp [σ]) (Or.inl (by decide))
          rw [hq₁] at hlt; norm_num at hlt
        · simp [σ, updateBuf_eq_ite] at hwb
        · simp [σ, updateBuf_eq_ite] at hwb
        · have hq₁ : q₁ = 10 := by
            have h' : (2, 10) = (v₁, q₁) ∧ [] = w₁ := by simpa [σ] using hwb₁
            exact (Prod.mk.inj h'.1).2.symm
          have hlt := hlt₁ 0 0 1 10 (by simp [σ, updateBuf_eq_ite]) (Or.inl (by decide))
          rw [hq₁] at hlt; norm_num at hlt
  subst hσm
  cases hact with
  | read hv =>
    rw [ppVal_of_nil (by simp [σ, updateBuf_eq_ite])] at hv
    simp [σ] at hv

end PPSOCounterexamples

end Papers.arxiv_2301_07967
