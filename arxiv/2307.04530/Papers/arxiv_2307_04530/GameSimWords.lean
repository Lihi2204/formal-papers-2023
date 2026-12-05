module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.GameSimStabilize

/-!
# Emission Scanner Invariants and Word-List Soundness

This module proves that the emission-scanner indices `yEmitIdx` and `xEmitIdx` incorporate every
short emission from earlier games after stabilization, characterizes plain Kolmogorov complexity
thresholds on `simMachineU` and `simMachineV`, bounds `.hn`/`.nh` `y`-branch emissions, and
establishes universal soundness of `g.yWords` and `g.xWords` at every step `t`.

## Main declarations

* `simGameAt_yEmitIdx_inv`, `simGameAt_xEmitIdx_inv`, `eventually_yEmit_ge`, `eventually_xEmit_ge`.
* `simMachineU_plainComplexity_lt_iff`, `simMachineV_plainComplexity_lt_iff`.
* `emitU_yBranch_spec`, `simGame_words_sound`.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

private lemma list_filter_prefix_length_le {α : Type*} {l₁ l₂ : List α} (p : α → Bool)
    (hpref : l₁ <+: l₂) : (l₁.filter p).length ≤ (l₂.filter p).length := by
  obtain ⟨r, rfl⟩ := hpref
  rw [List.filter_append, List.length_append]
  exact Nat.le_add_right _ _

private lemma list_filter_prefix_getD {α : Type*} {l₁ l₂ : List α} (p : α → Bool)
    (hpref : l₁ <+: l₂) {i : ℕ} (hi : i < (l₁.filter p).length) (d : α) :
    (l₂.filter p).getD i d = (l₁.filter p).getD i d := by
  obtain ⟨r, rfl⟩ := hpref
  rw [List.filter_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD]

private lemma stepBobMove_emitIdx (reg : SimRegime) (g : SimGameData) (b : Bool) :
    (stepBobMove reg g b).1.yEmitIdx = g.yEmitIdx ∧
    (stepBobMove reg g b).1.xEmitIdx = g.xEmitIdx := by
  rw [stepBobMove_def]
  cases b <;> dsimp only <;> split_ifs <;> exact ⟨rfl, rfl⟩

private lemma stepCScannerYCW_emitIdx (reg : SimRegime) (cW : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) :
    (stepCScannerYCW reg cW t g).yEmitIdx = g.yEmitIdx ∧
    (stepCScannerYCW reg cW t g).xEmitIdx = g.xEmitIdx := by
  rw [stepCScannerYCW_def]; dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · rcases evalPlainStep _ _ _ _ with _ | w
    · exact ⟨rfl, rfl⟩
    · dsimp only; rw [addYWord_def]; split_ifs <;> exact ⟨rfl, rfl⟩

private lemma stepCScannerXCW_emitIdx (reg : SimRegime) (cW : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) :
    (stepCScannerXCW reg cW t g).yEmitIdx = g.yEmitIdx ∧
    (stepCScannerXCW reg cW t g).xEmitIdx = g.xEmitIdx := by
  rw [stepCScannerXCW_def]; dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rcases evalPlainStep _ _ _ _ with _ | w
    · exact ⟨rfl, rfl⟩
    · dsimp only; rw [addXWord_def]; split_ifs <;> exact ⟨rfl, rfl⟩

private lemma stepCScannerYEmit_xEmitIdx (reg : SimRegime) (g : SimGameData)
    (emitU : List (List Bool × List Bool)) :
    (stepCScannerYEmit reg g emitU).xEmitIdx = g.xEmitIdx := by
  rw [stepCScannerYEmit_def]; dsimp only
  split_ifs
  · rw [addYWord_def]; split_ifs <;> rfl
  · rfl

private lemma stepCScannerXEmit_yEmitIdx (reg : SimRegime) (g : SimGameData)
    (emitU emitV : List (List Bool × List Bool)) :
    (stepCScannerXEmit reg g emitU emitV).yEmitIdx = g.yEmitIdx := by
  rw [stepCScannerXEmit_def]; dsimp only
  split_ifs <;> first | rfl | (rw [addXWord_def]; split_ifs <;> rfl)

private lemma stepCScannerRed_emitIdx (reg : SimRegime) (cT : Nat.Partrec.Code) (t : ℕ)
    (g : SimGameData) :
    (stepCScannerRed reg cT t g).yEmitIdx = g.yEmitIdx ∧
    (stepCScannerRed reg cT t g).xEmitIdx = g.xEmitIdx := by
  rw [stepCScannerRed_def]; dsimp only
  rcases List.find? _ _ with _ | q <;> exact ⟨rfl, rfl⟩

private def simBobMove (reg : SimRegime) (g : SimGameData) : Option Bool :=
  oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos

private lemma simBobMove_eq (reg : SimRegime) (g : SimGameData) :
    oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos = simBobMove reg g :=
  rfl

/-- Inductive invariant for all emission indices `i < yEmitIdx` in game `k` at step `t`. -/
theorem simGameAt_yEmitIdx_inv (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    ∀ i < (simGameAt reg cW cT k t).yEmitIdx,
      let g := simGameAt reg cW cT k t
      let rel := (simEmitU reg cW cT t).filter fun px ↦ decide (px.1.length < g.n - 7)
      i < rel.length ∧
      let w := (rel.getD i ([], [])).2
      (reg.isTransp g.c = true → w ∈ g.xWords) ∧
      (reg.yIsH g.c = true → w.length = g.n → w ∈ g.yWords) ∧
      (reg.yIsH g.c = false → w ∈ g.yWords) := by
  induction t with
  | zero =>
    intro i hi
    simp [simGameAt_zero, initSimGameData_def] at hi
  | succ t ih =>
    intro i hi
    have hgn_t : (simGameAt reg cW cT k t).n = reg.nAt k := (simGameAt_params reg cW cT k t).1
    have hgc_t : (simGameAt reg cW cT k t).c = reg.cAt k := (simGameAt_params reg cW cT k t).2.1
    have hgn_s : (simGameAt reg cW cT k (t + 1)).n = reg.nAt k :=
      (simGameAt_params reg cW cT k (t + 1)).1
    have hgc_s : (simGameAt reg cW cT k (t + 1)).c = reg.cAt k :=
      (simGameAt_params reg cW cT k (t + 1)).2.1
    have hprefU := simEmitU_prefix reg cW cT t
    have hmono := simGameAt_mono_step reg cW cT k t
    have hlt_old : ∀ j < (simGameAt reg cW cT k t).yEmitIdx,
        let g := simGameAt reg cW cT k (t + 1)
        let rel := (simEmitU reg cW cT (t + 1)).filter fun px ↦ decide (px.1.length < g.n - 7)
        j < rel.length ∧
        let w := (rel.getD j ([], [])).2
        (reg.isTransp g.c = true → w ∈ g.xWords) ∧
        (reg.yIsH g.c = true → w.length = g.n → w ∈ g.yWords) ∧
        (reg.yIsH g.c = false → w ∈ g.yWords) := by
      intro j hj
      obtain ⟨hj_len, hj_tr, hj_yh, hj_yn⟩ := ih j hj
      rw [hgn_t] at hj_len
      have hlen_le := list_filter_prefix_length_le
        (fun px : List Bool × List Bool ↦ decide (px.1.length < reg.nAt k - 7)) hprefU
      have hget := list_filter_prefix_getD
        (fun px : List Bool × List Bool ↦ decide (px.1.length < reg.nAt k - 7)) hprefU
        hj_len ([], [])
      dsimp only
      rw [hgn_s, hgc_s]
      refine ⟨lt_of_lt_of_le hj_len hlen_le, ?_⟩
      rw [hget]
      rw [← hgn_t]
      rw [hgc_t] at hj_tr hj_yh hj_yn
      exact ⟨fun h ↦ hmono.2.2.2.2.2.2.2.1 _ (hj_tr h),
        fun h1 h2 ↦ hmono.2.2.2.2.2.2.2.2 _ (hj_yh h1 h2),
        fun h ↦ hmono.2.2.2.2.2.2.2.2 _ (hj_yn h)⟩
    by_cases hk : k = t.unpair.1
    · subst hk
      have hstep_cases :
          i < (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ∨
          (∃ (g' : SimGameData),
            simGameAt reg cW cT t.unpair.1 (t + 1) = g' ∧
            (simGameAt reg cW cT t.unpair.1 t).yEmitIdx <
              ((simEmitU reg cW cT t).filter fun px ↦
                decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).length ∧
            i = (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ∧
            g' = addYWord reg { simGameAt reg cW cT t.unpair.1 t with
              yEmitIdx := (simGameAt reg cW cT t.unpair.1 t).yEmitIdx + 1 }
              (((simEmitU reg cW cT t).filter fun px ↦
                decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).getD
                (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ([], [])).2) := by
        have hhi := hi
        rw [simGameAt_succ_self, stepGameAtom_def] at hhi
        dsimp only at hhi
        split_ifs at hhi with hnx hny
        · exact Or.inl hhi
        · exact Or.inl hhi
        · rcases hbm : simBobMove reg (simGameAt reg cW cT t.unpair.1 t) with _ | b
          · simp only [simBobMove_eq, hbm] at hhi
            rw [stepCScanner_def] at hhi
            dsimp only at hhi
            split_ifs at hhi with h0 h1 h2 h3
            · rw [(stepCScannerYCW_emitIdx reg cW t _).1] at hhi; exact Or.inl hhi
            · rw [(stepCScannerXCW_emitIdx reg cW t _).1] at hhi; exact Or.inl hhi
            · rw [stepCScannerYEmit_def] at hhi
              dsimp only at hhi
              split_ifs at hhi with hlt
              · have hyidx : (addYWord reg { simGameAt reg cW cT t.unpair.1 t with
                    yEmitIdx := (simGameAt reg cW cT t.unpair.1 t).yEmitIdx + 1 }
                    (((simEmitU reg cW cT t).filter fun px ↦
                      decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).getD
                      (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ([], [])).2).yEmitIdx =
                    (simGameAt reg cW cT t.unpair.1 t).yEmitIdx + 1 := by
                  rw [addYWord_def]; split_ifs <;> rfl
                rw [hyidx] at hhi
                rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt' | rfl
                · exact Or.inl hlt'
                · refine Or.inr ⟨simGameAt reg cW cT t.unpair.1 (t + 1), rfl, hlt, rfl, ?_⟩
                  rw [simGameAt_succ_self, stepGameAtom_def]
                  dsimp only
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                  dsimp only
                  rw [stepCScanner_def]
                  dsimp only
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                    ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                    ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
                    stepCScannerYEmit_def]
                  dsimp only
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
              · exact Or.inl hhi
            · rw [stepCScannerXEmit_yEmitIdx] at hhi; exact Or.inl hhi
            · rw [(stepCScannerRed_emitIdx reg cT t _).1] at hhi; exact Or.inl hhi
          · simp only [simBobMove_eq, hbm] at hhi
            rw [(stepBobMove_emitIdx reg _ b).1] at hhi
            exact Or.inl hhi
      rcases hstep_cases with hi_old | ⟨g', rfl, hlt_rel, rfl, hg'⟩
      · exact hlt_old i hi_old
      · dsimp only
        have hlen_le := list_filter_prefix_length_le
          (fun px : List Bool × List Bool ↦
            decide (px.1.length < reg.nAt t.unpair.1 - 7)) hprefU
        have hlt_s : (simGameAt reg cW cT t.unpair.1 t).yEmitIdx <
            ((simEmitU reg cW cT (t + 1)).filter fun px ↦
              decide (px.1.length < (simGameAt reg cW cT t.unpair.1 (t + 1)).n - 7)).length := by
          rw [hgn_s]; rw [hgn_t] at hlt_rel; exact lt_of_lt_of_le hlt_rel hlen_le
        refine ⟨hlt_s, ?_⟩
        have hget := list_filter_prefix_getD
          (fun px : List Bool × List Bool ↦
            decide (px.1.length < reg.nAt t.unpair.1 - 7)) hprefU
          (by simpa [hgn_t] using hlt_rel) ([], [])
        rw [hgn_s, hget, ← hgn_t, hg']
        set g₀ := simGameAt reg cW cT t.unpair.1 t
        set g1 : SimGameData := { g₀ with yEmitIdx := g₀.yEmitIdx + 1 }
        set w := ((simEmitU reg cW cT t).filter fun px ↦
          decide (px.1.length < g₀.n - 7)).getD g₀.yEmitIdx ([], []) |>.2
        have hinv_t :=
          (simGameInvData_at reg cW cT t.unpair.1 t).choose_spec.choose_spec.choose_spec
        have hc_add : (addYWord reg g1 w).c = g1.c := by rw [addYWord_def]; split_ifs <;> rfl
        have htr_w : reg.isTransp g1.c = true → ∀ u ∈ g1.xWords, u.length = g1.n → u ∈ g1.yWords :=
          fun h u hu hul ↦ hinv_t.htransp_xy h u hu hul
        change (reg.isTransp (addYWord reg g1 w).c = true → w ∈ (addYWord reg g1 w).xWords) ∧
          (reg.yIsH (addYWord reg g1 w).c = true → w.length = g₀.n →
            w ∈ (addYWord reg g1 w).yWords) ∧
          (reg.yIsH (addYWord reg g1 w).c = false → w ∈ (addYWord reg g1 w).yWords)
        rw [hc_add]
        dsimp only [g1]
        rw [addYWord_def]
        by_cases htr : reg.isTransp g₀.c = true
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd htr h]
          by_cases hxw : w ∈ g₀.xWords
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxw h]
            refine ⟨fun _ ↦ hxw, fun _ hwl ↦ htr_w htr w hxw hwl, fun hyf ↦ ?_⟩
            cases reg <;> simp [SimRegime.isTransp_def] at htr
            simp [SimRegime.yIsH_def, htr] at hyf
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxw]
            refine ⟨fun _ ↦ List.mem_cons_self, fun _ hwl ↦ ?_, fun hyf ↦ ?_⟩
            · dsimp only
              split_ifs with hy
              · exact List.mem_cons_self
              · by_contra hnw; exact hy ⟨hwl, hnw⟩
            · cases reg <;> simp [SimRegime.isTransp_def] at htr
              simp [SimRegime.yIsH_def, htr] at hyf
        · have htr_f : reg.isTransp g₀.c = false := Bool.eq_false_iff.mpr htr
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr]
          refine ⟨fun h ↦ absurd h htr, fun hyh hwl ↦ ?_, fun hyf ↦ ?_⟩
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyh h]
            by_cases hc : w.length = g₀.n ∧ w ∉ g₀.yWords
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
              exact List.mem_cons_self
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
              by_contra hnw; exact hc ⟨hwl, hnw⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans hyf) (by decide)]
            by_cases hc : w ∉ g₀.yWords
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
              exact List.mem_cons_self
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
              exact not_not.mp hc
    · rw [simGameAt_succ_ne reg cW cT hk] at hi
      exact hlt_old i hi

/-- Inductive invariant for all emission indices `i < xEmitIdx` in a non-transposed game `k` at
step `t`. -/
theorem simGameAt_xEmitIdx_inv (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    ∀ i < (simGameAt reg cW cT k t).xEmitIdx,
      let g := simGameAt reg cW cT k t
      let src := if reg.sameMachine then simEmitU reg cW cT t else simEmitV reg cW cT t
      let rel := src.filter fun px ↦ decide (px.1.length < g.n - 7)
      reg.isTransp g.c = false ∧ i < rel.length ∧
      let w := (rel.getD i ([], [])).2
      (reg.xIsH g.c = true → w.length = g.n + g.c → w ∈ g.xWords) ∧
      (reg.xIsH g.c = false → w ∈ g.xWords) := by
  induction t with
  | zero =>
    intro i hi
    simp [simGameAt_zero, initSimGameData_def] at hi
  | succ t ih =>
    intro i hi
    have hgn_t : (simGameAt reg cW cT k t).n = reg.nAt k := (simGameAt_params reg cW cT k t).1
    have hgc_t : (simGameAt reg cW cT k t).c = reg.cAt k := (simGameAt_params reg cW cT k t).2.1
    have hgn_s : (simGameAt reg cW cT k (t + 1)).n = reg.nAt k :=
      (simGameAt_params reg cW cT k (t + 1)).1
    have hgc_s : (simGameAt reg cW cT k (t + 1)).c = reg.cAt k :=
      (simGameAt_params reg cW cT k (t + 1)).2.1
    have hprefS : (if reg.sameMachine then simEmitU reg cW cT t else simEmitV reg cW cT t) <+:
        (if reg.sameMachine then simEmitU reg cW cT (t + 1) else simEmitV reg cW cT (t + 1)) := by
      split_ifs
      · exact simEmitU_prefix reg cW cT t
      · exact simEmitV_prefix reg cW cT t
    have hmono := simGameAt_mono_step reg cW cT k t
    have hlt_old : ∀ j < (simGameAt reg cW cT k t).xEmitIdx,
        let g := simGameAt reg cW cT k (t + 1)
        let src := if reg.sameMachine then simEmitU reg cW cT (t + 1)
          else simEmitV reg cW cT (t + 1)
        let rel := src.filter fun px ↦ decide (px.1.length < g.n - 7)
        reg.isTransp g.c = false ∧ j < rel.length ∧
        let w := (rel.getD j ([], [])).2
        (reg.xIsH g.c = true → w.length = g.n + g.c → w ∈ g.xWords) ∧
        (reg.xIsH g.c = false → w ∈ g.xWords) := by
      intro j hj
      obtain ⟨hj_nt, hj_len, hj_xh, hj_xn⟩ := ih j hj
      rw [hgn_t] at hj_len
      have hlen_le := list_filter_prefix_length_le
        (fun px : List Bool × List Bool ↦ decide (px.1.length < reg.nAt k - 7)) hprefS
      have hget := list_filter_prefix_getD
        (fun px : List Bool × List Bool ↦ decide (px.1.length < reg.nAt k - 7)) hprefS
        hj_len ([], [])
      dsimp only
      rw [hgn_s, hgc_s]
      refine ⟨by rw [← hgc_t]; exact hj_nt, lt_of_lt_of_le hj_len hlen_le, ?_⟩
      rw [hget]
      rw [← hgn_t]
      rw [hgc_t] at hj_xh hj_xn
      exact ⟨fun h1 h2 ↦ hmono.2.2.2.2.2.2.2.1 _ (hj_xh h1 h2),
        fun h ↦ hmono.2.2.2.2.2.2.2.1 _ (hj_xn h)⟩
    by_cases hk : k = t.unpair.1
    · subst hk
      have hstep_cases :
          i < (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ∨
          (reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = false ∧
            (simGameAt reg cW cT t.unpair.1 t).xEmitIdx <
              ((if reg.sameMachine then simEmitU reg cW cT t else simEmitV reg cW cT t).filter
                fun px ↦ decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).length ∧
            i = (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ∧
            simGameAt reg cW cT t.unpair.1 (t + 1) = addXWord reg
              { simGameAt reg cW cT t.unpair.1 t with
                xEmitIdx := (simGameAt reg cW cT t.unpair.1 t).xEmitIdx + 1 }
              (((if reg.sameMachine then simEmitU reg cW cT t
                  else simEmitV reg cW cT t).filter fun px ↦
                  decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).getD
                (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).2) := by
        have hhi := hi
        rw [simGameAt_succ_self, stepGameAtom_def] at hhi
        dsimp only at hhi
        split_ifs at hhi with hnx hny
        · exact Or.inl hhi
        · exact Or.inl hhi
        · rcases hbm : simBobMove reg (simGameAt reg cW cT t.unpair.1 t) with _ | b
          · simp only [simBobMove_eq, hbm] at hhi
            rw [stepCScanner_def] at hhi
            dsimp only at hhi
            split_ifs at hhi with h0 h1 h2 h3
            · rw [(stepCScannerYCW_emitIdx reg cW t _).2] at hhi; exact Or.inl hhi
            · rw [(stepCScannerXCW_emitIdx reg cW t _).2] at hhi; exact Or.inl hhi
            · rw [stepCScannerYEmit_xEmitIdx] at hhi; exact Or.inl hhi
            · rw [stepCScannerXEmit_def] at hhi
              dsimp only at hhi
              by_cases htr : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = true
              · simp only [htr, ↓reduceIte] at hhi; exact Or.inl hhi
              · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hhi
                split_ifs at hhi with hsm hlt1 hlt2
                · have hxidx : (addXWord reg { simGameAt reg cW cT t.unpair.1 t with
                      xEmitIdx := (simGameAt reg cW cT t.unpair.1 t).xEmitIdx + 1 }
                      (((simEmitU reg cW cT t).filter fun px ↦
                          decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).getD
                        (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).2).xEmitIdx =
                      (simGameAt reg cW cT t.unpair.1 t).xEmitIdx + 1 := by
                    rw [addXWord_def]; split_ifs <;> rfl
                  rw [hxidx] at hhi
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt' | rfl
                  · exact Or.inl hlt'
                  · refine Or.inr ⟨Bool.eq_false_iff.mpr htr, by simpa [hsm] using hlt1, rfl, ?_⟩
                    rw [simGameAt_succ_self, stepGameAtom_def]
                    dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                    dsimp only
                    rw [stepCScanner_def]
                    dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                      ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                      ite_eq_right_iff.mpr fun h ↦ absurd h h2,
                      ite_eq_left_iff.mpr fun h ↦ absurd h3 h,
                      stepCScannerXEmit_def]
                    dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr,
                      ite_eq_left_iff.mpr fun h ↦ absurd hsm h,
                      ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
                · exact Or.inl hhi
                · have hxidx : (addXWord reg { simGameAt reg cW cT t.unpair.1 t with
                      xEmitIdx := (simGameAt reg cW cT t.unpair.1 t).xEmitIdx + 1 }
                      (((simEmitV reg cW cT t).filter fun px ↦
                          decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)).getD
                        (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).2).xEmitIdx =
                      (simGameAt reg cW cT t.unpair.1 t).xEmitIdx + 1 := by
                    rw [addXWord_def]; split_ifs <;> rfl
                  rw [hxidx] at hhi
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt' | rfl
                  · exact Or.inl hlt'
                  · refine Or.inr ⟨Bool.eq_false_iff.mpr htr,
                      by simpa [Bool.eq_false_iff.mpr hsm] using hlt2, rfl, ?_⟩
                    rw [simGameAt_succ_self, stepGameAtom_def]
                    dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                    dsimp only
                    rw [stepCScanner_def]
                    dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                      ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                      ite_eq_right_iff.mpr fun h ↦ absurd h h2,
                      ite_eq_left_iff.mpr fun h ↦ absurd h3 h,
                      stepCScannerXEmit_def]
                    dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h htr,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hsm,
                      ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h]
                · exact Or.inl hhi
            · rw [(stepCScannerRed_emitIdx reg cT t _).2] at hhi; exact Or.inl hhi
          · simp only [simBobMove_eq, hbm] at hhi
            rw [(stepBobMove_emitIdx reg _ b).2] at hhi
            exact Or.inl hhi
      rcases hstep_cases with hi_old | ⟨hnt, hlt_rel, rfl, hg'⟩
      · exact hlt_old i hi_old
      · dsimp only
        have hlen_le := list_filter_prefix_length_le
          (fun px : List Bool × List Bool ↦
            decide (px.1.length < reg.nAt t.unpair.1 - 7)) hprefS
        have hget := list_filter_prefix_getD
          (fun px : List Bool × List Bool ↦
            decide (px.1.length < reg.nAt t.unpair.1 - 7)) hprefS
          (by simpa [hgn_t] using hlt_rel) ([], [])
        rw [hgn_s, hget, ← hgn_t, hg']
        set g₀ := simGameAt reg cW cT t.unpair.1 t
        set g1 : SimGameData := { g₀ with xEmitIdx := g₀.xEmitIdx + 1 }
        set w := (((if reg.sameMachine then simEmitU reg cW cT t
            else simEmitV reg cW cT t).filter fun px ↦
          decide (px.1.length < g₀.n - 7)).getD g₀.xEmitIdx ([], [])).2
        have hc_add : (addXWord reg g1 w).c = g1.c := by rw [addXWord_def]; split_ifs <;> rfl
        have hlt_s0 : g₀.xEmitIdx <
            ((if reg.sameMachine then simEmitU reg cW cT (t + 1)
              else simEmitV reg cW cT (t + 1)).filter fun px ↦
              decide (px.1.length < g₀.n - 7)).length := by
          rw [hgn_t] at hlt_rel ⊢
          exact lt_of_lt_of_le hlt_rel hlen_le
        refine ⟨by rw [hc_add]; exact hnt, hlt_s0, ?_⟩
        rw [hc_add]
        dsimp only [g1]
        rw [addXWord_def]
        refine ⟨fun hxh hwl ↦ ?_, fun hxf ↦ ?_⟩
        · simp only [hxh, ↓reduceIte]
          by_cases hc : w.length = g₀.n + g₀.c ∧ w ∉ g₀.xWords
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            by_contra hnw; exact hc ⟨hwl, hnw⟩
        · simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : w ∉ g₀.xWords
          · simp [hc]
          · simp only [hc, ↓reduceIte]; exact not_not.mp hc
    · rw [simGameAt_succ_ne reg cW cT hk] at hi
      exact hlt_old i hi

/-- After stabilization, `yEmitIdx` eventually catches up to any filtered `simEmitU` prefix size
`m`. -/
theorem eventually_yEmit_ge {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (t₀ : ℕ) (ht₀ : T ≤ t₀) (m : ℕ)
    (hm : m ≤ ((simEmitU reg cW cT t₀).filter fun px ↦
      decide (px.1.length < (simGameAt reg cW cT k T).n - 7)).length) :
    ∃ t ≥ t₀, m ≤ (simGameAt reg cW cT k t).yEmitIdx := by
  induction m with
  | zero => exact ⟨t₀, le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨t₁, ht₁_ge, hm_le⟩ := ih (Nat.le_of_succ_le hm)
    by_cases hgt : m < (simGameAt reg cW cT k t₁).yEmitIdx
    · exact ⟨t₁, ht₁_ge, hgt⟩
    · obtain ⟨t₂, ht₂_ge, ht₂_k, ht₂_r⟩ := exists_pair_step_eq k t₁ 2 (by omega)
      have hm_le2 : m ≤ (simGameAt reg cW cT k t₂).yEmitIdx :=
        hm_le.trans (simGameAt_yEmitIdx_mono hT (by omega) ht₂_ge)
      by_cases hgt2 : m < (simGameAt reg cW cT k t₂).yEmitIdx
      · exact ⟨t₂, by omega, hgt2⟩
      · have hmeq2 : (simGameAt reg cW cT k t₂).yEmitIdx = m := by omega
        have hsf := ((simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₂)).2
          ht₂_k).2.2.1 ht₂_r
        have hn_eq : (simGameAt reg cW cT k t₂).n = (simGameAt reg cW cT k T).n :=
          ((GameCoreEq_def _ _).mp (hT t₂ (by omega))).1
        have hpref : simEmitU reg cW cT t₀ <+: simEmitU reg cW cT t₂ :=
          simEmitU_prefix_le (by omega)
        have hm_lt2 : m < ((simEmitU reg cW cT t₂).filter fun px ↦
            decide (px.1.length < (simGameAt reg cW cT k t₂).n - 7)).length := by
          rw [hn_eq]
          exact lt_of_lt_of_le (Nat.lt_of_succ_le hm) (list_filter_prefix_length_le _ hpref)
        have hinc := hsf.2.2.1
        rw [hmeq2] at hinc
        simp only [hm_lt2, ↓reduceIte] at hinc
        exact ⟨t₂ + 1, by omega, by omega⟩

/-- After stabilization in a non-transposed game, `xEmitIdx` eventually catches up to any filtered
emission prefix size `m`. -/
theorem eventually_xEmit_ge {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (hnt : reg.isTransp (simGameAt reg cW cT k T).c = false)
    (t₀ : ℕ) (ht₀ : T ≤ t₀) (m : ℕ)
    (hm : m ≤ ((if reg.sameMachine then simEmitU reg cW cT t₀
        else simEmitV reg cW cT t₀).filter fun px ↦
      decide (px.1.length < (simGameAt reg cW cT k T).n - 7)).length) :
    ∃ t ≥ t₀, m ≤ (simGameAt reg cW cT k t).xEmitIdx := by
  induction m with
  | zero => exact ⟨t₀, le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨t₁, ht₁_ge, hm_le⟩ := ih (Nat.le_of_succ_le hm)
    by_cases hgt : m < (simGameAt reg cW cT k t₁).xEmitIdx
    · exact ⟨t₁, ht₁_ge, hgt⟩
    · obtain ⟨t₂, ht₂_ge, ht₂_k, ht₂_r⟩ := exists_pair_step_eq k t₁ 3 (by omega)
      have hm_le2 : m ≤ (simGameAt reg cW cT k t₂).xEmitIdx :=
        hm_le.trans (simGameAt_xEmitIdx_mono hT (by omega) ht₂_ge)
      by_cases hgt2 : m < (simGameAt reg cW cT k t₂).xEmitIdx
      · exact ⟨t₂, by omega, hgt2⟩
      · have hmeq2 : (simGameAt reg cW cT k t₂).xEmitIdx = m := by omega
        have hsf := ((simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₂)).2
          ht₂_k).2.2.2 ht₂_r
        have hcore := (GameCoreEq_def _ _).mp (hT t₂ (by omega))
        have hnc : (simGameAt reg cW cT k t₂).n = (simGameAt reg cW cT k T).n ∧
            (simGameAt reg cW cT k t₂).c = (simGameAt reg cW cT k T).c :=
          ⟨hcore.1, hcore.2.1⟩
        have htr_f : reg.isTransp (simGameAt reg cW cT k t₂).c = false := by
          rw [hnc.2]; exact hnt
        have hpref : (if reg.sameMachine then simEmitU reg cW cT t₀ else simEmitV reg cW cT t₀) <+:
            (if reg.sameMachine then simEmitU reg cW cT t₂ else simEmitV reg cW cT t₂) := by
          split_ifs
          · exact simEmitU_prefix_le (by omega)
          · exact simEmitV_prefix_le (by omega)
        have hm_lt2 : m < ((if reg.sameMachine then simEmitU reg cW cT t₂
            else simEmitV reg cW cT t₂).filter fun px ↦
            decide (px.1.length < (simGameAt reg cW cT k t₂).n - 7)).length := by
          rw [hnc.1]
          exact lt_of_lt_of_le (Nat.lt_of_succ_le hm) (list_filter_prefix_length_le _ hpref)
        have hinc := hsf.2.2.2
        rw [hmeq2, htr_f] at hinc
        simp only [Bool.not_false, true_and, hm_lt2, ↓reduceIte] at hinc
        exact ⟨t₂ + 1, by omega, by omega⟩

/-! ## Machine Complexity Thresholds and Word-List Soundness -/

/-- Exact characterization of `plainComplexityOn (simMachineU reg cW cT) w < m` for `m ≥ reg.e`.
-/
theorem simMachineU_plainComplexity_lt_iff {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {m : ℕ} (hm : reg.e ≤ m) {w : List Bool} :
    plainComplexityOn (simMachineU reg cW cT) w < m ↔
      (∃ q ∈ progsLengthLt (m - reg.e), w ∈ evalPlainCode cW q []) ∨
      (∃ t : ℕ, ∃ p : List Bool, p.length < m ∧ (p, w) ∈ simEmitU reg cW cT t) := by
  rw [plainComplexityOn_lt_iff]
  constructor
  · rintro ⟨p, hlen, hp⟩
    have hplen : p.length < m := Nat.cast_lt.mp hlen
    rw [simMachineU_def] at hp
    by_cases hpref : List.replicate reg.e false <+: p
    · left
      rw [simMachine_mem_iff_of_prefix (simEmitU_prefix reg cW cT) cW reg.e hpref [] w] at hp
      refine ⟨p.drop reg.e, mem_progsLengthLt.mpr ?_, hp⟩
      have he_le : reg.e ≤ p.length := by
        simpa [List.length_replicate] using hpref.length_le
      rw [List.length_drop]
      omega
    · right
      rw [simMachine_mem_iff_of_not_prefix (simEmitU_prefix reg cW cT)
        (nodup_map_fst_simEmitU reg cW cT) cW reg.e hpref [] w] at hp
      exact ⟨hp.2.choose, p, hplen, hp.2.choose_spec⟩
  · rintro (⟨q, hq, hmem⟩ | ⟨t, p, hplen, hmem⟩)
    · refine ⟨List.replicate reg.e false ++ q, ?_, ?_⟩
      · have hqlen : q.length < m - reg.e := mem_progsLengthLt.mp hq
        rw [List.length_append, List.length_replicate]
        exact Nat.cast_lt.mpr (by omega)
      · rw [simMachineU_def, simMachine_mem_iff_of_prefix (simEmitU_prefix reg cW cT) cW reg.e
          ⟨q, rfl⟩ [] w]
        simpa using hmem
    · have hvalid := validEmissionPair_simEmitU reg cW cT t hmem
      rw [ValidEmissionPair_def] at hvalid
      refine ⟨p, Nat.cast_lt.mpr hplen, ?_⟩
      rw [simMachineU_def, simMachine_mem_iff_of_not_prefix (simEmitU_prefix reg cW cT)
        (nodup_map_fst_simEmitU reg cW cT) cW reg.e hvalid.1 [] w]
      exact ⟨rfl, t, hmem⟩

/-- Exact characterization of `plainComplexityOn (simMachineV reg cW cT) w < m` for `m ≥ reg.e`.
-/
theorem simMachineV_plainComplexity_lt_iff {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {m : ℕ} (hm : reg.e ≤ m) {w : List Bool} :
    plainComplexityOn (simMachineV reg cW cT) w < m ↔
      (∃ q ∈ progsLengthLt (m - reg.e), w ∈ evalPlainCode cW q []) ∨
      (∃ t : ℕ, ∃ p : List Bool, p.length < m ∧ (p, w) ∈ simEmitV reg cW cT t) := by
  rw [plainComplexityOn_lt_iff]
  constructor
  · rintro ⟨p, hlen, hp⟩
    have hplen : p.length < m := Nat.cast_lt.mp hlen
    rw [simMachineV_def] at hp
    by_cases hpref : List.replicate reg.e false <+: p
    · left
      rw [simMachine_mem_iff_of_prefix (simEmitV_prefix reg cW cT) cW reg.e hpref [] w] at hp
      refine ⟨p.drop reg.e, mem_progsLengthLt.mpr ?_, hp⟩
      have he_le : reg.e ≤ p.length := by
        simpa [List.length_replicate] using hpref.length_le
      rw [List.length_drop]
      omega
    · right
      rw [simMachine_mem_iff_of_not_prefix (simEmitV_prefix reg cW cT)
        (nodup_map_fst_simEmitV reg cW cT) cW reg.e hpref [] w] at hp
      exact ⟨hp.2.choose, p, hplen, hp.2.choose_spec⟩
  · rintro (⟨q, hq, hmem⟩ | ⟨t, p, hplen, hmem⟩)
    · refine ⟨List.replicate reg.e false ++ q, ?_, ?_⟩
      · have hqlen : q.length < m - reg.e := mem_progsLengthLt.mp hq
        rw [List.length_append, List.length_replicate]
        exact Nat.cast_lt.mpr (by omega)
      · rw [simMachineV_def, simMachine_mem_iff_of_prefix (simEmitV_prefix reg cW cT) cW reg.e
          ⟨q, rfl⟩ [] w]
        simpa using hmem
    · have hvalid := validEmissionPair_simEmitV reg cW cT t hmem
      rw [ValidEmissionPair_def] at hvalid
      refine ⟨p, Nat.cast_lt.mpr hplen, ?_⟩
      rw [simMachineV_def, simMachine_mem_iff_of_not_prefix (simEmitV_prefix reg cW cT)
        (nodup_map_fst_simEmitV reg cW cT) cW reg.e hvalid.1 [] w]
      exact ⟨rfl, t, hmem⟩

private lemma hn_freeProgs_x_gt (k : ℕ) :
    simKh .hn k + simKv .hn k <
      (freeProgs SimRegime.hn.e (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 1)).length := by
  rw [length_freeProgs_of_le (by
    have hn := SimRegime.nAt_ge .hn k
    dsimp only at hn
    simp [SimRegime.e_def]; omega)]
  simp only [simKh_def, simKv_def, SimRegime.e_def]
  have hn := SimRegime.nAt_ge .hn k
  dsimp only at hn
  have hpos : 0 < 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) := Nat.pow_pos (by decide)
  have hpow : 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 1) -
      2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 1 - 7) =
      127 * 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) := by
    rw [show SimRegime.hn.nAt k + SimRegime.hn.cAt k - 1 =
        (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) + 7 by omega,
      show SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8 + 7 - 7 =
        SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8 by omega,
      pow_add, show 2 ^ 7 = 128 by decide,
      show 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) * 128 =
        128 * 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) by ring,
      ← Nat.sub_one_mul]
  have hle1 : 2 ^ (SimRegime.hn.nAt k - 8) ≤
      2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 4) =
      16 * 2 ^ (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) := by
    rw [show SimRegime.hn.nAt k + SimRegime.hn.cAt k - 4 =
        (SimRegime.hn.nAt k + SimRegime.hn.cAt k - 8) + 4 by omega,
      pow_add, show 2 ^ 4 = 16 by decide]
    ring
  rw [hpow, hpow3]
  omega

/-- Any `simEmitU` pair `(p, w)` whose program has length `reg.nAt k - 1` must satisfy
`w ∈ (simGameAt .hn cW cT k t).xWords` in `.hn`, or `w.length = n + c + 1` in non-transposed `.nh`.
-/
theorem emitU_yBranch_spec (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ)
    {px : List Bool × List Bool} (hpx : px ∈ simEmitU reg cW cT t)
    (hlen : px.1.length = reg.nAt k - 1) :
    (reg = .hn → px.2 ∈ (simGameAt reg cW cT k t).xWords) ∧
    (reg = .nh → 0 < reg.cAt k → px.2.length = reg.nAt k + reg.cAt k + 1) := by
  induction t generalizing px with
  | zero => simp [simEmitU_def, runSim_zero, initSimState_def] at hpx
  | succ t ih =>
    rw [simEmitU_succ, List.mem_append] at hpx
    have hmono := simGameAt_mono_step reg cW cT k t
    rcases hpx with hpx | hpx
    · obtain ⟨ih1, ih2⟩ := ih hpx hlen
      exact ⟨fun hr ↦ hmono.2.2.2.2.2.2.2.1 _ (ih1 hr), ih2⟩
    · have hn0 := SimRegime.nAt_ge reg k
      have hk_eq : t.unpair.1 = k := by
        obtain ⟨gh₀, aX₀, aY₀, hinv₀⟩ := simGameInvData_at reg cW cT t.unpair.1 t
        obtain ⟨hgn₀, hgc₀, hgs₀⟩ := simGameAt_params reg cW cT t.unpair.1 t
        have hnodupU := nodup_map_fst_simEmitU reg cW cT t
        have hnodupV := nodup_map_fst_simEmitV reg cW cT t
        obtain ⟨_, _, _, _, hresU_all, _⟩ :=
          stepGameAtom_inv hinv₀ hnodupU hnodupV hgn₀ hgc₀ hgs₀
        have hresU := hresU_all px hpx
        have hlen1 : reg.nAt t.unpair.1 - 1 ≤ px.1.length ∧
            px.1.length ≤ reg.nAt t.unpair.1 + reg.cAt t.unpair.1 - 1 := by
          rw [← hgn₀, ← hgc₀]
          have hn1 := SimRegime.nAt_ge reg t.unpair.1
          split_ifs at hresU
          · rw [length_of_mem_freeProgs_take hresU.1]; omega
          · rcases hresU with h1 | h2
            · rw [length_of_mem_freeProgs_take h1.1]; omega
            · rw [length_of_mem_freeProgs_take h2.2.1]; omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hlt; omega
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hlt; omega
      have hgn : (simGameAt reg cW cT t.unpair.1 t).n = reg.nAt k := by
        rw [hk_eq]; exact (simGameAt_params reg cW cT k t).1
      have hgc : (simGameAt reg cW cT t.unpair.1 t).c = reg.cAt k := by
        rw [hk_eq]; exact (simGameAt_params reg cW cT k t).2.1
      rw [stepGameAtom_def] at hpx
      dsimp only at hpx
      split_ifs at hpx with hnx hny
      · cases hpx
      · cases hpx
      · rcases hbm : oneStepBobMove
            (simGameAt reg cW cT t.unpair.1 t).redCells
            (simGameAt reg cW cT t.unpair.1 t).anchor
            (reg.fOf (simGameAt reg cW cT t.unpair.1 t).c)
            (simGameAt reg cW cT t.unpair.1 t).curJ
            (simGameAt reg cW cT t.unpair.1 t).xPos
            (simGameAt reg cW cT t.unpair.1 t).yPos with _ | b
        · simp only [hbm] at hpx
          cases hpx
        · simp only [hbm] at hpx
          rw [stepBobMove_def] at hpx
          dsimp only at hpx
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpx
            by_cases hsame : reg.sameMachine = true
            · simp only [hsame, ↓reduceIte, List.mem_singleton] at hpx
              subst hpx
              refine ⟨fun hr ↦ ?_, fun hr hc ↦ ?_⟩
              · subst hr
                have htr : SimRegime.hn.isTransp (simGameAt .hn cW cT t.unpair.1 t).c = false :=
                  SimRegime.isTransp_def .hn _
                have hfree : (simGameAt .hn cW cT t.unpair.1 t).usedX <
                    (freeProgs SimRegime.hn.e ((simGameAt .hn cW cT t.unpair.1 t).n +
                      (simGameAt .hn cW cT t.unpair.1 t).c - 1)).length := by
                  obtain ⟨gh₀, aX₀, aY₀, hinv₀⟩ := simGameInvData_at .hn cW cT t.unpair.1 t
                  have hu := hinv₀.hused_le
                  have hud : SimRegime.hn.useDiag (simGameAt .hn cW cT t.unpair.1 t).c = true :=
                    SimRegime.useDiag_def .hn _
                  simp only [htr, Bool.false_eq_true, ↓reduceIte, hud, ↓reduceIte] at hu
                  have hbh := hinv₀.hbobHoriz_le
                  have hbv := hinv₀.hbobVert_le
                  have hfreex := hn_freeProgs_x_gt t.unpair.1
                  rw [(simGameAt_params .hn cW cT t.unpair.1 t).1,
                    (simGameAt_params .hn cW cT t.unpair.1 t).2.1]
                  omega
                dsimp only at hlen
                simp only [htr, Bool.false_eq_true, ↓reduceIte] at hlen
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfree,
                  Option.getD_some] at hlen
                have hlen_px := (mem_freeProgs.mp (List.getElem_mem hfree)).1
                rw [hlen_px, hgn, hgc] at hlen
                have hcp : 0 < SimRegime.hn.cAt k := by simp [SimRegime.cAt_def]
                have hn_pos : 0 < SimRegime.hn.nAt k := by
                  have h0 := SimRegime.nAt_ge .hn k; dsimp only at h0; omega
                omega
              · subst hr
                obtain ⟨gh₀, aX₀, aY₀, hinv₀⟩ := simGameInvData_at .nh cW cT t.unpair.1 t
                obtain ⟨gh', aX', aY', hinv', hresU_all, _⟩ := stepGameAtom_inv hinv₀
                  (nodup_map_fst_simEmitU .nh cW cT t) (nodup_map_fst_simEmitV .nh cW cT t)
                  (simGameAt_params .nh cW cT t.unpair.1 t).1
                  (simGameAt_params .nh cW cT t.unpair.1 t).2.1
                  (simGameAt_params .nh cW cT t.unpair.1 t).2.2
                have hmem_s : (stepGameAtom .nh cW cT t (simGameAt .nh cW cT t.unpair.1 t)
                    (simEmitU .nh cW cT t) (simEmitV .nh cW cT t)).2.1 =
                    [((freeProgs SimRegime.nh.e ((simGameAt .nh cW cT t.unpair.1 t).n +
                        (simGameAt .nh cW cT t.unpair.1 t).c - 1)).getD
                        (if SimRegime.nh.isTransp (simGameAt .nh cW cT t.unpair.1 t).c then
                          (simGameAt .nh cW cT t.unpair.1 t).usedX +
                            (simGameAt .nh cW cT t.unpair.1 t).usedY
                        else (simGameAt .nh cW cT t.unpair.1 t).usedX) [],
                      if SimRegime.nh.xIsH (simGameAt .nh cW cT t.unpair.1 t).c then
                        (wordsOfLength ((simGameAt .nh cW cT t.unpair.1 t).n +
                          (simGameAt .nh cW cT t.unpair.1 t).c)).getD
                          (simGameAt .nh cW cT t.unpair.1 t).xPos []
                      else freshWord ((simGameAt .nh cW cT t.unpair.1 t).n +
                        (simGameAt .nh cW cT t.unpair.1 t).c + 1)
                        (simGameAt .nh cW cT t.unpair.1 t).xWords)] := by
                  rw [stepGameAtom_def]; dsimp only
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hny, hbm]
                  dsimp only; rw [stepBobMove_def]; dsimp only
                  simp only [Bool.false_eq_true, ↓reduceIte, hsame]
                have husedY_eq : (stepGameAtom .nh cW cT t (simGameAt .nh cW cT t.unpair.1 t)
                    (simEmitU .nh cW cT t) (simEmitV .nh cW cT t)).1.usedY =
                    (simGameAt .nh cW cT t.unpair.1 t).usedY := by
                  rw [stepGameAtom_def]; dsimp only
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hny, hbm]
                  dsimp only; rw [stepBobMove_def]; dsimp only
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> rfl
                have hres := hresU_all _ (hmem_s ▸ List.mem_cons_self)
                have htr_f : SimRegime.nh.isTransp (simGameAt .nh cW cT t.unpair.1 t).c =
                    false := by
                  rw [hgc, SimRegime.isTransp_def]; simp [Nat.ne_of_gt hc]
                simp only [htr_f, Bool.false_eq_true, ↓reduceIte, husedY_eq] at hres hlen
                rcases hres with h1 | h2
                · omega
                · rw [length_of_mem_freeProgs_take h2.2.1, hgn, hgc] at hlen
                  have hn_pos : 0 < SimRegime.nh.nAt k := by
                    have h0 := SimRegime.nAt_ge .nh k; dsimp only at h0; omega
                  omega
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsame] at hpx
              cases hpx
          · simp only [↓reduceIte] at hpx
            by_cases hyish : reg.yIsH (simGameAt reg cW cT t.unpair.1 t).c = true
            · simp only [hyish, ↓reduceIte] at hpx
              have hne_y : ¬((wordsOfLength (simGameAt reg cW cT t.unpair.1 t).n).getD
                  (simGameAt reg cW cT t.unpair.1 t).yPos [] ∈
                  (simGameAt reg cW cT t.unpair.1 t).yWords) := by
                intro hyw
                apply hny
                rw [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hyish, hyw⟩
              by_cases hud : reg.useDiag (simGameAt reg cW cT t.unpair.1 t).c = true
              · simp only [hud, ↓reduceIte] at hpx
                by_cases hcond : (!reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c &&
                    decide ((wordsOfLength (simGameAt reg cW cT t.unpair.1 t).n).getD
                      (simGameAt reg cW cT t.unpair.1 t).yPos [] ∈
                      (simGameAt reg cW cT t.unpair.1 t).xWords)) = true
                · simp only [hcond, ↓reduceIte] at hpx
                  rcases List.mem_cons.mp hpx with rfl | hpx
                  · refine ⟨fun hr ↦ ?_, fun hr hc ↦ ?_⟩
                    · subst hr
                      rw [← hk_eq, simGameAt_succ_self, stepGameAtom_def]
                      dsimp only
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hny, hbm]
                      dsimp only
                      rw [stepBobMove_def]
                      dsimp only
                      simp only [↓reduceIte, hyish, hud, hcond]
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      exact List.mem_cons_of_mem _ hcond.2
                    · rw [hgc, SimRegime.yIsH_def] at hyish
                      subst hr
                      simp [Nat.ne_of_gt hc] at hyish
                  · simp only [List.mem_singleton] at hpx
                    subst hpx
                    refine ⟨fun hr ↦ ?_, fun hr hc ↦ ?_⟩
                    · subst hr
                      have hfree : (simGameAt .hn cW cT t.unpair.1 t).usedX <
                          (freeProgs SimRegime.hn.e ((simGameAt .hn cW cT t.unpair.1 t).n +
                            (simGameAt .hn cW cT t.unpair.1 t).c - 1)).length := by
                        obtain ⟨gh₀, aX₀, aY₀, hinv₀⟩ := simGameInvData_at .hn cW cT t.unpair.1 t
                        have hu := hinv₀.hused_le
                        have htr : SimRegime.hn.isTransp (simGameAt .hn cW cT t.unpair.1 t).c =
                            false := SimRegime.isTransp_def .hn _
                        simp only [htr, Bool.false_eq_true, ↓reduceIte, hud, ↓reduceIte] at hu
                        have hbh := hinv₀.hbobHoriz_le
                        have hbv := hinv₀.hbobVert_le
                        have hfreex := hn_freeProgs_x_gt t.unpair.1
                        rw [(simGameAt_params .hn cW cT t.unpair.1 t).1,
                          (simGameAt_params .hn cW cT t.unpair.1 t).2.1]
                        omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfree,
                        Option.getD_some] at hlen
                      have hlen_px := (mem_freeProgs.mp (List.getElem_mem hfree)).1
                      dsimp only at hlen
                      rw [hlen_px, hgn, hgc] at hlen
                      have hcp : 0 < SimRegime.hn.cAt k := by simp [SimRegime.cAt_def]
                      have hn_pos : 0 < SimRegime.hn.nAt k := by
                        have h0 := SimRegime.nAt_ge .hn k; dsimp only at h0; omega
                      omega
                    · rw [hgc, SimRegime.yIsH_def] at hyish
                      subst hr
                      simp [Nat.ne_of_gt hc] at hyish
                · have hcond_f : (!reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c &&
                      decide ((wordsOfLength (simGameAt reg cW cT t.unpair.1 t).n).getD
                        (simGameAt reg cW cT t.unpair.1 t).yPos [] ∈
                        (simGameAt reg cW cT t.unpair.1 t).xWords)) = false :=
                    Bool.eq_false_iff.mpr hcond
                  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hpx
                  rcases List.mem_cons.mp hpx with rfl | hnil
                  · refine ⟨fun hr ↦ ?_, fun hr hc ↦ ?_⟩
                    · subst hr
                      rw [← hk_eq, simGameAt_succ_self, stepGameAtom_def]
                      dsimp only
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hny, hbm]
                      dsimp only
                      rw [stepBobMove_def]
                      dsimp only
                      simp only [↓reduceIte, hyish, hud, hcond_f]
                      have hnxw : (wordsOfLength (simGameAt .hn cW cT t.unpair.1 t).n).getD
                          (simGameAt .hn cW cT t.unpair.1 t).yPos [] ∉
                          (simGameAt .hn cW cT t.unpair.1 t).xWords := by
                        intro hm
                        apply hcond
                        simp only [Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨by simp [SimRegime.isTransp_def], hm⟩
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd (of_decide_eq_true h) hnxw]
                      exact List.mem_cons_self
                    · rw [hgc, SimRegime.yIsH_def] at hyish
                      subst hr
                      simp [Nat.ne_of_gt hc] at hyish
                  · cases hnil
              · simp only [hud, Bool.false_eq_true, ↓reduceIte] at hpx
                rcases List.mem_cons.mp hpx with rfl | hnil
                · refine ⟨fun hr ↦ ?_, fun hr hc ↦ ?_⟩
                  · subst hr
                    simp [SimRegime.useDiag_def] at hud
                  · rw [hgc, SimRegime.yIsH_def] at hyish
                    subst hr
                    simp [Nat.ne_of_gt hc] at hyish
                · cases hnil
            · simp only [hyish, Bool.false_eq_true, ↓reduceIte] at hpx
              rcases List.mem_cons.mp hpx with rfl | hnil
              · refine ⟨fun hr ↦ ?_, fun hr hc ↦ ?_⟩
                · subst hr
                  simp [SimRegime.yIsH_def] at hyish
                · subst hr
                  dsimp only
                  rw [length_freshWord, hgn, hgc]
              · cases hnil

/-- Universal soundness of tracked simple words `g.yWords` and `g.xWords` in game `k` at every
step `t`. -/
theorem simGame_words_sound (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    let g := simGameAt reg cW cT k t
    let n := reg.nAt k
    let c := reg.cAt k
    (∀ w ∈ g.yWords, plainComplexityOn (simMachineU reg cW cT) w < n) ∧
    (∀ w ∈ g.xWords, plainComplexityOn (if reg.sameMachine then simMachineU reg cW cT
      else simMachineV reg cW cT) w < n + c) := by
  induction t with
  | zero =>
    simp [simGameAt_zero, initSimGameData_def]
  | succ t ih =>
    have hn_ge := SimRegime.nAt_ge reg k
    have he_n : reg.e ≤ reg.nAt k := by
      cases reg <;> simp [SimRegime.e_def] <;> dsimp only at hn_ge <;> omega
    have he_nc : reg.e ≤ reg.nAt k + reg.cAt k := by omega
    by_cases hk : k = t.unpair.1
    · subst hk
      obtain ⟨gh₀, aX₀, aY₀, hinv₀⟩ := simGameInvData_at reg cW cT t.unpair.1 t
      obtain ⟨hgn₀, hgc₀, hgs₀⟩ := simGameAt_params reg cW cT t.unpair.1 t
      have hnodupU := nodup_map_fst_simEmitU reg cW cT t
      have hnodupV := nodup_map_fst_simEmitV reg cW cT t
      obtain ⟨gh', aX', aY', hinv', hresU, hresV, hux_mono, _⟩ :=
        stepGameAtom_inv hinv₀ hnodupU hnodupV hgn₀ hgc₀ hgs₀
      have hpair_memU : ∀ px, px ∈ (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
          (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.1 →
          px ∈ simEmitU reg cW cT (t + 1) := by
        intro px hpx
        rw [simEmitU_succ]
        exact List.mem_append_right _ hpx
      have hpair_memV : ∀ px, px ∈ (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
          (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.2 →
          px ∈ simEmitV reg cW cT (t + 1) := by
        intro px hpx
        rw [simEmitV_succ]
        exact List.mem_append_right _ hpx
      let M := if reg.sameMachine then simMachineU reg cW cT else simMachineV reg cW cT
      change (∀ w ∈ (simGameAt reg cW cT t.unpair.1 t).yWords,
          plainComplexityOn (simMachineU reg cW cT) w < ↑(reg.nAt t.unpair.1)) ∧
        (∀ w ∈ (simGameAt reg cW cT t.unpair.1 t).xWords,
          plainComplexityOn M w < ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1)) at ih
      change (∀ w ∈ (simGameAt reg cW cT t.unpair.1 (t + 1)).yWords,
          plainComplexityOn (simMachineU reg cW cT) w < ↑(reg.nAt t.unpair.1)) ∧
        (∀ w ∈ (simGameAt reg cW cT t.unpair.1 (t + 1)).xWords,
          plainComplexityOn M w < ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1))
      rw [simGameAt_succ_self, stepGameAtom_def]
      dsimp only
      by_cases hnx : (reg.xIsH (simGameAt reg cW cT t.unpair.1 t).c &&
          decide ((wordsOfLength ((simGameAt reg cW cT t.unpair.1 t).n +
            (simGameAt reg cW cT t.unpair.1 t).c)).getD
            (simGameAt reg cW cT t.unpair.1 t).xPos [] ∈
            (simGameAt reg cW cT t.unpair.1 t).xWords)) = true
      · simp only [hnx, ↓reduceIte]; exact ih
      · simp only [Bool.eq_false_iff.mpr hnx, Bool.false_eq_true, ↓reduceIte]
        by_cases hny : (reg.yIsH (simGameAt reg cW cT t.unpair.1 t).c &&
            decide ((wordsOfLength (simGameAt reg cW cT t.unpair.1 t).n).getD
              (simGameAt reg cW cT t.unpair.1 t).yPos [] ∈
              (simGameAt reg cW cT t.unpair.1 t).yWords)) = true
        · simp only [hny, ↓reduceIte]; exact ih
        · simp only [Bool.eq_false_iff.mpr hny, Bool.false_eq_true, ↓reduceIte]
          rcases hbm : simBobMove reg (simGameAt reg cW cT t.unpair.1 t) with _ | b
          · simp only [simBobMove_eq, hbm]
            rw [stepCScanner_def]
            dsimp only
            split_ifs
            · rw [stepCScannerYCW_def]; dsimp only
              split_ifs with hlen0
              · exact ih
              · rcases hst : evalPlainStep cW _ [] t with _ | w
                · exact ih
                · have hmem : w ∈ evalPlainCode cW _ [] :=
                    mem_evalPlainCode_of_mem_evalPlainStep hst
                  have hqlen : ((progsLengthLt ((simGameAt reg cW cT t.unpair.1 t).n -
                      reg.e)).getD ((simGameAt reg cW cT t.unpair.1 t).yCWIdx %
                      (progsLengthLt ((simGameAt reg cW cT t.unpair.1 t).n -
                        reg.e)).length) []) ∈
                      progsLengthLt ((simGameAt reg cW cT t.unpair.1 t).n - reg.e) := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (Nat.mod_lt _ (Nat.pos_of_ne_zero hlen0)),
                      Option.getD_some]
                    exact List.getElem_mem _
                  have hcwU : plainComplexityOn (simMachineU reg cW cT) w < reg.nAt t.unpair.1 := by
                    rw [simMachineU_plainComplexity_lt_iff he_n]
                    left; exact ⟨_, by rwa [← hgn₀], hmem⟩
                  dsimp only
                  rw [addYWord_def]
                  have hcwM_tr : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = true →
                      plainComplexityOn M w < ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                    intro htr
                    have hlt : (reg.nAt t.unpair.1 : ℕ∞) ≤
                        ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) :=
                      Nat.cast_le.mpr (Nat.le_add_right _ _)
                    have hs : reg.sameMachine = true := by
                      cases reg <;> simp [SimRegime.isTransp_def,
                        SimRegime.sameMachine_def] at htr ⊢
                    simpa [M, hs] using hcwU.trans_le hlt
                  split_ifs with htr <;> first
                    | exact ih
                    | refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
                        dsimp only at hu <;>
                        rcases List.mem_cons.mp hu with rfl | hu
                      · exact hcwU
                      · exact ih.1 u hu
                      · exact hcwM_tr htr
                      · exact ih.2 u hu
                    | refine ⟨fun u hu ↦ by dsimp only at hu; exact ih.1 u hu, fun u hu ↦ ?_⟩
                      dsimp only at hu
                      rcases List.mem_cons.mp hu with rfl | hu
                      · exact hcwM_tr htr
                      · exact ih.2 u hu
                    | refine ⟨fun u hu ↦ ?_, fun u hu ↦ by dsimp only at hu; exact ih.2 u hu⟩
                      dsimp only at hu
                      rcases List.mem_cons.mp hu with rfl | hu
                      · exact hcwU
                      · exact ih.1 u hu
            · rw [stepCScannerXCW_def]; dsimp only
              split_ifs with htr hlen0
              · exact ih
              · exact ih
              · rcases hst : evalPlainStep cW _ [] t with _ | w
                · exact ih
                · have hmem : w ∈ evalPlainCode cW _ [] :=
                    mem_evalPlainCode_of_mem_evalPlainStep hst
                  have hqlen : ((progsLengthLt ((simGameAt reg cW cT t.unpair.1 t).n +
                      (simGameAt reg cW cT t.unpair.1 t).c - reg.e)).getD
                      ((simGameAt reg cW cT t.unpair.1 t).xCWIdx %
                      (progsLengthLt ((simGameAt reg cW cT t.unpair.1 t).n +
                        (simGameAt reg cW cT t.unpair.1 t).c - reg.e)).length) []) ∈
                      progsLengthLt ((simGameAt reg cW cT t.unpair.1 t).n +
                        (simGameAt reg cW cT t.unpair.1 t).c - reg.e) := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (Nat.mod_lt _ (Nat.pos_of_ne_zero hlen0)),
                      Option.getD_some]
                    exact List.getElem_mem _
                  have hcwM : plainComplexityOn M w <
                      ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                    dsimp only [M]
                    rw [← Nat.cast_add]
                    split_ifs
                    · rw [simMachineU_plainComplexity_lt_iff he_nc]
                      left; exact ⟨_, by rwa [← hgn₀, ← hgc₀], hmem⟩
                    · rw [simMachineV_plainComplexity_lt_iff he_nc]
                      left; exact ⟨_, by rwa [← hgn₀, ← hgc₀], hmem⟩
                  dsimp only
                  rw [addXWord_def]
                  split_ifs <;> first
                    | exact ih
                    | refine ⟨fun u hu ↦ by dsimp only at hu; exact ih.1 u hu, fun u hu ↦ ?_⟩
                      dsimp only at hu
                      rcases List.mem_cons.mp hu with rfl | hu
                      · exact hcwM
                      · exact ih.2 u hu
            · rw [stepCScannerYEmit_def]; dsimp only
              split_ifs with hlt
              · set rel := (simEmitU reg cW cT t).filter fun px ↦
                  decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)
                have hmem_rel :
                    rel.getD (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ([], []) ∈ rel := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                  exact List.getElem_mem hlt
                have hfilt := List.mem_filter.mp hmem_rel
                have hlt_n : (rel.getD (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ([],
                  [])).1.length <
                    reg.nAt t.unpair.1 := by
                  have h1 := of_decide_eq_true hfilt.2
                  rw [hgn₀] at h1; omega
                have hU : plainComplexityOn (simMachineU reg cW cT)
                    (rel.getD (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ([], [])).2 <
                    reg.nAt t.unpair.1 := by
                  rw [simMachineU_plainComplexity_lt_iff he_n]
                  right; exact ⟨t, _, hlt_n, hfilt.1⟩
                have hUM_tr : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = true →
                    plainComplexityOn M
                      (rel.getD (simGameAt reg cW cT t.unpair.1 t).yEmitIdx ([], [])).2 <
                      ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                  intro htr
                  have hlt' : (reg.nAt t.unpair.1 : ℕ∞) ≤
                      ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) :=
                    Nat.cast_le.mpr (Nat.le_add_right _ _)
                  have hs : reg.sameMachine = true := by
                    cases reg <;> simp [SimRegime.isTransp_def,
                      SimRegime.sameMachine_def] at htr ⊢
                  simpa [M, hs] using hU.trans_le hlt'
                rw [addYWord_def]
                split_ifs with htr <;> first
                  | exact ih
                  | refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
                      dsimp only at hu <;>
                      rcases List.mem_cons.mp hu with rfl | hu
                    · exact hU
                    · exact ih.1 u hu
                    · exact hUM_tr htr
                    · exact ih.2 u hu
                  | refine ⟨fun u hu ↦ by dsimp only at hu; exact ih.1 u hu, fun u hu ↦ ?_⟩
                    dsimp only at hu
                    rcases List.mem_cons.mp hu with rfl | hu
                    · exact hUM_tr htr
                    · exact ih.2 u hu
                  | refine ⟨fun u hu ↦ ?_, fun u hu ↦ by dsimp only at hu; exact ih.2 u hu⟩
                    dsimp only at hu
                    rcases List.mem_cons.mp hu with rfl | hu
                    · exact hU
                    · exact ih.1 u hu
              · exact ih
            · rw [stepCScannerXEmit_def]; dsimp only
              by_cases htr : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = true
              · simp only [htr, ↓reduceIte]; exact ih
              · simp only [htr, Bool.false_eq_true, ↓reduceIte]
                by_cases hsame : reg.sameMachine = true
                · simp only [hsame, ↓reduceIte]
                  split_ifs with hlt1
                  · set rel := (simEmitU reg cW cT t).filter fun px ↦
                      decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)
                    have hmem_rel :
                        rel.getD (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], []) ∈ rel := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
                        Option.getD_some]
                      exact List.getElem_mem hlt1
                    have hfilt := List.mem_filter.mp hmem_rel
                    have hlt_nc :
                        (rel.getD (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).1.length <
                          reg.nAt t.unpair.1 + reg.cAt t.unpair.1 := by
                      have h1 := of_decide_eq_true hfilt.2
                      rw [hgn₀] at h1; omega
                    have hU : plainComplexityOn M
                        (rel.getD (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).2 <
                        ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                      dsimp only [M]
                      simp only [hsame, ↓reduceIte]
                      rw [← Nat.cast_add, simMachineU_plainComplexity_lt_iff he_nc]
                      right; exact ⟨t, _, hlt_nc, hfilt.1⟩
                    rw [addXWord_def]
                    split_ifs <;> first
                      | exact ih
                      | refine ⟨fun u hu ↦ by dsimp only at hu; exact ih.1 u hu, fun u hu ↦ ?_⟩
                        dsimp only at hu
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact hU
                        · exact ih.2 u hu
                  · exact ih
                · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
                  split_ifs with hlt2
                  · set rel := (simEmitV reg cW cT t).filter fun px ↦
                      decide (px.1.length < (simGameAt reg cW cT t.unpair.1 t).n - 7)
                    have hmem_rel :
                        rel.getD (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], []) ∈ rel := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2,
                        Option.getD_some]
                      exact List.getElem_mem hlt2
                    have hfilt := List.mem_filter.mp hmem_rel
                    have hlt_nc :
                        (rel.getD (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).1.length <
                          reg.nAt t.unpair.1 + reg.cAt t.unpair.1 := by
                      have h1 := of_decide_eq_true hfilt.2
                      rw [hgn₀] at h1; omega
                    have hV : plainComplexityOn M
                        (rel.getD (simGameAt reg cW cT t.unpair.1 t).xEmitIdx ([], [])).2 <
                        ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                      dsimp only [M]
                      simp only [hsame, Bool.false_eq_true, ↓reduceIte]
                      rw [← Nat.cast_add, simMachineV_plainComplexity_lt_iff he_nc]
                      right; exact ⟨t, _, hlt_nc, hfilt.1⟩
                    rw [addXWord_def]
                    split_ifs <;> first
                      | exact ih
                      | refine ⟨fun u hu ↦ by dsimp only at hu; exact ih.1 u hu, fun u hu ↦ ?_⟩
                        dsimp only at hu
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact hV
                        · exact ih.2 u hu
                  · exact ih
            · rw [stepCScannerRed_def]; dsimp only
              rcases List.find? _ _ with _ | q <;> exact ih
          · simp only [simBobMove_eq, hbm]
            rw [stepBobMove_def]
            dsimp only
            have hn_pos : 0 < reg.nAt t.unpair.1 := by
              cases reg <;> exact Nat.lt_of_lt_of_le (by decide) (SimRegime.nAt_ge _ _)
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              set pX := (freeProgs reg.e ((simGameAt reg cW cT t.unpair.1 t).n +
                (simGameAt reg cW cT t.unpair.1 t).c - 1)).getD
                (if reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c then
                  (simGameAt reg cW cT t.unpair.1 t).usedX +
                    (simGameAt reg cW cT t.unpair.1 t).usedY
                else (simGameAt reg cW cT t.unpair.1 t).usedX) []
              set wX := if reg.xIsH (simGameAt reg cW cT t.unpair.1 t).c then
                (wordsOfLength ((simGameAt reg cW cT t.unpair.1 t).n +
                  (simGameAt reg cW cT t.unpair.1 t).c)).getD
                  (simGameAt reg cW cT t.unpair.1 t).xPos [] else
                freshWord ((simGameAt reg cW cT t.unpair.1 t).n +
                  (simGameAt reg cW cT t.unpair.1 t).c + 1)
                  (simGameAt reg cW cT t.unpair.1 t).xWords
              have hM : plainComplexityOn M wX <
                  ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                dsimp only [M]
                by_cases hs : reg.sameMachine = true
                · simp only [hs, ↓reduceIte]
                  have hmem : (pX, wX) ∈ (stepGameAtom reg cW cT t
                      (simGameAt reg cW cT t.unpair.1 t)
                      (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.1 := by
                    rw [stepGameAtom_def]; dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                    dsimp only
                    rw [stepBobMove_def]
                    dsimp only
                    simp only [Bool.false_eq_true, ↓reduceIte, hs, List.mem_singleton]
                    rfl
                  have hr := hresU (pX, wX) hmem
                  have hlen : pX.length ≤ reg.nAt t.unpair.1 + reg.cAt t.unpair.1 - 1 := by
                    rw [← hgn₀, ← hgc₀]
                    split_ifs at hr with htr
                    · rw [length_of_mem_freeProgs_take hr.1]; omega
                    · rcases hr with h1 | h2
                      · rw [length_of_mem_freeProgs_take h1.1]; omega
                      · rw [length_of_mem_freeProgs_take h2.2.1]
                  have hlt_nc : pX.length < reg.nAt t.unpair.1 + reg.cAt t.unpair.1 := by
                    omega
                  rw [← Nat.cast_add, simMachineU_plainComplexity_lt_iff he_nc]
                  right; exact ⟨t + 1, pX, hlt_nc, hpair_memU _ hmem⟩
                · simp only [hs, Bool.false_eq_true, ↓reduceIte]
                  have hmem : (pX, wX) ∈ (stepGameAtom reg cW cT t
                      (simGameAt reg cW cT t.unpair.1 t)
                      (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.2 := by
                    rw [stepGameAtom_def]; dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                    dsimp only
                    rw [stepBobMove_def]
                    dsimp only
                    simp only [Bool.false_eq_true, ↓reduceIte, hs, List.mem_singleton]
                    rfl
                  have hr := hresV (pX, wX) hmem
                  have hlen : pX.length = reg.nAt t.unpair.1 + reg.cAt t.unpair.1 - 1 := by
                    rw [← hgn₀, ← hgc₀, length_of_mem_freeProgs_take hr.2.1]
                  have hlt_nc : pX.length < reg.nAt t.unpair.1 + reg.cAt t.unpair.1 := by
                    omega
                  rw [← Nat.cast_add, simMachineV_plainComplexity_lt_iff he_nc]
                  right; exact ⟨t + 1, pX, hlt_nc, hpair_memV _ hmem⟩
              split_ifs
              · exact ⟨ih.1, fun u hu ↦ by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact hM
                  · exact ih.2 u hu⟩
              · exact ⟨ih.1, fun u hu ↦ by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact hM
                  · exact ih.2 u hu⟩
            · simp only [↓reduceIte]
              set pY := (freeProgs reg.e ((simGameAt reg cW cT t.unpair.1 t).n - 1)).getD
                (if reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c then
                  (simGameAt reg cW cT t.unpair.1 t).usedX +
                    (simGameAt reg cW cT t.unpair.1 t).usedY
                else (simGameAt reg cW cT t.unpair.1 t).usedY) []
              set yCurr := (wordsOfLength (simGameAt reg cW cT t.unpair.1 t).n).getD
                (simGameAt reg cW cT t.unpair.1 t).yPos []
              have hpy_len : pY.length = reg.nAt t.unpair.1 - 1 := by
                rw [← hgn₀]
                have hfreeY : (if reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c then
                    (simGameAt reg cW cT t.unpair.1 t).usedX +
                      (simGameAt reg cW cT t.unpair.1 t).usedY
                  else (simGameAt reg cW cT t.unpair.1 t).usedY) <
                    (freeProgs reg.e ((simGameAt reg cW cT t.unpair.1 t).n - 1)).length := by
                  have hy1 := hinv'.hused_le
                  have hbv1 := hinv'.hbobVert_le
                  have hbh1 := hinv'.hbobHoriz_le
                  have hstep_base :
                      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
                        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1.usedY =
                        (simGameAt reg cW cT t.unpair.1 t).usedY + 1 ∧
                      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
                        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1.c =
                        (simGameAt reg cW cT t.unpair.1 t).c ∧
                      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
                        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1.n =
                        (simGameAt reg cW cT t.unpair.1 t).n := by
                    rw [stepGameAtom_def]; dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                    dsimp only
                    rw [stepBobMove_def]
                    dsimp only
                    simp only [↓reduceIte]
                    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
                  have hres_used := hstep_base.1
                  have hres_c := hstep_base.2.1
                  have hres_ux : (simGameAt reg cW cT t.unpair.1 t).usedX ≤
                      (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
                        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1.usedX := hux_mono
                  have hb := simRegime_game_bounds reg t.unpair.1
                  rw [hgn₀]
                  by_cases htr : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = true
                  · simp only [htr, ↓reduceIte] at hy1 ⊢
                    rw [hres_c, htr] at hy1
                    simp only [↓reduceIte] at hy1
                    have hkh_le : simKh reg t.unpair.1 + simKv reg t.unpair.1 <
                        (freeProgs reg.e (reg.nAt t.unpair.1 - 1)).length :=
                      hb.2.2.2.2.2.1 (by rwa [← hgc₀])
                    omega
                  · have htr_f : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = false :=
                      Bool.eq_false_iff.mpr htr
                    simp only [htr_f, Bool.false_eq_true, ↓reduceIte] at hy1 ⊢
                    rw [hres_c, htr_f] at hy1
                    simp only [Bool.false_eq_true, ↓reduceIte] at hy1
                    have h1 : simKv reg t.unpair.1 ≤
                        (freeProgs reg.e (reg.nAt t.unpair.1 - 1)).length := hb.2.2.2.1
                    omega
                change ((freeProgs reg.e ((simGameAt reg cW cT t.unpair.1 t).n -
                  1)).getD _ []).length =
                  (simGameAt reg cW cT t.unpair.1 t).n - 1
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfreeY, Option.getD_some]
                exact (mem_freeProgs.mp (List.getElem_mem hfreeY)).1
              have hmemU : ∀ w, (pY, w) ∈ (stepGameAtom reg cW cT t
                  (simGameAt reg cW cT t.unpair.1 t)
                  (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.1 →
                  plainComplexityOn (simMachineU reg cW cT) w < reg.nAt t.unpair.1 := by
                intro w hw
                have hlt_n : pY.length < reg.nAt t.unpair.1 := by omega
                rw [simMachineU_plainComplexity_lt_iff he_n]
                right; exact ⟨t + 1, pY, hlt_n, hpair_memU _ hw⟩
              by_cases hyish : reg.yIsH (simGameAt reg cW cT t.unpair.1 t).c = true
              · have hne_y : ¬(yCurr ∈ (simGameAt reg cW cT t.unpair.1 t).yWords) := by
                  intro hyw
                  apply hny
                  rw [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hyish, hyw⟩
                simp only [hyish, ↓reduceIte]
                by_cases hud : reg.useDiag (simGameAt reg cW cT t.unpair.1 t).c = true
                · simp only [hud, ↓reduceIte]
                  by_cases hcond : (!reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c &&
                      decide (yCurr ∈ (simGameAt reg cW cT t.unpair.1 t).xWords)) = true
                  · simp only [hcond, ↓reduceIte]
                    have hU_y := hmemU yCurr (by
                      rw [stepGameAtom_def]; dsimp only
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                      dsimp only
                      rw [stepBobMove_def]
                      dsimp only
                      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hyish h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hud h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
                      exact List.mem_cons.mpr (Or.inl rfl))
                    set pX := (freeProgs reg.e ((simGameAt reg cW cT t.unpair.1 t).n +
                      (simGameAt reg cW cT t.unpair.1 t).c - 1)).getD
                      (simGameAt reg cW cT t.unpair.1 t).usedX []
                    set xFresh := freshWord ((simGameAt reg cW cT t.unpair.1 t).n +
                      (simGameAt reg cW cT t.unpair.1 t).c + 1)
                      (simGameAt reg cW cT t.unpair.1 t).xWords
                    have hmemX : (pX, xFresh) ∈ (stepGameAtom reg cW cT t
                        (simGameAt reg cW cT t.unpair.1 t)
                        (simEmitU reg cW cT t) (simEmitV reg cW cT t)).2.1 := by
                      rw [stepGameAtom_def]; dsimp only
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                      dsimp only
                      rw [stepBobMove_def]
                      dsimp only
                      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hyish h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hud h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
                      exact List.mem_cons.mpr (Or.inr List.mem_cons_self)
                    have hrX := hresU (pX, xFresh) hmemX
                    have htr_f : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c = false := by
                      cases htr : reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c
                      · rfl
                      · simp [htr] at hcond
                    have hs_t : reg.sameMachine = true := by
                      cases reg <;> simp [SimRegime.useDiag_def] at hud <;>
                        simp [SimRegime.sameMachine_def]
                    have hpx_len : pX.length ≤ reg.nAt t.unpair.1 + reg.cAt t.unpair.1 - 1 := by
                      rw [← hgn₀, ← hgc₀]
                      simp only [htr_f, Bool.false_eq_true, ↓reduceIte] at hrX
                      rcases hrX with h1 | h2
                      · rw [length_of_mem_freeProgs_take h1.1]; omega
                      · rw [length_of_mem_freeProgs_take h2.2.1]
                    have hU_x : plainComplexityOn M xFresh <
                        ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                      dsimp only [M]
                      simp only [hs_t, ↓reduceIte]
                      have hlt_nc : pX.length < reg.nAt t.unpair.1 + reg.cAt t.unpair.1 := by
                        omega
                      rw [← Nat.cast_add, simMachineU_plainComplexity_lt_iff he_nc]
                      right; exact ⟨t + 1, pX, hlt_nc, hpair_memU _ hmemX⟩
                    refine ⟨fun u hu ↦ by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact hU_y
                        · exact ih.1 u hu,
                      fun u hu ↦ by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact hU_x
                        · exact ih.2 u hu⟩
                  · have hcond_f : (!reg.isTransp (simGameAt reg cW cT t.unpair.1 t).c &&
                        decide (yCurr ∈ (simGameAt reg cW cT t.unpair.1 t).xWords)) = false :=
                      Bool.eq_false_iff.mpr hcond
                    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
                    have hU_y := hmemU yCurr (by
                      rw [stepGameAtom_def]; dsimp only
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                      dsimp only
                      rw [stepBobMove_def]
                      dsimp only
                      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hyish h,
                        ite_eq_left_iff.mpr fun h ↦ absurd hud h,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
                      exact List.mem_cons_self)
                    have hU_yx : plainComplexityOn M yCurr <
                        ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) := by
                      dsimp only [M]
                      have hs_t : reg.sameMachine = true := by
                        cases reg <;> simp [SimRegime.useDiag_def] at hud <;>
                          simp [SimRegime.sameMachine_def]
                      simp only [hs_t, ↓reduceIte]
                      have hle : (reg.nAt t.unpair.1 : ℕ∞) ≤
                          ↑(reg.nAt t.unpair.1) + ↑(reg.cAt t.unpair.1) :=
                        Nat.cast_le.mpr (Nat.le_add_right _ _)
                      exact hU_y.trans_le hle
                    refine ⟨fun u hu ↦ by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact hU_y
                        · exact ih.1 u hu,
                      fun u hu ↦ ?_⟩
                    split_ifs at hu
                    · exact ih.2 u hu
                    · rcases List.mem_cons.mp hu with rfl | hu
                      · exact hU_yx
                      · exact ih.2 u hu
                · simp only [hud, Bool.false_eq_true, ↓reduceIte]
                  have hU_y := hmemU yCurr (by
                    rw [stepGameAtom_def]; dsimp only
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                    dsimp only
                    rw [stepBobMove_def]
                    dsimp only
                    simp only [↓reduceIte, hyish, hud]
                    exact List.mem_cons_self)
                  exact ⟨fun u hu ↦ by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · exact hU_y
                    · exact ih.1 u hu, ih.2⟩
              · simp only [hyish, Bool.false_eq_true, ↓reduceIte]
                set yFresh := freshWord ((simGameAt reg cW cT t.unpair.1 t).n +
                  (simGameAt reg cW cT t.unpair.1 t).c + 1)
                  (simGameAt reg cW cT t.unpair.1 t).yWords
                have hU_y := hmemU yFresh (by
                  rw [stepGameAtom_def]; dsimp only
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hny, simBobMove_eq, hbm]
                  dsimp only
                  rw [stepBobMove_def]
                  dsimp only
                  simp only [↓reduceIte, hyish]
                  exact List.mem_cons_self)
                exact ⟨fun u hu ↦ by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact hU_y
                  · exact ih.1 u hu, ih.2⟩
    · rw [simGameAt_succ_ne reg cW cT hk]
      exact ih

end Papers.arxiv_2307_04530
