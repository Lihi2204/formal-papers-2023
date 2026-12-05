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

public import Papers.arxiv_2307_04530.GameSimStepInv
public import Papers.arxiv_2307_04530.GameSimEnginePrimrec

/-!
# Global Simulation Invariant and Optimality of Constructed Plain Machines

This module establishes the global inductive invariant across all games `k` and emission streams
`simEmitU` / `simEmitV` of `runSim`, and deduces optimality of the constructed plain programming
languages `simMachineU` and `simMachineV`:

* `ValidEmissionPair`, `SimGlobalInv`, `simGlobalInv_runSim`: duplicate-free program enumerations,
  avoidance of prefix `0^e` (`¬ 0^e <+: p`), and per-game invariant preservation across all `t`.
* `nodup_map_fst_simEmitU`, `nodup_map_fst_simEmitV`, `validEmissionPair_simEmitU`,
  `validEmissionPair_simEmitV`, `simGameInvData_at`.
* `simMachineU`, `simMachineV`, `isOptimalPlainMachine_simMachineU`,
  `isOptimalPlainMachine_simMachineV`.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

/-- Emission provenance predicate for a pair `(p, w)` in `simEmitU` or `simEmitV`. -/
def ValidEmissionPair (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ)
    (isU : Bool) (px : List Bool × List Bool) : Prop :=
  ¬ List.replicate reg.e false <+: px.1 ∧
  ∃ k < t,
    let g := simGameAt reg cW cT k t
    let n := reg.nAt k
    let c := reg.cAt k
    if isU then
      if reg.isTransp c then
        px.1 ∈ (freeProgs reg.e (n - 1)).take (g.usedX + g.usedY) ∧ px.2 ∈ g.xWords
      else
        (px.1 ∈ (freeProgs reg.e (n - 1)).take g.usedY ∧ px.2 ∈ g.yWords) ∨
        (reg.sameMachine = true ∧
          px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords)
    else
      reg.sameMachine = false ∧
      px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords

theorem ValidEmissionPair_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ)
    (isU : Bool) (px : List Bool × List Bool) :
    ValidEmissionPair reg cW cT t isU px =
      (¬ List.replicate reg.e false <+: px.1 ∧
      ∃ k < t,
        let g := simGameAt reg cW cT k t
        let n := reg.nAt k
        let c := reg.cAt k
        if isU then
          if reg.isTransp c then
            px.1 ∈ (freeProgs reg.e (n - 1)).take (g.usedX + g.usedY) ∧ px.2 ∈ g.xWords
          else
            (px.1 ∈ (freeProgs reg.e (n - 1)).take g.usedY ∧ px.2 ∈ g.yWords) ∨
            (reg.sameMachine = true ∧
              px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords)
        else
          reg.sameMachine = false ∧
          px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords) := by rfl

/-- Global simulation invariant at step `t`. -/
def SimGlobalInv (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) : Prop :=
  ((simEmitU reg cW cT t).map Prod.fst).Nodup ∧
  ((simEmitV reg cW cT t).map Prod.fst).Nodup ∧
  (∀ px ∈ simEmitU reg cW cT t, ValidEmissionPair reg cW cT t true px) ∧
  (∀ px ∈ simEmitV reg cW cT t, ValidEmissionPair reg cW cT t false px) ∧
  ∀ k : ℕ, ∃ gh aliceX aliceY,
    SimGameInvData reg cW cT k t (simGameAt reg cW cT k t) gh aliceX aliceY
      (simEmitU reg cW cT t) (simEmitV reg cW cT t)

private lemma validEmissionPair_mono {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t : ℕ}
    {isU : Bool} {px : List Bool × List Bool}
    (hpx : ValidEmissionPair reg cW cT t isU px)
    (hmono : ∀ k : ℕ,
      let g₁ := simGameAt reg cW cT k t
      let g₂ := simGameAt reg cW cT k (t + 1)
      g₁.usedX ≤ g₂.usedX ∧ g₁.usedY ≤ g₂.usedY ∧
      (∀ w ∈ g₁.xWords, w ∈ g₂.xWords) ∧ (∀ w ∈ g₁.yWords, w ∈ g₂.yWords)) :
    ValidEmissionPair reg cW cT (t + 1) isU px := by
  rcases hpx with ⟨hnotpref, k, hkt, hk⟩
  refine ⟨hnotpref, k, Nat.lt_succ_of_lt hkt, ?_⟩
  rcases hmono k with ⟨hux, huy, hxw, hyw⟩
  dsimp only at hk ⊢
  have htake_mono : ∀ (l : List (List Bool)) (a b : ℕ), a ≤ b →
      ∀ x ∈ l.take a, x ∈ l.take b := by
    intro l a b hab x hx
    rw [List.mem_iff_getElem] at hx ⊢
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.length_take] at hi
    exact ⟨i, by rw [List.length_take]; omega, by simp⟩
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    rcases hk with ⟨hsame, hp, hw⟩
    exact ⟨hsame, htake_mono _ _ _ hux _ hp, hxw _ hw⟩
  | true =>
    simp only [↓reduceIte] at hk ⊢
    split_ifs at hk ⊢
    · exact ⟨htake_mono _ _ _ (Nat.add_le_add hux huy) _ hk.1, hxw _ hk.2⟩
    · rcases hk with ⟨hp, hw⟩ | ⟨hsame, hp, hw⟩
      · exact Or.inl ⟨htake_mono _ _ _ huy _ hp, hyw _ hw⟩
      · exact Or.inr ⟨hsame, htake_mono _ _ _ hux _ hp, hxw _ hw⟩

theorem length_bounds_of_validEmissionPair_at {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {t k : ℕ} {isU : Bool} {px : List Bool × List Bool}
    (hk :
      let g := simGameAt reg cW cT k t
      let n := reg.nAt k
      let c := reg.cAt k
      if isU then
        if reg.isTransp c then
          px.1 ∈ (freeProgs reg.e (n - 1)).take (g.usedX + g.usedY) ∧ px.2 ∈ g.xWords
        else
          (px.1 ∈ (freeProgs reg.e (n - 1)).take g.usedY ∧ px.2 ∈ g.yWords) ∨
          (reg.sameMachine = true ∧
            px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords)
      else
        reg.sameMachine = false ∧
        px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords) :
    reg.nAt k - 1 ≤ px.1.length ∧ px.1.length ≤ reg.nAt k + reg.cAt k - 1 := by
  have hn := SimRegime.nAt_ge reg k
  dsimp only at hk
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    rw [length_of_mem_freeProgs_take hk.2.1]
    omega
  | true =>
    simp only [↓reduceIte] at hk
    split_ifs at hk
    · rw [length_of_mem_freeProgs_take hk.1]
      omega
    · rcases hk with ⟨hp, _⟩ | ⟨_, hp, _⟩
      · rw [length_of_mem_freeProgs_take hp]
        omega
      · rw [length_of_mem_freeProgs_take hp]
        omega

/-- Global inductive invariant across all steps `t` of `runSim reg cW cT`. -/
theorem simGlobalInv_runSim (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    SimGlobalInv reg cW cT t := by
  induction t with
  | zero =>
    refine ⟨by simp [simEmitU_def, runSim_zero, initSimState_def],
      by simp [simEmitV_def, runSim_zero, initSimState_def],
      fun _ h ↦ by simp [simEmitU_def, runSim_zero, initSimState_def] at h,
      fun _ h ↦ by simp [simEmitV_def, runSim_zero, initSimState_def] at h,
      fun k ↦ ⟨initSimGhost, [], [], ?_⟩⟩
    rw [simGameAt_zero, simEmitU_def, simEmitV_def, runSim_zero, initSimState_def]
    exact simGameInvData_init reg cW cT k
  | succ t ih =>
    rcases ih with ⟨hnodupU, hnodupV, hvalidU, hvalidV, hgames⟩
    set k₀ := t.unpair.1
    obtain ⟨gh₀, aX₀, aY₀, hinv₀⟩ := hgames k₀
    obtain ⟨hgn₀, hgc₀, hgs₀⟩ := simGameAt_params reg cW cT k₀ t
    have hstep := stepGameAtom_inv hinv₀ hnodupU hnodupV hgn₀ hgc₀ hgs₀
    set res := stepGameAtom reg cW cT t (simGameAt reg cW cT k₀ t)
      (simEmitU reg cW cT t) (simEmitV reg cW cT t)
    rcases hstep with ⟨gh₀', aX₀', aY₀', hinv₀', hresU, hresV, hux_mono, huy_mono, hxw_mono,
      hyw_mono⟩
    have hmono_all : ∀ k : ℕ,
        let g₁ := simGameAt reg cW cT k t
        let g₂ := simGameAt reg cW cT k (t + 1)
        g₁.usedX ≤ g₂.usedX ∧ g₁.usedY ≤ g₂.usedY ∧
        (∀ w ∈ g₁.xWords, w ∈ g₂.xWords) ∧ (∀ w ∈ g₁.yWords, w ∈ g₂.yWords) := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [simGameAt_succ_self]; exact hux_mono
        · rw [simGameAt_succ_self]; exact huy_mono
        · rw [simGameAt_succ_self]; exact hxw_mono
        · rw [simGameAt_succ_self]; exact hyw_mono
      · rw [simGameAt_succ_ne reg cW cT hk]
        exact ⟨le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    have hnot_in_U : ∀ px ∈ simEmitU reg cW cT t,
        (let g := simGameAt reg cW cT k₀ t
         let n := reg.nAt k₀
         let c := reg.cAt k₀
         if reg.isTransp c then
           px.1 ∈ (freeProgs reg.e (n - 1)).take (g.usedX + g.usedY) ∧ px.2 ∈ g.xWords
         else
           (px.1 ∈ (freeProgs reg.e (n - 1)).take g.usedY ∧ px.2 ∈ g.yWords) ∨
           (reg.sameMachine = true ∧
             px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords)) →
        ∀ py ∈ res.2.1, px.1 ≠ py.1 := by
      intro px hpx_old hk_old py hpy_new hEq
      have hnew_spec := hresU py hpy_new
      dsimp only at hk_old hnew_spec
      rw [← hgn₀, ← hgc₀] at hk_old
      by_cases htr : reg.isTransp (simGameAt reg cW cT k₀ t).c = true
      · simp only [htr, ↓reduceIte] at hk_old hnew_spec
        have hidx_lt :
            @List.idxOf (List Bool) List.instBEq px.1
                (freeProgs reg.e ((simGameAt reg cW cT k₀ t).n - 1)) <
              (simGameAt reg cW cT k₀ t).usedX + (simGameAt reg cW cT k₀ t).usedY := by
          convert idxOf_lt_of_mem_take (nodup_freeProgs _ _) hk_old.1
        rw [hEq] at hidx_lt
        omega
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hk_old hnew_spec
        rcases hk_old with ⟨hp_old, _⟩ | ⟨hsame_old, hp_old, _⟩
        · have hidx_old :
              @List.idxOf (List Bool) List.instBEq px.1
                  (freeProgs reg.e ((simGameAt reg cW cT k₀ t).n - 1)) <
                (simGameAt reg cW cT k₀ t).usedY := by
            convert idxOf_lt_of_mem_take (nodup_freeProgs _ _) hp_old
          rcases hnew_spec with ⟨_, _, _, hidx_new, _⟩ | ⟨hsame_new, hp_new, _⟩
          · rw [hEq] at hidx_old; omega
          · have hlen1 := length_of_mem_freeProgs_take hp_old
            have hlen2 := length_of_mem_freeProgs_take hp_new
            have hlt_c : 0 < (simGameAt reg cW cT k₀ t).c := by
              rw [hgc₀]
              cases reg with
              | nh =>
                simp only [SimRegime.isTransp_def, hgc₀, decide_eq_true_eq] at htr
                exact Nat.pos_of_ne_zero htr
              | hn => simp [SimRegime.cAt_def]
              | nn => simp [SimRegime.sameMachine_def] at hsame_new
              | hh => simp [SimRegime.sameMachine_def] at hsame_new
            have hn_ge := SimRegime.nAt_ge reg k₀
            have hpeq : px.1.length = py.1.length := congrArg List.length hEq
            rw [← hgn₀] at hn_ge
            cases reg <;> simp only [] at hn_ge <;> omega
        · have hidx_old :
              @List.idxOf (List Bool) List.instBEq px.1
                (freeProgs reg.e ((simGameAt reg cW cT k₀ t).n +
                  (simGameAt reg cW cT k₀ t).c - 1)) <
                (simGameAt reg cW cT k₀ t).usedX := by
            convert idxOf_lt_of_mem_take (nodup_freeProgs _ _) hp_old
          rcases hnew_spec with ⟨hp_new, _⟩ | ⟨_, _, _, hidx_new, _⟩
          · have hlen1 := length_of_mem_freeProgs_take hp_old
            have hlen2 := length_of_mem_freeProgs_take hp_new
            have hlt_c : 0 < (simGameAt reg cW cT k₀ t).c := by
              rw [hgc₀]
              cases reg with
              | nh =>
                simp only [SimRegime.isTransp_def, hgc₀, decide_eq_true_eq] at htr
                exact Nat.pos_of_ne_zero htr
              | hn => simp [SimRegime.cAt_def]
              | nn => simp [SimRegime.sameMachine_def] at hsame_old
              | hh => simp [SimRegime.sameMachine_def] at hsame_old
            have hn_ge := SimRegime.nAt_ge reg k₀
            have hpeq : px.1.length = py.1.length := congrArg List.length hEq
            rw [← hgn₀] at hn_ge
            cases reg <;> simp only [] at hn_ge <;> omega
          · rw [hEq] at hidx_old; omega
    have hnot_in_V : ∀ px ∈ simEmitV reg cW cT t,
        (let g := simGameAt reg cW cT k₀ t
         let n := reg.nAt k₀
         let c := reg.cAt k₀
         reg.sameMachine = false ∧
         px.1 ∈ (freeProgs reg.e (n + c - 1)).take g.usedX ∧ px.2 ∈ g.xWords) →
        ∀ py ∈ res.2.2, px.1 ≠ py.1 := by
      intro px _ hk_old py hpy_new hEq
      have hnew_spec := hresV py hpy_new
      dsimp only at hk_old hnew_spec
      rw [← hgn₀, ← hgc₀] at hk_old
      have hidx_old :
          @List.idxOf (List Bool) List.instBEq px.1
            (freeProgs reg.e ((simGameAt reg cW cT k₀ t).n +
              (simGameAt reg cW cT k₀ t).c - 1)) <
            (simGameAt reg cW cT k₀ t).usedX := by
        convert idxOf_lt_of_mem_take (nodup_freeProgs _ _) hk_old.2.1
      rw [hEq] at hidx_old
      omega
    have hresU_nodup : (res.2.1.map Prod.fst).Nodup := by
      dsimp only [res]
      rw [stepGameAtom_def]
      dsimp only
      split_ifs
      · exact List.nodup_nil
      · exact List.nodup_nil
      · rcases hbm : oneStepBobMove _ _ _ _ _ _ with _ | b
        · exact List.nodup_nil
        · dsimp only
          rw [stepBobMove_def]
          dsimp only
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
          · simp only [↓reduceIte]
            by_cases hyish : reg.yIsH (simGameAt reg cW cT k₀ t).c = true
            · simp only [hyish, ↓reduceIte]
              by_cases hud : reg.useDiag (simGameAt reg cW cT k₀ t).c = true
              · simp only [hud, ↓reduceIte]
                by_cases hcond : (!reg.isTransp (simGameAt reg cW cT k₀ t).c &&
                    decide ((wordsOfLength (simGameAt reg cW cT k₀ t).n).getD
                      (simGameAt reg cW cT k₀ t).yPos [] ∈
                      (simGameAt reg cW cT k₀ t).xWords)) = true
                · simp only [hcond, ↓reduceIte, List.map_cons, List.map_nil, List.nodup_cons,
                    List.mem_singleton, List.nodup_nil, and_true, List.not_mem_nil,
                    not_false_eq_true]
                  have htr_f : reg.isTransp (simGameAt reg cW cT k₀ t).c = false := by
                    cases htr : reg.isTransp (simGameAt reg cW cT k₀ t).c
                    · rfl
                    · simp [htr] at hcond
                  have hc_pos : 0 < (simGameAt reg cW cT k₀ t).c := by
                    cases reg with
                    | nn => simp [SimRegime.useDiag_def] at hud
                    | hh => simp [SimRegime.useDiag_def] at hud
                    | hn => simp [hgc₀, SimRegime.cAt_def]
                    | nh =>
                      simp only [SimRegime.useDiag_def, decide_eq_true_eq] at hud
                      simp only [SimRegime.isTransp_def, hud, decide_true] at htr_f
                      cases htr_f
                  have hn_ge : 52 ≤ (simGameAt reg cW cT k₀ t).n := by
                    rw [hgn₀]
                    have hn0 := SimRegime.nAt_ge reg k₀
                    cases reg <;> simp only [] at hn0 <;> omega
                  have hgetD_len : ∀ (e m idx : ℕ),
                      idx < (freeProgs e m).length → ((freeProgs e m).getD idx []).length = m := by
                    intro e m idx hlt
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                    exact (mem_freeProgs.mp (List.getElem_mem hlt)).1
                  have hfreeY : (simGameAt reg cW cT k₀ t).usedY <
                      (freeProgs reg.e ((simGameAt reg cW cT k₀ t).n - 1)).length := by
                    have hy := hinv₀.hused_le
                    simp only [htr_f, Bool.false_eq_true, ↓reduceIte] at hy
                    have hbv := hinv₀.hbobVert_le
                    have hlt_kv : simKv reg k₀ < (freeProgs reg.e (reg.nAt k₀ - 1)).length := by
                      cases reg with
                      | nn => simp [SimRegime.yIsH_def] at hyish
                      | hh => simp [SimRegime.useDiag_def] at hud
                      | hn =>
                        rw [length_freeProgs_of_le (by
                          have := SimRegime.nAt_ge .hn k₀
                          simp [SimRegime.e_def]; omega)]
                        simp only [simKv_def, SimRegime.e_def]
                        have hn := SimRegime.nAt_ge .hn k₀
                        dsimp only at hn
                        have hpos : 0 < 2 ^ (SimRegime.hn.nAt k₀ - 8) := Nat.pow_pos (by decide)
                        have hpow : 2 ^ (SimRegime.hn.nAt k₀ - 1) -
                            2 ^ (SimRegime.hn.nAt k₀ - 1 - 7) =
                            127 * 2 ^ (SimRegime.hn.nAt k₀ - 8) := by
                          rw [show SimRegime.hn.nAt k₀ - 1 = (SimRegime.hn.nAt k₀ - 8) + 7 by omega,
                            show SimRegime.hn.nAt k₀ - 8 + 7 - 7 = SimRegime.hn.nAt k₀ - 8 by omega,
                            pow_add, show 2 ^ 7 = 128 by decide,
                            show 2 ^ (SimRegime.hn.nAt k₀ - 8) * 128 =
                              128 * 2 ^ (SimRegime.hn.nAt k₀ - 8) by ring,
                            ← Nat.sub_one_mul]
                        rw [hpow]
                        omega
                      | nh =>
                        simp only [SimRegime.useDiag_def, decide_eq_true_eq] at hud
                        simp only [SimRegime.isTransp_def, hud, decide_true] at htr_f
                        cases htr_f
                    rw [hgn₀]
                    omega
                  have hfreeX : (simGameAt reg cW cT k₀ t).usedX <
                      (freeProgs reg.e ((simGameAt reg cW cT k₀ t).n +
                        (simGameAt reg cW cT k₀ t).c - 1)).length := by
                    have hx := hinv₀.hused_le
                    simp only [htr_f, Bool.false_eq_true, ↓reduceIte, hud, ↓reduceIte] at hx
                    have hbh := hinv₀.hbobHoriz_le
                    have hbv := hinv₀.hbobVert_le
                    have hlt_kx : simKh reg k₀ + simKv reg k₀ <
                        (freeProgs reg.e (reg.nAt k₀ + reg.cAt k₀ - 1)).length := by
                      cases reg with
                      | nn => simp [SimRegime.yIsH_def] at hyish
                      | hh => simp [SimRegime.useDiag_def] at hud
                      | hn =>
                        rw [length_freeProgs_of_le (by
                          have := SimRegime.nAt_ge .hn k₀
                          simp [SimRegime.e_def]; omega)]
                        simp only [simKh_def, simKv_def, SimRegime.e_def]
                        have hn := SimRegime.nAt_ge .hn k₀
                        dsimp only at hn
                        have hpos : 0 < 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) :=
                          Nat.pow_pos (by decide)
                        have hpow : 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 1) -
                            2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 1 - 7) =
                            127 * 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) := by
                          rw [show SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 1 =
                              (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) + 7 by omega,
                            show SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8 + 7 - 7 =
                              SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8 by omega,
                            pow_add, show 2 ^ 7 = 128 by decide,
                            show 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) * 128 =
                              128 * 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) by ring,
                            ← Nat.sub_one_mul]
                        have hle1 : 2 ^ (SimRegime.hn.nAt k₀ - 8) ≤
                            2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) :=
                          Nat.pow_le_pow_right (by decide) (by omega)
                        have hpow3 : 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 4) =
                            16 * 2 ^ (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) := by
                          rw [show SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 4 =
                              (SimRegime.hn.nAt k₀ + SimRegime.hn.cAt k₀ - 8) + 4 by omega,
                            pow_add, show 2 ^ 4 = 16 by decide]
                          ring
                        rw [hpow, hpow3]
                        omega
                      | nh =>
                        simp only [SimRegime.useDiag_def, decide_eq_true_eq] at hud
                        simp only [SimRegime.isTransp_def, hud, decide_true] at htr_f
                        cases htr_f
                    rw [hgn₀, hgc₀]
                    omega
                  intro hEq
                  have hlen1 := hgetD_len reg.e ((simGameAt reg cW cT k₀ t).n - 1)
                    (simGameAt reg cW cT k₀ t).usedY hfreeY
                  have hlen2 := hgetD_len reg.e
                    ((simGameAt reg cW cT k₀ t).n + (simGameAt reg cW cT k₀ t).c - 1)
                    (simGameAt reg cW cT k₀ t).usedX hfreeX
                  simp only [htr_f, Bool.false_eq_true, ↓reduceIte] at hEq
                  have hpeq := congrArg List.length hEq
                  omega
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                  simp
              · simp only [hud, Bool.false_eq_true, ↓reduceIte]
                simp
            · simp only [hyish, Bool.false_eq_true, ↓reduceIte]
              simp
    have hresV_nodup : (res.2.2.map Prod.fst).Nodup := by
      dsimp only [res]
      rw [stepGameAtom_def]
      dsimp only
      split_ifs
      · exact List.nodup_nil
      · exact List.nodup_nil
      · rcases oneStepBobMove _ _ _ _ _ _ with _ | b
        · exact List.nodup_nil
        · dsimp only
          rw [stepBobMove_def]
          dsimp only
          cases b <;> split_ifs <;> simp
    have hnodupU' : ((simEmitU reg cW cT (t + 1)).map Prod.fst).Nodup := by
      rw [simEmitU_succ, List.map_append]
      refine List.nodup_append.mpr ⟨hnodupU, hresU_nodup, ?_⟩
      intro p hp p' hp' hpp'
      subst hpp'
      rw [List.mem_map] at hp hp'
      rcases hp with ⟨px, hpx, rfl⟩
      rcases hp' with ⟨py, hpy, hEq⟩
      rcases hvalidU px hpx with ⟨_, k₁, _, hk₁⟩
      have hnew_spec := hresU py hpy
      have hlen1 := length_bounds_of_validEmissionPair_at hk₁
      have hlen2 : reg.nAt k₀ - 1 ≤ py.1.length ∧ py.1.length ≤ reg.nAt k₀ + reg.cAt k₀ - 1 := by
        rw [← hgn₀, ← hgc₀]
        have hn₀ := SimRegime.nAt_ge reg k₀
        by_cases htr : reg.isTransp (simGameAt reg cW cT k₀ t).c = true
        · simp only [htr, ↓reduceIte] at hnew_spec
          rw [length_of_mem_freeProgs_take hnew_spec.1]
          omega
        · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hnew_spec
          rcases hnew_spec with ⟨hp, _⟩ | ⟨_, hp, _⟩
          · rw [length_of_mem_freeProgs_take hp]; omega
          · rw [length_of_mem_freeProgs_take hp]; omega
      have hpeq : py.1.length = px.1.length := congrArg List.length hEq
      have hn1 := SimRegime.nAt_ge reg k₁
      have hn0 := SimRegime.nAt_ge reg k₀
      have hkeq : k₁ = k₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hlt; omega
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hlt; omega
      subst hkeq
      exact hnot_in_U px hpx hk₁ py hpy hEq.symm
    have hnodupV' : ((simEmitV reg cW cT (t + 1)).map Prod.fst).Nodup := by
      rw [simEmitV_succ, List.map_append]
      refine List.nodup_append.mpr ⟨hnodupV, hresV_nodup, ?_⟩
      intro p hp p' hp' hpp'
      subst hpp'
      rw [List.mem_map] at hp hp'
      rcases hp with ⟨px, hpx, rfl⟩
      rcases hp' with ⟨py, hpy, hEq⟩
      rcases hvalidV px hpx with ⟨_, k₁, _, hk₁⟩
      have hnew_spec := hresV py hpy
      have hlen1 := length_bounds_of_validEmissionPair_at hk₁
      have hlen2 : reg.nAt k₀ - 1 ≤ py.1.length ∧ py.1.length ≤ reg.nAt k₀ + reg.cAt k₀ - 1 := by
        rw [← hgn₀, ← hgc₀, length_of_mem_freeProgs_take hnew_spec.2.1]
        have hn₀ := SimRegime.nAt_ge reg k₀
        omega
      have hpeq : py.1.length = px.1.length := congrArg List.length hEq
      have hn1 := SimRegime.nAt_ge reg k₁
      have hn0 := SimRegime.nAt_ge reg k₀
      have hkeq : k₁ = k₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hlt; omega
        · have hsep := SimRegime.nAt_add_cAt_add_le reg hlt; omega
      subst hkeq
      exact hnot_in_V px hpx hk₁ py hpy hEq.symm
    have hvalidU' :
        ∀ px ∈ simEmitU reg cW cT (t + 1), ValidEmissionPair reg cW cT (t + 1) true px := by
      intro px hpx
      rw [simEmitU_succ, List.mem_append] at hpx
      rcases hpx with hpx | hpx
      · exact validEmissionPair_mono (hvalidU px hpx) hmono_all
      · have hs := hresU px hpx
        have hnotpref : ¬ List.replicate reg.e false <+: px.1 := by
          split_ifs at hs with htr
          · exact hs.2.1
          · rcases hs with h1 | h2
            · exact h1.2.1
            · exact h2.2.2.1
        refine ⟨hnotpref, k₀, Nat.lt_succ_of_le (Nat.unpair_left_le t), ?_⟩
        dsimp only
        simp only [↓reduceIte]
        rw [simGameAt_succ_self, ← hgn₀, ← hgc₀]
        split_ifs at hs ⊢ with htr
        · exact ⟨hs.1, hs.2.2.1⟩
        · rcases hs with h1 | h2
          · exact Or.inl ⟨h1.1, h1.2.2.1⟩
          · exact Or.inr ⟨h2.1, h2.2.1, h2.2.2.2.1⟩
    have hvalidV' :
        ∀ px ∈ simEmitV reg cW cT (t + 1), ValidEmissionPair reg cW cT (t + 1) false px := by
      intro px hpx
      rw [simEmitV_succ, List.mem_append] at hpx
      rcases hpx with hpx | hpx
      · exact validEmissionPair_mono (hvalidV px hpx) hmono_all
      · have hs := hresV px hpx
        refine ⟨hs.2.2.1, k₀, Nat.lt_succ_of_le (Nat.unpair_left_le t), ?_⟩
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [simGameAt_succ_self, ← hgn₀, ← hgc₀]
        exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩
    have hgames' : ∀ k : ℕ, ∃ gh aliceX aliceY,
        SimGameInvData reg cW cT k (t + 1) (simGameAt reg cW cT k (t + 1)) gh aliceX aliceY
          (simEmitU reg cW cT (t + 1)) (simEmitV reg cW cT (t + 1)) := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        refine ⟨gh₀', aX₀', aY₀', ?_⟩
        rw [simGameAt_succ_self]
        exact simGameInvData_mono_emit hinv₀' (simEmitU_prefix reg cW cT t)
          (simEmitV_prefix reg cW cT t)
      · obtain ⟨gh, aX, aY, hinv⟩ := hgames k
        refine ⟨gh, aX, aY, ?_⟩
        rw [simGameAt_succ_ne reg cW cT hk]
        exact simGameInvData_mono_emit hinv (simEmitU_prefix reg cW cT t)
          (simEmitV_prefix reg cW cT t)
    exact ⟨hnodupU', hnodupV', hvalidU', hvalidV', hgames'⟩

theorem nodup_map_fst_simEmitU (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    ((simEmitU reg cW cT t).map Prod.fst).Nodup :=
  (simGlobalInv_runSim reg cW cT t).1

theorem nodup_map_fst_simEmitV (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ) :
    ((simEmitV reg cW cT t).map Prod.fst).Nodup :=
  (simGlobalInv_runSim reg cW cT t).2.1

theorem validEmissionPair_simEmitU (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ)
    {px : List Bool × List Bool} (hpx : px ∈ simEmitU reg cW cT t) :
    ValidEmissionPair reg cW cT t true px :=
  (simGlobalInv_runSim reg cW cT t).2.2.1 px hpx

theorem validEmissionPair_simEmitV (reg : SimRegime) (cW cT : Nat.Partrec.Code) (t : ℕ)
    {px : List Bool × List Bool} (hpx : px ∈ simEmitV reg cW cT t) :
    ValidEmissionPair reg cW cT t false px :=
  (simGlobalInv_runSim reg cW cT t).2.2.2.1 px hpx

theorem simGameInvData_at (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    ∃ gh aliceX aliceY,
      SimGameInvData reg cW cT k t (simGameAt reg cW cT k t) gh aliceX aliceY
        (simEmitU reg cW cT t) (simEmitV reg cW cT t) :=
  (simGlobalInv_runSim reg cW cT t).2.2.2.2 k

/-- Primary constructed plain programming language `U` for regime `reg`. -/
def simMachineU (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    List Bool → List Bool →. List Bool :=
  simMachine (simEmitU reg cW cT) cW reg.e

theorem simMachineU_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    simMachineU reg cW cT = simMachine (simEmitU reg cW cT) cW reg.e := by rfl

/-- Secondary constructed plain programming language `V` for regime `reg`. -/
def simMachineV (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    List Bool → List Bool →. List Bool :=
  simMachine (simEmitV reg cW cT) cW reg.e

theorem simMachineV_def (reg : SimRegime) (cW cT : Nat.Partrec.Code) :
    simMachineV reg cW cT = simMachine (simEmitV reg cW cT) cW reg.e := by rfl

theorem isOptimalPlainMachine_simMachineU (reg : SimRegime) (cW cT : Nat.Partrec.Code)
    (hW : IsOptimalPlainMachine (evalPlainCode cW)) :
    IsOptimalPlainMachine (simMachineU reg cW cT) :=
  isOptimalPlainMachine_simMachine (primrec_simEmitU reg cW cT)
    (simEmitU_prefix reg cW cT) cW hW reg.e

theorem isOptimalPlainMachine_simMachineV (reg : SimRegime) (cW cT : Nat.Partrec.Code)
    (hW : IsOptimalPlainMachine (evalPlainCode cW)) :
    IsOptimalPlainMachine (simMachineV reg cW cT) :=
  isOptimalPlainMachine_simMachine (primrec_simEmitV reg cW cT)
    (simEmitV_prefix reg cW cT) cW hW reg.e

end Papers.arxiv_2307_04530
