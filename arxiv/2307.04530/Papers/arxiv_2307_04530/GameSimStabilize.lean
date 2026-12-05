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

public import Papers.arxiv_2307_04530.GameSimMachines

/-!
# Per-Game Monotonicity, Eventual Stabilization, and Scanner Progression

This module proves that every game `k` in `runSim reg cW cT` eventually reaches a permanent
stabilized core state `GameCoreEq`, and characterizes the asymptotic behavior of the background
C-scanners (`stepCScannerYCW`, `stepCScannerXCW`, `stepCScannerYEmit`, `stepCScannerXEmit`,
`stepCScannerRed`) after stabilization.

## Main declarations

* `GameCoreEq`, `simGameAt_mono_step`, `simGameAt_mono_le`, `simGame_stabilizes`.
* `stepGameAtom_sub_eq_implies`, `stepGameAtom_sub_eq`, `stepCScannerRed_none_of_core_eq`.
* `addYWord_stable_mem`, `addYWord_stable_mem_x`, `addXWord_stable_mem`.
* `eventually_yCWIdx_mod_eq`, `eventually_xCWIdx_mod_eq`, `simGameAt_yEmitIdx_mono`,
  `simGameAt_xEmitIdx_mono`.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability

/-! ## Monotonicity and Eventual Stabilization of Each Game `k` -/

private lemma addYWord_mono {reg : SimRegime} {g : SimGameData} {w : List Bool} :
    g.xPos ≤ (addYWord reg g w).xPos ∧
    g.yPos ≤ (addYWord reg g w).yPos ∧
    g.usedX ≤ (addYWord reg g w).usedX ∧
    g.usedY ≤ (addYWord reg g w).usedY ∧
    g.redProgs.length ≤ (addYWord reg g w).redProgs.length ∧
    (∀ u ∈ g.xWords, u ∈ (addYWord reg g w).xWords) ∧
    (∀ u ∈ g.yWords, u ∈ (addYWord reg g w).yWords) := by
  rw [addYWord_def]
  split_ifs <;> simp_all [List.mem_cons]

private lemma addXWord_mono {reg : SimRegime} {g : SimGameData} {w : List Bool} :
    g.xPos ≤ (addXWord reg g w).xPos ∧
    g.yPos ≤ (addXWord reg g w).yPos ∧
    g.usedX ≤ (addXWord reg g w).usedX ∧
    g.usedY ≤ (addXWord reg g w).usedY ∧
    g.redProgs.length ≤ (addXWord reg g w).redProgs.length ∧
    (∀ u ∈ g.xWords, u ∈ (addXWord reg g w).xWords) ∧
    (∀ u ∈ g.yWords, u ∈ (addXWord reg g w).yWords) := by
  rw [addXWord_def]
  split_ifs <;> simp_all [List.mem_cons]

private lemma stepGameAtom_mono {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t : ℕ}
    {g : SimGameData} {emitU emitV : List (List Bool × List Bool)} :
    let g' := (stepGameAtom reg cW cT t g emitU emitV).1
    g.xPos ≤ g'.xPos ∧ g.yPos ≤ g'.yPos ∧ g.usedX ≤ g'.usedX ∧ g.usedY ≤ g'.usedY ∧
    g.redProgs.length ≤ g'.redProgs.length ∧
    (∀ u ∈ g.xWords, u ∈ g'.xWords) ∧ (∀ u ∈ g.yWords, u ∈ g'.yWords) := by
  rw [stepGameAtom_def]
  dsimp only
  split_ifs
  · exact ⟨Nat.le_succ _, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  · exact ⟨le_rfl, Nat.le_succ _, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  · rcases hbm : oneStepBobMove _ _ _ _ _ _ with _ | b
    · rw [stepCScanner_def]
      dsimp only
      split_ifs
      · rw [stepCScannerYCW_def]; dsimp only
        split_ifs
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
        · rcases evalPlainStep _ _ _ _ with _ | w
          · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
          · exact addYWord_mono (g := { g with yCWIdx := g.yCWIdx + 1 })
      · rw [stepCScannerXCW_def]; dsimp only
        split_ifs
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
        · rcases evalPlainStep _ _ _ _ with _ | w
          · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
          · exact addXWord_mono (g := { g with xCWIdx := g.xCWIdx + 1 })
      · rw [stepCScannerYEmit_def]; dsimp only
        split_ifs
        · exact addYWord_mono (g := { g with yEmitIdx := g.yEmitIdx + 1 })
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
      · rw [stepCScannerXEmit_def]; dsimp only
        split_ifs
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
        · exact addXWord_mono (g := { g with xEmitIdx := g.xEmitIdx + 1 })
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
        · exact addXWord_mono (g := { g with xEmitIdx := g.xEmitIdx + 1 })
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
      · rw [stepCScannerRed_def]; dsimp only
        rcases List.find? _ _ with _ | q
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.le_succ _, fun _ h ↦ h, fun _ h ↦ h⟩
    · dsimp only
      rw [stepBobMove_def]; dsimp only
      cases b <;> split_ifs <;> simp_all [List.mem_cons]

/-- Single-step monotonicity of coordinates, free-program counters, and word sets in game `k`. -/
theorem simGameAt_mono_step (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    let g₁ := simGameAt reg cW cT k t
    let g₂ := simGameAt reg cW cT k (t + 1)
    g₁.xPos ≤ g₂.xPos ∧ g₁.yPos ≤ g₂.yPos ∧ g₁.usedX ≤ g₂.usedX ∧ g₁.usedY ≤ g₂.usedY ∧
    g₁.redProgs.length ≤ g₂.redProgs.length ∧
    g₁.xWords.length ≤ g₂.xWords.length ∧ g₁.yWords.length ≤ g₂.yWords.length ∧
    (∀ u ∈ g₁.xWords, u ∈ g₂.xWords) ∧ (∀ u ∈ g₁.yWords, u ∈ g₂.yWords) := by
  classical
  have hinv₁ := (simGameInvData_at reg cW cT k t).choose_spec.choose_spec.choose_spec
  have hinv₂ := (simGameInvData_at reg cW cT k (t + 1)).choose_spec.choose_spec.choose_spec
  by_cases hk : k = t.unpair.1
  · subst hk
    rw [simGameAt_succ_self]
    have hm := stepGameAtom_mono (reg := reg) (cW := cW) (cT := cT) (t := t)
      (g := simGameAt reg cW cT t.unpair.1 t)
      (emitU := simEmitU reg cW cT t) (emitV := simEmitV reg cW cT t)
    have hxlen : (simGameAt reg cW cT t.unpair.1 t).xWords.length ≤
        (simGameAt reg cW cT t.unpair.1 (t + 1)).xWords.length := by
      rw [simGameAt_succ_self]
      calc (simGameAt reg cW cT t.unpair.1 t).xWords.length
          = (simGameAt reg cW cT t.unpair.1 t).xWords.toFinset.card :=
              (List.toFinset_card_of_nodup hinv₁.hxWords_nodup).symm
        _ ≤ _ := Finset.card_le_card fun u hu ↦
              List.mem_toFinset.mpr (hm.2.2.2.2.2.1 u (List.mem_toFinset.mp hu))
        _ = (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
              (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1.xWords.length := by
              rw [← simGameAt_succ_self]
              exact List.toFinset_card_of_nodup hinv₂.hxWords_nodup
    have hylen : (simGameAt reg cW cT t.unpair.1 t).yWords.length ≤
        (simGameAt reg cW cT t.unpair.1 (t + 1)).yWords.length := by
      rw [simGameAt_succ_self]
      calc (simGameAt reg cW cT t.unpair.1 t).yWords.length
          = (simGameAt reg cW cT t.unpair.1 t).yWords.toFinset.card :=
              (List.toFinset_card_of_nodup hinv₁.hyWords_nodup).symm
        _ ≤ _ := Finset.card_le_card fun u hu ↦
              List.mem_toFinset.mpr (hm.2.2.2.2.2.2 u (List.mem_toFinset.mp hu))
        _ = (stepGameAtom reg cW cT t (simGameAt reg cW cT t.unpair.1 t)
              (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1.yWords.length := by
              rw [← simGameAt_succ_self]
              exact List.toFinset_card_of_nodup hinv₂.hyWords_nodup
    rw [simGameAt_succ_self] at hxlen hylen
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hxlen, hylen,
      hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  · rw [simGameAt_succ_ne reg cW cT hk]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩

/-- Multi-step monotonicity of coordinates, counters, and word lists in game `k`. -/
theorem simGameAt_mono_le {reg : SimRegime} {cW cT : Nat.Partrec.Code} {k t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    let g₁ := simGameAt reg cW cT k t₁
    let g₂ := simGameAt reg cW cT k t₂
    g₁.xPos ≤ g₂.xPos ∧ g₁.yPos ≤ g₂.yPos ∧ g₁.usedX ≤ g₂.usedX ∧ g₁.usedY ≤ g₂.usedY ∧
    g₁.redProgs.length ≤ g₂.redProgs.length ∧
    g₁.xWords.length ≤ g₂.xWords.length ∧ g₁.yWords.length ≤ g₂.yWords.length ∧
    (∀ u ∈ g₁.xWords, u ∈ g₂.xWords) ∧ (∀ u ∈ g₁.yWords, u ∈ g₂.yWords) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h ↦ h,
      fun _ h ↦ h⟩
  | succ d ih =>
    have hs := simGameAt_mono_step reg cW cT k (t₁ + d)
    exact ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, ih.2.2.1.trans hs.2.2.1,
      ih.2.2.2.1.trans hs.2.2.2.1, ih.2.2.2.2.1.trans hs.2.2.2.2.1,
      ih.2.2.2.2.2.1.trans hs.2.2.2.2.2.1, ih.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.1,
      fun u hu ↦ hs.2.2.2.2.2.2.2.1 u (ih.2.2.2.2.2.2.2.1 u hu),
      fun u hu ↦ hs.2.2.2.2.2.2.2.2 u (ih.2.2.2.2.2.2.2.2 u hu)⟩

private lemma simGameAt_bounded (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k t : ℕ) :
    let g := simGameAt reg cW cT k t
    let n := reg.nAt k
    let c := reg.cAt k
    let s := reg.sOf n
    g.xPos ≤ 2 ^ (n + c + 1) ∧ g.yPos ≤ 2 ^ n ∧
    g.usedX ≤ 2 ^ (n + c + 1) ∧ g.usedY ≤ 2 ^ n ∧
    g.redProgs.length ≤ 2 ^ s ∧
    g.xWords.length ≤ 2 ^ (n + c + 1) + 2 ^ (n + c - reg.e + 1) + 2 ^ n ∧
    g.yWords.length ≤ 2 ^ (n + 1) + 2 ^ n := by
  obtain ⟨gh, aX, aY, hinv⟩ := simGameInvData_at reg cW cT k t
  obtain ⟨hgn, hgc, hgs⟩ := simGameAt_params reg cW cT k t
  have hxlt := (xPos_lt_of_inv hinv hgn hgc).1
  have hylt := yPos_lt_of_inv hinv hgn
  have hred := length_redProgs_le_pow hinv.hredProgs_nodup hinv.hredProgs_sub
  have hb := simRegime_game_bounds reg k
  have hbv := hinv.hbobVert_le
  have hbh := hinv.hbobHoriz_le
  have hau := hinv.haliceUp_le
  have har := hinv.haliceRight_le
  have hnodupU := nodup_map_fst_simEmitU reg cW cT t
  have hnodupV := nodup_map_fst_simEmitV reg cW cT t
  have hay_sub : aY.length ≤ (2 ^ (reg.nAt k - reg.e) - 1) + (2 ^ (reg.nAt k - 7) - 1) := by
    classical
    let cw := aliceCWWords cW (reg.nAt k - reg.e) t
    let em := aliceEmitWords (simEmitU reg cW cT t) (reg.nAt k)
    have hsub : aY.toFinset ⊆ cw.toFinset ∪ em.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      simpa [hgn] using hinv.haliceY_sub w hw
    calc aY.length
        = aY.toFinset.card := (List.toFinset_card_of_nodup hinv.haliceY_nodup).symm
      _ ≤ (cw.toFinset ∪ em.toFinset).card := Finset.card_le_card hsub
      _ ≤ cw.toFinset.card + em.toFinset.card := Finset.card_union_le _ _
      _ ≤ cw.length + em.length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ (2 ^ (reg.nAt k - reg.e) - 1) + (2 ^ (reg.nAt k - 7) - 1) :=
          Nat.add_le_add (length_aliceCWWords_le _ _ _) (length_aliceEmitWords_le hnodupU _)
  have hax_sub : aX.length ≤
      (2 ^ (reg.nAt k + reg.cAt k - reg.e) - 1) + (2 ^ (reg.nAt k - 7) - 1) := by
    classical
    let cw := aliceCWWords cW (if reg.isTransp (simGameAt reg cW cT k t).c then
      (simGameAt reg cW cT k t).n - reg.e else
      (simGameAt reg cW cT k t).n + (simGameAt reg cW cT k t).c - reg.e) t
    let em := aliceEmitWords (if reg.isTransp (simGameAt reg cW cT k t).c ∨ reg.sameMachine
      then simEmitU reg cW cT t else simEmitV reg cW cT t) (simGameAt reg cW cT k t).n
    have hsub : aX.toFinset ⊆ cw.toFinset ∪ em.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
      exact hinv.haliceX_sub w hw
    have hem_nodup : ((if reg.isTransp (simGameAt reg cW cT k t).c ∨ reg.sameMachine
        then simEmitU reg cW cT t else simEmitV reg cW cT t).map Prod.fst).Nodup := by
      split_ifs <;> assumption
    have hcw_le : cw.length ≤ 2 ^ (reg.nAt k + reg.cAt k - reg.e) - 1 := by
      refine (length_aliceCWWords_le _ _ _).trans ?_
      have hpow : 2 ^ (if reg.isTransp (simGameAt reg cW cT k t).c then
          (simGameAt reg cW cT k t).n - reg.e else
          (simGameAt reg cW cT k t).n + (simGameAt reg cW cT k t).c - reg.e) ≤
          2 ^ (reg.nAt k + reg.cAt k - reg.e) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [hgn, hgc]
        split_ifs <;> omega
      omega
    have hem_le : em.length ≤ 2 ^ (reg.nAt k - 7) - 1 := by
      dsimp only [em]
      rw [hgn]
      exact length_aliceEmitWords_le hem_nodup _
    calc aX.length
        = aX.toFinset.card := (List.toFinset_card_of_nodup hinv.haliceX_nodup).symm
      _ ≤ (cw.toFinset ∪ em.toFinset).card := Finset.card_le_card hsub
      _ ≤ cw.toFinset.card + em.toFinset.card := Finset.card_union_le _ _
      _ ≤ cw.length + em.length :=
        Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ (2 ^ (reg.nAt k + reg.cAt k - reg.e) - 1) + (2 ^ (reg.nAt k - 7) - 1) :=
          Nat.add_le_add hcw_le hem_le
  have hay_le : aY.length ≤ 2 ^ (reg.nAt k - reg.e) + 2 ^ (reg.nAt k - 7) :=
    hay_sub.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hax_le : aX.length ≤ 2 ^ (reg.nAt k + reg.cAt k - reg.e) + 2 ^ (reg.nAt k - 7) :=
    hax_sub.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hyW_len := hinv.hyWords_len_le
  have hxW_len := hinv.hxWords_len_le
  have hused := hinv.hused_le
  have hy_pow : 2 ^ (reg.nAt k - reg.e) + 2 ^ (reg.nAt k - 7) + 2 ^ (reg.nAt k) ≤
      2 ^ (reg.nAt k + 1) + 2 ^ (reg.nAt k) := by
    have he : reg.e ≤ 7 := by cases reg <;> simp [SimRegime.e_def]
    have h1 : 2 ^ (reg.nAt k - reg.e) ≤ 2 ^ (reg.nAt k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (reg.nAt k - 7) ≤ 2 ^ (reg.nAt k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ']
    omega
  have hx_pow :
      2 ^ (reg.nAt k + reg.cAt k - reg.e) + 2 ^ (reg.nAt k - 7) +
        (simKh reg k + simKv reg k) ≤
      2 ^ (reg.nAt k + reg.cAt k + 1) + 2 ^ (reg.nAt k + reg.cAt k - reg.e + 1) +
        2 ^ (reg.nAt k) := by
    have h1 : 2 ^ (reg.nAt k - 7) ≤ 2 ^ (reg.nAt k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (reg.nAt k + reg.cAt k - reg.e) ≤ 2 ^ (reg.nAt k + reg.cAt k - reg.e + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfree_le : (freeProgs reg.e (reg.nAt k - 1)).length ≤ 2 ^ (reg.nAt k) := by
    have he_le : reg.e ≤ reg.nAt k - 1 := by
      have hn := SimRegime.nAt_ge reg k
      cases reg <;> simp [SimRegime.e_def] <;> dsimp only at hn <;> omega
    rw [length_freeProgs_of_le he_le]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have husedX_le : (simGameAt reg cW cT k t).usedX ≤ 2 ^ (reg.nAt k + reg.cAt k + 1) := by
    split_ifs at hused <;> omega
  have husedY_le : (simGameAt reg cW cT k t).usedY ≤ 2 ^ (reg.nAt k) := by
    by_cases htr : reg.isTransp (simGameAt reg cW cT k t).c = true
    · simp only [htr, ↓reduceIte] at hused
      have := hb.2.2.2.2.2.1 (by rwa [← hgc])
      omega
    · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hused
      omega
  have hx_sum : aX.length + gh.bobHoriz +
      (if reg.useDiag (simGameAt reg cW cT k t).c then gh.bobVert else 0) ≤
      2 ^ (reg.nAt k + reg.cAt k - reg.e) + 2 ^ (reg.nAt k - 7) +
        (simKh reg k + simKv reg k) := by
    split_ifs <;> omega
  have hy_sum : aY.length + gh.bobVert ≤
      2 ^ (reg.nAt k - reg.e) + 2 ^ (reg.nAt k - 7) + 2 ^ (reg.nAt k) := by
    omega
  refine ⟨?_, ?_, husedX_le, husedY_le, ?_, hxW_len.trans (hx_sum.trans hx_pow),
    hyW_len.trans (hy_sum.trans hy_pow)⟩
  · rw [hgn, hgc] at hxlt; omega
  · rw [hgn] at hylt; omega
  · rw [hgs] at hred; exact hred

private lemma monotone_7tuple_stabilizes (f : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (B : ℕ)
    (hmono : ∀ t,
      (f t).1 ≤ (f (t + 1)).1 ∧
      (f t).2.1 ≤ (f (t + 1)).2.1 ∧
      (f t).2.2.1 ≤ (f (t + 1)).2.2.1 ∧
      (f t).2.2.2.1 ≤ (f (t + 1)).2.2.2.1 ∧
      (f t).2.2.2.2.1 ≤ (f (t + 1)).2.2.2.2.1 ∧
      (f t).2.2.2.2.2.1 ≤ (f (t + 1)).2.2.2.2.2.1 ∧
      (f t).2.2.2.2.2.2 ≤ (f (t + 1)).2.2.2.2.2.2)
    (hbdd : ∀ t,
      (f t).1 + (f t).2.1 + (f t).2.2.1 + (f t).2.2.2.1 +
      (f t).2.2.2.2.1 + (f t).2.2.2.2.2.1 + (f t).2.2.2.2.2.2 ≤ B) :
    ∃ T : ℕ, ∀ t ≥ T, f t = f T := by
  let S : ℕ → ℕ := fun t ↦
    (f t).1 + (f t).2.1 + (f t).2.2.1 + (f t).2.2.2.1 +
    (f t).2.2.2.2.1 + (f t).2.2.2.2.2.1 + (f t).2.2.2.2.2.2
  have hS_mono : ∀ t, S t ≤ S (t + 1) := fun t ↦ by
    have hm := hmono t
    dsimp only [S]
    omega
  have hS_le : ∀ {t₁ t₂}, t₁ ≤ t₂ → S t₁ ≤ S t₂ := by
    intro t₁ t₂ h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (hS_mono (t₁ + d))
  have hex : ∃ T : ℕ, ∀ t ≥ T, S t = S T := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ m : ℕ, ∃ t : ℕ, m ≤ S t := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨t₀, ht₀⟩ := ih
        obtain ⟨t₁, ht₁_ge, ht₁_ne⟩ := hno t₀
        have hlt : S t₀ < S t₁ := lt_of_le_of_ne (hS_le ht₁_ge) ht₁_ne.symm
        exact ⟨t₁, by omega⟩
    obtain ⟨t, ht⟩ := hgrow (B + 1)
    have hlt := hbdd t
    dsimp only [S] at ht
    omega
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => rfl
  | succ d ih =>
    have hm := hmono (T + d)
    have hs1 : S (T + d) = S T := hT (T + d) (Nat.le_add_right T d)
    have hs2 : S (T + (d + 1)) = S T := hT (T + (d + 1)) (Nat.le_add_right T (d + 1))
    dsimp only [S] at hs1 hs2
    rw [show T + (d + 1) = T + d + 1 by omega] at hs2 ⊢
    have hstep : f (T + d + 1) = f (T + d) := by
      rcases eq1 : f (T + d) with ⟨a1, a2, a3, a4, a5, a6, a7⟩
      rcases eq2 : f (T + d + 1) with ⟨b1, b2, b3, b4, b5, b6, b7⟩
      rw [eq1] at hm hs1
      rw [eq2] at hm hs2
      dsimp only at hm hs1 hs2
      have : a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    exact hstep.trans ih

/-- A game state `g₁` agrees with `g₂` on all mathematical observable fields (coordinates,
tracked word lists, free-program counters, red declarations/cells, and staircase anchor). -/
def GameCoreEq (g₁ g₂ : SimGameData) : Prop :=
  g₁.n = g₂.n ∧ g₁.c = g₂.c ∧ g₁.s = g₂.s ∧
  g₁.xPos = g₂.xPos ∧ g₁.yPos = g₂.yPos ∧
  g₁.xWords = g₂.xWords ∧ g₁.yWords = g₂.yWords ∧
  g₁.redProgs = g₂.redProgs ∧ g₁.redCells = g₂.redCells ∧
  g₁.anchor = g₂.anchor ∧ g₁.curJ = g₂.curJ ∧
  g₁.usedX = g₂.usedX ∧ g₁.usedY = g₂.usedY

theorem GameCoreEq_def (g₁ g₂ : SimGameData) :
    GameCoreEq g₁ g₂ =
      (g₁.n = g₂.n ∧ g₁.c = g₂.c ∧ g₁.s = g₂.s ∧
      g₁.xPos = g₂.xPos ∧ g₁.yPos = g₂.yPos ∧
      g₁.xWords = g₂.xWords ∧ g₁.yWords = g₂.yWords ∧
      g₁.redProgs = g₂.redProgs ∧ g₁.redCells = g₂.redCells ∧
      g₁.anchor = g₂.anchor ∧ g₁.curJ = g₂.curJ ∧
      g₁.usedX = g₂.usedX ∧ g₁.usedY = g₂.usedY) := by rfl

theorem GameCoreEq.refl (g : SimGameData) : GameCoreEq g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem GameCoreEq.symm {g₁ g₂ : SimGameData} (h : GameCoreEq g₁ g₂) : GameCoreEq g₂ g₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
   h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩

theorem GameCoreEq.trans {g₁ g₂ g₃ : SimGameData} (h₁ : GameCoreEq g₁ g₂)
    (h₂ : GameCoreEq g₂ g₃) : GameCoreEq g₁ g₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
   h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
   h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.1,
   h₁.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.1,
   h₁.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.1,
   h₁.2.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.2.1,
   h₁.2.2.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.2.2.1,
   h₁.2.2.2.2.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.2.2.2.2.1,
   h₁.2.2.2.2.2.2.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma stepBobMove_false_xPos (reg : SimRegime) (g : SimGameData) :
    (stepBobMove reg g false).1.xPos = g.xPos + 1 := by
  rw [stepBobMove_def]; split_ifs <;> simp_all

private lemma stepBobMove_true_yPos (reg : SimRegime) (g : SimGameData) :
    (stepBobMove reg g true).1.yPos = g.yPos + 1 := by
  rw [stepBobMove_def]; split_ifs <;> simp_all
  split_ifs <;> rfl

private lemma stepGameAtom_core_eq_of_tup_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {t : ℕ} {g : SimGameData} {emitU emitV : List (List Bool × List Bool)}
    (hxpos : (stepGameAtom reg cW cT t g emitU emitV).1.xPos = g.xPos)
    (hypos : (stepGameAtom reg cW cT t g emitU emitV).1.yPos = g.yPos)
    (hred : (stepGameAtom reg cW cT t g emitU emitV).1.redProgs.length = g.redProgs.length)
    (hxw : (stepGameAtom reg cW cT t g emitU emitV).1.xWords.length = g.xWords.length)
    (hyw : (stepGameAtom reg cW cT t g emitU emitV).1.yWords.length = g.yWords.length) :
    GameCoreEq (stepGameAtom reg cW cT t g emitU emitV).1 g := by
  rw [stepGameAtom_def] at hxpos hypos hred hxw hyw ⊢
  dsimp only at hxpos hypos hred hxw hyw ⊢
  split_ifs at hxpos hypos hred hxw hyw ⊢
  · dsimp only at hxpos; omega
  · dsimp only at hypos; omega
  · rcases hbm : oneStepBobMove _ _ _ _ _ _ with _ | b
    · simp only [hbm] at hxpos hypos hred hxw hyw ⊢
      rw [stepCScanner_def] at hxpos hypos hred hxw hyw ⊢
      dsimp only at hxpos hypos hred hxw hyw ⊢
      split_ifs at hxpos hypos hred hxw hyw ⊢
      · rw [stepCScannerYCW_def] at hxpos hypos hred hxw hyw ⊢
        dsimp only at hxpos hypos hred hxw hyw ⊢
        split_ifs at hxpos hypos hred hxw hyw ⊢
        · exact GameCoreEq.refl g
        · rcases hev : evalPlainStep _ _ _ _ with _ | w
          · exact GameCoreEq.refl g
          · simp only [hev] at hxpos hypos hred hxw hyw ⊢
            rw [addYWord_def] at hxpos hypos hred hxw hyw ⊢
            split_ifs at hxpos hypos hred hxw hyw ⊢ <;>
              (dsimp only at hxpos hypos hxw hyw; simp only [List.length_cons] at hxw hyw
               first | omega | exact GameCoreEq.refl g)
      · rw [stepCScannerXCW_def] at hxpos hypos hred hxw hyw ⊢
        dsimp only at hxpos hypos hred hxw hyw ⊢
        split_ifs at hxpos hypos hred hxw hyw ⊢
        · exact GameCoreEq.refl g
        · exact GameCoreEq.refl g
        · rcases hev : evalPlainStep _ _ _ _ with _ | w
          · exact GameCoreEq.refl g
          · simp only [hev] at hxpos hypos hred hxw hyw ⊢
            rw [addXWord_def] at hxpos hypos hred hxw hyw ⊢
            split_ifs at hxpos hypos hred hxw hyw ⊢ <;>
              (dsimp only at hxpos hypos hxw hyw; simp only [List.length_cons] at hxw hyw
               first | omega | exact GameCoreEq.refl g)
      · rw [stepCScannerYEmit_def] at hxpos hypos hred hxw hyw ⊢
        dsimp only at hxpos hypos hred hxw hyw ⊢
        split_ifs at hxpos hypos hred hxw hyw ⊢
        · rw [addYWord_def] at hxpos hypos hred hxw hyw ⊢
          split_ifs at hxpos hypos hred hxw hyw ⊢ <;>
            (dsimp only at hxpos hypos hxw hyw; simp only [List.length_cons] at hxw hyw
             first | omega | exact GameCoreEq.refl g)
        · exact GameCoreEq.refl g
      · rw [stepCScannerXEmit_def] at hxpos hypos hred hxw hyw ⊢
        dsimp only at hxpos hypos hred hxw hyw ⊢
        split_ifs at hxpos hypos hred hxw hyw ⊢
        · exact GameCoreEq.refl g
        · rw [addXWord_def] at hxpos hypos hred hxw hyw ⊢
          split_ifs at hxpos hypos hred hxw hyw ⊢ <;>
            (dsimp only at hxpos hypos hxw hyw; simp only [List.length_cons] at hxw hyw
             first | omega | exact GameCoreEq.refl g)
        · exact GameCoreEq.refl g
        · rw [addXWord_def] at hxpos hypos hred hxw hyw ⊢
          split_ifs at hxpos hypos hred hxw hyw ⊢ <;>
            (dsimp only at hxpos hypos hxw hyw; simp only [List.length_cons] at hxw hyw
             first | omega | exact GameCoreEq.refl g)
        · exact GameCoreEq.refl g
      · rw [stepCScannerRed_def] at hxpos hypos hred hxw hyw ⊢
        dsimp only at hxpos hypos hred hxw hyw ⊢
        rcases hfind : List.find? _ _ with _ | q
        · exact GameCoreEq.refl g
        · simp only [hfind] at hred; simp [List.length_cons] at hred
    · simp only [hbm] at hxpos hypos
      cases b
      · rw [stepBobMove_false_xPos] at hxpos; omega
      · rw [stepBobMove_true_yPos] at hypos; omega

/-- Every game `k` in `runSim reg cW cT` eventually reaches a permanent limit core state. -/
theorem simGame_stabilizes (reg : SimRegime) (cW cT : Nat.Partrec.Code) (k : ℕ) :
    ∃ T : ℕ, k + 1 ≤ T ∧ ∀ t ≥ T,
      GameCoreEq (simGameAt reg cW cT k t) (simGameAt reg cW cT k T) := by
  let tup : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun t ↦
    let g := simGameAt reg cW cT k t
    (g.xPos, g.yPos, g.usedX, g.usedY, g.redProgs.length, g.xWords.length, g.yWords.length)
  have hmono : ∀ t,
      (tup t).1 ≤ (tup (t + 1)).1 ∧
      (tup t).2.1 ≤ (tup (t + 1)).2.1 ∧
      (tup t).2.2.1 ≤ (tup (t + 1)).2.2.1 ∧
      (tup t).2.2.2.1 ≤ (tup (t + 1)).2.2.2.1 ∧
      (tup t).2.2.2.2.1 ≤ (tup (t + 1)).2.2.2.2.1 ∧
      (tup t).2.2.2.2.2.1 ≤ (tup (t + 1)).2.2.2.2.2.1 ∧
      (tup t).2.2.2.2.2.2 ≤ (tup (t + 1)).2.2.2.2.2.2 := fun t ↦ by
    have hm := simGameAt_mono_step reg cW cT k t
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩
  let n := reg.nAt k
  let c := reg.cAt k
  let s := reg.sOf n
  let B : ℕ :=
    2 ^ (n + c + 1) + 2 ^ n + 2 ^ (n + c + 1) + 2 ^ n + 2 ^ s +
      (2 ^ (n + c + 1) + 2 ^ (n + c - reg.e + 1) + 2 ^ n) + (2 ^ (n + 1) + 2 ^ n)
  have hbdd : ∀ t,
      (tup t).1 + (tup t).2.1 + (tup t).2.2.1 + (tup t).2.2.2.1 +
      (tup t).2.2.2.2.1 + (tup t).2.2.2.2.2.1 + (tup t).2.2.2.2.2.2 ≤ B := fun t ↦ by
    have hb := simGameAt_bounded reg cW cT k t
    dsimp only [tup, B, n, c, s]
    omega
  obtain ⟨T₀, hT₀⟩ := monotone_7tuple_stabilizes tup B hmono hbdd
  refine ⟨max T₀ (k + 1), le_max_right _ _, fun t ht ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact GameCoreEq.refl _
  | succ d ih =>
    have ihd := ih
    have hstep_tup : tup (max T₀ (k + 1) + d + 1) = tup (max T₀ (k + 1) + d) := by
      rw [hT₀ (max T₀ (k + 1) + d + 1) (by omega), hT₀ (max T₀ (k + 1) + d) (by omega)]
    rw [show max T₀ (k + 1) + (d + 1) = max T₀ (k + 1) + d + 1 by omega]
    by_cases hk : k = (max T₀ (k + 1) + d).unpair.1
    · set T := max T₀ (k + 1)
      set t₁ := T + d
      have hcore_step : GameCoreEq (simGameAt reg cW cT k (t₁ + 1)) (simGameAt reg cW cT k t₁) := by
        have hxpos_eq : (simGameAt reg cW cT k (t₁ + 1)).xPos =
            (simGameAt reg cW cT k t₁).xPos := congrArg Prod.fst hstep_tup
        have hypos_eq : (simGameAt reg cW cT k (t₁ + 1)).yPos =
            (simGameAt reg cW cT k t₁).yPos := congrArg (fun p ↦ p.2.1) hstep_tup
        have hred_eq : (simGameAt reg cW cT k (t₁ + 1)).redProgs.length =
            (simGameAt reg cW cT k t₁).redProgs.length :=
          congrArg (fun p ↦ p.2.2.2.2.1) hstep_tup
        have hxw_eq : (simGameAt reg cW cT k (t₁ + 1)).xWords.length =
            (simGameAt reg cW cT k t₁).xWords.length :=
          congrArg (fun p ↦ p.2.2.2.2.2.1) hstep_tup
        have hyw_eq : (simGameAt reg cW cT k (t₁ + 1)).yWords.length =
            (simGameAt reg cW cT k t₁).yWords.length :=
          congrArg (fun p ↦ p.2.2.2.2.2.2) hstep_tup
        have hsucc : simGameAt reg cW cT k (t₁ + 1) =
            (stepGameAtom reg cW cT t₁ (simGameAt reg cW cT k t₁)
              (simEmitU reg cW cT t₁) (simEmitV reg cW cT t₁)).1 := by
          conv_lhs => rw [hk, simGameAt_succ_self, ← hk]
        rw [hsucc] at hxpos_eq hypos_eq hred_eq hxw_eq hyw_eq ⊢
        exact stepGameAtom_core_eq_of_tup_eq hxpos_eq hypos_eq hred_eq hxw_eq hyw_eq
      exact hcore_step.trans ihd
    · rw [simGameAt_succ_ne reg cW cT hk]
      exact ihd

/-! ## Stabilization Consequences for Substeps and C-Scanners -/

/-- Prefix monotonicity of `simEmitU` across arbitrary step budgets `t₁ ≤ t₂`. -/
theorem simEmitU_prefix_le {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : simEmitU reg cW cT t₁ <+: simEmitU reg cW cT t₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (simEmitU_prefix reg cW cT _)

/-- Prefix monotonicity of `simEmitV` across arbitrary step budgets `t₁ ≤ t₂`. -/
theorem simEmitV_prefix_le {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : simEmitV reg cW cT t₁ <+: simEmitV reg cW cT t₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (simEmitV_prefix reg cW cT _)

/-- Membership monotonicity of `simEmitU` across `t₁ ≤ t₂`. -/
theorem simEmitU_mono_sub {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {px : List Bool × List Bool} (hpx : px ∈ simEmitU reg cW cT t₁) :
    px ∈ simEmitU reg cW cT t₂ :=
  (simEmitU_prefix_le ht).mem hpx

/-- Membership monotonicity of `simEmitV` across `t₁ ≤ t₂`. -/
theorem simEmitV_mono_sub {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {px : List Bool × List Bool} (hpx : px ∈ simEmitV reg cW cT t₁) :
    px ∈ simEmitV reg cW cT t₂ :=
  (simEmitV_prefix_le ht).mem hpx

/-- Existence of a global clock `t ≥ m` scheduled for game `k` with substep residue `r < 5`. -/
theorem exists_pair_step_eq (k m r : ℕ) (hr : r < 5) :
    ∃ t ≥ m, t.unpair.1 = k ∧ t.unpair.2 % 5 = r := by
  refine ⟨Nat.pair k (5 * (m + 1) + r), ?_, by simp, ?_⟩
  · have := Nat.right_le_pair k (5 * (m + 1) + r); omega
  · simp [Nat.unpair_pair]; omega

/-- Consequences of `stepGameAtom` preserving `GameCoreEq`: no pending `H`-catchup on either
axis, and `oneStepBobMove` returns `none`. -/
theorem stepGameAtom_sub_eq_implies {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {t : ℕ} {g : SimGameData} {emitU emitV : List (List Bool × List Bool)}
    (hcore : GameCoreEq (stepGameAtom reg cW cT t g emitU emitV).1 g) :
    ¬ (reg.xIsH g.c = true ∧ (wordsOfLength (g.n + g.c)).getD g.xPos [] ∈ g.xWords) ∧
    ¬ (reg.yIsH g.c = true ∧ (wordsOfLength g.n).getD g.yPos [] ∈ g.yWords) ∧
    oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos = none := by
  have hx := hcore.2.2.2.1
  have hy := hcore.2.2.2.2.1
  rw [stepGameAtom_def] at hx hy
  dsimp only at hx hy
  by_cases hxcond :
      (reg.xIsH g.c && decide ((wordsOfLength (g.n + g.c)).getD g.xPos [] ∈ g.xWords)) = true
  · simp only [hxcond, ↓reduceIte] at hx
    omega
  · simp only [Bool.eq_false_iff.mpr hxcond, Bool.false_eq_true, ↓reduceIte] at hx hy
    by_cases hycond :
        (reg.yIsH g.c && decide ((wordsOfLength g.n).getD g.yPos [] ∈ g.yWords)) = true
    · simp only [hycond, ↓reduceIte] at hy
      omega
    · simp only [Bool.eq_false_iff.mpr hycond, Bool.false_eq_true, ↓reduceIte] at hx hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hxcond hycond
      refine ⟨hxcond, hycond, ?_⟩
      rcases hbm : oneStepBobMove g.redCells g.anchor (reg.fOf g.c) g.curJ g.xPos g.yPos
        with _ | b
      · rfl
      · simp only [hbm] at hx hy
        cases b
        · rw [stepBobMove_false_xPos] at hx; omega
        · rw [stepBobMove_true_yPos] at hy; omega

/-- If `stepCScannerRed` fails to add any program to `redProgs`, every short program `q ∉ redProgs`
has at least one red input on which `cT` has not halted within `t` steps. -/
theorem stepCScannerRed_none_of_core_eq {reg : SimRegime} {cT : Nat.Partrec.Code}
    {t : ℕ} {g : SimGameData}
    (hred : (stepCScannerRed reg cT t g).redProgs = g.redProgs) :
    ∀ q ∈ progsLengthLt g.s, q ∉ g.redProgs →
      ∃ inp ∈ redInputs reg g.n g.c, (evalPlainStep cT q inp t).isSome = false := by
  intro q hq hnq
  rw [stepCScannerRed_def] at hred
  dsimp only at hred
  rcases hfind : (progsLengthLt g.s).find? (fun q' ↦
      !decide (q' ∈ g.redProgs) &&
        (redInputs reg g.n g.c).all fun inp ↦ (evalPlainStep cT q' inp t).isSome) with _ | q'
  · have hf := List.find?_eq_none.mp hfind q hq
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, not_and] at hf
    have hnot_all := hf hnq
    push Not at hnot_all
    rcases hnot_all with ⟨inp, hinp, hsome⟩
    exact ⟨inp, hinp, Bool.eq_false_iff.mpr hsome⟩
  · rw [hfind] at hred
    dsimp only at hred
    have hlen := congrArg List.length hred
    simp at hlen

/-- If `addYWord` stabilizes the core game state, then the inserted word `w` is already recorded in
the appropriate word list(s). -/
theorem addYWord_stable_mem {reg : SimRegime} {g : SimGameData} {w : List Bool}
    (htransp : reg.isTransp g.c = true → ∀ u ∈ g.xWords, u.length = g.n → u ∈ g.yWords)
    (hcore : GameCoreEq (addYWord reg g w) g) (hw : w.length = g.n ∨ reg.yIsH g.c = false) :
    (reg.isTransp g.c = true → w ∈ g.xWords) ∧
    (reg.yIsH g.c = true → w ∈ g.yWords) ∧
    (reg.yIsH g.c = false → w ∈ g.yWords) := by
  have hxpos := hcore.2.2.2.1
  have hypos := hcore.2.2.2.2.1
  have hxw := hcore.2.2.2.2.2.1
  have hyw := hcore.2.2.2.2.2.2.1
  rw [addYWord_def] at hxpos hypos hxw hyw
  by_cases htr : reg.isTransp g.c = true
  · simp only [htr, ↓reduceIte] at hxpos hypos hxw hyw
    by_cases hmem : w ∈ g.xWords
    · refine ⟨fun _ ↦ hmem, fun hyish ↦ ?_, fun hyish ↦ ?_⟩
      · rcases hw with hwl | hfalse
        · exact htransp htr w hmem hwl
        · simp [hyish] at hfalse
      · cases reg <;> simp [SimRegime.isTransp_def] at htr
        simp [SimRegime.yIsH_def, htr] at hyish
    · simp only [hmem, ↓reduceIte] at hxpos
      omega
  · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hxpos hypos hxw hyw
    refine ⟨fun ht ↦ absurd ht (by simp [htr]), fun hyish ↦ ?_, fun hyish ↦ ?_⟩
    · simp only [hyish, ↓reduceIte] at hyw
      split_ifs at hyw with hcond
      · have hlen := congrArg List.length hyw
        simp at hlen
      · rcases hw with hwl | hfalse
        · by_contra hnw; exact hcond ⟨hwl, hnw⟩
        · simp [hyish] at hfalse
    · simp only [hyish, Bool.false_eq_true, ↓reduceIte] at hypos
      by_cases hmem : w ∈ g.yWords
      · exact hmem
      · simp only [hmem, not_false_eq_true, ↓reduceIte] at hypos
        omega

/-- In a transposed game where `addYWord` stabilizes the core state, `w` belongs to `g.xWords`. -/
theorem addYWord_stable_mem_x {reg : SimRegime} {g : SimGameData} {w : List Bool}
    (hcore : GameCoreEq (addYWord reg g w) g) (htr : reg.isTransp g.c = true) :
    w ∈ g.xWords := by
  have hxpos := hcore.2.2.2.1
  rw [addYWord_def] at hxpos
  simp only [htr, ↓reduceIte] at hxpos
  by_cases hmem : w ∈ g.xWords
  · exact hmem
  · simp only [hmem, ↓reduceIte] at hxpos
    omega

/-- If `addXWord` stabilizes the core state (in a non-transposed game), `w` belongs to `g.xWords`.
-/
theorem addXWord_stable_mem {reg : SimRegime} {g : SimGameData} {w : List Bool}
    (hcore : GameCoreEq (addXWord reg g w) g)
    (hw : w.length = g.n + g.c ∨ reg.xIsH g.c = false) :
    w ∈ g.xWords := by
  have hxpos := hcore.2.2.2.1
  have hxw := hcore.2.2.2.2.2.1
  rw [addXWord_def] at hxpos hxw
  by_cases hxish : reg.xIsH g.c = true
  · simp only [hxish, ↓reduceIte] at hxw
    split_ifs at hxw with hcond
    · have hlen := congrArg List.length hxw
      simp at hlen
    · rcases hw with hwl | hfalse
      · by_contra hnw; exact hcond ⟨hwl, hnw⟩
      · simp [hxish] at hfalse
  · simp only [hxish, Bool.false_eq_true, ↓reduceIte] at hxpos
    by_cases hmem : w ∈ g.xWords
    · exact hmem
    · simp only [hmem, not_false_eq_true, ↓reduceIte] at hxpos
      omega

theorem addYWord_with_yCWIdx (reg : SimRegime) (g : SimGameData) (w : List Bool) (i : ℕ) :
    GameCoreEq (addYWord reg { g with yCWIdx := i } w) (addYWord reg g w) := by
  rw [addYWord_def, addYWord_def]
  split_ifs <;> exact GameCoreEq.refl _

theorem addYWord_with_yEmitIdx (reg : SimRegime) (g : SimGameData) (w : List Bool) (i : ℕ) :
    GameCoreEq (addYWord reg { g with yEmitIdx := i } w) (addYWord reg g w) := by
  rw [addYWord_def, addYWord_def]
  split_ifs <;> exact GameCoreEq.refl _

theorem addXWord_with_xCWIdx (reg : SimRegime) (g : SimGameData) (w : List Bool) (i : ℕ) :
    GameCoreEq (addXWord reg { g with xCWIdx := i } w) (addXWord reg g w) := by
  rw [addXWord_def, addXWord_def]
  split_ifs <;> exact GameCoreEq.refl _

theorem addXWord_with_xEmitIdx (reg : SimRegime) (g : SimGameData) (w : List Bool) (i : ℕ) :
    GameCoreEq (addXWord reg { g with xEmitIdx := i } w) (addXWord reg g w) := by
  rw [addXWord_def, addXWord_def]
  split_ifs <;> exact GameCoreEq.refl _

/-- When `stepGameAtom` preserves `GameCoreEq`, it simplifies directly to `stepCScanner`. -/
theorem stepGameAtom_sub_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t : ℕ}
    {g : SimGameData} {emitU emitV : List (List Bool × List Bool)}
    (hcore : GameCoreEq (stepGameAtom reg cW cT t g emitU emitV).1 g) :
    (stepGameAtom reg cW cT t g emitU emitV).1 =
      stepCScanner reg cW cT t g emitU emitV := by
  rcases stepGameAtom_sub_eq_implies hcore with ⟨hx, hy, hbm⟩
  rw [stepGameAtom_def]
  dsimp only
  split_ifs with hxcond hycond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxcond
    exact absurd hxcond hx
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hycond
    exact absurd hycond hy
  · simp [hbm]

/-- Substep dispatch equations for `stepCScanner`. -/
theorem stepCScanner_of_sub {reg : SimRegime} {cW cT : Nat.Partrec.Code} {t : ℕ}
    {g : SimGameData} {emitU emitV : List (List Bool × List Bool)} :
    (t.unpair.2 % 5 = 0 → stepCScanner reg cW cT t g emitU emitV = stepCScannerYCW reg cW t g) ∧
    (t.unpair.2 % 5 = 1 → stepCScanner reg cW cT t g emitU emitV = stepCScannerXCW reg cW t g) ∧
    (t.unpair.2 % 5 = 2 → stepCScanner reg cW cT t g emitU emitV = stepCScannerYEmit reg g emitU) ∧
    (t.unpair.2 % 5 = 3 →
      stepCScanner reg cW cT t g emitU emitV = stepCScannerXEmit reg g emitU emitV) ∧
    (t.unpair.2 % 5 = 4 → stepCScanner reg cW cT t g emitU emitV = stepCScannerRed reg cT t g) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [stepCScanner_def] <;> simp [h]

/-- After stabilization time `T`, each `stepCScanner` action on game `k` preserves `GameCoreEq`. -/
theorem simGameAt_sub_core_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht : T ≤ t) (hk : t.unpair.1 = k) :
    GameCoreEq (stepCScanner reg cW cT t (simGameAt reg cW cT k t)
      (simEmitU reg cW cT t) (simEmitV reg cW cT t)) (simGameAt reg cW cT k t) := by
  have h1 := hT (t + 1) (by omega)
  have h2 := hT t ht
  have hstep : GameCoreEq (simGameAt reg cW cT k (t + 1)) (simGameAt reg cW cT k t) :=
    h1.trans h2.symm
  rw [← hk] at hstep ⊢
  rw [simGameAt_succ_self] at hstep
  rw [← stepGameAtom_sub_eq hstep]
  exact hstep

private lemma simGameAt_sub_step_core_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht : T ≤ t) (hk : t.unpair.1 = k) :
    GameCoreEq (stepGameAtom reg cW cT t (simGameAt reg cW cT k t)
      (simEmitU reg cW cT t) (simEmitV reg cW cT t)).1 (simGameAt reg cW cT k t) := by
  have hstep := (hT (t + 1) (by omega)).trans (hT t ht).symm
  rw [← hk] at hstep ⊢
  rw [simGameAt_succ_self] at hstep
  exact hstep

/-- Exact transition of scanner cursors `(yCWIdx, xCWIdx, yEmitIdx, xEmitIdx)` at every step
`t ≥ T` after core stabilization. -/
theorem simGameAt_sub_nonred_fields_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht : T ≤ t) :
    (t.unpair.1 ≠ k → simGameAt reg cW cT k (t + 1) = simGameAt reg cW cT k t) ∧
    (t.unpair.1 = k → (t.unpair.2 % 5 = 0 →
      let g := simGameAt reg cW cT k t
      let g' := simGameAt reg cW cT k (t + 1)
      let len := (progsLengthLt (g.n - reg.e)).length
      g'.yCWIdx = (if len = 0 then g.yCWIdx else g.yCWIdx + 1) ∧
      g'.xCWIdx = g.xCWIdx ∧ g'.yEmitIdx = g.yEmitIdx ∧ g'.xEmitIdx = g.xEmitIdx) ∧
    (t.unpair.2 % 5 = 1 →
      let g := simGameAt reg cW cT k t
      let g' := simGameAt reg cW cT k (t + 1)
      let len := (progsLengthLt (g.n + g.c - reg.e)).length
      g'.yCWIdx = g.yCWIdx ∧
      g'.xCWIdx = (if reg.isTransp g.c ∨ len = 0 then g.xCWIdx else g.xCWIdx + 1) ∧
      g'.yEmitIdx = g.yEmitIdx ∧ g'.xEmitIdx = g.xEmitIdx) ∧
    (t.unpair.2 % 5 = 2 →
      let g := simGameAt reg cW cT k t
      let g' := simGameAt reg cW cT k (t + 1)
      let rel := (simEmitU reg cW cT t).filter fun px ↦ decide (px.1.length < g.n - 7)
      g'.yCWIdx = g.yCWIdx ∧ g'.xCWIdx = g.xCWIdx ∧
      g'.yEmitIdx = (if g.yEmitIdx < rel.length then g.yEmitIdx + 1 else g.yEmitIdx) ∧
      g'.xEmitIdx = g.xEmitIdx) ∧
    (t.unpair.2 % 5 = 3 →
      let g := simGameAt reg cW cT k t
      let g' := simGameAt reg cW cT k (t + 1)
      let src := if reg.sameMachine then simEmitU reg cW cT t else simEmitV reg cW cT t
      let rel := src.filter fun px ↦ decide (px.1.length < g.n - 7)
      g'.yCWIdx = g.yCWIdx ∧ g'.xCWIdx = g.xCWIdx ∧ g'.yEmitIdx = g.yEmitIdx ∧
      g'.xEmitIdx = (if !reg.isTransp g.c ∧ g.xEmitIdx < rel.length
        then g.xEmitIdx + 1 else g.xEmitIdx))) := by
  refine ⟨fun hk ↦ simGameAt_succ_ne reg cW cT hk.symm, fun hk ↦ ?_⟩
  have hstep := simGameAt_sub_step_core_eq hT ht hk
  have hs := stepGameAtom_sub_eq hstep
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
  · dsimp only
    rw [← hk, simGameAt_succ_self, hk, hs, (stepCScanner_of_sub).1 hr, stepCScannerYCW_def]
    dsimp only; split_ifs <;> try exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases evalPlainStep _ _ _ _ with _ | w
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · dsimp only; rw [addYWord_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [← hk, simGameAt_succ_self, hk, hs, (stepCScanner_of_sub).2.1 hr, stepCScannerXCW_def]
    dsimp only
    by_cases htr : reg.isTransp (simGameAt reg cW cT k t).c = true
    · simp [htr]
    · simp only [htr, Bool.false_eq_true, ↓reduceIte, false_or]
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · rcases evalPlainStep _ _ _ _ with _ | w
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · dsimp only; rw [addXWord_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [← hk, simGameAt_succ_self, hk, hs, (stepCScanner_of_sub).2.2.1 hr, stepCScannerYEmit_def]
    dsimp only
    split_ifs
    · rw [addYWord_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [← hk, simGameAt_succ_self, hk, hs, (stepCScanner_of_sub).2.2.2.1 hr,
      stepCScannerXEmit_def]
    dsimp only
    by_cases htr : reg.isTransp (simGameAt reg cW cT k t).c = true
    · simp [htr]
    · simp only [htr, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
      by_cases hsm : reg.sameMachine = true
      · simp only [hsm, ↓reduceIte]
        split_ifs
        · rw [addXWord_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · rw [addXWord_def]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩

private lemma simGameAt_yCWIdx_eq_of_no_hit {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t₁ t₂ : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht₁ : T ≤ t₁) (hle : t₁ ≤ t₂)
    (hno : ∀ t, t₁ ≤ t → t < t₂ → ¬ (t.unpair.1 = k ∧ t.unpair.2 % 5 = 0)) :
    (simGameAt reg cW cT k t₂).yCWIdx = (simGameAt reg cW cT k t₁).yCWIdx := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ d ih =>
    have ihd := ih fun t h1 h2 ↦ hno t h1 (by omega)
    rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega]
    have hnot := hno (t₁ + d) (Nat.le_add_right t₁ d) (by omega)
    have hsf := simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₁ + d)
    by_cases hk : (t₁ + d).unpair.1 = k
    · have hr0 : (t₁ + d).unpair.2 % 5 ≠ 0 := fun h ↦ hnot ⟨hk, h⟩
      have hs := stepGameAtom_sub_eq (simGameAt_sub_step_core_eq hT (by omega) hk)
      have h1 : (simGameAt reg cW cT k ((t₁ + d) + 1)).yCWIdx =
          (simGameAt reg cW cT k (t₁ + d)).yCWIdx := by
        rw [← hk, simGameAt_succ_self, hk, hs, stepCScanner_def]
        dsimp only
        simp only [hr0, ↓reduceIte]
        split_ifs
        · rw [stepCScannerXCW_def]; dsimp only
          split_ifs <;> first | rfl | (rcases evalPlainStep _ _ _ _ with _ | w <;>
            [rfl; (dsimp only; rw [addXWord_def]; split_ifs <;> rfl)])
        · rw [stepCScannerYEmit_def]; dsimp only
          split_ifs <;> first | (rw [addYWord_def]; split_ifs <;> rfl) | rfl
        · rw [stepCScannerXEmit_def]; dsimp only
          split_ifs <;> first | (rw [addXWord_def]; split_ifs <;> rfl) | rfl
        · rw [stepCScannerRed_def]; dsimp only
          rcases List.find? _ _ with _ | q <;> rfl
      exact h1.trans ihd
    · rw [hsf.1 hk, ihd]

private lemma simGameAt_xCWIdx_eq_of_no_hit {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t₁ t₂ : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht₁ : T ≤ t₁) (hle : t₁ ≤ t₂)
    (hno : ∀ t, t₁ ≤ t → t < t₂ → ¬ (t.unpair.1 = k ∧ t.unpair.2 % 5 = 1)) :
    (simGameAt reg cW cT k t₂).xCWIdx = (simGameAt reg cW cT k t₁).xCWIdx := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => rfl
  | succ d ih =>
    have ihd := ih fun t h1 h2 ↦ hno t h1 (by omega)
    rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega]
    have hnot := hno (t₁ + d) (Nat.le_add_right t₁ d) (by omega)
    have hsf := simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₁ + d)
    by_cases hk : (t₁ + d).unpair.1 = k
    · have hr1 : (t₁ + d).unpair.2 % 5 ≠ 1 := fun h ↦ hnot ⟨hk, h⟩
      have hs := stepGameAtom_sub_eq (simGameAt_sub_step_core_eq hT (by omega) hk)
      have h1 : (simGameAt reg cW cT k ((t₁ + d) + 1)).xCWIdx =
          (simGameAt reg cW cT k (t₁ + d)).xCWIdx := by
        rw [← hk, simGameAt_succ_self, hk, hs, stepCScanner_def]
        dsimp only
        simp only [hr1, ↓reduceIte]
        split_ifs
        · rw [stepCScannerYCW_def]; dsimp only
          split_ifs <;> first | rfl | (rcases evalPlainStep _ _ _ _ with _ | w <;>
            [rfl; (dsimp only; rw [addYWord_def]; split_ifs <;> rfl)])
        · rw [stepCScannerYEmit_def]; dsimp only
          split_ifs <;> first | (rw [addYWord_def]; split_ifs <;> rfl) | rfl
        · rw [stepCScannerXEmit_def]; dsimp only
          split_ifs <;> first | (rw [addXWord_def]; split_ifs <;> rfl) | rfl
        · rw [stepCScannerRed_def]; dsimp only
          rcases List.find? _ _ with _ | q <;> rfl
      exact h1.trans ihd
    · rw [hsf.1 hk, ihd]

private lemma mod_dist_zero {a L x : ℕ} (ha : a < L) (h0 : (a + L - x % L) % L = 0) :
    x % L = a := by
  have hpos : 0 < L := lt_of_le_of_lt (Nat.zero_le a) ha
  have hlt : x % L < L := Nat.mod_lt x hpos
  have hdvd : L ∣ a + L - x % L := Nat.dvd_of_mod_eq_zero h0
  rcases hdvd with ⟨q, hq⟩
  rcases q with _ | _ | q
  · omega
  · omega
  · have : L * (q + 1 + 1) ≥ 2 * L := by nlinarith
    omega

private lemma mod_dist_step {a L x d : ℕ} (ha : a < L) (hd : (a + L - x % L) % L = d + 1) :
    (a + L - (x + 1) % L) % L = d := by
  have hpos : 0 < L := lt_of_le_of_lt (Nat.zero_le a) ha
  have hlt : x % L < L := Nat.mod_lt x hpos
  have h1 : (x + 1) % L = (x % L + 1) % L := by simp [Nat.add_mod]
  rw [h1]
  by_cases hwrap : x % L + 1 = L
  · rw [hwrap, Nat.mod_self, Nat.sub_zero]
    have haL : (a + L) % L = a := by simp [Nat.mod_eq_of_lt ha]
    rw [haL]
    have hsub : a + L - x % L = a + 1 := by omega
    rw [hsub] at hd
    by_cases hL : a + 1 = L
    · rw [hL, Nat.mod_self] at hd; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hd; omega
  · have hlt2 : x % L + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    by_cases hge : L ≤ a + L - (x % L + 1)
    · have hge0 : L ≤ a + L - x % L := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_sub_mod hge0, Nat.mod_eq_of_lt (by omega)] at hd
      omega
    · by_cases heqL : a + L - x % L = L
      · rw [heqL, Nat.mod_self] at hd; omega
      · have hlt0 : a + L - x % L < L := by omega
        rw [Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt0] at hd
        omega

/-- After stabilization, `yCWIdx % L` eventually attains any residue `a < L` at a `sub = 0` step of
game `k` beyond `t₀`. -/
theorem eventually_yCWIdx_mod_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (hlen_pos : 0 < (progsLengthLt ((simGameAt reg cW cT k T).n - reg.e)).length)
    (t₀ a : ℕ) (ht₀ : T ≤ t₀)
    (ha : a < (progsLengthLt ((simGameAt reg cW cT k T).n - reg.e)).length) :
    ∃ t ≥ t₀, t.unpair.1 = k ∧ t.unpair.2 % 5 = 0 ∧
      (simGameAt reg cW cT k t).yCWIdx %
        (progsLengthLt ((simGameAt reg cW cT k T).n - reg.e)).length = a := by
  classical
  let L := (progsLengthLt ((simGameAt reg cW cT k T).n - reg.e)).length
  have hdist : ∀ d t, T ≤ t →
      (a + L - (simGameAt reg cW cT k t).yCWIdx % L) % L = d →
      ∃ t' ≥ t, t'.unpair.1 = k ∧ t'.unpair.2 % 5 = 0 ∧
        (simGameAt reg cW cT k t').yCWIdx % L = a := by
    intro d
    induction d with
    | zero =>
      intro t ht hd
      have hex := exists_pair_step_eq k t 0 (by omega)
      let t₁ := Nat.find hex
      have ht₁_spec := Nat.find_spec hex
      have hno : ∀ s, t ≤ s → s < t₁ → ¬ (s.unpair.1 = k ∧ s.unpair.2 % 5 = 0) :=
        fun s hs1 hs2 ⟨hk, hr⟩ ↦ Nat.find_min hex hs2 ⟨hs1, hk, hr⟩
      have heq := simGameAt_yCWIdx_eq_of_no_hit hT ht ht₁_spec.1 hno
      have hmod : (simGameAt reg cW cT k t).yCWIdx % L = a := mod_dist_zero ha hd
      exact ⟨t₁, ht₁_spec.1, ht₁_spec.2.1, ht₁_spec.2.2, (congrArg (· % L) heq).trans hmod⟩
    | succ d ih =>
      intro t ht hd
      have hex := exists_pair_step_eq k t 0 (by omega)
      let t₁ := Nat.find hex
      have ht₁_spec := Nat.find_spec hex
      have hno : ∀ s, t ≤ s → s < t₁ → ¬ (s.unpair.1 = k ∧ s.unpair.2 % 5 = 0) :=
        fun s hs1 hs2 ⟨hk, hr⟩ ↦ Nat.find_min hex hs2 ⟨hs1, hk, hr⟩
      have heq := simGameAt_yCWIdx_eq_of_no_hit hT ht ht₁_spec.1 hno
      have hsf := ((simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₁)).2
        ht₁_spec.2.1).1 ht₁_spec.2.2
      have hn_eq : (simGameAt reg cW cT k t₁).n = (simGameAt reg cW cT k T).n :=
        (hT t₁ (by omega)).1
      have hlen_ne : (progsLengthLt ((simGameAt reg cW cT k t₁).n - reg.e)).length ≠ 0 := by
        rw [hn_eq]; exact Nat.ne_of_gt hlen_pos
      have hinc : (simGameAt reg cW cT k (t₁ + 1)).yCWIdx =
          (simGameAt reg cW cT k t).yCWIdx + 1 := by
        have hinc0 := hsf.1
        simp only [hlen_ne, ↓reduceIte] at hinc0
        exact hinc0.trans (congrArg (· + 1) heq)
      have hstep_d : (a + L - (simGameAt reg cW cT k (t₁ + 1)).yCWIdx % L) % L = d := by
        rw [hinc]
        exact mod_dist_step ha hd
      obtain ⟨t', ht'_ge, ht'_k, ht'_r, ht'_mod⟩ := ih (t₁ + 1) (by omega) hstep_d
      exact ⟨t', by omega, ht'_k, ht'_r, ht'_mod⟩
  exact hdist _ t₀ ht₀ rfl

/-- After stabilization in a non-transposed game, `xCWIdx % L` eventually attains any residue
`a < L` at a `sub = 1` step of game `k` beyond `t₀`. -/
theorem eventually_xCWIdx_mod_eq {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (hnt : reg.isTransp (simGameAt reg cW cT k T).c = false)
    (hlen_pos : 0 < (progsLengthLt ((simGameAt reg cW cT k T).n +
      (simGameAt reg cW cT k T).c - reg.e)).length)
    (t₀ a : ℕ) (ht₀ : T ≤ t₀)
    (ha : a < (progsLengthLt ((simGameAt reg cW cT k T).n +
      (simGameAt reg cW cT k T).c - reg.e)).length) :
    ∃ t ≥ t₀, t.unpair.1 = k ∧ t.unpair.2 % 5 = 1 ∧
      (simGameAt reg cW cT k t).xCWIdx %
        (progsLengthLt ((simGameAt reg cW cT k T).n +
          (simGameAt reg cW cT k T).c - reg.e)).length = a := by
  classical
  let L := (progsLengthLt ((simGameAt reg cW cT k T).n +
    (simGameAt reg cW cT k T).c - reg.e)).length
  have hdist : ∀ d t, T ≤ t →
      (a + L - (simGameAt reg cW cT k t).xCWIdx % L) % L = d →
      ∃ t' ≥ t, t'.unpair.1 = k ∧ t'.unpair.2 % 5 = 1 ∧
        (simGameAt reg cW cT k t').xCWIdx % L = a := by
    intro d
    induction d with
    | zero =>
      intro t ht hd
      have hex := exists_pair_step_eq k t 1 (by omega)
      let t₁ := Nat.find hex
      have ht₁_spec := Nat.find_spec hex
      have hno : ∀ s, t ≤ s → s < t₁ → ¬ (s.unpair.1 = k ∧ s.unpair.2 % 5 = 1) :=
        fun s hs1 hs2 ⟨hk, hr⟩ ↦ Nat.find_min hex hs2 ⟨hs1, hk, hr⟩
      have heq := simGameAt_xCWIdx_eq_of_no_hit hT ht ht₁_spec.1 hno
      have hmod : (simGameAt reg cW cT k t).xCWIdx % L = a := mod_dist_zero ha hd
      exact ⟨t₁, ht₁_spec.1, ht₁_spec.2.1, ht₁_spec.2.2, (congrArg (· % L) heq).trans hmod⟩
    | succ d ih =>
      intro t ht hd
      have hex := exists_pair_step_eq k t 1 (by omega)
      let t₁ := Nat.find hex
      have ht₁_spec := Nat.find_spec hex
      have hno : ∀ s, t ≤ s → s < t₁ → ¬ (s.unpair.1 = k ∧ s.unpair.2 % 5 = 1) :=
        fun s hs1 hs2 ⟨hk, hr⟩ ↦ Nat.find_min hex hs2 ⟨hs1, hk, hr⟩
      have heq := simGameAt_xCWIdx_eq_of_no_hit hT ht ht₁_spec.1 hno
      have hsf := ((simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₁)).2
        ht₁_spec.2.1).2.1 ht₁_spec.2.2
      have hnc_eq : (simGameAt reg cW cT k t₁).n = (simGameAt reg cW cT k T).n ∧
          (simGameAt reg cW cT k t₁).c = (simGameAt reg cW cT k T).c :=
        ⟨(hT t₁ (by omega)).1, (hT t₁ (by omega)).2.1⟩
      have htr_f : reg.isTransp (simGameAt reg cW cT k t₁).c = false := by
        rw [hnc_eq.2]; exact hnt
      have hlen_ne : (progsLengthLt ((simGameAt reg cW cT k t₁).n +
          (simGameAt reg cW cT k t₁).c - reg.e)).length ≠ 0 := by
        rw [hnc_eq.1, hnc_eq.2]; exact Nat.ne_of_gt hlen_pos
      have hinc : (simGameAt reg cW cT k (t₁ + 1)).xCWIdx =
          (simGameAt reg cW cT k t).xCWIdx + 1 := by
        have hinc0 := hsf.2.1
        simp only [htr_f, Bool.false_eq_true, hlen_ne, or_self, ↓reduceIte] at hinc0
        exact hinc0.trans (congrArg (· + 1) heq)
      have hstep_d : (a + L - (simGameAt reg cW cT k (t₁ + 1)).xCWIdx % L) % L = d := by
        rw [hinc]
        exact mod_dist_step ha hd
      obtain ⟨t', ht'_ge, ht'_k, ht'_r, ht'_mod⟩ := ih (t₁ + 1) (by omega) hstep_d
      exact ⟨t', by omega, ht'_k, ht'_r, ht'_mod⟩
  exact hdist _ t₀ ht₀ rfl

/-- Monotonicity of `yEmitIdx` after core stabilization. -/
theorem simGameAt_yEmitIdx_mono {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t₁ t₂ : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht₁ : T ≤ t₁) (hle : t₁ ≤ t₂) :
    (simGameAt reg cW cT k t₁).yEmitIdx ≤ (simGameAt reg cW cT k t₂).yEmitIdx := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have ihd := ih
    have hsf := simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₁ + d)
    by_cases hk : (t₁ + d).unpair.1 = k
    · have hs := stepGameAtom_sub_eq (simGameAt_sub_step_core_eq hT (by omega) hk)
      have h1 : (simGameAt reg cW cT k (t₁ + d)).yEmitIdx ≤
          (simGameAt reg cW cT k (t₁ + d + 1)).yEmitIdx := by
        conv_rhs => rw [← hk, simGameAt_succ_self, hk, hs, stepCScanner_def]
        dsimp only
        split_ifs
        · rw [stepCScannerYCW_def]; dsimp only
          split_ifs <;> first | exact le_rfl | (rcases evalPlainStep _ _ _ _ with _ | w <;>
            [exact le_rfl; (dsimp only; rw [addYWord_def]; split_ifs <;> exact le_rfl)])
        · rw [stepCScannerXCW_def]; dsimp only
          split_ifs <;> first | exact le_rfl | (rcases evalPlainStep _ _ _ _ with _ | w <;>
            [exact le_rfl; (dsimp only; rw [addXWord_def]; split_ifs <;> exact le_rfl)])
        · rw [stepCScannerYEmit_def]; dsimp only
          split_ifs
          · rw [addYWord_def]; split_ifs <;> exact Nat.le_succ _
          · exact le_rfl
        · rw [stepCScannerXEmit_def]; dsimp only
          split_ifs <;> first | (rw [addXWord_def]; split_ifs <;> exact le_rfl) | exact le_rfl
        · rw [stepCScannerRed_def]; dsimp only
          rcases List.find? _ _ with _ | q <;> exact le_rfl
      rw [show t₁ + (d + 1) = t₁ + d + 1 by omega]
      exact ihd.trans h1
    · rw [show t₁ + (d + 1) = t₁ + d + 1 by omega, hsf.1 hk]
      exact ihd

/-- Monotonicity of `xEmitIdx` after core stabilization. -/
theorem simGameAt_xEmitIdx_mono {reg : SimRegime} {cW cT : Nat.Partrec.Code}
    {k T t₁ t₂ : ℕ} (hT : ∀ t' ≥ T, GameCoreEq (simGameAt reg cW cT k t') (simGameAt reg cW cT k T))
    (ht₁ : T ≤ t₁) (hle : t₁ ≤ t₂) :
    (simGameAt reg cW cT k t₁).xEmitIdx ≤ (simGameAt reg cW cT k t₂).xEmitIdx := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have ihd := ih
    have hsf := simGameAt_sub_nonred_fields_eq hT (by omega : T ≤ t₁ + d)
    by_cases hk : (t₁ + d).unpair.1 = k
    · have hs := stepGameAtom_sub_eq (simGameAt_sub_step_core_eq hT (by omega) hk)
      have h1 : (simGameAt reg cW cT k (t₁ + d)).xEmitIdx ≤
          (simGameAt reg cW cT k (t₁ + d + 1)).xEmitIdx := by
        conv_rhs => rw [← hk, simGameAt_succ_self, hk, hs, stepCScanner_def]
        dsimp only
        split_ifs
        · rw [stepCScannerYCW_def]; dsimp only
          split_ifs <;> first | exact le_rfl | (rcases evalPlainStep _ _ _ _ with _ | w <;>
            [exact le_rfl; (dsimp only; rw [addYWord_def]; split_ifs <;> exact le_rfl)])
        · rw [stepCScannerXCW_def]; dsimp only
          split_ifs <;> first | exact le_rfl | (rcases evalPlainStep _ _ _ _ with _ | w <;>
            [exact le_rfl; (dsimp only; rw [addXWord_def]; split_ifs <;> exact le_rfl)])
        · rw [stepCScannerYEmit_def]; dsimp only
          split_ifs <;> first | (rw [addYWord_def]; split_ifs <;> exact le_rfl) | exact le_rfl
        · rw [stepCScannerXEmit_def]; dsimp only
          split_ifs
          · exact le_rfl
          · rw [addXWord_def]; split_ifs <;> exact Nat.le_succ _
          · exact le_rfl
          · rw [addXWord_def]; split_ifs <;> exact Nat.le_succ _
          · exact le_rfl
        · rw [stepCScannerRed_def]; dsimp only
          rcases List.find? _ _ with _ | q <;> exact le_rfl
      rw [show t₁ + (d + 1) = t₁ + d + 1 by omega]
      exact ihd.trans h1
    · rw [show t₁ + (d + 1) = t₁ + d + 1 by omega, hsf.1 hk]
      exact ihd

end Papers.arxiv_2307_04530
