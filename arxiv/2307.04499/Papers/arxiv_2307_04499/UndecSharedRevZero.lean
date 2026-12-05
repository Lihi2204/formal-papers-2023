module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky
public import Papers.arxiv_2307_04499.UndecCommon
public import Papers.arxiv_2307_04499.UndecSharedDef
public import Papers.arxiv_2307_04499.UndecSharedProf
public import Papers.arxiv_2307_04499.UndecSharedMono
public import Papers.arxiv_2307_04499.UndecSharedRevBase
public import Mathlib.Data.Finset.Card

/-!
# Reverse Simulation Handover and Zero-Test Step (Theorem 5)

This module proves the handover helper `shared_finish_handover` and the zero-test step
`shared_sim_step_zero` for the reverse direction of Theorem 5 (`th:twomixed`).

## Main results

* `Papers.arxiv_2307_04499.shared_finish_handover`: finishes control handover from `C7(k)`.
* `Papers.arxiv_2307_04499.shared_sim_step_zero`: advances `SimState` across a `.zero c` step.
-/

public section

namespace Papers.arxiv_2307_04499

/-- Finish control handover from `C7(k)` with `¬ MidAny` and `S.pC` as sole active control
process, advancing `SimState M nSE σ r` to `SimState M nSE σ (r + 1)`. -/
theorem shared_finish_handover {M : MinskyMachine} (hNoHalt : ¬ M.Halts) {nSE : ℕ}
    {σ : Strategy (shAS M) 8 0 0 nSE} (hwin : IsWinning σ (phiShared M))
    {r : ℕ} (S : SimState M nSE σ r) {k : ℕ} (hk : k < M.trans.length)
    (hdst_lt : M.trans[k].dst < M.numStates)
    (hnotC8_0 : ¬ ProfC8 (sharedProfile (.fin S.hist)) S.pC)
    (hC7 : List (Event (shAS M) 8 0 0 nSE))
    (hpc7 : PrefixCompatible σ hC7)
    (hS7 : ¬ ProfSError (sharedProfile (.fin hC7)))
    (hE7 : ¬ ProfEError (sharedProfile (.fin hC7)))
    (hpC7 : ProfC7 (sharedProfile (.fin hC7)) S.pC)
    (hk7 : 1 ≤ ((sharedProfile (.fin hC7)).getS S.pC (M.numStates + k)).val)
    (hAct7 : ∀ p, ProfActiveCtrl (sharedProfile (.fin hC7)) p → p = S.pC)
    (hC8_7 : ∀ p, ProfC8 (sharedProfile (.fin hC7)) p ↔ ProfC8 (sharedProfile (.fin S.hist)) p)
    (hNoMid7 : ¬ ∃ p, ProfMidAny (sharedProfile (.fin hC7)) p)
    (hReach7 : Relation.ReflTransGen (fun c c' => ∃ t, MinskyStep M t c c') (M.initState, 0, 0)
      (M.trans[k].dst,
        (Finset.univ.filter (ProfONE (sharedProfile (.fin hC7)) false)).card,
        (Finset.univ.filter (ProfONE (sharedProfile (.fin hC7)) true)).card)) :
    Nonempty (SimState M nSE σ (r + 1)) := by
  set P0 := sharedProfile (.fin S.hist)
  set P7 := sharedProfile (.fin hC7)
  have hdst_ne_halt : M.trans[k].dst ≠ M.haltState := fun heq =>
    hNoHalt ((MinskyMachine.halts_iff M).mpr ⟨_, _, heq ▸ hReach7⟩)
  obtain ⟨h8, hpc8, hle8, _, hS8, hW8⟩ := pureSys_step hwin hpc7
  set P8 := sharedProfile (.fin h8)
  have hnoC6_7 : ¬ ∃ p, ProfC6 P7 p := fun ⟨p, hea, hnsf⟩ => by
    have hpeq : p = S.pC := hAct7 p ⟨by
      by_contra hno
      exact hE7 (Or.inl ⟨p, Or.inl (Or.inl (Or.inl ⟨Or.inr (Or.inl hea), hno⟩))⟩),
      fun hef => by
        have hsf : 1 ≤ (P7.getS p (shSFin M)).val := by
          by_contra h'
          exact hE7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hef, h'⟩))))⟩)
        exact hnsf hsf⟩
    subst hpeq; exact hnsf hpC7.1
  have hE8 : ¬ ProfEError P8 := not_profEError_of_leS hE7 hS8 hle8
    (fun ⟨q, hq⟩ => False.elim (hNoMid7 ⟨q, by
      rcases hq with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
    (fun h => False.elim (hnoC6_7 h))
  have hpC7_8 : ProfC7 P8 S.pC :=
    ⟨le_trans hpC7.1 (getS_le_of_leS hle8 S.pC _),
      by rw [getE_eq_of_leS hle8]; exact hpC7.2⟩
  have hnoC2_8 : ¬ ∃ p, ProfC2 P8 p := fun ⟨p, hC2⟩ => by
    have hnc8_8 : ¬ ProfC8 P8 p := not_c8_of_c2 hS8 hE8 hC2
    obtain ⟨⟨_, hest⟩, hntr⟩ := hC2
    have hest7 : 1 ≤ (P7.getE p shESt).val := by rwa [getE_eq_of_leS hle8] at hest
    have hnc8_7 : ¬ ProfC8 P7 p := by rw [profC8_iff, getE_eq_of_leS hle8] at hnc8_8; exact hnc8_8
    have hst7 : ProfHasSt P7 p := by
      by_contra h; exact hE7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inl ⟨hest7, h⟩))⟩)
    have hpeq := hAct7 p ⟨Or.inl (Or.inl hst7), hnc8_7⟩
    subst hpeq; exact hntr ⟨k, hk, le_trans hk7 (getS_le_of_leS hle8 S.pC _)⟩
  have hnoC36_8 : ¬ ∃ p, ProfC36 P8 p := fun h =>
    hS8 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hpC7_8⟩, h⟩))))
  have hnoIs3_8 : ¬ ∃ p, ProfIs3 P8 p := fun ⟨p, hp⟩ => by
    have hbad : ∀ c, ¬ ProfINC3 P8 c p ∧ ¬ ProfDEC3 P8 c p := fun c => by
      obtain ⟨he1, he2, he3, he4⟩ := localECnt_of_not_eErr hE7 c p
      obtain ⟨hs1, hs2, hs3⟩ := localSCnt_of_not_sErr hS7 c p
      have hb1e := getE_eq_of_leS hle8 p (shB1 c)
      have hb2e := getE_eq_of_leS hle8 p (shB2 c)
      refine ⟨fun ⟨_, hb1, _, hb2⟩ => ?_, fun ⟨_, hb1, _, hb2⟩ => ?_⟩
      · have h7b1 : P7.getE p (shB1 c) = 1 := hb1e.symm.trans hb1
        have h7b2 : P7.getE p (shB2 c) = 0 := hb2e.symm.trans hb2
        have h7a1_ge := he1 (by rw [h7b1]; decide)
        have h7a1_lt : ¬ 2 ≤ (P7.getS p (shA1 M c)).val := fun h => by
          have := hs1 h; rw [h7b2] at this; exact absurd this (by decide)
        have h7a2_lt : ¬ 2 ≤ (P7.getS p (shA2 M c)).val := fun h => by
          have := hs3 h; rw [h7b1] at this; exact absurd this (by decide)
        have h01 : (P7.getS p (shA2 M c)).val = 0 ∨ (P7.getS p (shA2 M c)).val = 1 := by omega
        apply hNoMid7; refine ⟨p, ?_⟩
        rcases h01 with h0 | h1
        · cases c
          · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨Fin.ext (by omega), h7b1, Fin.ext h0, h7b2⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by omega), h7b1, Fin.ext h0, h7b2⟩)))
        · cases c
          · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨Fin.ext (by omega), h7b1, Fin.ext h1, h7b2⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨Fin.ext (by omega), h7b1, Fin.ext h1, h7b2⟩)))
      · have h7b1 : P7.getE p (shB1 c) = 2 := hb1e.symm.trans hb1
        have h7b2 : P7.getE p (shB2 c) = 1 := hb2e.symm.trans hb2
        have h7a1_ge := he2 (by rw [h7b1]; decide)
        have h7a2_ge := he3 (by rw [h7b2]; decide)
        have hlt1 := (P7.getS p (shA1 M c)).isLt
        have hlt2 := (P7.getS p (shA2 M c)).isLt
        have h12 : (P7.getS p (shA2 M c)).val = 1 ∨ (P7.getS p (shA2 M c)).val = 2 := by omega
        apply hNoMid7; refine ⟨p, ?_⟩
        rcases h12 with h1 | h2
        · cases c
          · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨Fin.ext (by omega), h7b1, Fin.ext h1, h7b2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by omega), h7b1, Fin.ext h1, h7b2⟩)))
        · cases c
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨Fin.ext (by omega), h7b1, Fin.ext h2, h7b2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext (by omega), h7b1, Fin.ext h2, h7b2⟩)))
    rcases hp with (h | h) | (h | h)
    · exact (hbad false).1 h
    · exact (hbad true).1 h
    · exact (hbad false).2 h
    · exact (hbad true).2 h
  have hET8 : ProfETurn P8 := by
    rcases hW8 with hE | hET | ⟨p, hp, _⟩
    · exact False.elim (hE8 hE)
    · exact hET
    · exact False.elim (hnoC2_8 ⟨p, hp⟩)
  obtain ⟨pC', hpC'1⟩ : ∃ pC', ProfC1 P8 pC' := by
    rcases hET8 with h1 | ⟨_, h2⟩ | ⟨p, h3, _⟩ | ⟨⟨p, h3, _⟩, _⟩ | ⟨⟨p, h5⟩, _⟩ | ⟨_, h3⟩
    · exact h1
    · exact False.elim (hnoC2_8 h2)
    · exact False.elim (hnoC36_8 ⟨p, h3.1, fun hsf => by
        have hsa : 1 ≤ (P8.getS p (shSAck M)).val := by
          by_contra h'
          exact hS8 (Or.inl ⟨p,
            Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS8 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩)
    · exact False.elim (hnoC36_8 ⟨p, h3.1, fun hsf => by
        have hsa : 1 ≤ (P8.getS p (shSAck M)).val := by
          by_contra h'
          exact hS8 (Or.inl ⟨p,
            Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS8 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩)
    · exact False.elim (hnoC36_8 ⟨p, by
        by_contra h'
        exact hS8 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1, Or.inl h'⟩)))))⟩),
        fun hsf => by
          have hea : 1 ≤ (P8.getE p shEAck).val := by
            by_contra h'
            exact hS8 (Or.inl ⟨p,
              Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr h'⟩)))))⟩)
          exact h5.2 hea⟩)
    · exact False.elim (hnoIs3_8 h3)
  have hpC'_c12 : ProfC12 P8 pC' := ⟨hpC'1.1, (profC1_getE_ctrl_zero hS8 hE8 hpC'1).1⟩
  have hpC'_ne : pC' ≠ S.pC := fun heq => by
    subst heq; exact hpC'_c12.2 ⟨k, hk, le_trans hk7 (getS_le_of_leS hle8 S.pC _)⟩
  have hNoMid8 : ¬ ∃ p, ProfMidAny P8 p := fun h =>
    hS8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨S.pC, hpC7_8⟩, ⟨pC', hpC'_c12⟩⟩, h⟩)))))
  have hSt_dst : 1 ≤ (P8.getS pC' M.trans[k].dst).val := by
    by_contra hno
    exact hS8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk,
      ⟨S.pC, hpC7_8, le_trans hk7 (getS_le_of_leS hle8 S.pC _)⟩, ⟨pC', hpC'_c12, hno⟩⟩))))))
  have hONE8 : ∀ c p, ProfONE P8 c p ↔ ProfONE P7 c p := fun c p =>
    ⟨profONE_back_of_leS hE7 hle8, fun h => profONE_fwd_of_leS hS8 hle8 h (fun hd =>
      hNoMid8 ⟨p, by
        cases c <;> [exact Or.inr (Or.inl (Or.inl hd)); exact Or.inr (Or.inr (Or.inl hd))]⟩)⟩
  -- Env plays `e_st` on `pC'` then `e_fin` on `S.pC`!
  let eSt : Fin 8 := ⟨shESt, by decide⟩
  let eFin : Fin 8 := ⟨shEFin, by decide⟩
  let h9 := h8 ++ [.inr (eSt, .inr pC')]
  let h10 := h9 ++ [.inr (eFin, .inr S.pC)]
  have hP9 : sharedProfile (.fin h9) = P8.addE pC' eSt := sharedProfile_append_inr h8 eSt pC'
  have hP10 : sharedProfile (.fin h10) = (P8.addE pC' eSt).addE S.pC eFin := by
    rw [sharedProfile_append_inr, hP9]
  have hpc10 : PrefixCompatible σ h10 :=
    prefixCompatible_append_inr (prefixCompatible_append_inr hpc8 (eSt, .inr pC')) (eFin, .inr S.pC)
  set P9 := P8.addE pC' eSt
  set P10 := P9.addE S.pC eFin
  have hS9 : ¬ ProfSError P9 := not_profSError_of_leE hS8 (P8.leE_addE pC' eSt)
  have hS10 : ¬ ProfSError P10 := not_profSError_of_leE hS9 (P9.leE_addE S.pC eFin)
  have hAct8 : ∀ p, ProfActiveCtrl P8 p → p = S.pC ∨ p = pC' := fun p ⟨hsc, hnc8⟩ => by
    by_cases hsf : 1 ≤ (P8.getS p (shSFin M)).val
    · left
      have huniq7 : ∀ p1 p2, ProfC7 P8 p1 → ProfC7 P8 p2 → p1 = p2 := by
        by_contra h; exact hS8 (Or.inr (Or.inr (Or.inl h)))
      exact huniq7 p S.pC ⟨hsf, hnc8⟩ hpC7_8
    · right
      have huniqN : ∀ p1 p2, ProfActiveNonC7 P8 p1 → ProfActiveNonC7 P8 p2 → p1 = p2 := by
        by_contra h; exact hS8 (Or.inr (Or.inl h))
      exact huniqN p pC' ⟨hsc, hsf⟩
        ⟨Or.inl (Or.inl hpC'1.1), (profC1_getE_ctrl_zero hS8 hE8 hpC'1).2.2.2.2.1⟩
  have hNoMid9 : ¬ ∃ p, ProfMidAny P9 p := fun ⟨p, hp⟩ =>
    hNoMid8 ⟨p, profMidAny_back_of_leE hS8 (P8.leE_addE pC' eSt) hp⟩
  have hNoMid10 : ¬ ∃ p, ProfMidAny P10 p := fun ⟨p, hp⟩ =>
    hNoMid9 ⟨p, profMidAny_back_of_leE hS9 (P9.leE_addE S.pC eFin) hp⟩
  have hC2_10 : ProfC2 P10 pC' := by
    refine ⟨⟨hpC'1.1, ?_⟩, hpC'_c12.2⟩
    rw [P9.getE_addE, ite_eq_right (fun h => hpC'_ne h.1), P8.getE_addE, ite_eq_left ⟨rfl, rfl⟩]
    dsimp only; omega
  have hnoC36_9 : ∀ p, ¬ ProfC3 P9 p ∧ ¬ ProfC4 P9 p ∧ ¬ ProfC5 P9 p ∧ ¬ ProfC6 P9 p := by
    intro p
    have htr_sf : ProfHasTr P8 p → 1 ≤ (P8.getS p (shSFin M)).val := fun htr => by
      by_contra hnsf; exact hnoC36_8 ⟨p, htr, hnsf⟩
    have h9E : ∀ x, x ≠ shESt → P9.getE p x = P8.getE p x := fun x hx => by
      rw [P8.getE_addE, ite_eq_right (fun h => hx h.2)]
    refine ⟨fun ⟨htr, hnetr⟩ => ?_, fun ⟨hetr, hnsa⟩ => ?_,
      fun ⟨hsa, hnea⟩ => ?_, fun ⟨hea, hnsf⟩ => ?_⟩
    · have hsf := htr_sf htr
      have hsa : 1 ≤ (P8.getS p (shSAck M)).val := by
        by_contra h'
        exact hS8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
      exact hS8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hsa, Or.inr (by rwa [h9E shETr (by decide)] at hnetr)⟩)))))⟩)
    · have hetr8 : 1 ≤ (P8.getE p shETr).val := by rwa [h9E shETr (by decide)] at hetr
      have htr : ProfHasTr P8 p := by
        by_contra h'; exact hE8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr8, h'⟩)))⟩)
      have hsf := htr_sf htr
      exact hS8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl hnsa⟩)))))⟩)
    · have htr : ProfHasTr P8 p := by
        by_contra h'
        exact hS8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inl h'⟩)))))⟩)
      have hsf := htr_sf htr
      exact hS8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hsf, Or.inr (by rwa [h9E shEAck (by decide)] at hnea)⟩)))))⟩)
    · have hea8 : 1 ≤ (P8.getE p shEAck).val := by rwa [h9E shEAck (by decide)] at hea
      have hsa : 1 ≤ (P8.getS p (shSAck M)).val := by
        by_contra h'; exact hE8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea8, h'⟩))))⟩)
      have htr : ProfHasTr P8 p := by
        by_contra h'
        exact hS8 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inl h'⟩)))))⟩)
      exact hnsf (htr_sf htr)
  have hE9 : ¬ ProfEError P9 := by
    have hnoL9 := addE_ctrl_not_localEErr hE8 (p := pC') (b := eSt) (by decide)
      (Or.inl (Or.inl hpC'1.1)) ⟨fun _ => hpC'1.1, (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h)⟩
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp, _⟩, _⟩ | ⟨⟨p, hp | hp⟩, _⟩ | ⟨⟨p, hp⟩, _⟩ |
        ⟨⟨p, hp | hp, _⟩, _⟩)
    · exact hnoL9 h1
    · exact hnoAct ⟨pC', Or.inl (Or.inl hpC'1.1), by
        rw [P8.getE_addE, ite_eq_right (fun h => by cases h.2)]
        exact (profC1_getE_ctrl_zero hS8 hE8 hpC'1).2.2.2.2.2⟩
    · exact (hnoC36_9 p).2.1 hp
    · exact (hnoC36_9 p).1 hp
    · exact (hnoC36_9 p).2.1 hp
    · exact (hnoC36_9 p).2.2.2 hp
    · exact (hnoC36_9 p).2.2.1 hp
    · exact (hnoC36_9 p).2.2.2 hp
  have hE10 : ¬ ProfEError P10 := by
    have hnoL10 := addE_ctrl_not_localEErr hE9 (p := S.pC) (b := eFin) (by decide)
      (Or.inr (Or.inr hpC7_8.1)) ⟨(fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), fun _ => hpC7_8.1⟩
    have h10E : ∀ p x, x ≠ shEFin → P10.getE p x = P9.getE p x := fun p x hx => by
      rw [P9.getE_addE, ite_eq_right (fun h => hx h.2)]
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp, _⟩, _⟩ | ⟨⟨p, hp | hp⟩, _⟩ | ⟨⟨p, hp⟩, _⟩ |
        ⟨⟨p, hp | hp, _⟩, _⟩)
    · exact hnoL10 h1
    · exact hnoAct ⟨pC', Or.inl (Or.inl hpC'1.1), by
        rw [P9.getE_addE, ite_eq_right (fun h => hpC'_ne h.1),
          P8.getE_addE, ite_eq_right (fun h => by cases h.2)]
        exact (profC1_getE_ctrl_zero hS8 hE8 hpC'1).2.2.2.2.2⟩
    · exact (hnoC36_9 p).2.1 ⟨by simpa only [h10E p shETr (by decide)] using hp.1, hp.2⟩
    · exact (hnoC36_9 p).1 ⟨hp.1, by simpa only [h10E p shETr (by decide)] using hp.2⟩
    · exact (hnoC36_9 p).2.1 ⟨by simpa only [h10E p shETr (by decide)] using hp.1, hp.2⟩
    · exact (hnoC36_9 p).2.2.2 ⟨by simpa only [h10E p shEAck (by decide)] using hp.1, hp.2⟩
    · exact (hnoC36_9 p).2.2.1 ⟨hp.1, by simpa only [h10E p shEAck (by decide)] using hp.2⟩
    · exact (hnoC36_9 p).2.2.2 ⟨by simpa only [h10E p shEAck (by decide)] using hp.1, hp.2⟩
  have hAct10 : ∀ p, ProfActiveCtrl P10 p → p = pC' := fun p ⟨hsc, hnc8⟩ => by
    have hnc8_8 : ¬ ProfC8 P8 p := fun h => hnc8 (le_trans h (le_trans
      (P8.getE_le_of_leE (P8.leE_addE pC' eSt) p shEFin)
      (P9.getE_le_of_leE (P9.leE_addE S.pC eFin) p shEFin)))
    rcases hAct8 p ⟨hsc, hnc8_8⟩ with rfl | rfl
    · exfalso; apply hnc8
      rw [P9.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    · rfl
  have hC8_set : Finset.univ.filter (ProfC8 P10) =
      insert S.pC (Finset.univ.filter (ProfC8 P0)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hp : p = S.pC
    · subst hp; simp only [true_or, iff_true]
      rw [profC8_iff, P9.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    · simp only [hp, false_or]
      rw [← hC8_7 p]
      have : P10.getE p shEFin = P8.getE p shEFin := by
        rw [P9.getE_addE, ite_eq_right (fun h => hp h.1),
          P8.getE_addE, ite_eq_right (fun h => by cases h.2)]
      simp only [profC8_iff, this, getE_eq_of_leS hle8]; rfl
  have hCard8_10 : (Finset.univ.filter (ProfC8 P10)).card = r + 1 := by
    rw [hC8_set, Finset.card_insert_of_notMem (by simp [hnotC8_0]), S.hCard8]
  have hONE10 : ∀ c, Finset.univ.filter (ProfONE P10 c) = Finset.univ.filter (ProfONE P7 c) := by
    intro c; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h10_8 : P10.getE p (shB1 c) = P8.getE p (shB1 c) ∧
        P10.getE p (shB2 c) = P8.getE p (shB2 c) := by
      constructor
      · rw [P9.getE_addE,
          ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, eFin, shEFin_eq] at h <;> omega),
          P8.getE_addE,
          ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, eSt, shESt_eq] at h <;> omega)]
      · rw [P9.getE_addE,
          ite_eq_right (fun h => by cases c <;> dsimp [shB2_eq, eFin, shEFin_eq] at h <;> omega),
          P8.getE_addE,
          ite_eq_right (fun h => by cases c <;> dsimp [shB2_eq, eSt, shESt_eq] at h <;> omega)]
    rw [← hONE8 c p]
    simp only [profCntState_iff, h10_8.1, h10_8.2]
    rfl
  refine ⟨⟨h10, M.trans[k].dst, pC', hpc10, by rwa [hP10], by rwa [hP10], hdst_lt, hdst_ne_halt,
    by rwa [hP10], by rwa [hP10], by rwa [hP10], by rwa [hP10], by rwa [hP10], ?_⟩⟩
  rw [hP10, hONE10 false, hONE10 true]; exact hReach7

/-- Advance `SimState` across a zero-test transition `.zero c`. -/
theorem shared_sim_step_zero {M : MinskyMachine} (hNoHalt : ¬ M.Halts) {nSE : ℕ}
    {σ : Strategy (shAS M) 8 0 0 nSE} (hwin : IsWinning σ (phiShared M))
    {r : ℕ} (S : SimState M nSE σ r)
    (hnotC8_0 : ¬ ProfC8 (sharedProfile (.fin S.hist)) S.pC)
    (hnoE_ne : ∀ p, p ≠ S.pC → ¬ ProfC8 (sharedProfile (.fin S.hist)) p →
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE p shESt).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE p shETr).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE p shEAck).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE p shEFin).val)
    (hC2_E0 : ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE S.pC shETr).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE S.pC shEAck).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getE S.pC shEFin).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getS S.pC (shSAck M)).val ∧
      ¬ 1 ≤ ((sharedProfile (.fin S.hist)).getS S.pC (shSFin M)).val)
    (h1 : List (Event (shAS M) 8 0 0 nSE))
    (hpc1 : PrefixCompatible σ h1)
    (hle1 : (sharedProfile (.fin S.hist)).LeS (sharedProfile (.fin h1)))
    (hS1 : ¬ ProfSError (sharedProfile (.fin h1)))
    (hE1 : ¬ ProfEError (sharedProfile (.fin h1)))
    (hAct1_eq : ∀ p, ProfActiveNonC7 (sharedProfile (.fin h1)) p → p = S.pC)
    {k : ℕ} (hk : k < M.trans.length)
    (hk1 : 1 ≤ ((sharedProfile (.fin h1)).getS S.pC (M.numStates + k)).val)
    (htr_src : M.trans[k].src = S.q)
    (hdst_lt : M.trans[k].dst < M.numStates)
    (htr_uniq : ∀ k' < M.trans.length,
      1 ≤ ((sharedProfile (.fin h1)).getS S.pC (M.numStates + k')).val → k' = k)
    {c : Bool} (hop : M.trans[k].op = .zero c) :
    Nonempty (SimState M nSE σ (r + 1)) := by
  set P0 := sharedProfile (.fin S.hist)
  set P1 := sharedProfile (.fin h1)
  have htrZ1 : ProfHasTrOp P1 (.zero c) S.pC := ⟨k, hk, hop, hk1⟩
  have hC37_1 : ProfC37 P1 S.pC := ⟨⟨k, hk, hk1⟩, by rw [getE_eq_of_leS hle1]; exact hnotC8_0⟩
  have hNoMid1 : ¬ ∃ p, ProfMidAny P1 p := fun hm => by
    cases c
    · exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inl ⟨⟨S.pC, hC37_1, htrZ1⟩, Or.inl hm⟩)))))))))))
    · exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, htrZ1⟩, Or.inl hm⟩))))))))))))
  have hNoONE1 : ¬ ∃ p, ProfONE P1 c p := fun ho => by
    cases c
    · exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inl ⟨⟨S.pC, hC37_1, htrZ1⟩, Or.inr ho⟩)))))))))))
    · exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, htrZ1⟩, Or.inr ho⟩))))))))))))
  have hONE1 : ∀ c' p, ProfONE P1 c' p ↔ ProfONE P0 c' p := fun c' p =>
    ⟨profONE_back_of_leS S.hE hle1, fun h => profONE_fwd_of_leS hS1 hle1 h (fun hd =>
      hNoMid1 ⟨p, by
        cases c' <;> [exact Or.inr (Or.inl (Or.inl hd)); exact Or.inr (Or.inr (Or.inl hd))]⟩)⟩
  have hcntZero : (Finset.univ.filter (ProfONE P0 c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; exact hNoONE1 ⟨p, (hONE1 c p).mpr hp⟩
  -- Env plays `e_tr` on `S.pC` → `C4(k)`!
  let eTr : Fin 8 := ⟨shETr, by decide⟩
  let h2 := h1 ++ [.inr (eTr, .inr S.pC)]
  have hP2 : sharedProfile (.fin h2) = P1.addE S.pC eTr := sharedProfile_append_inr h1 eTr S.pC
  set P2 := P1.addE S.pC eTr
  have hpc2 : PrefixCompatible σ h2 := prefixCompatible_append_inr hpc1 (eTr, .inr S.pC)
  have hS2 : ¬ ProfSError P2 := not_profSError_of_leE hS1 (P1.leE_addE S.pC eTr)
  have hNoMid2 : ¬ ∃ p, ProfMidAny P2 p := fun ⟨p, hp⟩ =>
    hNoMid1 ⟨p, profMidAny_back_of_leE hS1 (P1.leE_addE S.pC eTr) hp⟩
  have hE2 : ¬ ProfEError P2 := by
    have hnoL2 := addE_ctrl_not_localEErr hE1 (p := S.pC) (b := eTr) (by decide)
      (Or.inl (Or.inr ⟨k, hk, hk1⟩)) ⟨(fun h => by cases h), fun _ => ⟨k, hk, hk1⟩,
        (fun h => by cases h), (fun h => by cases h)⟩
    have hnoID : ¬ ProfHasTrIncDec P2 S.pC := by
      rintro ((⟨k', hk', hop', hk'1⟩ | ⟨k', hk', hop', hk'1⟩) |
          (⟨k', hk', hop', hk'1⟩ | ⟨k', hk', hop', hk'1⟩)) <;>
        (have := htr_uniq k' hk' hk'1; subst this; rw [hop] at hop'; cases hop')
    have hC4_only : ∀ p, ProfC4 P2 p ∨ ProfC5 P2 p ∨ ProfC6 P2 p → p = S.pC := fun p hp => by
      have hact : ProfActiveNonC7 P1 p := by
        rcases hp with ⟨hetr, hnsa⟩ | ⟨hsa, hnea⟩ | ⟨hea, hnsf⟩
        · by_cases hpe : p = S.pC
          · subst hpe
            exact ⟨Or.inl (Or.inr ⟨k, hk, hk1⟩), fun hsf =>
              hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hsf, Or.inr (by rw [getE_eq_of_leS hle1]; exact hC2_E0.2.1)⟩)))))⟩)⟩
          · exfalso
            rw [P1.getE_addE, ite_eq_right (fun h => hpe h.1), getE_eq_of_leS hle1] at hetr
            by_cases hc8 : ProfC8 P0 p
            · have hsf : 1 ≤ (P0.getS p (shSFin M)).val := by
                by_contra h'
                exact S.hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hc8, h'⟩))))⟩)
              have hsa : 1 ≤ (P0.getS p (shSAck M)).val := by
                by_contra h'
                exact S.hS (Or.inl ⟨p,
                  Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
              exact hnsa (le_trans hsa (getS_le_of_leS hle1 p _))
            · exact (hnoE_ne p hpe hc8).2.1 hetr
        · exact ⟨Or.inr (Or.inl hsa), fun hsf =>
            hS2 (Or.inl ⟨p,
              Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr hnea⟩)))))⟩)⟩
        · exact ⟨Or.inr (Or.inl (by
            by_contra hna
            exact hnoL2 ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea, hna⟩))))⟩)), hnsf⟩
      exact hAct1_eq p hact
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp4, hid⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩ | ⟨_, ⟨q, hq⟩⟩ |
        ⟨⟨p, hp56, hid⟩, _⟩)
    · exact hnoL2 h1
    · exact hnoAct ⟨S.pC, Or.inl (Or.inr ⟨k, hk, hk1⟩), by
        rw [P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1]
        exact hnotC8_0⟩
    · have hpeq := hC4_only p (Or.inl hp4); subst hpeq; exact hnoID hid
    · exact hNoMid2 ⟨q, by
        rcases hq with (h | h) | (h | h)
        · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact hNoMid2 ⟨q, by
        rcases hq with ((h | h) | (h | h)) | ((h | h) | (h | h))
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · have hpeq := hC4_only p (by
        rcases hp56 with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)])
      subst hpeq; exact hnoID hid
  -- Pure System step from `C4(k)` forces `S.pC` to `C5(k)`!
  obtain ⟨h3, hpc3, hle3, _, hS3, hW3⟩ := pureSys_step hwin hpc2
  rw [hP2] at hle3
  set P3 := sharedProfile (.fin h3)
  have hnoC6_2 : ¬ ∃ p, ProfC6 P2 p := fun ⟨p, hea, hnsf⟩ => by
    rw [P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1] at hea
    by_cases hp : p = S.pC
    · subst hp; exact hC2_E0.2.1 hea
    · by_cases hc8 : ProfC8 P0 p
      · have hsf : 1 ≤ (P0.getS p (shSFin M)).val := by
          by_contra h'
          exact S.hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hc8, h'⟩))))⟩)
        exact hnsf (le_trans hsf (getS_le_of_leS hle1 p _))
      · exact (hnoE_ne p hp hc8).2.2.1 hea
  have hE3 : ¬ ProfEError P3 := not_profEError_of_leS hE2 hS3 hle3
    (fun ⟨q, hq⟩ => False.elim (hNoMid2 ⟨q, by
      rcases hq with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
    (fun h => False.elim (hnoC6_2 h))
  have hnoC7_3 : ¬ ∃ p, ProfC7 P3 p := fun ⟨p, hsf, hnef⟩ => by
    have hea3 : 1 ≤ (P3.getE p shEAck).val := by
      by_contra h'
      exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr h'⟩)))))⟩)
    rw [getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
      getE_eq_of_leS hle1] at hea3
    rw [getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
      getE_eq_of_leS hle1] at hnef
    by_cases hp : p = S.pC
    · subst hp; exact hC2_E0.2.1 hea3
    · exact (hnoE_ne p hp hnef).2.2.1 hea3
  have hAct3_eq : ∀ p, ProfActiveNonC7 P3 p → p = S.pC := fun p hp => by
    have huniq : ∀ p1 p2, ProfActiveNonC7 P3 p1 → ProfActiveNonC7 P3 p2 → p1 = p2 := by
      by_contra h; exact hS3 (Or.inr (Or.inl h))
    have hnsf : ¬ 1 ≤ (P3.getS S.pC (shSFin M)).val := fun hsf => hnoC7_3 ⟨S.pC, hsf, by
      rw [getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
        getE_eq_of_leS hle1]; exact hnotC8_0⟩
    exact huniq p S.pC hp ⟨Or.inl (Or.inr ⟨k, hk, le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩), hnsf⟩
  have hC5_3 : ProfC5 P3 S.pC := by
    have hnotH3 : ¬ ProfHalted P3 := fun ⟨p, hC2, _⟩ => by
      have hpeq := hAct3_eq p ⟨Or.inl (Or.inl hC2.1.1), fun hsf =>
        hnoC7_3 ⟨p, hsf, not_c8_of_c2 hS3 hE3 hC2⟩⟩
      subst hpeq; exact hC2.2 ⟨k, hk, le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩
    have hET3 : ProfETurn P3 := by
      rcases hW3 with hE | hET | hH
      · exact False.elim (hE3 hE)
      · exact hET
      · exact False.elim (hnotH3 hH)
    have hetr3 : 1 ≤ (P3.getE S.pC shETr).val := by
      rw [getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    rcases hET3 with ⟨p, h1⟩ | ⟨h7, _⟩ | ⟨p, h3, _⟩ | ⟨⟨p, h3, _⟩, _⟩ | ⟨⟨p, h5⟩, _⟩ | ⟨h7, _⟩
    · have := hAct3_eq p ⟨Or.inl (Or.inl h1.1), (profC1_getE_ctrl_zero hS3 hE3 h1).2.2.2.2.1⟩
      subst this; exact False.elim (h1.2 (by
        rw [getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle1]; exact S.hC2.1.2))
    · exact False.elim (hnoC7_3 h7)
    · have := hAct3_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_3 ⟨p, hsf, fun hef => by
        have hsa : 1 ≤ (P3.getS p (shSAck M)).val := by
          by_contra h'
          exact hS3 (Or.inl ⟨p,
            Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS3 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact False.elim (h3.2 hetr3)
    · have := hAct3_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_3 ⟨p, hsf, fun hef => by
        have hsa : 1 ≤ (P3.getS p (shSAck M)).val := by
          by_contra h'
          exact hS3 (Or.inl ⟨p,
            Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS3 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact False.elim (h3.2 hetr3)
    · have := hAct3_eq p ⟨Or.inr (Or.inl h5.1), fun hsf =>
        hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr h5.2⟩)))))⟩)⟩
      subst this; exact h5
    · exact False.elim (hnoC7_3 h7)
  -- Env plays `e_ack` on `S.pC` → `C6(k)`!
  let eAck : Fin 8 := ⟨shEAck, by decide⟩
  let h4 := h3 ++ [.inr (eAck, .inr S.pC)]
  have hP4 : sharedProfile (.fin h4) = P3.addE S.pC eAck := sharedProfile_append_inr h3 eAck S.pC
  set P4 := P3.addE S.pC eAck
  have hpc4 : PrefixCompatible σ h4 := prefixCompatible_append_inr hpc3 (eAck, .inr S.pC)
  have hS4 : ¬ ProfSError P4 := not_profSError_of_leE hS3 (P3.leE_addE S.pC eAck)
  have htrZ4 : ProfHasTrOp P4 (.zero c) S.pC :=
    ⟨k, hk, hop, le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩
  have hC37_4 : ProfC37 P4 S.pC := ⟨⟨k, hk, le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩, by
    rw [P3.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle3,
      P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1]; exact hnotC8_0⟩
  have hNoMid4 : ¬ ∃ p, ProfMidAny P4 p := fun hm => by
    cases c
    · exact hS4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inl ⟨⟨S.pC, hC37_4, htrZ4⟩, Or.inl hm⟩)))))))))))
    · exact hS4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inr (Or.inl ⟨⟨S.pC, hC37_4, htrZ4⟩, Or.inl hm⟩))))))))))))
  have hE4 : ¬ ProfEError P4 := by
    have hnoL4 := addE_ctrl_not_localEErr hE3 (p := S.pC) (b := eAck) (by decide)
      (Or.inr (Or.inl hC5_3.1)) ⟨(fun h => by cases h), (fun h => by cases h),
        fun _ => hC5_3.1, (fun h => by cases h)⟩
    have hnoID4 : ∀ p, ProfC4 P4 p ∨ ProfC5 P4 p ∨ ProfC6 P4 p → ¬ ProfHasTrIncDec P4 p := by
      intro p hp
      have hpeq : p = S.pC := by
        apply hAct3_eq p
        rcases hp with ⟨hetr, hnsa⟩ | ⟨hsa, hnea⟩ | ⟨hea, hnsf⟩
        · exact False.elim (by
            have hpe : p = S.pC := hAct3_eq p ⟨Or.inl (Or.inr (by
              by_contra h'; exact hnoL4 ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr, h'⟩)))⟩)),
              fun hsf => hS4 (Or.inl ⟨p,
                Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl hnsa⟩)))))⟩)⟩
            subst hpe; exact hnsa hC5_3.1)
        · exact ⟨Or.inr (Or.inl hsa), fun hsf =>
            hS4 (Or.inl ⟨p,
              Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr hnea⟩)))))⟩)⟩
        · exact ⟨Or.inr (Or.inl (by
            by_contra h'
            exact hnoL4 ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea, h'⟩))))⟩)), hnsf⟩
      subst hpeq
      rintro ((⟨k', hk', hop', hk'1⟩ | ⟨k', hk', hop', hk'1⟩) |
          (⟨k', hk', hop', hk'1⟩ | ⟨k', hk', hop', hk'1⟩)) <;>
        (have hkeq : k' = k := by
          by_contra hne
          exact hS4 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inl ⟨k', hk', k, hk, hne, hk'1,
            le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩)))⟩)
         subst hkeq; rw [hop] at hop'; cases hop')
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp, hid⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩ | ⟨_, ⟨q, hq⟩⟩ |
        ⟨⟨p, hp | hp, hid⟩, _⟩)
    · exact hnoL4 h1
    · exact hnoAct ⟨S.pC, Or.inr (Or.inl hC5_3.1), hC37_4.2⟩
    · exact hnoID4 p (Or.inl hp) hid
    · exact hNoMid4 ⟨q, by
        rcases hq with (h | h) | (h | h)
        · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact hNoMid4 ⟨q, by
        rcases hq with ((h | h) | (h | h)) | ((h | h) | (h | h))
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact hnoID4 p (Or.inr (Or.inl hp)) hid
    · exact hnoID4 p (Or.inr (Or.inr hp)) hid
  -- Pure System step from `C6(k)` reaches `C7(k)` + `C1(dst)` directly!
  -- Wait: reuse `finish_handover`? No, from `C6`, `pureSys_step` goes to `C7` AND `C1` at once!
  -- Check: does `C6` directly satisfy `finish_handover` after 1 `pureSys_step`?
  -- Actually in `C6`, `pureSys_step` produces `P5` where `S.pC` is `C7`, `pC'` is `C1(dst)`,
  -- so we only need `P5` directly (just 30 lines, or even simpler: Env plays `e_st` & `e_fin`)!
  obtain ⟨h5, hpc5, hle5, _, hS5, hW5⟩ := pureSys_step hwin hpc4
  rw [hP4] at hle5
  set P5 := sharedProfile (.fin h5)
  have hE5 : ¬ ProfEError P5 := not_profEError_of_leS hE4 hS5 hle5
    (fun ⟨q, hq⟩ => False.elim (hNoMid4 ⟨q, by
      rcases hq with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
    (fun _ => Or.inr fun p ⟨hea, hnsf⟩ => by
      have hpeq : p = S.pC := hAct3_eq p ⟨Or.inr (Or.inl (by
        by_contra h'
        exact hE4 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea, h'⟩))))⟩))), hnsf⟩
      subst hpeq
      cases c <;> [exact Or.inl htrZ4; exact Or.inr htrZ4])
  have hk5 : 1 ≤ (P5.getS S.pC (M.numStates + k)).val :=
    le_trans (le_trans hk1 (getS_le_of_leS hle3 S.pC _)) (getS_le_of_leS hle5 S.pC _)
  have hC37_5 : ProfC37 P5 S.pC := ⟨⟨k, hk, hk5⟩, by rw [getE_eq_of_leS hle5]; exact hC37_4.2⟩
  have hNoMid5 : ¬ ∃ p, ProfMidAny P5 p := fun hm => by
    cases c
    · exact hS5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inl ⟨⟨S.pC, hC37_5, ⟨k, hk, hop, hk5⟩⟩, Or.inl hm⟩)))))))))))
    · exact hS5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Or.inr (Or.inl ⟨⟨S.pC, hC37_5, ⟨k, hk, hop, hk5⟩⟩, Or.inl hm⟩))))))))))))
  have hONE5 : ∀ c' p, ProfONE P5 c' p ↔ ProfONE P0 c' p := fun c' p => by
    have h30 : ProfONE P3 c' p ↔ ProfONE P0 c' p := by
      rw [← hONE1 c' p]
      have h21 : ProfONE P2 c' p ↔ ProfONE P1 c' p := by
        simp only [profCntState_iff]
        have hb1 : P2.getE p (shB1 c') = P1.getE p (shB1 c') := by
          rw [P1.getE_addE,
            ite_eq_right (fun h => by cases c' <;> dsimp [shB1_eq, eTr, shETr_eq] at h <;> omega)]
        have hb2 : P2.getE p (shB2 c') = P1.getE p (shB2 c') := by
          rw [P1.getE_addE,
            ite_eq_right (fun h => by cases c' <;> dsimp [shB2_eq, eTr, shETr_eq] at h <;> omega)]
        rw [hb1, hb2]; rfl
      rw [← h21]
      exact ⟨profONE_back_of_leS hE2 hle3, fun h => profONE_fwd_of_leS hS3 hle3 h (fun hd =>
        hNoMid4 ⟨p, by
          have h4d : ProfDEC1 P4 c' p := by
            refine ⟨hd.1, ?_, hd.2.2.1, ?_⟩
            · rw [P3.getE_addE,
                ite_eq_right (fun h => by
                  cases c' <;> dsimp [shB1_eq, eAck, shEAck_eq] at h <;> omega)]
              exact hd.2.1
            · rw [P3.getE_addE,
                ite_eq_right (fun h => by
                  cases c' <;> dsimp [shB2_eq, eAck, shEAck_eq] at h <;> omega)]
              exact hd.2.2.2
          cases c' <;> [exact Or.inr (Or.inl (Or.inl h4d)); exact Or.inr (Or.inr (Or.inl h4d))]⟩)⟩
    have h43 : ProfONE P4 c' p ↔ ProfONE P3 c' p := by
      simp only [profCntState_iff]
      have hb1 : P4.getE p (shB1 c') = P3.getE p (shB1 c') := by
        rw [P3.getE_addE,
          ite_eq_right (fun h => by cases c' <;> dsimp [shB1_eq, eAck, shEAck_eq] at h <;> omega)]
      have hb2 : P4.getE p (shB2 c') = P3.getE p (shB2 c') := by
        rw [P3.getE_addE,
          ite_eq_right (fun h => by cases c' <;> dsimp [shB2_eq, eAck, shEAck_eq] at h <;> omega)]
      rw [hb1, hb2]; rfl
    rw [← h30, ← h43]
    exact ⟨profONE_back_of_leS hE4 hle5, fun h => profONE_fwd_of_leS hS5 hle5 h (fun hd =>
      hNoMid5 ⟨p, by
        cases c' <;> [exact Or.inr (Or.inl (Or.inl hd)); exact Or.inr (Or.inr (Or.inl hd))]⟩)⟩
  have hReach5 : Relation.ReflTransGen (fun x y => ∃ t, MinskyStep M t x y) (M.initState, 0, 0)
      (M.trans[k].dst, (Finset.univ.filter (ProfONE P5 false)).card,
        (Finset.univ.filter (ProfONE P5 true)).card) := by
    have hf0 : Finset.univ.filter (ProfONE P5 false) = Finset.univ.filter (ProfONE P0 false) := by
      ext p; simp [hONE5]
    have hf1 : Finset.univ.filter (ProfONE P5 true) = Finset.univ.filter (ProfONE P0 true) := by
      ext p; simp [hONE5]
    rw [hf0, hf1]
    refine S.hReach.tail ⟨M.trans[k], (minskyStep_iff _ _ _ _).mpr
      ⟨List.getElem_mem hk, htr_src.symm, rfl, ?_⟩⟩
    rw [hop]; cases c
    · exact ⟨hcntZero, hcntZero, rfl⟩
    · exact ⟨hcntZero, rfl, hcntZero⟩
  have hnoC2_5 : ¬ ∃ p, ProfC2 P5 p := fun ⟨p, hC2⟩ => by
    have hest4 : 1 ≤ (P4.getE p shESt).val := by simpa only [getE_eq_of_leS hle5] using hC2.1.2
    have hnc8_5 : ¬ ProfC8 P5 p := not_c8_of_c2 hS5 hE5 hC2
    have hnc8_0 : ¬ ProfC8 P0 p := by
      rw [profC8_iff, getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => by cases h.2),
        getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
        getE_eq_of_leS hle1] at hnc8_5
      exact hnc8_5
    have hest0 : 1 ≤ (P0.getE p shESt).val := by
      rw [P3.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle3,
        P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1] at hest4
      exact hest4
    have hpeq : p = S.pC := by
      by_contra hne; exact (hnoE_ne p hne hnc8_0).1 hest0
    subst hpeq; exact hC2.2 ⟨k, hk, hk5⟩
  have hET5 : ProfETurn P5 := by
    rcases hW5 with hE | hET | ⟨p, hp, _⟩
    · exact False.elim (hE5 hE)
    · exact hET
    · exact False.elim (hnoC2_5 ⟨p, hp⟩)
  have hsf5 : 1 ≤ (P5.getS S.pC (shSFin M)).val := by
    have hea5 : 1 ≤ (P5.getE S.pC shEAck).val := by
      rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    by_contra hnsf
    have hAct5_eq : ∀ p, ProfActiveNonC7 P5 p → p = S.pC := fun p hp => by
      have huniq : ∀ p1 p2, ProfActiveNonC7 P5 p1 → ProfActiveNonC7 P5 p2 → p1 = p2 := by
        by_contra h; exact hS5 (Or.inr (Or.inl h))
      exact huniq p S.pC hp ⟨Or.inl (Or.inr ⟨k, hk, hk5⟩), hnsf⟩
    have hnoC7_5 : ¬ ∃ p, ProfC7 P5 p := fun ⟨p, hsf, hnef⟩ =>
      hS5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p, hsf, hnef⟩, ⟨S.pC, ⟨k, hk, hk5⟩, hnsf⟩⟩))))
    rcases hET5 with ⟨p, h1⟩ | ⟨h7, _⟩ | ⟨p, h3, _⟩ | ⟨⟨p, h3, _⟩, _⟩ | ⟨⟨p, h5⟩, _⟩ | ⟨h7, _⟩
    · have := hAct5_eq p ⟨Or.inl (Or.inl h1.1), (profC1_getE_ctrl_zero hS5 hE5 h1).2.2.2.2.1⟩
      subst this; exact h1.2 (by
        rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle1]; exact S.hC2.1.2)
    · exact hnoC7_5 h7
    · have := hAct5_eq p ⟨Or.inl (Or.inr h3.1), fun h => hnoC7_5 ⟨p, h, fun hef => by
        have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
          by_contra h'
          exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl h'⟩)))))⟩)
        exact hS5 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact h3.2 (by
        rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega)
    · have := hAct5_eq p ⟨Or.inl (Or.inr h3.1), fun h => hnoC7_5 ⟨p, h, fun hef => by
        have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
          by_contra h'
          exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl h'⟩)))))⟩)
        exact hS5 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact h3.2 (by
        rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega)
    · have := hAct5_eq p ⟨Or.inr (Or.inl h5.1), fun h =>
        hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inr h5.2⟩)))))⟩)⟩
      subst this; exact h5.2 hea5
    · exact hnoC7_5 h7
  have hpC7_5 : ProfC7 P5 S.pC := ⟨hsf5, hC37_5.2⟩
  have hnoC36_5 : ¬ ∃ p, ProfC36 P5 p := fun h =>
    hS5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hpC7_5⟩, h⟩))))
  obtain ⟨pC', hpC'1⟩ : ∃ pC', ProfC1 P5 pC' := by
    rcases hET5 with h1 | ⟨_, h2⟩ | ⟨p, h3, _⟩ | ⟨⟨p, h3, _⟩, _⟩ | ⟨⟨p, h5⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩
    · exact h1
    · exact False.elim (hnoC2_5 h2)
    · exact False.elim (hnoC36_5 ⟨p, h3.1, fun hsf => by
        have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
          by_contra h'
          exact hS5 (Or.inl ⟨p,
            Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS5 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩)
    · exact False.elim (hnoC36_5 ⟨p, h3.1, fun hsf => by
        have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
          by_contra h'
          exact hS5 (Or.inl ⟨p,
            Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS5 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩)
    · exact False.elim (hnoC36_5 ⟨p, by
        by_contra h'
        exact hS5 (Or.inl ⟨p,
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1, Or.inl h'⟩)))))⟩),
        fun hsf => by
          have hea : 1 ≤ (P5.getE p shEAck).val := by
            by_contra h'
            exact hS5 (Or.inl ⟨p,
              Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr h'⟩)))))⟩)
          exact h5.2 hea⟩)
    · exact False.elim (hNoMid5 ⟨q, by
        rcases hq with (h | h) | (h | h)
        · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩)
  -- Env plays `e_st` on `pC'` and `e_fin` on `S.pC`!
  have hpC'_c12 : ProfC12 P5 pC' := ⟨hpC'1.1, (profC1_getE_ctrl_zero hS5 hE5 hpC'1).1⟩
  have hpC'_ne : pC' ≠ S.pC := fun heq => by subst heq; exact hpC'_c12.2 ⟨k, hk, hk5⟩
  have hSt_dst : 1 ≤ (P5.getS pC' M.trans[k].dst).val := by
    by_contra hno
    exact hS5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk,
      ⟨S.pC, hpC7_5, hk5⟩, ⟨pC', hpC'_c12, hno⟩⟩))))))
  have hdst_ne_halt : M.trans[k].dst ≠ M.haltState := fun heq =>
    hNoHalt ((MinskyMachine.halts_iff M).mpr ⟨_, _, heq ▸ hReach5⟩)
  let eSt : Fin 8 := ⟨shESt, by decide⟩
  let eFin : Fin 8 := ⟨shEFin, by decide⟩
  let h6 := h5 ++ [.inr (eSt, .inr pC')]
  let h7 := h6 ++ [.inr (eFin, .inr S.pC)]
  have hP6 : sharedProfile (.fin h6) = P5.addE pC' eSt := sharedProfile_append_inr h5 eSt pC'
  have hP7 : sharedProfile (.fin h7) = (P5.addE pC' eSt).addE S.pC eFin := by
    rw [sharedProfile_append_inr, hP6]
  have hpc7 : PrefixCompatible σ h7 :=
    prefixCompatible_append_inr (prefixCompatible_append_inr hpc5 (eSt, .inr pC')) (eFin, .inr S.pC)
  set P6 := P5.addE pC' eSt
  set P7 := P6.addE S.pC eFin
  have hS6 : ¬ ProfSError P6 := not_profSError_of_leE hS5 (P5.leE_addE pC' eSt)
  have hS7 : ¬ ProfSError P7 := not_profSError_of_leE hS6 (P6.leE_addE S.pC eFin)
  have hNoMid6 : ¬ ∃ p, ProfMidAny P6 p := fun ⟨p, hp⟩ =>
    hNoMid5 ⟨p, profMidAny_back_of_leE hS5 (P5.leE_addE pC' eSt) hp⟩
  have hNoMid7 : ¬ ∃ p, ProfMidAny P7 p := fun ⟨p, hp⟩ =>
    hNoMid6 ⟨p, profMidAny_back_of_leE hS6 (P6.leE_addE S.pC eFin) hp⟩
  have hnoC36_6 : ∀ p, ¬ ProfC3 P6 p ∧ ¬ ProfC4 P6 p ∧ ¬ ProfC5 P6 p ∧ ¬ ProfC6 P6 p := by
    intro p
    have htr_sf : ProfHasTr P5 p → 1 ≤ (P5.getS p (shSFin M)).val := fun htr => by
      by_contra hnsf; exact hnoC36_5 ⟨p, htr, hnsf⟩
    have h6E : ∀ x, x ≠ shESt → P6.getE p x = P5.getE p x := fun x hx => by
      rw [P5.getE_addE, ite_eq_right (fun h => hx h.2)]
    refine ⟨fun ⟨htr, hnetr⟩ => ?_, fun ⟨hetr, hnsa⟩ => ?_,
      fun ⟨hsa, hnea⟩ => ?_, fun ⟨hea, hnsf⟩ => ?_⟩
    · have hsf := htr_sf htr
      have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
        by_contra h'
        exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
      exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hsa, Or.inr (by rwa [h6E shETr (by decide)] at hnetr)⟩)))))⟩)
    · have hetr5 : 1 ≤ (P5.getE p shETr).val := by rwa [h6E shETr (by decide)] at hetr
      have htr : ProfHasTr P5 p := by
        by_contra h'; exact hE5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr5, h'⟩)))⟩)
      exact hS5 (Or.inl ⟨p,
        Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨htr_sf htr, Or.inl hnsa⟩)))))⟩)
    · have htr : ProfHasTr P5 p := by
        by_contra h'
        exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inl h'⟩)))))⟩)
      exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨htr_sf htr, Or.inr (by rwa [h6E shEAck (by decide)] at hnea)⟩)))))⟩)
    · have hea5 : 1 ≤ (P5.getE p shEAck).val := by rwa [h6E shEAck (by decide)] at hea
      have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
        by_contra h'; exact hE5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea5, h'⟩))))⟩)
      have htr : ProfHasTr P5 p := by
        by_contra h'
        exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsa, Or.inl h'⟩)))))⟩)
      exact hnsf (htr_sf htr)
  have hE6 : ¬ ProfEError P6 := by
    have hnoL6 := addE_ctrl_not_localEErr hE5 (p := pC') (b := eSt) (by decide)
      (Or.inl (Or.inl hpC'1.1)) ⟨fun _ => hpC'1.1, (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h)⟩
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp, _⟩, _⟩ | ⟨⟨p, hp | hp⟩, _⟩ | ⟨⟨p, hp⟩, _⟩ |
        ⟨⟨p, hp | hp, _⟩, _⟩)
    · exact hnoL6 h1
    · exact hnoAct ⟨pC', Or.inl (Or.inl hpC'1.1), by
        rw [P5.getE_addE, ite_eq_right (fun h => by cases h.2)]
        exact (profC1_getE_ctrl_zero hS5 hE5 hpC'1).2.2.2.2.2⟩
    · exact (hnoC36_6 p).2.1 hp
    · exact (hnoC36_6 p).1 hp
    · exact (hnoC36_6 p).2.1 hp
    · exact (hnoC36_6 p).2.2.2 hp
    · exact (hnoC36_6 p).2.2.1 hp
    · exact (hnoC36_6 p).2.2.2 hp
  have hE7 : ¬ ProfEError P7 := by
    have hnoL7 := addE_ctrl_not_localEErr hE6 (p := S.pC) (b := eFin) (by decide)
      (Or.inr (Or.inr hpC7_5.1)) ⟨(fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), fun _ => hpC7_5.1⟩
    have h7E : ∀ p x, x ≠ shEFin → P7.getE p x = P6.getE p x := fun p x hx => by
      rw [P6.getE_addE, ite_eq_right (fun h => hx h.2)]
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp, _⟩, _⟩ | ⟨⟨p, hp | hp⟩, _⟩ | ⟨⟨p, hp⟩, _⟩ |
        ⟨⟨p, hp | hp, _⟩, _⟩)
    · exact hnoL7 h1
    · exact hnoAct ⟨pC', Or.inl (Or.inl hpC'1.1), by
        rw [P6.getE_addE, ite_eq_right (fun h => hpC'_ne h.1),
          P5.getE_addE, ite_eq_right (fun h => by cases h.2)]
        exact (profC1_getE_ctrl_zero hS5 hE5 hpC'1).2.2.2.2.2⟩
    · exact (hnoC36_6 p).2.1 ⟨by simpa only [h7E p shETr (by decide)] using hp.1, hp.2⟩
    · exact (hnoC36_6 p).1 ⟨hp.1, by simpa only [h7E p shETr (by decide)] using hp.2⟩
    · exact (hnoC36_6 p).2.1 ⟨by simpa only [h7E p shETr (by decide)] using hp.1, hp.2⟩
    · exact (hnoC36_6 p).2.2.2 ⟨by simpa only [h7E p shEAck (by decide)] using hp.1, hp.2⟩
    · exact (hnoC36_6 p).2.2.1 ⟨hp.1, by simpa only [h7E p shEAck (by decide)] using hp.2⟩
    · exact (hnoC36_6 p).2.2.2 ⟨by simpa only [h7E p shEAck (by decide)] using hp.1, hp.2⟩
  have hC2_7 : ProfC2 P7 pC' := ⟨⟨hpC'1.1, by
    rw [P6.getE_addE, ite_eq_right (fun h => hpC'_ne h.1), P5.getE_addE, ite_eq_left ⟨rfl, rfl⟩]
    dsimp only; omega⟩, hpC'_c12.2⟩
  have hAct7 : ∀ p, ProfActiveCtrl P7 p → p = pC' := fun p ⟨hsc, hnc8⟩ => by
    have hnc8_5 : ¬ ProfC8 P5 p := fun h => hnc8 (le_trans h (le_trans
      (P5.getE_le_of_leE (P5.leE_addE pC' eSt) p shEFin)
      (P6.getE_le_of_leE (P6.leE_addE S.pC eFin) p shEFin)))
    by_cases hsf : 1 ≤ (P5.getS p (shSFin M)).val
    · have huniq7 : ∀ p1 p2, ProfC7 P5 p1 → ProfC7 P5 p2 → p1 = p2 := by
        by_contra h; exact hS5 (Or.inr (Or.inr (Or.inl h)))
      have hpeq := huniq7 p S.pC ⟨hsf, hnc8_5⟩ hpC7_5
      subst hpeq; exfalso; apply hnc8
      rw [P6.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    · have huniqN : ∀ p1 p2, ProfActiveNonC7 P5 p1 → ProfActiveNonC7 P5 p2 → p1 = p2 := by
        by_contra h; exact hS5 (Or.inr (Or.inl h))
      exact huniqN p pC' ⟨hsc, hsf⟩
        ⟨Or.inl (Or.inl hpC'1.1), (profC1_getE_ctrl_zero hS5 hE5 hpC'1).2.2.2.2.1⟩
  have hC8_set : Finset.univ.filter (ProfC8 P7) = insert S.pC (Finset.univ.filter (ProfC8 P0)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hp : p = S.pC
    · subst hp; simp only [true_or, iff_true]
      rw [profC8_iff, P6.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    · simp only [hp, false_or]
      have : P7.getE p shEFin = P0.getE p shEFin := by
        rw [P6.getE_addE, ite_eq_right (fun h => hp h.1),
          P5.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle5,
          P3.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle3,
          P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1]
      rw [profC8_iff, this]
  have hCard8_7 : (Finset.univ.filter (ProfC8 P7)).card = r + 1 := by
    rw [hC8_set, Finset.card_insert_of_notMem (by simp [hnotC8_0]), S.hCard8]
  have hONE7 : ∀ c', Finset.univ.filter (ProfONE P7 c') = Finset.univ.filter (ProfONE P5 c') := by
    intro c'; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hb1 : P7.getE p (shB1 c') = P5.getE p (shB1 c') := by
      rw [P6.getE_addE,
        ite_eq_right (fun h => by cases c' <;> dsimp [shB1_eq, eFin, shEFin_eq] at h <;> omega),
        P5.getE_addE,
        ite_eq_right (fun h => by cases c' <;> dsimp [shB1_eq, eSt, shESt_eq] at h <;> omega)]
    have hb2 : P7.getE p (shB2 c') = P5.getE p (shB2 c') := by
      rw [P6.getE_addE,
        ite_eq_right (fun h => by cases c' <;> dsimp [shB2_eq, eFin, shEFin_eq] at h <;> omega),
        P5.getE_addE,
        ite_eq_right (fun h => by cases c' <;> dsimp [shB2_eq, eSt, shESt_eq] at h <;> omega)]
    simp only [profCntState_iff, hb1, hb2]; rfl
  refine ⟨⟨h7, M.trans[k].dst, pC', hpc7, by rwa [hP7], by rwa [hP7], hdst_lt, hdst_ne_halt,
    by rwa [hP7], by rwa [hP7], by rwa [hP7], by rwa [hP7], by rwa [hP7], ?_⟩⟩
  rw [hP7, hONE7 false, hONE7 true]; exact hReach5

end Papers.arxiv_2307_04499
