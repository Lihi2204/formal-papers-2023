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
import Papers.arxiv_2307_04499.Minsky
import Papers.arxiv_2307_04499.MinskyUndec
import Papers.arxiv_2307_04499.UndecCommon
import Papers.arxiv_2307_04499.UndecSharedDef
import Papers.arxiv_2307_04499.UndecSharedPrimrec
import Papers.arxiv_2307_04499.UndecSharedProf
import Papers.arxiv_2307_04499.UndecSharedMono
import Papers.arxiv_2307_04499.UndecSharedFwd
import Papers.arxiv_2307_04499.UndecSharedRevBase
import Papers.arxiv_2307_04499.UndecSharedRevZero
import Mathlib.Data.Finset.Card

/-!
# Undecidability of `SharedSynth(FO^2[~])` (Theorem 5)

This module proves Theorem 5 (`th:twomixed`, `main.tex:854-879`) of `arXiv:2307.04499`:
the shared-process synthesis problem `SharedSynth(FO^2[~])` is undecidable, together with the
implied undecidability of `SharedSynth` for the superfragments `FO[~]`, `FO^2[~, <]`,
`FO^2[~, +1]`, and `FO^2[~, <, +1]` (Table 1, `main.tex:570-577`), concrete positive/negative
witnesses for `SharedSynth`, and a small-cardinality Environment non-monotonicity witness
(`main.tex:590`).

## Main results

* `Papers.arxiv_2307_04499.theorem_sharedSynth_FOtwoeq_undecidable`:
  `SharedSynth(FO^2[~])` is undecidable (Theorem 5).
* `Papers.arxiv_2307_04499.theorem_sharedSynth_FOeq_undecidable`:
  `SharedSynth(FO[~])` is undecidable.
* `Papers.arxiv_2307_04499.theorem_sharedSynth_FOtwoeqord_undecidable`:
  `SharedSynth(FO^2[~, <])` is undecidable.
* `Papers.arxiv_2307_04499.theorem_sharedSynth_FOtwoeqplusone_undecidable`:
  `SharedSynth(FO^2[~, +1])` is undecidable.
* `Papers.arxiv_2307_04499.theorem_sharedSynth_FOtwoall_undecidable`:
  `SharedSynth(FO^2[~, <, +1])` is undecidable.
* `Papers.arxiv_2307_04499.sharedSynth_witness_pos`: non-degenerate positive witness.
* `Papers.arxiv_2307_04499.sharedSynth_witness_neg`: non-degenerate negative witness.
* `Papers.arxiv_2307_04499.env_small_cardinality_nonmonotone`: non-monotonicity at `nE = 0`
  vs `nE ≥ 1` (`main.tex:590`).
-/

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

private lemma shared_sim_step_incdec {M : MinskyMachine} (hNoHalt : ¬ M.Halts) {nSE : ℕ}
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
    (h1 : List (Event (shAS M) 8 0 0 nSE)) (hpc1 : PrefixCompatible σ h1)
    (hle1 : (sharedProfile (.fin S.hist)).LeS (sharedProfile (.fin h1)))
    (hS1 : ¬ ProfSError (sharedProfile (.fin h1)))
    (hE1 : ¬ ProfEError (sharedProfile (.fin h1)))
    (hC3_1 : ProfC3 (sharedProfile (.fin h1)) S.pC ∧
      (ProfHasTrZero (sharedProfile (.fin h1)) S.pC ∨
        (ProfHasTrIncDec (sharedProfile (.fin h1)) S.pC ∧
          ∃ pm, ProfIs1 (sharedProfile (.fin h1)) pm)))
    {k : ℕ} (hk : k < M.trans.length)
    (hk1 : 1 ≤ ((sharedProfile (.fin h1)).getS S.pC (M.numStates + k)).val)
    (htr_src : M.trans[k].src = S.q) (hdst_lt : M.trans[k].dst < M.numStates)
    (htr_uniq : ∀ k' < M.trans.length,
      1 ≤ ((sharedProfile (.fin h1)).getS S.pC (M.numStates + k')).val → k' = k)
    {c : Bool} (hop : M.trans[k].op = .inc c ∨ M.trans[k].op = .dec c) :
    Nonempty (SimState M nSE σ (r + 1)) := by
  classical
  set P0 := sharedProfile (.fin S.hist)
  set P1 := sharedProfile (.fin h1)
  -- Unified handler for both `.inc c` and `.dec c` via `isInc : Bool`!
  have hnotZ : ¬ ProfHasTrZero P1 S.pC := by
    rintro (⟨k', hk', hop', hk'1⟩ | ⟨k', hk', hop', hk'1⟩) <;>
      (have := htr_uniq k' hk' hk'1; subst this;
        rcases hop with hop | hop <;> (rw [hop] at hop'; cases hop'))
  obtain ⟨_, pm, hpm_is1⟩ : ProfHasTrIncDec P1 S.pC ∧ ∃ pm, ProfIs1 P1 pm :=
    hC3_1.2.resolve_left hnotZ
  have hC37_1 : ProfC37 P1 S.pC := ⟨⟨k, hk, hk1⟩, by rw [getE_eq_of_leS hle1]; exact hnotC8_0⟩
  have hpm_mid1 : ProfMidAny P1 pm := by
    rcases hpm_is1 with (h | h) | (h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
  have hpm_ne_pC : pm ≠ S.pC := fun heq => by
    rw [heq] at hpm_is1
    have hsc : ProfHasSysCtrl P1 S.pC := Or.inl (Or.inr ⟨k, hk, hk1⟩)
    rcases hpm_is1 with (h | h) | (h | h)
    · exact hS1 (Or.inl ⟨S.pC, Or.inl (Or.inl (Or.inl ⟨hsc, Or.inl (by rw [h.1]; decide)⟩))⟩)
    · exact hS1 (Or.inl ⟨S.pC, Or.inl (Or.inl (Or.inr ⟨hsc, Or.inl (by rw [h.1]; decide)⟩))⟩)
    · exact hS1 (Or.inl ⟨S.pC, Or.inl (Or.inl (Or.inl ⟨hsc, Or.inl (by rw [h.1]; decide)⟩))⟩)
    · exact hS1 (Or.inl ⟨S.pC, Or.inl (Or.inl (Or.inr ⟨hsc, Or.inl (by rw [h.1]; decide)⟩))⟩)
  -- Pin `pm` to the exact matching `INC1 c` or `DEC1 c` using Clause 10 of `ProfSError P1`!
  have hpm_exact : (M.trans[k].op = .inc c ∧ ProfINC1 P1 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC1 P1 c pm) := by
    cases hcur : M.trans[k].op with
    | zero _ => rcases hop with hop | hop <;> (rw [hop] at hcur; cases hcur)
    | inc c' =>
      have hc' : c' = c := by
        rcases hop with hop | hop
        · rw [hop] at hcur; cases hcur; rfl
        · rw [hop] at hcur; cases hcur
      subst hc'; left; refine ⟨rfl, ?_⟩
      rcases hpm_is1 with (h | h) | (h | h) <;> cases c'
      · exact h
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩,
            ⟨pm, Or.inl (Or.inl h)⟩⟩))))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩,
            ⟨pm, Or.inl (Or.inl h)⟩⟩)))))))))))))
      · exact h
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩,
            ⟨pm, Or.inr (Or.inl (Or.inl h))⟩⟩)))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩,
            ⟨pm, Or.inr (Or.inl (Or.inl h))⟩⟩))))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩,
            ⟨pm, Or.inr (Or.inr (Or.inl h))⟩⟩)))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩,
            ⟨pm, Or.inr (Or.inr (Or.inl h))⟩⟩))))))))))))))
    | dec c' =>
      have hc' : c' = c := by
        rcases hop with hop | hop
        · rw [hop] at hcur; cases hcur
        · rw [hop] at hcur; cases hcur; rfl
      subst hc'; right; refine ⟨rfl, ?_⟩
      rcases hpm_is1 with (h | h) | (h | h) <;> cases c'
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩, ⟨pm, Or.inr (Or.inl (Or.inl h))⟩⟩)))))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩, ⟨pm, Or.inr (Or.inl (Or.inl h))⟩⟩)))))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩, ⟨pm, Or.inr (Or.inr (Or.inl h))⟩⟩)))))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩, ⟨pm, Or.inr (Or.inr (Or.inl h))⟩⟩)))))))))))))))
      · exact h
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩, ⟨pm, Or.inl (Or.inl h)⟩⟩)))))))))))))))
      · exfalso; exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨S.pC, hC37_1, ⟨k, hk, hcur, hk1⟩⟩, ⟨pm, Or.inl (Or.inl h)⟩⟩)))))))))))))))
      · exact h
  -- Track `ProfONE` counts between `P0` and `P1`!
  have hONE1_ne : ∀ c' p, p ≠ pm → (ProfONE P1 c' p ↔ ProfONE P0 c' p) := fun c' p hne => by
    refine ⟨profONE_back_of_leS S.hE hle1, fun h => profONE_fwd_of_leS hS1 hle1 h (fun hd => ?_)⟩
    have huniq : ∀ p1 p2, ProfMidAny P1 p1 → ProfMidAny P1 p2 → p1 = p2 := by
      by_contra h'
      exact hS1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
    exact hne (huniq p pm (by
      cases c' <;> [exact Or.inr (Or.inl (Or.inl hd)); exact Or.inr (Or.inr (Or.inl hd))])
      hpm_mid1)
  have hpm_notONE1 : ∀ c', ¬ ProfONE P1 c' pm := fun c' ho => by
    rcases hpm_exact with ⟨_, hinc⟩ | ⟨_, hdec⟩
    · by_cases hcc : c' = c
      · subst hcc; have := hinc.2.1.symm.trans ho.2.1; exact absurd this (by decide)
      · cases c <;> cases c'
        · exact hcc rfl
        · exact hS1 (Or.inl ⟨pm, Or.inl (Or.inr
            ⟨Or.inl (by rw [hinc.1]; decide), Or.inl (by rw [ho.1]; decide)⟩)⟩)
        · exact hS1 (Or.inl ⟨pm, Or.inl (Or.inr
            ⟨Or.inl (by rw [ho.1]; decide), Or.inl (by rw [hinc.1]; decide)⟩)⟩)
        · exact hcc rfl
    · by_cases hcc : c' = c
      · subst hcc; have := hdec.1.symm.trans ho.1; exact absurd this (by decide)
      · cases c <;> cases c'
        · exact hcc rfl
        · exact hS1 (Or.inl ⟨pm, Or.inl (Or.inr
            ⟨Or.inl (by rw [hdec.1]; decide), Or.inl (by rw [ho.1]; decide)⟩)⟩)
        · exact hS1 (Or.inl ⟨pm, Or.inl (Or.inr
            ⟨Or.inl (by rw [ho.1]; decide), Or.inl (by rw [hdec.1]; decide)⟩)⟩)
        · exact hcc rfl
  have hpm_notONE0_other : ¬ ProfONE P0 (!c) pm := fun ho => by
    have hsc : ProfHasSysCnt P1 (!c) pm :=
      Or.inl (le_trans (by rw [ho.1]; decide) (getS_le_of_leS hle1 pm _))
    have hsc_c : ProfHasSysCnt P1 c pm := by
      rcases hpm_exact with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Or.inl (by rw [h.1]; decide)
    cases c
    · exact hS1 (Or.inl ⟨pm, Or.inl (Or.inr ⟨hsc_c, hsc⟩)⟩)
    · exact hS1 (Or.inl ⟨pm, Or.inl (Or.inr ⟨hsc, hsc_c⟩)⟩)
  -- Step 2: Env plays `e_tr` on `S.pC` (`C4`) → `pureSys_step` (`C5`, `pm` stays `Is1`)
  -- → Env plays `b1_c` on `pm` (`Is2`) → `pureSys_step` (`Is3`)
  -- → Env plays `e_ack` on `S.pC` (`C6`) → `pureSys_step` (`C7`, `pm` stays `Is3`)
  -- → Env plays `b2_c` on `pm` (`ONE` or `TWO`, `¬ MidAny`) → `finish_handover`!
  let eTr : Fin 8 := ⟨shETr, by decide⟩
  let b1c : Fin 8 := ⟨shB1 c, by cases c <;> decide⟩
  let eAck : Fin 8 := ⟨shEAck, by decide⟩
  let b2c : Fin 8 := ⟨shB2 c, by cases c <;> decide⟩
  let h2 := h1 ++ [.inr (eTr, .inr S.pC)]
  have hP2 : sharedProfile (.fin h2) = P1.addE S.pC eTr := sharedProfile_append_inr h1 eTr S.pC
  set P2 := P1.addE S.pC eTr
  have hpc2 : PrefixCompatible σ h2 := prefixCompatible_append_inr hpc1 (eTr, .inr S.pC)
  have hS2 : ¬ ProfSError P2 := not_profSError_of_leE hS1 (P1.leE_addE S.pC eTr)
  have hpm_exact2 : (M.trans[k].op = .inc c ∧ ProfINC1 P2 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC1 P2 c pm) := by
    have hE2pm : ∀ x, P2.getE pm x = P1.getE pm x := fun x => by
      rw [P1.getE_addE, ite_eq_right (fun h => hpm_ne_pC h.1)]
    rcases hpm_exact with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, h2.1, (hE2pm _).trans h2.2.1, h2.2.2.1, (hE2pm _).trans h2.2.2.2⟩
    · right; exact ⟨h1, h2.1, (hE2pm _).trans h2.2.1, h2.2.2.1, (hE2pm _).trans h2.2.2.2⟩
  have hpm_mid2 : ProfMidAny P2 pm := by
    rcases hpm_exact2 with ⟨_, h⟩ | ⟨_, h⟩
    · cases c <;> [exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inr (Or.inl h))]
    · cases c <;> [exact Or.inr (Or.inl (Or.inl h)); exact Or.inr (Or.inr (Or.inl h))]
  have hnoIs2_2 : ¬ ∃ q, ProfIs2 P2 q := fun ⟨q, hq⟩ => by
    have hqm : ProfMidAny P2 q := by
      rcases hq with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have huniq : ∀ p1 p2, ProfMidAny P2 p1 → ProfMidAny P2 p2 → p1 = p2 := by
      by_contra h'
      exact hS2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
    have heq := huniq q pm hqm hpm_mid2; subst heq
    have hnoMix : ∀ c', ProfHasSysCnt P2 c' q → ¬ ProfHasSysCnt P2 (!c') q := fun c' hc hnc => by
      cases c'
      · exact hS2 (Or.inl ⟨q, Or.inl (Or.inr ⟨hc, hnc⟩)⟩)
      · exact hS2 (Or.inl ⟨q, Or.inl (Or.inr ⟨hnc, hc⟩)⟩)
    rcases hpm_exact2 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rcases hq with (h | h) | (h | h) <;> cases c
    all_goals
      first
      | (have := hp.2.1.symm.trans h.2.1; exact absurd this (by decide))
      | (have := hp.1.symm.trans h.1; exact absurd this (by decide))
      | exact hnoMix false (Or.inl (by rw [hp.1]; decide))
          (Or.inl (by change 1 ≤ (P2.getS q (shA1 M true)).val; rw [h.1]; decide))
      | exact hnoMix true (Or.inl (by rw [hp.1]; decide))
          (Or.inl (by change 1 ≤ (P2.getS q (shA1 M false)).val; rw [h.1]; decide))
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
  have hE2 : ¬ ProfEError P2 := by
    have hnoL2 := addE_ctrl_not_localEErr hE1 (p := S.pC) (b := eTr) (by decide)
      (Or.inl (Or.inr ⟨k, hk, hk1⟩)) ⟨(fun h => by cases h), fun _ => ⟨k, hk, hk1⟩,
        (fun h => by cases h), (fun h => by cases h)⟩
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨_, hnom⟩ | ⟨_, h2⟩ | ⟨h6, _⟩ | ⟨_, hnom⟩)
    · exact hnoL2 h1
    · exact hnoAct ⟨S.pC, Or.inl (Or.inr ⟨k, hk, hk1⟩), by
        rw [P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1]
        exact hnotC8_0⟩
    · exact hnom ⟨pm, hpm_mid2⟩
    · exact hnoIs2_2 h2
    · exact hnoC6_2 h6
    · exact hnom ⟨pm, hpm_mid2⟩
  -- Pure System step from `P2` (`C4`) forces `P3` (`C5`, `pm` still `Is1`)!
  obtain ⟨h3, hpc3, hle3, _, hS3, hW3⟩ := pureSys_step hwin hpc2
  rw [hP2] at hle3
  set P3 := sharedProfile (.fin h3)
  have hE3 : ¬ ProfEError P3 := not_profEError_of_leS hE2 hS3 hle3
    (fun h => False.elim (hnoIs2_2 h)) (fun h => False.elim (hnoC6_2 h))
  have hpm_exact3 : (M.trans[k].op = .inc c ∧ ProfINC1 P3 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC1 P3 c pm) := by
    rcases hpm_exact2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, (profMidInc_mono_of_leS hS3 hle3).1 h2⟩
    · exact Or.inr ⟨h1, (profMidDec_mono_of_leS hS3 hle3).1 h2⟩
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
    exact huniq p S.pC hp
      ⟨Or.inl (Or.inr ⟨k, hk, le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩), hnsf⟩
  have hC5_3 : ProfC5 P3 S.pC := by
    have hnotH3 : ¬ ProfHalted P3 := fun ⟨p, hC2, _⟩ => by
      have := hAct3_eq p
        ⟨Or.inl (Or.inl hC2.1.1), fun hsf => hnoC7_3 ⟨p, hsf, not_c8_of_c2 hS3 hE3 hC2⟩⟩
      subst this; exact hC2.2 ⟨k, hk, le_trans hk1 (getS_le_of_leS hle3 S.pC _)⟩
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
          exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact False.elim (h3.2 hetr3)
    · have := hAct3_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_3 ⟨p, hsf, fun hef => by
        have hsa : 1 ≤ (P3.getS p (shSAck M)).val := by
          by_contra h'
          exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact False.elim (h3.2 hetr3)
    · have := hAct3_eq p ⟨Or.inr (Or.inl h5.1), fun hsf =>
        hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr h5.2⟩)))))⟩)⟩
      subst this; exact h5
    · exact False.elim (hnoC7_3 h7)
  -- Step 3: Env plays `b1_c` on `pm` → `P4` (`pm` in `Is2`, `S.pC` in `C5`)!
  let h4 := h3 ++ [.inr (b1c, .inr pm)]
  have hP4 : sharedProfile (.fin h4) = P3.addE pm b1c := sharedProfile_append_inr h3 b1c pm
  set P4 := P3.addE pm b1c
  have hpc4 : PrefixCompatible σ h4 := prefixCompatible_append_inr hpc3 (b1c, .inr pm)
  have hS4 : ¬ ProfSError P4 := not_profSError_of_leE hS3 (P3.leE_addE pm b1c)
  have hpm_exact4 : (M.trans[k].op = .inc c ∧ ProfINC2 P4 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC2 P4 c pm) := by
    have hb2_eq : P4.getE pm (shB2 c) = P3.getE pm (shB2 c) := by
      rw [P3.getE_addE,
        ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, shB2_eq, b1c] at h <;> omega)]
    rcases hpm_exact3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, h2.1, ?_, h2.2.2.1, hb2_eq.trans h2.2.2.2⟩
      rw [P3.getE_addE, ite_eq_left ⟨rfl, rfl⟩]
      have hz : (P3.cntE pm b1c).val = 0 := by
        have hlt : shB1 c < 8 := b1c.isLt
        have := congrArg Fin.val h2.2.1
        simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte] at this
        exact this
      exact Fin.ext (by simp [hz])
    · right; refine ⟨h1, h2.1, ?_, h2.2.2.1, hb2_eq.trans h2.2.2.2⟩
      rw [P3.getE_addE, ite_eq_left ⟨rfl, rfl⟩]
      have h1' : (P3.cntE pm b1c).val = 1 := by
        have hlt : shB1 c < 8 := b1c.isLt
        have := congrArg Fin.val h2.2.1
        simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte] at this
        exact this
      exact Fin.ext (by simp [h1'])
  have hpm_mid4 : ProfMidAny P4 pm := by
    rcases hpm_exact4 with ⟨_, h⟩ | ⟨_, h⟩
    · cases c <;>
        [exact Or.inl (Or.inl (Or.inr (Or.inl h))); exact Or.inl (Or.inr (Or.inr (Or.inl h)))]
    · cases c <;>
        [exact Or.inr (Or.inl (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inl h)))]
  have hC5_4 : ProfC5 P4 S.pC := ⟨hC5_3.1, by
    rw [P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1)]; exact hC5_3.2⟩
  have hnoC346_4 : ∀ p, ¬ ProfC3 P4 p ∧ ¬ ProfC4 P4 p ∧ ¬ ProfC6 P4 p := fun p => by
    have h4E : ∀ x, x < 4 → P4.getE p x = P3.getE p x := fun x hx => by
      rw [P3.getE_addE, ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, b1c] at h <;> omega)]
    refine ⟨fun ⟨htr, hnetr⟩ => ?_, fun ⟨hetr, hnsa⟩ => ?_, fun ⟨hea, hnsf⟩ => ?_⟩
    · have hpeq := hAct3_eq p ⟨Or.inl (Or.inr htr), fun hsf => hnoC7_3 ⟨p, hsf, fun hef => by
        have hsa : 1 ≤ (P3.getS p (shSAck M)).val := by
          by_contra h'
          exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hsa, Or.inr (by rwa [h4E shETr (by decide)] at hnetr)⟩)))))⟩)⟩⟩
      subst hpeq
      rw [h4E shETr (by decide), getE_eq_of_leS hle3, P1.getE_addE,
        ite_eq_left ⟨rfl, rfl⟩] at hnetr
      exact hnetr (by dsimp only; omega)
    · have hetr3 : 1 ≤ (P3.getE p shETr).val := by rwa [h4E shETr (by decide)] at hetr
      have hpeq := hAct3_eq p ⟨Or.inl (Or.inr (by
        by_contra h'; exact hE3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr3, h'⟩)))⟩))),
        fun hsf => hS3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨hsf, Or.inl hnsa⟩)))))⟩)⟩
      subst hpeq; exact hnsa hC5_3.1
    · have hea3 : 1 ≤ (P3.getE p shEAck).val := by rwa [h4E shEAck (by decide)] at hea
      have hpeq := hAct3_eq p ⟨Or.inr (Or.inl (by
        by_contra h'
        exact hE3 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea3, h'⟩))))⟩))), hnsf⟩
      subst hpeq; exact hC5_3.2 hea3
  have hE4 : ¬ ProfEError P4 := by
    have hnoL4 := addE_cnt_not_localEErr hE3 (c := c) (pm := pm) (b := b1c) (Or.inl rfl)
      (by rcases hpm_exact3 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Or.inl (by rw [h.1]; decide))
      ⟨(fun _ => by
        rcases hpm_exact4 with ⟨_, h⟩ | ⟨_, h⟩ <;>
          rw [← P3.getS_addE pm pm b1c, h.1, h.2.1]),
        (fun h => by cases c <;> dsimp [shB1_eq, shB2_eq, b1c] at h <;> omega)⟩
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨_, hnom⟩ | ⟨⟨p, hp | hp⟩, _⟩ | ⟨⟨p, hp⟩, _⟩ | ⟨_, hnom⟩)
    · exact hnoL4 h1
    · exact hnoAct ⟨S.pC, Or.inr (Or.inl hC5_3.1), by
        rw [P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle1]; exact hnotC8_0⟩
    · exact hnom ⟨pm, hpm_mid4⟩
    · exact (hnoC346_4 p).1 hp
    · exact (hnoC346_4 p).2.1 hp
    · exact (hnoC346_4 p).2.2 hp
    · exact hnom ⟨pm, hpm_mid4⟩
  -- Pure System step from `P4` forces `P5` (`S.pC` still `C5`, `pm` becomes `Is3`)!
  obtain ⟨h5, hpc5, hle5, _, hS5, hW5⟩ := pureSys_step hwin hpc4
  rw [hP4] at hle5
  set P5 := sharedProfile (.fin h5)
  have hE5 : ¬ ProfEError P5 := not_profEError_of_leS hE4 hS5 hle5
    (fun _ => ⟨S.pC, hC5_4⟩) (fun ⟨p, hp⟩ => False.elim ((hnoC346_4 p).2.2 hp))
  have hC5_5 : ProfC5 P5 S.pC :=
    ⟨le_trans hC5_4.1 (getS_le_of_leS hle5 S.pC _), by rw [getE_eq_of_leS hle5]; exact hC5_4.2⟩
  have hnoC7_5 : ¬ ∃ p, ProfC7 P5 p := fun ⟨p, hsf, hnef⟩ =>
    hS5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p, hsf, hnef⟩, ⟨S.pC,
      ⟨k, hk, le_trans (le_trans hk1 (getS_le_of_leS hle3 S.pC _)) (getS_le_of_leS hle5 S.pC _)⟩,
      fun hsf' => hS5 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨hsf', Or.inr hC5_5.2⟩)))))⟩)⟩⟩))))
  have hAct5_eq : ∀ p, ProfActiveNonC7 P5 p → p = S.pC := fun p hp => by
    have huniq : ∀ p1 p2, ProfActiveNonC7 P5 p1 → ProfActiveNonC7 P5 p2 → p1 = p2 := by
      by_contra h; exact hS5 (Or.inr (Or.inl h))
    exact huniq p S.pC hp ⟨Or.inr (Or.inl hC5_5.1), fun hsf =>
      hS5 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨hsf, Or.inr hC5_5.2⟩)))))⟩)⟩
  have hpm_exact5 : (M.trans[k].op = .inc c ∧ ProfINC3 P5 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC3 P5 c pm) := by
    have hpm23 : (M.trans[k].op = .inc c ∧ (ProfINC2 P5 c pm ∨ ProfINC3 P5 c pm)) ∨
        (M.trans[k].op = .dec c ∧ (ProfDEC2 P5 c pm ∨ ProfDEC3 P5 c pm)) := by
      rcases hpm_exact4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, (profMidInc_mono_of_leS hS5 hle5).2.1 h2⟩
      · exact Or.inr ⟨h1, (profMidDec_mono_of_leS hS5 hle5).2.1 h2⟩
    have hpm_mid5 := profMidAny_mono_of_leS hS5 hle5 hpm_mid4
    have hnotH5 : ¬ ProfHalted P5 := fun ⟨p, hC2, _⟩ => by
      have := hAct5_eq p
        ⟨Or.inl (Or.inl hC2.1.1), fun hsf => hnoC7_5 ⟨p, hsf, not_c8_of_c2 hS5 hE5 hC2⟩⟩
      subst this
      exact hC2.2 ⟨k, hk,
        le_trans (le_trans hk1 (getS_le_of_leS hle3 S.pC _)) (getS_le_of_leS hle5 S.pC _)⟩
    have hET5 : ProfETurn P5 := by
      rcases hW5 with hE | hET | hH
      · exact False.elim (hE5 hE)
      · exact hET
      · exact False.elim (hnotH5 hH)
    have his3 : ∃ q, ProfIs3 P5 q := by
      have huniqM : ∀ p1 p2, ProfMidAny P5 p1 → ProfMidAny P5 p2 → p1 = p2 := by
        by_contra h'
        exact hS5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
      rcases hET5 with ⟨p, h1⟩ | ⟨h7, _⟩ | ⟨p, h3, _⟩ | ⟨⟨p, h3, _⟩, _⟩ | ⟨_, h5r⟩ | ⟨h7, _⟩
      · have := hAct5_eq p ⟨Or.inl (Or.inl h1.1), (profC1_getE_ctrl_zero hS5 hE5 h1).2.2.2.2.1⟩
        subst this; exact False.elim (h1.2 (by
          rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
            getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
            getE_eq_of_leS hle1]; exact S.hC2.1.2))
      · exact False.elim (hnoC7_5 h7)
      · have := hAct5_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_5 ⟨p, hsf, fun hef => by
          have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
            by_contra h'
            exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
          exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
        subst this; exact False.elim (h3.2 (by
          rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
            getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega))
      · have := hAct5_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_5 ⟨p, hsf, fun hef => by
          have hsa : 1 ≤ (P5.getS p (shSAck M)).val := by
            by_contra h'
            exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
          exact hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
        subst this; exact False.elim (h3.2 (by
          rw [getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
            getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega))
      · rcases h5r with ⟨p, h5, hz⟩ | ⟨q, hq1 | hq3⟩
        · have := hAct5_eq p ⟨Or.inr (Or.inl h5.1), fun hsf =>
            hS5 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨hsf, Or.inr h5.2⟩)))))⟩)⟩
          subst this
          exfalso
          rcases hz with ⟨k', hk', hop', hk'1⟩ | ⟨k', hk', hop', hk'1⟩ <;>
            (have hkeq : k' = k := by
              by_contra hne
              exact hS5 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inl ⟨k', hk', k, hk, hne, hk'1,
                le_trans (le_trans hk1 (getS_le_of_leS hle3 S.pC _))
                  (getS_le_of_leS hle5 S.pC _)⟩)))⟩)
             subst hkeq; rcases hop with hop | hop <;> (rw [hop] at hop'; cases hop'))
        · exfalso
          have hqm : ProfMidAny P5 q := by
            rcases hq1 with (h | h) | (h | h)
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inr (Or.inl h))
          have heq := huniqM q pm hqm hpm_mid5; subst heq
          have hnoMix : ∀ c', ProfHasSysCnt P5 c' q → ¬ ProfHasSysCnt P5 (!c') q :=
            fun c' hc hnc => by
            cases c'
            · exact hS5 (Or.inl ⟨q, Or.inl (Or.inr ⟨hc, hnc⟩)⟩)
            · exact hS5 (Or.inl ⟨q, Or.inl (Or.inr ⟨hnc, hc⟩)⟩)
          rcases hpm23 with ⟨_, hp | hp⟩ | ⟨_, hp | hp⟩ <;>
            rcases hq1 with (h | h) | (h | h) <;> cases c
          all_goals
            first
            | (have := hp.2.1.symm.trans h.2.1; exact absurd this (by decide))
            | (have := hp.1.symm.trans h.1; exact absurd this (by decide))
            | exact hnoMix false (Or.inl (by rw [hp.1]; decide))
                (Or.inl (by change 1 ≤ (P5.getS q (shA1 M true)).val; rw [h.1]; decide))
            | exact hnoMix true (Or.inl (by rw [hp.1]; decide))
                (Or.inl (by change 1 ≤ (P5.getS q (shA1 M false)).val; rw [h.1]; decide))
        · exact ⟨q, hq3⟩
      · exact False.elim (hnoC7_5 h7)
    obtain ⟨q, hq3⟩ := his3
    have huniqM : ∀ p1 p2, ProfMidAny P5 p1 → ProfMidAny P5 p2 → p1 = p2 := by
      by_contra h'
      exact hS5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
    have hqm : ProfMidAny P5 q := by
      rcases hq3 with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have heq := huniqM q pm hqm hpm_mid5; subst heq
    have hnoMix : ∀ c', ProfHasSysCnt P5 c' q → ¬ ProfHasSysCnt P5 (!c') q := fun c' hc hnc => by
      cases c'
      · exact hS5 (Or.inl ⟨q, Or.inl (Or.inr ⟨hc, hnc⟩)⟩)
      · exact hS5 (Or.inl ⟨q, Or.inl (Or.inr ⟨hnc, hc⟩)⟩)
    rcases hpm23 with ⟨h1, h2 | h3⟩ | ⟨h1, h2 | h3⟩
    · exfalso
      rcases hq3 with (h | h) | (h | h) <;> cases c
      all_goals
        first
        | (have := h2.2.2.1.symm.trans h.2.2.1; exact absurd this (by decide))
        | exact hnoMix false (Or.inl (by rw [h2.1]; decide))
            (Or.inl (by change 1 ≤ (P5.getS q (shA1 M true)).val; rw [h.1]; decide))
        | exact hnoMix true (Or.inl (by rw [h2.1]; decide))
            (Or.inl (by change 1 ≤ (P5.getS q (shA1 M false)).val; rw [h.1]; decide))
    · exact Or.inl ⟨h1, h3⟩
    · exfalso
      rcases hq3 with (h | h) | (h | h) <;> cases c
      all_goals
        first
        | (have := h2.2.2.1.symm.trans h.2.2.1; exact absurd this (by decide))
        | (have := h2.1.symm.trans h.1; exact absurd this (by decide))
        | exact hnoMix false (Or.inl (by rw [h2.1]; decide))
            (Or.inl (by change 1 ≤ (P5.getS q (shA1 M true)).val; rw [h.1]; decide))
        | exact hnoMix true (Or.inl (by rw [h2.1]; decide))
            (Or.inl (by change 1 ≤ (P5.getS q (shA1 M false)).val; rw [h.1]; decide))
    · exact Or.inr ⟨h1, h3⟩
  -- Step 4: Env plays `e_ack` on `S.pC` → `P6` (`S.pC` in `C6`, `pm` in `Is3`)!
  let h6 := h5 ++ [.inr (eAck, .inr S.pC)]
  have hP6 : sharedProfile (.fin h6) = P5.addE S.pC eAck := sharedProfile_append_inr h5 eAck S.pC
  set P6 := P5.addE S.pC eAck
  have hpc6 : PrefixCompatible σ h6 := prefixCompatible_append_inr hpc5 (eAck, .inr S.pC)
  have hS6 : ¬ ProfSError P6 := not_profSError_of_leE hS5 (P5.leE_addE S.pC eAck)
  have hpm_exact6 : (M.trans[k].op = .inc c ∧ ProfINC3 P6 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC3 P6 c pm) := by
    have hE6pm : ∀ x, P6.getE pm x = P5.getE pm x := fun x => by
      rw [P5.getE_addE, ite_eq_right (fun h => hpm_ne_pC h.1)]
    rcases hpm_exact5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, h2.1, (hE6pm _).trans h2.2.1, h2.2.2.1, (hE6pm _).trans h2.2.2.2⟩
    · right; exact ⟨h1, h2.1, (hE6pm _).trans h2.2.1, h2.2.2.1, (hE6pm _).trans h2.2.2.2⟩
  have hpm_is3_6 : ProfIs3 P6 pm := by
    rcases hpm_exact6 with ⟨_, h⟩ | ⟨_, h⟩
    · cases c <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)]
    · cases c <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  have hpm_mid6 : ProfMidAny P6 pm := by
    rcases hpm_is3_6 with (h | h) | (h | h)
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hnoIs12_6 : ¬ ∃ q, ProfIs1 P6 q ∨ ProfIs2 P6 q := fun ⟨q, hq⟩ => by
    have hqm : ProfMidAny P6 q := by
      rcases hq with ((h | h) | (h | h)) | ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have huniq : ∀ p1 p2, ProfMidAny P6 p1 → ProfMidAny P6 p2 → p1 = p2 := by
      by_contra h'
      exact hS6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
    have heq := huniq q pm hqm hpm_mid6; subst heq
    have hnoMix : ∀ c', ProfHasSysCnt P6 c' q → ¬ ProfHasSysCnt P6 (!c') q := fun c' hc hnc => by
      cases c'
      · exact hS6 (Or.inl ⟨q, Or.inl (Or.inr ⟨hc, hnc⟩)⟩)
      · exact hS6 (Or.inl ⟨q, Or.inl (Or.inr ⟨hnc, hc⟩)⟩)
    rcases hpm_is3_6 with (h3 | h3) | (h3 | h3) <;>
      rcases hq with ((h | h) | (h | h)) | ((h | h) | (h | h))
    all_goals
      first
      | (have := h3.1.symm.trans h.1; exact absurd this (by decide))
      | (have := h3.2.1.symm.trans h.2.1; exact absurd this (by decide))
      | (have := h3.2.2.1.symm.trans h.2.2.1; exact absurd this (by decide))
      | exact hnoMix false (Or.inl (by rw [h3.1]; decide))
          (Or.inl (by change 1 ≤ (P6.getS q (shA1 M true)).val; rw [h.1]; decide))
      | exact hnoMix true (Or.inl (by rw [h3.1]; decide))
          (Or.inl (by change 1 ≤ (P6.getS q (shA1 M false)).val; rw [h.1]; decide))
  have hE6 : ¬ ProfEError P6 := by
    have hnoL6 := addE_ctrl_not_localEErr hE5 (p := S.pC) (b := eAck) (by decide)
      (Or.inr (Or.inl hC5_5.1)) ⟨(fun h => by cases h), (fun h => by cases h),
        fun _ => hC5_5.1, (fun h => by cases h)⟩
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨_, hnom⟩ | ⟨_, ⟨q, hq⟩⟩ | ⟨_, h12⟩ | ⟨_, hnom⟩)
    · exact hnoL6 h1
    · exact hnoAct ⟨S.pC, Or.inr (Or.inl hC5_5.1), by
        rw [P5.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle5,
          P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1), getE_eq_of_leS hle3,
          P1.getE_addE, ite_eq_right (fun h => by cases h.2), getE_eq_of_leS hle1]
        exact hnotC8_0⟩
    · exact hnom ⟨pm, hpm_mid6⟩
    · exact hnoIs12_6 ⟨q, Or.inr hq⟩
    · exact hnoIs12_6 h12
    · exact hnom ⟨pm, hpm_mid6⟩
  -- Pure System step from `P6` (`C6` + `Is3`) forces `P7` (`S.pC` in `C7`, `pm` still `Is3`)!
  obtain ⟨h7, hpc7, hle7, _, hS7, hW7⟩ := pureSys_step hwin hpc6
  rw [hP6] at hle7
  set P7 := sharedProfile (.fin h7)
  have hE7 : ¬ ProfEError P7 := not_profEError_of_leS hE6 hS7 hle7
    (fun ⟨q, hq⟩ => False.elim (hnoIs12_6 ⟨q, Or.inr hq⟩))
    (fun _ => Or.inl ⟨pm, hpm_is3_6⟩)
  have hpm_exact7 : (M.trans[k].op = .inc c ∧ ProfINC3 P7 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfDEC3 P7 c pm) := by
    rcases hpm_exact6 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, (profMidInc_mono_of_leS hS7 hle7).2.2 h2⟩
    · exact Or.inr ⟨h1, (profMidDec_mono_of_leS hS7 hle7).2.2 h2⟩
  have hpm_mid7 : ProfMidAny P7 pm := profMidAny_mono_of_leS hS7 hle7 hpm_mid6
  have hk7 : 1 ≤ (P7.getS S.pC (M.numStates + k)).val :=
    le_trans (le_trans (le_trans hk1 (getS_le_of_leS hle3 S.pC _))
      (getS_le_of_leS hle5 S.pC _)) (getS_le_of_leS hle7 S.pC _)
  have hnotC8_7 : ¬ ProfC8 P7 S.pC := by
    rw [profC8_iff, getE_eq_of_leS hle7, P5.getE_addE, ite_eq_right (fun h => by cases h.2),
      getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
      getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
      getE_eq_of_leS hle1]
    exact hnotC8_0
  have hsf7 : 1 ≤ (P7.getS S.pC (shSFin M)).val := by
    have hea7 : 1 ≤ (P7.getE S.pC shEAck).val := by
      rw [getE_eq_of_leS hle7, P5.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
    by_contra hnsf
    have hAct7_eq : ∀ p, ProfActiveNonC7 P7 p → p = S.pC := fun p hp => by
      have huniq : ∀ p1 p2, ProfActiveNonC7 P7 p1 → ProfActiveNonC7 P7 p2 → p1 = p2 := by
        by_contra h'; exact hS7 (Or.inr (Or.inl h'))
      exact huniq p S.pC hp ⟨Or.inl (Or.inr ⟨k, hk, hk7⟩), hnsf⟩
    have hnoC7_7 : ¬ ∃ p, ProfC7 P7 p := fun ⟨p, hsf, hnef⟩ =>
      hS7 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p, hsf, hnef⟩, ⟨S.pC, ⟨k, hk, hk7⟩, hnsf⟩⟩))))
    have hnotH7 : ¬ ProfHalted P7 := fun ⟨p, hC2, _⟩ => by
      have := hAct7_eq p
        ⟨Or.inl (Or.inl hC2.1.1), fun hsf => hnoC7_7 ⟨p, hsf, not_c8_of_c2 hS7 hE7 hC2⟩⟩
      subst this; exact hC2.2 ⟨k, hk, hk7⟩
    have hET7 : ProfETurn P7 := by
      rcases hW7 with hE | hET | hH
      · exact False.elim (hE7 hE)
      · exact hET
      · exact False.elim (hnotH7 hH)
    rcases hET7 with ⟨p, h1⟩ | ⟨h7, _⟩ | ⟨p, h3, _⟩ | ⟨⟨p, h3, _⟩, _⟩ | ⟨⟨p, h5⟩, _⟩ | ⟨h7, _⟩
    · have := hAct7_eq p ⟨Or.inl (Or.inl h1.1), (profC1_getE_ctrl_zero hS7 hE7 h1).2.2.2.2.1⟩
      subst this; exact h1.2 (by
        rw [getE_eq_of_leS hle7, P5.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle1]; exact S.hC2.1.2)
    · exact hnoC7_7 h7
    · have := hAct7_eq p ⟨Or.inl (Or.inr h3.1), fun h => hnoC7_7 ⟨p, h, fun hef => by
        have hsa : 1 ≤ (P7.getS p (shSAck M)).val := by
          by_contra h'
          exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨h, Or.inl h'⟩)))))⟩)
        exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact h3.2 (by
        rw [getE_eq_of_leS hle7, P5.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega)
    · have := hAct7_eq p ⟨Or.inl (Or.inr h3.1), fun h => hnoC7_7 ⟨p, h, fun hef => by
        have hsa : 1 ≤ (P7.getS p (shSAck M)).val := by
          by_contra h'
          exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨h, Or.inl h'⟩)))))⟩)
        exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst this; exact h3.2 (by
        rw [getE_eq_of_leS hle7, P5.getE_addE, ite_eq_right (fun h => by cases h.2),
          getE_eq_of_leS hle5, P3.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1),
          getE_eq_of_leS hle3, P1.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega)
    · have := hAct7_eq p ⟨Or.inr (Or.inl h5.1), fun h =>
        hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inr h5.2⟩)))))⟩)⟩
      subst this; exact h5.2 hea7
    · exact hnoC7_7 h7
  have hpC7_7 : ProfC7 P7 S.pC := ⟨hsf7, hnotC8_7⟩
  have hAct7_eq : ∀ p, ProfActiveCtrl P7 p → p = S.pC := fun p ⟨hsc, hnc8⟩ => by
    by_cases hsf : 1 ≤ (P7.getS p (shSFin M)).val
    · have huniq7 : ∀ p1 p2, ProfC7 P7 p1 → ProfC7 P7 p2 → p1 = p2 := by
        by_contra h'; exact hS7 (Or.inr (Or.inr (Or.inl h')))
      exact huniq7 p S.pC ⟨hsf, hnc8⟩ hpC7_7
    · exfalso
      by_cases htr : ProfHasTr P7 p
      · exact hS7 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hpC7_7⟩, ⟨p, htr, hsf⟩⟩))))
      · have hst : ProfHasSt P7 p := by
          rcases hsc with (hst | htr') | (hsa | hsf')
          · exact hst
          · exact False.elim (htr htr')
          · exact False.elim (hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hsa, Or.inl htr⟩)))))⟩))
          · exact False.elim (hsf hsf')
        exact hS7 (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨⟨⟨S.pC, hpC7_7⟩, ⟨p, hst, htr⟩⟩, ⟨pm, hpm_mid7⟩⟩)))))
  -- Step 5: Env plays `b2_c` on `pm` → `P8` (`S.pC` in `C7`, `¬ MidAny`, exact `ONE` update),
  -- then apply `finish_handover`!
  let h8 := h7 ++ [.inr (b2c, .inr pm)]
  have hP8 : sharedProfile (.fin h8) = P7.addE pm b2c := sharedProfile_append_inr h7 b2c pm
  set P8 := P7.addE pm b2c
  have hpc8 : PrefixCompatible σ h8 := prefixCompatible_append_inr hpc7 (b2c, .inr pm)
  have hS8 : ¬ ProfSError P8 := not_profSError_of_leE hS7 (P7.leE_addE pm b2c)
  have hpm_final8 : (M.trans[k].op = .inc c ∧ ProfONE P8 c pm) ∨
      (M.trans[k].op = .dec c ∧ ProfCntState P8 c 2 2 2 2 pm) := by
    have hb1_eq : P8.getE pm (shB1 c) = P7.getE pm (shB1 c) := by
      rw [P7.getE_addE,
        ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, shB2_eq, b2c] at h <;> omega)]
    rcases hpm_exact7 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, h2.1, hb1_eq.trans h2.2.1, h2.2.2.1, ?_⟩
      rw [P7.getE_addE, ite_eq_left ⟨rfl, rfl⟩]
      have hz : (P7.cntE pm b2c).val = 0 := by
        have hlt : shB2 c < 8 := b2c.isLt
        have := congrArg Fin.val h2.2.2.2
        simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte] at this
        exact this
      exact Fin.ext (by simp [hz])
    · right; refine ⟨h1, h2.1, hb1_eq.trans h2.2.1, h2.2.2.1, ?_⟩
      rw [P7.getE_addE, ite_eq_left ⟨rfl, rfl⟩]
      have h1' : (P7.cntE pm b2c).val = 1 := by
        have hlt : shB2 c < 8 := b2c.isLt
        have := congrArg Fin.val h2.2.2.2
        simp only [SharedProfile.getE_eq, hlt, ↓reduceDIte] at this
        exact this
      exact Fin.ext (by simp [h1'])
  have hNoMid8 : ¬ ∃ q, ProfMidAny P8 q := fun ⟨q, hq⟩ => by
    have hq7 := profMidAny_back_of_leE hS7 (P7.leE_addE pm b2c) hq
    have huniq : ∀ p1 p2, ProfMidAny P7 p1 → ProfMidAny P7 p2 → p1 = p2 := by
      by_contra h'
      exact hS7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
    have heq := huniq q pm hq7 hpm_mid7; subst heq
    have hnoMix : ∀ c', ProfHasSysCnt P8 c' q → ¬ ProfHasSysCnt P8 (!c') q := fun c' hc hnc => by
      cases c'
      · exact hS8 (Or.inl ⟨q, Or.inl (Or.inr ⟨hc, hnc⟩)⟩)
      · exact hS8 (Or.inl ⟨q, Or.inl (Or.inr ⟨hnc, hc⟩)⟩)
    rcases hpm_final8 with ⟨_, hf⟩ | ⟨_, hf⟩ <;>
      rcases hq with ((h | h | h) | (h | h | h)) | ((h | h | h) | (h | h | h)) <;> cases c
    all_goals
      first
      | (have := hf.1.symm.trans h.1; exact absurd this (by decide))
      | (have := hf.2.1.symm.trans h.2.1; exact absurd this (by decide))
      | (have := hf.2.2.1.symm.trans h.2.2.1; exact absurd this (by decide))
      | (have := hf.2.2.2.symm.trans h.2.2.2; exact absurd this (by decide))
      | exact hnoMix false (Or.inl (by rw [hf.1]; decide))
          (Or.inl (by change 1 ≤ (P8.getS q (shA1 M true)).val; rw [h.1]; decide))
      | exact hnoMix true (Or.inl (by rw [hf.1]; decide))
          (Or.inl (by change 1 ≤ (P8.getS q (shA1 M false)).val; rw [h.1]; decide))
  have hE8 : ¬ ProfEError P8 := by
    have hnoL8 := addE_cnt_not_localEErr hE7 (c := c) (pm := pm) (b := b2c) (Or.inr rfl)
      (by rcases hpm_exact7 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Or.inl (by rw [h.1]; decide))
      ⟨(fun h => by cases c <;> dsimp [shB1_eq, shB2_eq, b2c] at h <;> omega),
        (fun _ => by
          rcases hpm_final8 with ⟨_, h⟩ | ⟨_, h⟩ <;>
            rw [← P7.getS_addE pm pm b2c, h.2.2.1, h.2.2.2])⟩
    have hnoC36_8 : ∀ p, ¬ ProfC3 P8 p ∧ ¬ ProfC4 P8 p ∧ ¬ ProfC5 P8 p ∧ ¬ ProfC6 P8 p :=
      fun p => by
      have h8E : ∀ x, x < 4 → P8.getE p x = P7.getE p x := fun x hx => by
        rw [P7.getE_addE,
          ite_eq_right (fun h => by cases c <;> dsimp [shB2_eq, b2c] at h <;> omega)]
      have htr_sf : ProfHasTr P7 p → 1 ≤ (P7.getS p (shSFin M)).val := fun htr => by
        by_contra hnsf
        exact hS7 (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨S.pC, hpC7_7⟩, ⟨p, htr, hnsf⟩⟩))))
      refine ⟨fun ⟨htr, hnetr⟩ => ?_, fun ⟨hetr, hnsa⟩ => ?_,
        fun ⟨hsa, hnea⟩ => ?_, fun ⟨hea, hnsf⟩ => ?_⟩
      · have hsf := htr_sf htr
        have hsa : 1 ≤ (P7.getS p (shSAck M)).val := by
          by_contra h'
          exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hsf, Or.inl h'⟩)))))⟩)
        exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hsa, Or.inr (by rwa [h8E shETr (by decide)] at hnetr)⟩)))))⟩)
      · have hetr7 : 1 ≤ (P7.getE p shETr).val := by rwa [h8E shETr (by decide)] at hetr
        have htr : ProfHasTr P7 p := by
          by_contra h'; exact hE7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inl ⟨hetr7, h'⟩)))⟩)
        exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨htr_sf htr, Or.inl hnsa⟩)))))⟩)
      · have htr : ProfHasTr P7 p := by
          by_contra h'
          exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hsa, Or.inl h'⟩)))))⟩)
        exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨htr_sf htr, Or.inr (by rwa [h8E shEAck (by decide)] at hnea)⟩)))))⟩)
      · have hea7 : 1 ≤ (P7.getE p shEAck).val := by rwa [h8E shEAck (by decide)] at hea
        have hsa : 1 ≤ (P7.getS p (shSAck M)).val := by
          by_contra h'
          exact hE7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hea7, h'⟩))))⟩)
        have htr : ProfHasTr P7 p := by
          by_contra h'
          exact hS7 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hsa, Or.inl h'⟩)))))⟩)
        exact hnsf (htr_sf htr)
    rintro (h1 | ⟨_, hnoAct⟩ | ⟨⟨p, hp, _⟩, _⟩ | ⟨⟨p, hp | hp⟩, _⟩ | ⟨⟨p, hp⟩, _⟩ |
        ⟨⟨p, hp | hp, _⟩, _⟩)
    · exact hnoL8 h1
    · exact hnoAct ⟨S.pC, Or.inr (Or.inr hpC7_7.1), by
        rw [P7.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1)]; exact hpC7_7.2⟩
    · exact (hnoC36_8 p).2.1 hp
    · exact (hnoC36_8 p).1 hp
    · exact (hnoC36_8 p).2.1 hp
    · exact (hnoC36_8 p).2.2.2 hp
    · exact (hnoC36_8 p).2.2.1 hp
    · exact (hnoC36_8 p).2.2.2 hp
  -- Track `ProfONE` between `P0` and `P8` for every `p ≠ pm` and for `pm`!
  have hONE8_ne : ∀ c' p, p ≠ pm → (ProfONE P8 c' p ↔ ProfONE P0 c' p) := fun c' p hne => by
    have hONE_step : ∀ {A B : SharedProfile M nSE} (hEA : ¬ ProfEError A) (hSB : ¬ ProfSError B)
        (hle : A.LeS B) (hmB : ProfMidAny B pm), ProfONE B c' p ↔ ProfONE A c' p := by
      intro A B hEA hSB hle hmB
      refine ⟨profONE_back_of_leS hEA hle, fun h => profONE_fwd_of_leS hSB hle h (fun hd => ?_)⟩
      have huniq : ∀ p1 p2, ProfMidAny B p1 → ProfMidAny B p2 → p1 = p2 := by
        by_contra h'
        exact hSB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))))
      exact hne (huniq p pm (by
        cases c' <;> [exact Or.inr (Or.inl (Or.inl hd)); exact Or.inr (Or.inr (Or.inl hd))])
        hmB)
    have hONE_addE : ∀ {A : SharedProfile M nSE} {q : Fin nSE} {b : Fin 8},
        (q ≠ p ∨ b.val < 4) → (ProfONE (A.addE q b) c' p ↔ ProfONE A c' p) := by
      intro A q b hok
      have hb1 : (A.addE q b).getE p (shB1 c') = A.getE p (shB1 c') := by
        rw [A.getE_addE, ite_eq_right (fun h => by
          rcases hok with hq | hb
          · exact hq h.1.symm
          · cases c' <;> dsimp [shB1_eq] at h <;> omega)]
      have hb2 : (A.addE q b).getE p (shB2 c') = A.getE p (shB2 c') := by
        rw [A.getE_addE, ite_eq_right (fun h => by
          rcases hok with hq | hb
          · exact hq h.1.symm
          · cases c' <;> dsimp [shB2_eq] at h <;> omega)]
      simp only [profCntState_iff, hb1, hb2]; rfl
    have hpm_mid3 := profMidAny_mono_of_leS hS3 hle3 hpm_mid2
    have hpm_mid5 := profMidAny_mono_of_leS hS5 hle5 hpm_mid4
    rw [hONE_addE (Or.inl hne.symm), hONE_step hE6 hS7 hle7 hpm_mid7,
      hONE_addE (Or.inr (by decide)), hONE_step hE4 hS5 hle5 hpm_mid5,
      hONE_addE (Or.inl hne.symm), hONE_step hE2 hS3 hle3 hpm_mid3,
      hONE_addE (Or.inr (by decide)), hONE1_ne c' p hne]
  have hpm_notONE8_other : ¬ ProfONE P8 (!c) pm := fun ho => by
    have hsc_c : ProfHasSysCnt P8 c pm := by
      rcases hpm_final8 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Or.inl (by rw [h.1]; decide)
    cases c
    · exact hS8 (Or.inl ⟨pm, Or.inl (Or.inr
        ⟨hsc_c, Or.inl (by change 1 ≤ (P8.getS pm (shA1 M !false)).val; rw [ho.1]; decide)⟩)⟩)
    · exact hS8 (Or.inl ⟨pm, Or.inl (Or.inr
        ⟨Or.inl (by change 1 ≤ (P8.getS pm (shA1 M !true)).val; rw [ho.1]; decide), hsc_c⟩)⟩)
  have hONE8_other :
      Finset.univ.filter (ProfONE P8 (!c)) = Finset.univ.filter (ProfONE P0 (!c)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : p = pm
    · subst hp; exact iff_of_false hpm_notONE8_other hpm_notONE0_other
    · exact hONE8_ne (!c) p hp
  have hReach8 : Relation.ReflTransGen (fun x y => ∃ t, MinskyStep M t x y) (M.initState, 0, 0)
      (M.trans[k].dst, (Finset.univ.filter (ProfONE P8 false)).card,
        (Finset.univ.filter (ProfONE P8 true)).card) := by
    rcases hpm_final8 with ⟨hinc_op, hpm_one8⟩ | ⟨hdec_op, hpm_two8⟩
    · have hpm_notONE0 : ¬ ProfONE P0 c pm := by
        rcases hpm_exact with ⟨_, hinc1⟩ | ⟨hdec', _⟩
        · intro ho0; have hb1 := (getE_eq_of_leS hle1 pm (shB1 c)).symm.trans hinc1.2.1
          have := ho0.2.1.symm.trans hb1; exact absurd this (by decide)
        · rw [hinc_op] at hdec'; cases hdec'
      have hset : Finset.univ.filter (ProfONE P8 c) =
          insert pm (Finset.univ.filter (ProfONE P0 c)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hp : p = pm
        · subst hp; simp [hpm_one8]
        · simp [hp, hONE8_ne c p hp]
      have hcard : (Finset.univ.filter (ProfONE P8 c)).card =
          (Finset.univ.filter (ProfONE P0 c)).card + 1 := by
        rw [hset, Finset.card_insert_of_notMem (by simp [hpm_notONE0])]
      refine S.hReach.tail ⟨M.trans[k], (minskyStep_iff _ _ _ _).mpr
        ⟨List.getElem_mem hk, htr_src.symm, rfl, ?_⟩⟩
      rw [hinc_op]; cases c
      · exact ⟨hcard, by simpa using congrArg Finset.card hONE8_other⟩
      · exact ⟨by simpa using congrArg Finset.card hONE8_other, hcard⟩
    · have hpm_one0 : ProfONE P0 c pm := by
        rcases hpm_exact with ⟨hinc', _⟩ | ⟨_, hdec1⟩
        · rw [hdec_op] at hinc'; cases hinc'
        · obtain ⟨he1, _, he3, _⟩ := localECnt_of_not_eErr S.hE c pm
          have hb1 : P0.getE pm (shB1 c) = 1 :=
            (getE_eq_of_leS hle1 pm (shB1 c)).symm.trans hdec1.2.1
          have hb2 : P0.getE pm (shB2 c) = 1 :=
            (getE_eq_of_leS hle1 pm (shB2 c)).symm.trans hdec1.2.2.2
          have ha1_ge : 1 ≤ (P0.getS pm (shA1 M c)).val := he1 (by rw [hb1]; decide)
          have ha2_ge : 1 ≤ (P0.getS pm (shA2 M c)).val := he3 (by rw [hb2]; decide)
          have ha2_le : (P0.getS pm (shA2 M c)).val ≤ 1 := by
            have hle' := getS_le_of_leS hle1 pm (shA2 M c)
            rw [hdec1.2.2.1] at hle'
            exact hle'
          have ha2_eq : P0.getS pm (shA2 M c) = 1 := Fin.ext (by
            change (P0.getS pm (shA2 M c)).val = 1; omega)
          have ha1_lt : (P0.getS pm (shA1 M c)).val < 3 := (P0.getS pm (shA1 M c)).isLt
          have ha1_eq : P0.getS pm (shA1 M c) = 1 := Fin.ext (by
            change (P0.getS pm (shA1 M c)).val = 1
            by_contra hne
            have h2 : P0.getS pm (shA1 M c) = 2 := Fin.ext (by
              change (P0.getS pm (shA1 M c)).val = 2; omega)
            apply S.hNoMid; refine ⟨pm, ?_⟩
            cases c
            · exact Or.inr (Or.inl (Or.inl ⟨h2, hb1, ha2_eq, hb2⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨h2, hb1, ha2_eq, hb2⟩)))
          exact ⟨ha1_eq, hb1, ha2_eq, hb2⟩
      have hpm_notONE8 : ¬ ProfONE P8 c pm := fun ho => by
        have := hpm_two8.1.symm.trans ho.1; exact absurd this (by decide)
      have hset : Finset.univ.filter (ProfONE P0 c) =
          insert pm (Finset.univ.filter (ProfONE P8 c)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hp : p = pm
        · subst hp; simp [hpm_one0]
        · simp [hp, hONE8_ne c p hp]
      have hcard : (Finset.univ.filter (ProfONE P0 c)).card =
          (Finset.univ.filter (ProfONE P8 c)).card + 1 := by
        rw [hset, Finset.card_insert_of_notMem (by simp [hpm_notONE8])]
      refine S.hReach.tail ⟨M.trans[k], (minskyStep_iff _ _ _ _).mpr
        ⟨List.getElem_mem hk, htr_src.symm, rfl, ?_⟩⟩
      rw [hdec_op]; cases c
      · exact ⟨hcard, by simpa using congrArg Finset.card hONE8_other⟩
      · exact ⟨by simpa using (congrArg Finset.card hONE8_other).symm, hcard⟩
  have hC8_8 : ∀ p, ProfC8 P8 p ↔ ProfC8 P0 p := fun p => by
    have : P8.getE p shEFin = P0.getE p shEFin := by
      rw [P7.getE_addE,
        ite_eq_right (fun h => by cases c <;> dsimp [shB2_eq, b2c, shEFin_eq] at h <;> omega),
        getE_eq_of_leS hle7, P5.getE_addE, ite_eq_right (fun h => by cases h.2),
        getE_eq_of_leS hle5, P3.getE_addE,
        ite_eq_right (fun h => by cases c <;> dsimp [shB1_eq, b1c, shEFin_eq] at h <;> omega),
        getE_eq_of_leS hle3, P1.getE_addE, ite_eq_right (fun h => by cases h.2),
        getE_eq_of_leS hle1]
    rw [profC8_iff, profC8_iff, this]
  exact shared_finish_handover hNoHalt hwin S hk hdst_lt hnotC8_0 h8 hpc8
    (by rwa [hP8]) (by rwa [hP8])
    (by
      rw [hP8]
      exact ⟨hpC7_7.1, by
        rw [P7.getE_addE, ite_eq_right (fun h => hpm_ne_pC.symm h.1)]
        exact hpC7_7.2⟩)
    (by rwa [hP8])
    (fun p hp => hAct7_eq p ⟨by rw [hP8] at hp; exact hp.1, fun h => by
      rw [hP8] at hp
      exact hp.2 (le_trans h (P7.getE_le_of_leE (P7.leE_addE pm b2c) p shEFin))⟩)
    (fun p => by rw [hP8]; exact hC8_8 p)
    (by rwa [hP8]) (by rwa [hP8])

private lemma sim_step {M : MinskyMachine} (hM : M.Valid) (hNoHalt : ¬ M.Halts) {nSE : ℕ}
    {σ : Strategy (shAS M) 8 0 0 nSE} (hwin : IsWinning σ (phiShared M))
    {r : ℕ} (S : SimState M nSE σ r) : Nonempty (SimState M nSE σ (r + 1)) := by
  classical
  have hMv := (MinskyMachine.valid_iff M).mp hM
  set P0 := sharedProfile (.fin S.hist)
  have hnotC8_0 : ¬ ProfC8 P0 S.pC := not_c8_of_c2 S.hS S.hE S.hC2
  -- Helper: unique active process means every `p ≠ S.pC` has `ProfC8` or `¬ ProfHasSysCtrl`!
  have hnoCtrl_ne : ∀ p, p ≠ S.pC → ¬ ProfC8 P0 p → ¬ ProfHasSysCtrl P0 p := fun p hne hnc8 hsc =>
    hne (S.hAct p ⟨hsc, hnc8⟩)
  have hnoE_ne : ∀ p, p ≠ S.pC → ¬ ProfC8 P0 p →
      ¬ 1 ≤ (P0.getE p shESt).val ∧ ¬ 1 ≤ (P0.getE p shETr).val ∧
      ¬ 1 ≤ (P0.getE p shEAck).val ∧ ¬ 1 ≤ (P0.getE p shEFin).val := fun p hne hnc8 => by
    have hnc := hnoCtrl_ne p hne hnc8
    have hloc := fun h : ProfLocalEErr P0 p => S.hE (Or.inl ⟨p, h⟩)
    exact ⟨fun h => hloc (Or.inl (Or.inl (Or.inl ⟨Or.inl (Or.inl h), hnc⟩))),
      fun h => hloc (Or.inl (Or.inl (Or.inl ⟨Or.inl (Or.inr h), hnc⟩))),
      fun h => hloc (Or.inl (Or.inl (Or.inl ⟨Or.inr (Or.inl h), hnc⟩))),
      hnc8⟩
  have hC2_E0 : ¬ 1 ≤ (P0.getE S.pC shETr).val ∧ ¬ 1 ≤ (P0.getE S.pC shEAck).val ∧
      ¬ 1 ≤ (P0.getE S.pC shEFin).val ∧ ¬ 1 ≤ (P0.getS S.pC (shSAck M)).val ∧
      ¬ 1 ≤ (P0.getS S.pC (shSFin M)).val := by
    have hnetr : ¬ 1 ≤ (P0.getE S.pC shETr).val := fun h =>
      S.hE (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inl ⟨h, S.hC2.2⟩)))⟩)
    have hnsa : ¬ 1 ≤ (P0.getS S.pC (shSAck M)).val := fun h =>
      S.hS (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, Or.inl S.hC2.2⟩)))))⟩)
    have hnea : ¬ 1 ≤ (P0.getE S.pC shEAck).val := fun h =>
      S.hE (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h, hnsa⟩))))⟩)
    have hnsf : ¬ 1 ≤ (P0.getS S.pC (shSFin M)).val := fun h =>
      S.hS (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inl hnsa⟩)))))⟩)
    exact ⟨hnetr, hnea, hnotC8_0, hnsa, hnsf⟩
  -- Step 1: pure System run from `S.hist` forces `S.pC` to `C3(k)` with `M.trans[k].src = S.q`!
  obtain ⟨h1, hpc1, hle1, _, hS1, hW1⟩ := pureSys_step hwin S.hpc
  set P1 := sharedProfile (.fin h1)
  have hE1 : ¬ ProfEError P1 := not_profEError_of_leS S.hE hS1 hle1
    (fun ⟨q, hq⟩ => False.elim (S.hNoMid ⟨q, by
      rcases hq with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
    (fun ⟨p, hea, hnsf⟩ => by
      exfalso
      by_cases hp : p = S.pC
      · subst hp; exact hC2_E0.2.1 hea
      · by_cases hc8 : ProfC8 P0 p
        · have hsf : 1 ≤ (P0.getS p (shSFin M)).val := by
            by_contra h'
            exact S.hE (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hc8, h'⟩))))⟩)
          exact hnsf hsf
        · exact (hnoE_ne p hp hc8).2.2.1 hea)
  have hnoC7_1 : ¬ ∃ p, ProfC7 P1 p := by
    rintro ⟨p, hsf, hnef⟩
    have hea1 : 1 ≤ (P1.getE p shEAck).val := by
      by_contra h
      exact hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr h⟩)))))⟩)
    have hea0 : 1 ≤ (P0.getE p shEAck).val := by rwa [getE_eq_of_leS hle1] at hea1
    have hnef0 : ¬ 1 ≤ (P0.getE p shEFin).val := by rwa [getE_eq_of_leS hle1] at hnef
    by_cases hp : p = S.pC
    · subst hp; exact hC2_E0.2.1 hea0
    · exact (hnoE_ne p hp hnef0).2.2.1 hea0
  have hAct1_eq : ∀ p, ProfActiveNonC7 P1 p → p = S.pC := by
    intro p hp
    have huniq : ∀ p1 p2, ProfActiveNonC7 P1 p1 → ProfActiveNonC7 P1 p2 → p1 = p2 := by
      by_contra h; exact hS1 (Or.inr (Or.inl h))
    have hnsf : ¬ 1 ≤ (P1.getS S.pC (shSFin M)).val := fun hsf =>
      hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hsf, Or.inr (by rw [getE_eq_of_leS hle1]; exact hC2_E0.2.1)⟩)))))⟩)
    have hSC : ProfHasSysCtrl P1 S.pC :=
      Or.inl (Or.inl ⟨S.q, S.hqlt, le_trans S.hSt (getS_le_of_leS hle1 S.pC S.q)⟩)
    exact huniq p S.pC hp ⟨hSC, hnsf⟩
  have hnotH1 : ¬ ProfHalted P1 := by
    rintro ⟨p, hC2, hhlt⟩
    have hpeq : p = S.pC := hAct1_eq p ⟨Or.inl (Or.inl hC2.1.1), fun hsf =>
      hnoC7_1 ⟨p, hsf, not_c8_of_c2 hS1 hE1 hC2⟩⟩
    subst hpeq
    have hq1 : 1 ≤ (P1.getS S.pC S.q).val := le_trans S.hSt (getS_le_of_leS hle1 S.pC S.q)
    exact S.hqne (by
      by_contra hne
      exact hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inl ⟨S.q, S.hqlt, M.haltState, hMv.2.1,
        hne, hq1, hhlt⟩))⟩))
  have hET1 : ProfETurn P1 := by
    rcases hW1 with hE | hET | hH
    · exact False.elim (hE1 hE)
    · exact hET
    · exact False.elim (hnotH1 hH)
  have hC3_1 : ProfC3 P1 S.pC ∧
      (ProfHasTrZero P1 S.pC ∨ (ProfHasTrIncDec P1 S.pC ∧ ∃ pm, ProfIs1 P1 pm)) := by
    have hnoC1 : ¬ ∃ p, ProfC1 P1 p := fun ⟨p, hp⟩ => by
      have hp_eq := hAct1_eq p ⟨Or.inl (Or.inl hp.1), (profC1_getE_ctrl_zero hS1 hE1 hp).2.2.2.2.1⟩
      subst hp_eq
      exact hp.2 (by rw [getE_eq_of_leS hle1]; exact S.hC2.1.2)
    have hnoC5 : ¬ ∃ p, ProfC5 P1 p := fun ⟨p, hsa, hnea⟩ => by
      have hp_eq := hAct1_eq p ⟨Or.inr (Or.inl hsa), fun hsf =>
        hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr hnea⟩)))))⟩)⟩
      subst hp_eq
      exact hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hsa, Or.inr (by rw [getE_eq_of_leS hle1]; exact hC2_E0.1)⟩)))))⟩)
    rcases hET1 with h1 | ⟨h7, _⟩ | ⟨p, h3, hz⟩ | ⟨⟨p, h3, hid⟩, his1⟩ | ⟨h5, _⟩ | ⟨h7, _⟩
    · exact False.elim (hnoC1 h1)
    · exact False.elim (hnoC7_1 h7)
    · have hpeq := hAct1_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_1 ⟨p, hsf, fun hef => by
        have hsa : 1 ≤ (P1.getS p (shSAck M)).val := by
          by_contra h
          exact hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hsf, Or.inl h⟩)))))⟩)
        exact hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst hpeq; exact ⟨h3, Or.inl hz⟩
    · have hpeq := hAct1_eq p ⟨Or.inl (Or.inr h3.1), fun hsf => hnoC7_1 ⟨p, hsf, fun hef => by
        have hsa : 1 ≤ (P1.getS p (shSAck M)).val := by
          by_contra h
          exact hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨hsf, Or.inl h⟩)))))⟩)
        exact hS1 (Or.inl ⟨p, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hsa, Or.inr h3.2⟩)))))⟩)⟩⟩
      subst hpeq; exact ⟨h3, Or.inr ⟨hid, his1⟩⟩
    · exact False.elim (hnoC5 h5)
    · exact False.elim (hnoC7_1 h7)
  obtain ⟨k, hk, hk1⟩ := hC3_1.1.1
  have htr_src : M.trans[k].src = S.q := by
    have hsrc1 : 1 ≤ (P1.getS S.pC M.trans[k].src).val := by
      by_contra h
      exact hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨k, hk, hk1, Or.inl h⟩))))⟩)
    have hq1 : 1 ≤ (P1.getS S.pC S.q).val := le_trans S.hSt (getS_le_of_leS hle1 S.pC S.q)
    have hsrclt := (hMv.2.2.2 M.trans[k] (List.getElem_mem hk)).1
    by_contra hne
    exact hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inl ⟨M.trans[k].src, hsrclt, S.q, S.hqlt,
      hne, hsrc1, hq1⟩))⟩)
  have hdst_lt : M.trans[k].dst < M.numStates :=
    (hMv.2.2.2 M.trans[k] (List.getElem_mem hk)).2.1
  have htr_uniq : ∀ k' < M.trans.length, 1 ≤ (P1.getS S.pC (M.numStates + k')).val → k' = k := by
    intro k' hk' hk'1
    by_contra hne
    exact hS1 (Or.inl ⟨S.pC, Or.inr (Or.inl (Or.inr (Or.inl ⟨k', hk', k, hk, hne, hk'1, hk1⟩)))⟩)
  cases hop : M.trans[k].op with
  | zero c =>
    exact shared_sim_step_zero hNoHalt hwin S hnotC8_0 hnoE_ne hC2_E0 h1 hpc1 hle1 hS1 hE1
      hAct1_eq hk hk1 htr_src hdst_lt htr_uniq hop
  | inc c =>
    exact shared_sim_step_incdec hNoHalt hwin S hnotC8_0 hnoE_ne hC2_E0 h1 hpc1 hle1 hS1 hE1
      hC3_1 hk hk1 htr_src hdst_lt htr_uniq (Or.inl hop)
  | dec c =>
    exact shared_sim_step_incdec hNoHalt hwin S hnotC8_0 hnoE_ne hC2_E0 h1 hpc1 hle1 hS1 hE1
      hC3_1 hk hk1 htr_src hdst_lt htr_uniq (Or.inr hop)

private lemma shared_reverse (M : MinskyMachine) (hM : M.Valid) {nSE : ℕ}
    (hwin : HasSharedWin (shAS M) 8 nSE (phiShared M)) : M.Halts := by
  classical
  by_contra hNoHalt
  rw [hasSharedWin_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  have hex : ∀ r : ℕ, Nonempty (SimState M nSE σ r) := fun r => by
    induction r with
    | zero => exact sim_init hM hσ
    | succ r ih => exact ih.elim (sim_step hM hNoHalt hσ)
  obtain ⟨S⟩ := hex nSE
  have hnc8 : ¬ ProfC8 (sharedProfile (.fin S.hist)) S.pC := not_c8_of_c2 S.hS S.hE S.hC2
  have hcard_ins : (insert S.pC (Finset.univ.filter (ProfC8 (sharedProfile (.fin S.hist))))).card =
      nSE + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hnc8]), S.hCard8]
  have hle : (insert S.pC (Finset.univ.filter (ProfC8 (sharedProfile (.fin S.hist))))).card ≤
      Fintype.card (Fin nSE) := Finset.card_le_univ _
  rw [hcard_ins, Fintype.card_fin] at hle
  omega

/-! ### Theorem 5 and Table 1 corollaries -/

public section

/-- **Theorem 5** (`th:twomixed`, `main.tex:854-857`): `SharedSynth(FO^2[~])` is undecidable. -/
theorem theorem_sharedSynth_FOtwoeq_undecidable :
    ¬ ComputablePred (SharedSynth IsFOtwoeq) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redShared fun M hM => ?_
  rw [sharedSynth_iff]
  constructor
  · intro hH
    exact ⟨redShared_isFOtwoeq M hM, shared_forward M hM hH⟩
  · rintro ⟨_, nSE, hwin⟩
    exact shared_reverse M hM hwin

/-- Table 1 corollary (`main.tex:573`): `SharedSynth(FO[~])` is undecidable. -/
theorem theorem_sharedSynth_FOeq_undecidable :
    ¬ ComputablePred (SharedSynth IsFOeq) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redShared fun M hM => ?_
  rw [sharedSynth_iff]
  constructor
  · intro hH
    exact ⟨(redShared_isFOtwoeq M hM).toFOeq, shared_forward M hM hH⟩
  · rintro ⟨_, nSE, hwin⟩
    exact shared_reverse M hM hwin

/-- Table 1 corollary (`main.tex:574`): `SharedSynth(FO^2[~, <])` is undecidable. -/
theorem theorem_sharedSynth_FOtwoeqord_undecidable :
    ¬ ComputablePred (SharedSynth IsFOtwoeqord) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redShared fun M hM => ?_
  rw [sharedSynth_iff]
  constructor
  · intro hH
    exact ⟨(redShared_isFOtwoeq M hM).toFOtwoeqord, shared_forward M hM hH⟩
  · rintro ⟨_, nSE, hwin⟩
    exact shared_reverse M hM hwin

/-- Table 1 corollary (`main.tex:575`): `SharedSynth(FO^2[~, +1])` is undecidable. -/
theorem theorem_sharedSynth_FOtwoeqplusone_undecidable :
    ¬ ComputablePred (SharedSynth IsFOtwoeqplusone) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redShared fun M hM => ?_
  rw [sharedSynth_iff]
  constructor
  · intro hH
    exact ⟨(redShared_isFOtwoeq M hM).toFOtwoeqplusone, shared_forward M hM hH⟩
  · rintro ⟨_, nSE, hwin⟩
    exact shared_reverse M hM hwin

/-- Table 1 corollary (`main.tex:576`): `SharedSynth(FO^2[~, <, +1])` is undecidable. -/
theorem theorem_sharedSynth_FOtwoall_undecidable :
    ¬ ComputablePred (SharedSynth IsFOtwoall) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redShared fun M hM => ?_
  rw [sharedSynth_iff]
  constructor
  · intro hH
    exact ⟨(redShared_isFOtwoeq M hM).toFOtwoeqord.toFOtwoall, shared_forward M hM hH⟩
  · rintro ⟨_, nSE, hwin⟩
    exact shared_reverse M hM hwin

/-! ### Non-degenerate witnesses and small-cardinality non-monotonicity (`main.tex:590`) -/

/-- Non-degenerate positive witness: `∃ x, ℙ_SE(x)` is in `FO^2[~]` and is winnable in the
shared-process synthesis game (`nSE = 1`). -/
theorem sharedSynth_witness_pos :
    SharedSynth IsFOtwoeq ((1, 1), RawFormula.ex 0 (fProcSE 0)) := by
  rw [sharedSynth_iff]
  refine ⟨?_, 1, ?_⟩
  · exact InFrag.toIsFOtwoeq (.ex (by omega) (.procSE (by omega) (by simp)))
  · rw [hasSharedWin_iff]; refine ⟨fun _ => none, ?_⟩
    rw [isWinning_iff]; intro w _ _
    exact (realize_hasSharedProc_gen w).mpr (by decide)

/-- Non-degenerate negative witness: `⊥` is in `FO^2[~]` and has no shared-process winning
strategy. -/
theorem sharedSynth_witness_neg :
    ¬ SharedSynth IsFOtwoeq ((1, 1), RawFormula.falsum) := by
  rw [sharedSynth_iff]
  rintro ⟨_, nSE, hwin⟩
  rw [hasSharedWin_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  obtain ⟨w, hcomp, hfair, _⟩ := extendPureSys σ [] (prefixCompatible_nil σ)
  have hmod := isWinning_iff.mp hσ w hcomp hfair
  rw [DataWord.models_iff, realizeOpt_falsum] at hmod
  exact hmod

/-- Small-cardinality non-monotonicity remark (`main.tex:590`): there exists an `FO^2[~]`
sentence (`∃ x, ℙ_E(x)`) where Environment wins when `nE = 0` (`¬ HasPartWin ... nS 0 φ`) but
System wins as soon as `nE ≥ 1` (`HasPartWin ... nS nE φ`). -/
theorem env_small_cardinality_nonmonotone :
    ∃ (aS aE : ℕ) (φ : RawFormula), IsFOtwoeq aS aE φ ∧
      (∀ nS : ℕ, ¬ HasPartWin aS aE nS 0 φ) ∧
      (∀ nS nE : ℕ, 1 ≤ nE → HasPartWin aS aE nS nE φ) := by
  refine ⟨1, 1, RawFormula.ex 0 (fProcE 0), ?_, ?_, ?_⟩
  · exact InFrag.toIsFOtwoeq (.ex (by omega) (.procE (by omega) (by simp)))
  · intro nS hwin
    rw [hasPartWin_iff] at hwin
    obtain ⟨σ, hσ⟩ := hwin
    obtain ⟨w, hcomp, hfair, _⟩ := extendPureSys σ [] (prefixCompatible_nil σ)
    have hmod := isWinning_iff.mp hσ w hcomp hfair
    have hpos := (realize_hasEnvProc_gen w).mp hmod
    omega
  · intro nS nE hnE
    rw [hasPartWin_iff]; refine ⟨fun _ => none, ?_⟩
    rw [isWinning_iff]; intro w _ _
    exact (realize_hasEnvProc_gen w).mpr (by omega)

end

end Papers.arxiv_2307_04499
