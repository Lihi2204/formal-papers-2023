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
public import Papers.arxiv_2307_04499.UndecSharedDef
public import Papers.arxiv_2307_04499.UndecSharedProf
import Papers.arxiv_2307_04499.UndecCommon
import Papers.arxiv_2307_04499.UndecSharedMono
import Papers.arxiv_2307_04499.UndecSharedFwdBase
import Papers.arxiv_2307_04499.UndecSharedFwdStep

/-!
# Forward Direction for `SharedSynth(FO^2[~])` (Theorem 5)

This module proves the forward direction of Theorem 5 (`shared_forward`): if a valid two-counter
Minsky machine `M` halts, then System has a shared-process winning strategy for `phiShared M`.

## Main results

* `Papers.arxiv_2307_04499.shared_forward`: `M.Valid → M.Halts → ∃ nSE, HasSharedWin ...`.
-/

namespace Papers.arxiv_2307_04499

/-- Counter-process case of `isHonest_stepE`. -/
private theorem isHonest_stepE_cnt {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph c u b}, S.IsHonest P r ph →
    (∃ r' ph', S.IsHonest (P.addE (S.cntP c u) b) r' ph') ∨
    ProfEError (P.addE (S.cntP c u) b) := by
  intro P r ph c u b hhon
  have ⟨hpv, hctrl, hcnt⟩ := hhon
  have hE_self : 1 ≤ ((P.addE (S.cntP c u) b).getE (S.cntP c u) b.val).val := by
    rw [P.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
  have hch := hcnt c u
  have hnc := atCntStage_no_ctrl hch
  -- Case 1: `b` is not `shB1 c` or `shB2 c` → `LocalEMix`!
  by_cases hbm : b.val ≠ shB1 c ∧ b.val ≠ shB2 c
  · right; left; refine ⟨S.cntP c u, Or.inl ?_⟩
    by_cases hb4 : b.val < 4
    · left; left; refine ⟨?_, hnc.2.2.1⟩
      have : b.val = shESt ∨ b.val = shETr ∨ b.val = shEAck ∨ b.val = shEFin := by
        dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq]; omega
      rcases this with hb | hb | hb | hb
      · exact Or.inl (Or.inl (by rw [← hb]; exact hE_self))
      · exact Or.inl (Or.inr (by rw [← hb]; exact hE_self))
      · exact Or.inr (Or.inl (by rw [← hb]; exact hE_self))
      · exact Or.inr (Or.inr (by rw [← hb]; exact hE_self))
    · have hb_other : b.val = shB1 (!c) ∨ b.val = shB2 (!c) := by
        have := b.isLt; cases c <;> dsimp [shB1_eq, shB2_eq] at hbm ⊢ <;> omega
      cases c <;> simp only [Bool.not_false, Bool.not_true] at hb_other
      · right; refine ⟨?_, hnc.2.2.2.2.1⟩
        rcases hb_other with hb | hb
        · exact Or.inl (by rw [← hb]; exact hE_self)
        · exact Or.inr (by rw [← hb]; exact hE_self)
      · left; right; refine ⟨?_, hnc.2.2.2.2.1⟩
        rcases hb_other with hb | hb
        · exact Or.inl (by rw [← hb]; exact hE_self)
        · exact Or.inr (by rw [← hb]; exact hE_self)
  · -- `b.val = shB1 c ∨ b.val = shB2 c`.
    have hbc : b.val = shB1 c ∨ b.val = shB2 c := by
      by_contra h; exact hbm ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
    -- If `(P.cntE (cntP c u) b).val = 2`, then `addE` is a complete no-op!
    by_cases hmax : (P.cntE (S.cntP c u) b).val = 2
    · left; refine ⟨r, ph, ?_⟩
      have heq : P.addE (S.cntP c u) b = P := P.addE_eq_self_of_eq_two hmax
      rw [heq]; exact hhon
    · -- Strict increase of `b1_c` or `b2_c` on `cntP c u`!
      have hlocCnt : ∀ (hbad : (1 ≤ ((P.addE (S.cntP c u) b).getE (S.cntP c u) (shB1 c)).val ∧
          ¬ 1 ≤ (P.getS (S.cntP c u) (shA1 M c)).val) ∨
          (2 ≤ ((P.addE (S.cntP c u) b).getE (S.cntP c u) (shB1 c)).val ∧
          ¬ 2 ≤ (P.getS (S.cntP c u) (shA1 M c)).val) ∨
          (1 ≤ ((P.addE (S.cntP c u) b).getE (S.cntP c u) (shB2 c)).val ∧
          ¬ 1 ≤ (P.getS (S.cntP c u) (shA2 M c)).val) ∨
          (2 ≤ ((P.addE (S.cntP c u) b).getE (S.cntP c u) (shB2 c)).val ∧
          ¬ 2 ≤ (P.getS (S.cntP c u) (shA2 M c)).val)),
          ProfEError (P.addE (S.cntP c u) b) := fun hbad => by
        left; refine ⟨S.cntP c u, ?_⟩
        cases c
        · exact Or.inr (Or.inr (Or.inl hbad))
        · exact Or.inr (Or.inr (Or.inr hbad))
      have hge2_of_1 : ∀ {x : ℕ}, x = b.val → (P.getE (S.cntP c u) x).val = 1 →
          2 ≤ ((P.addE (S.cntP c u) b).getE (S.cntP c u) x).val := by
        intro x hx h1
        rw [P.getE_addE, ite_eq_left ⟨rfl, hx⟩]
        have hval : (P.cntE (S.cntP c u) b).val = 1 := by
          have := h1; rw [hx] at this
          simp only [SharedProfile.getE_eq, b.isLt, ↓reduceDIte] at this; exact this
        dsimp only; omega
      have hval := S.cntValid r ph c u
      rcases hval with hv | hv | hv | hv | hv | hv | hv | hv | hv
      · -- `(0,0,0,0)`: `b1` or `b2` violates `LocalECnt`!
        rw [hv] at hch; right; apply hlocCnt
        rcases hbc with hb | hb
        · left; exact ⟨(by rw [← hb]; exact hE_self), by rw [hch.1]; decide⟩
        · right; right; left; exact ⟨(by rw [← hb]; exact hE_self), by rw [hch.2.2.1]; decide⟩
      · -- `(1,0,0,0)` (`INC1`): `b2` violates `LocalECnt`; `b1` is legal at `c5_1` else Clause 4!
        rw [hv] at hch
        rcases hbc with hb | hb
        · have hma : ProfMidAny P (S.cntP c u) := by
            cases c
            · exact Or.inl (Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
            · exact Or.inl (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
          obtain ⟨hrl, c', hop, hpeq, hphm⟩ := S.mid_only hhon hma
          have hc_eq : c = c' := by
            by_contra hne; cases c <;> cases c'
            · exact absurd rfl hne
            · exact S.cnt_ne_cnt _ _ hpeq
            · exact S.cnt_ne_cnt _ _ hpeq.symm
            · exact absurd rfl hne
          subst hc_eq; have hu_eq : u = S.assign ⟨r, hrl⟩ := S.cnt_inj c _ _ hpeq; subst hu_eq
          have hts : S.ts[r].op = .inc c := by
            rcases hop with h | h
            · exact h
            · cases ph <;>
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, h, reduceCtorEq,
                  false_and, and_self, ↓reduceIte] at hv <;>
                cases hv
          have hph1 : ph = .c3_1 ∨ ph = .c4 ∨ ph = .c5_1 := by
            cases ph <;>
              simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, and_self,
                ↓reduceIte] at hv <;>
              first
              | exact Or.inl rfl
              | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr rfl)
              | cases hv
          have hinc2 : ProfINC2 (P.addE (S.cntP c (S.assign ⟨r, hrl⟩)) b) c (S.cntP c (S.assign ⟨r,
            hrl⟩)) := by
            refine ⟨hch.1, ?_, hch.2.2.1, ?_⟩
            · rw [P.getE_addE, ite_eq_left ⟨rfl, hb.symm⟩]
              have hz : (P.cntE (S.cntP c (S.assign ⟨r, hrl⟩)) b).val = 0 := by
                have := congrArg Fin.val hch.2.1
                rw [← hb] at this; simp only [SharedProfile.getE_eq, b.isLt,
                  ↓reduceDIte] at this; exact this
              exact Fin.ext (by simp [hz])
            · rw [P.getE_addE, ite_eq_right (by cases c <;> dsimp [shB1_eq,
              shB2_eq] at hb ⊢ <;> omega)]; exact hch.2.2.2.1
          rcases hph1 with rfl | rfl | rfl
          · -- `c3_1`: Clause 4 (`C3 ∧ Is2`)!
            right; right; right; right; left
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inl ⟨⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
              by rw [hcr.2.1, ite_eq_left (Or.inr rfl)]; decide⟩, by rw [hcr.2.2.2.1]; decide⟩⟩,
              ⟨S.cntP c (S.assign ⟨r, hrl⟩),
                by cases c <;> [exact Or.inl (Or.inl hinc2); exact Or.inl (Or.inr hinc2)]⟩⟩
          · -- `c4`: Clause 4 (`C4 ∧ Is2`)!
            right; right; right; right; left
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inr ⟨hcr.2.2.2.1,
              by rw [hcr.2.1, ite_eq_right (by
                  have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                  dsimp [shSAck_eq]; omega)]; decide⟩⟩,
              ⟨S.cntP c (S.assign ⟨r, hrl⟩),
                by cases c <;> [exact Or.inl (Or.inl hinc2); exact Or.inl (Or.inr hinc2)]⟩⟩
          · -- `c5_1`: Legal move to `c5_2`!
            left; refine ⟨r, .c5_2, ⟨hrl, by rw [hts]; trivial⟩, fun j => ?_, fun c' u' => ?_⟩
            · have hst : S.ctrlStage r .c5_2 j = S.ctrlStage r .c5_1 j := rfl
              rw [hst]; exact atCtrlStage_addE_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
            · by_cases heq : c' = c ∧ u' = S.assign ⟨r, hrl⟩
              · obtain ⟨rfl, rfl⟩ := heq
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, and_self,
                  ↓reduceIte]
                exact ⟨hinc2.1, hinc2.2.1, hinc2.2.2.1, hinc2.2.2.2, hch.2.2.2.2.1,
                  fun x hx1 hx2 => by
                    rw [P.getE_addE, ite_eq_right (fun h => hx1 (h.2.trans hb))]
                    exact hch.2.2.2.2.2 x hx1 hx2⟩
              · have htu : S.cntTuple r .c5_2 c' u' = S.cntTuple r .c5_1 c' u' := by
                  dsimp only [SharedRunSchedule.cntTuple_eq]; simp only [↓reduceDIte, hrl, hts]
                  have h1 : ¬ (c = c' ∧ u' = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
                  simp [h1]
                rw [htu]
                have hne : S.cntP c' u' ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
                  by_cases hcc : c' = c
                  · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
                  · cases c' <;> cases c
                    · exact absurd rfl hcc
                    · exact S.cnt_ne_cnt _ _ hp
                    · exact S.cnt_ne_cnt _ _ hp.symm
                    · exact absurd rfl hcc
                exact atCntStage_addE_ne hne (hcnt c' u')
        · right; apply hlocCnt; right; right; left; exact ⟨(by rw [← hb]; exact hE_self),
          by rw [hch.2.2.1]; decide⟩
      · -- `(1,1,0,0)` (`INC2`): `b1` → `b1=2, a1=1`; `b2` → `b2=1, a2=0` (`LocalECnt`)!
        rw [hv] at hch; right; apply hlocCnt
        rcases hbc with hb | hb
        · right; left; exact ⟨hge2_of_1 hb.symm (by rw [hch.2.1]; rfl), by rw [hch.1]; decide⟩
        · right; right; left; exact ⟨(by rw [← hb]; exact hE_self), by rw [hch.2.2.1]; decide⟩
      · -- `(1,1,1,0)` (`INC3`): `b1` → `LocalECnt`; `b2` → legal at `c7_3` else Clause 6!
        rw [hv] at hch
        rcases hbc with hb | hb
        · right; apply hlocCnt; right; left
          exact ⟨hge2_of_1 hb.symm (by rw [hch.2.1]; rfl), by rw [hch.1]; decide⟩
        · have hma : ProfMidAny P (S.cntP c u) := by
            cases c
            · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
          obtain ⟨hrl, c', hop, hpeq, _⟩ := S.mid_only hhon hma
          have hc_eq : c = c' := by
            by_contra hne; cases c <;> cases c'
            · exact absurd rfl hne
            · exact S.cnt_ne_cnt _ _ hpeq
            · exact S.cnt_ne_cnt _ _ hpeq.symm
            · exact absurd rfl hne
          subst hc_eq; have hu_eq : u = S.assign ⟨r, hrl⟩ := S.cnt_inj c _ _ hpeq; subst hu_eq
          have hts : S.ts[r].op = .inc c := by
            rcases hop with h | h
            · exact h
            · cases ph <;>
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, h, reduceCtorEq,
                  false_and, and_self, ↓reduceIte] at hv <;>
                cases hv
          have hph3 : ph = .c5_3 ∨ ph = .c6 ∨ ph = .c7_3 := by
            cases ph <;>
              simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, and_self,
                ↓reduceIte] at hv <;>
              first
              | exact Or.inl rfl
              | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr rfl)
              | cases hv
          have hone_at : AtCntStage (P.addE (S.cntP c (S.assign ⟨r, hrl⟩)) b) c
              (S.cntP c (S.assign ⟨r, hrl⟩)) (1, 1, 1, 1) := by
            refine ⟨hch.1, by
                rw [P.getE_addE,
                  ite_eq_right (by cases c <;> dsimp [shB1_eq, shB2_eq] at hb ⊢ <;> omega)]
                exact hch.2.1,
              hch.2.2.1, ?_, hch.2.2.2.2.1,
              fun x hx1 hx2 => by
                rw [P.getE_addE, ite_eq_right (fun h => hx2 (h.2.trans hb))]
                exact hch.2.2.2.2.2 x hx1 hx2⟩
            rw [P.getE_addE, ite_eq_left ⟨rfl, hb.symm⟩]
            have hz : (P.cntE (S.cntP c (S.assign ⟨r, hrl⟩)) b).val = 0 := by
              have := congrArg Fin.val hch.2.2.2.1
              rw [← hb] at this; simp only [SharedProfile.getE_eq, b.isLt,
                ↓reduceDIte] at this; exact this
            exact Fin.ext (by simp [hz])
          have hno_mid_new : ¬ ∃ q, ProfMidAny (P.addE (S.cntP c (S.assign ⟨r, hrl⟩)) b) q := by
            rintro ⟨q, hqm⟩
            have hqmP := profMidAny_back_of_leE (S.isHonest_not_sErr hhon) (P.leE_addE _ b) hqm
            obtain ⟨_, c2, hop2, rfl, _⟩ := S.mid_only hhon hqmP
            have hc2 : c2 = c := by
              rcases hop2 with h | h
              · rw [hts] at h; cases h; rfl
              · rw [hts] at h; cases h
            subst c2
            have hiff := atCntStage_mid_iff (c' := c) hone_at
            have hiff' := atCntStage_mid_iff (c' := !c) hone_at
            cases c <;>
              rcases hqm with ((h | h | h) | (h | h | h)) | ((h | h | h) | (h | h | h)) <;>
              first
              | (have := (hiff.1.mp h).2; simp at this)
              | (have := (hiff.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.2.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.2.2.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.2.2.2.2.mp h).2; simp at this)
              | exact absurd (hiff'.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.2.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.2.2.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.2.2.2.2.mp h).1 (by decide)
          rcases hph3 with rfl | rfl | rfl
          · -- `c5_3`: Clause 6 (`C5(IncDec) ∧ ¬MidAny`)!
            right; right; right; right; right; right
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inl ⟨by
                rw [hcr.2.1, ite_eq_left (Or.inr (Or.inr rfl))]; decide,
              by rw [hcr.2.2.2.2.1]; decide⟩, ?_⟩, hno_mid_new⟩
            have htro : ProfHasTrOp (P.addE _ b) (.inc c) (S.ctrlP ⟨r, by omega⟩) :=
              ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, hts],
                by rw [hcr.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide⟩
            cases c <;> [exact Or.inl (Or.inl htro); exact Or.inl (Or.inr htro)]
          · -- `c6`: Clause 6 (`C6(IncDec) ∧ ¬MidAny`)!
            right; right; right; right; right; right
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inr ⟨hcr.2.2.2.2.1,
              by rw [hcr.2.1, ite_eq_right (by
                  have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                  dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩, ?_⟩, hno_mid_new⟩
            have htro : ProfHasTrOp (P.addE _ b) (.inc c) (S.ctrlP ⟨r, by omega⟩) :=
              ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, hts],
                by rw [hcr.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide⟩
            cases c <;> [exact Or.inl (Or.inl htro); exact Or.inl (Or.inr htro)]
          · -- `c7_3`: Legal move to `c7_0`!
            left; refine ⟨r, .c7_0, hrl, fun j => ?_, fun c' u' => ?_⟩
            · have hst : S.ctrlStage r .c7_0 j = S.ctrlStage r .c7_3 j := rfl
              rw [hst]; exact atCtrlStage_addE_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
            · by_cases heq : c' = c ∧ u' = S.assign ⟨r, hrl⟩
              · obtain ⟨rfl, rfl⟩ := heq
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, and_self,
                  ↓reduceIte]
                exact hone_at
              · have htu : S.cntTuple r .c7_0 c' u' = S.cntTuple r .c7_3 c' u' := by
                  dsimp only [SharedRunSchedule.cntTuple_eq]; simp only [↓reduceDIte, hrl, hts]
                  have h1 : ¬ (c = c' ∧ u' = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
                  simp [h1]
                rw [htu]
                have hne : S.cntP c' u' ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
                  by_cases hcc : c' = c
                  · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
                  · cases c' <;> cases c
                    · exact absurd rfl hcc
                    · exact S.cnt_ne_cnt _ _ hp
                    · exact S.cnt_ne_cnt _ _ hp.symm
                    · exact absurd rfl hcc
                exact atCntStage_addE_ne hne (hcnt c' u')
      · -- `(1,1,1,1)` (`ONE`): `b1` → `b1=2, a1=1`; `b2` → `b2=2, a2=1` (`LocalECnt`)!
        rw [hv] at hch; right; apply hlocCnt
        rcases hbc with hb | hb
        · right; left; exact ⟨hge2_of_1 hb.symm (by rw [hch.2.1]; rfl), by rw [hch.1]; decide⟩
        · right; right; right
          exact ⟨hge2_of_1 hb.symm (by rw [hch.2.2.2.1]; rfl), by rw [hch.2.2.1]; decide⟩
      · -- `(2,1,1,1)` (`DEC1`): `b2` → `LocalECnt`; `b1` → legal at `c5_1` else Clause 4!
        rw [hv] at hch
        rcases hbc with hb | hb
        · have hma : ProfMidAny P (S.cntP c u) := by
            cases c
            · exact Or.inr (Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
          obtain ⟨hrl, c', hop, hpeq, _⟩ := S.mid_only hhon hma
          have hc_eq : c = c' := by
            by_contra hne; cases c <;> cases c'
            · exact absurd rfl hne
            · exact S.cnt_ne_cnt _ _ hpeq
            · exact S.cnt_ne_cnt _ _ hpeq.symm
            · exact absurd rfl hne
          subst hc_eq; have hu_eq : u = S.assign ⟨r, hrl⟩ := S.cnt_inj c _ _ hpeq; subst hu_eq
          have hts : S.ts[r].op = .dec c := by
            rcases hop with h | h
            · cases ph <;>
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, h, and_self,
                  ↓reduceIte] at hv <;>
                cases hv
            · exact h
          have hph1 : ph = .c3_1 ∨ ph = .c4 ∨ ph = .c5_1 := by
            cases ph <;>
              simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, reduceCtorEq,
                false_and, and_self, ↓reduceIte] at hv <;>
              first
              | exact Or.inl rfl
              | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr rfl)
              | cases hv
          have hdec2 : ProfDEC2 (P.addE (S.cntP c (S.assign ⟨r, hrl⟩)) b) c (S.cntP c (S.assign ⟨r,
            hrl⟩)) := by
            refine ⟨hch.1, ?_, hch.2.2.1, ?_⟩
            · rw [P.getE_addE, ite_eq_left ⟨rfl, hb.symm⟩]
              have h1 : (P.cntE (S.cntP c (S.assign ⟨r, hrl⟩)) b).val = 1 := by
                have := congrArg Fin.val hch.2.1
                rw [← hb] at this; simp only [SharedProfile.getE_eq, b.isLt,
                  ↓reduceDIte] at this; exact this
              exact Fin.ext (by simp [h1])
            · rw [P.getE_addE, ite_eq_right (by cases c <;> dsimp [shB1_eq,
              shB2_eq] at hb ⊢ <;> omega)]; exact hch.2.2.2.1
          rcases hph1 with rfl | rfl | rfl
          · right; right; right; right; left
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inl ⟨⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
              by rw [hcr.2.1, ite_eq_left (Or.inr rfl)]; decide⟩, by rw [hcr.2.2.2.1]; decide⟩⟩,
              ⟨S.cntP c (S.assign ⟨r, hrl⟩),
                by cases c <;> [exact Or.inr (Or.inl hdec2); exact Or.inr (Or.inr hdec2)]⟩⟩
          · right; right; right; right; left
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inr ⟨hcr.2.2.2.1,
              by rw [hcr.2.1, ite_eq_right (by
                  have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                  dsimp [shSAck_eq]; omega)]; decide⟩⟩,
              ⟨S.cntP c (S.assign ⟨r, hrl⟩),
                by cases c <;> [exact Or.inr (Or.inl hdec2); exact Or.inr (Or.inr hdec2)]⟩⟩
          · left; refine ⟨r, .c5_2, ⟨hrl, by rw [hts]; trivial⟩, fun j => ?_, fun c' u' => ?_⟩
            · have hst : S.ctrlStage r .c5_2 j = S.ctrlStage r .c5_1 j := rfl
              rw [hst]; exact atCtrlStage_addE_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
            · by_cases heq : c' = c ∧ u' = S.assign ⟨r, hrl⟩
              · obtain ⟨rfl, rfl⟩ := heq
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, reduceCtorEq,
                  false_and, and_self, ↓reduceIte]
                exact ⟨hdec2.1, hdec2.2.1, hdec2.2.2.1, hdec2.2.2.2, hch.2.2.2.2.1,
                  fun x hx1 hx2 => by
                    rw [P.getE_addE, ite_eq_right (fun h => hx1 (h.2.trans hb))]
                    exact hch.2.2.2.2.2 x hx1 hx2⟩
              · have htu : S.cntTuple r .c5_2 c' u' = S.cntTuple r .c5_1 c' u' := by
                  dsimp only [SharedRunSchedule.cntTuple_eq]; simp only [↓reduceDIte, hrl, hts]
                  have h1 : ¬ (c = c' ∧ u' = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
                  simp [h1]
                rw [htu]
                have hne : S.cntP c' u' ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
                  by_cases hcc : c' = c
                  · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
                  · cases c' <;> cases c
                    · exact absurd rfl hcc
                    · exact S.cnt_ne_cnt _ _ hp
                    · exact S.cnt_ne_cnt _ _ hp.symm
                    · exact absurd rfl hcc
                exact atCntStage_addE_ne hne (hcnt c' u')
        · right; apply hlocCnt; right; right; right
          exact ⟨hge2_of_1 hb.symm (by rw [hch.2.2.2.1]; rfl), by rw [hch.2.2.1]; decide⟩
      · -- `(2,2,1,1)` (`DEC2`): `b1=2` excluded by `hmax`; `b2` → `LocalECnt`!
        rw [hv] at hch
        rcases hbc with hb | hb
        · exfalso; apply hmax
          have := congrArg Fin.val hch.2.1
          rw [← hb] at this
          simp only [SharedProfile.getE_eq, b.isLt, ↓reduceDIte] at this; exact this
        · right; apply hlocCnt; right; right; right
          exact ⟨hge2_of_1 hb.symm (by rw [hch.2.2.2.1]; rfl), by rw [hch.2.2.1]; decide⟩
      · -- `(2,2,2,1)` (`DEC3`): `b1=2` excluded by `hmax`; `b2` → legal at `c7_3` else Clause 6!
        rw [hv] at hch
        rcases hbc with hb | hb
        · exfalso; apply hmax
          have := congrArg Fin.val hch.2.1
          rw [← hb] at this
          simp only [SharedProfile.getE_eq, b.isLt, ↓reduceDIte] at this; exact this
        · have hma : ProfMidAny P (S.cntP c u) := by
            cases c
            · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
          obtain ⟨hrl, c', hop, hpeq, _⟩ := S.mid_only hhon hma
          have hc_eq : c = c' := by
            by_contra hne; cases c <;> cases c'
            · exact absurd rfl hne
            · exact S.cnt_ne_cnt _ _ hpeq
            · exact S.cnt_ne_cnt _ _ hpeq.symm
            · exact absurd rfl hne
          subst hc_eq; have hu_eq : u = S.assign ⟨r, hrl⟩ := S.cnt_inj c _ _ hpeq; subst hu_eq
          have hts : S.ts[r].op = .dec c := by
            rcases hop with h | h
            · cases ph <;>
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, h, and_self,
                  ↓reduceIte] at hv <;>
                cases hv
            · exact h
          have hph3 : ph = .c5_3 ∨ ph = .c6 ∨ ph = .c7_3 := by
            cases ph <;>
              simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, reduceCtorEq,
                false_and, and_self, ↓reduceIte] at hv <;>
              first
              | exact Or.inl rfl
              | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr rfl)
              | cases hv
          have htwo_at : AtCntStage (P.addE (S.cntP c (S.assign ⟨r, hrl⟩)) b) c
              (S.cntP c (S.assign ⟨r, hrl⟩)) (2, 2, 2, 2) := by
            refine ⟨hch.1, by
                rw [P.getE_addE,
                  ite_eq_right (by cases c <;> dsimp [shB1_eq, shB2_eq] at hb ⊢ <;> omega)]
                exact hch.2.1,
              hch.2.2.1, ?_, hch.2.2.2.2.1,
              fun x hx1 hx2 => by
                rw [P.getE_addE, ite_eq_right (fun h => hx2 (h.2.trans hb))]
                exact hch.2.2.2.2.2 x hx1 hx2⟩
            rw [P.getE_addE, ite_eq_left ⟨rfl, hb.symm⟩]
            have h1 : (P.cntE (S.cntP c (S.assign ⟨r, hrl⟩)) b).val = 1 := by
              have := congrArg Fin.val hch.2.2.2.1
              rw [← hb] at this; simp only [SharedProfile.getE_eq, b.isLt,
                ↓reduceDIte] at this; exact this
            exact Fin.ext (by simp [h1])
          have hno_mid_new : ¬ ∃ q, ProfMidAny (P.addE (S.cntP c (S.assign ⟨r, hrl⟩)) b) q := by
            rintro ⟨q, hqm⟩
            have hqmP := profMidAny_back_of_leE (S.isHonest_not_sErr hhon) (P.leE_addE _ b) hqm
            obtain ⟨_, c2, hop2, rfl, _⟩ := S.mid_only hhon hqmP
            have hc2 : c2 = c := by
              rcases hop2 with h | h
              · rw [hts] at h; cases h
              · rw [hts] at h; cases h; rfl
            subst c2
            have hiff := atCntStage_mid_iff (c' := c) htwo_at
            have hiff' := atCntStage_mid_iff (c' := !c) htwo_at
            cases c <;>
              rcases hqm with ((h | h | h) | (h | h | h)) | ((h | h | h) | (h | h | h)) <;>
              first
              | (have := (hiff.1.mp h).2; simp at this)
              | (have := (hiff.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.2.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.2.2.2.1.mp h).2; simp at this)
              | (have := (hiff.2.2.2.2.2.2.mp h).2; simp at this)
              | exact absurd (hiff'.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.2.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.2.2.2.1.mp h).1 (by decide)
              | exact absurd (hiff'.2.2.2.2.2.2.mp h).1 (by decide)
          rcases hph3 with rfl | rfl | rfl
          · right; right; right; right; right; right
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inl ⟨by
                rw [hcr.2.1, ite_eq_left (Or.inr (Or.inr rfl))]; decide,
              by rw [hcr.2.2.2.2.1]; decide⟩, ?_⟩, hno_mid_new⟩
            have htro : ProfHasTrOp (P.addE _ b) (.dec c) (S.ctrlP ⟨r, by omega⟩) :=
              ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, hts],
                by rw [hcr.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide⟩
            cases c <;> [exact Or.inr (Or.inl htro); exact Or.inr (Or.inr htro)]
          · right; right; right; right; right; right
            have hcr := atCtrlStage_addE_ne (b := b)
              (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)) (hctrl ⟨r, by omega⟩)
            simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
            obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
            refine ⟨⟨S.ctrlP ⟨r, by omega⟩, Or.inr ⟨hcr.2.2.2.2.1,
              by rw [hcr.2.1, ite_eq_right (by
                  have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                  dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩, ?_⟩, hno_mid_new⟩
            have htro : ProfHasTrOp (P.addE _ b) (.dec c) (S.ctrlP ⟨r, by omega⟩) :=
              ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, hts],
                by rw [hcr.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide⟩
            cases c <;> [exact Or.inr (Or.inl htro); exact Or.inr (Or.inr htro)]
          · left; refine ⟨r, .c7_0, hrl, fun j => ?_, fun c' u' => ?_⟩
            · have hst : S.ctrlStage r .c7_0 j = S.ctrlStage r .c7_3 j := rfl
              rw [hst]; exact atCtrlStage_addE_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
            · by_cases heq : c' = c ∧ u' = S.assign ⟨r, hrl⟩
              · obtain ⟨rfl, rfl⟩ := heq
                simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, reduceCtorEq,
                  false_and, and_self, ↓reduceIte]
                exact htwo_at
              · have htu : S.cntTuple r .c7_0 c' u' = S.cntTuple r .c7_3 c' u' := by
                  dsimp only [SharedRunSchedule.cntTuple_eq]; simp only [↓reduceDIte, hrl, hts]
                  have h1 : ¬ (c = c' ∧ u' = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
                  simp [h1]
                rw [htu]
                have hne : S.cntP c' u' ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
                  by_cases hcc : c' = c
                  · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
                  · cases c' <;> cases c
                    · exact absurd rfl hcc
                    · exact S.cnt_ne_cnt _ _ hp
                    · exact S.cnt_ne_cnt _ _ hp.symm
                    · exact absurd rfl hcc
                exact atCntStage_addE_ne hne (hcnt c' u')
      · -- `(2,2,2,2)` (`TWO`): excluded by `hmax`!
        rw [hv] at hch; exfalso; apply hmax
        rcases hbc with hb | hb
        · have := congrArg Fin.val hch.2.1; rw [← hb] at this
          simp only [SharedProfile.getE_eq, b.isLt, ↓reduceDIte] at this; exact this
        · have := congrArg Fin.val hch.2.2.2.1; rw [← hb] at this
          simp only [SharedProfile.getE_eq, b.isLt, ↓reduceDIte] at this; exact this


/-- Any Environment move from an honest profile either stays honest or triggers `ProfEError`. -/
private theorem isHonest_stepE {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph p b}, S.IsHonest P r ph →
    (∃ r' ph', S.IsHonest (P.addE p b) r' ph') ∨ ProfEError (P.addE p b) := by
  intro P r ph p b hhon
  have ⟨hpv, hctrl, hcnt⟩ := hhon
  have hrle : r ≤ S.ts.length := by
    cases ph <;> simp only [SharedRunSchedule.phaseValid_iff] at hpv <;>
      first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
  have hE_self_at : ∀ q : Fin (3 * (S.ts.length + 1)),
      1 ≤ ((P.addE q b).getE q b.val).val := fun q => by
    rw [P.getE_addE, ite_eq_left ⟨rfl, rfl⟩]; dsimp only; omega
  have hE_self : 1 ≤ ((P.addE p b).getE p b.val).val := hE_self_at p
  -- Helper: if `b ≥ 4` is played on a control process `ctrlP j`, `LocalEMix` fires immediately!
  have hctrl_ge4 : ∀ (j : Fin (S.ts.length + 1)),
      4 ≤ b.val → ProfEError (P.addE (S.ctrlP j) b) := by
    intro j hb4
    have hnc := atCtrlStage_no_cnt (S.ctrlValid r ph j) (hctrl j)
    left; refine ⟨S.ctrlP j, Or.inl ?_⟩
    by_cases hb6 : b.val < 6
    · left; right
      refine ⟨?_, fun hsc =>
        (hnc.2.1 false).1 (by simpa [profHasSysCnt_iff, SharedProfile.getS_addE] using hsc)⟩
      have : b.val = shB1 false ∨ b.val = shB2 false := by dsimp [shB1_eq, shB2_eq]; omega
      rcases this with heq | heq
      · left; rw [← heq]; exact hE_self_at _
      · right; rw [← heq]; exact hE_self_at _
    · right
      refine ⟨?_, fun hsc =>
        (hnc.2.1 true).1 (by simpa [profHasSysCnt_iff, SharedProfile.getS_addE] using hsc)⟩
      have : b.val = shB1 true ∨ b.val = shB2 true := by
        have := b.isLt; dsimp [shB1_eq, shB2_eq]; omega
      rcases this with heq | heq
      · left; rw [← heq]; exact hE_self_at _
      · right; rw [← heq]; exact hE_self_at _
  -- Helper: if `b < 4` is played on a control process that already has `1 ≤ P.getE (ctrlP j) b`,
  -- then `AtCtrlStage (P.addE (ctrlP j) b) (ctrlP j) st` still holds!
  have hctrl_noop : ∀ (j : Fin (S.ts.length + 1)), b.val < 4 →
      1 ≤ (P.getE (S.ctrlP j) b.val).val → S.IsHonest (P.addE (S.ctrlP j) b) r ph := by
    intro j hb4 hge1
    refine ⟨hpv, fun j' => ?_,
      fun c u => atCntStage_addE_ne (S.ctrl_ne_cnt j c u).symm (hcnt c u)⟩
    by_cases hj : j' = j
    · rw [hj]
      have hc := hctrl j
      have hEge : ∀ x, (P.getE (S.ctrlP j) x).val ≤
          ((P.addE (S.ctrlP j) b).getE (S.ctrlP j) x).val :=
        P.getE_le_of_leE (P.leE_addE (S.ctrlP j) b) (S.ctrlP j)
      have hE0 : ∀ x, P.getE (S.ctrlP j) x = 0 →
          (P.addE (S.ctrlP j) b).getE (S.ctrlP j) x = 0 := by
        intro x hx
        have hne : x ≠ b.val := fun heq => by rw [heq] at hx; rw [hx] at hge1; simp at hge1
        rw [P.getE_addE, ite_eq_right (fun h => hne h.2)]; exact hx
      cases hst : S.ctrlStage r ph j <;> rw [hst] at hc <;> simp only [atCtrlStage_iff] at hc ⊢
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, fun x hx => hE0 x (hc.2.2 x hx)⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, fun x hx => hE0 x (hc.2.2 x hx)⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          hE0 _ hc.2.2.2.1, hE0 _ hc.2.2.2.2.1, hE0 _ hc.2.2.2.2.2⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          hE0 _ hc.2.2.2.1, hE0 _ hc.2.2.2.2.1, hE0 _ hc.2.2.2.2.2⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          le_trans hc.2.2.2.1 (hEge _), hE0 _ hc.2.2.2.2.1, hE0 _ hc.2.2.2.2.2⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          le_trans hc.2.2.2.1 (hEge _), hE0 _ hc.2.2.2.2.1, hE0 _ hc.2.2.2.2.2⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          le_trans hc.2.2.2.1 (hEge _), le_trans hc.2.2.2.2.1 (hEge _), hE0 _ hc.2.2.2.2.2⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          le_trans hc.2.2.2.1 (hEge _), le_trans hc.2.2.2.2.1 (hEge _), hE0 _ hc.2.2.2.2.2⟩
      · exact ⟨fun x hx => hE0 x (hc.1 x hx), hc.2.1, le_trans hc.2.2.1 (hEge _),
          le_trans hc.2.2.2.1 (hEge _), le_trans hc.2.2.2.2.1 (hEge _),
          le_trans hc.2.2.2.2.2 (hEge _)⟩
    · exact atCtrlStage_addE_ne (fun heq => hj (S.ctrl_inj _ _ heq)) (hctrl j')
  -- Helper: `LocalECtrl` when Env plays `b < 4` before the matching System action on `ctrlP j`.
  have hctrl_early : ∀ (j : Fin (S.ts.length + 1)),
      (b.val = shESt ∧ ¬ ProfHasSt P (S.ctrlP j)) ∨
      (b.val = shETr ∧ ¬ ProfHasTr P (S.ctrlP j)) ∨
      (b.val = shEAck ∧ ¬ 1 ≤ (P.getS (S.ctrlP j) (shSAck M)).val) ∨
      (b.val = shEFin ∧ ¬ 1 ≤ (P.getS (S.ctrlP j) (shSFin M)).val) →
      ProfEError (P.addE (S.ctrlP j) b) := by
    intro j hbad
    left; refine ⟨S.ctrlP j, Or.inr (Or.inl ?_)⟩
    rcases hbad with ⟨hb, hno⟩ | ⟨hb, hno⟩ | ⟨hb, hno⟩ | ⟨hb, hno⟩
    · left
      exact ⟨by rw [← hb]; exact hE_self_at _,
        by simpa [profHasSt_iff, SharedProfile.getS_addE] using hno⟩
    · right; left
      exact ⟨by rw [← hb]; exact hE_self_at _,
        by simpa [profHasTr_iff, SharedProfile.getS_addE] using hno⟩
    · right; right; left; exact ⟨by rw [← hb]; exact hE_self_at _, hno⟩
    · right; right; right; exact ⟨by rw [← hb]; exact hE_self_at _, hno⟩
  rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · -- Env plays on control process `ctrlP j`.
    by_cases hb4 : 4 ≤ b.val
    · exact Or.inr (hctrl_ge4 j hb4)
    · have hb_cases : b.val = shESt ∨ b.val = shETr ∨ b.val = shEAck ∨ b.val = shEFin := by
        dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq]; omega
      by_cases hge1 : 1 ≤ (P.getE (S.ctrlP j) b.val).val
      · exact Or.inl ⟨r, ph, hctrl_noop j (by omega) hge1⟩
      · have hc := hctrl j
        have hno_st : ∀ {st}, st = .unused → AtCtrlStage P (S.ctrlP j) st →
            ProfEError (P.addE (S.ctrlP j) b) := by
          rintro _ rfl hu
          apply hctrl_early j
          rcases hb_cases with hb | hb | hb | hb
          · left; exact ⟨hb, fun ⟨q, _, h1⟩ => by rw [hu.2.1] at h1; simp at h1⟩
          · right; left; exact ⟨hb, fun ⟨k, _, h1⟩ => by rw [hu.2.1] at h1; simp at h1⟩
          · right; right; left; exact ⟨hb, by rw [hu.2.1]; decide⟩
          · right; right; right; exact ⟨hb, by rw [hu.2.1]; decide⟩
        dsimp only [SharedRunSchedule.ctrlStage_eq] at hc
        by_cases hjr : j.val < r
        · have hjl : j.val < S.ts.length := by omega
          simp only [hjr, hjl, ↓reduceDIte] at hc
          exfalso; apply hge1
          rcases hb_cases with hb | hb | hb | hb <;> rw [hb]
          · exact hc.2.2.1
          · exact hc.2.2.2.1
          · exact hc.2.2.2.2.1
          · exact hc.2.2.2.2.2
        · simp only [hjr, ↓reduceDIte] at hc
          by_cases hjeq : j.val = r
          · simp only [hjeq, ↓reduceDIte] at hc
            -- `j.val = r`
            have hrl1 : r < S.ts.length + 1 := by omega
            have hjr_eq : j = ⟨r, hrl1⟩ := Fin.ext hjeq; subst hjr_eq
            cases ph with
            | init => exact Or.inr (hno_st rfl hc)
            | c1 =>
              rcases hb_cases with hb | hb | hb | hb
              · left; refine ⟨r, .c2, hpv, fun j' => ?_,
                  fun c u => by
                    simpa [SharedRunSchedule.cntTuple_eq] using
                      atCntStage_addE_ne (S.ctrl_ne_cnt _ c u).symm (hcnt c u)⟩
                by_cases hj' : j' = ⟨r, by omega⟩
                · subst hj'; simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte]
                  refine ⟨fun x hx => by rw [P.getE_addE, ite_eq_right (by omega)]; exact hc.1 x hx,
                    hc.2.1, (by rw [← hb]; exact hE_self),
                    by rw [P.getE_addE, ite_eq_right (fun h => by
                         have := h.2
                         dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                       exact hc.2.2 shETr (by decide),
                    by rw [P.getE_addE, ite_eq_right (fun h => by
                         have := h.2
                         dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                       exact hc.2.2 shEAck (by decide),
                    by rw [P.getE_addE, ite_eq_right (fun h => by
                         have := h.2
                         dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                       exact hc.2.2 shEFin (by decide)⟩
                · have hst : S.ctrlStage r .c2 j' = S.ctrlStage r .c1 j' := by
                    have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                    dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
                  rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h)) (hctrl j')
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inl ⟨hb, fun ⟨k, _, h1⟩ => by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; omega)] at h1; simp at h1⟩)))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; dsimp [shSAck_eq]; omega)]; decide⟩))))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; dsimp [shSFin_eq]; omega)]; decide⟩))))
            | c2 =>
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inl ⟨hb, fun ⟨k, _, h1⟩ => by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; omega)] at h1; simp at h1⟩)))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; dsimp [shSAck_eq]; omega)]; decide⟩))))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; dsimp [shSFin_eq]; omega)]; decide⟩))))
            | c3_0 =>
              have hrl : r < S.ts.length := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · cases htop : S.ts[r].op with
                | zero c =>
                  left; refine ⟨r, .c4, hrl, fun j' => ?_, fun c' u => ?_⟩
                  · by_cases hj' : j' = ⟨r, by omega⟩
                    · subst hj'; simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte,
                      hrl]
                      refine ⟨fun x hx => by rw [P.getE_addE,
                        ite_eq_right (by omega)]; exact hc.1 x hx,
                        hc.2.1, le_trans hc.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                        (by rw [← hb]; exact hE_self),
                        by rw [P.getE_addE, ite_eq_right (fun h => by
                             have := h.2
                             dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                           exact hc.2.2.2.2.1,
                        by rw [P.getE_addE, ite_eq_right (fun h => by
                             have := h.2
                             dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                           exact hc.2.2.2.2.2⟩
                    · have hst : S.ctrlStage r .c4 j' = S.ctrlStage r .c3_0 j' := by
                        have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                        dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
                      rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h))
                        (hctrl j')
                  · have htu : S.cntTuple r .c4 c' u = S.cntTuple r .c3_0 c' u := by
                      simp [SharedRunSchedule.cntTuple_eq, hrl, htop]
                    rw [htu]; exact atCntStage_addE_ne (S.ctrl_ne_cnt _ c' u).symm (hcnt c' u)
                | inc c | dec c =>
                  -- Env played `e_tr` at `c3_0` for inc/dec → Clause 3 (`C4(IncDec) ∧ ¬MidAny`)!
                  right; right; right; left
                  obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
                  refine ⟨⟨S.ctrlP ⟨r, by omega⟩, ⟨(by rw [← hb]; exact hE_self), by
                    rw [P.getS_addE, hc.2.1, ite_eq_right (by
                        have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                        dsimp [shSAck_eq]; omega)]; decide⟩, ?_⟩,
                    fun ⟨pm, hpm⟩ => ?_⟩
                  · have htr_op : ProfHasTrOp (P.addE (S.ctrlP ⟨r, by omega⟩) b) S.ts[r].op
                        (S.ctrlP ⟨r, by omega⟩) :=
                      ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, congrArg MinskyTrans.op ht,
                        by rw [P.getS_addE, hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩
                    rw [htop] at htr_op
                    first
                    | (cases c <;> [exact Or.inl (Or.inl htr_op); exact Or.inl (Or.inr htr_op)])
                    | (cases c <;> [exact Or.inr (Or.inl htr_op); exact Or.inr (Or.inr htr_op)])
                  · have hpmP := profMidAny_back_of_leE (S.isHonest_not_sErr hhon)
                      (P.leE_addE _ b) hpm
                    obtain ⟨_, _, _, _, hphm⟩ := S.mid_only hhon hpmP
                    rcases hphm with h | h | h | h | h | h | h <;> cases h
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq]; omega)]; decide⟩))))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSFin_eq]; omega)]; decide⟩))))
            | c3_1 =>
              have hrl : r < S.ts.length := hpv.1; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · left; refine ⟨r, .c4, hrl, fun j' => ?_, fun c' u => ?_⟩
                · by_cases hj' : j' = ⟨r, by omega⟩
                  · subst hj'
                    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl]
                    refine ⟨fun x hx => by rw [P.getE_addE,
                      ite_eq_right (by omega)]; exact hc.1 x hx,
                      hc.2.1, le_trans hc.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      (by rw [← hb]; exact hE_self),
                      by rw [P.getE_addE, ite_eq_right (fun h => by
                           have := h.2
                           dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                         exact hc.2.2.2.2.1,
                      by rw [P.getE_addE, ite_eq_right (fun h => by
                           have := h.2
                           dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                         exact hc.2.2.2.2.2⟩
                  · have hst : S.ctrlStage r .c4 j' = S.ctrlStage r .c3_1 j' := by
                      have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                      dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
                    rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h)) (hctrl j')
                · simpa [SharedRunSchedule.cntTuple_eq] using
                    atCntStage_addE_ne (S.ctrl_ne_cnt _ c' u).symm (hcnt c' u)
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq]; omega)]; decide⟩))))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSFin_eq]; omega)]; decide⟩))))
            | c4 =>
              have hrl : r < S.ts.length := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq]; omega)]; decide⟩))))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSFin_eq]; omega)]; decide⟩))))
            | c5_1 =>
              have hrl : r < S.ts.length := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · cases htop : S.ts[r].op with
                | zero c =>
                  left; refine ⟨r, .c6, hrl, fun j' => ?_, fun c' u => ?_⟩
                  · by_cases hj' : j' = ⟨r, by omega⟩
                    · subst hj'; simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte,
                      hrl]
                      refine ⟨fun x hx => by rw [P.getE_addE,
                        ite_eq_right (by omega)]; exact hc.1 x hx,
                        hc.2.1, le_trans hc.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                        le_trans hc.2.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                        (by rw [← hb]; exact hE_self),
                        by rw [P.getE_addE, ite_eq_right (fun h => by
                             have := h.2
                             dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                           exact hc.2.2.2.2.2⟩
                    · have hst : S.ctrlStage r .c6 j' = S.ctrlStage r .c5_1 j' := by
                        have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                        dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
                      rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h))
                        (hctrl j')
                  · have htu : S.cntTuple r .c6 c' u = S.cntTuple r .c5_1 c' u := by
                      simp [SharedRunSchedule.cntTuple_eq, hrl, htop]
                    rw [htu]; exact atCntStage_addE_ne (S.ctrl_ne_cnt _ c' u).symm (hcnt c' u)
                | inc c | dec c =>
                  -- Env played `e_ack` at `c5_1` for inc/dec → Clause 5 (`C6 ∧ Is1`)!
                  right; right; right; right; right; left
                  have hch := atCntStage_addE_ne (b := b)
                    (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)).symm
                    (hcnt c (S.assign ⟨r, hrl⟩))
                  simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self,
                    reduceCtorEq, false_and, ↓reduceIte] at hch
                  refine ⟨⟨S.ctrlP ⟨r, by omega⟩, (by rw [← hb]; exact hE_self), by
                    rw [P.getS_addE, hc.2.1, ite_eq_right (by
                        have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                        dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩,
                    ⟨S.cntP c (S.assign ⟨r, hrl⟩), Or.inl ?_⟩⟩
                  first
                  | (cases c <;> [exact Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩);
                      exact Or.inl (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)])
                  | (cases c <;> [exact Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩);
                      exact Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)])
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩))))
            | c5_2 =>
              obtain ⟨hrl, hid⟩ := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · -- Env played `e_ack` at `c5_2` → Clause 5 (`C6 ∧ Is2`)!
                right; right; right; right; right; left
                cases htop : S.ts[r].op with
                | zero _ => rw [htop] at hid; exact False.elim hid
                | inc c | dec c =>
                  have hch := atCntStage_addE_ne (b := b)
                    (S.ctrl_ne_cnt ⟨r, by omega⟩ c (S.assign ⟨r, hrl⟩)).symm
                    (hcnt c (S.assign ⟨r, hrl⟩))
                  simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self,
                    reduceCtorEq, false_and, ↓reduceIte] at hch
                  refine ⟨⟨S.ctrlP ⟨r, by omega⟩, (by rw [← hb]; exact hE_self), by
                    rw [P.getS_addE, hc.2.1, ite_eq_right (by
                        have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                        dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩,
                    ⟨S.cntP c (S.assign ⟨r, hrl⟩), Or.inr ?_⟩⟩
                  first
                  | (cases c <;> [exact Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩);
                      exact Or.inl (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)])
                  | (cases c <;> [exact Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩);
                      exact Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)])
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩))))
            | c5_3 =>
              obtain ⟨hrl, hid⟩ := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · left; refine ⟨r, .c6, hrl, fun j' => ?_, fun c' u => ?_⟩
                · by_cases hj' : j' = ⟨r, by omega⟩
                  · subst hj'
                    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl]
                    refine ⟨fun x hx => by rw [P.getE_addE,
                      ite_eq_right (by omega)]; exact hc.1 x hx,
                      hc.2.1, le_trans hc.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      le_trans hc.2.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      (by rw [← hb]; exact hE_self),
                      by rw [P.getE_addE, ite_eq_right (fun h => by
                           have := h.2
                           dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                         exact hc.2.2.2.2.2⟩
                  · have hst : S.ctrlStage r .c6 j' = S.ctrlStage r .c5_3 j' := by
                      have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                      dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
                    rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h)) (hctrl j')
                · simpa [SharedRunSchedule.cntTuple_eq] using
                    atCntStage_addE_ne (S.ctrl_ne_cnt _ c' u).symm (hcnt c' u)
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩))))
            | c6 =>
              have hrl : r < S.ts.length := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.2.1)))
              · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                  rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
                      dsimp [shSAck_eq, shSFin_eq]; omega)]; decide⟩))))
            | c7_3 | c7_0 =>
              have hrl : r < S.ts.length := by first | exact hpv | exact hpv.1
              simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.2.1)))
              · -- Env played `e_fin` early before handover → Clause 2 (`∃ C8 ∧ ¬∃ ActiveCtrl`)!
                right; right; left
                refine ⟨⟨S.ctrlP ⟨r, by omega⟩,
                  by simp only [profC8_iff]; rw [← hb]; exact hE_self⟩,
                  fun ⟨q, hq1, hq2⟩ => ?_⟩
                rcases S.proc_cases q with ⟨j', rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
                · by_cases hj' : j'.val = r
                  · have : j' = ⟨r, by omega⟩ := Fin.ext hj'; subst this
                    exact hq2 (by rw [← hb]; exact hE_self)
                  · by_cases hlt : j'.val < r
                    · exact hq2 (le_trans ((S.ctrl_c8_iff hhon).mpr hlt)
                        (P.getE_le_of_leE (P.leE_addE _ b) _ _))
                    · have hcj := hctrl j'
                      simp only [SharedRunSchedule.ctrlStage_eq, hlt, hj', ↓reduceDIte] at hcj
                      have hu : ∀ a, P.getS (S.ctrlP j') a = 0 := by
                        split_ifs at hcj <;> exact hcj.2.1
                      rcases hq1 with (⟨_, _, h1⟩ | ⟨_, _, h1⟩) | (h1 | h1) <;>
                        (rw [P.getS_addE, hu] at h1; simp at h1)
                · exact (atCntStage_no_ctrl (hcnt false u)).2.2.1 (by simpa [profHasSysCtrl_iff,
                  profHasSt_iff, profHasTr_iff, SharedProfile.getS_addE] using hq1)
                · exact (atCntStage_no_ctrl (hcnt true u)).2.2.1 (by simpa [profHasSysCtrl_iff,
                  profHasSt_iff, profHasTr_iff, SharedProfile.getS_addE] using hq1)
            | ho1 =>
              have hrl : r < S.ts.length := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.2.1)))
              · -- Legal handover retirement `ho1 → (r + 1, c1)`!
                left; refine ⟨r +
                  1, .c1, by simp only [SharedRunSchedule.phaseValid_iff]; omega, fun j' => ?_,
                    fun c' u => ?_⟩
                · by_cases hj' : j' = ⟨r, by omega⟩
                  · subst hj'
                    simp only [SharedRunSchedule.ctrlStage_eq, show r < r +
                      1 by omega, hrl, ↓reduceDIte]
                    refine ⟨fun x hx => by rw [P.getE_addE,
                      ite_eq_right (by omega)]; exact hc.1 x hx,
                      hc.2.1, le_trans hc.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      le_trans hc.2.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      le_trans hc.2.2.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                        (by rw [← hb]; exact hE_self)⟩
                  · have hst : S.ctrlStage (r + 1) .c1 j' = S.ctrlStage r .ho1 j' := by
                      have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                      dsimp only [SharedRunSchedule.ctrlStage_eq]
                      by_cases hlt : j'.val < r
                      · simp [hlt, show j'.val < r + 1 by omega]
                      · by_cases h1 : j'.val = r + 1
                        · simp [h1]
                        · simp [hlt, hne, h1, show ¬ j'.val < r + 1 by omega]
                    rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h)) (hctrl j')
                · have htu : S.cntTuple (r + 1) .c1 c' u = S.cntTuple r .ho1 c' u := by
                    have hho : S.cntTuple r .ho1 c' u = S.baseCnt (r + 1) c' u := by
                      rw [S.base_succ r hrl c' u]; simp only [SharedRunSchedule.cntTuple_eq, hrl,
                        ↓reduceDIte]
                    rw [hho]; dsimp only [SharedRunSchedule.cntTuple_eq]
                    split_ifs with h1 h2 h3
                    · rw [h2.2]; exact (S.base_inc_zero (r + 1) h1 c' h2.1).symm
                    · rw [h3.2]; exact (S.base_dec_one (r + 1) h1 c' h3.1).symm
                    · rfl
                    · rfl
                  rw [htu]; exact atCntStage_addE_ne (S.ctrl_ne_cnt _ c' u).symm (hcnt c' u)
            | ho2 =>
              have hrl : r < S.ts.length := hpv; simp only [↓reduceDIte, hrl] at hc
              rcases hb_cases with hb | hb | hb | hb
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.1)))
              · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.2.2.1)))
              · -- Legal handover retirement `ho2 → (r + 1, c2)`!
                left; refine ⟨r +
                  1, .c2, by simp only [SharedRunSchedule.phaseValid_iff]; omega, fun j' => ?_,
                    fun c' u => ?_⟩
                · by_cases hj' : j' = ⟨r, by omega⟩
                  · subst hj'
                    simp only [SharedRunSchedule.ctrlStage_eq, show r < r +
                      1 by omega, hrl, ↓reduceDIte]
                    refine ⟨fun x hx => by rw [P.getE_addE,
                      ite_eq_right (by omega)]; exact hc.1 x hx,
                      hc.2.1, le_trans hc.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      le_trans hc.2.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                      le_trans hc.2.2.2.2.1 (P.getE_le_of_leE (P.leE_addE _ b) _ _),
                        (by rw [← hb]; exact hE_self)⟩
                  · have hst : S.ctrlStage (r + 1) .c2 j' = S.ctrlStage r .ho2 j' := by
                      have hne : j'.val ≠ r := fun h => hj' (Fin.ext h)
                      dsimp only [SharedRunSchedule.ctrlStage_eq]
                      by_cases hlt : j'.val < r
                      · simp [hlt, show j'.val < r + 1 by omega]
                      · by_cases h1 : j'.val = r + 1
                        · simp [h1]
                        · simp [hlt, hne, h1, show ¬ j'.val < r + 1 by omega]
                    rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h)) (hctrl j')
                · have htu : S.cntTuple (r + 1) .c2 c' u = S.cntTuple r .ho2 c' u := by
                    have hho : S.cntTuple r .ho2 c' u = S.baseCnt (r + 1) c' u := by
                      rw [S.base_succ r hrl c' u]; simp only [SharedRunSchedule.cntTuple_eq, hrl,
                        ↓reduceDIte]
                    rw [hho]; dsimp only [SharedRunSchedule.cntTuple_eq]
                    split_ifs with h1 h2 h3
                    · rw [h2.2]; exact (S.base_inc_zero (r + 1) h1 c' h2.1).symm
                    · rw [h3.2]; exact (S.base_dec_one (r + 1) h1 c' h3.1).symm
                    · rfl
                    · rfl
                  rw [htu]; exact atCntStage_addE_ne (S.ctrl_ne_cnt _ c' u).symm (hcnt c' u)
          · simp only [hjeq, ↓reduceDIte] at hc
            by_cases hjnext : j.val = r + 1
            · simp only [hjnext, ↓reduceDIte] at hc
              -- `j.val = r + 1`
              cases ph with
              | ho1 =>
                have hrl : r < S.ts.length := hpv
                have hrl1 : r + 1 < S.ts.length + 1 := by omega
                have hj1 : j = ⟨r + 1, hrl1⟩ := Fin.ext hjnext; subst hj1
                rcases hb_cases with hb | hb | hb | hb
                · -- Legal `ho1 → ho2`!
                  left; refine ⟨r, .ho2, hrl, fun j' => ?_, fun c u => by
                    simpa [SharedRunSchedule.cntTuple_eq] using
                      atCntStage_addE_ne (S.ctrl_ne_cnt _ c u).symm (hcnt c u)⟩
                  by_cases hj' : j' = ⟨r + 1, by omega⟩
                  · subst hj'
                    simp only [SharedRunSchedule.ctrlStage_eq, show ¬ r + 1 < r by omega,
                      show ¬ r + 1 = r by omega, ↓reduceDIte]
                    refine ⟨fun x hx => by rw [P.getE_addE,
                      ite_eq_right (by omega)]; exact hc.1 x hx,
                      hc.2.1, (by rw [← hb]; exact hE_self),
                      by rw [P.getE_addE, ite_eq_right (fun h => by
                           have := h.2
                           dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                         exact hc.2.2 shETr (by decide),
                      by rw [P.getE_addE, ite_eq_right (fun h => by
                           have := h.2
                           dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                         exact hc.2.2 shEAck (by decide),
                      by rw [P.getE_addE, ite_eq_right (fun h => by
                           have := h.2
                           dsimp [shESt_eq, shETr_eq, shEAck_eq, shEFin_eq] at hb this; omega)]
                         exact hc.2.2 shEFin (by decide)⟩
                  · have hst : S.ctrlStage r .ho2 j' = S.ctrlStage r .ho1 j' := by
                      have hne : j'.val ≠ r + 1 := fun h => hj' (Fin.ext h)
                      dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
                    rw [hst]; exact atCtrlStage_addE_ne (fun h => hj' (S.ctrl_inj _ _ h)) (hctrl j')
                · exact Or.inr (hctrl_early _ (Or.inr (Or.inl ⟨hb, fun ⟨k, _, h1⟩ => by
                    rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r + 1, by omega⟩; omega)] at h1
                    simp at h1⟩)))
                · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                    rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shSAck_eq]; omega)]; decide⟩))))
                · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                    rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shSFin_eq]; omega)]; decide⟩))))
              | ho2 =>
                have hrl : r < S.ts.length := hpv
                have hrl1 : r + 1 < S.ts.length + 1 := by omega
                have hj1 : j = ⟨r + 1, hrl1⟩ := Fin.ext hjnext; subst hj1
                rcases hb_cases with hb | hb | hb | hb
                · exact False.elim (hge1 ((by rw [hb]; exact hc.2.2.1)))
                · exact Or.inr (hctrl_early _ (Or.inr (Or.inl ⟨hb, fun ⟨k, _, h1⟩ => by
                    rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r + 1, by omega⟩; omega)] at h1
                    simp at h1⟩)))
                · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inl ⟨hb, by
                    rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shSAck_eq]; omega)]; decide⟩))))
                · exact Or.inr (hctrl_early _ (Or.inr (Or.inr (Or.inr ⟨hb, by
                    rw [hc.2.1, ite_eq_right (by
                      have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shSFin_eq]; omega)]; decide⟩))))
              | _ => exact Or.inr (hno_st rfl hc)
            · simp only [hjnext, ↓reduceDIte] at hc
              exact Or.inr (hno_st rfl hc)
  · exact isHonest_stepE_cnt S hhon
  · exact isHonest_stepE_cnt S hhon

public section

/-- Forward direction of Theorem 5: if a valid Minsky machine `M` halts, then System has a
shared-process winning strategy for `phiShared M`. -/
theorem shared_forward (M : MinskyMachine) (hM : M.Valid) (hH : M.Halts) :
    ∃ nSE, HasSharedWin (shAS M) 8 nSE (phiShared M) := by
  classical
  obtain ⟨ts, hvalidRun⟩ := M.halts_iff_exists_validRun.mp hH
  obtain ⟨assign, hsched⟩ := validRun_exists_process_schedule M ts hvalidRun
  obtain ⟨qs, tidx, hq0, hqlast, hqlt, htstep⟩ := validRun_exists_seq M hM ts hvalidRun
  let S : SharedRunSchedule M :=
    { hM := hM, ts := ts, assign := assign, hsched := hsched, qs := qs, tidx := tidx,
      hq0 := hq0, hqlast := hqlast, hqlt := hqlt, htstep := htstep }
  -- 7. Define memoryless strategy `σ` on `sharedProfile (.fin h)` and prove winning!
  let σ : Strategy (shAS M) 8 0 0 (3 * (S.ts.length + 1)) := fun h =>
    if hex : ∃ r ph, S.IsHonest (sharedProfile (.fin h)) r ph then
      S.honestMove (Classical.choose hex) (Classical.choose (Classical.choose_spec hex))
    else none
  have hσ_honest : ∀ {h r ph}, S.IsHonest (sharedProfile (.fin h)) r ph →
    σ h = S.honestMove r ph := by
    intro h r ph hhon
    have hex : ∃ r' ph', S.IsHonest (sharedProfile (.fin h)) r' ph' := ⟨r, ph, hhon⟩
    dsimp only [σ]; simp only [↓reduceDIte, hex]
    have hsp := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨h1, h2⟩ := S.isHonest_unique hsp hhon
    exact congrArg₂ S.honestMove h1 h2
  have hσ_eErr : ∀ {h}, ProfEError (sharedProfile (.fin h)) → σ h = none := by
    intro h hE
    have hno : ¬ ∃ r ph, S.IsHonest (sharedProfile (.fin h)) r ph := fun ⟨_, _, hh⟩ =>
      S.isHonest_not_eErr hh hE
    dsimp only [σ]; rw [dite_eq_right hno]
  refine ⟨(3 * (S.ts.length + 1)), ?_⟩
  rw [hasSharedWin_iff]; refine ⟨σ, ?_⟩; rw [isWinning_iff]
  intro w hcomp hfair
  rw [realize_phiShared_iff]; refine ⟨S.hnSE, ?_⟩
  -- Induction on prefix length `m`: every prefix is either honest or `(¬ProfSError ∧ ProfEError)`.
  have hinv : ∀ m : ℕ,
      (∃ r ph, S.IsHonest (sharedProfile (.fin (w.takePrefix m))) r ph) ∨
      (¬ ProfSError (sharedProfile (.fin (w.takePrefix m))) ∧
        ProfEError (sharedProfile (.fin (w.takePrefix m)))) := by
    intro m
    induction m with
    | zero =>
      left; refine ⟨0, .init, rfl, fun j => ?_, fun c u => ?_⟩
      · have hnil : w.takePrefix 0 = [] := by
          cases w <;> simp [DataWord.takePrefix_fin, DataWord.takePrefix_inf]
        rw [hnil, sharedProfile_nil]
        have hst : S.ctrlStage 0 .init j = .unused := by
          dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> first | rfl | omega
        rw [hst]; exact ⟨fun _ _ => by simp [SharedProfile.getE_eq],
          fun _ => by simp [SharedProfile.getS_eq], fun _ _ => by simp [SharedProfile.getE_eq]⟩
      · have hnil : w.takePrefix 0 = [] := by
          cases w <;> simp [DataWord.takePrefix_fin, DataWord.takePrefix_inf]
        rw [hnil, sharedProfile_nil]
        have htu : S.cntTuple 0 .init c u = (0, 0, 0, 0) := by
          dsimp only [SharedRunSchedule.cntTuple_eq, SharedRunSchedule.baseCnt_eq]
          split_ifs with h0 hinc hdec
          · rfl
          · exfalso; obtain ⟨j, hjlt, _⟩ := S.hsched.2.2.1 c ⟨0, h0⟩ hdec.1
            dsimp only at hjlt; omega
          · exfalso; rename_i hex; obtain ⟨j, hjlt, _⟩ := hex; omega
          · exfalso; rename_i hex; obtain ⟨j, hjlt, _⟩ := hex; omega
          · rfl
          · exfalso; rename_i hex; obtain ⟨j, hjlt, _⟩ := hex; omega
          · exfalso; rename_i hex; obtain ⟨j, hjlt, _⟩ := hex; omega
          · rfl
        rw [htu]
        exact ⟨by simp [SharedProfile.getS_eq], by simp [SharedProfile.getE_eq],
          by simp [SharedProfile.getS_eq], by simp [SharedProfile.getE_eq],
          fun _ _ _ => by simp [SharedProfile.getS_eq],
          fun _ _ _ => by simp [SharedProfile.getE_eq]⟩
    | succ m ih =>
      -- Check if `w.takePrefix (m + 1) = w.takePrefix m` or appends an event `e`.
      have hstep : w.takePrefix (m + 1) = w.takePrefix m ∨
          ∃ e : Event (shAS M) 8 0 0 (3 * (S.ts.length + 1)),
            w.takePrefix (m + 1) = w.takePrefix m ++ [e] ∧
            (∀ s, e = .inl s → σ (w.takePrefix m) = some s) := by
        cases w with
        | fin l =>
          rw [DataWord.takePrefix_fin, DataWord.takePrefix_fin]
          by_cases hml : m < l.length
          · right; refine ⟨l[m], List.take_succ_eq_append_getElem hml, fun s hs => ?_⟩
            rw [compatible_fin_iff] at hcomp
            exact hcomp.1 ⟨m, hml⟩ s hs
          · left; rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        | inf f =>
          rw [DataWord.takePrefix_inf, DataWord.takePrefix_inf]
          right; refine ⟨f m, by rw [List.range_succ, List.map_append, List.map_singleton],
            fun s hs => ?_⟩
          rw [compatible_inf_iff] at hcomp
          exact hcomp m s hs
      rcases hstep with heq | ⟨e, happ, hsys⟩
      · rw [heq]; exact ih
      · rw [happ]
        cases e with
        | inl s =>
          rcases s with ⟨a, p | p⟩
          · exact Fin.elim0 p
          · have hσm := hsys (a, .inr p) rfl
            rw [sharedProfile_append_inl]
            rcases ih with ⟨r, ph, hhon⟩ | ⟨_, hE⟩
            · rw [hσ_honest hhon] at hσm
              exact Or.inl (S.isHonest_stepS hhon hσm).2
            · rw [hσ_eErr hE] at hσm; cases hσm
        | inr eE =>
          rcases eE with ⟨b, p | p⟩
          · exact Fin.elim0 p
          · rw [sharedProfile_append_inr]
            rcases ih with ⟨r, ph, hhon⟩ | ⟨hS, hE⟩
            · rcases isHonest_stepE S (p := p) (b := b) hhon with hnext | hE'
              · exact Or.inl hnext
              · exact Or.inr ⟨not_profSError_of_leE (S.isHonest_not_sErr hhon)
                  ((sharedProfile (.fin (w.takePrefix m))).leE_addE p b), hE'⟩
            · exact Or.inr ⟨not_profSError_of_leE hS
                  ((sharedProfile (.fin (w.takePrefix m))).leE_addE p b),
                profEError_of_leE hS hE ((sharedProfile (.fin (w.takePrefix m))).leE_addE p b)⟩
  -- Stabilize profile at `N0` and conclude `ProfWin (sharedProfile w)`.
  obtain ⟨N0, hstab⟩ := sharedProfile_stabilizes w
  have hinvN := hinv N0
  rw [hstab N0 le_rfl] at hinvN
  rcases hinvN with ⟨r, ph, hhon⟩ | ⟨hS, hE⟩
  · cases hmv : S.honestMove r ph with
    | none =>
      exact ⟨S.isHonest_not_sErr hhon, Or.inr (S.isHonest_none_win hhon hmv)⟩
    | some s0 =>
      exfalso
      rcases s0 with ⟨a, p | p⟩
      · exact Fin.elim0 p
      · have hσ_ge : ∀ m ≥ N0, σ (w.takePrefix m) = some (a, .inr p) := fun m hm => by
          have hh' : S.IsHonest (sharedProfile (.fin (w.takePrefix m))) r ph := by
            rw [hstab m hm]; exact hhon
          rw [hσ_honest hh', hmv]
        cases w with
        | fin l =>
          have h1 := hσ_ge (max N0 l.length) (le_max_left _ _)
          rw [DataWord.takePrefix_fin, List.take_of_length_le (le_max_right _ _)] at h1
          rw [compatible_fin_iff] at hcomp; rw [hcomp.2] at h1; cases h1
        | inf f =>
          rw [fair_inf_iff] at hfair; rw [compatible_inf_iff] at hcomp
          have hinf : ∀ K, ∃ i ≥ K, (σ ((List.range i).map f)).isSome := fun K =>
            ⟨max K N0, le_max_left _ _, by
              have := hσ_ge (max K N0) (le_max_right _ _)
              rw [DataWord.takePrefix_inf] at this; simp [this]⟩
          obtain ⟨i, hi, hleft⟩ := hfair hinf N0
          cases hfi : f i with
          | inr _ => simp [hfi] at hleft
          | inl s =>
            have hcs := hcomp i s hfi
            have hsg := hσ_ge i hi
            rw [DataWord.takePrefix_inf] at hsg
            rw [hsg, Option.some.injEq] at hcs
            subst hcs
            have hstep_eq : sharedProfile (.fin ((DataWord.inf f).takePrefix (i + 1))) =
                (sharedProfile (.fin ((DataWord.inf f).takePrefix i))).addS p a := by
              rw [DataWord.takePrefix_inf, List.range_succ, List.map_append, List.map_singleton,
                hfi, ← DataWord.takePrefix_inf, sharedProfile_append_inl]
            rw [hstab (i + 1) (by omega), hstab i hi] at hstep_eq
            exact (S.isHonest_stepS hhon hmv).1 hstep_eq.symm
  · exact ⟨hS, Or.inl hE⟩


end

end Papers.arxiv_2307_04499
