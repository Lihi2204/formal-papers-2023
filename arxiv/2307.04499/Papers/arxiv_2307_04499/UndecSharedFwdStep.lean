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
public import Papers.arxiv_2307_04499.UndecSharedMono
public import Papers.arxiv_2307_04499.UndecSharedFwdBase

/-!
# Forward Environment-Soundness and System-Step Lemmas for `SharedSynth(FO^2[~])`

Proves `isHonest_not_eErr`, `isHonest_unique`, `isHonest_none_win`, and `isHonest_stepS` for
`SharedRunSchedule`.
-/

public section

namespace Papers.arxiv_2307_04499

/-- Every honest profile has `¬ ProfEError P`. -/
theorem SharedRunSchedule.isHonest_not_eErr {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph}, S.IsHonest P r ph → ¬ ProfEError P := by
  intro P r ph hhon hE
  rcases hE with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨p, hp⟩ := h1
    rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).2 hp
    · exact (atCntStage_no_localErr (S.cntValid r ph false u) (hhon.2.2 false u)).2 hp
    · exact (atCntStage_no_localErr (S.cntValid r ph true u) (hhon.2.2 true u)).2 hp
  · obtain ⟨⟨p, hp⟩, hnoAct⟩ := h2
    have hrpos : 0 < r := by
      rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hjr := (S.ctrl_c8_iff hhon).mp hp; omega
      · exact False.elim ((atCntStage_no_ctrl (hhon.2.2 false u)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp)
      · exact False.elim ((atCntStage_no_ctrl (hhon.2.2 true u)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp)
    have hrle : r ≤ S.ts.length := by
      have hpv := hhon.1
      cases ph <;> simp only [SharedRunSchedule.phaseValid_iff] at hpv <;>
        first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
    apply hnoAct; refine ⟨S.ctrlP ⟨r, by omega⟩, ?_⟩
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte] at hc
    cases ph with
    | init => have hr0 : r = 0 := hhon.1; omega
    | c1 =>
      exact ⟨Or.inl (Or.inl ⟨S.qs ⟨r, by omega⟩, S.hqlt _,
          by rw [hc.2.1, ite_eq_left rfl]; decide⟩),
        by have := hc.2.2 shEFin (by decide); rw [this]; decide⟩
    | c2 =>
      exact ⟨Or.inl (Or.inl ⟨S.qs ⟨r, by omega⟩, S.hqlt _,
          by rw [hc.2.1, ite_eq_left rfl]; decide⟩),
        by rw [hc.2.2.2.2.2]; decide⟩
    | c3_0 | c3_1 | c4 | c5_1 | c5_2 | c5_3 | c6 | c7_3 | c7_0 | ho1 | ho2 =>
      have hrl : r < S.ts.length := by first | exact hhon.1 | exact hhon.1.1
      simp only [↓reduceDIte, hrl] at hc
      exact ⟨Or.inl (Or.inl ⟨S.qs ⟨r, by omega⟩, S.hqlt _,
          by rw [hc.2.1, ite_eq_left (Or.inl rfl)]; decide⟩),
        by rw [hc.2.2.2.2.2]; decide⟩
  · -- Clause 3: `C4(IncDec) ∧ ¬MidAny`
    obtain ⟨⟨p, ⟨hetr, hnoack⟩, hid⟩, hnom⟩ := h3
    have htr : ProfHasTr P p := by
      rcases hid with (⟨k, hk, _, h1⟩ | ⟨k, hk, _, h1⟩) | (⟨k, hk, _, h1⟩ | ⟨k, hk, _, h1⟩) <;>
        exact ⟨k, hk, h1⟩
    have h37 : ProfC37 P p := ⟨htr, fun hefin => by
      rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hnoE := (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).2
        have hnoS := (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).1
        have hsf : 1 ≤ (P.getS (S.ctrlP j) (shSFin M)).val := by
          by_contra hnsf
          exact hnoE (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hefin, hnsf⟩)))))
        exact hnoS (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inl hnoack⟩))))))
      · exact (atCntStage_no_ctrl (hhon.2.2 false u)).2.1 htr
      · exact (atCntStage_no_ctrl (hhon.2.2 true u)).2.1 htr⟩
    obtain ⟨hrl, rfl, hni, hn1, hn2⟩ := S.ctrl_c37_only hhon h37
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
    have hph4 : ph = .c4 := by
      cases ph with
      | init => exact False.elim (hni rfl)
      | c1 => exact False.elim (hn1 rfl)
      | c2 => exact False.elim (hn2 rfl)
      | c3_0 | c3_1 => rw [hc.2.2.2.1] at hetr; simp at hetr
      | c4 => rfl
      | c5_1 | c5_2 | c5_3 | c6 =>
        exact False.elim (hnoack (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr rfl))]; decide))
      | c7_3 | c7_0 | ho1 | ho2 =>
        exact False.elim
          (hnoack (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]; decide))
    subst hph4
    have hts_id : (∃ c, S.ts[r].op = .inc c) ∨ (∃ c, S.ts[r].op = .dec c) := by
      have hget : ∀ op, ProfHasTrOp P op (S.ctrlP ⟨r, by omega⟩) → S.ts[r].op = op := by
        intro op ⟨k, hk, hop, hk1⟩
        rw [hc.2.1] at hk1
        have hkeq : k = (S.tidx ⟨r, hrl⟩).val := by
          split_ifs at hk1 with h
          · rcases h with hq | hk'
            · have := S.hqlt ⟨r, by omega⟩; omega
            · omega
          · exact absurd hk1 (by decide)
        subst hkeq
        obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
        rw [← ht, hop]
      rcases hid with (h | h) | (h | h)
      · exact Or.inl ⟨false, hget _ h⟩
      · exact Or.inl ⟨true, hget _ h⟩
      · exact Or.inr ⟨false, hget _ h⟩
      · exact Or.inr ⟨true, hget _ h⟩
    rcases hts_id with ⟨c, hts⟩ | ⟨c, hts⟩
    · have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      have htu : S.cntTuple r .c4 c (S.assign ⟨r, hrl⟩) = (1, 0, 0, 0) := by
        simp [SharedRunSchedule.cntTuple_eq, hrl, hts]
      rw [htu] at hch
      apply hnom; refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩
      cases c
      · exact Or.inl (Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
    · have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      have htu : S.cntTuple r .c4 c (S.assign ⟨r, hrl⟩) = (2, 1, 1, 1) := by
        simp [SharedRunSchedule.cntTuple_eq, hrl, hts]
      rw [htu] at hch
      apply hnom; refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩
      cases c
      · exact Or.inr (Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
  · -- Clause 4: `(C3 ∨ C4) ∧ Is2`
    obtain ⟨⟨p1, hp1⟩, ⟨p2, his2⟩⟩ := h4
    have hma : ProfMidAny P p2 := by
      rcases his2 with (h | h) | (h | h)
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨hrl, c, hop, rfl, hphm⟩ := S.mid_only hhon hma
    have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
    have hiff := atCntStage_mid_iff (c' := c) hch
    have hiff' := atCntStage_mid_iff (c' := !c) hch
    have htu2 : S.cntTuple r ph c (S.assign ⟨r, hrl⟩) = (1, 1, 0, 0) ∨
        S.cntTuple r ph c (S.assign ⟨r, hrl⟩) = (2, 2, 1, 1) := by
      cases c <;> rcases his2 with (h | h) | (h | h) <;>
        first
        | exact Or.inl (hiff.2.1.mp h).2
        | exact Or.inr (hiff.2.2.2.2.2.1.mp h).2
        | exact absurd (hiff'.2.1.mp h).1 (by decide)
        | exact absurd (hiff'.2.2.2.2.2.1.mp h).1 (by decide)
    have hph52 : ph = .c5_2 := by
      rcases hop with hts | hts <;>
      · simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts,
          and_self, reduceCtorEq, false_and, ↓reduceIte] at htu2
        cases ph <;> simp at htu2; rfl
    subst hph52
    rcases S.proc_cases p1 with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have hc := hhon.2.1 j
      dsimp only [SharedRunSchedule.ctrlStage_eq] at hc
      by_cases hjr : j.val < r
      · have hjl : j.val < S.ts.length := by omega
        simp only [hjr, hjl, ↓reduceDIte] at hc
        rcases hp1 with ⟨_, hne⟩ | ⟨_, hna⟩
        · exact hne hc.2.2.2.1
        · exact hna (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]; decide)
      · simp only [hjr, ↓reduceDIte] at hc
        by_cases hjeq : j.val = r
        · simp only [hjeq, ↓reduceDIte, hrl] at hc
          rcases hp1 with ⟨_, hne⟩ | ⟨_, hna⟩
          · exact hne hc.2.2.2.1
          · exact hna (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr rfl))]; decide)
        · simp only [hjeq, ↓reduceDIte, dite_eq_ite, ite_self] at hc
          rcases hp1 with ⟨⟨k, _, h1⟩, _⟩ | ⟨he, _⟩
          · rw [hc.2.1] at h1; simp at h1
          · have := hc.2.2 shETr (by decide); rw [this] at he; simp at he
    · rcases hp1 with h | h
      · exact (atCntStage_no_ctrl (hhon.2.2 false u)).2.2.2.2.2.2.2.2.1 h
      · exact (atCntStage_no_ctrl (hhon.2.2 false u)).2.2.2.2.2.2.2.2.2.1 h
    · rcases hp1 with h | h
      · exact (atCntStage_no_ctrl (hhon.2.2 true u)).2.2.2.2.2.2.2.2.1 h
      · exact (atCntStage_no_ctrl (hhon.2.2 true u)).2.2.2.2.2.2.2.2.2.1 h
  · -- Clause 5: `C6 ∧ (Is1 ∨ Is2)`
    obtain ⟨⟨p1, heack, hnosf⟩, ⟨p2, his12⟩⟩ := h5
    have hma : ProfMidAny P p2 := by
      rcases his12 with ((h | h) | (h | h)) | ((h | h) | (h | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨hrl, c, hop, rfl, hphm⟩ := S.mid_only hhon hma
    have hph6 : ph = .c6 := by
      rcases S.proc_cases p1 with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hc := hhon.2.1 j
        dsimp only [SharedRunSchedule.ctrlStage_eq] at hc
        by_cases hjr : j.val < r
        · have hjl : j.val < S.ts.length := by omega
          simp only [hjr, hjl, ↓reduceDIte] at hc
          exact False.elim
            (hnosf (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]; decide))
        · simp only [hjr, ↓reduceDIte] at hc
          by_cases hjeq : j.val = r
          · rcases hphm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [hjeq, ↓reduceDIte, hrl] at hc)
            · rw [hc.2.2.2.2.1] at heack; simp at heack
            · rw [hc.2.2.2.2.1] at heack; simp at heack
            · rw [hc.2.2.2.2.1] at heack; simp at heack
            · rw [hc.2.2.2.2.1] at heack; simp at heack
            · rw [hc.2.2.2.2.1] at heack; simp at heack
            · rfl
            · exact False.elim
                (hnosf (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]; decide))
          · rcases hphm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (exfalso; simp only [hjeq, ↓reduceDIte, dite_eq_ite, ite_self] at hc;
               have h0 := hc.2.2 shEAck (by decide); rw [h0] at heack; simp at heack)
      · exact False.elim
          ((atCntStage_no_ctrl (hhon.2.2 false u)).2.2.2.2.2.2.2.2.2.2.2.1 ⟨heack, hnosf⟩)
      · exact False.elim
          ((atCntStage_no_ctrl (hhon.2.2 true u)).2.2.2.2.2.2.2.2.2.2.2.1 ⟨heack, hnosf⟩)
    subst hph6
    have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
    have hiff := atCntStage_mid_iff (c' := c) hch
    have hiff' := atCntStage_mid_iff (c' := !c) hch
    have htu : S.cntTuple r .c6 c (S.assign ⟨r, hrl⟩) = (1, 1, 1, 0) ∨
        S.cntTuple r .c6 c (S.assign ⟨r, hrl⟩) = (2, 2, 2, 1) := by
      rcases hop with hts | hts
      · left; simp [SharedRunSchedule.cntTuple_eq, hrl, hts]
      · right; simp [SharedRunSchedule.cntTuple_eq, hrl, hts]
    have hbad : S.cntTuple r .c6 c (S.assign ⟨r, hrl⟩) = (1, 0, 0, 0) ∨
        S.cntTuple r .c6 c (S.assign ⟨r, hrl⟩) = (1, 1, 0, 0) ∨
        S.cntTuple r .c6 c (S.assign ⟨r, hrl⟩) = (2, 1, 1, 1) ∨
        S.cntTuple r .c6 c (S.assign ⟨r, hrl⟩) = (2, 2, 1, 1) := by
      cases c <;> rcases his12 with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;>
        first
        | exact Or.inl (hiff.1.mp h).2
        | exact Or.inr (Or.inl (hiff.2.1.mp h).2)
        | exact Or.inr (Or.inr (Or.inl (hiff.2.2.2.2.1.mp h).2))
        | exact Or.inr (Or.inr (Or.inr (hiff.2.2.2.2.2.1.mp h).2))
        | exact absurd (hiff'.1.mp h).1 (by decide)
        | exact absurd (hiff'.2.1.mp h).1 (by decide)
        | exact absurd (hiff'.2.2.2.2.1.mp h).1 (by decide)
        | exact absurd (hiff'.2.2.2.2.2.1.mp h).1 (by decide)
    rcases htu with h | h <;> rw [h] at hbad <;> simp at hbad
  · -- Clause 6: `(C5 ∨ C6)(IncDec) ∧ ¬MidAny`
    obtain ⟨⟨p, hp56, hid⟩, hnom⟩ := h6
    have htr : ProfHasTr P p := by
      rcases hid with (⟨k, hk, _, h1⟩ | ⟨k, hk, _, h1⟩) | (⟨k, hk, _, h1⟩ | ⟨k, hk, _, h1⟩) <;>
        exact ⟨k, hk, h1⟩
    have hno8 : ¬ 1 ≤ (P.getE p shEFin).val := by
      intro hefin
      rcases S.proc_cases p with ⟨j, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have hnoE := (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).2
        have hnoS := (atCtrlStage_no_localErr (S.ctrlValid r ph j) (hhon.2.1 j)).1
        have hsf : 1 ≤ (P.getS (S.ctrlP j) (shSFin M)).val := by
          by_contra hnsf
          exact hnoE (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hefin, hnsf⟩)))))
        rcases hp56 with ⟨_, hnoeack⟩ | ⟨_, hnosf⟩
        · exact hnoS (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsf, Or.inr hnoeack⟩))))))
        · exact hnosf hsf
      · exact (atCntStage_no_ctrl (hhon.2.2 false u)).2.1 htr
      · exact (atCntStage_no_ctrl (hhon.2.2 true u)).2.1 htr
    obtain ⟨hrl, rfl, hni, hn1, hn2⟩ := S.ctrl_c37_only hhon ⟨htr, hno8⟩
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
    have hph56 : ph = .c5_1 ∨ ph = .c5_2 ∨ ph = .c5_3 ∨ ph = .c6 := by
      cases ph with
      | init => exact False.elim (hni rfl)
      | c1 => exact False.elim (hn1 rfl)
      | c2 => exact False.elim (hn2 rfl)
      | c3_0 | c3_1 | c4 =>
        rcases hp56 with ⟨hsa, _⟩ | ⟨hea, _⟩
        · rw [hc.2.1, ite_eq_right (by
            have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
            dsimp [shSAck_eq]; omega)] at hsa
          simp at hsa
        · rw [hc.2.2.2.2.1] at hea; simp at hea
      | c5_1 => exact Or.inl rfl
      | c5_2 => exact Or.inr (Or.inl rfl)
      | c5_3 => exact Or.inr (Or.inr (Or.inl rfl))
      | c6 => exact Or.inr (Or.inr (Or.inr rfl))
      | c7_3 | c7_0 | ho1 | ho2 =>
        rcases hp56 with ⟨_, hnea⟩ | ⟨_, hnsf⟩
        · exact False.elim (hnea hc.2.2.2.2.1)
        · exact False.elim
            (hnsf (by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]; decide))
    have hts_id : (∃ c, S.ts[r].op = .inc c) ∨ (∃ c, S.ts[r].op = .dec c) := by
      have hget : ∀ op, ProfHasTrOp P op (S.ctrlP ⟨r, by omega⟩) → S.ts[r].op = op := by
        intro op ⟨k, hk, hop, hk1⟩
        have hkeq : k = (S.tidx ⟨r, hrl⟩).val := by
          rcases hph56 with rfl | rfl | rfl | rfl <;>
          · rw [hc.2.1] at hk1
            split_ifs at hk1 with h
            · rcases h with hq | hk' | ha
              · have := S.hqlt ⟨r, by omega⟩; omega
              · omega
              · dsimp [shSAck_eq] at ha; omega
            · exact absurd hk1 (by decide)
        subst hkeq
        obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
        rw [← ht, hop]
      rcases hid with (h | h) | (h | h)
      · exact Or.inl ⟨false, hget _ h⟩
      · exact Or.inl ⟨true, hget _ h⟩
      · exact Or.inr ⟨false, hget _ h⟩
      · exact Or.inr ⟨true, hget _ h⟩
    rcases hts_id with ⟨c, hts⟩ | ⟨c, hts⟩
    · have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      apply hnom; refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩
      rcases hph56 with rfl | rfl | rfl | rfl
      all_goals
        simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts, and_self,
          ↓reduceIte] at hch
        cases c
        · first
          | exact Or.inl (Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
          | exact Or.inl (Or.inl (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
          | exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
        · first
          | exact Or.inl (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
          | exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
          | exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
    · have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      apply hnom; refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩
      rcases hph56 with rfl | rfl | rfl | rfl
      all_goals
        simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, hts,
          reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
        cases c
        · first
          | exact Or.inr (Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
          | exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
          | exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
        · first
          | exact Or.inr (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)))

/-- Uniqueness of `(r, ph)` for any honest profile. -/
theorem SharedRunSchedule.isHonest_unique {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r1 ph1 r2 ph2},
    S.IsHonest P r1 ph1 → S.IsHonest P r2 ph2 → r1 = r2 ∧ ph1 = ph2 := by
  intro P r1 ph1 r2 ph2 h1 h2
  have hr1le : r1 ≤ S.ts.length := by
    have hpv := h1.1
    cases ph1 <;> simp only [SharedRunSchedule.phaseValid_iff] at hpv <;>
      first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
  have hr2le : r2 ≤ S.ts.length := by
    have hpv := h2.1
    cases ph2 <;> simp only [SharedRunSchedule.phaseValid_iff] at hpv <;>
      first | omega | (obtain ⟨hr, _⟩ := hpv; omega)
  have hreq : r1 = r2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hc8 := (S.ctrl_c8_iff (j := ⟨r1, by omega⟩) h2).mpr hlt
      have hnc8 := (S.ctrl_c8_iff h1).mp hc8; dsimp only at hnc8; omega
    · have hc8 := (S.ctrl_c8_iff (j := ⟨r2, by omega⟩) h1).mpr hgt
      have hnc8 := (S.ctrl_c8_iff h2).mp hc8; dsimp only at hnc8; omega
  subst hreq
  refine ⟨rfl, ?_⟩
  -- Helper: two `AtCtrlStage` on the same process must have the same constructor tag!
  let cTag : CtrlStage → ℕ
    | .unused => 0 | .c1 _ => 1 | .c2 _ => 2 | .c3 _ _ => 3 | .c4 _ _ => 4
    | .c5 _ _ => 5 | .c6 _ _ => 6 | .c7 _ _ => 7 | .c8 _ _ => 8
  have hst_tag : ∀ {p st1 st2}, CtrlStageValid M st1 → CtrlStageValid M st2 →
      AtCtrlStage P p st1 → AtCtrlStage P p st2 → cTag st1 = cTag st2 := by
    intro p st1 st2 hv1 hv2 a1 a2
    have hcontra : ∀ x, P.getS p x = 0 → P.getS p x = 1 → False := fun x h0 h1 => by
      have := h0.symm.trans h1; exact absurd this (by decide)
    cases st1 with
    | unused =>
      cases st2 with
      | unused => rfl
      | c1 q => exact False.elim (hcontra q (a1.2.1 q) (by rw [a2.2.1, ite_eq_left rfl]))
      | _ => exfalso; have := a1.2.2 shESt (by decide); have := a2.2.2.1; omega
    | c1 q =>
      cases st2 with
      | unused => exact False.elim (hcontra q (a2.2.1 q) (by rw [a1.2.1, ite_eq_left rfl]))
      | c1 _ => rfl
      | _ => exfalso; have := a1.2.2 shESt (by decide); have := a2.2.2.1; omega
    | c2 q1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 _ => rfl
      | c3 q2 k2 =>
        simp only [ctrlStageValid_iff] at hv1
        exact False.elim (hcontra (M.numStates + k2)
          (by rw [a1.2.1, ite_eq_right (by omega)])
          (by rw [a2.2.1, ite_eq_left (Or.inr rfl)]))
      | _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
    | c3 q1 k1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 q2 =>
        simp only [ctrlStageValid_iff] at hv2
        exact False.elim (hcontra (M.numStates + k1)
          (by rw [a2.2.1, ite_eq_right (by omega)])
          (by rw [a1.2.1, ite_eq_left (Or.inr rfl)]))
      | c3 _ _ => rfl
      | _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
    | c4 q1 k1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 _ | c3 _ _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
      | c4 _ _ => rfl
      | c5 q2 k2 =>
        obtain ⟨_, ⟨_, _⟩⟩ := hv1
        exact False.elim (hcontra (shSAck M)
          (by rw [a1.2.1, ite_eq_right (by dsimp [shSAck_eq]; omega)])
          (by rw [a2.2.1, ite_eq_left (Or.inr (Or.inr rfl))]))
      | _ => exfalso; have := a1.2.2.2.2.1; have := a2.2.2.2.2.1; omega
    | c5 q1 k1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 _ | c3 _ _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
      | c4 q2 k2 =>
        obtain ⟨_, ⟨_, _⟩⟩ := hv2
        exact False.elim (hcontra (shSAck M)
          (by rw [a2.2.1, ite_eq_right (by dsimp [shSAck_eq]; omega)])
          (by rw [a1.2.1, ite_eq_left (Or.inr (Or.inr rfl))]))
      | c5 _ _ => rfl
      | _ => exfalso; have := a1.2.2.2.2.1; have := a2.2.2.2.2.1; omega
    | c6 q1 k1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 _ | c3 _ _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
      | c4 _ _ | c5 _ _ => exfalso; have := a1.2.2.2.2.1; have := a2.2.2.2.2.1; omega
      | c6 _ _ => rfl
      | c7 q2 k2 =>
        obtain ⟨_, ⟨_, _⟩⟩ := hv1
        exact False.elim (hcontra (shSFin M)
          (by rw [a1.2.1, ite_eq_right (by dsimp [shSAck_eq, shSFin_eq]; omega)])
          (by rw [a2.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]))
      | c8 _ _ => exfalso; have := a1.2.2.2.2.2; have := a2.2.2.2.2.2; omega
    | c7 q1 k1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 _ | c3 _ _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
      | c4 _ _ | c5 _ _ => exfalso; have := a1.2.2.2.2.1; have := a2.2.2.2.2.1; omega
      | c6 q2 k2 =>
        obtain ⟨_, ⟨_, _⟩⟩ := hv2
        exact False.elim (hcontra (shSFin M)
          (by rw [a2.2.1, ite_eq_right (by dsimp [shSAck_eq, shSFin_eq]; omega)])
          (by rw [a1.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]))
      | c7 _ _ => rfl
      | c8 _ _ => exfalso; have := a1.2.2.2.2.2; have := a2.2.2.2.2.2; omega
    | c8 q1 k1 =>
      cases st2 with
      | unused | c1 _ => exfalso; have := a2.2.2 shESt (by decide); have := a1.2.2.1; omega
      | c2 _ | c3 _ _ => exfalso; have := a1.2.2.2.1; have := a2.2.2.2.1; omega
      | c4 _ _ | c5 _ _ => exfalso; have := a1.2.2.2.2.1; have := a2.2.2.2.2.1; omega
      | c6 _ _ | c7 _ _ => exfalso; have := a1.2.2.2.2.2; have := a2.2.2.2.2.2; omega
      | c8 _ _ => rfl
  -- Use `ctrlP r1`, `ctrlP (r1+1)`, and active counter `cntP c (assign r1)` for `ph1 = ph2`.
  have hst_same := hst_tag (S.ctrlValid r1 ph1 ⟨r1, by omega⟩) (S.ctrlValid r1 ph2 ⟨r1, by omega⟩)
    (h1.2.1 ⟨r1, by omega⟩) (h2.2.1 ⟨r1, by omega⟩)
  cases ph1 <;> cases ph2 <;> try rfl
  all_goals
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte] at hst_same
    try (
      have hrl : r1 < S.ts.length := by
        first | exact h1.1 | exact h1.1.1 | exact h2.1 | exact h2.1.1
      simp only [↓reduceDIte, hrl] at hst_same
    )
    try (dsimp only [cTag] at hst_same; omega)
  -- Remaining pairs with same `ctrlStage` at `r1`:
  -- `(c3_0, c3_1)`, `(c5_1, c5_2, c5_3)`, `(c7_3, c7_0, ho1, ho2)`.
  all_goals
    first
    | (-- Distinguish by `ctrlP (r1 + 1)` (`ho1` vs `ho2` vs `c7_0`/`c7_3`)
       have hrl : r1 < S.ts.length := by
         first | exact h1.1 | exact h1.1.1
       have hns := hst_tag (S.ctrlValid r1 _ ⟨r1 + 1, by omega⟩)
         (S.ctrlValid r1 _ ⟨r1 + 1, by omega⟩)
         (h1.2.1 ⟨r1 + 1, by omega⟩) (h2.2.1 ⟨r1 + 1, by omega⟩)
       simp only [SharedRunSchedule.ctrlStage_eq, show ¬ r1 + 1 < r1 by omega,
         show ¬ r1 + 1 = r1 by omega, ↓reduceDIte] at hns
       dsimp only [cTag] at hns; omega)
    | (-- Distinguish by counter tuple at `cntP c (assign r1)`!
       have ⟨hrl, hid⟩ : ∃ hrl : r1 < S.ts.length, opIsIncDec S.ts[r1].op := by
         first | exact h1.1 | exact h2.1
       cases htop : S.ts[r1].op with
       | zero _ => rw [htop] at hid; exact False.elim hid
       | inc c =>
         have ha := h1.2.2 c (S.assign ⟨r1, hrl⟩)
         have hb := h2.2.2 c (S.assign ⟨r1, hrl⟩)
         simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
           and_self, ↓reduceIte] at ha hb
         have h1e := ha.1.symm.trans hb.1
         have h2e := ha.2.1.symm.trans hb.2.1
         have h3e := ha.2.2.1.symm.trans hb.2.2.1
         have h4e := ha.2.2.2.1.symm.trans hb.2.2.2.1
         simp at h1e h2e h3e h4e
       | dec c =>
         have ha := h1.2.2 c (S.assign ⟨r1, hrl⟩)
         have hb := h2.2.2 c (S.assign ⟨r1, hrl⟩)
         simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
           reduceCtorEq, false_and, and_self, ↓reduceIte] at ha hb
         have h1e := ha.1.symm.trans hb.1
         have h2e := ha.2.1.symm.trans hb.2.1
         have h3e := ha.2.2.1.symm.trans hb.2.2.1
         have h4e := ha.2.2.2.1.symm.trans hb.2.2.2.1
         simp at h1e h2e h3e h4e)

/-- When `honestMove r ph = none`, `ProfETurn ∨ ProfHalted` holds. -/
theorem SharedRunSchedule.isHonest_none_win {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph}, S.IsHonest P r ph → S.honestMove r ph = none →
    ProfETurn P ∨ ProfHalted P := by
  intro P r ph hhon hnone
  cases ph with
  | init => simp [SharedRunSchedule.honestMove_eq] at hnone
  | c1 =>
    left; left
    have hrle : r ≤ S.ts.length := hhon.1
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte] at hc
    exact ⟨S.ctrlP ⟨r, by omega⟩,
      ⟨S.qs ⟨r, by omega⟩, S.hqlt _, by rw [hc.2.1, ite_eq_left rfl]; decide⟩,
      by have := hc.2.2 shESt (by decide); rw [this]; decide⟩
  | c2 =>
    have hrle : r ≤ S.ts.length := hhon.1
    have hreq : r = S.ts.length := by
      by_contra hne; have hrl : r < S.ts.length := by omega
      simp [SharedRunSchedule.honestMove_eq, hrl] at hnone
    right; refine ⟨S.ctrlP ⟨r, by omega⟩, ?_, ?_⟩
    · have hc := hhon.2.1 ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte] at hc
      exact ⟨⟨⟨S.qs ⟨r, by omega⟩, S.hqlt _, by rw [hc.2.1, ite_eq_left rfl]; decide⟩, hc.2.2.1⟩,
        fun ⟨k, hk, h1⟩ => by
          rw [hc.2.1, ite_eq_right (by have := S.hqlt ⟨r, by omega⟩; omega)] at h1; simp at h1⟩
    · have hc := hhon.2.1 ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte] at hc
      have hqh : S.qs ⟨r, by omega⟩ = M.haltState := by
        rw [← S.hqlast]; congr 1; exact Fin.ext hreq
      rw [hc.2.1, ite_eq_left hqh.symm]; decide
  | c3_0 =>
    have hrl : r < S.ts.length := hhon.1
    cases htop : S.ts[r].op with
    | inc c => simp [SharedRunSchedule.honestMove_eq, hrl, htop] at hnone
    | dec c => simp [SharedRunSchedule.honestMove_eq, hrl, htop] at hnone
    | zero c =>
      left; right; right; left
      have hc := hhon.2.1 ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
      obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
      refine ⟨S.ctrlP ⟨r, by omega⟩,
        ⟨⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩,
          by rw [hc.2.2.2.1]; decide⟩, ?_⟩
      cases c
      · left; exact ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
          by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩
      · right; exact ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
          by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩
  | c3_1 =>
    obtain ⟨hrl, hid⟩ := hhon.1
    left; right; right; right; left
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
    obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
    cases htop : S.ts[r].op with
    | zero _ => rw [htop] at hid; exact False.elim hid
    | inc c =>
      have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte] at hch
      refine ⟨⟨S.ctrlP ⟨r, by omega⟩,
        ⟨⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩,
          by rw [hc.2.2.2.1]; decide⟩, ?_⟩, ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩⟩
      · cases c
        · exact Or.inl (Or.inl ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩)
        · exact Or.inl (Or.inr ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩)
      · cases c
        · exact Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
        · exact Or.inl (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
    | dec c =>
      have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
        reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
      refine ⟨⟨S.ctrlP ⟨r, by omega⟩,
        ⟨⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt,
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩,
          by rw [hc.2.2.2.1]; decide⟩, ?_⟩, ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩⟩
      · cases c
        · exact Or.inr (Or.inl ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩)
        · exact Or.inr (Or.inr ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
            by rw [hc.2.1, ite_eq_left (Or.inr rfl)]; decide⟩)
      · cases c
        · exact Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
        · exact Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
  | c4 => have hrl : r < S.ts.length := hhon.1; simp [SharedRunSchedule.honestMove_eq, hrl] at hnone
  | c5_1 =>
    have hrl : r < S.ts.length := hhon.1
    left; right; right; right; right; left
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
    obtain ⟨ht, _, _⟩ := S.htstep ⟨r, hrl⟩
    have hC5 : ProfC5 P (S.ctrlP ⟨r, by omega⟩) :=
      ⟨by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr rfl))]; decide, by rw [hc.2.2.2.2.1]; decide⟩
    refine ⟨⟨S.ctrlP ⟨r, by omega⟩, hC5⟩, ?_⟩
    cases htop : S.ts[r].op with
    | zero c =>
      left; refine ⟨S.ctrlP ⟨r, by omega⟩, hC5, ?_⟩
      cases c
      · left; exact ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
          by rw [hc.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide⟩
      · right; exact ⟨(S.tidx ⟨r, hrl⟩).val, (S.tidx ⟨r, hrl⟩).isLt, by rw [ht, htop],
          by rw [hc.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide⟩
    | inc c =>
      right; have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte] at hch
      refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), Or.inl ?_⟩
      cases c
      · exact Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
      · exact Or.inl (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
    | dec c =>
      right; have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
        reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
      refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), Or.inl ?_⟩
      cases c
      · exact Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
  | c5_2 =>
    obtain ⟨hrl, hid⟩ := hhon.1
    cases htop : S.ts[r].op with
    | zero _ => rw [htop] at hid; exact False.elim hid
    | inc _ | dec _ => simp [SharedRunSchedule.honestMove_eq, hrl, htop] at hnone
  | c5_3 =>
    obtain ⟨hrl, hid⟩ := hhon.1
    left; right; right; right; right; left
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
    have hC5 : ProfC5 P (S.ctrlP ⟨r, by omega⟩) :=
      ⟨by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr rfl))]; decide, by rw [hc.2.2.2.2.1]; decide⟩
    refine ⟨⟨S.ctrlP ⟨r, by omega⟩, hC5⟩, Or.inr ?_⟩
    cases htop : S.ts[r].op with
    | zero _ => rw [htop] at hid; exact False.elim hid
    | inc c =>
      have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte] at hch
      refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), Or.inr ?_⟩
      cases c
      · exact Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
      · exact Or.inl (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
    | dec c =>
      have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
        reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
      refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), Or.inr ?_⟩
      cases c
      · exact Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
  | c6 => have hrl : r < S.ts.length := hhon.1; simp [SharedRunSchedule.honestMove_eq, hrl] at hnone
  | c7_3 =>
    obtain ⟨hrl, hid⟩ := hhon.1
    left; right; right; right; right; right
    have hc := hhon.2.1 ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc
    refine ⟨⟨S.ctrlP ⟨r, by omega⟩,
      by rw [hc.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]; decide,
      by rw [hc.2.2.2.2.2]; decide⟩, ?_⟩
    cases htop : S.ts[r].op with
    | zero _ => rw [htop] at hid; exact False.elim hid
    | inc c =>
      have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte] at hch
      refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩
      cases c
      · exact Or.inl (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
      · exact Or.inl (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
    | dec c =>
      have hch := hhon.2.2 c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
        reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
      refine ⟨S.cntP c (S.assign ⟨r, hrl⟩), ?_⟩
      cases c
      · exact Or.inr (Or.inl ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
      · exact Or.inr (Or.inr ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1⟩)
  | c7_0 =>
    have hrl : r < S.ts.length := hhon.1; simp [SharedRunSchedule.honestMove_eq, hrl] at hnone
  | ho1 =>
    have hrl : r < S.ts.length := hhon.1
    left; left
    have hc := hhon.2.1 ⟨r + 1, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, show ¬ r + 1 < r by omega,
      show ¬ r + 1 = r by omega, ↓reduceDIte] at hc
    exact ⟨S.ctrlP ⟨r + 1, by omega⟩,
      ⟨S.qs ⟨r + 1, by omega⟩, S.hqlt _, by rw [hc.2.1, ite_eq_left rfl]; decide⟩,
      by have := hc.2.2 shESt (by decide); rw [this]; decide⟩
  | ho2 =>
    have hrl : r < S.ts.length := hhon.1
    left; right; left
    have hc1 := hhon.2.1 ⟨r, by omega⟩
    have hc2 := hhon.2.1 ⟨r + 1, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hc1
    simp only [SharedRunSchedule.ctrlStage_eq, show ¬ r + 1 < r by omega,
      show ¬ r + 1 = r by omega, ↓reduceDIte] at hc2
    exact ⟨⟨S.ctrlP ⟨r, by omega⟩,
      by rw [hc1.2.1, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]; decide,
      by rw [hc1.2.2.2.2.2]; decide⟩,
      ⟨S.ctrlP ⟨r + 1, by omega⟩,
        ⟨⟨S.qs ⟨r + 1, by omega⟩, S.hqlt _, by rw [hc2.2.1, ite_eq_left rfl]; decide⟩, hc2.2.2.1⟩,
        fun ⟨k, _, h1⟩ => by
          rw [hc2.2.1, ite_eq_right (by have := S.hqlt ⟨r + 1, by omega⟩; omega)] at h1
          simp at h1⟩⟩

/-- Honest System move strictly advances profile and preserves honesty. -/
theorem SharedRunSchedule.isHonest_stepS {M : MinskyMachine} (S : SharedRunSchedule M) :
    ∀ {P r ph a p}, S.IsHonest P r ph → S.honestMove r ph = some (a, .inr p) →
    P.addS p a ≠ P ∧ ∃ r' ph', S.IsHonest (P.addS p a) r' ph' := by
  intro P r ph a p ⟨hpv, hctrl, hcnt⟩ hmv
  have hneq_of_lt : (P.cntS p a).val < 2 → P.addS p a ≠ P := P.addS_ne_self_of_lt_two
  cases ph with
  | init =>
    have hr0 : r = 0 := hpv; subst hr0
    simp only [SharedRunSchedule.honestMove_eq, Option.some.injEq, Prod.mk.injEq,
      Sum.inr.injEq] at hmv
    obtain ⟨rfl, rfl⟩ := hmv
    have hc0 := hctrl (0 : Fin (S.ts.length + 1))
    simp only [SharedRunSchedule.ctrlStage_eq, Fin.val_zero, lt_irrefl, ↓reduceDIte] at hc0
    have hcnt0 : (P.cntS (S.ctrlP 0)
        ⟨S.qs 0, by have := S.hqlt 0; dsimp [shAS_eq]; omega⟩).val = 0 := by
      have h := hc0.2.1 (S.qs 0)
      simp only [SharedProfile.getS_eq, show S.qs 0 < shAS M by
        have := S.hqlt 0; dsimp [shAS_eq]; omega, ↓reduceDIte] at h
      rw [h]; rfl
    refine ⟨hneq_of_lt (by change (P.cntS (S.ctrlP 0) ⟨S.qs 0, _⟩).val < 2; omega),
      0, .c1, Nat.zero_le _, fun j => ?_, fun c u => ?_⟩
    · by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj; rw [hj0]
        simp only [SharedRunSchedule.ctrlStage_eq, Fin.val_zero, lt_irrefl, ↓reduceDIte]
        refine ⟨fun b hb => hc0.1 b hb, fun x => ?_, hc0.2.2⟩
        rw [P.getS_addS]
        by_cases hx : x = S.qs 0
        · simp [hx, hcnt0]
        · simp [hx, hc0.2.1 x]
      · have hst_eq : S.ctrlStage 0 .c1 j = S.ctrlStage 0 .init j := by
          dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne
          (fun heq => hj (congrArg Fin.val (S.ctrl_inj _ _ heq))) (hctrl j)
    · have hne := (S.ctrl_ne_cnt 0 c u).symm
      have h1 := atCntStage_addS_ne
        (a := ⟨S.qs 0, by have := S.hqlt 0; dsimp [shAS_eq]; omega⟩) hne (hcnt c u)
      simpa [SharedRunSchedule.cntTuple_eq] using h1
  | c2 =>
    by_cases hrl : r < S.ts.length
    · simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte,
        Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      have hcr := hctrl ⟨r, by omega⟩
      simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte] at hcr
      have hcnt0 : (P.cntS (S.ctrlP ⟨r, by omega⟩)
          ⟨M.numStates + (S.tidx ⟨r, hrl⟩).val, by dsimp [shAS_eq]; omega⟩).val = 0 := by
        have h := hcr.2.1 (M.numStates + (S.tidx ⟨r, hrl⟩).val)
        rw [ite_eq_right (by have := S.hqlt ⟨r, by omega⟩; omega)] at h
        simp only [SharedProfile.getS_eq, show M.numStates + (S.tidx ⟨r, hrl⟩).val < shAS M by
          dsimp [shAS_eq]; omega, ↓reduceDIte] at h
        rw [h]; rfl
      refine ⟨hneq_of_lt (by omega), r, .c3_0, hrl, fun j => ?_, fun c u => ?_⟩
      · by_cases hj : j.val = r
        · have hjr : j = ⟨r, by omega⟩ := Fin.ext hj; rw [hjr]
          simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl]
          refine ⟨fun b hb => hcr.1 b hb, fun x => ?_, hcr.2.2⟩
          rw [P.getS_addS]
          by_cases hx : x = M.numStates + (S.tidx ⟨r, hrl⟩).val
          · simp [hx, hcnt0]
          · simp [hx, hcr.2.1 x]
        · have hst_eq : S.ctrlStage r .c3_0 j = S.ctrlStage r .c2 j := by
            dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
          rw [hst_eq]
          exact atCtrlStage_addS_ne
            (fun heq => hj (congrArg Fin.val (S.ctrl_inj _ _ heq))) (hctrl j)
      · have hne := (S.ctrl_ne_cnt ⟨r, by omega⟩ c u).symm
        have h1 := atCntStage_addS_ne
          (a := ⟨M.numStates + (S.tidx ⟨r, hrl⟩).val, by dsimp [shAS_eq]; omega⟩) hne (hcnt c u)
        simpa [SharedRunSchedule.cntTuple_eq] using h1
    · simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte] at hmv; cases hmv
  | c3_0 =>
    have hrl : r < S.ts.length := hpv
    simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte] at hmv
    cases htop : S.ts[r].op with
    | zero _ => rw [htop] at hmv; cases hmv
    | inc c =>
      rw [htop] at hmv
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      have hch := hcnt c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte] at hch
      have hcnt0 : (P.cntS (S.cntP c (S.assign ⟨r, hrl⟩)) ⟨shA1 M c, by
          cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega⟩).val = 0 := by
        have h := hch.1
        simp only [SharedProfile.getS_eq, show shA1 M c < shAS M by
          cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega, ↓reduceDIte] at h
        rw [h]; rfl
      refine ⟨hneq_of_lt (by omega), r, .c3_1, ⟨hrl, by rw [htop]; trivial⟩,
        fun j => ?_, fun c' u => ?_⟩
      · have hst_eq : S.ctrlStage r .c3_1 j = S.ctrlStage r .c3_0 j := rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
      · by_cases heq : c' = c ∧ u = S.assign ⟨r, hrl⟩
        · obtain ⟨rfl, rfl⟩ := heq
          simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte]
          refine ⟨by rw [P.getS_addS, ite_eq_left ⟨rfl, rfl⟩]; exact Fin.ext (by simp [hcnt0]),
            hch.2.1,
            by rw [P.getS_addS, ite_eq_right (by cases c' <;> dsimp [shA1_eq, shA2_eq] <;> omega)]
               exact hch.2.2.1,
            hch.2.2.2.1, fun x hx1 hx2 => by
              rw [P.getS_addS, ite_eq_right (fun hc => hx1 hc.2)]; exact hch.2.2.2.2.1 x hx1 hx2,
            hch.2.2.2.2.2⟩
        · have htu_eq : S.cntTuple r .c3_1 c' u = S.cntTuple r .c3_0 c' u := by
            dsimp only [SharedRunSchedule.cntTuple_eq]
            simp only [↓reduceDIte, hrl, htop]
            have h1 : ¬ (c = c' ∧ u = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
            simp [h1]
          rw [htu_eq]
          have hne : S.cntP c' u ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
            by_cases hcc : c' = c
            · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
            · cases c' <;> cases c
              · exact absurd rfl hcc
              · exact S.cnt_ne_cnt _ _ hp
              · exact S.cnt_ne_cnt _ _ hp.symm
              · exact absurd rfl hcc
          exact atCntStage_addS_ne hne (hcnt c' u)
    | dec c =>
      rw [htop] at hmv
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      have hch := hcnt c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
        reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
      have hcnt1 : (P.cntS (S.cntP c (S.assign ⟨r, hrl⟩)) ⟨shA1 M c, by
          cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega⟩).val = 1 := by
        have h := hch.1
        simp only [SharedProfile.getS_eq, show shA1 M c < shAS M by
          cases c <;> dsimp [shAS_eq, shA1_eq] <;> omega, ↓reduceDIte] at h
        rw [h]; rfl
      refine ⟨hneq_of_lt (by omega), r, .c3_1, ⟨hrl, by rw [htop]; trivial⟩,
        fun j => ?_, fun c' u => ?_⟩
      · have hst_eq : S.ctrlStage r .c3_1 j = S.ctrlStage r .c3_0 j := rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
      · by_cases heq : c' = c ∧ u = S.assign ⟨r, hrl⟩
        · obtain ⟨rfl, rfl⟩ := heq
          simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
            reduceCtorEq, false_and, and_self, ↓reduceIte]
          refine ⟨by rw [P.getS_addS, ite_eq_left ⟨rfl, rfl⟩]; exact Fin.ext (by simp [hcnt1]),
            hch.2.1,
            by rw [P.getS_addS, ite_eq_right (by cases c' <;> dsimp [shA1_eq, shA2_eq] <;> omega)]
               exact hch.2.2.1,
            hch.2.2.2.1, fun x hx1 hx2 => by
              rw [P.getS_addS, ite_eq_right (fun hc => hx1 hc.2)]; exact hch.2.2.2.2.1 x hx1 hx2,
            hch.2.2.2.2.2⟩
        · have htu_eq : S.cntTuple r .c3_1 c' u = S.cntTuple r .c3_0 c' u := by
            dsimp only [SharedRunSchedule.cntTuple_eq]
            simp only [↓reduceDIte, hrl, htop]
            have h1 : ¬ (c = c' ∧ u = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
            simp [h1]
          rw [htu_eq]
          have hne : S.cntP c' u ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
            by_cases hcc : c' = c
            · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
            · cases c' <;> cases c
              · exact absurd rfl hcc
              · exact S.cnt_ne_cnt _ _ hp
              · exact S.cnt_ne_cnt _ _ hp.symm
              · exact absurd rfl hcc
          exact atCntStage_addS_ne hne (hcnt c' u)
  | c4 =>
    have hrl : r < S.ts.length := hpv
    simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
    obtain ⟨rfl, rfl⟩ := hmv
    have hcr := hctrl ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
    have hcnt0 : (P.cntS (S.ctrlP ⟨r, by omega⟩)
        ⟨shSAck M, by dsimp [shAS_eq, shSAck_eq]; omega⟩).val = 0 := by
      have h := hcr.2.1 (shSAck M)
      rw [ite_eq_right (by
        have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
        dsimp [shSAck_eq]; omega)] at h
      simp only [SharedProfile.getS_eq, show shSAck M < shAS M by
        dsimp [shAS_eq, shSAck_eq]; omega, ↓reduceDIte] at h
      rw [h]; rfl
    refine ⟨hneq_of_lt (by omega), r, .c5_1, hrl, fun j => ?_, fun c u => ?_⟩
    · by_cases hj : j.val = r
      · have hjr : j = ⟨r, by omega⟩ := Fin.ext hj; rw [hjr]
        simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl]
        refine ⟨fun b hb => hcr.1 b hb, fun x => ?_, hcr.2.2⟩
        rw [P.getS_addS]
        by_cases hx : x = shSAck M
        · simp only [Nat.add_zero] at hx hcnt0 ⊢; simp [hx, hcnt0]
        · simp only [Nat.add_zero] at hx ⊢; simp [hx, hcr.2.1 x]
      · have hst_eq : S.ctrlStage r .c5_1 j = S.ctrlStage r .c4 j := by
          dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne
          (fun heq => hj (congrArg Fin.val (S.ctrl_inj _ _ heq))) (hctrl j)
    · have hne := (S.ctrl_ne_cnt ⟨r, by omega⟩ c u).symm
      have h1 := atCntStage_addS_ne (a := ⟨shSAck M, by dsimp [shAS_eq, shSAck_eq]; omega⟩)
        hne (hcnt c u)
      simpa [SharedRunSchedule.cntTuple_eq] using h1
  | c5_2 =>
    have hrl : r < S.ts.length := hpv.1
    simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte] at hmv
    cases htop : S.ts[r].op with
    | zero _ => rw [htop] at hmv; cases hmv
    | inc c =>
      rw [htop] at hmv
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      have hch := hcnt c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte] at hch
      have hcnt0 : (P.cntS (S.cntP c (S.assign ⟨r, hrl⟩)) ⟨shA2 M c, by
          cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega⟩).val = 0 := by
        have h := hch.2.2.1
        simp only [SharedProfile.getS_eq, show shA2 M c < shAS M by
          cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega, ↓reduceDIte] at h
        rw [h]; rfl
      refine ⟨hneq_of_lt (by omega), r, .c5_3, ⟨hrl, by rw [htop]; trivial⟩,
        fun j => ?_, fun c' u => ?_⟩
      · have hst_eq : S.ctrlStage r .c5_3 j = S.ctrlStage r .c5_2 j := rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
      · by_cases heq : c' = c ∧ u = S.assign ⟨r, hrl⟩
        · obtain ⟨rfl, rfl⟩ := heq
          simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop, and_self, ↓reduceIte]
          refine ⟨by
            rw [P.getS_addS, ite_eq_right (by cases c' <;> dsimp [shA1_eq, shA2_eq] <;> omega)]
            exact hch.1,
            hch.2.1,
            by rw [P.getS_addS, ite_eq_left ⟨rfl, rfl⟩]; exact Fin.ext (by simp [hcnt0]),
            hch.2.2.2.1, fun x hx1 hx2 => by
              rw [P.getS_addS, ite_eq_right (fun hc => hx2 hc.2)]; exact hch.2.2.2.2.1 x hx1 hx2,
            hch.2.2.2.2.2⟩
        · have htu_eq : S.cntTuple r .c5_3 c' u = S.cntTuple r .c5_2 c' u := by
            dsimp only [SharedRunSchedule.cntTuple_eq]
            simp only [↓reduceDIte, hrl, htop]
            have h1 : ¬ (c = c' ∧ u = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
            simp [h1]
          rw [htu_eq]
          have hne : S.cntP c' u ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
            by_cases hcc : c' = c
            · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
            · cases c' <;> cases c
              · exact absurd rfl hcc
              · exact S.cnt_ne_cnt _ _ hp
              · exact S.cnt_ne_cnt _ _ hp.symm
              · exact absurd rfl hcc
          exact atCntStage_addS_ne hne (hcnt c' u)
    | dec c =>
      rw [htop] at hmv
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      have hch := hcnt c (S.assign ⟨r, hrl⟩)
      simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
        reduceCtorEq, false_and, and_self, ↓reduceIte] at hch
      have hcnt1 : (P.cntS (S.cntP c (S.assign ⟨r, hrl⟩)) ⟨shA2 M c, by
          cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega⟩).val = 1 := by
        have h := hch.2.2.1
        simp only [SharedProfile.getS_eq, show shA2 M c < shAS M by
          cases c <;> dsimp [shAS_eq, shA2_eq] <;> omega, ↓reduceDIte] at h
        rw [h]; rfl
      refine ⟨hneq_of_lt (by omega), r, .c5_3, ⟨hrl, by rw [htop]; trivial⟩,
        fun j => ?_, fun c' u => ?_⟩
      · have hst_eq : S.ctrlStage r .c5_3 j = S.ctrlStage r .c5_2 j := rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne (S.ctrl_ne_cnt j c (S.assign ⟨r, hrl⟩)) (hctrl j)
      · by_cases heq : c' = c ∧ u = S.assign ⟨r, hrl⟩
        · obtain ⟨rfl, rfl⟩ := heq
          simp only [SharedRunSchedule.cntTuple_eq, hrl, ↓reduceDIte, htop,
            reduceCtorEq, false_and, and_self, ↓reduceIte]
          refine ⟨by
            rw [P.getS_addS, ite_eq_right (by cases c' <;> dsimp [shA1_eq, shA2_eq] <;> omega)]
            exact hch.1,
            hch.2.1,
            by rw [P.getS_addS, ite_eq_left ⟨rfl, rfl⟩]; exact Fin.ext (by simp [hcnt1]),
            hch.2.2.2.1, fun x hx1 hx2 => by
              rw [P.getS_addS, ite_eq_right (fun hc => hx2 hc.2)]; exact hch.2.2.2.2.1 x hx1 hx2,
            hch.2.2.2.2.2⟩
        · have htu_eq : S.cntTuple r .c5_3 c' u = S.cntTuple r .c5_2 c' u := by
            dsimp only [SharedRunSchedule.cntTuple_eq]
            simp only [↓reduceDIte, hrl, htop]
            have h1 : ¬ (c = c' ∧ u = S.assign ⟨r, hrl⟩) := fun ⟨hc, hu⟩ => heq ⟨hc.symm, hu⟩
            simp [h1]
          rw [htu_eq]
          have hne : S.cntP c' u ≠ S.cntP c (S.assign ⟨r, hrl⟩) := fun hp => by
            by_cases hcc : c' = c
            · subst hcc; exact heq ⟨rfl, S.cnt_inj _ _ _ hp⟩
            · cases c' <;> cases c
              · exact absurd rfl hcc
              · exact S.cnt_ne_cnt _ _ hp
              · exact S.cnt_ne_cnt _ _ hp.symm
              · exact absurd rfl hcc
          exact atCntStage_addS_ne hne (hcnt c' u)
  | c6 =>
    have hrl : r < S.ts.length := hpv
    simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
    obtain ⟨rfl, rfl⟩ := hmv
    have hcr := hctrl ⟨r, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, lt_irrefl, ↓reduceDIte, hrl] at hcr
    have hcnt0 : (P.cntS (S.ctrlP ⟨r, by omega⟩)
        ⟨shSFin M, by dsimp [shAS_eq, shSFin_eq]; omega⟩).val = 0 := by
      have h := hcr.2.1 (shSFin M)
      rw [ite_eq_right (by
        have := S.hqlt ⟨r, by omega⟩; have := (S.tidx ⟨r, hrl⟩).isLt
        dsimp [shSAck_eq, shSFin_eq]; omega)] at h
      simp only [SharedProfile.getS_eq, show shSFin M < shAS M by
        dsimp [shAS_eq, shSFin_eq]; omega, ↓reduceDIte] at h
      rw [h]; rfl
    have hnext : ∃ ph', S.PhaseValid r ph' ∧ (ph' = .c7_3 ∨ ph' = .c7_0) ∧
        ∀ c u, S.cntTuple r ph' c u = S.cntTuple r .c6 c u := by
      cases htop : S.ts[r].op with
      | inc _ | dec _ =>
        exact ⟨.c7_3, ⟨hrl, by rw [htop]; trivial⟩, Or.inl rfl,
          fun c u => by simp [SharedRunSchedule.cntTuple_eq]⟩
      | zero _ =>
        refine ⟨.c7_0, hrl, Or.inr rfl, fun c u => ?_⟩
        simp [SharedRunSchedule.cntTuple_eq, hrl, htop]
    obtain ⟨ph', hpv', hph'_eq, hcnt_eq⟩ := hnext
    refine ⟨hneq_of_lt (by omega), r, ph', hpv', fun j => ?_, fun c u => ?_⟩
    · by_cases hj : j.val = r
      · have hjr : j = ⟨r, by omega⟩ := Fin.ext hj; rw [hjr]
        have hst_p : S.ctrlStage r ph' ⟨r, by omega⟩ =
            .c7 (S.qs ⟨r, by omega⟩) (S.tidx ⟨r, hrl⟩).val := by
          rcases hph'_eq with rfl | rfl <;> simp [SharedRunSchedule.ctrlStage_eq, hrl]
        rw [hst_p]
        refine ⟨fun b hb => hcr.1 b hb, fun x => ?_, hcr.2.2⟩
        rw [P.getS_addS]
        by_cases hx : x = shSFin M
        · dsimp only [shSFin_eq] at hx hcnt0 ⊢; simp [hx, hcnt0]
        · dsimp only [shSFin_eq] at hx ⊢; simp [hx, hcr.2.1 x]
      · have hst_eq : S.ctrlStage r ph' j = S.ctrlStage r .c6 j := by
          rcases hph'_eq with rfl | rfl <;>
            (dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl)
        rw [hst_eq]
        exact atCtrlStage_addS_ne
          (fun heq => hj (congrArg Fin.val (S.ctrl_inj _ _ heq))) (hctrl j)
    · rw [hcnt_eq]
      exact atCntStage_addS_ne (S.ctrl_ne_cnt ⟨r, by omega⟩ c u).symm (hcnt c u)
  | c7_0 =>
    have hrl : r < S.ts.length := hpv
    simp only [SharedRunSchedule.honestMove_eq, hrl, ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hmv
    obtain ⟨rfl, rfl⟩ := hmv
    have hc1 := hctrl ⟨r + 1, by omega⟩
    simp only [SharedRunSchedule.ctrlStage_eq, show ¬ r + 1 < r by omega,
      show ¬ r + 1 = r by omega, ↓reduceDIte] at hc1
    have hcnt0 : (P.cntS (S.ctrlP ⟨r + 1, by omega⟩) ⟨S.qs ⟨r + 1, by omega⟩, by
        have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shAS_eq]; omega⟩).val = 0 := by
      have h := hc1.2.1 (S.qs ⟨r + 1, by omega⟩)
      simp only [SharedProfile.getS_eq, show S.qs ⟨r + 1, by omega⟩ < shAS M by
        have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shAS_eq]; omega, ↓reduceDIte] at h
      rw [h]; rfl
    refine ⟨hneq_of_lt (by omega), r, .ho1, hrl, fun j => ?_, fun c u => ?_⟩
    · by_cases hj : j.val = r + 1
      · have hj1 : j = ⟨r + 1, by omega⟩ := Fin.ext hj; rw [hj1]
        simp only [SharedRunSchedule.ctrlStage_eq, show ¬ r + 1 < r by omega,
          show ¬ r + 1 = r by omega, ↓reduceDIte]
        refine ⟨fun b hb => hc1.1 b hb, fun x => ?_, hc1.2.2⟩
        rw [P.getS_addS]
        by_cases hx : x = S.qs ⟨r + 1, by omega⟩
        · simp [hx, hcnt0]
        · simp [hx, hc1.2.1 x]
      · have hst_eq : S.ctrlStage r .ho1 j = S.ctrlStage r .c7_0 j := by
          dsimp only [SharedRunSchedule.ctrlStage_eq]; split_ifs <;> rfl
        rw [hst_eq]
        exact atCtrlStage_addS_ne
          (fun heq => hj (congrArg Fin.val (S.ctrl_inj _ _ heq))) (hctrl j)
    · have h1 := atCntStage_addS_ne
        (a := ⟨S.qs ⟨r + 1, by omega⟩, by have := S.hqlt ⟨r + 1, by omega⟩; dsimp [shAS_eq]; omega⟩)
        (S.ctrl_ne_cnt ⟨r + 1, by omega⟩ c u).symm (hcnt c u)
      simpa [SharedRunSchedule.cntTuple_eq] using h1
  | _ => simp [SharedRunSchedule.honestMove_eq] at hmv

end Papers.arxiv_2307_04499
