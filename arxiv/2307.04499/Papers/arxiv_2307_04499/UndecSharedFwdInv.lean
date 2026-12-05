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

/-!
# Control and Counter Stage Invariants for `SharedSynth(FO^2[~])`

Defines the honest control and counter process stage invariants (`CtrlStage`, `AtCtrlStage`,
`AtCntStage`, `HPhase`) and per-process local soundness lemmas for Theorem 5.
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Control and counter process stage invariants -/

/-- Control-process protocol stage in the shared-process simulation. -/
inductive CtrlStage
  | unused
  | c1 (q : ℕ)
  | c2 (q : ℕ)
  | c3 (q k : ℕ)
  | c4 (q k : ℕ)
  | c5 (q k : ℕ)
  | c6 (q k : ℕ)
  | c7 (q k : ℕ)
  | c8 (q k : ℕ)
deriving DecidableEq

/-- Validity of a control stage relative to `M`. -/
@[expose] def CtrlStageValid (M : MinskyMachine) : CtrlStage → Prop
  | .unused => True
  | .c1 q | .c2 q => q < M.numStates
  | .c3 q k | .c4 q k | .c5 q k | .c6 q k | .c7 q k | .c8 q k =>
      q < M.numStates ∧ ∃ hk : k < M.trans.length, M.trans[k].src = q

/-- Profile invariant stating that process `p` is at control stage `st`. -/
@[expose] def AtCtrlStage {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p : Fin nSE) (st : CtrlStage) : Prop :=
  (∀ b ≥ 4, P.getE p b = 0) ∧
  match st with
  | .unused => (∀ a, P.getS p a = 0) ∧ (∀ b < 4, P.getE p b = 0)
  | .c1 q =>
      (∀ a, P.getS p a = if a = q then 1 else 0) ∧
      (∀ b < 4, P.getE p b = 0)
  | .c2 q =>
      (∀ a, P.getS p a = if a = q then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ P.getE p shETr = 0 ∧ P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
  | .c3 q k =>
      (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ P.getE p shETr = 0 ∧ P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
  | .c4 q k =>
      (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
      P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
  | .c5 q k =>
      (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k ∨ a = shSAck M then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
      P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
  | .c6 q k =>
      (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k ∨ a = shSAck M then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
      1 ≤ (P.getE p shEAck).val ∧ P.getE p shEFin = 0
  | .c7 q k =>
      (∀ a, P.getS p a =
        if a = q ∨ a = M.numStates + k ∨ a = shSAck M ∨ a = shSFin M then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
      1 ≤ (P.getE p shEAck).val ∧ P.getE p shEFin = 0
  | .c8 q k =>
      (∀ a, P.getS p a =
        if a = q ∨ a = M.numStates + k ∨ a = shSAck M ∨ a = shSFin M then 1 else 0) ∧
      1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
      1 ≤ (P.getE p shEAck).val ∧ 1 ≤ (P.getE p shEFin).val

/-- Profile invariant stating that process `p` holds counter-`c` tuple `v`. -/
@[expose] def AtCntStage {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (c : Bool) (p : Fin nSE) (v : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Prop :=
  P.getS p (shA1 M c) = v.1 ∧ P.getE p (shB1 c) = v.2.1 ∧
  P.getS p (shA2 M c) = v.2.2.1 ∧ P.getE p (shB2 c) = v.2.2.2 ∧
  (∀ a, a ≠ shA1 M c → a ≠ shA2 M c → P.getS p a = 0) ∧
  (∀ b, b ≠ shB1 c → b ≠ shB2 c → P.getE p b = 0)

/-- Predicate characterizing the nine legal honest counter tuples. -/
@[expose] def CntTupleValid (v : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Prop :=
  v = (0, 0, 0, 0) ∨ v = (1, 0, 0, 0) ∨ v = (1, 1, 0, 0) ∨ v = (1, 1, 1, 0) ∨
  v = (1, 1, 1, 1) ∨ v = (2, 1, 1, 1) ∨ v = (2, 2, 1, 1) ∨ v = (2, 2, 2, 1) ∨ v = (2, 2, 2, 2)

theorem atCtrlStage_addS_ne {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {p p' : Fin nSE} {a : Fin (shAS M)} {st : CtrlStage} (hne : p' ≠ p)
    (h : AtCtrlStage P p' st) : AtCtrlStage (P.addS p a) p' st := by
  have hS : ∀ x, (P.addS p a).getS p' x = P.getS p' x := fun x => by
    rw [P.getS_addS, ite_eq_right (fun hc => hne hc.1)]
  cases st <;> simp only [AtCtrlStage, hS, SharedProfile.getE_addS] at h ⊢ <;> exact h

theorem atCtrlStage_addE_ne {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {p p' : Fin nSE} {b : Fin 8} {st : CtrlStage} (hne : p' ≠ p)
    (h : AtCtrlStage P p' st) : AtCtrlStage (P.addE p b) p' st := by
  have hE : ∀ x, (P.addE p b).getE p' x = P.getE p' x := fun x => by
    rw [P.getE_addE, ite_eq_right (fun hc => hne hc.1)]
  cases st <;> simp only [AtCtrlStage, hE, SharedProfile.getS_addE] at h ⊢ <;> exact h

theorem atCntStage_addS_ne {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {p p' : Fin nSE} {a : Fin (shAS M)} {c : Bool} {v : Fin 3 × Fin 3 × Fin 3 × Fin 3}
    (hne : p' ≠ p) (h : AtCntStage P c p' v) : AtCntStage (P.addS p a) c p' v := by
  have hS : ∀ x, (P.addS p a).getS p' x = P.getS p' x := fun x => by
    rw [P.getS_addS, ite_eq_right (fun hc => hne hc.1)]
  simp only [AtCntStage, hS, SharedProfile.getE_addS] at h ⊢; exact h

theorem atCntStage_addE_ne {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {p p' : Fin nSE} {b : Fin 8} {c : Bool} {v : Fin 3 × Fin 3 × Fin 3 × Fin 3}
    (hne : p' ≠ p) (h : AtCntStage P c p' v) : AtCntStage (P.addE p b) c p' v := by
  have hE : ∀ x, (P.addE p b).getE p' x = P.getE p' x := fun x => by
    rw [P.getE_addE, ite_eq_right (fun hc => hne hc.1)]
  simp only [AtCntStage, hE, SharedProfile.getS_addE] at h ⊢; exact h

theorem atCtrlStage_no_cnt {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {p : Fin nSE} {st : CtrlStage} (hv : CtrlStageValid M st) (h : AtCtrlStage P p st) :
    (∀ c, P.getS p (shA1 M c) = 0 ∧ P.getS p (shA2 M c) = 0 ∧
      P.getE p (shB1 c) = 0 ∧ P.getE p (shB2 c) = 0) ∧
    (∀ c, ¬ ProfHasSysCnt P c p ∧ ¬ ProfHasEnvCnt P c p ∧ ¬ ProfONE P c p) ∧
    ¬ ProfMidAny P p ∧ ¬ ProfIs1 P p ∧ ¬ ProfIs2 P p ∧ ¬ ProfIs3 P p := by
  have h0 : ∀ c, P.getS p (shA1 M c) = 0 ∧ P.getS p (shA2 M c) = 0 ∧
      P.getE p (shB1 c) = 0 ∧ P.getE p (shB2 c) = 0 := by
    intro c
    have hb1 : P.getE p (shB1 c) = 0 := h.1 (shB1 c) (by cases c <;> simp [shB1_eq])
    have hb2 : P.getE p (shB2 c) = 0 := h.1 (shB2 c) (by cases c <;> simp [shB2_eq])
    refine ⟨?_, ?_, hb1, hb2⟩
    · cases st with
      | unused => exact h.2.1 _
      | c1 q | c2 q =>
        rw [h.2.1, ite_eq_right]; dsimp [CtrlStageValid] at hv
        cases c <;> dsimp [shA1_eq] <;> omega
      | c3 q k | c4 q k =>
        rw [h.2.1, ite_eq_right]; obtain ⟨hq, hk, _⟩ := hv
        cases c <;> dsimp [shA1_eq] <;> omega
      | c5 q k | c6 q k =>
        rw [h.2.1, ite_eq_right]; obtain ⟨hq, hk, _⟩ := hv
        cases c <;> dsimp [shA1_eq, shSAck_eq] <;> omega
      | c7 q k | c8 q k =>
        rw [h.2.1, ite_eq_right]; obtain ⟨hq, hk, _⟩ := hv
        cases c <;> dsimp [shA1_eq, shSAck_eq, shSFin_eq] <;> omega
    · cases st with
      | unused => exact h.2.1 _
      | c1 q | c2 q =>
        rw [h.2.1, ite_eq_right]; dsimp [CtrlStageValid] at hv
        cases c <;> dsimp [shA2_eq] <;> omega
      | c3 q k | c4 q k =>
        rw [h.2.1, ite_eq_right]; obtain ⟨hq, hk, _⟩ := hv
        cases c <;> dsimp [shA2_eq] <;> omega
      | c5 q k | c6 q k =>
        rw [h.2.1, ite_eq_right]; obtain ⟨hq, hk, _⟩ := hv
        cases c <;> dsimp [shA2_eq, shSAck_eq] <;> omega
      | c7 q k | c8 q k =>
        rw [h.2.1, ite_eq_right]; obtain ⟨hq, hk, _⟩ := hv
        cases c <;> dsimp [shA2_eq, shSAck_eq, shSFin_eq] <;> omega
  have hnoS : ∀ c, ¬ ProfHasSysCnt P c p := fun c => by
    simp [profHasSysCnt_iff, (h0 c).1, (h0 c).2.1]
  have hnoE : ∀ c, ¬ ProfHasEnvCnt P c p := fun c => by
    simp [profHasEnvCnt_iff, (h0 c).2.2.1, (h0 c).2.2.2]
  have hnoCS : ∀ {c x1 y1 x2 y2}, ProfCntState P c x1 y1 x2 y2 p → x1 ≠ 0 → False :=
    fun {c _ _ _ _} hcs hx => hx (by rw [← hcs.1, (h0 c).1])
  refine ⟨h0, fun c => ⟨hnoS c, hnoE c, fun hcs => hnoCS hcs (by decide)⟩, ?_, ?_, ?_, ?_⟩
  · rintro ((⟨h | h | h⟩ | ⟨h | h | h⟩) | (⟨h | h | h⟩ | ⟨h | h | h⟩)) <;>
      exact hnoCS h (by decide)
  · rintro ((h | h) | (h | h)) <;> exact hnoCS h (by decide)
  · rintro ((h | h) | (h | h)) <;> exact hnoCS h (by decide)
  · rintro ((h | h) | (h | h)) <;> exact hnoCS h (by decide)

theorem atCtrlStage_no_localErr {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {p : Fin nSE} {st : CtrlStage} (hv : CtrlStageValid M st) (h : AtCtrlStage P p st) :
    ¬ ProfLocalSErr P p ∧ ¬ ProfLocalEErr P p := by
  have ⟨h0, hnc, _, _, _, _⟩ := atCtrlStage_no_cnt hv h
  have hnoMixS : ¬ (((ProfHasSysCtrl P p ∧ ProfHasSysCnt P false p) ∨
      (ProfHasSysCtrl P p ∧ ProfHasSysCnt P true p)) ∨
      (ProfHasSysCnt P false p ∧ ProfHasSysCnt P true p)) := by
    rintro ((⟨_, h1⟩ | ⟨_, h1⟩) | ⟨h1, _⟩)
    · exact (hnc false).1 h1
    · exact (hnc true).1 h1
    · exact (hnc false).1 h1
  have hnoCntS : ∀ c, ¬ ((2 ≤ (P.getS p (shA1 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB2 c)).val) ∨
      (1 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB1 c)).val) ∨
      (2 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 2 ≤ (P.getE p (shB1 c)).val)) := fun c => by
    simp [(h0 c).1, (h0 c).2.1]
  have hnoCntE : ∀ c, ¬ ((1 ≤ (P.getE p (shB1 c)).val ∧ ¬ 1 ≤ (P.getS p (shA1 M c)).val) ∨
      (2 ≤ (P.getE p (shB1 c)).val ∧ ¬ 2 ≤ (P.getS p (shA1 M c)).val) ∨
      (1 ≤ (P.getE p (shB2 c)).val ∧ ¬ 1 ≤ (P.getS p (shA2 M c)).val) ∨
      (2 ≤ (P.getE p (shB2 c)).val ∧ ¬ 2 ≤ (P.getS p (shA2 M c)).val)) := fun c => by
    simp [(h0 c).2.2.1, (h0 c).2.2.2]
  constructor
  · rintro (hm | (h2s | h2t | hbt | hsa | hsf) | hcf | hct)
    · exact hnoMixS hm
    · obtain ⟨q1, hq1, q2, hq2, hne, h1, h2⟩ := h2s
      cases st with
      | unused => rw [h.2.1] at h1; simp at h1
      | c1 q | c2 q =>
        rw [h.2.1] at h1 h2; split_ifs at h1 h2 <;> simp_all
      | c3 q k | c4 q k =>
        rw [h.2.1] at h1 h2
        split_ifs at h1 h2 <;>
          [omega; exact absurd h2 (by decide); exact absurd h1 (by decide);
            exact absurd h1 (by decide)]
      | c5 q k | c6 q k =>
        rw [h.2.1] at h1 h2; dsimp only [shSAck_eq] at h1 h2
        split_ifs at h1 h2 <;>
          [omega; exact absurd h2 (by decide); exact absurd h1 (by decide);
            exact absurd h1 (by decide)]
      | c7 q k | c8 q k =>
        rw [h.2.1] at h1 h2; dsimp only [shSAck_eq, shSFin_eq] at h1 h2
        split_ifs at h1 h2 <;>
          [omega; exact absurd h2 (by decide); exact absurd h1 (by decide);
            exact absurd h1 (by decide)]
    · obtain ⟨k1, hk1, k2, hk2, hne, h1, h2⟩ := h2t
      cases st with
      | unused => rw [h.2.1] at h1; simp at h1
      | c1 q | c2 q =>
        dsimp [CtrlStageValid] at hv; rw [h.2.1] at h1
        split_ifs at h1 <;> [omega; exact absurd h1 (by decide)]
      | c3 q k | c4 q k =>
        obtain ⟨hq, hk, _⟩ := hv; rw [h.2.1] at h1 h2
        split_ifs at h1 h2 <;>
          [omega; exact absurd h2 (by decide); exact absurd h1 (by decide);
            exact absurd h1 (by decide)]
      | c5 q k | c6 q k =>
        obtain ⟨hq, hk, _⟩ := hv; rw [h.2.1] at h1 h2; dsimp only [shSAck_eq] at h1 h2
        split_ifs at h1 h2 <;>
          [omega; exact absurd h2 (by decide); exact absurd h1 (by decide);
            exact absurd h1 (by decide)]
      | c7 q k | c8 q k =>
        obtain ⟨hq, hk, _⟩ := hv; rw [h.2.1] at h1 h2; dsimp only [shSAck_eq, shSFin_eq] at h1 h2
        split_ifs at h1 h2 <;>
          [omega; exact absurd h2 (by decide); exact absurd h1 (by decide);
            exact absurd h1 (by decide)]
    · obtain ⟨k1, hk1, htr, hbad⟩ := hbt
      cases st with
      | unused => rw [h.2.1] at htr; simp at htr
      | c1 q | c2 q =>
        dsimp [CtrlStageValid] at hv; rw [h.2.1] at htr
        split_ifs at htr <;> [omega; exact absurd htr (by decide)]
      | c3 q k | c4 q k | c5 q k | c6 q k | c7 q k | c8 q k =>
        obtain ⟨hq, hk, hsrc⟩ := hv
        have hk1eq : k1 = k := by
          rw [h.2.1] at htr; split_ifs at htr <;> try exact absurd htr (by decide)
          dsimp [shSAck_eq, shSFin_eq] at *; omega
        subst hk1eq
        rcases hbad with hns | hne
        · apply hns; rw [h.2.1, ite_eq_left (Or.inl hsrc)]; decide
        · exact hne h.2.2.1
    · obtain ⟨hsa1, hbad⟩ := hsa
      cases st with
      | unused => rw [h.2.1] at hsa1; simp at hsa1
      | c1 q | c2 q =>
        dsimp [CtrlStageValid] at hv; rw [h.2.1] at hsa1
        split_ifs at hsa1 <;> [dsimp [shSAck_eq] at *; exact absurd hsa1 (by decide)]; omega
      | c3 q k | c4 q k =>
        obtain ⟨hq, hk, _⟩ := hv; rw [h.2.1] at hsa1
        split_ifs at hsa1 <;> [dsimp [shSAck_eq] at *; exact absurd hsa1 (by decide)]; omega
      | c5 q k | c6 q k | c7 q k | c8 q k =>
        obtain ⟨hq, hk, _⟩ := hv
        rcases hbad with hnt | hne
        · apply hnt; refine ⟨k, hk, ?_⟩
          rw [h.2.1, ite_eq_left (Or.inr (Or.inl rfl))]; decide
        · exact hne h.2.2.2.1
    · obtain ⟨hsf1, hbad⟩ := hsf
      cases st with
      | unused => rw [h.2.1] at hsf1; simp at hsf1
      | c1 q | c2 q =>
        dsimp [CtrlStageValid] at hv; rw [h.2.1] at hsf1
        split_ifs at hsf1 <;> [dsimp [shSFin_eq] at *; exact absurd hsf1 (by decide)]; omega
      | c3 q k | c4 q k =>
        obtain ⟨hq, hk, _⟩ := hv; rw [h.2.1] at hsf1
        split_ifs at hsf1 <;> [dsimp [shSFin_eq] at *; exact absurd hsf1 (by decide)]; omega
      | c5 q k | c6 q k =>
        obtain ⟨hq, hk, _⟩ := hv; rw [h.2.1] at hsf1
        split_ifs at hsf1 <;>
          [dsimp [shSAck_eq, shSFin_eq] at *; exact absurd hsf1 (by decide)]
        omega
      | c7 q k | c8 q k =>
        rcases hbad with hna | hne
        · apply hna; rw [h.2.1, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]; decide
        · exact hne h.2.2.2.2.1
    · exact hnoCntS false hcf
    · exact hnoCntS true hct
  · rintro (((hm1 | hm2) | hm3) | (hc1 | hc2 | hc3 | hc4) | hcf | hct)
    · cases st with
      | unused =>
        rcases hm1.1 with (he | he) | (he | he)
        · rw [h.2.2 shESt (by decide)] at he; simp at he
        · rw [h.2.2 shETr (by decide)] at he; simp at he
        · rw [h.2.2 shEAck (by decide)] at he; simp at he
        · rw [h.2.2 shEFin (by decide)] at he; simp at he
      | c1 q | c2 q =>
        apply hm1.2; left; left; exact ⟨q, hv, by rw [h.2.1, ite_eq_left rfl]; decide⟩
      | c3 q k | c4 q k | c5 q k | c6 q k | c7 q k | c8 q k =>
        apply hm1.2; left; left; exact ⟨q, hv.1, by rw [h.2.1, ite_eq_left (Or.inl rfl)]; decide⟩
    · exact (hnc false).2.1 hm2.1
    · exact (hnc true).2.1 hm3.1
    · cases st with
      | unused => have := h.2.2 shESt (by decide); rw [this] at hc1; simp at hc1
      | c1 q => have := h.2.2 shESt (by decide); rw [this] at hc1; simp at hc1
      | c2 q => exact hc1.2 ⟨q, hv, by rw [h.2.1, ite_eq_left rfl]; decide⟩
      | c3 q k | c4 q k | c5 q k | c6 q k | c7 q k | c8 q k =>
        exact hc1.2 ⟨q, hv.1, by rw [h.2.1, ite_eq_left (Or.inl rfl)]; decide⟩
    · cases st with
      | unused | c1 _ => have := h.2.2 shETr (by decide); rw [this] at hc2; simp at hc2
      | c2 _ | c3 _ _ => rw [h.2.2.2.1] at hc2; simp at hc2
      | c4 q k | c5 q k | c6 q k | c7 q k | c8 q k =>
        exact hc2.2 ⟨k, hv.2.1, by simp only [h.2.1, or_true, true_or, ↓reduceIte]; decide⟩
    · cases st with
      | unused | c1 _ => have := h.2.2 shEAck (by decide); rw [this] at hc3; simp at hc3
      | c2 _ | c3 _ _ | c4 _ _ | c5 _ _ => rw [h.2.2.2.2.1] at hc3; simp at hc3
      | c6 q k | c7 q k | c8 q k =>
        exact hc3.2 (by simp only [h.2.1, or_true, true_or, ↓reduceIte]; decide)
    · cases st with
      | unused | c1 _ => have := h.2.2 shEFin (by decide); rw [this] at hc4; simp at hc4
      | c2 _ | c3 _ _ | c4 _ _ | c5 _ _ | c6 _ _ | c7 _ _ => rw [h.2.2.2.2.2] at hc4; simp at hc4
      | c8 q k =>
        exact hc4.2 (by simp only [h.2.1, or_true, ↓reduceIte]; decide)
    · exact hnoCntE false hcf
    · exact hnoCntE true hct

theorem atCntStage_no_ctrl {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {c : Bool} {p : Fin nSE} {v : Fin 3 × Fin 3 × Fin 3 × Fin 3} (h : AtCntStage P c p v) :
    ¬ ProfHasSt P p ∧ ¬ ProfHasTr P p ∧ ¬ ProfHasSysCtrl P p ∧ ¬ ProfHasEnvCtrl P p ∧
    ¬ ProfHasSysCnt P (!c) p ∧ ¬ ProfHasEnvCnt P (!c) p ∧
    ¬ ProfC1 P p ∧ ¬ ProfC2 P p ∧ ¬ ProfC3 P p ∧ ¬ ProfC4 P p ∧ ¬ ProfC5 P p ∧
    ¬ ProfC6 P p ∧ ¬ ProfC7 P p ∧ ¬ ProfC8 P p ∧
    ¬ ProfActiveCtrl P p ∧ ¬ ProfActiveNonC7 P p ∧ ¬ ProfC12 P p ∧
    ¬ ProfC36 P p ∧ ¬ ProfC37 P p ∧ (∀ op, ¬ ProfHasTrOp P op p) := by
  have hS0 : ∀ a, a < M.numStates + M.trans.length + 2 → P.getS p a = 0 := fun a ha =>
    h.2.2.2.2.1 a (by cases c <;> dsimp [shA1_eq] <;> omega)
      (by cases c <;> dsimp [shA2_eq] <;> omega)
  have hE0 : ∀ b, b < 4 → P.getE p b = 0 := fun b hb =>
    h.2.2.2.2.2 b (by cases c <;> dsimp [shB1_eq] <;> omega)
      (by cases c <;> dsimp [shB2_eq] <;> omega)
  have hSt : ¬ ProfHasSt P p := fun ⟨q, hq, h1⟩ => by rw [hS0 q (by omega)] at h1; simp at h1
  have hTr : ¬ ProfHasTr P p := fun ⟨k, hk, h1⟩ => by
    rw [hS0 (M.numStates + k) (by omega)] at h1; simp at h1
  have hSA : P.getS p (shSAck M) = 0 := hS0 _ (by dsimp [shSAck_eq]; omega)
  have hSF : P.getS p (shSFin M) = 0 := hS0 _ (by dsimp [shSFin_eq]; omega)
  have hSC : ¬ ProfHasSysCtrl P p := by
    rintro ((h | h) | (h | h))
    · exact hSt h
    · exact hTr h
    · rw [hSA] at h; exact absurd h (by decide)
    · rw [hSF] at h; exact absurd h (by decide)
  have hEC : ¬ ProfHasEnvCtrl P p := by
    simp [profHasEnvCtrl_iff, hE0 shESt (by decide), hE0 shETr (by decide),
      hE0 shEAck (by decide), hE0 shEFin (by decide)]
  have hSnc : ¬ ProfHasSysCnt P (!c) p := by
    have h1 := h.2.2.2.2.1 (shA1 M (!c)) (by cases c <;> dsimp [shA1_eq] <;> omega)
      (by cases c <;> dsimp [shA1_eq, shA2_eq] <;> omega)
    have h2 := h.2.2.2.2.1 (shA2 M (!c)) (by cases c <;> dsimp [shA1_eq, shA2_eq] <;> omega)
      (by cases c <;> dsimp [shA2_eq] <;> omega)
    simp [profHasSysCnt_iff, h1, h2]
  have hEnc : ¬ ProfHasEnvCnt P (!c) p := by
    have h1 := h.2.2.2.2.2 (shB1 (!c)) (by cases c <;> decide) (by cases c <;> decide)
    have h2 := h.2.2.2.2.2 (shB2 (!c)) (by cases c <;> decide) (by cases c <;> decide)
    simp [profHasEnvCnt_iff, h1, h2]
  refine ⟨hSt, hTr, hSC, hEC, hSnc, hEnc,
    fun x => hSt x.1, fun x => hSt x.1.1, fun x => hTr x.1,
    fun x => by simp only [profC4_iff] at x; rw [hE0 shETr (by decide)] at x; simp at x,
    fun x => by simp only [profC5_iff] at x; rw [hSA] at x; simp at x,
    fun x => by simp only [profC6_iff] at x; rw [hE0 shEAck (by decide)] at x; simp at x,
    fun x => by simp only [profC7_iff] at x; rw [hSF] at x; simp at x,
    fun x => by simp only [profC8_iff] at x; rw [hE0 shEFin (by decide)] at x; simp at x,
    fun x => hSC x.1, fun x => hSC x.1, fun x => hSt x.1, fun x => hTr x.1, fun x => hTr x.1,
    fun op ⟨k, hk, _, h1⟩ => by rw [hS0 (M.numStates + k) (by omega)] at h1; simp at h1⟩

theorem atCntStage_no_localErr {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {c : Bool} {p : Fin nSE} {v : Fin 3 × Fin 3 × Fin 3 × Fin 3}
    (hv : CntTupleValid v) (h : AtCntStage P c p v) :
    ¬ ProfLocalSErr P p ∧ ¬ ProfLocalEErr P p := by
  have hnc := atCntStage_no_ctrl h
  have hA1 := h.1; have hB1 := h.2.1; have hA2 := h.2.2.1; have hB2 := h.2.2.2.1
  have hSnc1 : P.getS p (shA1 M (!c)) = 0 :=
    h.2.2.2.2.1 _ (by cases c <;> dsimp [shA1_eq] <;> omega)
      (by cases c <;> dsimp [shA1_eq, shA2_eq] <;> omega)
  have hSnc2 : P.getS p (shA2 M (!c)) = 0 :=
    h.2.2.2.2.1 _ (by cases c <;> dsimp [shA1_eq, shA2_eq] <;> omega)
      (by cases c <;> dsimp [shA2_eq] <;> omega)
  have hEnc1 : P.getE p (shB1 (!c)) = 0 :=
    h.2.2.2.2.2 _ (by cases c <;> decide) (by cases c <;> decide)
  have hEnc2 : P.getE p (shB2 (!c)) = 0 :=
    h.2.2.2.2.2 _ (by cases c <;> decide) (by cases c <;> decide)
  have hS0 : ∀ a, a < M.numStates + M.trans.length + 2 → P.getS p a = 0 := fun a ha =>
    h.2.2.2.2.1 a (by cases c <;> dsimp [shA1_eq] <;> omega)
      (by cases c <;> dsimp [shA2_eq] <;> omega)
  have hE0 : ∀ b, b < 4 → P.getE p b = 0 := fun b hb =>
    h.2.2.2.2.2 b (by cases c <;> dsimp [shB1_eq] <;> omega)
      (by cases c <;> dsimp [shB2_eq] <;> omega)
  have hcntS_ok : ¬ ((2 ≤ (P.getS p (shA1 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB2 c)).val) ∨
      (1 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 1 ≤ (P.getE p (shB1 c)).val) ∨
      (2 ≤ (P.getS p (shA2 M c)).val ∧ ¬ 2 ≤ (P.getE p (shB1 c)).val)) := by
    rw [hA1, hB1, hA2, hB2]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcntE_ok : ¬ ((1 ≤ (P.getE p (shB1 c)).val ∧ ¬ 1 ≤ (P.getS p (shA1 M c)).val) ∨
      (2 ≤ (P.getE p (shB1 c)).val ∧ ¬ 2 ≤ (P.getS p (shA1 M c)).val) ∨
      (1 ≤ (P.getE p (shB2 c)).val ∧ ¬ 1 ≤ (P.getS p (shA2 M c)).val) ∨
      (2 ≤ (P.getE p (shB2 c)).val ∧ ¬ 2 ≤ (P.getS p (shA2 M c)).val)) := by
    rw [hA1, hB1, hA2, hB2]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmixE_c : ¬ (ProfHasEnvCnt P c p ∧ ¬ ProfHasSysCnt P c p) := by
    simp only [profHasEnvCnt_iff, profHasSysCnt_iff, hA1, hB1, hA2, hB2]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · rintro (((hm1 | hm2) | hm3) | (h2s | h2t | hbt | hsa | hsf) | hcf | hct)
    · exact hnc.2.2.1 hm1.1
    · exact hnc.2.2.1 hm2.1
    · cases c
      · exact hnc.2.2.2.2.1 hm3.2
      · exact hnc.2.2.2.2.1 hm3.1
    · obtain ⟨q1, hq1, _, _, _, h1, _⟩ := h2s; rw [hS0 q1 (by omega)] at h1; simp at h1
    · obtain ⟨k1, hk1, _, _, _, h1, _⟩ := h2t
      rw [hS0 (M.numStates + k1) (by omega)] at h1; simp at h1
    · obtain ⟨k1, hk1, h1, _⟩ := hbt; rw [hS0 (M.numStates + k1) (by omega)] at h1; simp at h1
    · rw [hS0 (shSAck M) (by dsimp [shSAck_eq]; omega)] at hsa; simp at hsa
    · rw [hS0 (shSFin M) (by dsimp [shSFin_eq]; omega)] at hsf; simp at hsf
    · cases c
      · exact hcntS_ok hcf
      · change P.getS p (shA1 M false) = 0 at hSnc1
        change P.getS p (shA2 M false) = 0 at hSnc2
        simp [hSnc1, hSnc2] at hcf
    · cases c
      · change P.getS p (shA1 M true) = 0 at hSnc1
        change P.getS p (shA2 M true) = 0 at hSnc2
        simp [hSnc1, hSnc2] at hct
      · exact hcntS_ok hct
  · rintro (((hm1 | hm2) | hm3) | (hc1 | hc2 | hc3 | hc4) | hcf | hct)
    · exact hnc.2.2.2.1 hm1.1
    · cases c
      · exact hmixE_c hm2
      · exact hnc.2.2.2.2.2.1 hm2.1
    · cases c
      · exact hnc.2.2.2.2.2.1 hm3.1
      · exact hmixE_c hm3
    · rw [hE0 shESt (by decide)] at hc1; simp at hc1
    · rw [hE0 shETr (by decide)] at hc2; simp at hc2
    · rw [hE0 shEAck (by decide)] at hc3; simp at hc3
    · rw [hE0 shEFin (by decide)] at hc4; simp at hc4
    · cases c
      · exact hcntE_ok hcf
      · change P.getE p (shB1 false) = 0 at hEnc1
        change P.getE p (shB2 false) = 0 at hEnc2
        simp [hEnc1, hEnc2] at hcf
    · cases c
      · change P.getE p (shB1 true) = 0 at hEnc1
        change P.getE p (shB2 true) = 0 at hEnc2
        simp [hEnc1, hEnc2] at hct
      · exact hcntE_ok hct

theorem atCntStage_mid_iff {M : MinskyMachine} {nSE : ℕ} {P : SharedProfile M nSE}
    {c c' : Bool} {p : Fin nSE} {v : Fin 3 × Fin 3 × Fin 3 × Fin 3} (h : AtCntStage P c p v) :
    (ProfCntState P c' 1 0 0 0 p ↔ c' = c ∧ v = (1, 0, 0, 0)) ∧
    (ProfCntState P c' 1 1 0 0 p ↔ c' = c ∧ v = (1, 1, 0, 0)) ∧
    (ProfCntState P c' 1 1 1 0 p ↔ c' = c ∧ v = (1, 1, 1, 0)) ∧
    (ProfCntState P c' 1 1 1 1 p ↔ c' = c ∧ v = (1, 1, 1, 1)) ∧
    (ProfCntState P c' 2 1 1 1 p ↔ c' = c ∧ v = (2, 1, 1, 1)) ∧
    (ProfCntState P c' 2 2 1 1 p ↔ c' = c ∧ v = (2, 2, 1, 1)) ∧
    (ProfCntState P c' 2 2 2 1 p ↔ c' = c ∧ v = (2, 2, 2, 1)) := by
  have hne : ∀ x1 y1 x2 y2, x1 ≠ 0 →
      (ProfCntState P c' x1 y1 x2 y2 p ↔ c' = c ∧ v = (x1, y1, x2, y2)) := by
    intro x1 y1 x2 y2 hx1
    by_cases heq : c' = c
    · subst heq
      simp only [profCntState_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, true_and]
      rcases v with ⟨a1, b1, a2, b2⟩; simp
    · have h0 : P.getS p (shA1 M c') = 0 :=
        h.2.2.2.2.1 _ (by cases c <;> cases c' <;> simp_all [shA1_eq])
          (by cases c <;> cases c' <;> simp_all [shA1_eq, shA2_eq])
      simp only [heq, false_and, iff_false, profCntState_iff, h0]
      intro hc; exact hx1 hc.1.symm
  exact ⟨hne 1 0 0 0 (by decide), hne 1 1 0 0 (by decide), hne 1 1 1 0 (by decide),
    hne 1 1 1 1 (by decide), hne 2 1 1 1 (by decide), hne 2 2 1 1 (by decide),
    hne 2 2 2 1 (by decide)⟩

/-- Honest-protocol phase within a single simulated Minsky step. -/
inductive HPhase
  | init | c1 | c2 | c3_0 | c3_1 | c4 | c5_1 | c5_2 | c5_3 | c6 | c7_3 | c7_0 | ho1 | ho2
deriving DecidableEq

/-- Predicate selecting increment and decrement Minsky operations. -/
@[expose] def opIsIncDec : MinskyOp → Prop
  | .inc _ => True
  | .dec _ => True
  | .zero _ => False



theorem ctrlStageValid_iff (M : MinskyMachine) (st : CtrlStage) :
    CtrlStageValid M st ↔
      match st with
      | .unused => True
      | .c1 q | .c2 q => q < M.numStates
      | .c3 q k | .c4 q k | .c5 q k | .c6 q k | .c7 q k | .c8 q k =>
          q < M.numStates ∧ ∃ hk : k < M.trans.length, M.trans[k].src = q := Iff.rfl

theorem atCtrlStage_iff {M : MinskyMachine} {nSE : ℕ} (P : SharedProfile M nSE)
    (p : Fin nSE) (st : CtrlStage) :
    AtCtrlStage P p st ↔
      (∀ b ≥ 4, P.getE p b = 0) ∧
      match st with
      | .unused => (∀ a, P.getS p a = 0) ∧ (∀ b < 4, P.getE p b = 0)
      | .c1 q =>
          (∀ a, P.getS p a = if a = q then 1 else 0) ∧
          (∀ b < 4, P.getE p b = 0)
      | .c2 q =>
          (∀ a, P.getS p a = if a = q then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ P.getE p shETr = 0 ∧
          P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
      | .c3 q k =>
          (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ P.getE p shETr = 0 ∧
          P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
      | .c4 q k =>
          (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
          P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
      | .c5 q k =>
          (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k ∨ a = shSAck M then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
          P.getE p shEAck = 0 ∧ P.getE p shEFin = 0
      | .c6 q k =>
          (∀ a, P.getS p a = if a = q ∨ a = M.numStates + k ∨ a = shSAck M then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
          1 ≤ (P.getE p shEAck).val ∧ P.getE p shEFin = 0
      | .c7 q k =>
          (∀ a, P.getS p a =
            if a = q ∨ a = M.numStates + k ∨ a = shSAck M ∨ a = shSFin M then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
          1 ≤ (P.getE p shEAck).val ∧ P.getE p shEFin = 0
      | .c8 q k =>
          (∀ a, P.getS p a =
            if a = q ∨ a = M.numStates + k ∨ a = shSAck M ∨ a = shSFin M then 1 else 0) ∧
          1 ≤ (P.getE p shESt).val ∧ 1 ≤ (P.getE p shETr).val ∧
          1 ≤ (P.getE p shEAck).val ∧ 1 ≤ (P.getE p shEFin).val := Iff.rfl

theorem cntTupleValid_iff (v : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    CntTupleValid v ↔
      v = (0, 0, 0, 0) ∨ v = (1, 0, 0, 0) ∨ v = (1, 1, 0, 0) ∨ v = (1, 1, 1, 0) ∨
      v = (1, 1, 1, 1) ∨ v = (2, 1, 1, 1) ∨ v = (2, 2, 1, 1) ∨ v = (2, 2, 2, 1) ∨
      v = (2, 2, 2, 2) := Iff.rfl

end Papers.arxiv_2307_04499
