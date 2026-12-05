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
import Papers.arxiv_2307_04499.UndecPartSuccDef

/-!
# Undecidability of `PartSynth(FO^2[~, +1])` (Theorem 4)

This module proves Theorem 4 (`th:twoeqplusone`, `main.tex:837-840`) of `arXiv:2307.04499`:
the partitioned synthesis problem `PartSynth(FO^2[~, +1])` is undecidable (and hence so is
`PartSynth(FO^2[~, <, +1])`).

## Main results

* `Papers.arxiv_2307_04499.theorem_partSynth_FOtwoeqplusone_undecidable`:
  `PartSynth(FO^2[~, +1])` is undecidable (Theorem 4).
* `Papers.arxiv_2307_04499.theorem_partSynth_FOtwoall_undecidable`:
  `PartSynth(FO^2[~, <, +1])` is undecidable.
-/

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Forward direction: `M.Halts → HasPartWin` -/

private lemma partSucc_forward (M : MinskyMachine) (hM : M.Valid) (hH : M.Halts) :
    ∃ nS nE, HasPartWin (M.numStates + M.trans.length) 1 nS nE (phiPartSucc M) := by
  classical
  have hM' := hM
  rw [MinskyMachine.valid_iff] at hM
  obtain ⟨ts, hvalidRun⟩ := M.halts_iff_exists_validRun.mp hH
  obtain ⟨assign, hsched⟩ := validRun_exists_process_schedule M ts hvalidRun
  obtain ⟨qs, tidx, hq0, hqlast, hqlt, htstep⟩ := validRun_exists_seq M hM' ts hvalidRun
  let nS := ts.length + 1
  let p0 : Fin nS := ⟨0, by omega⟩
  let runLen := 2 * ts.length + 1
  let runEv (idx : Fin runLen) : SysEvent (M.numStates + M.trans.length) nS 0 :=
    if heven : idx.val % 2 = 0 then
      let r := idx.val / 2
      have hr : r < ts.length + 1 := by omega
      have hq : qs ⟨r, hr⟩ < M.numStates := hqlt ⟨r, hr⟩
      (⟨qs ⟨r, hr⟩, by omega⟩, .inl p0)
    else
      let r := idx.val / 2
      have hr : r < ts.length := by omega
      (⟨M.numStates + (tidx ⟨r, hr⟩).val, by omega⟩, .inl (assign ⟨r, hr⟩))
  have hrunEv_odd : ∀ (idx : Fin runLen) (k : Fin M.trans.length) (p : Fin nS),
      (runEv idx : SysEvent (M.numStates + M.trans.length) nS 0) =
        (⟨M.numStates + k.val, by omega⟩, .inl p) →
      idx.val % 2 ≠ 0 := by
    intro idx k p heq heven
    dsimp only [runEv] at heq
    rw [dite_eq_left heven] at heq
    have h1 := congrArg (fun s => s.1.val) heq
    dsimp only at h1
    have h2 := hqlt ⟨idx.val / 2, by omega⟩
    omega
  let σ : Strategy (M.numStates + M.trans.length) 1 nS 1 0 := fun h =>
    if h.any Sum.isRight then none
    else if hlt : h.length < runLen then some (runEv ⟨h.length, hlt⟩)
    else none
  refine ⟨nS, 1, ?_⟩
  rw [hasPartWin_iff]
  refine ⟨σ, ?_⟩
  rw [isWinning_iff]
  intro w hcomp _hfair
  rw [DataWord.models_iff, phiPartSucc_eq, realizeOpt_conj, realizeOpt_conj, realizeOpt_imp,
    realizeOpt_imp, realizeOpt_neg, realizeOpt_conj, realizeOpt_disj, realizeOpt_neg,
    realizeOpt_neg]
  have hprocE : realizeOpt w.interp (RawFormula.ex 0 (fProcE 0)) (fun _ => none) :=
    (DataWord.models_iff _ _).mp ((realize_hasEnvProc_gen w).mpr (by omega))
  have hmatch_prefix : ∀ (j : w.Pos),
      (∀ i : w.Pos, DataWord.posIdx i ≤ DataWord.posIdx j → (w.eventAt i).isLeft) →
      ∃ hlt : DataWord.posIdx j < runLen, w.eventAt j = .inl (runEv ⟨DataWord.posIdx j, hlt⟩) := by
    intro j hnoR
    have hleft_j := hnoR j le_rfl
    cases hev : w.eventAt j with
    | inr _ => simp [hev] at hleft_j
    | inl s =>
      have hσ : σ (w.takePrefix (DataWord.posIdx j)) = some s := by
        cases w with
        | fin l =>
          dsimp only [DataWord.pos_fin] at j
          rw [compatible_fin_iff] at hcomp; rw [DataWord.eventAt_fin] at hev
          rw [DataWord.posIdx_fin, DataWord.takePrefix_fin]; exact hcomp.1 j s hev
        | inf f =>
          dsimp only [DataWord.pos_inf] at j
          rw [compatible_inf_iff] at hcomp; rw [DataWord.eventAt_inf] at hev
          rw [DataWord.posIdx_inf, DataWord.takePrefix_inf]; exact hcomp j s hev
      have hnoR_pref : (w.takePrefix (DataWord.posIdx j)).any Sum.isRight = false := by
        rw [List.any_eq_false]
        intro e he
        cases w with
        | fin l =>
          dsimp only [DataWord.pos_fin] at j
          rw [DataWord.posIdx_fin, DataWord.takePrefix_fin] at he
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
          have hlt_j : idx < j.val := by
            have := List.length_take (i := j.val) (l := l); omega
          have hlt_l : idx < l.length := by omega
          rw [List.getElem_take]
          have hl := hnoR ⟨idx, hlt_l⟩ (by simp only [DataWord.posIdx_fin]; omega)
          rw [DataWord.eventAt_fin] at hl
          cases h : l[idx] <;> simp [h] at hl ⊢
        | inf f =>
          dsimp only [DataWord.pos_inf] at j
          rw [DataWord.posIdx_inf, DataWord.takePrefix_inf] at he
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
          rw [List.mem_range] at hidx
          have hl := hnoR idx (by simp only [DataWord.posIdx_inf]; omega)
          rw [DataWord.eventAt_inf] at hl
          cases h : f idx <;> simp [h] at hl ⊢
      have hlen_pref : (w.takePrefix (DataWord.posIdx j)).length = DataWord.posIdx j := by
        cases w with
        | fin l =>
          dsimp only [DataWord.pos_fin] at j
          rw [DataWord.posIdx_fin, DataWord.takePrefix_fin, List.length_take,
            Nat.min_eq_left (Nat.le_of_lt j.isLt)]
        | inf f =>
          dsimp only [DataWord.pos_inf] at j
          simp [DataWord.posIdx_inf, DataWord.takePrefix_inf]
      dsimp only [σ] at hσ
      rw [hnoR_pref, hlen_pref] at hσ
      simp only [Bool.false_eq_true, ↓reduceIte] at hσ
      split_ifs at hσ with hlt
      · rw [Option.some.injEq] at hσ; exact ⟨hlt, by rw [← hσ]⟩
  refine ⟨hprocE, fun hnoChk => ?_, fun hhasChk => ?_⟩
  · have hallL : ∀ i : w.Pos, (w.eventAt i).isLeft := fun i => by
      cases h : w.eventAt i with
      | inl _ => rfl
      | inr _ =>
        exact False.elim (hnoChk
          ((DataWord.models_iff _ _).mp ((realize_psHasChk w).mpr ⟨i, by simp [h]⟩)))
    cases w with
    | inf f =>
      exfalso
      obtain ⟨hlt, _⟩ := hmatch_prefix runLen (fun i _ => hallL i)
      rw [DataWord.posIdx_inf] at hlt; omega
    | fin l =>
      have hlen_le : l.length ≤ runLen := by
        by_contra hgt
        obtain ⟨hlt, _⟩ := hmatch_prefix ⟨runLen, by omega⟩ (fun i _ => hallL i)
        rw [DataWord.posIdx_fin] at hlt; dsimp only at hlt; omega
      have hlen_ge : runLen ≤ l.length := by
        by_contra hlt
        rw [compatible_fin_iff] at hcomp
        have hnone := hcomp.2
        have hnoR_l : l.any Sum.isRight = false := by
          rw [List.any_eq_false]
          intro e he
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
          have hl := hallL ⟨idx, hidx⟩
          rw [DataWord.eventAt_fin] at hl
          cases h : l[idx] <;> simp [h] at hl ⊢
        dsimp only [σ] at hnone
        rw [hnoR_l] at hnone
        simp only [Bool.false_eq_true, ↓reduceIte, show l.length < runLen by omega, ↓reduceDIte]
          at hnone
        cases hnone
      have hlen : l.length = runLen := by omega
      have hget : ∀ i : Fin l.length, l[i.val] = .inl (runEv ⟨i.val, by omega⟩) := fun i => by
        obtain ⟨_, hev⟩ := hmatch_prefix i (fun j _ => hallL j)
        rw [DataWord.eventAt_fin] at hev; simpa only [DataWord.posIdx_fin] using hev
      simp only [psValidRun_eq, realizeOpt_bigConj, List.mem_cons, List.not_mem_nil, or_false]
      intro φ hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [realizeOpt_ex]
        refine ⟨.inl ⟨0, by omega⟩, ?_⟩
        rw [realizeOpt_conj,
          realize_psIsFirst_0 (.fin l) _ (x := .inl ⟨0, by omega⟩) (by simp),
          realize_ps_fActS_at (.fin l) _ 0 _ (x := .inl ⟨0, by omega⟩) (by simp)]
        refine ⟨⟨⟨0, by omega⟩, rfl, DataWord.posIdx_fin l _⟩,
          ⟨0, by omega⟩, ⟨M.initState, by omega⟩, p0, rfl, ?_, rfl⟩
        rw [DataWord.eventAt_fin, hget ⟨0, by omega⟩]
        simp only [runEv, Nat.zero_mod, ↓reduceDIte, Nat.zero_div]
        congr 2; exact Fin.ext hq0
      · rw [realizeOpt_ex]
        refine ⟨.inl ⟨2 * ts.length, by omega⟩, ?_⟩
        rw [realizeOpt_conj,
          realize_psIsLast_0 (.fin l) _ (x := .inl ⟨2 * ts.length, by omega⟩) (by simp),
          realize_ps_fActS_at (.fin l) _ 0 _ (x := .inl ⟨2 * ts.length, by omega⟩) (by simp)]
        refine ⟨⟨l, rfl, ⟨2 * ts.length, by omega⟩, rfl, by dsimp only; omega⟩,
          ⟨2 * ts.length, by omega⟩, ⟨M.haltState, by omega⟩, p0, rfl, ?_, rfl⟩
        rw [DataWord.eventAt_fin, hget ⟨2 * ts.length, by omega⟩]
        have hdiv : 2 * ts.length / 2 = ts.length := by omega
        simp [runEv, hdiv, hqlast]
      · rw [realizeOpt_all]; intro m
        rw [realizeOpt_bigConj]; intro ψ hψ
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
        have hq_lt : q < M.numStates := List.mem_range.mp hq
        rw [realizeOpt_imp]; intro hact
        obtain ⟨i, a', p, rfl, hev, ha⟩ :=
          (realize_ps_fActS_at (.fin l) q 0 _ (x := m) (by simp)).mp hact
        dsimp only [DataWord.pos_fin] at i
        rw [realizeOpt_all]; intro m2
        rw [realizeOpt_imp]; intro hsucc
        rw [realize_fSucc_at_gen (.fin l) _ (x := m2) (y := .inl i) (by simp) (by simp)] at hsucc
        obtain ⟨j, i', rfl, hi', hji⟩ := hsucc
        cases hi'; dsimp only [DataWord.pos_fin] at j; simp only [DataWord.posIdx_fin] at hji
        rw [DataWord.eventAt_fin, hget i] at hev
        have hieven : i.val % 2 = 0 := by
          by_contra hodd
          dsimp only [runEv] at hev; rw [dite_eq_right hodd] at hev
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hev
          have := congrArg Fin.val hev.1; dsimp only at this; omega
        dsimp only [runEv] at hev; rw [dite_eq_left hieven] at hev
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hev
        have hqeq : qs ⟨i.val / 2, by omega⟩ = q := by
          have := congrArg Fin.val hev.1; dsimp only at this; omega
        have hjodd : j.val % 2 ≠ 0 := by omega
        have hjdiv : j.val / 2 = i.val / 2 := by omega
        have hr_lt : i.val / 2 < ts.length := by omega
        rw [realize_psIsTransFrom_at (.fin l) q 1 _ (x := .inl j) (by simp)]
        refine ⟨j, tidx ⟨i.val / 2, hr_lt⟩, assign ⟨i.val / 2, hr_lt⟩, rfl, ?_, ?_⟩
        · obtain ⟨hteq, hsrc, _⟩ := htstep ⟨i.val / 2, hr_lt⟩
          rw [hteq, hsrc, hqeq]
        · rw [DataWord.eventAt_fin, hget j]
          dsimp only [runEv]; rw [dite_eq_right hjodd]
          have hfin : (⟨j.val / 2, by omega⟩ : Fin ts.length) = ⟨i.val / 2, hr_lt⟩ := Fin.ext hjdiv
          congr 2
          · exact Fin.ext (by simp [hfin])
          · rw [hfin]
      · rw [realizeOpt_all]; intro m
        rw [realizeOpt_bigConj]; intro ψ hψ
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hψ
        have hkt : k < M.trans.length := List.mem_range.mp hk
        rw [List.getElem?_eq_getElem hkt]; dsimp only
        rw [realizeOpt_imp]; intro hact
        obtain ⟨i, a', p, rfl, hev, ha⟩ :=
          (realize_ps_fActS_at (.fin l) (M.numStates + k) 0 _ (x := m) (by simp)).mp hact
        dsimp only [DataWord.pos_fin] at i
        rw [DataWord.eventAt_fin, hget i] at hev
        have hiodd : i.val % 2 ≠ 0 :=
          hrunEv_odd ⟨i.val, by omega⟩ ⟨k, hkt⟩ p (by
            have h1 := Sum.inl.inj hev
            rw [h1]; congr 1; exact Fin.ext ha)
        dsimp only [runEv] at hev; rw [dite_eq_right hiodd] at hev
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hev
        have hk_eq : (tidx ⟨i.val / 2, by omega⟩).val = k := by
          have := congrArg Fin.val hev.1; dsimp only at this; omega
        have hjlt : i.val + 1 < l.length := by omega
        let j : Fin l.length := ⟨i.val + 1, hjlt⟩
        rw [realizeOpt_ex]; refine ⟨.inl j, ?_⟩
        rw [realizeOpt_conj,
          realize_fSucc_at_gen (.fin l) _ (x := .inl j) (y := .inl i) (by simp) (by simp),
          realize_ps_fActS_at (.fin l) _ 1 _ (x := .inl j) (by simp)]
        refine ⟨⟨j, i, rfl, rfl, by simp only [DataWord.posIdx_fin]; rfl⟩,
          j, ⟨M.trans[k].dst, by
          have := (hM.2.2.2 M.trans[k] (List.getElem_mem _)).2.1; omega⟩, p0, rfl, ?_, rfl⟩
        rw [DataWord.eventAt_fin, hget j]
        have hjeven : j.val % 2 = 0 := by dsimp [j]; omega
        dsimp only [runEv]; rw [dite_eq_left hjeven]
        obtain ⟨hteq, _, hdst⟩ := htstep ⟨i.val / 2, by omega⟩
        have hdst_eq : qs ⟨j.val / 2, by omega⟩ = M.trans[k].dst := by
          have hjdiv : (⟨j.val / 2, by omega⟩ : Fin (ts.length + 1)) =
              ⟨i.val / 2 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hjdiv, ← hdst, ← hteq]
          exact congrArg MinskyTrans.dst (by congr 1)
        congr 2; exact Fin.ext hdst_eq
      all_goals
        rw [psUniqueOp_eq, realizeOpt_all]; intro m1
        rw [realizeOpt_imp]; intro h1
        obtain ⟨i, k1, p1, rfl, hop1, hev1⟩ :=
          (realize_psIsOp_at (.fin l) _ 0 _ (x := m1) (by simp)).mp h1
        rw [realizeOpt_all]; intro m2
        rw [realizeOpt_imp, realizeOpt_conj]; rintro ⟨hsim, h2⟩
        obtain ⟨j, k2, p2, rfl, hop2, hev2⟩ :=
          (realize_psIsOp_at (.fin l) _ 1 _ (x := m2) (by simp)).mp h2
        rw [realize_fSim_at_gen (.fin l) _ (x := .inl i) (y :=
          .inl j) (by simp) (by simp)] at hsim
        simp only [DataWord.domProc_inl, hev1, hev2, Event.proc_inl_inl, Sum.inl.injEq] at hsim
        dsimp only [DataWord.pos_fin] at i j
        rw [DataWord.eventAt_fin, hget i] at hev1
        rw [DataWord.eventAt_fin, hget j] at hev2
        have hiodd : i.val % 2 ≠ 0 := hrunEv_odd ⟨i.val, by omega⟩ k1 p1 (Sum.inl.inj hev1)
        have hjodd : j.val % 2 ≠ 0 := hrunEv_odd ⟨j.val, by omega⟩ k2 p2 (Sum.inl.inj hev2)
        dsimp only [runEv] at hev1 hev2
        rw [dite_eq_right hiodd] at hev1; rw [dite_eq_right hjodd] at hev2
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hev1 hev2
        have hk1 : (tidx ⟨i.val / 2, by omega⟩).val = k1.val := by
          have := congrArg Fin.val hev1.1; dsimp only at this; omega
        have hk2 : (tidx ⟨j.val / 2, by omega⟩).val = k2.val := by
          have := congrArg Fin.val hev2.1; dsimp only at this; omega
        have hp1 : assign ⟨i.val / 2, by omega⟩ = p1 := hev1.2
        have hp2 : assign ⟨j.val / 2, by omega⟩ = p2 := hev2.2
        have hts1 : ts[i.val / 2].op = M.trans[k1.val].op := by
          rw [← (htstep ⟨i.val / 2, by omega⟩).1]; exact congrArg MinskyTrans.op (by congr 1)
        have hts2 : ts[j.val / 2].op = M.trans[k2.val].op := by
          rw [← (htstep ⟨j.val / 2, by omega⟩).1]; exact congrArg MinskyTrans.op (by congr 1)
        have hdiv_eq : i.val / 2 = j.val / 2 := by
          first
          | exact congrArg Fin.val (hsched.1 _ ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩
              (hts1.trans hop1) (hts2.trans hop2) (hp1.trans (hsim.trans hp2.symm)))
          | exact congrArg Fin.val (hsched.2.1 _ ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩
              (hts1.trans hop1) (hts2.trans hop2) (hp1.trans (hsim.trans hp2.symm)))
        have hij : i = j := Fin.ext (by omega)
        rw [realizeOpt_equal]
        exact ⟨.inl i, .inl j, by simp, by simp, congrArg Sum.inl hij⟩
  · have hnoSysAfter : ¬ realizeOpt w.interp (psSysAfterChk M) (fun _ => none) := by
      rw [psSysAfterChk_eq, realizeOpt_ex]; rintro ⟨m1, hm1⟩
      rw [realizeOpt_conj] at hm1
      obtain ⟨i, rfl, hr⟩ := (realize_psIsChk_at w 0 _ (x := m1) (by simp)).mp hm1.1
      rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2
      rw [realizeOpt_conj] at hm2
      obtain ⟨j, i', rfl, hi', hji⟩ :=
        (realize_fSucc_at_gen w _ (x := m2) (y := .inl i) (by simp) (by simp)).mp hm2.1
      cases hi'
      obtain ⟨j', hj', hl⟩ := (realize_psIsSys_at w 1 _ (x := .inl j) (by simp)).mp hm2.2
      cases hj'
      cases hevj : w.eventAt j with
      | inr _ => simp [hevj] at hl
      | inl s =>
        have hσ : σ (w.takePrefix (DataWord.posIdx j)) = some s := by
          cases w with
          | fin l =>
            dsimp only [DataWord.pos_fin] at j
            rw [compatible_fin_iff] at hcomp; rw [DataWord.eventAt_fin] at hevj
            rw [DataWord.posIdx_fin, DataWord.takePrefix_fin]; exact hcomp.1 j s hevj
          | inf f =>
            dsimp only [DataWord.pos_inf] at j
            rw [compatible_inf_iff] at hcomp; rw [DataWord.eventAt_inf] at hevj
            rw [DataWord.posIdx_inf, DataWord.takePrefix_inf]; exact hcomp j s hevj
        have hany : (w.takePrefix (DataWord.posIdx j)).any Sum.isRight = true := by
          rw [List.any_eq_true]
          refine ⟨w.eventAt i, ?_, hr⟩
          cases w with
          | fin l =>
            dsimp only [DataWord.pos_fin] at i j
            rw [DataWord.posIdx_fin, DataWord.takePrefix_fin, DataWord.eventAt_fin]
            have hlt : i.val < (l.take j.val).length := by
              rw [List.length_take]; simp only [DataWord.posIdx_fin] at hji; omega
            have hget' : (l.take j.val)[i.val] = l[i.val] := List.getElem_take
            rw [← hget']; exact List.getElem_mem _
          | inf f =>
            dsimp only [DataWord.pos_inf] at i j
            rw [DataWord.posIdx_inf, DataWord.takePrefix_inf, DataWord.eventAt_inf]
            simp only [DataWord.posIdx_inf] at hji
            exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
        dsimp only [σ] at hσ; rw [hany] at hσ; cases hσ
    refine ⟨hnoSysAfter, ?_⟩
    obtain ⟨i_any, hi_any⟩ := (realize_psHasChk w).mp ((DataWord.models_iff _ _).mpr hhasChk)
    have hex_idx : ∃ n : ℕ, ∃ i : w.Pos, DataWord.posIdx i = n ∧ (w.eventAt i).isRight :=
      ⟨DataWord.posIdx i_any, i_any, rfl, hi_any⟩
    let n0 := Nat.find hex_idx
    obtain ⟨i0, hi0_idx, hi0_R⟩ := Nat.find_spec hex_idx
    have hprev_L : ∀ i : w.Pos, DataWord.posIdx i < n0 → (w.eventAt i).isLeft := fun i hi => by
      cases h : w.eventAt i with
      | inl _ => rfl
      | inr _ => exact False.elim (Nat.find_min hex_idx hi ⟨i, rfl, by simp [h]⟩)
    by_cases hhasNext : ∃ i1 : w.Pos, DataWord.posIdx i1 = n0 + 1
    · left
      obtain ⟨i1, hi1⟩ := hhasNext
      have hi1_R : (w.eventAt i1).isRight := by
        cases h : w.eventAt i1 with
        | inr _ => rfl
        | inl s =>
          exfalso; apply hnoSysAfter
          rw [psSysAfterChk_eq, realizeOpt_ex]; refine ⟨.inl i0, ?_⟩
          rw [realizeOpt_conj, realize_psIsChk_at w 0 _ (x := .inl i0) (by simp)]
          refine ⟨⟨i0, rfl, hi0_R⟩, ?_⟩
          rw [realizeOpt_ex]; refine ⟨.inl i1, ?_⟩
          rw [realizeOpt_conj,
            realize_fSucc_at_gen w _ (x := .inl i1) (y := .inl i0) (by simp) (by simp),
            realize_psIsSys_at w 1 _ (x := .inl i1) (by simp)]
          exact ⟨⟨i1, i0, rfl, rfl, by omega⟩, ⟨i1, rfl, by simp [h]⟩⟩
      rw [psChkAfterChk_eq, realizeOpt_ex]; refine ⟨.inl i0, ?_⟩
      rw [realizeOpt_conj, realize_psIsChk_at w 0 _ (x := .inl i0) (by simp)]
      refine ⟨⟨i0, rfl, hi0_R⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl i1, ?_⟩
      rw [realizeOpt_conj,
        realize_fSucc_at_gen w _ (x := .inl i1) (y := .inl i0) (by simp) (by simp),
        realize_psIsChk_at w 1 _ (x := .inl i1) (by simp)]
      exact ⟨⟨i1, i0, rfl, rfl, by omega⟩, ⟨i1, rfl, hi1_R⟩⟩
    · right
      cases w with
      | inf f => exact False.elim (hhasNext ⟨n0 + 1, DataWord.posIdx_inf f _⟩)
      | fin l =>
        dsimp only [DataWord.pos_fin] at i0
        rw [DataWord.posIdx_fin] at hi0_idx
        rw [DataWord.eventAt_fin] at hi0_R
        have hlen : l.length = n0 + 1 := by
          have hlt : n0 < l.length := by have := i0.isLt; omega
          by_contra hne
          exact hhasNext ⟨⟨n0 + 1, by omega⟩, DataWord.posIdx_fin l _⟩
        have huniq_chk : ∀ j : Fin l.length, l[j.val].isRight → j.val = n0 := fun j hj => by
          by_contra hne
          have hlt : j.val < n0 := by omega
          have hl := hprev_L j (by rw [DataWord.posIdx_fin]; exact hlt)
          rw [DataWord.eventAt_fin] at hl
          cases h : l[j.val] <;> simp [h] at hl hj
        have hmatch_lt : ∀ j : Fin l.length, j.val < n0 →
            ∃ hlt : j.val < runLen, l[j.val] = .inl (runEv ⟨j.val, hlt⟩) := fun j hj => by
          obtain ⟨hlt, hev⟩ := hmatch_prefix j
            (fun i hi => hprev_L i (by simp only [DataWord.posIdx_fin] at hi ⊢; omega))
          rw [DataWord.eventAt_fin] at hev
          simp only [DataWord.posIdx_fin] at hlt hev
          exact ⟨hlt, hev⟩
        simp only [psJustifiedChk_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
        rintro ⟨φ, hφ, hsat⟩
        have hbadDec_false : ∀ c, ¬ realizeOpt (DataWord.fin l).interp (psBadDec M c)
            (fun _ => none) := by
          intro c hbd
          rw [psBadDec_eq, realizeOpt_ex] at hbd; obtain ⟨m0, hm0⟩ := hbd
          rw [realizeOpt_conj] at hm0
          obtain ⟨i, rfl, hiR⟩ :=
            (realize_psIsChk_at (.fin l) 0 _ (x := m0) (by simp)).mp hm0.1
          dsimp only [DataWord.pos_fin] at i
          rw [DataWord.eventAt_fin] at hiR
          have hi_eq : i.val = n0 := huniq_chk i hiR
          rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2
          rw [realizeOpt_conj] at hm1
          obtain ⟨i', j, hi', rfl, hij⟩ :=
            (realize_fSucc_at_gen (.fin l) _ (x := .inl i) (y := m1) (by simp) (by simp)).mp hm1.1
          cases hi'; dsimp only [DataWord.pos_fin] at j; simp only [DataWord.posIdx_fin] at hij
          rw [realizeOpt_conj, realizeOpt_neg] at hm1
          obtain ⟨j', k, p, hj', hkop, hj_ev⟩ :=
            (realize_psIsOp_at (.fin l) (.dec c) 1 _ (x := .inl j) (by simp)).mp hm1.2.1
          cases hj'
          have hjlt : j.val < n0 := by omega
          obtain ⟨hjrun, hjev'⟩ := hmatch_lt j hjlt
          rw [DataWord.eventAt_fin, hjev'] at hj_ev
          have hjodd : j.val % 2 ≠ 0 := hrunEv_odd ⟨j.val, hjrun⟩ k p (Sum.inl.inj hj_ev)
          dsimp only [runEv] at hj_ev; rw [dite_eq_right hjodd] at hj_ev
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hj_ev
          have hk_eq : (tidx ⟨j.val / 2, by omega⟩).val = k.val := by
            have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
          have hts_dec : ts[j.val / 2].op = .dec c := by
            rw [← (htstep ⟨j.val / 2, by omega⟩).1]
            exact (congrArg MinskyTrans.op (by congr 1)).trans hkop
          obtain ⟨r, hr_lt, hrop, hrp⟩ := hsched.2.2.1 c ⟨j.val / 2, by omega⟩ hts_dec
          dsimp only at hr_lt
          let idx_inc : (DataWord.fin l).Pos := ⟨2 * r.val + 1, by omega⟩
          apply hm1.2.2
          rw [realizeOpt_ex]; refine ⟨.inl idx_inc, ?_⟩
          rw [realizeOpt_conj,
            realize_fSim_at_gen (.fin l) _ (x := .inl idx_inc) (y := .inl j) (by simp) (by simp),
            realize_psIsOp_at (.fin l) (.inc c) 0 _ (x := .inl idx_inc) (by simp)]
          obtain ⟨_, hinc_ev⟩ := hmatch_lt idx_inc (by dsimp [idx_inc]; omega)
          have hinc_odd : idx_inc.val % 2 ≠ 0 := by dsimp [idx_inc]; omega
          have hinc_div : idx_inc.val / 2 = r.val := by dsimp [idx_inc]; omega
          dsimp only [runEv] at hinc_ev; rw [dite_eq_right hinc_odd] at hinc_ev
          have hfin : (⟨idx_inc.val / 2, by omega⟩ : Fin ts.length) = r := Fin.ext hinc_div
          have hinc_ev' : l[idx_inc.val] =
              .inl (⟨M.numStates + (tidx r).val, by omega⟩, .inl (assign r)) := by
            rw [hinc_ev]; congr 2
            · exact Fin.ext (by simp [hfin])
            · rw [hfin]
          refine ⟨?_, idx_inc, tidx r, assign r, rfl, ?_,
            by rw [DataWord.eventAt_fin]; exact hinc_ev'⟩
          · rw [DataWord.domProc_inl (w := .fin l) (i := idx_inc),
              DataWord.domProc_inl (w := .fin l) (i := j),
              DataWord.eventAt_fin, DataWord.eventAt_fin]
            dsimp only [idx_inc]
            rw [hinc_ev', hjev']
            dsimp only [runEv]; rw [dite_eq_right hjodd]
            simp only [Event.proc_inl_inl, Sum.inl.injEq]; exact hrp
          · rw [(htstep r).1]; exact hrop
        have hbadZero_false : ∀ c, ¬ realizeOpt (DataWord.fin l).interp (psBadZero M c)
            (fun _ => none) := by
          intro c hbz
          rw [psBadZero_eq, realizeOpt_conj] at hbz
          rcases hbz with ⟨h1, h2⟩
          rw [realizeOpt_ex] at h1; obtain ⟨m0, hm0⟩ := h1
          rw [realizeOpt_conj] at hm0
          obtain ⟨i, rfl, hiR⟩ :=
            (realize_psIsChk_at (.fin l) 0 _ (x := m0) (by simp)).mp hm0.1
          dsimp only [DataWord.pos_fin] at i
          rw [DataWord.eventAt_fin] at hiR
          have hi_eq : i.val = n0 := huniq_chk i hiR
          rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2
          rw [realizeOpt_conj] at hm1
          obtain ⟨i', j, hi', rfl, hij⟩ :=
            (realize_fSucc_at_gen (.fin l) _ (x := .inl i) (y := m1) (by simp) (by simp)).mp hm1.1
          cases hi'; dsimp only [DataWord.pos_fin] at j; simp only [DataWord.posIdx_fin] at hij
          obtain ⟨j', kz, pz, hj', hkzop, hj_ev⟩ :=
            (realize_psIsOp_at (.fin l) (.zero c) 1 _ (x := .inl j) (by simp)).mp hm1.2
          cases hj'
          have hjlt : j.val < n0 := by omega
          obtain ⟨hjrun, hjev'⟩ := hmatch_lt j hjlt
          rw [DataWord.eventAt_fin, hjev'] at hj_ev
          have hjodd : j.val % 2 ≠ 0 := hrunEv_odd ⟨j.val, hjrun⟩ kz pz (Sum.inl.inj hj_ev)
          dsimp only [runEv] at hj_ev; rw [dite_eq_right hjodd] at hj_ev
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hj_ev
          have hkz_eq : (tidx ⟨j.val / 2, by omega⟩).val = kz.val := by
            have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
          have hts_zero : ts[j.val / 2].op = .zero c := by
            rw [← (htstep ⟨j.val / 2, by omega⟩).1]
            exact (congrArg MinskyTrans.op (by congr 1)).trans hkzop
          rw [realizeOpt_ex] at h2; obtain ⟨m2, hm2⟩ := h2
          rw [realizeOpt_conj, realizeOpt_neg] at hm2
          obtain ⟨u, ku, pu, rfl, hkuop, hu_ev⟩ :=
            (realize_psIsOp_at (.fin l) (.inc c) 0 _ (x := m2) (by simp)).mp hm2.1
          dsimp only [DataWord.pos_fin] at u
          have hult : u.val < n0 := by
            by_contra hge
            have hueq : u.val = n0 := by omega
            have huR : l[u.val].isRight := by
              have : u.val = i0.val := by omega
              simp only [this]; exact hi0_R
            rw [DataWord.eventAt_fin] at hu_ev; simp [hu_ev] at huR
          obtain ⟨hurun, huev'⟩ := hmatch_lt u hult
          rw [DataWord.eventAt_fin, huev'] at hu_ev
          have huodd : u.val % 2 ≠ 0 := hrunEv_odd ⟨u.val, hurun⟩ ku pu (Sum.inl.inj hu_ev)
          dsimp only [runEv] at hu_ev; rw [dite_eq_right huodd] at hu_ev
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_ev
          have hku_eq : (tidx ⟨u.val / 2, by omega⟩).val = ku.val := by
            have := congrArg Fin.val hu_ev.1; dsimp only at this; omega
          have hts_inc : ts[u.val / 2].op = .inc c := by
            rw [← (htstep ⟨u.val / 2, by omega⟩).1]
            exact (congrArg MinskyTrans.op (by congr 1)).trans hkuop
          have hu_lt_j : u.val / 2 < j.val / 2 := by
            have hle : u.val ≤ j.val := by omega
            have hne : u.val ≠ j.val := fun heq => by
              have hdiv : u.val / 2 = j.val / 2 := by omega
              have hts_eq : ts[u.val / 2] = ts[j.val / 2] := by congr 1
              rw [hts_eq, hts_zero] at hts_inc; cases hts_inc
            omega
          obtain ⟨r, hr_lt, hrop, hrp⟩ :=
            hsched.2.2.2 c ⟨j.val / 2, by omega⟩ hts_zero ⟨u.val / 2, by omega⟩ hu_lt_j hts_inc
          dsimp only at hr_lt
          let idx_dec : (DataWord.fin l).Pos := ⟨2 * r.val + 1, by omega⟩
          apply hm2.2
          rw [realizeOpt_ex]; refine ⟨.inl idx_dec, ?_⟩
          rw [realizeOpt_conj,
            realize_fSim_at_gen (.fin l) _ (x := .inl u) (y := .inl idx_dec) (by simp) (by simp),
            realize_psIsOp_at (.fin l) (.dec c) 1 _ (x := .inl idx_dec) (by simp)]
          obtain ⟨_, hdec_ev⟩ := hmatch_lt idx_dec (by dsimp [idx_dec]; omega)
          have hdec_odd : idx_dec.val % 2 ≠ 0 := by dsimp [idx_dec]; omega
          have hdec_div : idx_dec.val / 2 = r.val := by dsimp [idx_dec]; omega
          dsimp only [runEv] at hdec_ev; rw [dite_eq_right hdec_odd] at hdec_ev
          have hfin : (⟨idx_dec.val / 2, by omega⟩ : Fin ts.length) = r := Fin.ext hdec_div
          have hdec_ev' : l[idx_dec.val] =
              .inl (⟨M.numStates + (tidx r).val, by omega⟩, .inl (assign r)) := by
            rw [hdec_ev]; congr 2
            · exact Fin.ext (by simp [hfin])
            · rw [hfin]
          refine ⟨?_, idx_dec, tidx r, assign r, rfl, ?_,
            by rw [DataWord.eventAt_fin]; exact hdec_ev'⟩
          · rw [DataWord.domProc_inl (w := .fin l) (i := u),
              DataWord.domProc_inl (w := .fin l) (i := idx_dec),
              DataWord.eventAt_fin, DataWord.eventAt_fin]
            dsimp only [idx_dec]
            rw [hdec_ev', huev']
            dsimp only [runEv]; rw [dite_eq_right huodd]
            simp only [Event.proc_inl_inl, Sum.inl.injEq]; exact hrp.symm
          · rw [(htstep r).1]; exact hrop
        rcases hφ with rfl | rfl | rfl | rfl
        · exact hbadDec_false false hsat
        · exact hbadDec_false true hsat
        · exact hbadZero_false false hsat
        · exact hbadZero_false true hsat

/-! ### Reverse direction: `HasPartWin → M.Halts` -/

private lemma partSucc_reverse (M : MinskyMachine) (hM : M.Valid) {nS nE : ℕ}
    (hwin : HasPartWin (M.numStates + M.trans.length) 1 nS nE (phiPartSucc M)) :
    M.Halts := by
  rw [MinskyMachine.valid_iff] at hM
  rw [hasPartWin_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  rw [isWinning_iff] at hσ
  obtain ⟨w0, hcomp0, hfair0, _, hallL0, _⟩ := extendPureSys σ [] (prefixCompatible_nil σ)
  have hsat0 := hσ w0 hcomp0 hfair0
  rw [DataWord.models_iff, phiPartSucc_eq, realizeOpt_conj, realizeOpt_conj, realizeOpt_imp,
    realizeOpt_neg] at hsat0
  have hnE : 0 < nE := (realize_hasEnvProc_gen w0).mp ((DataWord.models_iff _ _).mpr hsat0.1)
  let pE : Fin nE := ⟨0, hnE⟩
  let chkEv : EnvEvent 1 nE 0 := (⟨0, by omega⟩, .inl pE)
  have hnoChk0 : ¬ realizeOpt w0.interp psHasChk (fun _ => none) := by
    intro hc; obtain ⟨i, hr⟩ := (realize_psHasChk w0).mp ((DataWord.models_iff _ _).mpr hc)
    have hl := hallL0 i (Nat.zero_le _)
    cases h : w0.eventAt i <;> simp [h] at hl hr
  have hvr0 : realizeOpt w0.interp (psValidRun M) (fun _ => none) := hsat0.2.1 hnoChk0
  simp only [psValidRun_eq, realizeOpt_bigConj, List.mem_cons, List.not_mem_nil, or_false] at hvr0
  have hinit0 := hvr0 _ (Or.inl rfl)
  have hhalt0 := hvr0 _ (Or.inr (Or.inl rfl))
  have hstState0 := hvr0 _ (Or.inr (Or.inr (Or.inl rfl)))
  have hstTrans0 := hvr0 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have huniqInc0 := hvr0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have huniqInc1 := hvr0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have huniqDec0 := hvr0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have huniqDec1 := hvr0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  rw [realizeOpt_ex] at hhalt0
  obtain ⟨mlast, hmlast⟩ := hhalt0
  rw [realizeOpt_conj, realize_psIsLast_0 w0 _ (x := mlast) (by simp)] at hmlast
  obtain ⟨⟨L, hLw, ilast, rfl, hilast⟩, hhalt_act⟩ := hmlast
  subst hLw
  rw [compatible_fin_iff] at hcomp0
  have hpcL : PrefixCompatible σ L := hcomp0.1
  have hno_just : ∀ m ≤ L.length,
      ¬ (DataWord.fin (L.take m ++ [.inr chkEv])).Models (psJustifiedChk M) := by
    intro m hm hjust
    have hpc_m : PrefixCompatible σ (L.take m ++ [.inr chkEv]) :=
      prefixCompatible_append_inr (prefixCompatible_take hpcL m) chkEv
    obtain ⟨w1, hcomp1, hfair1, htake1, hallL1, hlen1⟩ := extendPureSys σ _ hpc_m
    have hsat1 := hσ w1 hcomp1 hfair1
    rw [DataWord.models_iff, phiPartSucc_eq, realizeOpt_conj, realizeOpt_conj, realizeOpt_imp,
      realizeOpt_imp, realizeOpt_neg, realizeOpt_conj, realizeOpt_disj, realizeOpt_neg,
      realizeOpt_neg] at hsat1
    have hlen_m : (L.take m).length = m := by rw [List.length_take, Nat.min_eq_left hm]
    have hlen_pre : (L.take m ++ [Sum.inr chkEv]).length = m + 1 := by simp [hlen_m]
    have hchk_at_m : ∃ im : w1.Pos, DataWord.posIdx im = m ∧ w1.eventAt im = .inr chkEv := by
      cases w1 with
      | fin l1 =>
        have hge := hlen1 l1 rfl
        rw [DataWord.takePrefix_fin] at htake1
        refine ⟨⟨m, by omega⟩, DataWord.posIdx_fin l1 _, ?_⟩
        rw [DataWord.eventAt_fin]
        have h1 :
            (l1.take (L.take m ++ [Sum.inr chkEv]).length)[m]'(by rw [List.length_take]; omega) =
            (L.take m ++ [Sum.inr chkEv])[m]'(by omega) := by
          congr 1
        rw [List.getElem_take] at h1
        rw [h1]; simp [hlen_m]
      | inf f1 =>
        rw [DataWord.takePrefix_inf] at htake1
        refine ⟨m, DataWord.posIdx_inf f1 _, ?_⟩
        rw [DataWord.eventAt_inf]
        have h1 : ((List.range (L.take m ++ [Sum.inr chkEv]).length).map f1)[m]'(by simp; omega) =
            (L.take m ++ [Sum.inr chkEv])[m]'(by omega) := by
          congr 1
        simp only [List.getElem_map, List.getElem_range] at h1
        rw [h1]; simp [hlen_m]
    obtain ⟨im, him_idx, him_ev⟩ := hchk_at_m
    have hhasChk1 : realizeOpt w1.interp psHasChk (fun _ => none) :=
      (DataWord.models_iff _ _).mp ((realize_psHasChk w1).mpr ⟨im, by simp [him_ev]⟩)
    obtain ⟨hnoSys1, hchkOr⟩ := hsat1.2.2 hhasChk1
    have hnoNext : ¬ ∃ i1 : w1.Pos, DataWord.posIdx i1 = m + 1 := by
      rintro ⟨i1, hi1⟩
      apply hnoSys1
      rw [psSysAfterChk_eq, realizeOpt_ex]; refine ⟨.inl im, ?_⟩
      rw [realizeOpt_conj, realize_psIsChk_at w1 0 _ (x := .inl im) (by simp)]
      refine ⟨⟨im, rfl, by simp [him_ev]⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl i1, ?_⟩
      rw [realizeOpt_conj,
        realize_fSucc_at_gen w1 _ (x := .inl i1) (y := .inl im) (by simp) (by simp),
        realize_psIsSys_at w1 1 _ (x := .inl i1) (by simp)]
      exact ⟨⟨i1, im, rfl, rfl, by omega⟩, ⟨i1, rfl, hallL1 i1 (by omega)⟩⟩
    cases w1 with
    | inf f1 => exact hnoNext ⟨m + 1, DataWord.posIdx_inf f1 _⟩
    | fin l1 =>
      have hge := hlen1 l1 rfl
      have hl1_len : l1.length = m + 1 := by
        by_contra hne; exact hnoNext ⟨⟨m + 1, by omega⟩, DataWord.posIdx_fin l1 _⟩
      have hl1_eq : l1 = L.take m ++ [.inr chkEv] := by
        rw [DataWord.takePrefix_fin, hlen_pre, ← hl1_len, List.take_length] at htake1
        exact htake1
      subst hl1_eq
      rcases hchkOr with hchk2 | hnotJust
      · rw [psChkAfterChk_eq, realizeOpt_ex] at hchk2; obtain ⟨m1, hm1⟩ := hchk2
        rw [realizeOpt_conj] at hm1
        obtain ⟨j1, rfl, hj1R⟩ := (realize_psIsChk_at _ 0 _ (x := m1) (by simp)).mp hm1.1
        rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2
        rw [realizeOpt_conj] at hm2
        obtain ⟨j2, j1', rfl, hj1', hsucc⟩ :=
          (realize_fSucc_at_gen _ _ (x := m2) (y := .inl j1) (by simp) (by simp)).mp hm2.1
        cases hj1'; dsimp only [DataWord.pos_fin] at j1 j2; simp only [DataWord.posIdx_fin] at hsucc
        have hj1_lt : j1.val < m := by have := j2.isLt; simp [hlen_m] at this; omega
        have hj1_ev : (L.take m ++ [.inr chkEv])[j1.val] = L[j1.val]'(by omega) := by
          rw [List.getElem_append_left (by omega), List.getElem_take]
        have hl := hallL0 ⟨j1.val, by omega⟩ (Nat.zero_le _)
        rw [DataWord.eventAt_fin, hj1_ev] at hj1R
        rw [DataWord.eventAt_fin] at hl
        cases h : L[j1.val]'(by omega) <;> simp [h] at hl hj1R
      · exact hnotJust ((DataWord.models_iff _ _).mp hjust)
  have hL_len_pos : 0 < L.length := by have := ilast.isLt; omega
  have hL_first : ∃ p : Fin nS, L[0] = .inl (⟨M.initState, by omega⟩, .inl p) := by
    rw [realizeOpt_ex] at hinit0; obtain ⟨m0, hm0⟩ := hinit0
    rw [realizeOpt_conj, realize_psIsFirst_0 (.fin L) _ (x := m0) (by simp),
      realize_ps_fActS_at (.fin L) _ 0 _ (x := m0) (by simp)] at hm0
    obtain ⟨⟨i0, rfl, hi0⟩, ⟨i0', a', p, hi0', hev, ha⟩⟩ := hm0
    cases hi0'; dsimp only [DataWord.pos_fin] at i0; simp only [DataWord.posIdx_fin] at hi0
    have h0 : i0 = ⟨0, hL_len_pos⟩ := Fin.ext hi0
    subst h0; rw [DataWord.eventAt_fin] at hev
    exact ⟨p, by rw [hev]; congr 2; exact Fin.ext ha⟩
  have hL_last : ∃ p : Fin nS,
      L[L.length - 1]'(by omega) = .inl (⟨M.haltState, by omega⟩, .inl p) := by
    obtain ⟨i', a', p, hi', hev, ha⟩ :=
      (realize_ps_fActS_at (.fin L) _ 0 _ (x := .inl ilast) (by simp)).mp hhalt_act
    cases hi'; rw [DataWord.eventAt_fin] at hev
    have hlast_eq : ilast = ⟨L.length - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hlast_eq] at hev
    exact ⟨p, by rw [hev]; congr 2; exact Fin.ext ha⟩
  have halt_step : ∀ i : ℕ, (hi : i < L.length) →
      if i % 2 = 0 then
        ∃ (q : ℕ) (hq : q < M.numStates) (p : Fin nS), L[i] = .inl (⟨q, by omega⟩, .inl p)
      else
        ∃ (k : Fin M.trans.length) (p : Fin nS),
          L[i] = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) ∧
          (∀ (q : ℕ) (hq : q < M.numStates) (p0 : Fin nS),
            L[i - 1]'(by omega) = .inl (⟨q, by omega⟩, .inl p0) → M.trans[k.val].src = q) ∧
          ∃ (hi1 : i + 1 < L.length) (p1 : Fin nS),
            L[i + 1] = .inl (⟨M.trans[k.val].dst, by
              have := (hM.2.2.2 M.trans[k.val] (List.getElem_mem _)).2.1; omega⟩, .inl p1) := by
    intro i
    induction i with
    | zero =>
      intro _; simp only [Nat.zero_mod, ↓reduceIte]
      obtain ⟨p, hp⟩ := hL_first
      exact ⟨M.initState, hM.1, p, hp⟩
    | succ i ih =>
      intro hi
      have ihi := ih (by omega)
      by_cases heven : i % 2 = 0
      · simp only [heven, ↓reduceIte] at ihi
        have hodd : (i + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        obtain ⟨q, hq, p0, hLi⟩ := ihi
        rw [realizeOpt_all] at hstState0
        have hst := hstState0 (.inl ⟨i, by omega⟩)
        rw [realizeOpt_bigConj] at hst
        have hqF := hst _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
        rw [realizeOpt_imp] at hqF
        have hact : realizeOpt (DataWord.fin L).interp (fActS q 0)
            (Function.update (fun _ => none) 0 (some (.inl ⟨i, by omega⟩))) :=
          (realize_ps_fActS_at (.fin L) q 0 _ (x := .inl ⟨i, by omega⟩) (by simp)).mpr
            ⟨⟨i, by omega⟩, ⟨q, by omega⟩, p0, rfl, by rw [DataWord.eventAt_fin]; exact hLi, rfl⟩
        have hnext := hqF hact
        rw [realizeOpt_all] at hnext
        have hnext1 := hnext (.inl ⟨i + 1, hi⟩)
        rw [realizeOpt_imp] at hnext1
        have hsucc : realizeOpt (DataWord.fin L).interp (fSucc 1 0)
            (Function.update (Function.update (fun _ => none) 0 (some (.inl ⟨i, by omega⟩)))
              1 (some (.inl ⟨i + 1, hi⟩))) :=
          (realize_fSucc_at_gen (.fin L) _ (x := .inl ⟨i + 1, hi⟩) (y := .inl ⟨i, by omega⟩)
              (by simp) (by simp)).mpr
            ⟨⟨i + 1, hi⟩, ⟨i, by omega⟩, rfl, rfl, by simp only [DataWord.posIdx_fin]⟩
        obtain ⟨j, k, p, hj, hsrc, hLj⟩ :=
          (realize_psIsTransFrom_at (.fin L) q 1 _ (x := .inl ⟨i + 1, hi⟩) (by simp)).mp
            (hnext1 hsucc)
        cases hj
        rw [realizeOpt_all] at hstTrans0
        have htr := hstTrans0 (.inl ⟨i + 1, hi⟩)
        rw [realizeOpt_bigConj] at htr
        have hkF := htr _ (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)
        rw [List.getElem?_eq_getElem k.isLt] at hkF; dsimp only at hkF
        rw [realizeOpt_imp] at hkF
        have hact_k : realizeOpt (DataWord.fin L).interp (fActS (M.numStates + k.val) 0)
            (Function.update (fun _ => none) 0 (some (.inl ⟨i + 1, hi⟩))) :=
          (realize_ps_fActS_at (.fin L) _ 0 _ (x := .inl ⟨i + 1, hi⟩) (by simp)).mpr
            ⟨⟨i + 1, hi⟩, ⟨M.numStates + k.val, by omega⟩, p, rfl, hLj, rfl⟩
        obtain ⟨m2, hm2⟩ := (realizeOpt_ex.mp (hkF hact_k))
        rw [realizeOpt_conj] at hm2
        obtain ⟨j2, j1', rfl, hj1', h21⟩ :=
          (realize_fSucc_at_gen (.fin L) _ (x := m2) (y := .inl ⟨i + 1, hi⟩)
            (by simp) (by simp)).mp hm2.1
        cases hj1'; dsimp only [DataWord.pos_fin] at j2; simp only [DataWord.posIdx_fin] at h21
        obtain ⟨j2', a2, p2, hj2', hLj2, ha2⟩ :=
          (realize_ps_fActS_at (.fin L) _ 1 _ (x := .inl j2) (by simp)).mp hm2.2
        cases hj2'
        have hi2 : i + 1 + 1 < L.length := by have := j2.isLt; omega
        have hj2_eq : j2 = ⟨i + 1 + 1, hi2⟩ := Fin.ext (by omega)
        subst hj2_eq
        rw [DataWord.eventAt_fin] at hLj
        refine ⟨k, p, hLj, fun q' _ p0' hLi' => ?_, hi2, p2, ?_⟩
        · simp only [Nat.add_sub_cancel] at hLi'
          rw [hLi] at hLi'; simp only [Sum.inl.injEq, Prod.mk.injEq] at hLi'
          have : q = q' := congrArg Fin.val hLi'.1
          rw [← this]; exact hsrc
        · rw [DataWord.eventAt_fin] at hLj2
          rw [hLj2]; congr 2; exact Fin.ext ha2
      · simp only [heven, ↓reduceIte] at ihi
        have heven1 : (i + 1) % 2 = 0 := by omega
        simp only [heven1, ↓reduceIte]
        obtain ⟨k, _, _, _, _, p1, hLi1⟩ := ihi
        exact ⟨M.trans[k.val].dst, (hM.2.2.2 M.trans[k.val] (List.getElem_mem _)).2.1, p1, hLi1⟩
  have hlen_odd : L.length % 2 = 1 := by
    by_contra hne
    have hlast_odd : (L.length - 1) % 2 ≠ 0 := by omega
    have hs := halt_step (L.length - 1) (by omega)
    simp only [hlast_odd, ↓reduceIte] at hs
    obtain ⟨_, _, _, _, hi1, _⟩ := hs; omega
  let m := L.length / 2
  have hLm : L.length = 2 * m + 1 := by omega
  have hget_even : ∀ r : Fin (m + 1),
      ∃ (q : ℕ) (hq : q < M.numStates) (p : Fin nS),
        L[2 * r.val]'(by omega) = .inl (⟨q, by omega⟩, .inl p) := fun r => by
    have hs := halt_step (2 * r.val) (by omega)
    simp only [show (2 * r.val) % 2 = 0 by omega, ↓reduceIte] at hs
    exact hs
  have hget_odd : ∀ r : Fin m,
      ∃ (k : Fin M.trans.length) (p : Fin nS),
        L[2 * r.val + 1]'(by omega) = .inl (⟨M.numStates + k.val, by omega⟩, .inl p) ∧
        (∀ (q : ℕ) (hq : q < M.numStates) (p0 : Fin nS),
          L[2 * r.val]'(by omega) = .inl (⟨q, by omega⟩, .inl p0) → M.trans[k.val].src = q) ∧
        ∃ p1 : Fin nS, L[2 * r.val + 2]'(by omega) = .inl (⟨M.trans[k.val].dst, by
          have := (hM.2.2.2 M.trans[k.val] (List.getElem_mem _)).2.1; omega⟩, .inl p1) := by
    intro r
    have hs := halt_step (2 * r.val + 1) (by omega)
    simp only [show (2 * r.val + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hs
    obtain ⟨k, p, h1, h2, _, p1, h3⟩ := hs
    exact ⟨k, p, h1, fun q hq p0 hL => h2 q hq p0 hL, p1, h3⟩
  classical
  let qs : Fin (m + 1) → ℕ := fun r => Classical.choose (hget_even r)
  let tidx : Fin m → Fin M.trans.length := fun r => Classical.choose (hget_odd r)
  let assign : Fin m → Fin nS := fun r => Classical.choose (Classical.choose_spec (hget_odd r))
  let ts : List MinskyTrans := (List.finRange m).map fun r => M.trans[(tidx r).val]
  have hts_len : ts.length = m := by simp [ts]
  have hts_get : ∀ r : Fin m, ts[r.val]'(by omega) = M.trans[(tidx r).val] := fun r => by
    simp [ts]
  have hqs_spec : ∀ r : Fin (m + 1),
      ∃ (hq : qs r < M.numStates) (p : Fin nS),
        L[2 * r.val]'(by omega) = .inl (⟨qs r, by omega⟩, .inl p) := fun r =>
    Classical.choose_spec (hget_even r)
  have hodd_spec : ∀ r : Fin m,
      L[2 * r.val + 1]'(by omega) =
        .inl (⟨M.numStates + (tidx r).val, by omega⟩, .inl (assign r)) ∧
      (∀ (q : ℕ) (hq : q < M.numStates) (p0 : Fin nS),
        L[2 * r.val]'(by omega) = .inl (⟨q, by omega⟩, .inl p0) → M.trans[(tidx r).val].src = q) ∧
      ∃ p1 : Fin nS, L[2 * r.val + 2]'(by omega) = .inl (⟨M.trans[(tidx r).val].dst, by
        have := (hM.2.2.2 M.trans[(tidx r).val] (List.getElem_mem _)).2.1; omega⟩, .inl p1) :=
    fun r => Classical.choose_spec (Classical.choose_spec (hget_odd r))
  refine halts_of_process_schedule M ts (fun r => qs ⟨r.val, by omega⟩)
    (fun r => assign ⟨r.val, by omega⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; rw [hts_get ⟨i.val, by omega⟩]; exact List.getElem_mem _
  · obtain ⟨_, p1, h1⟩ := hqs_spec ⟨0, by omega⟩
    obtain ⟨p0, h0⟩ := hL_first
    simp only [mul_zero] at h1; rw [h0] at h1; simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
    exact (congrArg Fin.val h1.1).symm
  · obtain ⟨_, p1, h1⟩ := hqs_spec ⟨m, by omega⟩
    obtain ⟨p0, h0⟩ := hL_last
    have hidx : 2 * m = L.length - 1 := by omega
    simp only [hidx] at h1; rw [h0] at h1; simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
    have hfin : (⟨ts.length, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext hts_len
    rw [hfin]; exact (congrArg Fin.val h1.1).symm
  · intro i
    rw [hts_get ⟨i.val, by omega⟩]
    obtain ⟨hq, p0, h0⟩ := hqs_spec ⟨i.val, by omega⟩
    exact (hodd_spec ⟨i.val, by omega⟩).2.1 _ hq p0 h0
  · intro i
    rw [hts_get ⟨i.val, by omega⟩]
    obtain ⟨_, p1, h1⟩ := (hodd_spec ⟨i.val, by omega⟩).2
    obtain ⟨_, p2, h2⟩ := hqs_spec ⟨i.val + 1, by omega⟩
    have hidx : 2 * (i.val + 1) = 2 * i.val + 2 := by omega
    simp only [hidx] at h2; rw [h1] at h2; simp only [Sum.inl.injEq, Prod.mk.injEq] at h2
    exact congrArg Fin.val h2.1
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro c i j hi hj heq
      rw [hts_get ⟨i.val, by omega⟩] at hi; rw [hts_get ⟨j.val, by omega⟩] at hj
      have hun : realizeOpt (DataWord.fin L).interp (psUniqueOp M (.inc c)) (fun _ => none) := by
        cases c <;> assumption
      rw [psUniqueOp_eq, realizeOpt_all] at hun
      let pi : (DataWord.fin L).Pos := ⟨2 * i.val + 1, by omega⟩
      let pj : (DataWord.fin L).Pos := ⟨2 * j.val + 1, by omega⟩
      have h1 := hun (.inl pi)
      rw [realizeOpt_imp] at h1
      have hop1 : realizeOpt (DataWord.fin L).interp (psIsOp M (.inc c) 0)
          (Function.update (fun _ => none) 0 (some (.inl pi))) :=
        (realize_psIsOp_at (.fin L) _ 0 _ (x := .inl pi) (by simp)).mpr
          ⟨pi, tidx ⟨i.val, by omega⟩, assign ⟨i.val, by omega⟩, rfl, hi,
            by rw [DataWord.eventAt_fin]; exact (hodd_spec ⟨i.val, by omega⟩).1⟩
      have h2 := (realizeOpt_all.mp (h1 hop1)) (.inl pj)
      rw [realizeOpt_imp, realizeOpt_conj] at h2
      have hsim : realizeOpt (DataWord.fin L).interp (fSim 0 1)
          (Function.update (Function.update (fun _ => none) 0 (some (.inl pi))) 1
            (some (.inl pj))) :=
        (realize_fSim_at_gen (.fin L) _ (x := .inl pi) (y := .inl pj) (by simp) (by simp)).mpr
          (by
            rw [DataWord.domProc_inl, DataWord.domProc_inl, DataWord.eventAt_fin,
              DataWord.eventAt_fin]
            dsimp only [pi, pj]
            rw [(hodd_spec ⟨i.val, by omega⟩).1, (hodd_spec ⟨j.val, by omega⟩).1]
            simp only [Event.proc_inl_inl, heq])
      have hop2 : realizeOpt (DataWord.fin L).interp (psIsOp M (.inc c) 1)
          (Function.update (Function.update (fun _ => none) 0 (some (.inl pi))) 1
            (some (.inl pj))) :=
        (realize_psIsOp_at (.fin L) _ 1 _ (x := .inl pj) (by simp)).mpr
          ⟨pj, tidx ⟨j.val, by omega⟩, assign ⟨j.val, by omega⟩, rfl, hj,
            by rw [DataWord.eventAt_fin]; exact (hodd_spec ⟨j.val, by omega⟩).1⟩
      have heq_m := h2 ⟨hsim, hop2⟩
      rw [realizeOpt_equal] at heq_m
      obtain ⟨mx, my, hx, hy, hxy⟩ := heq_m
      simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
        Option.some.injEq] at hx hy
      subst hx; subst hy
      have hval := congrArg Fin.val (Sum.inl.inj hxy)
      dsimp only [pi, pj] at hval
      exact Fin.ext (by omega)
    · intro c i j hi hj heq
      rw [hts_get ⟨i.val, by omega⟩] at hi; rw [hts_get ⟨j.val, by omega⟩] at hj
      have hun : realizeOpt (DataWord.fin L).interp (psUniqueOp M (.dec c)) (fun _ => none) := by
        cases c <;> assumption
      rw [psUniqueOp_eq, realizeOpt_all] at hun
      let pi : (DataWord.fin L).Pos := ⟨2 * i.val + 1, by omega⟩
      let pj : (DataWord.fin L).Pos := ⟨2 * j.val + 1, by omega⟩
      have h1 := hun (.inl pi)
      rw [realizeOpt_imp] at h1
      have hop1 : realizeOpt (DataWord.fin L).interp (psIsOp M (.dec c) 0)
          (Function.update (fun _ => none) 0 (some (.inl pi))) :=
        (realize_psIsOp_at (.fin L) _ 0 _ (x := .inl pi) (by simp)).mpr
          ⟨pi, tidx ⟨i.val, by omega⟩, assign ⟨i.val, by omega⟩, rfl, hi,
            by rw [DataWord.eventAt_fin]; exact (hodd_spec ⟨i.val, by omega⟩).1⟩
      have h2 := (realizeOpt_all.mp (h1 hop1)) (.inl pj)
      rw [realizeOpt_imp, realizeOpt_conj] at h2
      have hsim : realizeOpt (DataWord.fin L).interp (fSim 0 1)
          (Function.update (Function.update (fun _ => none) 0 (some (.inl pi))) 1
            (some (.inl pj))) :=
        (realize_fSim_at_gen (.fin L) _ (x := .inl pi) (y := .inl pj) (by simp) (by simp)).mpr
          (by
            rw [DataWord.domProc_inl, DataWord.domProc_inl, DataWord.eventAt_fin,
              DataWord.eventAt_fin]
            dsimp only [pi, pj]
            rw [(hodd_spec ⟨i.val, by omega⟩).1, (hodd_spec ⟨j.val, by omega⟩).1]
            simp only [Event.proc_inl_inl, heq])
      have hop2 : realizeOpt (DataWord.fin L).interp (psIsOp M (.dec c) 1)
          (Function.update (Function.update (fun _ => none) 0 (some (.inl pi))) 1
            (some (.inl pj))) :=
        (realize_psIsOp_at (.fin L) _ 1 _ (x := .inl pj) (by simp)).mpr
          ⟨pj, tidx ⟨j.val, by omega⟩, assign ⟨j.val, by omega⟩, rfl, hj,
            by rw [DataWord.eventAt_fin]; exact (hodd_spec ⟨j.val, by omega⟩).1⟩
      have heq_m := h2 ⟨hsim, hop2⟩
      rw [realizeOpt_equal] at heq_m
      obtain ⟨mx, my, hx, hy, hxy⟩ := heq_m
      simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
        Option.some.injEq] at hx hy
      subst hx; subst hy
      have hval := congrArg Fin.val (Sum.inl.inj hxy)
      dsimp only [pi, pj] at hval
      exact Fin.ext (by omega)
    · intro c i hi
      rw [hts_get ⟨i.val, by omega⟩] at hi
      by_contra hno
      let m_cut := 2 * i.val + 2
      apply hno_just m_cut (by omega)
      rw [DataWord.models_iff, psJustifiedChk_eq, realizeOpt_bigDisj]
      refine ⟨psBadDec M c, by cases c <;> simp, ?_⟩
      let L' := L.take m_cut ++ [.inr chkEv]
      have htake_len : (L.take m_cut).length = m_cut := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hL'_len : L'.length = m_cut + 1 := by simp [L', htake_len]
      rw [psBadDec_eq, realizeOpt_ex]
      refine ⟨.inl ⟨m_cut, by rw [hL'_len]; omega⟩, ?_⟩
      rw [realizeOpt_conj,
        realize_psIsChk_at (.fin L') 0 _ (x := .inl ⟨m_cut, by rw [hL'_len]; omega⟩) (by simp)]
      refine ⟨⟨⟨m_cut, by rw [hL'_len]; omega⟩, rfl,
        by rw [DataWord.eventAt_fin]; simp [L', htake_len]⟩, ?_⟩
      let p_dec : (DataWord.fin L').Pos := ⟨2 * i.val + 1, by rw [hL'_len]; omega⟩
      rw [realizeOpt_ex]
      refine ⟨.inl p_dec, ?_⟩
      rw [realizeOpt_conj,
        realize_fSucc_at_gen (.fin L') _ (x := .inl ⟨m_cut, by rw [hL'_len]; omega⟩)
          (y := .inl p_dec) (by simp) (by simp)]
      refine ⟨⟨⟨m_cut, by rw [hL'_len]; omega⟩, p_dec, rfl, rfl,
        by dsimp only [m_cut, p_dec]; simp only [DataWord.posIdx_fin]⟩, ?_⟩
      rw [realizeOpt_conj, realizeOpt_neg,
        realize_psIsOp_at (.fin L') (.dec c) 1 _ (x := .inl p_dec) (by simp)]
      have hL'_dec : L'[2 * i.val + 1]'(by rw [hL'_len]; omega) =
          .inl (⟨M.numStates + (tidx ⟨i.val, by omega⟩).val, by omega⟩,
            .inl (assign ⟨i.val, by omega⟩)) := by
        dsimp only [L']
        rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
        exact (hodd_spec ⟨i.val, by omega⟩).1
      refine ⟨⟨p_dec, tidx ⟨i.val, by omega⟩,
          assign ⟨i.val, by omega⟩, rfl, hi, by rw [DataWord.eventAt_fin]; exact hL'_dec⟩, ?_⟩
      rw [realizeOpt_ex]; rintro ⟨mx, hmx⟩
      rw [realizeOpt_conj] at hmx
      obtain ⟨j, kj, pj, rfl, hkjop, hj_ev⟩ :=
        (realize_psIsOp_at (.fin L') (.inc c) 0 _ (x := mx) (by simp)).mp hmx.2
      rw [realize_fSim_at_gen (.fin L') _ (x := .inl j)
        (y := .inl p_dec) (by simp) (by simp)] at hmx
      rw [DataWord.domProc_inl, DataWord.domProc_inl, hj_ev, DataWord.eventAt_fin] at hmx
      dsimp only [p_dec] at hmx
      rw [hL'_dec] at hmx
      simp only [Event.proc_inl_inl, Sum.inl.injEq] at hmx
      dsimp only [DataWord.pos_fin] at j
      have hj_lt : j.val < m_cut := by
        by_contra hge
        have hjeq : j.val = m_cut := by have := j.isLt; omega
        rw [DataWord.eventAt_fin] at hj_ev
        have hchk : L'[j.val] = .inr chkEv := by simp [L', hjeq, htake_len]
        rw [hchk] at hj_ev; cases hj_ev
      have hj_L : L[j.val]'(by omega) =
          .inl (⟨M.numStates + kj.val, by omega⟩, .inl pj) := by
        rw [DataWord.eventAt_fin] at hj_ev
        dsimp only [L'] at hj_ev
        rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take] at hj_ev
        exact hj_ev
      have hjodd : j.val % 2 ≠ 0 := by
        intro hev
        obtain ⟨hq, p0, hL0⟩ := hqs_spec ⟨j.val / 2, by omega⟩
        have hidx : 2 * (j.val / 2) = j.val := by omega
        simp only [hidx] at hL0; rw [hL0] at hj_L
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hj_L
        have := congrArg Fin.val hj_L.1; dsimp only at this; omega
      have hjr_lt : j.val / 2 < i.val := by
        have hle : j.val / 2 ≤ i.val := by omega
        have hne : j.val / 2 ≠ i.val := fun heq => by
          have hj_eq_i : j.val = 2 * i.val + 1 := by omega
          have h1 := (hodd_spec ⟨i.val, by omega⟩).1
          simp only [hj_eq_i] at hj_L; rw [h1] at hj_L
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hj_L
          have : (tidx ⟨i.val, by omega⟩).val = kj.val := by
            have := congrArg Fin.val hj_L.1; dsimp only at this; omega
          have htr_eq : M.trans[(tidx ⟨i.val, by omega⟩).val] = M.trans[kj.val] := by congr 1
          rw [htr_eq, hkjop] at hi; cases hi
        omega
      have h1 := (hodd_spec ⟨j.val / 2, by omega⟩).1
      have hidx : 2 * (j.val / 2) + 1 = j.val := by omega
      simp only [hidx] at h1; rw [h1] at hj_L
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hj_L
      have hkeq : (tidx ⟨j.val / 2, by omega⟩).val = kj.val := by
        have := congrArg Fin.val hj_L.1; dsimp only at this; omega
      have hpeq : assign ⟨j.val / 2, by omega⟩ = pj := hj_L.2
      exact hno ⟨⟨j.val / 2, by omega⟩, hjr_lt,
        by
          rw [hts_get ⟨j.val / 2, by omega⟩]
          exact (congrArg MinskyTrans.op (by congr 1)).trans hkjop,
        hpeq.trans hmx.1⟩
    · intro c i hi j hji hjop
      rw [hts_get ⟨i.val, by omega⟩] at hi; rw [hts_get ⟨j.val, by omega⟩] at hjop
      by_contra hno
      let m_cut := 2 * i.val + 2
      apply hno_just m_cut (by omega)
      rw [DataWord.models_iff, psJustifiedChk_eq, realizeOpt_bigDisj]
      refine ⟨psBadZero M c, by cases c <;> simp, ?_⟩
      let L' := L.take m_cut ++ [.inr chkEv]
      have htake_len : (L.take m_cut).length = m_cut := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hL'_len : L'.length = m_cut + 1 := by simp [L', htake_len]
      rw [psBadZero_eq, realizeOpt_conj]
      constructor
      · rw [realizeOpt_ex]; refine ⟨.inl ⟨m_cut, by rw [hL'_len]; omega⟩, ?_⟩
        rw [realizeOpt_conj,
          realize_psIsChk_at (.fin L') 0 _ (x := .inl ⟨m_cut, by rw [hL'_len]; omega⟩) (by simp)]
        refine ⟨⟨⟨m_cut, by rw [hL'_len]; omega⟩, rfl,
          by rw [DataWord.eventAt_fin]; simp [L', htake_len]⟩, ?_⟩
        rw [realizeOpt_ex]; refine ⟨.inl ⟨2 * i.val + 1, by rw [hL'_len]; omega⟩, ?_⟩
        rw [realizeOpt_conj,
          realize_fSucc_at_gen (.fin L') _ (x := .inl ⟨m_cut, by rw [hL'_len]; omega⟩)
            (y := .inl ⟨2 * i.val + 1, by rw [hL'_len]; omega⟩) (by simp) (by simp),
          realize_psIsOp_at (.fin L') (.zero c) 1 _
            (x := .inl ⟨2 * i.val + 1, by rw [hL'_len]; omega⟩) (by simp)]
        have hL'_zero : L'[2 * i.val + 1]'(by rw [hL'_len]; omega) =
            .inl (⟨M.numStates + (tidx ⟨i.val, by omega⟩).val, by omega⟩,
              .inl (assign ⟨i.val, by omega⟩)) := by
          dsimp only [L']
          rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
          exact (hodd_spec ⟨i.val, by omega⟩).1
        exact ⟨⟨⟨m_cut, by rw [hL'_len]; omega⟩, ⟨2 * i.val + 1, by rw [hL'_len]; omega⟩, rfl, rfl,
            by simp only [DataWord.posIdx_fin]; dsimp [m_cut]⟩,
          ⟨⟨2 * i.val + 1, by rw [hL'_len]; omega⟩, tidx ⟨i.val, by omega⟩,
            assign ⟨i.val, by omega⟩, rfl, hi, by rw [DataWord.eventAt_fin]; exact hL'_zero⟩⟩
      · let p_inc : (DataWord.fin L').Pos := ⟨2 * j.val + 1, by rw [hL'_len]; omega⟩
        rw [realizeOpt_ex]; refine ⟨.inl p_inc, ?_⟩
        rw [realizeOpt_conj, realizeOpt_neg,
          realize_psIsOp_at (.fin L') (.inc c) 0 _ (x := .inl p_inc) (by simp)]
        have hL'_inc : L'[2 * j.val + 1]'(by rw [hL'_len]; omega) =
            .inl (⟨M.numStates + (tidx ⟨j.val, by omega⟩).val, by omega⟩,
              .inl (assign ⟨j.val, by omega⟩)) := by
          dsimp only [L']
          rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
          exact (hodd_spec ⟨j.val, by omega⟩).1
        refine ⟨⟨p_inc, tidx ⟨j.val, by omega⟩,
            assign ⟨j.val, by omega⟩, rfl, hjop, by rw [DataWord.eventAt_fin]; exact hL'_inc⟩, ?_⟩
        rw [realizeOpt_ex]; rintro ⟨my, hmy⟩
        rw [realizeOpt_conj] at hmy
        obtain ⟨u, ku, pu, rfl, hkuop, hu_ev⟩ :=
          (realize_psIsOp_at (.fin L') (.dec c) 1 _ (x := my) (by simp)).mp hmy.2
        rw [realize_fSim_at_gen (.fin L') _
          (x := .inl p_inc) (y := .inl u) (by simp) (by simp)] at hmy
        rw [DataWord.domProc_inl, DataWord.domProc_inl, hu_ev, DataWord.eventAt_fin] at hmy
        dsimp only [p_inc] at hmy
        rw [hL'_inc] at hmy
        simp only [Event.proc_inl_inl, Sum.inl.injEq] at hmy
        dsimp only [DataWord.pos_fin] at u
        have hu_lt : u.val < m_cut := by
          by_contra hge
          have hueq : u.val = m_cut := by have := u.isLt; omega
          rw [DataWord.eventAt_fin] at hu_ev
          have hchk : L'[u.val] = .inr chkEv := by simp [L', hueq, htake_len]
          rw [hchk] at hu_ev; cases hu_ev
        have hu_L : L[u.val]'(by omega) =
            .inl (⟨M.numStates + ku.val, by omega⟩, .inl pu) := by
          rw [DataWord.eventAt_fin] at hu_ev
          dsimp only [L'] at hu_ev
          rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take] at hu_ev
          exact hu_ev
        have huodd : u.val % 2 ≠ 0 := by
          intro hev
          obtain ⟨hq, p0, hL0⟩ := hqs_spec ⟨u.val / 2, by omega⟩
          have hidx : 2 * (u.val / 2) = u.val := by omega
          simp only [hidx] at hL0; rw [hL0] at hu_L
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_L
          have := congrArg Fin.val hu_L.1; dsimp only at this; omega
        have hur_lt : u.val / 2 < i.val := by
          have hle : u.val / 2 ≤ i.val := by omega
          have hne : u.val / 2 ≠ i.val := fun heq => by
            have hu_eq_i : u.val = 2 * i.val + 1 := by omega
            have h1 := (hodd_spec ⟨i.val, by omega⟩).1
            simp only [hu_eq_i] at hu_L; rw [h1] at hu_L
            simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_L
            have : (tidx ⟨i.val, by omega⟩).val = ku.val := by
              have := congrArg Fin.val hu_L.1; dsimp only at this; omega
            have htr_eq : M.trans[(tidx ⟨i.val, by omega⟩).val] = M.trans[ku.val] := by congr 1
            rw [htr_eq, hkuop] at hi; cases hi
          omega
        have h1 := (hodd_spec ⟨u.val / 2, by omega⟩).1
        have hidx : 2 * (u.val / 2) + 1 = u.val := by omega
        simp only [hidx] at h1; rw [h1] at hu_L
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_L
        have hkeq : (tidx ⟨u.val / 2, by omega⟩).val = ku.val := by
          have := congrArg Fin.val hu_L.1; dsimp only at this; omega
        have hpeq : assign ⟨u.val / 2, by omega⟩ = pu := hu_L.2
        exact hno ⟨⟨u.val / 2, by omega⟩, hur_lt,
          by
            rw [hts_get ⟨u.val / 2, by omega⟩]
            exact (congrArg MinskyTrans.op (by congr 1)).trans hkuop,
          hpeq.trans hmy.1.symm⟩

/-! ### Main theorems -/

public section

/-- **Theorem 4** (`th:twoeqplusone`, `main.tex:837-840`): `PartSynth(FO^2[~, +1])` is
undecidable. -/
theorem theorem_partSynth_FOtwoeqplusone_undecidable :
    ¬ ComputablePred (PartSynth IsFOtwoeqplusone) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redPartSucc fun M hM => ?_
  rw [partSynth_iff]
  constructor
  · intro hH
    exact ⟨redPartSucc_isFOtwoeqplusone M hM, partSucc_forward M hM hH⟩
  · rintro ⟨_, nS, nE, hwin⟩
    exact partSucc_reverse M hM hwin

/-- Corollary of Theorem 4: `PartSynth(FO^2[~, <, +1])` is undecidable. -/
theorem theorem_partSynth_FOtwoall_undecidable :
    ¬ ComputablePred (PartSynth IsFOtwoall) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redPartSucc fun M hM => ?_
  rw [partSynth_iff]
  constructor
  · intro hH
    exact ⟨(redPartSucc_isFOtwoeqplusone M hM).toFOtwoall, partSucc_forward M hM hH⟩
  · rintro ⟨_, nS, nE, hwin⟩
    exact partSucc_reverse M hM hwin

end

end Papers.arxiv_2307_04499
