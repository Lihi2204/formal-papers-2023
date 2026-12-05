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
public import Papers.arxiv_2307_04499.UndecPartOrdDef
import Papers.arxiv_2307_04499.UndecCommon

/-!
# Forward Direction of `PartSynth(FO^2[~, <])` Undecidability

This module proves the forward direction (`M.Halts → ∃ nS nE, HasPartWin ... (phiPartOrd M)`)
for Theorem 3 (`th:twoeqord`, `main.tex:668-833`).

## Main results

* `Papers.arxiv_2307_04499.partOrd_forward`: if a valid Minsky machine `M` halts, then
  System wins the partitioned synthesis game for `phiPartOrd M`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-- Forward direction of Theorem 3: if a valid Minsky machine `M` halts, then System has a
winning strategy in the partitioned synthesis game for `phiPartOrd M`. -/
theorem partOrd_forward (M : MinskyMachine) (hM : M.Valid) (hH : M.Halts) :
    ∃ nS nE, HasPartWin (M.numStates + M.trans.length) 2 nS nE (phiPartOrd M) := by
  classical
  have hM' := hM
  rw [MinskyMachine.valid_iff] at hM
  obtain ⟨ts, hvalidRun⟩ := M.halts_iff_exists_validRun.mp hH
  obtain ⟨assign, hsched⟩ := validRun_exists_process_schedule M ts hvalidRun
  obtain ⟨qs, tidx, hq0, hqlast, hqlt, htstep⟩ := validRun_exists_seq M hM' ts hvalidRun
  let nS := ts.length + 1
  let p0 : Fin nS := ⟨0, by omega⟩
  let runLen := 3 * ts.length + 1
  let runSys (idx : ℕ) (hidx : idx < runLen) (hmod : idx % 3 ≠ 2) :
      SysEvent (M.numStates + M.trans.length) nS 0 :=
    if h0 : idx % 3 = 0 then
      (⟨qs ⟨idx / 3, by omega⟩, by have := hqlt ⟨idx / 3, by omega⟩; omega⟩, .inl p0)
    else
      (⟨M.numStates + (tidx ⟨idx / 3, by omega⟩).val, by omega⟩, .inl (assign ⟨idx / 3, by omega⟩))
  let matchAt (idx : ℕ) (e : Event (M.numStates + M.trans.length) 2 nS 1 0) : Prop :=
    ∃ hlt : idx < runLen,
      if hm : idx % 3 = 2 then ∃ p, e = .inr (⟨0, by omega⟩, p)
      else e = .inl (runSys idx hlt hm)
  let σ : Strategy (M.numStates + M.trans.length) 2 nS 1 0 := fun h =>
    if hok : (∀ i : Fin h.length, matchAt i.val h[i.val]) ∧ h.length < runLen then
      if hm : h.length % 3 = 2 then none else some (runSys h.length hok.2 hm)
    else none
  refine ⟨nS, 1, ?_⟩
  rw [hasPartWin_iff]
  refine ⟨σ, ?_⟩
  rw [isWinning_iff]
  intro w hcomp _hfair
  rw [DataWord.models_iff, phiPartOrd_eq, realizeOpt_conj]
  refine ⟨(DataWord.models_iff _ _).mp ((realize_hasEnvProc_gen w).mpr (by omega)), ?_⟩
  simp only [realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hall : ∀ i : w.Pos, matchAt (DataWord.posIdx i) (w.eventAt i)
  · cases w with
    | inf f =>
      exfalso; obtain ⟨hlt, _⟩ := hall runLen; rw [DataWord.posIdx_inf] at hlt; omega
    | fin l =>
      have hlen_le : l.length ≤ runLen := by
        by_contra hgt
        obtain ⟨hlt, _⟩ := hall ⟨runLen, by omega⟩
        rw [DataWord.posIdx_fin] at hlt; dsimp only at hlt; omega
      have hnoKo : ¬ realizeOpt (DataWord.fin l).interp poHasKoE (fun _ => none) := by
        rw [poHasKoE_eq, realizeOpt_ex]; rintro ⟨m, hm⟩
        obtain ⟨i, a', p, rfl, hev, ha1⟩ := (po_fActE_at (.fin l) 1 0 _ (x := m) (by simp)).mp hm
        obtain ⟨_, hmi⟩ := hall i; rw [hev] at hmi
        split_ifs at hmi
        · obtain ⟨_, heq⟩ := hmi; cases heq; dsimp only at ha1; omega
      by_cases hfull : l.length = runLen
      · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
        rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_disj]
        refine ⟨hnoKo, Or.inr ?_⟩
        rw [poEndsInHalt_eq, realizeOpt_ex]
        refine ⟨.inl ⟨3 * ts.length, by omega⟩, ?_⟩
        rw [realizeOpt_conj,
          po_isLast_0 (.fin l) _ (x := .inl ⟨3 * ts.length, by omega⟩) (by simp),
          po_fActS_at (.fin l) _ 0 _ (x := .inl ⟨3 * ts.length, by omega⟩) (by simp)]
        refine ⟨⟨l, rfl, ⟨3 * ts.length, by omega⟩, rfl, by dsimp only; omega⟩,
          ⟨3 * ts.length, by omega⟩, ⟨M.haltState, by omega⟩, p0, rfl, ?_, rfl⟩
        obtain ⟨_, hm⟩ := hall ⟨3 * ts.length, by omega⟩
        have hm0 : (3 * ts.length) % 3 = 0 := by omega
        simp only [DataWord.posIdx_fin, ↓reduceDIte, runSys, hm0] at hm
        rw [hm]; congr 2; exact Fin.ext (by
          have hdiv : (⟨3 * ts.length / 3, by omega⟩ : Fin (ts.length + 1)) =
              ⟨ts.length, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [hdiv, hqlast])
      · rw [compatible_fin_iff] at hcomp
        have hnone := hcomp.2
        have hok : (∀ i : Fin l.length, matchAt i.val l[i.val]) ∧ l.length < runLen :=
          ⟨fun i => by simpa only [DataWord.posIdx_fin, DataWord.eventAt_fin] using hall i,
            by omega⟩
        dsimp only [σ] at hnone; rw [dite_eq_left hok] at hnone
        have hmod2 : l.length % 3 = 2 := by
          by_contra hne; rw [dite_eq_right hne] at hnone; cases hnone
        refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
        rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_disj]
        refine ⟨hnoKo, Or.inl ?_⟩
        rw [poEnvBlocked_eq, realizeOpt_ex]
        refine ⟨.inl ⟨l.length - 1, by omega⟩, ?_⟩
        rw [realizeOpt_conj,
          po_isLast_0 (.fin l) _ (x := .inl ⟨l.length - 1, by omega⟩) (by simp),
          po_isTrans_at (.fin l) 0 _ (x := .inl ⟨l.length - 1, by omega⟩) (by simp)]
        refine ⟨⟨l, rfl, ⟨l.length - 1, by omega⟩, rfl, by dsimp only; omega⟩,
          ⟨l.length - 1, by omega⟩, tidx ⟨(l.length - 1) / 3, by omega⟩,
          assign ⟨(l.length - 1) / 3, by omega⟩, rfl, ?_⟩
        obtain ⟨_, hm⟩ := hall ⟨l.length - 1, by omega⟩
        have hm1 : (l.length - 1) % 3 ≠ 2 := by omega
        have hm0 : (l.length - 1) % 3 ≠ 0 := by omega
        simp only [DataWord.posIdx_fin, hm1, ↓reduceDIte, runSys, hm0] at hm
        exact hm
  · push Not at hall
    have hex_k : ∃ n : ℕ, ∃ i : w.Pos, DataWord.posIdx i = n ∧ ¬ matchAt n (w.eventAt i) := by
      obtain ⟨i, hi⟩ := hall; exact ⟨DataWord.posIdx i, i, rfl, hi⟩
    let k := Nat.find hex_k
    obtain ⟨ik, hik_idx, hik_nm⟩ := Nat.find_spec hex_k
    have hprev_m : ∀ i : w.Pos, DataWord.posIdx i < k → matchAt (DataWord.posIdx i) (w.eventAt i) :=
      fun i hi => by by_contra hnm; exact Nat.find_min hex_k hi ⟨i, rfl, hnm⟩
    have hex_pos : ∀ n : ℕ, n < k → ∃ j : w.Pos, DataWord.posIdx j = n := fun n hn => by
      cases w with
      | fin l =>
        dsimp only [DataWord.pos_fin] at ik; rw [DataWord.posIdx_fin] at hik_idx
        exact ⟨⟨n, by omega⟩, DataWord.posIdx_fin l _⟩
      | inf f => exact ⟨n, DataWord.posIdx_inf f _⟩
    have hk_le : k ≤ runLen := by
      by_contra hgt
      obtain ⟨j, hj⟩ := hex_pos runLen (by omega)
      obtain ⟨hlt, _⟩ := hprev_m j (by omega); omega
    have hnoSys_ge : ∀ j : w.Pos, k ≤ DataWord.posIdx j → (w.eventAt j).isRight := fun j hj => by
      cases hev : w.eventAt j with
      | inr _ => rfl
      | inl s =>
        exfalso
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
        have hlen_pref : (w.takePrefix (DataWord.posIdx j)).length = DataWord.posIdx j := by
          cases w with
          | fin l =>
            dsimp only [DataWord.pos_fin] at j
            rw [DataWord.posIdx_fin, DataWord.takePrefix_fin, List.length_take,
              Nat.min_eq_left (Nat.le_of_lt j.isLt)]
          | inf f =>
            dsimp only [DataWord.pos_inf] at j
            simp [DataWord.posIdx_inf, DataWord.takePrefix_inf]
        by_cases hjeq : DataWord.posIdx j = k
        · have hj_eq_ik : j = ik := DataWord.posIdx_injective (hjeq.trans hik_idx.symm)
          subst hj_eq_ik
          have hlen_k : (w.takePrefix (DataWord.posIdx j)).length = k := hlen_pref.trans hjeq
          dsimp only [σ] at hσ
          split_ifs at hσ with hok hm
          · rw [Option.some.injEq] at hσ; subst hσ
            have hlt_k : k < runLen := by rw [← hlen_k]; exact hok.2
            have hm_k : k % 3 ≠ 2 := by rw [← hlen_k]; exact hm
            apply hik_nm
            refine ⟨hlt_k, ?_⟩
            rw [dite_eq_right hm_k, hev]
            congr 1; simp only [runSys, hlen_k]; rfl
        · have hk_lt_j : k < DataWord.posIdx j := by omega
          dsimp only [σ] at hσ
          split_ifs at hσ with hok _
          · have hmk := hok.1 ⟨k, by rw [hlen_pref]; exact hk_lt_j⟩
            have hget_k : (w.takePrefix (DataWord.posIdx j))[k]'(by rw [hlen_pref]; exact hk_lt_j) =
                w.eventAt ik := by
              cases w with
              | fin l =>
                dsimp only [DataWord.pos_fin] at j ik
                rw [DataWord.posIdx_fin] at hik_idx
                rw [DataWord.eventAt_fin]
                simp only [DataWord.posIdx_fin, DataWord.takePrefix_fin, List.getElem_take]
                congr 1; exact hik_idx.symm
              | inf f =>
                dsimp only [DataWord.pos_inf] at j ik
                rw [DataWord.posIdx_inf] at hik_idx
                rw [DataWord.eventAt_inf]
                simp only [DataWord.posIdx_inf, DataWord.takePrefix_inf, List.getElem_map,
                  List.getElem_range]
                exact congrArg f hik_idx.symm
            rw [hget_k] at hmk
            exact hik_nm hmk
    have hik_R := hnoSys_ge ik (le_of_eq hik_idx.symm)
    cases hevk : w.eventAt ik with
    | inl _ => simp [hevk] at hik_R
    | inr e =>
      rcases e with ⟨ae, pe⟩
      have ha01 : ae.val = 0 ∨ ae.val = 1 := by omega
      rcases ha01 with ha0 | ha1
      · by_cases hk0 : k = 0
        · refine ⟨poEnvFirst M, Or.inl rfl, ?_⟩
          rw [poEnvFirst_eq, realizeOpt_ex]; refine ⟨.inl ik, ?_⟩
          rw [realizeOpt_conj, po_isFirst_0 w _ (x := .inl ik) (by simp),
            po_isEnv_at w 0 _ (x := .inl ik) (by simp)]
          exact ⟨⟨ik, rfl, by omega⟩, ⟨ik, rfl, by simp [hevk]⟩⟩
        · have hnot_ok_slot : ¬ (k < runLen ∧ k % 3 = 2) := by
            rintro ⟨hlt, hm2⟩; apply hik_nm
            refine ⟨hlt, ?_⟩; rw [dite_eq_left hm2]
            exact ⟨pe, by rw [hevk]; congr 2; exact Fin.ext ha0⟩
          have hcase : k % 3 = 1 ∨ (k % 3 = 0 ∧ 3 ≤ k) := by omega
          rcases hcase with hm1 | ⟨hm0, hk3⟩
          · obtain ⟨ip, hip⟩ := hex_pos (k - 1) (by omega)
            obtain ⟨hplt, hpm⟩ := hprev_m ip (by omega)
            have hp0 : DataWord.posIdx ip % 3 = 0 := by omega
            have hp2 : DataWord.posIdx ip % 3 ≠ 2 := by omega
            rw [dite_eq_right hp2] at hpm
            simp only [runSys, hp0, ↓reduceDIte] at hpm
            refine ⟨poEnvEarlyOk M, Or.inr (Or.inl rfl), ?_⟩
            rw [poEnvEarlyOk_eq, realizeOpt_ex]; refine ⟨.inl ip, ?_⟩
            rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg]
            refine ⟨?_, ?_, ?_⟩
            · rw [poLastSys_eq, realizeOpt_conj, po_isSys_at w 0 _ (x := .inl ip) (by simp),
                realizeOpt_all]
              refine ⟨⟨ip, rfl, by simp [hpm]⟩, fun m => ?_⟩
              rw [realizeOpt_imp, realizeOpt_neg]; intro hlt hsys
              obtain ⟨ip', j, hip', rfl, hlt'⟩ :=
                (realize_fLt_at_gen w _ (x := .inl ip) (y := m) (by simp) (by simp)).mp hlt
              cases hip'
              obtain ⟨j', hj', hjL⟩ := (po_isSys_at w 1 _ (x := .inl j) (by simp)).mp hsys
              cases hj'
              have hjR := hnoSys_ge j (by omega)
              cases h : w.eventAt j <;> simp [h] at hjL hjR
            · rw [po_isTrans_at w 0 _ (x := .inl ip) (by simp)]
              rintro ⟨ip', kt, pt, hip', htr⟩; cases hip'; rw [hpm] at htr
              simp only [Sum.inl.injEq, Prod.mk.injEq] at htr
              have h1 := congrArg Fin.val htr.1
              have h2 := hqlt ⟨DataWord.posIdx ip / 3, by omega⟩; dsimp only at h1; omega
            · rw [realizeOpt_ex]; refine ⟨.inl ik, ?_⟩
              rw [realizeOpt_conj,
                realize_fLt_at_gen w _ (x := .inl ip) (y := .inl ik) (by simp) (by simp),
                poIsOkE_eq, po_fActE_at w 0 1 _ (x := .inl ik) (by simp)]
              rcases pe with pe | pe
              · exact ⟨⟨ip, ik, rfl, rfl, by omega⟩, ⟨ik, ae, pe, rfl, hevk, ha0⟩⟩
              · exact Fin.elim0 pe
          · obtain ⟨i2, hi2⟩ := hex_pos (k - 2) (by omega)
            obtain ⟨i1, hi1⟩ := hex_pos (k - 1) (by omega)
            obtain ⟨_, hm2⟩ := hprev_m i2 (by omega)
            obtain ⟨_, hm1'⟩ := hprev_m i1 (by omega)
            have h2m2 : DataWord.posIdx i2 % 3 ≠ 2 := by omega
            have h2m0 : DataWord.posIdx i2 % 3 ≠ 0 := by omega
            have h1m2 : DataWord.posIdx i1 % 3 = 2 := by omega
            simp only [h2m2, ↓reduceDIte, runSys, h2m0] at hm2
            simp only [h1m2, ↓reduceDIte] at hm1'
            obtain ⟨p1, hp1⟩ := hm1'
            refine ⟨poEnvDoubleOk M, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
            rw [poEnvDoubleOk_eq, realizeOpt_ex]; refine ⟨.inl i2, ?_⟩
            rw [realizeOpt_conj]
            refine ⟨?_, ?_⟩
            · rw [poLastSys_eq, realizeOpt_conj, po_isSys_at w 0 _ (x := .inl i2) (by simp),
                realizeOpt_all]
              refine ⟨⟨i2, rfl, by simp [hm2]⟩, fun m => ?_⟩
              rw [realizeOpt_imp, realizeOpt_neg]; intro hlt hsys
              obtain ⟨i2', j, hi2', rfl, hlt'⟩ :=
                (realize_fLt_at_gen w _ (x := .inl i2) (y := m) (by simp) (by simp)).mp hlt
              cases hi2'
              obtain ⟨j', hj', hjL⟩ := (po_isSys_at w 1 _ (x := .inl j) (by simp)).mp hsys
              cases hj'
              by_cases hj1 : DataWord.posIdx j = k - 1
              · have : j = i1 := DataWord.posIdx_injective (hj1.trans hi1.symm)
                subst this; simp [hp1] at hjL
              · have hjR := hnoSys_ge j (by omega)
                cases h : w.eventAt j <;> simp [h] at hjL hjR
            · rw [realizeOpt_ex]; refine ⟨.inl i1, ?_⟩
              rw [realizeOpt_conj, realizeOpt_conj,
                realize_fLt_at_gen w _ (x := .inl i2) (y := .inl i1) (by simp) (by simp),
                poIsOkE_eq, po_fActE_at w 0 1 _ (x := .inl i1) (by simp)]
              rcases p1 with p1 | p1
              · refine ⟨⟨i2, i1, rfl, rfl, by omega⟩, ⟨i1, ⟨0, by omega⟩, p1, rfl, hp1, rfl⟩, ?_⟩
                rw [realizeOpt_ex]; refine ⟨.inl ik, ?_⟩
                rw [realizeOpt_conj,
                  realize_fLt_at_gen w _ (x := .inl i1) (y := .inl ik) (by simp) (by simp),
                  poIsOkE_eq, po_fActE_at w 0 0 _ (x := .inl ik) (by simp)]
                rcases pe with pe | pe
                · exact ⟨⟨i1, ik, rfl, rfl, by omega⟩, ⟨ik, ae, pe, rfl, hevk, ha0⟩⟩
                · exact Fin.elim0 pe
              · exact Fin.elim0 p1
      · by_cases hhasAfter : ∃ j : w.Pos, k < DataWord.posIdx j
        · obtain ⟨j, hj⟩ := hhasAfter
          refine ⟨poEnvAfterKo, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
          rw [poEnvAfterKo_eq, realizeOpt_ex]; refine ⟨.inl ik, ?_⟩
          rw [realizeOpt_conj, poIsKoE_eq, po_fActE_at w 1 0 _ (x := .inl ik) (by simp)]
          rcases pe with pe | pe
          · refine ⟨⟨ik, ae, pe, rfl, hevk, ha1⟩, ?_⟩
            rw [realizeOpt_ex]; refine ⟨.inl j, ?_⟩
            rw [realizeOpt_conj,
              realize_fLt_at_gen w _ (x := .inl ik) (y := .inl j) (by simp) (by simp),
              po_isEnv_at w 1 _ (x := .inl j) (by simp)]
            exact ⟨⟨ik, j, rfl, rfl, by omega⟩, ⟨j, rfl, hnoSys_ge j (by omega)⟩⟩
          · exact Fin.elim0 pe
        · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
          rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg, realizeOpt_neg]
          refine ⟨?_, ?_, ?_⟩
          · rw [poHasKoE_eq, realizeOpt_ex]; refine ⟨.inl ik, ?_⟩
            rw [poIsKoE_eq, po_fActE_at w 1 0 _ (x := .inl ik) (by simp)]
            rcases pe with pe | pe
            · exact ⟨ik, ae, pe, rfl, hevk, ha1⟩
            · exact Fin.elim0 pe
          · rw [poSysAfterKo_eq, realizeOpt_ex]; rintro ⟨m1, hm1⟩
            rw [realizeOpt_conj, poIsKoE_eq, po_fActE_at w 1 0 _ (x := m1) (by simp)] at hm1
            obtain ⟨i1, a1, p1, rfl, hev1, ha1'⟩ := hm1.1
            rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2
            rw [realizeOpt_conj,
              realize_fLt_at_gen w _ (x := .inl i1) (y := m2) (by simp) (by simp)] at hm2
            obtain ⟨i1', j, hi1', rfl, hij⟩ := hm2.1; cases hi1'
            have hi1_ge : k ≤ DataWord.posIdx i1 := by
              by_contra hlt
              obtain ⟨_, hm⟩ := hprev_m i1 (by omega)
              rw [hev1] at hm; split_ifs at hm
              · obtain ⟨_, heq⟩ := hm; cases heq; dsimp only at ha1'; omega
            exact hhasAfter ⟨j, by omega⟩
          · have hle_k : ∀ j : w.Pos, DataWord.posIdx j ≤ k := fun j => by
              by_contra hgt; exact hhasAfter ⟨j, by omega⟩
            have hlt_k_of_ne_ko : ∀ j : w.Pos, w.eventAt j ≠ .inr (ae, pe) →
                DataWord.posIdx j < k := fun j hne => by
              have hle := hle_k j
              by_contra hge
              have heq : j = ik := DataWord.posIdx_injective (by omega)
              subst heq; exact hne hevk
            have hlt_k_of_sys : ∀ j : w.Pos, (w.eventAt j).isLeft → DataWord.posIdx j < k :=
              fun j hl => hlt_k_of_ne_ko j (by intro h; rw [h] at hl; simp at hl)
            have hlt_k_of_ok : ∀ j : w.Pos, ∀ (a' : Fin 2) p',
                w.eventAt j = .inr (a', .inl p') → a'.val = 0 → DataWord.posIdx j < k :=
              fun j a' p' hev ha0 => hlt_k_of_ne_ko j (by
                intro h; rw [h] at hev; simp only [Sum.inr.injEq, Prod.mk.injEq] at hev
                have := congrArg Fin.val hev.1; omega)
            have hst_of_lt : ∀ (j : w.Pos) (q : ℕ) (hq : q < M.numStates) (p : Fin nS),
                w.eventAt j = .inl (⟨q, by omega⟩, .inl p) →
                ∃ (hjlt : DataWord.posIdx j < k), DataWord.posIdx j % 3 = 0 ∧
                  qs ⟨DataWord.posIdx j / 3, by omega⟩ = q := by
              intro j q hq p hev
              have hjlt := hlt_k_of_sys j (by simp [hev])
              obtain ⟨hjrun, hjm⟩ := hprev_m j hjlt
              rw [hev] at hjm
              have hne2 : DataWord.posIdx j % 3 ≠ 2 := by
                intro h2; simp only [h2, ↓reduceDIte] at hjm; obtain ⟨_, h⟩ := hjm; cases h
              simp only [hne2, ↓reduceDIte, runSys] at hjm
              have heq0 : DataWord.posIdx j % 3 = 0 := by
                by_contra h0; simp only [h0, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hjm
                have := congrArg Fin.val hjm.1; dsimp only at this; omega
              simp only [heq0, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hjm
              exact ⟨hjlt, heq0, (congrArg Fin.val hjm.1).symm⟩
            have htr_of_lt : ∀ (j : w.Pos) (kt : Fin M.trans.length) (p : Fin nS),
                w.eventAt j = .inl (⟨M.numStates + kt.val, by omega⟩, .inl p) →
                ∃ (hjlt : DataWord.posIdx j < k), ∃ (_ : DataWord.posIdx j % 3 = 1),
                  (tidx ⟨DataWord.posIdx j / 3, by omega⟩).val = kt.val ∧
                  assign ⟨DataWord.posIdx j / 3, by omega⟩ = p := by
              intro j kt p hev
              have hjlt := hlt_k_of_sys j (by simp [hev])
              obtain ⟨hjrun, hjm⟩ := hprev_m j hjlt
              rw [hev] at hjm
              have hne2 : DataWord.posIdx j % 3 ≠ 2 := by
                intro h2; simp only [h2, ↓reduceDIte] at hjm; obtain ⟨_, h⟩ := hjm; cases h
              simp only [hne2, ↓reduceDIte, runSys] at hjm
              have hne0 : DataWord.posIdx j % 3 ≠ 0 := by
                intro h0; simp only [h0, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hjm
                have h1 := congrArg Fin.val hjm.1
                have h2 := hqlt ⟨DataWord.posIdx j / 3, by omega⟩; dsimp only at h1; omega
              simp only [hne0, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hjm
              exact ⟨hjlt, by omega, by have := congrArg Fin.val hjm.1; dsimp only at this; omega,
                hjm.2.symm⟩
            rw [poJustifiedKoE_eq, realizeOpt_disj]
            rintro (hinit | hstep)
            · rw [realizeOpt_conj, realizeOpt_neg] at hinit
              obtain ⟨hnoOk, hinit⟩ := hinit
              have hk2 : k ≤ 2 := by
                by_contra hgt
                obtain ⟨i2, hi2⟩ := hex_pos 2 (by omega)
                obtain ⟨_, hm2⟩ := hprev_m i2 (by omega)
                simp only [hi2, show 2 % 3 = 2 by omega, ↓reduceDIte] at hm2
                obtain ⟨p2, hp2⟩ := hm2
                apply hnoOk; rw [poHasOkE_eq, realizeOpt_ex]; refine ⟨.inl i2, ?_⟩
                rw [poIsOkE_eq, po_fActE_at w 0 0 _ (x := .inl i2) (by simp)]
                rcases p2 with p2 | p2
                · exact ⟨i2, ⟨0, by omega⟩, p2, rfl, hp2, rfl⟩
                · exact Fin.elim0 p2
              simp only [poJustKoEInit_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil,
                or_false] at hinit
              obtain ⟨φ, hφ, hsat⟩ := hinit
              rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                rw [realizeOpt_conj] at hm1
                obtain ⟨i1, q1, hq1, p1, rfl, hev1⟩ :=
                  (po_isState_at w 0 _ (x := m1) (by simp)).mp hm1.1
                rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2
                rw [realizeOpt_conj] at hm2
                obtain ⟨i1', i2, hi1', rfl, hlt⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl i1) (y := m2) (by simp) (by simp)).mp hm2.1
                cases hi1'
                obtain ⟨i2', q2, hq2, p2, hi2', hev2⟩ :=
                  (po_isState_at w 1 _ (x := .inl i2) (by simp)).mp hm2.2
                cases hi2'
                obtain ⟨h1lt, h1m, _⟩ := hst_of_lt i1 q1 hq1 p1 hev1
                obtain ⟨h2lt, h2m, _⟩ := hst_of_lt i2 q2 hq2 p2 hev2; omega
              · rw [realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                rw [realizeOpt_conj] at hm1
                obtain ⟨i1, k1, p1, rfl, hev1⟩ :=
                  (po_isTrans_at w 0 _ (x := m1) (by simp)).mp hm1.1
                rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2
                rw [realizeOpt_conj] at hm2
                obtain ⟨i1', i2, hi1', rfl, hlt⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl i1) (y := m2) (by simp) (by simp)).mp hm2.1
                cases hi1'
                obtain ⟨i2', hi2', h2L⟩ :=
                  (po_isSys_at w 1 _ (x := .inl i2) (by simp)).mp hm2.2; cases hi2'
                obtain ⟨h1lt, h1m, _, _⟩ := htr_of_lt i1 k1 p1 hev1
                have h2lt := hlt_k_of_sys i2 h2L; omega
              · rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_ex] at hsat
                obtain ⟨⟨m1, hm1⟩, hnoSt⟩ := hsat
                obtain ⟨i1, k1, p1, rfl, hev1⟩ :=
                  (po_isTrans_at w 0 _ (x := m1) (by simp)).mp hm1
                obtain ⟨h1lt, h1m, _, _⟩ := htr_of_lt i1 k1 p1 hev1
                obtain ⟨i0, hi0⟩ := hex_pos 0 (by omega)
                obtain ⟨_, hm0⟩ := hprev_m i0 (by omega)
                simp only [hi0, show 0 % 3 ≠ 2 by omega, ↓reduceDIte, runSys,
                  show 0 % 3 = 0 by omega] at hm0
                apply hnoSt; rw [realizeOpt_ex]; refine ⟨.inl i0, ?_⟩
                exact (po_isState_at w 0 _ (x := .inl i0) (by simp)).mpr
                  ⟨i0, qs ⟨0, by omega⟩, hqlt _, p0, rfl, hm0⟩
              · rw [realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                obtain ⟨i1, q1, hq1, p1, rfl, hne, hev1⟩ :=
                  (po_isStateNotInit_at w 0 _ (x := m1) (by simp)).mp hm1
                obtain ⟨h1lt, h1m, hqeq⟩ := hst_of_lt i1 q1 hq1 p1 hev1
                have hdiv0 : (⟨DataWord.posIdx i1 / 3, by omega⟩ : Fin (ts.length + 1)) =
                    ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hdiv0, hq0] at hqeq; exact hne hqeq.symm
              · rw [realizeOpt_bigDisj] at hsat
                obtain ⟨_, hq_mem, hconj⟩ := hsat
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq_mem
                have hq_lt := List.mem_range.mp hq
                rw [realizeOpt_conj, realizeOpt_ex, realizeOpt_ex] at hconj
                obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := hconj
                obtain ⟨i1, a1, p1, rfl, hev1, ha1'⟩ :=
                  (po_fActS_at w q 0 _ (x := m1) (by simp)).mp hm1
                obtain ⟨i2, kt, p2, rfl, hnsrc, hev2⟩ :=
                  (po_isTransNotFrom_at w q 0 _ (x := m2) (by simp)).mp hm2
                obtain ⟨h1lt, h1m, hqeq⟩ :=
                  hst_of_lt i1 q hq_lt p1 (by rw [hev1]; congr 2; exact Fin.ext ha1')
                obtain ⟨h2lt, h2m, hkeq, _⟩ := htr_of_lt i2 kt p2 hev2
                have hdiv0 : (⟨DataWord.posIdx i1 / 3, by omega⟩ : Fin (ts.length + 1)) =
                    ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                have hdiv0' : (⟨DataWord.posIdx i2 / 3, by omega⟩ : Fin ts.length) =
                    ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hdiv0] at hqeq; rw [hdiv0'] at hkeq
                obtain ⟨ht0, hsrc0, _⟩ := htstep ⟨0, by omega⟩
                have : M.trans[kt.val].src = q := by
                  have hkt0 : M.trans[kt.val] = ts[0] := by
                    rw [← ht0]; congr 1; exact hkeq.symm
                  rw [hkt0, hsrc0, hqeq]
                exact hnsrc this
              all_goals
                rw [realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                obtain ⟨i1, kt, p1, rfl, hkop, hev1⟩ :=
                  (po_isOp_at w _ 0 _ (x := m1) (by simp)).mp hm1
                obtain ⟨h1lt, h1m, hkeq, _⟩ := htr_of_lt i1 kt p1 hev1
                have hts0 : ts[0]'(by omega) = M.trans[kt.val] := by
                  have hdiv0 : (⟨DataWord.posIdx i1 / 3, by omega⟩ : Fin ts.length) =
                      ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hdiv0] at hkeq
                  rw [← (htstep ⟨0, by omega⟩).1]; congr 1
                obtain ⟨j, hjlt, _⟩ := hsched.2.2.1 _ ⟨0, by omega⟩ (by rw [hts0]; exact hkop)
                dsimp only at hjlt; omega
            · rw [realizeOpt_ex] at hstep; obtain ⟨mx, hmx⟩ := hstep
              rw [realizeOpt_conj, poLastOkE_eq, realizeOpt_conj] at hmx
              obtain ⟨⟨hx_ok, hx_last⟩, hjs⟩ := hmx
              obtain ⟨ix, ax, px, rfl, hevx, hax0⟩ :=
                (po_fActE_at w 0 0 _ (x := mx) (by simp)).mp hx_ok
              have hix_lt := hlt_k_of_ok ix ax px hevx hax0
              obtain ⟨hix_run, hix_m⟩ := hprev_m ix hix_lt
              have hix_m2 : DataWord.posIdx ix % 3 = 2 := by
                by_contra hne
                simp only [hne, ↓reduceDIte] at hix_m; rw [hevx] at hix_m; cases hix_m
              have hk_le_ix : k ≤ DataWord.posIdx ix + 3 := by
                by_contra hgt
                obtain ⟨j, hj⟩ := hex_pos (DataWord.posIdx ix + 3) (by omega)
                obtain ⟨_, hjm⟩ := hprev_m j (by omega)
                simp only [hj, show (DataWord.posIdx ix + 3) % 3 = 2 by omega, ↓reduceDIte] at hjm
                obtain ⟨pj, hpj⟩ := hjm
                rw [realizeOpt_all] at hx_last
                have hnot := hx_last (.inl j)
                rw [realizeOpt_imp, realizeOpt_neg] at hnot
                apply hnot ((realize_fLt_at_gen w _ (x := .inl ix) (y := .inl j) (by simp)
                  (by simp)).mpr ⟨ix, j, rfl, rfl, by omega⟩)
                rw [poIsOkE_eq, po_fActE_at w 0 1 _ (x := .inl j) (by simp)]
                rcases pj with pj | pj
                · exact ⟨j, ⟨0, by omega⟩, pj, rfl, hpj, rfl⟩
                · exact Fin.elim0 pj
              have hno_dbl : ∀ (op : MinskyOp),
                  (∀ i1 i2 : Fin ts.length,
                    ts[i1.val].op = op → ts[i2.val].op = op → assign i1 = assign i2 → i1 = i2) →
                  ¬ realizeOpt w.interp (poDoubleOpAfter M op)
                      (Function.update (fun _ => none) 0 (some (.inl ix))) := by
                intro op hinj hsat
                rw [poDoubleOpAfter_eq, realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                rw [realizeOpt_conj, realizeOpt_conj] at hm1
                obtain ⟨ix', i1, hix', rfl, _⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp hm1.1
                cases hix'
                obtain ⟨i1', k1, p1, hi1', hop1, hev1⟩ :=
                  (po_isOp_at w op 1 _ (x := .inl i1) (by simp)).mp hm1.2.1
                cases hi1'
                rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
                rw [realizeOpt_conj, realizeOpt_conj] at hm2
                obtain ⟨i2, i1'', rfl, hi1'', hlt21⟩ :=
                  (realize_fLt_at_gen w _ (x := m2) (y := .inl i1) (by simp) (by simp)).mp hm2.1
                cases hi1''
                have hsim := (realize_fSim_at_gen w _ (x := .inl i2) (y := .inl i1)
                  (by simp) (by simp)).mp hm2.2.1
                obtain ⟨i2', k2, p2, hi2', hop2, hev2⟩ :=
                  (po_isOp_at w op 0 _ (x := .inl i2) (by simp)).mp hm2.2.2
                cases hi2'
                simp only [DataWord.domProc_inl, hev1, hev2, Event.proc_inl_inl,
                  Sum.inl.injEq] at hsim
                obtain ⟨h1lt, h1m, hk1, hp1⟩ := htr_of_lt i1 k1 p1 hev1
                obtain ⟨h2lt, h2m, hk2, hp2⟩ := htr_of_lt i2 k2 p2 hev2
                have hts1 : ts[DataWord.posIdx i1 / 3]'(by omega) = M.trans[k1.val] := by
                  rw [← (htstep ⟨DataWord.posIdx i1 / 3, by omega⟩).1]; congr 1
                have hts2 : ts[DataWord.posIdx i2 / 3]'(by omega) = M.trans[k2.val] := by
                  rw [← (htstep ⟨DataWord.posIdx i2 / 3, by omega⟩).1]; congr 1
                have heq_div : DataWord.posIdx i2 / 3 = DataWord.posIdx i1 / 3 :=
                  congrArg Fin.val (hinj ⟨DataWord.posIdx i2 / 3, by omega⟩
                    ⟨DataWord.posIdx i1 / 3, by omega⟩ (by rw [hts2]; exact hop2)
                    (by rw [hts1]; exact hop1) (hp2.trans (hsim.trans hp1.symm)))
                omega
              have hno_dec : ∀ (c : Bool),
                  ¬ realizeOpt w.interp (poDecNoIncAfter M c)
                      (Function.update (fun _ => none) 0 (some (.inl ix))) := by
                intro c hsat
                rw [poDecNoIncAfter_eq, realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg] at hm1
                obtain ⟨ix', i1, hix', rfl, _⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp hm1.1
                cases hix'
                obtain ⟨i1', k1, p1, hi1', hop1, hev1⟩ :=
                  (po_isOp_at w (.dec c) 1 _ (x := .inl i1) (by simp)).mp hm1.2.1
                cases hi1'
                obtain ⟨h1lt, h1m, hk1, hp1⟩ := htr_of_lt i1 k1 p1 hev1
                have hts1 : ts[DataWord.posIdx i1 / 3]'(by omega) = M.trans[k1.val] := by
                  rw [← (htstep ⟨DataWord.posIdx i1 / 3, by omega⟩).1]; congr 1
                obtain ⟨r, hrlt, hrop, hrp⟩ :=
                  hsched.2.2.1 c ⟨DataWord.posIdx i1 / 3, by omega⟩ (by rw [hts1]; exact hop1)
                dsimp only at hrlt
                obtain ⟨j, hj⟩ := hex_pos (3 * r.val + 1) (by omega)
                obtain ⟨_, hjm⟩ := hprev_m j (by omega)
                simp only [hj, show (3 * r.val + 1) % 3 ≠ 2 by omega, ↓reduceDIte,
                  runSys, show (3 * r.val + 1) % 3 ≠ 0 by omega] at hjm
                have hdivr : (⟨(3 * r.val + 1) / 3, by omega⟩ : Fin ts.length) = r :=
                  Fin.ext (by dsimp only; omega)
                have hjm' : w.eventAt j =
                    .inl (⟨M.numStates + (tidx r).val, by omega⟩, .inl (assign r)) := by
                  rw [hjm]; congr 2
                  · exact Fin.ext (by simp [hdivr])
                  · rw [hdivr]
                apply hm1.2.2; rw [realizeOpt_ex]; refine ⟨.inl j, ?_⟩
                rw [realizeOpt_conj, realizeOpt_conj,
                  realize_fLt_at_gen w _ (x := .inl j) (y := .inl i1) (by simp) (by simp),
                  realize_fSim_at_gen w _ (x := .inl j) (y := .inl i1) (by simp) (by simp),
                  po_isOp_at w (.inc c) 0 _ (x := .inl j) (by simp)]
                refine ⟨⟨j, i1, rfl, rfl, by omega⟩, ?_,
                  ⟨j, tidx r, assign r, rfl, by rw [(htstep r).1]; exact hrop, hjm'⟩⟩
                simp only [DataWord.domProc_inl, hjm', hev1, Event.proc_inl_inl,
                  Sum.inl.injEq]; exact hrp.trans hp1
              have hno_zero : ∀ (c : Bool),
                  ¬ realizeOpt w.interp (poBadZeroAfter M c)
                      (Function.update (fun _ => none) 0 (some (.inl ix))) := by
                intro c hsat
                rw [poBadZeroAfter_eq, realizeOpt_conj] at hsat
                rcases hsat with ⟨h1, h2⟩
                rw [realizeOpt_ex] at h1; obtain ⟨m1, hm1⟩ := h1
                rw [realizeOpt_conj] at hm1
                obtain ⟨ix', i1, hix', rfl, _⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp hm1.1
                cases hix'
                obtain ⟨i1', k1, p1, hi1', hop1, hev1⟩ :=
                  (po_isOp_at w (.zero c) 1 _ (x := .inl i1) (by simp)).mp hm1.2
                cases hi1'
                obtain ⟨h1lt, h1m, hk1, _⟩ := htr_of_lt i1 k1 p1 hev1
                have hts1 : ts[DataWord.posIdx i1 / 3]'(by omega) = M.trans[k1.val] := by
                  rw [← (htstep ⟨DataWord.posIdx i1 / 3, by omega⟩).1]; congr 1
                rw [realizeOpt_ex] at h2; obtain ⟨m2, hm2⟩ := h2
                rw [realizeOpt_conj, realizeOpt_neg] at hm2
                obtain ⟨i2, k2, p2, rfl, hop2, hev2⟩ :=
                  (po_isOp_at w (.inc c) 0 _ (x := m2) (by simp)).mp hm2.1
                obtain ⟨h2lt, h2m, hk2, hp2⟩ := htr_of_lt i2 k2 p2 hev2
                have hts2 : ts[DataWord.posIdx i2 / 3]'(by omega) = M.trans[k2.val] := by
                  rw [← (htstep ⟨DataWord.posIdx i2 / 3, by omega⟩).1]; congr 1
                have h2_lt_1 : DataWord.posIdx i2 / 3 < DataWord.posIdx i1 / 3 := by
                  have hle : DataWord.posIdx i2 / 3 ≤ DataWord.posIdx i1 / 3 := by omega
                  have hne : DataWord.posIdx i2 / 3 ≠ DataWord.posIdx i1 / 3 := fun heq => by
                    have h1' : ts[DataWord.posIdx i1 / 3]'(by omega) =
                        ts[DataWord.posIdx i2 / 3]'(by omega) := by congr 1; exact heq.symm
                    rw [hts1, hts2] at h1'
                    have := congrArg MinskyTrans.op h1'; rw [hop1, hop2] at this; cases this
                  omega
                obtain ⟨r, hrlt, hrop, hrp⟩ :=
                  hsched.2.2.2 c ⟨DataWord.posIdx i1 / 3, by omega⟩ (by rw [hts1]; exact hop1)
                    ⟨DataWord.posIdx i2 / 3, by omega⟩ h2_lt_1 (by rw [hts2]; exact hop2)
                dsimp only at hrlt
                obtain ⟨j, hj⟩ := hex_pos (3 * r.val + 1) (by omega)
                obtain ⟨_, hjm⟩ := hprev_m j (by omega)
                simp only [hj, show (3 * r.val + 1) % 3 ≠ 2 by omega, ↓reduceDIte,
                  runSys, show (3 * r.val + 1) % 3 ≠ 0 by omega] at hjm
                have hdivr : (⟨(3 * r.val + 1) / 3, by omega⟩ : Fin ts.length) = r :=
                  Fin.ext (by dsimp only; omega)
                have hjm' : w.eventAt j =
                    .inl (⟨M.numStates + (tidx r).val, by omega⟩, .inl (assign r)) := by
                  rw [hjm]; congr 2
                  · exact Fin.ext (by simp [hdivr])
                  · rw [hdivr]
                apply hm2.2; rw [realizeOpt_ex]; refine ⟨.inl j, ?_⟩
                rw [realizeOpt_conj,
                  realize_fSim_at_gen w _ (x := .inl i2) (y := .inl j) (by simp) (by simp),
                  po_isOp_at w (.dec c) 1 _ (x := .inl j) (by simp)]
                refine ⟨?_, ⟨j, tidx r, assign r, rfl, by rw [(htstep r).1]; exact hrop, hjm'⟩⟩
                simp only [DataWord.domProc_inl, hjm', hev2, Event.proc_inl_inl,
                  Sum.inl.injEq]; exact hp2.symm.trans hrp.symm
              simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil,
                or_false] at hjs
              obtain ⟨φ, hφ, hsat⟩ := hjs
              rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl
              · rw [realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                rw [realizeOpt_conj, realizeOpt_conj] at hm1
                obtain ⟨ix', i1, hix', rfl, hlt1⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp
                         hm1.1
                cases hix'
                obtain ⟨i1', q1, hq1, p1, hi1', hev1⟩ :=
                  (po_isState_at w 1 _ (x := .inl i1) (by simp)).mp hm1.2.1
                cases hi1'
                rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
                rw [realizeOpt_conj] at hm2
                obtain ⟨i1'', i2, hi1'', rfl, hlt2⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl i1) (y := m2) (by simp) (by simp)).mp hm2.1
                cases hi1''
                obtain ⟨i2', q2, hq2, p2, hi2', hev2⟩ :=
                  (po_isState_at w 0 _ (x := .inl i2) (by simp)).mp hm2.2
                cases hi2'
                obtain ⟨h1lt, h1m, _⟩ := hst_of_lt i1 q1 hq1 p1 hev1
                obtain ⟨h2lt, h2m, _⟩ := hst_of_lt i2 q2 hq2 p2 hev2; omega
              · rw [realizeOpt_ex] at hsat; obtain ⟨m1, hm1⟩ := hsat
                rw [realizeOpt_conj, realizeOpt_conj] at hm1
                obtain ⟨ix', i1, hix', rfl, hlt1⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp
                         hm1.1
                cases hix'
                obtain ⟨i1', k1, p1, hi1', hev1⟩ :=
                  (po_isTrans_at w 1 _ (x := .inl i1) (by simp)).mp hm1.2.1
                cases hi1'
                rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
                rw [realizeOpt_conj] at hm2
                obtain ⟨i1'', i2, hi1'', rfl, hlt2⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl i1) (y := m2) (by simp) (by simp)).mp hm2.1
                cases hi1''
                obtain ⟨i2', hi2', h2L⟩ :=
                  (po_isSys_at w 0 _ (x := .inl i2) (by simp)).mp hm2.2; cases hi2'
                obtain ⟨h1lt, h1m, _, _⟩ := htr_of_lt i1 k1 p1 hev1
                have h2lt := hlt_k_of_sys i2 h2L; omega
              · rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_ex] at hsat
                obtain ⟨⟨m1, hm1⟩, hnoSt⟩ := hsat
                rw [realizeOpt_conj] at hm1
                obtain ⟨ix', i1, hix', rfl, hlt1⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp
                         hm1.1
                cases hix'
                obtain ⟨i1', k1, p1, hi1', hev1⟩ :=
                  (po_isTrans_at w 1 _ (x := .inl i1) (by simp)).mp hm1.2
                cases hi1'
                obtain ⟨h1lt, h1m, _, _⟩ := htr_of_lt i1 k1 p1 hev1
                obtain ⟨j, hj⟩ := hex_pos (DataWord.posIdx ix + 1) (by omega)
                obtain ⟨_, hjm⟩ := hprev_m j (by omega)
                simp only [hj, ↓reduceDIte, runSys,
                  show (DataWord.posIdx ix + 1) % 3 = 0 by omega] at hjm
                apply hnoSt; rw [realizeOpt_ex]; refine ⟨.inl j, ?_⟩
                rw [realizeOpt_conj,
                  realize_fLt_at_gen w _ (x := .inl ix) (y := .inl j) (by simp) (by simp),
                  po_isState_at w 1 _ (x := .inl j) (by simp)]
                exact ⟨⟨ix, j, rfl, rfl, by omega⟩, ⟨j, qs ⟨(DataWord.posIdx ix + 1) / 3, by omega⟩,
                  hqlt _, p0, rfl, hjm⟩⟩
              · rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_bigDisj] at hsat
                obtain ⟨hnoTr, _, hq_mem, hconj⟩ := hsat
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq_mem
                have hq_lt := List.mem_range.mp hq
                rw [realizeOpt_conj, realizeOpt_ex, realizeOpt_ex] at hconj
                obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := hconj
                rw [realizeOpt_conj] at hm1
                obtain ⟨ix', i1, hix', rfl, hlt1⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp
                         hm1.1
                cases hix'
                obtain ⟨i1', a1, p1, hi1', hev1, ha1'⟩ :=
                  (po_fActS_at w q 1 _ (x := .inl i1) (by simp)).mp hm1.2
                cases hi1'
                obtain ⟨h1lt, h1m, hqeq⟩ :=
                  hst_of_lt i1 q hq_lt p1 (by rw [hev1]; congr 2; exact Fin.ext ha1')
                rw [realizeOpt_conj] at hm2
                obtain ⟨hlast_m2, hnotTo⟩ := hm2
                obtain ⟨i2, kt, p2, rfl, hndst, hev2⟩ :=
                  (po_isTransNotTo_at w q 0 _ (x := m2) (by simp)).mp hnotTo
                obtain ⟨h2lt, h2m, hkeq, _⟩ := htr_of_lt i2 kt p2 hev2
                have hi2_le : DataWord.posIdx i2 < DataWord.posIdx ix := by
                  by_contra hge
                  have hlt_x : DataWord.posIdx ix < DataWord.posIdx i2 := by omega
                  apply hnoTr; rw [realizeOpt_ex]; refine ⟨.inl i2, ?_⟩
                  rw [realizeOpt_conj,
                    realize_fLt_at_gen w _ (x := .inl ix) (y := .inl i2) (by simp) (by simp),
                    po_isTrans_at w 1 _ (x := .inl i2) (by simp)]
                  exact ⟨⟨ix, i2, rfl, rfl, hlt_x⟩, ⟨i2, kt, p2, rfl, hev2⟩⟩
                have hi2_ge : DataWord.posIdx ix - 1 ≤ DataWord.posIdx i2 := by
                  by_contra hlt_p
                  obtain ⟨j, hj⟩ := hex_pos (DataWord.posIdx ix - 1) (by omega)
                  obtain ⟨_, hjm⟩ := hprev_m j (by omega)
                  simp only [hj, show (DataWord.posIdx ix - 1) % 3 ≠ 2 by omega, ↓reduceDIte,
                    runSys, show (DataWord.posIdx ix - 1) % 3 ≠ 0 by omega] at hjm
                  rw [poLastTrans_eq, realizeOpt_conj, realizeOpt_all] at hlast_m2
                  have hnot := hlast_m2.2 (.inl j)
                  rw [realizeOpt_imp, realizeOpt_neg] at hnot
                  apply hnot ((realize_fLt_at_gen w _ (x := .inl i2) (y := .inl j) (by simp)
                    (by simp)).mpr ⟨i2, j, rfl, rfl, by omega⟩)
                  exact (po_isTrans_at w 1 _ (x := .inl j) (by simp)).mpr
                    ⟨j, tidx ⟨(DataWord.posIdx ix - 1) / 3, by omega⟩,
                      assign ⟨(DataWord.posIdx ix - 1) / 3, by omega⟩, rfl, hjm⟩
                have hdiv_succ : DataWord.posIdx i1 / 3 = DataWord.posIdx i2 / 3 + 1 := by omega
                obtain ⟨ht_eq, _, hdst_eq⟩ := htstep ⟨DataWord.posIdx i2 / 3, by omega⟩
                have hq_match : M.trans[kt.val].dst = q := by
                  have hkt : M.trans[kt.val] = ts[DataWord.posIdx i2 / 3] := by
                    rw [← ht_eq]; congr 1; exact hkeq.symm
                  rw [hkt, hdst_eq]
                  have hfin : (⟨DataWord.posIdx i2 / 3 + 1, by omega⟩ : Fin (ts.length + 1)) =
                      ⟨DataWord.posIdx i1 / 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hfin, hqeq]
                exact hndst hq_match
              · rw [realizeOpt_bigDisj] at hsat
                obtain ⟨_, hq_mem, hconj⟩ := hsat
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq_mem
                have hq_lt := List.mem_range.mp hq
                rw [realizeOpt_conj, realizeOpt_ex, realizeOpt_ex] at hconj
                obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := hconj
                rw [realizeOpt_conj] at hm1 hm2
                obtain ⟨ix', i1, hix', rfl, hlt1⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m1) (by simp) (by simp)).mp
                         hm1.1
                cases hix'
                obtain ⟨i1', a1, p1, hi1', hev1, ha1'⟩ :=
                  (po_fActS_at w q 1 _ (x := .inl i1) (by simp)).mp hm1.2
                cases hi1'
                obtain ⟨ix'', i2, hix'', rfl, hlt2⟩ :=
                  (realize_fLt_at_gen w _ (x := .inl ix) (y := m2) (by simp) (by simp)).mp hm2.1
                cases hix''
                obtain ⟨i2', kt, p2, hi2', hnsrc, hev2⟩ :=
                  (po_isTransNotFrom_at w q 1 _ (x := .inl i2) (by simp)).mp hm2.2; cases hi2'
                obtain ⟨h1lt, h1m, hqeq⟩ :=
                  hst_of_lt i1 q hq_lt p1 (by rw [hev1]; congr 2; exact Fin.ext ha1')
                obtain ⟨h2lt, h2m, hkeq, _⟩ := htr_of_lt i2 kt p2 hev2
                have hdiv_eq : DataWord.posIdx i1 / 3 = DataWord.posIdx i2 / 3 := by omega
                obtain ⟨ht_eq, hsrc_eq, _⟩ := htstep ⟨DataWord.posIdx i2 / 3, by omega⟩
                have hq_match : M.trans[kt.val].src = q := by
                  have hkt : M.trans[kt.val] = ts[DataWord.posIdx i2 / 3] := by
                    rw [← ht_eq]; congr 1; exact hkeq.symm
                  rw [hkt, hsrc_eq]
                  have hfin : (⟨DataWord.posIdx i2 / 3, by omega⟩ : Fin (ts.length + 1)) =
                      ⟨DataWord.posIdx i1 / 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hfin, hqeq]
                exact hnsrc hq_match
              · exact hno_dbl (.inc false) (hsched.1 false) hsat
              · exact hno_dbl (.inc true) (hsched.1 true) hsat
              · exact hno_dbl (.dec false) (hsched.2.1 false) hsat
              · exact hno_dbl (.dec true) (hsched.2.1 true) hsat
              · exact hno_dec false hsat
              · exact hno_dec true hsat
              · exact hno_zero false hsat
              · exact hno_zero true hsat

end Papers.arxiv_2307_04499
