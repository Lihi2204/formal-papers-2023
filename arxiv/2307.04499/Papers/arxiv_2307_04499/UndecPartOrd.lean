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
import Papers.arxiv_2307_04499.UndecPartOrdDef
import Papers.arxiv_2307_04499.UndecPartOrdFwd

/-!
# Undecidability of `PartSynth(FO^2[~, <])` (Theorem 3)

This module proves Theorem 3 (`th:twoeqord`, `main.tex:668-833`) of `arXiv:2307.04499`:
the partitioned synthesis problem `PartSynth(FO^2[~, <])` is undecidable.

## Main results

* `Papers.arxiv_2307_04499.theorem_partSynth_FOtwoeqord_undecidable`:
  `PartSynth(FO^2[~, <])` is undecidable (Theorem 3).
-/

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Reverse direction: `HasPartWin → M.Halts` -/

private structure RoundData (M : MinskyMachine) (nS nE : ℕ)
    (σ : Strategy (M.numStates + M.trans.length) 2 nS nE 0) (r : ℕ) where
  hist : List (Event (M.numStates + M.trans.length) 2 nS nE 0)
  qs : Fin (r + 1) → ℕ
  tidx : Fin r → Fin M.trans.length
  assign : Fin r → Fin nS
  hlen : hist.length = 3 * r
  hpc : PrefixCompatible σ hist
  hq0 : qs ⟨0, by omega⟩ = M.initState
  hqlt : ∀ i : Fin (r + 1), qs i < M.numStates
  hsrc : ∀ i : Fin r, M.trans[(tidx i).val].src = qs ⟨i.val, by omega⟩
  hdst : ∀ i : Fin r, M.trans[(tidx i).val].dst = qs ⟨i.val + 1, by omega⟩
  hsched : ValidProcessSchedule ((List.finRange r).map fun i => M.trans[(tidx i).val])
    (fun i => assign ⟨i.val, by simpa using i.isLt⟩)
  hevs : ∀ i : Fin r,
    (∃ p0, hist[3 * i.val]'(by omega) =
      .inl (⟨qs ⟨i.val, by omega⟩, by have := hqlt ⟨i.val, by omega⟩; omega⟩, .inl p0)) ∧
    hist[3 * i.val + 1]'(by omega) =
      .inl (⟨M.numStates + (tidx i).val, by omega⟩, .inl (assign i)) ∧
    ∃ pE, hist[3 * i.val + 2]'(by omega) = .inr (⟨0, by omega⟩, .inl pE)

private lemma partOrd_ko_refute {M : MinskyMachine} {nS nE : ℕ}
    {σ : Strategy (M.numStates + M.trans.length) 2 nS nE 0}
    (hσ : ∀ w, Compatible σ w → Fair σ w → w.Models (phiPartOrd M))
    (pE : Fin nE) {r : ℕ} (rd : RoundData M nS nE σ r)
    (extra : List (Event (M.numStates + M.trans.length) 2 nS nE 0))
    (hex_pos : 0 < extra.length) (hex_L : ∀ e ∈ extra, e.isLeft)
    (hpc_ex : PrefixCompatible σ (rd.hist ++ extra))
    (hjust : (DataWord.fin (rd.hist ++ extra ++ [.inr (⟨1, by omega⟩, .inl pE)])).Models
      (poJustifiedKoE M)) : False := by
  let koEv : EnvEvent 2 nE 0 := (⟨1, by omega⟩, .inl pE)
  let h_ko := rd.hist ++ extra ++ [.inr koEv]
  have hpc_ko : PrefixCompatible σ h_ko := prefixCompatible_append_inr hpc_ex koEv
  obtain ⟨w1, hcomp1, hfair1, htake1, hallL1, hlen1⟩ := extendPureSys σ h_ko hpc_ko
  have hsat1 := hσ w1 hcomp1 hfair1
  rw [DataWord.models_iff, phiPartOrd_eq, realizeOpt_conj] at hsat1
  have hko_idx : (rd.hist ++ extra).length < h_ko.length := by simp [h_ko]
  set mko := (rd.hist ++ extra).length
  have hmko : mko = 3 * r + extra.length := by simp [mko, rd.hlen]
  have hlen_hko : h_ko.length = mko + 1 := by simp [h_ko, mko]; omega
  have hget_prefix : ∀ (j : w1.Pos) (hj : DataWord.posIdx j < h_ko.length),
      w1.eventAt j = h_ko[DataWord.posIdx j] := by
    intro j hj
    cases w1 with
    | fin l1 =>
      dsimp only [DataWord.pos_fin] at j
      have hpos : DataWord.posIdx (w := .fin l1) j = j.val := DataWord.posIdx_fin l1 j
      have hj' : j.val < h_ko.length := hpos ▸ hj
      rw [DataWord.takePrefix_fin] at htake1
      have h1 : (l1.take h_ko.length)[j.val]'(by rw [htake1]; exact hj') = h_ko[j.val] := by
        congr 1
      rw [List.getElem_take] at h1
      rw [DataWord.eventAt_fin]; convert h1 using 2
    | inf f1 =>
      dsimp only [DataWord.pos_inf] at j
      have hpos : DataWord.posIdx (w := .inf f1) j = j := DataWord.posIdx_inf f1 j
      have hj' : j < h_ko.length := hpos ▸ hj
      rw [DataWord.takePrefix_inf] at htake1
      have h1 : ((List.range h_ko.length).map f1)[j]'(by
          simp only [List.length_map, List.length_range]; exact hj') = h_ko[j] := by
        congr 1
      simp only [List.getElem_map, List.getElem_range] at h1
      rw [DataWord.eventAt_inf]; convert h1 using 2
  have hko_pos : ∃ ik : w1.Pos, DataWord.posIdx ik = mko ∧ w1.eventAt ik = .inr koEv := by
    cases w1 with
    | fin l1 =>
      have hge := hlen1 l1 rfl
      refine ⟨⟨mko, by omega⟩, DataWord.posIdx_fin l1 _, ?_⟩
      rw [hget_prefix ⟨mko, by omega⟩ (by rw [DataWord.posIdx_fin]; dsimp only; omega)]
      simp [DataWord.posIdx_fin, h_ko, mko]
    | inf f1 =>
      refine ⟨mko, DataWord.posIdx_inf f1 _, ?_⟩
      rw [hget_prefix mko (by rw [DataWord.posIdx_inf]; omega)]
      simp [DataWord.posIdx_inf, h_ko, mko]
  obtain ⟨ik, hik_idx, hik_ev⟩ := hko_pos
  have hhasKo1 : realizeOpt w1.interp poHasKoE (fun _ => none) := by
    rw [poHasKoE_eq, realizeOpt_ex]
    exact ⟨.inl ik, (po_fActE_at w1 1 0 _ (x := .inl ik) (by simp)).mpr
      ⟨ik, ⟨1, by omega⟩, pE, rfl, hik_ev, rfl⟩⟩
  have hok_lt_mko : ∀ (j : w1.Pos) (a' : Fin 2) p',
      w1.eventAt j = .inr (a', .inl p') → a'.val = 0 → DataWord.posIdx j < 3 * r := by
    intro j a' p' hev ha0
    by_contra hge
    by_cases hjlt : DataWord.posIdx j < mko
    · rw [hget_prefix j (by omega)] at hev
      have h1 : h_ko[DataWord.posIdx j]'(by omega) =
          extra[DataWord.posIdx j - 3 * r]'(by omega) := by
        dsimp only [h_ko]
        rw [List.getElem_append_left (by simp [rd.hlen]; omega),
          List.getElem_append_right (by rw [rd.hlen]; omega)]
        simp [rd.hlen]
      rw [h1] at hev
      have hL := hex_L (extra[DataWord.posIdx j - 3 * r]'(by omega)) (List.getElem_mem _)
      rw [hev] at hL; simp at hL
    · by_cases hjeq : DataWord.posIdx j = mko
      · have : j = ik := DataWord.posIdx_injective (hjeq.trans hik_idx.symm)
        subst this; rw [hik_ev] at hev
        simp only [koEv, Sum.inr.injEq, Prod.mk.injEq] at hev
        have := congrArg Fin.val hev.1; dsimp only at this; omega
      · have hl := hallL1 j (by omega); rw [hev] at hl; simp at hl
  have hex_last_ex : ∃ je : w1.Pos, DataWord.posIdx je = mko - 1 := by
    cases w1 with
    | fin l1 => have := hlen1 l1 rfl; exact ⟨⟨mko - 1, by omega⟩, DataWord.posIdx_fin l1 _⟩
    | inf f1 => exact ⟨mko - 1, DataWord.posIdx_inf f1 _⟩
  obtain ⟨je, hje⟩ := hex_last_ex
  have hjeL : (w1.eventAt je).isLeft := by
    rw [hget_prefix je (by omega)]
    have hget : h_ko[DataWord.posIdx je]'(by omega) =
        extra[extra.length - 1]'(by omega) := by
      dsimp only [h_ko]
      rw [List.getElem_append_left (by simp [rd.hlen]; omega),
        List.getElem_append_right (by rw [rd.hlen]; omega)]
      congr 1; rw [rd.hlen]; omega
    rw [hget]; exact hex_L _ (List.getElem_mem _)
  simp only [realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false] at hsat1
  obtain ⟨φ, hφ, hsat⟩ := hsat1.2
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [poEnvFirst_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, po_isFirst_0 w1 _ (x := m0) (by simp),
      po_isEnv_at w1 0 _ (x := m0) (by simp)] at hm0
    obtain ⟨⟨i0, rfl, hi0⟩, ⟨i0', hi0', hi0R⟩⟩ := hm0; cases hi0'
    rw [hget_prefix i0 (by omega)] at hi0R
    rcases r with _ | r'
    · have h0 : h_ko[0]'(by omega) = extra[0] := by
        have hnil : rd.hist = [] := List.eq_nil_of_length_eq_zero rd.hlen
        simp [h_ko, hnil, List.getElem_append_left hex_pos]
      simp only [hi0, h0] at hi0R
      have hL := hex_L (extra[0]'hex_pos) (List.getElem_mem _)
      cases h : extra[0] <;> simp [h] at hL hi0R
    · obtain ⟨p0, hp0⟩ := (rd.hevs ⟨0, by omega⟩).1
      have h0 : h_ko[0]'(by omega) = rd.hist[0]'(by rw [rd.hlen]; omega) := by
        dsimp only [h_ko]
        rw [List.getElem_append_left (by simp [rd.hlen]),
          List.getElem_append_left (by rw [rd.hlen]; omega)]
      simp only [mul_zero] at hp0
      simp only [hi0, h0] at hi0R; rw [hp0] at hi0R; simp at hi0R
  · rw [poEnvEarlyOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all] at hm0
    obtain ⟨i0, rfl, _⟩ := (po_isSys_at w1 0 _ (x := m0) (by simp)).mp hm0.1.1
    rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2.2
    rw [realizeOpt_conj] at hm1
    obtain ⟨i0', i1, hi0', rfl, hlt⟩ :=
      (realize_fLt_at_gen w1 _ (x := .inl i0) (y := m1) (by simp) (by simp)).mp hm1.1
    cases hi0'
    obtain ⟨i1', a1, p1, hi1', hev1, ha0⟩ :=
      (po_fActE_at w1 0 1 _ (x := .inl i1) (by simp)).mp hm1.2
    cases hi1'
    have h1lt := hok_lt_mko i1 a1 p1 hev1 ha0
    have hnot := hm0.1.2 (.inl je)
    rw [realizeOpt_imp, realizeOpt_neg] at hnot
    exact hnot ((realize_fLt_at_gen w1 _ (x := .inl i0) (y := .inl je) (by simp)
      (by simp)).mpr ⟨i0, je, rfl, rfl, by omega⟩)
      ((po_isSys_at w1 1 _ (x := .inl je) (by simp)).mpr ⟨je, rfl, hjeL⟩)
  · rw [poEnvDoubleOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all] at hm0
    obtain ⟨i0, rfl, _⟩ := (po_isSys_at w1 0 _ (x := m0) (by simp)).mp hm0.1.1
    rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2
    rw [realizeOpt_conj, realizeOpt_conj] at hm1
    obtain ⟨i0', i1, hi0', rfl, hlt⟩ :=
      (realize_fLt_at_gen w1 _ (x := .inl i0) (y := m1) (by simp) (by simp)).mp hm1.1
    cases hi0'
    obtain ⟨i1', a1, p1, hi1', hev1, ha0⟩ :=
      (po_fActE_at w1 0 1 _ (x := .inl i1) (by simp)).mp hm1.2.1
    cases hi1'
    have h1lt := hok_lt_mko i1 a1 p1 hev1 ha0
    have hnot := hm0.1.2 (.inl je)
    rw [realizeOpt_imp, realizeOpt_neg] at hnot
    exact hnot ((realize_fLt_at_gen w1 _ (x := .inl i0) (y := .inl je) (by simp)
      (by simp)).mpr ⟨i0, je, rfl, rfl, by omega⟩)
      ((po_isSys_at w1 1 _ (x := .inl je) (by simp)).mpr ⟨je, rfl, hjeL⟩)
  · rw [poEnvAfterKo_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, poIsKoE_eq, po_fActE_at w1 1 0 _ (x := m0) (by simp)] at hm0
    obtain ⟨i0, a0, p0, rfl, hev0, ha1⟩ := hm0.1
    rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2
    rw [realizeOpt_conj] at hm1
    obtain ⟨i0', i1, hi0', rfl, hlt⟩ :=
      (realize_fLt_at_gen w1 _ (x := .inl i0) (y := m1) (by simp) (by simp)).mp hm1.1
    cases hi0'
    obtain ⟨i1', hi1', h1R⟩ :=
      (po_isEnv_at w1 1 _ (x := .inl i1) (by simp)).mp hm1.2; cases hi1'
    have hi0_ge : mko ≤ DataWord.posIdx i0 := by
      by_contra hlt_m
      rw [hget_prefix i0 (by omega)] at hev0
      by_cases hlt_r : DataWord.posIdx i0 < 3 * r
      · have hget : h_ko[DataWord.posIdx i0]'(by omega) =
            rd.hist[DataWord.posIdx i0]'(by rw [rd.hlen]; exact hlt_r) := by
          dsimp only [h_ko]
          rw [List.getElem_append_left (by simp [rd.hlen]; omega),
            List.getElem_append_left (by rw [rd.hlen]; exact hlt_r)]
        rw [hget] at hev0
        obtain ⟨h1, h2, h3⟩ := rd.hevs ⟨DataWord.posIdx i0 / 3, by omega⟩
        have hmod : DataWord.posIdx i0 % 3 = 0 ∨ DataWord.posIdx i0 % 3 = 1 ∨
            DataWord.posIdx i0 % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · obtain ⟨_, hp⟩ := h1
          have hidx : 3 * (DataWord.posIdx i0 / 3) = DataWord.posIdx i0 := by omega
          simp only [hidx] at hp; rw [hp] at hev0; cases hev0
        · have hidx : 3 * (DataWord.posIdx i0 / 3) + 1 = DataWord.posIdx i0 := by omega
          simp only [hidx] at h2; rw [h2] at hev0; cases hev0
        · obtain ⟨_, hp⟩ := h3
          have hidx : 3 * (DataWord.posIdx i0 / 3) + 2 = DataWord.posIdx i0 := by omega
          simp only [hidx] at hp; rw [hp] at hev0
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hev0
          have := congrArg Fin.val hev0.1; dsimp only at this; omega
      · have hget : h_ko[DataWord.posIdx i0]'(by omega) =
            extra[DataWord.posIdx i0 - 3 * r]'(by omega) := by
          dsimp only [h_ko]
          rw [List.getElem_append_left (by simp [rd.hlen]; omega),
            List.getElem_append_right (by rw [rd.hlen]; omega)]
          simp [rd.hlen]
        rw [hget] at hev0
        have hL := hex_L (extra[DataWord.posIdx i0 - 3 * r]'(by omega)) (List.getElem_mem _)
        rw [hev0] at hL; simp at hL
    have h1L := hallL1 i1 (by omega)
    cases h : w1.eventAt i1 <;> simp [h] at h1L h1R
  · rw [realizeOpt_conj, realizeOpt_neg] at hsat; exact hsat.1 hhasKo1
  · rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg, realizeOpt_neg] at hsat
    obtain ⟨_, hnoSys1, hnoJust1⟩ := hsat
    have hnoAfter : ¬ ∃ j : w1.Pos, mko < DataWord.posIdx j := by
      rintro ⟨j, hj⟩; apply hnoSys1
      rw [poSysAfterKo_eq, realizeOpt_ex]; refine ⟨.inl ik, ?_⟩
      rw [realizeOpt_conj, poIsKoE_eq, po_fActE_at w1 1 0 _ (x := .inl ik) (by simp)]
      refine ⟨⟨ik, ⟨1, by omega⟩, pE, rfl, hik_ev, rfl⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl j, ?_⟩
      rw [realizeOpt_conj,
        realize_fLt_at_gen w1 _ (x := .inl ik) (y := .inl j) (by simp) (by simp),
        po_isSys_at w1 1 _ (x := .inl j) (by simp)]
      exact ⟨⟨ik, j, rfl, rfl, by omega⟩, ⟨j, rfl, hallL1 j (by omega)⟩⟩
    cases w1 with
    | inf f1 =>
      let j : ℕ := mko + 1
      exact hnoAfter ⟨j, by rw [DataWord.posIdx_inf]; omega⟩
    | fin l1 =>
      have hge := hlen1 l1 rfl
      have hl1_len : l1.length = h_ko.length := by
        by_contra hne
        exact hnoAfter ⟨⟨mko + 1, by omega⟩, by simp [DataWord.posIdx_fin]⟩
      rw [DataWord.takePrefix_fin, ← hl1_len, List.take_length] at htake1
      subst htake1; exact hnoJust1 ((DataWord.models_iff _ _).mp hjust)

private lemma partOrd_lastOk_in {M : MinskyMachine} {nS nE : ℕ}
    {σ : Strategy (M.numStates + M.trans.length) 2 nS nE 0}
    (pE : Fin nE) {r : ℕ} (rd : RoundData M nS nE σ r) (hrpos : 0 < r)
    (extra : List (Event (M.numStates + M.trans.length) 2 nS nE 0))
    (hexL : ∀ e ∈ extra, e.isLeft) :
    realizeOpt (DataWord.fin (rd.hist ++ extra ++ [.inr (⟨1, by omega⟩, .inl pE)])).interp
      (poLastOkE 0)
      (Function.update (fun _ => none) 0
        (some (.inl ⟨3 * (r - 1) + 2, by simp [rd.hlen]; omega⟩))) := by
  let koEv : EnvEvent 2 nE 0 := (⟨1, by omega⟩, .inl pE)
  let L' := rd.hist ++ extra ++ [.inr koEv]
  obtain ⟨pE', hpE'⟩ := (rd.hevs ⟨r - 1, by omega⟩).2.2
  rw [poLastOkE_eq, realizeOpt_conj, poIsOkE_eq,
    po_fActE_at (.fin L') 0 0 _ (x := .inl ⟨3 * (r - 1) + 2, by simp [L', rd.hlen]; omega⟩)
      (by simp),
    realizeOpt_all]
  refine ⟨⟨⟨3 * (r - 1) + 2, by simp [L', rd.hlen]; omega⟩, ⟨0, by omega⟩, pE', rfl, ?_, rfl⟩,
    fun m => ?_⟩
  · rw [DataWord.eventAt_fin]; dsimp only [L']
    rw [List.getElem_append_left (by simp [rd.hlen]; omega),
      List.getElem_append_left (by rw [rd.hlen]; omega)]; exact hpE'
  · rw [realizeOpt_imp, realizeOpt_neg]; intro hlt hok
    obtain ⟨i0', j, hi0', rfl, hij⟩ :=
      (realize_fLt_at_gen (.fin L') _
        (x := .inl ⟨3 * (r - 1) + 2, by simp [L', rd.hlen]; omega⟩) (y := m)
        (by simp) (by simp)).mp hlt
    cases hi0'
    obtain ⟨j', aj, pj, hj', hj_ev, haj0⟩ :=
      (po_fActE_at (.fin L') 0 1 _ (x := .inl j) (by simp)).mp hok
    cases hj'
    dsimp only [DataWord.pos_fin] at j
    simp only [DataWord.posIdx_fin] at hij
    rw [DataWord.eventAt_fin] at hj_ev
    by_cases hjlt : j.val < (rd.hist ++ extra).length
    · have hget : L'[j.val] = extra[j.val - 3 * r]'(by simp [rd.hlen] at hjlt ⊢; omega) := by
        dsimp only [L']; rw [List.getElem_append_left hjlt,
          List.getElem_append_right (by rw [rd.hlen]; omega)]; simp [rd.hlen]
      have hL := hexL (extra[j.val - 3 * r]'(by simp [rd.hlen] at hjlt ⊢; omega))
        (List.getElem_mem _)
      rw [hget] at hj_ev; rw [hj_ev] at hL; simp at hL
    · have hjeq : j.val = (rd.hist ++ extra).length := by
        have := j.isLt; have : L'.length = (rd.hist ++ extra).length + 1 := by simp [L']; omega
        omega
      have hget : L'[j.val] = .inr koEv := by simp [L', hjeq]
      rw [hget] at hj_ev; simp only [koEv, Sum.inr.injEq, Prod.mk.injEq] at hj_ev
      have := congrArg Fin.val hj_ev.1; dsimp only at this; omega

private lemma partOrd_step_s1 {M : MinskyMachine}
    (hNoHalt : ¬ M.Halts) {nS nE : ℕ}
    {σ : Strategy (M.numStates + M.trans.length) 2 nS nE 0}
    (hσ : ∀ w, Compatible σ w → Fair σ w → w.Models (phiPartOrd M))
    (pE : Fin nE) (r : ℕ) (rd : RoundData M nS nE σ r) :
    ∃ (a1 : Fin (M.numStates + M.trans.length)) (p1 : Fin nS),
      a1.val = rd.qs ⟨r, by omega⟩ ∧
      PrefixCompatible σ (rd.hist ++ [.inl (a1, .inl p1)]) := by
  let koEv : EnvEvent 2 nE 0 := (⟨1, by omega⟩, .inl pE)
  have hko_refute := @partOrd_ko_refute M nS nE σ hσ pE
  have hlastOk_in := @partOrd_lastOk_in M nS nE σ pE r rd
  have hq_ne_halt : rd.qs ⟨r, by omega⟩ ≠ M.haltState := fun heq => by
    apply hNoHalt
    let ts := (List.finRange r).map fun i => M.trans[(rd.tidx i).val]
    have hts_len : ts.length = r := by simp [ts]
    refine halts_of_process_schedule M ts (fun i => rd.qs ⟨i.val, by omega⟩)
      (fun i => rd.assign ⟨i.val, by omega⟩) ?_ rd.hq0 ?_ ?_ ?_ rd.hsched
    · intro i; simp [ts]
    · simpa [hts_len] using heq
    · intro i; simpa [ts] using rd.hsrc ⟨i.val, by omega⟩
    · intro i; simpa [ts] using rd.hdst ⟨i.val, by omega⟩
  -- 1. `σ rd.hist` cannot be `none` (else `.fin rd.hist` violates `phiPartOrd M`!).
  have hσ1_some : (σ rd.hist).isSome := by
    cases hs : σ rd.hist with
    | some _ => rfl
    | none =>
      exfalso
      have hsat := hσ (.fin rd.hist) (compatible_fin_iff.mpr ⟨rd.hpc, hs⟩) (fair_fin σ _)
      rw [DataWord.models_iff, phiPartOrd_eq, realizeOpt_conj] at hsat
      simp only [realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false] at hsat
      obtain ⟨φ, hφ, hsat⟩ := hsat.2
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [poEnvFirst_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, po_isFirst_0 (.fin rd.hist) _ (x := m0) (by simp),
          po_isEnv_at (.fin rd.hist) 0 _ (x := m0) (by simp)] at hm0
        obtain ⟨⟨i0, rfl, hi0⟩, ⟨i0', hi0', hR⟩⟩ := hm0; cases hi0'
        dsimp only [DataWord.pos_fin] at i0
        have hrpos : 0 < r := by have := i0.isLt; have := rd.hlen; omega
        obtain ⟨p0, hp0⟩ := (rd.hevs ⟨0, hrpos⟩).1
        simp only [DataWord.posIdx_fin] at hi0; rw [DataWord.eventAt_fin] at hR
        simp only [mul_zero] at hp0; simp only [hi0] at hR; rw [hp0] at hR; simp at hR
      · rw [poEnvEarlyOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all,
          realizeOpt_neg] at hm0
        obtain ⟨i0, rfl, _⟩ := (po_isSys_at (.fin rd.hist) 0 _ (x := m0) (by simp)).mp hm0.1.1
        dsimp only [DataWord.pos_fin] at i0
        have hrpos : 0 < r := by have := i0.isLt; have := rd.hlen; omega
        have hlast_tr : rd.hist[3 * (r - 1) + 1]'(by rw [rd.hlen]; omega) =
            .inl (⟨M.numStates + (rd.tidx ⟨r - 1, by omega⟩).val, by omega⟩,
              .inl (rd.assign ⟨r - 1, by omega⟩)) := (rd.hevs ⟨r - 1, by omega⟩).2.1
        have hi0_eq : i0.val = 3 * (r - 1) + 1 := by
          by_contra hne
          by_cases hlt : i0.val < 3 * (r - 1) + 1
          · let jlast : (DataWord.fin rd.hist).Pos := ⟨3 * (r - 1) + 1, by rw [rd.hlen]; omega⟩
            have hnot := hm0.1.2 (.inl jlast)
            rw [realizeOpt_imp, realizeOpt_neg] at hnot
            exact hnot ((realize_fLt_at_gen (.fin rd.hist) _ (x := .inl i0) (y := .inl jlast)
                (by simp) (by simp)).mpr ⟨i0, jlast, rfl, rfl,
                by rw [DataWord.posIdx_fin, DataWord.posIdx_fin]; dsimp [jlast]; omega⟩)
              ((po_isSys_at (.fin rd.hist) 1 _ (x := .inl jlast) (by simp)).mpr
                ⟨jlast, rfl, by rw [DataWord.eventAt_fin]; dsimp [jlast]; simp [hlast_tr]⟩)
          · have heq2 : i0.val = 3 * (r - 1) + 2 := by
              have := i0.isLt; have := rd.hlen; omega
            obtain ⟨i0', hi0', hL⟩ :=
              (po_isSys_at (.fin rd.hist) 0 _ (x := .inl i0) (by simp)).mp hm0.1.1
            cases hi0'
            obtain ⟨_, hpE⟩ := (rd.hevs ⟨r - 1, by omega⟩).2.2
            dsimp only at hpE
            rw [DataWord.eventAt_fin] at hL; simp only [heq2] at hL; rw [hpE] at hL; simp at hL
        apply hm0.2.1
        exact (po_isTrans_at (.fin rd.hist) 0 _ (x := .inl i0) (by simp)).mpr
          ⟨i0, rd.tidx ⟨r - 1, by omega⟩, rd.assign ⟨r - 1, by omega⟩, rfl,
            by rw [DataWord.eventAt_fin]; simpa [hi0_eq] using hlast_tr⟩
      · rw [poEnvDoubleOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all] at hm0
        obtain ⟨i0, rfl, _⟩ := (po_isSys_at (.fin rd.hist) 0 _ (x := m0) (by simp)).mp hm0.1.1
        dsimp only [DataWord.pos_fin] at i0
        have hrpos : 0 < r := by have := i0.isLt; have := rd.hlen; omega
        have hlast_tr := (rd.hevs ⟨r - 1, by omega⟩).2.1
        have hi0_ge : 3 * (r - 1) + 1 ≤ i0.val := by
          by_contra hlt
          let jlast : (DataWord.fin rd.hist).Pos := ⟨3 * (r - 1) + 1, by rw [rd.hlen]; omega⟩
          have hnot := hm0.1.2 (.inl jlast)
          rw [realizeOpt_imp, realizeOpt_neg] at hnot
          exact hnot ((realize_fLt_at_gen (.fin rd.hist) _ (x := .inl i0) (y := .inl jlast)
              (by simp) (by simp)).mpr ⟨i0, jlast, rfl, rfl,
              by rw [DataWord.posIdx_fin, DataWord.posIdx_fin]; dsimp [jlast]; omega⟩)
            ((po_isSys_at (.fin rd.hist) 1 _ (x := .inl jlast) (by simp)).mpr
              ⟨jlast, rfl, by rw [DataWord.eventAt_fin]; dsimp [jlast]; simp [hlast_tr]⟩)
        rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2
        rw [realizeOpt_conj, realizeOpt_conj] at hm1
        obtain ⟨i0', i1, hi0', rfl, hlt1⟩ :=
          (realize_fLt_at_gen (.fin rd.hist) _ (x := .inl i0) (y := m1) (by simp)
            (by simp)).mp hm1.1
        cases hi0'
        rw [realizeOpt_ex] at hm1; obtain ⟨m2, hm2⟩ := hm1.2.2
        rw [realizeOpt_conj] at hm2
        obtain ⟨i1', i2, hi1', rfl, hlt2⟩ :=
          (realize_fLt_at_gen (.fin rd.hist) _ (x := .inl i1) (y := m2) (by simp)
            (by simp)).mp hm2.1
        cases hi1'
        dsimp only [DataWord.pos_fin] at i1 i2
        have := i2.isLt; have := rd.hlen
        simp only [DataWord.posIdx_fin] at hlt1 hlt2; omega
      · rw [poEnvAfterKo_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, poIsKoE_eq,
          po_fActE_at (.fin rd.hist) 1 0 _ (x := m0) (by simp)] at hm0
        obtain ⟨i0, a0, p0, rfl, hev0, ha1⟩ := hm0.1
        dsimp only [DataWord.pos_fin] at i0
        rw [DataWord.eventAt_fin] at hev0
        have hlt : i0.val < 3 * r := by rw [← rd.hlen]; exact i0.isLt
        obtain ⟨h1, h2, h3⟩ := rd.hevs ⟨i0.val / 3, by omega⟩
        have hm : i0.val % 3 = 0 ∨ i0.val % 3 = 1 ∨ i0.val % 3 = 2 := by omega
        rcases hm with hm | hm | hm
        · obtain ⟨_, hp⟩ := h1; have : 3 * (i0.val / 3) = i0.val := by omega
          simp only [this] at hp; rw [hp] at hev0; cases hev0
        · have : 3 * (i0.val / 3) + 1 = i0.val := by omega
          simp only [this] at h2; rw [h2] at hev0; cases hev0
        · obtain ⟨_, hp⟩ := h3; have : 3 * (i0.val / 3) + 2 = i0.val := by omega
          simp only [this] at hp; rw [hp] at hev0
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hev0
          have := congrArg Fin.val hev0.1; dsimp only at this; omega
      · rw [realizeOpt_conj, realizeOpt_disj] at hsat
        rcases hsat.2 with hblk | hhlt
        · rw [poEnvBlocked_eq, realizeOpt_ex] at hblk; obtain ⟨m0, hm0⟩ := hblk
          rw [realizeOpt_conj, po_isLast_0 (.fin rd.hist) _ (x := m0) (by simp),
            po_isTrans_at (.fin rd.hist) 0 _ (x := m0) (by simp)] at hm0
          obtain ⟨⟨_, h, i0, rfl, hlast⟩, ⟨i0', _, _, hi0', hev0⟩⟩ := hm0
          cases h; cases hi0'
          have hrpos : 0 < r := by have := rd.hlen; omega
          obtain ⟨_, hpE⟩ := (rd.hevs ⟨r - 1, by omega⟩).2.2
          have heq : i0.val = 3 * (r - 1) + 2 := by have := rd.hlen; omega
          dsimp only at hpE
          rw [DataWord.eventAt_fin] at hev0; simp only [heq] at hev0; rw [hpE] at hev0; cases hev0
        · rw [poEndsInHalt_eq, realizeOpt_ex] at hhlt; obtain ⟨m0, hm0⟩ := hhlt
          rw [realizeOpt_conj, po_isLast_0 (.fin rd.hist) _ (x := m0) (by simp),
            po_fActS_at (.fin rd.hist) _ 0 _ (x := m0) (by simp)] at hm0
          obtain ⟨⟨_, h, i0, rfl, hlast⟩, ⟨i0', _, _, hi0', hev0, _⟩⟩ := hm0
          cases h; cases hi0'
          have hrpos : 0 < r := by have := rd.hlen; omega
          obtain ⟨_, hpE⟩ := (rd.hevs ⟨r - 1, by omega⟩).2.2
          have heq : i0.val = 3 * (r - 1) + 2 := by have := rd.hlen; omega
          dsimp only at hpE
          rw [DataWord.eventAt_fin] at hev0; simp only [heq] at hev0; rw [hpE] at hev0; cases hev0
      · rw [realizeOpt_conj, poHasKoE_eq, realizeOpt_ex] at hsat
        obtain ⟨⟨m0, hm0⟩, _⟩ := hsat
        obtain ⟨i0, a0, p0, rfl, hev0, ha1⟩ :=
          (po_fActE_at (.fin rd.hist) 1 0 _ (x := m0) (by simp)).mp hm0
        dsimp only [DataWord.pos_fin] at i0
        rw [DataWord.eventAt_fin] at hev0
        have hlt : i0.val < 3 * r := by rw [← rd.hlen]; exact i0.isLt
        obtain ⟨h1, h2, h3⟩ := rd.hevs ⟨i0.val / 3, by omega⟩
        have hm : i0.val % 3 = 0 ∨ i0.val % 3 = 1 ∨ i0.val % 3 = 2 := by omega
        rcases hm with hm | hm | hm
        · obtain ⟨_, hp⟩ := h1; have : 3 * (i0.val / 3) = i0.val := by omega
          simp only [this] at hp; rw [hp] at hev0; cases hev0
        · have : 3 * (i0.val / 3) + 1 = i0.val := by omega
          simp only [this] at h2; rw [h2] at hev0; cases hev0
        · obtain ⟨_, hp⟩ := h3; have : 3 * (i0.val / 3) + 2 = i0.val := by omega
          simp only [this] at hp; rw [hp] at hev0
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hev0
          have := congrArg Fin.val hev0.1; dsimp only at this; omega
  obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.mp hσ1_some
  rcases s1 with ⟨a1, p1 | p1⟩
  swap; · exact Fin.elim0 p1
  have hpc1 : PrefixCompatible σ (rd.hist ++ [.inl (a1, .inl p1)]) :=
    prefixCompatible_append_inl rd.hpc hs1
  -- 2. Prove `a1.val = rd.qs ⟨r, _⟩` (otherwise `koEv` after `[s1]` is justified!).
  have ha1_eq : a1.val = rd.qs ⟨r, by omega⟩ := by
    by_contra hne
    apply hko_refute rd [.inl (a1, .inl p1)] (by simp) (by simp) hpc1
    let L' := rd.hist ++ [.inl (a1, .inl p1)] ++ [.inr koEv]
    have hL'_s1 : L'[3 * r]'(by simp [L', rd.hlen]) = .inl (a1, .inl p1) := by
      dsimp only [L']; rw [List.getElem_append_left (by simp [rd.hlen]),
        List.getElem_append_right (by rw [rd.hlen])]; simp [rd.hlen]
    rw [DataWord.models_iff, poJustifiedKoE_eq, realizeOpt_disj]
    rcases r with _ | r'
    · -- `r = 0`: no `ok_E` in `L'`, so `poJustKoEInit` holds!
      left; rw [realizeOpt_conj, realizeOpt_neg]
      refine ⟨?_, ?_⟩
      · rw [poHasOkE_eq, realizeOpt_ex]; rintro ⟨m0, hm0⟩
        obtain ⟨j, aj, pj, rfl, hj_ev, haj0⟩ :=
          (po_fActE_at (.fin L') 0 0 _ (x := m0) (by simp)).mp hm0
        dsimp only [DataWord.pos_fin] at j
        have hnil : rd.hist = [] := List.eq_nil_of_length_eq_zero rd.hlen
        rw [DataWord.eventAt_fin] at hj_ev
        have hj01 : j.val = 0 ∨ j.val = 1 := by
          have := j.isLt; simp [L', hnil] at this; omega
        rcases hj01 with h0 | h1
        · simp [L', hnil, h0] at hj_ev
        · simp only [L', hnil, List.nil_append, List.cons_append, h1, List.getElem_cons_succ,
            List.getElem_cons_zero, koEv, Sum.inr.injEq, Prod.mk.injEq] at hj_ev
          have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
      · simp only [poJustKoEInit_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hlt : a1.val < M.numStates
        · -- Wrong initial state!
          refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
          rw [realizeOpt_ex]; refine ⟨.inl ⟨0, by simp [rd.hlen]⟩, ?_⟩
          exact (po_isStateNotInit_at (.fin L') 0 _ (x := .inl ⟨0, by simp [L', rd.hlen]⟩)
              (by simp)).mpr
            ⟨⟨0, by simp [L', rd.hlen]⟩, a1.val, hlt, p1, rfl, by rw [← rd.hq0]; exact hne,
              by rw [DataWord.eventAt_fin]; simpa using hL'_s1⟩
        · -- Transition without state!
          refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_ex]
          refine ⟨⟨.inl ⟨0, by simp [rd.hlen]⟩,
            (po_isTrans_at (.fin L') 0 _ (x := .inl ⟨0, by simp [L', rd.hlen]⟩) (by simp)).mpr
            ⟨⟨0, by simp [L', rd.hlen]⟩, ⟨a1.val - M.numStates, by omega⟩, p1, rfl,
              by
                have h0 : L'[0]'(by simp [L', rd.hlen]) = .inl (a1, .inl p1) := hL'_s1
                rw [DataWord.eventAt_fin, h0]
                congr 2; exact Fin.ext (by dsimp only; omega)⟩⟩, ?_⟩
          rw [realizeOpt_ex]; rintro ⟨m0, hm0⟩
          obtain ⟨j, qj, hqj, pj, rfl, hj_ev⟩ :=
            (po_isState_at (.fin L') 0 _ (x := m0) (by simp)).mp hm0
          dsimp only [DataWord.pos_fin] at j
          have hnil : rd.hist = [] := List.eq_nil_of_length_eq_zero rd.hlen
          have hj01 : j.val = 0 ∨ j.val = 1 := by
            have := j.isLt; simp [L', hnil] at this; omega
          rw [DataWord.eventAt_fin] at hj_ev
          rcases hj01 with h0 | h1
          · simp only [L', hnil, List.nil_append, List.cons_append, h0, List.getElem_cons_zero,
              Sum.inl.injEq, Prod.mk.injEq] at hj_ev
            have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
          · simp [L', hnil, h1] at hj_ev
    · -- `r = r' + 1 > 0`: `poJustKoEStep` holds at `lastOkE = 3 * r' + 2`!
      right; rw [realizeOpt_ex]
      refine ⟨.inl ⟨3 * r' + 2, by simp [rd.hlen]⟩, ?_⟩
      rw [realizeOpt_conj]
      refine ⟨hlastOk_in (by omega) [.inl (a1, .inl p1)] (by simp), ?_⟩
      simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hlt : a1.val < M.numStates
      · -- Bad target!
        refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        rw [realizeOpt_conj, realizeOpt_neg]
        refine ⟨?_, ?_⟩
        · rw [realizeOpt_ex]; rintro ⟨m1, hm1⟩
          rw [realizeOpt_conj] at hm1
          obtain ⟨ix', j, hix', rfl, hij⟩ :=
            (realize_fLt_at_gen (.fin L') _
              (x := .inl ⟨3 * r' + 2, by simp [L', rd.hlen]⟩) (y := m1)
              (by simp) (by simp)).mp hm1.1
          cases hix'
          obtain ⟨j', kt, pj, hj', hj_ev⟩ :=
            (po_isTrans_at (.fin L') 1 _ (x := .inl j) (by simp)).mp hm1.2
          cases hj'
          dsimp only [DataWord.pos_fin] at j
          simp only [DataWord.posIdx_fin] at hij
          have hj_cases : j.val = 3 * (r' + 1) ∨ j.val = 3 * (r' + 1) + 1 := by
            have := j.isLt; simp [L', rd.hlen] at this; omega
          rw [DataWord.eventAt_fin] at hj_ev
          rcases hj_cases with h0 | h1
          · simp only [h0, hL'_s1, Sum.inl.injEq, Prod.mk.injEq] at hj_ev
            have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
          · have : L'[j.val] = .inr koEv := by simp [L', h1, rd.hlen]
            rw [this] at hj_ev; cases hj_ev
        · rw [realizeOpt_bigDisj]
          refine ⟨_, List.mem_map.mpr ⟨a1.val, List.mem_range.mpr hlt, rfl⟩, ?_⟩
          rw [realizeOpt_conj, realizeOpt_ex, realizeOpt_ex]
          refine ⟨⟨.inl ⟨3 * (r' + 1), by simp [rd.hlen]⟩, ?_⟩,
            ⟨.inl ⟨3 * r' + 1, by simp [rd.hlen]; omega⟩, ?_⟩⟩
          · rw [realizeOpt_conj,
              realize_fLt_at_gen (.fin L') _
                (x := .inl ⟨3 * r' + 2, by simp [L', rd.hlen]⟩)
                (y := .inl ⟨3 * (r' + 1), by simp [L', rd.hlen]⟩) (by simp) (by simp),
              po_fActS_at (.fin L') _ 1 _
                (x := .inl ⟨3 * (r' + 1), by simp [L', rd.hlen]⟩) (by simp)]
            exact ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩,
              ⟨⟨3 * (r' + 1), by simp [L', rd.hlen]⟩, a1, p1, rfl,
                by rw [DataWord.eventAt_fin]; exact hL'_s1, rfl⟩⟩
          · have htr_prev : L'[3 * r' + 1]'(by simp [L', rd.hlen]; omega) =
                .inl (⟨M.numStates + (rd.tidx ⟨r', by omega⟩).val, by omega⟩,
                  .inl (rd.assign ⟨r', by omega⟩)) := by
              dsimp only [L']; rw [List.getElem_append_left (by simp [rd.hlen]),
                List.getElem_append_left (by rw [rd.hlen]; omega)]
              exact (rd.hevs ⟨r', by omega⟩).2.1
            rw [realizeOpt_conj, poLastTrans_eq, realizeOpt_conj,
              po_isTrans_at (.fin L') 0 _ (x := .inl ⟨3 * r' + 1, by simp [L', rd.hlen]; omega⟩)
                (by simp),
              realizeOpt_all,
              po_isTransNotTo_at (.fin L') _ 0 _
                (x := .inl ⟨3 * r' + 1, by simp [L', rd.hlen]; omega⟩) (by simp)]
            refine ⟨⟨⟨_, rd.tidx ⟨r', by omega⟩, rd.assign ⟨r', by omega⟩, rfl,
                by rw [DataWord.eventAt_fin]; exact htr_prev⟩,
              fun m => ?_⟩,
              ⟨_, rd.tidx ⟨r', by omega⟩, rd.assign ⟨r', by omega⟩, rfl,
                by rw [rd.hdst ⟨r', by omega⟩]; exact Ne.symm hne,
                by rw [DataWord.eventAt_fin]; exact htr_prev⟩⟩
            rw [realizeOpt_imp, realizeOpt_neg]; intro hlt_t htr_m
            obtain ⟨i0', j, hi0', rfl, hij⟩ :=
              (realize_fLt_at_gen (.fin L') _
                (x := .inl ⟨3 * r' + 1, by simp [L', rd.hlen]; omega⟩) (y := m)
                (by simp) (by simp)).mp hlt_t
            cases hi0'
            obtain ⟨j', kt, pj, hj', hj_ev⟩ :=
              (po_isTrans_at (.fin L') 1 _ (x := .inl j) (by simp)).mp htr_m
            cases hj'
            dsimp only [DataWord.pos_fin] at j
            simp only [DataWord.posIdx_fin] at hij
            have hjc : j.val = 3 * r' + 2 ∨ j.val = 3 * (r' + 1) ∨ j.val = 3 * (r' + 1) + 1 := by
              have := j.isLt; simp [L', rd.hlen] at this; omega
            rw [DataWord.eventAt_fin] at hj_ev
            rcases hjc with h2 | h0 | h1
            · obtain ⟨pE', hp⟩ := (rd.hevs ⟨r', by omega⟩).2.2
              have : L'[j.val] = .inr (⟨0, by omega⟩, .inl pE') := by
                dsimp only [L']; rw [List.getElem_append_left (by simp [rd.hlen]; omega),
                  List.getElem_append_left (by rw [rd.hlen]; omega)]; simpa [h2] using hp
              rw [this] at hj_ev; cases hj_ev
            · simp only [h0, hL'_s1, Sum.inl.injEq, Prod.mk.injEq] at hj_ev
              have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
            · have : L'[j.val] = .inr koEv := by simp [L', h1, rd.hlen]
              rw [this] at hj_ev; cases hj_ev
      · -- Transition without state after `lastOkE`!
        refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        rw [realizeOpt_conj, realizeOpt_neg, realizeOpt_ex]
        refine ⟨⟨.inl ⟨3 * (r' + 1), by simp [rd.hlen]⟩, ?_⟩, ?_⟩
        · rw [realizeOpt_conj,
            realize_fLt_at_gen (.fin L') _
              (x := .inl ⟨3 * r' + 2, by simp [L', rd.hlen]⟩)
              (y := .inl ⟨3 * (r' + 1), by simp [L', rd.hlen]⟩) (by simp) (by simp),
            po_isTrans_at (.fin L') 1 _
              (x := .inl ⟨3 * (r' + 1), by simp [L', rd.hlen]⟩) (by simp)]
          exact ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩,
            ⟨_, ⟨a1.val - M.numStates, by omega⟩, p1, rfl,
              by rw [DataWord.eventAt_fin, hL'_s1]; congr 2; exact Fin.ext (by dsimp only; omega)⟩⟩
        · rw [realizeOpt_ex]; rintro ⟨m1, hm1⟩
          rw [realizeOpt_conj] at hm1
          obtain ⟨ix', j, hix', rfl, hij⟩ :=
            (realize_fLt_at_gen (.fin L') _
              (x := .inl ⟨3 * r' + 2, by simp [L', rd.hlen]⟩) (y := m1)
              (by simp) (by simp)).mp hm1.1
          cases hix'
          obtain ⟨j', qj, hqj, pj, hj', hj_ev⟩ :=
            (po_isState_at (.fin L') 1 _ (x := .inl j) (by simp)).mp hm1.2
          cases hj'
          dsimp only [DataWord.pos_fin] at j
          simp only [DataWord.posIdx_fin] at hij
          have hjc : j.val = 3 * (r' + 1) ∨ j.val = 3 * (r' + 1) + 1 := by
            have := j.isLt; simp [L', rd.hlen] at this; omega
          rw [DataWord.eventAt_fin] at hj_ev
          rcases hjc with h0 | h1
          · simp only [h0, hL'_s1, Sum.inl.injEq, Prod.mk.injEq] at hj_ev
            have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
          · have : L'[j.val] = .inr koEv := by simp [L', h1, rd.hlen]
            rw [this] at hj_ev; cases hj_ev
  exact ⟨a1, p1, ha1_eq, hpc1⟩

private lemma partOrd_step_round {M : MinskyMachine}
    (hM : M.initState < M.numStates ∧ M.haltState < M.numStates ∧ M.initState ≠ M.haltState ∧
      ∀ t ∈ M.trans, t.src < M.numStates ∧ t.dst < M.numStates ∧ t.src ≠ M.haltState)
    (hNoHalt : ¬ M.Halts) {nS nE : ℕ}
    {σ : Strategy (M.numStates + M.trans.length) 2 nS nE 0}
    (hσ : ∀ w, Compatible σ w → Fair σ w → w.Models (phiPartOrd M))
    (pE : Fin nE) (r : ℕ) (rd : RoundData M nS nE σ r) :
    ∃ rd' : RoundData M nS nE σ (r + 1), rd'.hist.take (3 * r) = rd.hist := by
  let okEv : EnvEvent 2 nE 0 := (⟨0, by omega⟩, .inl pE)
  let koEv : EnvEvent 2 nE 0 := (⟨1, by omega⟩, .inl pE)
  have hko_refute := @partOrd_ko_refute M nS nE σ hσ pE
  have hlastOk_in := @partOrd_lastOk_in M nS nE σ pE r rd
  have hq_ne_halt : rd.qs ⟨r, by omega⟩ ≠ M.haltState := fun heq => by
    apply hNoHalt
    let ts := (List.finRange r).map fun i => M.trans[(rd.tidx i).val]
    have hts_len : ts.length = r := by simp [ts]
    refine halts_of_process_schedule M ts (fun i => rd.qs ⟨i.val, by omega⟩)
      (fun i => rd.assign ⟨i.val, by omega⟩) ?_ rd.hq0 ?_ ?_ ?_ rd.hsched
    · intro i; simp [ts]
    · simpa [hts_len] using heq
    · intro i; simpa [ts] using rd.hsrc ⟨i.val, by omega⟩
    · intro i; simpa [ts] using rd.hdst ⟨i.val, by omega⟩
  obtain ⟨a1, p1, ha1_eq, hpc1⟩ := partOrd_step_s1 hNoHalt hσ pE r rd
  -- 3. `σ (rd.hist ++ [s1])` cannot be `none` (since `a1 ≠ M.haltState`, `.fin` fails).
  let h1 := rd.hist ++ [.inl (a1, .inl p1)]
  have hσ2_some : (σ h1).isSome := by
    cases hs : σ h1 with
    | some _ => rfl
    | none =>
      exfalso
      have hsat := hσ (.fin h1) (compatible_fin_iff.mpr ⟨hpc1, hs⟩) (fair_fin σ _)
      rw [DataWord.models_iff, phiPartOrd_eq, realizeOpt_conj] at hsat
      simp only [realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false] at hsat
      obtain ⟨φ, hφ, hsat⟩ := hsat.2
      have h1_last : h1[3 * r]'(by simp [h1, rd.hlen]) = .inl (a1, .inl p1) := by
        simp [h1, rd.hlen]
      have hnoKo1 : ¬ realizeOpt (DataWord.fin h1).interp poHasKoE (fun _ => none) := by
        rw [poHasKoE_eq, realizeOpt_ex]; rintro ⟨m0, hm0⟩
        obtain ⟨j, aj, pj, rfl, hj_ev, ha1'⟩ :=
          (po_fActE_at (.fin h1) 1 0 _ (x := m0) (by simp)).mp hm0
        dsimp only [DataWord.pos_fin] at j
        rw [DataWord.eventAt_fin] at hj_ev
        by_cases hlt : j.val < 3 * r
        · have : h1[j.val] = rd.hist[j.val]'(by rw [rd.hlen]; exact hlt) :=
            List.getElem_append_left (by rw [rd.hlen]; exact hlt)
          rw [this] at hj_ev
          obtain ⟨h1', h2', h3'⟩ := rd.hevs ⟨j.val / 3, by omega⟩
          have hm : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
          rcases hm with hm | hm | hm
          · obtain ⟨_, hp⟩ := h1'; have : 3 * (j.val / 3) = j.val := by omega
            simp only [this] at hp; rw [hp] at hj_ev; cases hj_ev
          · have : 3 * (j.val / 3) + 1 = j.val := by omega
            simp only [this] at h2'; rw [h2'] at hj_ev; cases hj_ev
          · obtain ⟨_, hp⟩ := h3'; have : 3 * (j.val / 3) + 2 = j.val := by omega
            simp only [this] at hp; rw [hp] at hj_ev
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hj_ev
            have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
        · have hjeq : j.val = 3 * r := by
            have := j.isLt; simp [h1, rd.hlen] at this; omega
          simp only [hjeq, h1_last] at hj_ev; cases hj_ev
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [poEnvFirst_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, po_isFirst_0 (.fin h1) _ (x := m0) (by simp),
          po_isEnv_at (.fin h1) 0 _ (x := m0) (by simp)] at hm0
        obtain ⟨⟨i0, rfl, hi0⟩, ⟨i0', hi0', hR⟩⟩ := hm0; cases hi0'
        dsimp only [DataWord.pos_fin] at i0
        simp only [DataWord.posIdx_fin] at hi0; rw [DataWord.eventAt_fin] at hR
        rcases r with _ | r'
        · simp only [hi0] at hR; rw [h1_last] at hR; simp at hR
        · obtain ⟨p0, hp0⟩ := (rd.hevs ⟨0, by omega⟩).1
          have : h1[0]'(by simp [h1, rd.hlen]) = rd.hist[0]'(by rw [rd.hlen]; omega) := by
            dsimp only [h1]; rw [List.getElem_append_left (by rw [rd.hlen]; omega)]
          simp only [mul_zero] at hp0
          simp only [hi0, this] at hR; rw [hp0] at hR; simp at hR
      · rw [poEnvEarlyOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, realizeOpt_conj, poLastSys_eq, realizeOpt_conj,
          realizeOpt_all] at hm0
        obtain ⟨i0, rfl, _⟩ := (po_isSys_at (.fin h1) 0 _ (x := m0) (by simp)).mp hm0.1.1
        rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2.2
        rw [realizeOpt_conj] at hm1
        obtain ⟨i0', i1, hi0', rfl, hij⟩ :=
          (realize_fLt_at_gen (.fin h1) _ (x := .inl i0) (y := m1) (by simp) (by simp)).mp
            hm1.1
        cases hi0'
        dsimp only [DataWord.pos_fin] at i0 i1
        let jl : (DataWord.fin h1).Pos := ⟨3 * r, by simp [h1, rd.hlen]⟩
        have hnot := hm0.1.2 (.inl jl)
        rw [realizeOpt_imp, realizeOpt_neg] at hnot
        have hi0_lt : i0.val < 3 * r := by
          have := i1.isLt; simp [h1, rd.hlen] at this
          simp only [DataWord.posIdx_fin] at hij; omega
        exact hnot ((realize_fLt_at_gen (.fin h1) _ (x := .inl i0) (y := .inl jl)
            (by simp) (by simp)).mpr
            ⟨i0, jl, rfl, rfl,
              by rw [DataWord.posIdx_fin, DataWord.posIdx_fin]; dsimp [jl]; omega⟩)
          ((po_isSys_at (.fin h1) 1 _ (x := .inl jl) (by simp)).mpr
            ⟨jl, rfl, by rw [DataWord.eventAt_fin]; dsimp [jl]; simp [h1_last]⟩)
      · rw [poEnvDoubleOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all] at hm0
        obtain ⟨i0, rfl, _⟩ := (po_isSys_at (.fin h1) 0 _ (x := m0) (by simp)).mp hm0.1.1
        rw [realizeOpt_ex] at hm0; obtain ⟨m1, hm1⟩ := hm0.2
        rw [realizeOpt_conj] at hm1
        obtain ⟨i0', i1, hi0', rfl, hij⟩ :=
          (realize_fLt_at_gen (.fin h1) _ (x := .inl i0) (y := m1) (by simp) (by simp)).mp
            hm1.1
        cases hi0'
        dsimp only [DataWord.pos_fin] at i0 i1
        let jl : (DataWord.fin h1).Pos := ⟨3 * r, by simp [h1, rd.hlen]⟩
        have hnot := hm0.1.2 (.inl jl)
        rw [realizeOpt_imp, realizeOpt_neg] at hnot
        have hi0_lt : i0.val < 3 * r := by
          have := i1.isLt; simp [h1, rd.hlen] at this
          simp only [DataWord.posIdx_fin] at hij; omega
        exact hnot ((realize_fLt_at_gen (.fin h1) _ (x := .inl i0) (y := .inl jl)
            (by simp) (by simp)).mpr
            ⟨i0, jl, rfl, rfl,
              by rw [DataWord.posIdx_fin, DataWord.posIdx_fin]; dsimp [jl]; omega⟩)
          ((po_isSys_at (.fin h1) 1 _ (x := .inl jl) (by simp)).mpr
            ⟨jl, rfl, by rw [DataWord.eventAt_fin]; dsimp [jl]; simp [h1_last]⟩)
      · rw [poEnvAfterKo_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
        rw [realizeOpt_conj] at hm0
        exact hnoKo1 (by rw [poHasKoE_eq, realizeOpt_ex]; exact ⟨m0, hm0.1⟩)
      · rw [realizeOpt_conj, realizeOpt_disj] at hsat
        rcases hsat.2 with hblk | hhlt
        · rw [poEnvBlocked_eq, realizeOpt_ex] at hblk; obtain ⟨m0, hm0⟩ := hblk
          rw [realizeOpt_conj, po_isLast_0 (.fin h1) _ (x := m0) (by simp),
            po_isTrans_at (.fin h1) 0 _ (x := m0) (by simp)] at hm0
          obtain ⟨⟨_, h, i0, rfl, hlast⟩, ⟨i0', kt, pt, hi0', hev0⟩⟩ := hm0
          cases h; cases hi0'
          have heq : i0.val = 3 * r := by simp [h1, rd.hlen] at hlast; omega
          rw [DataWord.eventAt_fin] at hev0; simp only [heq, h1_last, Sum.inl.injEq,
            Prod.mk.injEq] at hev0
          have h1' := congrArg Fin.val hev0.1
          have h2' := rd.hqlt ⟨r, by omega⟩; dsimp only at h1'; omega
        · rw [poEndsInHalt_eq, realizeOpt_ex] at hhlt; obtain ⟨m0, hm0⟩ := hhlt
          rw [realizeOpt_conj, po_isLast_0 (.fin h1) _ (x := m0) (by simp),
            po_fActS_at (.fin h1) _ 0 _ (x := m0) (by simp)] at hm0
          obtain ⟨⟨_, h, i0, rfl, hlast⟩, ⟨i0', a', p', hi0', hev0, ha'⟩⟩ := hm0
          cases h; cases hi0'
          have heq : i0.val = 3 * r := by simp [h1, rd.hlen] at hlast; omega
          rw [DataWord.eventAt_fin] at hev0; simp only [heq, h1_last, Sum.inl.injEq,
            Prod.mk.injEq] at hev0
          have h1' := congrArg Fin.val hev0.1; omega
      · rw [realizeOpt_conj] at hsat; exact hnoKo1 hsat.1
  obtain ⟨s2, hs2⟩ := Option.isSome_iff_exists.mp hσ2_some
  rcases s2 with ⟨a2, p2 | p2⟩
  swap; · exact Fin.elim0 p2
  have hpc2 : PrefixCompatible σ (rd.hist ++ [.inl (a1, .inl p1), .inl (a2, .inl p2)]) := by
    have : rd.hist ++ [.inl (a1, .inl p1), .inl (a2, .inl p2)] = h1 ++ [.inl (a2, .inl p2)] := by
      simp [h1]
    rw [this]; exact prefixCompatible_append_inl hpc1 hs2
  let extra2 : List (Event (M.numStates + M.trans.length) 2 nS nE 0) :=
    [.inl (a1, .inl p1), .inl (a2, .inl p2)]
  let L2 := rd.hist ++ extra2 ++ [.inr koEv]
  have hL2_s1 : L2[3 * r]'(by simp [L2, extra2, rd.hlen]) = .inl (a1, .inl p1) := by
    dsimp only [L2, extra2]; rw [List.getElem_append_left (by simp [rd.hlen]),
      List.getElem_append_right (by rw [rd.hlen])]; simp [rd.hlen]
  have hL2_s2 : L2[3 * r + 1]'(by simp [L2, extra2, rd.hlen]) = .inl (a2, .inl p2) := by
    dsimp only [L2, extra2]; rw [List.getElem_append_left (by simp [rd.hlen]),
      List.getElem_append_right (by rw [rd.hlen]; omega)]; simp [rd.hlen]
  have hL2_hist : ∀ i : Fin r,
      L2[3 * i.val + 1]'(by simp [L2, extra2, rd.hlen]; omega) =
        .inl (⟨M.numStates + (rd.tidx i).val, by omega⟩, .inl (rd.assign i)) := fun i => by
    dsimp only [L2, extra2]
    rw [List.getElem_append_left (by simp [rd.hlen]; omega),
      List.getElem_append_left (by rw [rd.hlen]; omega)]
    exact (rd.hevs i).2.1
  have hnoOk2 : r = 0 → ¬ realizeOpt (DataWord.fin L2).interp poHasOkE (fun _ => none) := by
    intro hr0; subst hr0
    rw [poHasOkE_eq, realizeOpt_ex]; rintro ⟨m0, hm0⟩
    obtain ⟨j, aj, pj, rfl, hj_ev, haj0⟩ :=
      (po_fActE_at (.fin L2) 0 0 _ (x := m0) (by simp)).mp hm0
    dsimp only [DataWord.pos_fin] at j
    have hnil : rd.hist = [] := List.eq_nil_of_length_eq_zero rd.hlen
    rw [DataWord.eventAt_fin] at hj_ev
    have hjc : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      have := j.isLt; simp [L2, extra2, hnil] at this; omega
    rcases hjc with h0 | h1 | h2
    · simp [L2, extra2, hnil, h0] at hj_ev
    · simp [L2, extra2, hnil, h1] at hj_ev
    · simp only [L2, extra2, hnil, List.nil_append, List.cons_append, h2, List.getElem_cons_succ,
        List.getElem_cons_zero, koEv, Sum.inr.injEq, Prod.mk.injEq] at hj_ev
      have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
  -- 4. Prove `M.numStates ≤ a2.val` (i.e. `a2` is a transition `k_new`, not a second state!).
  have ha2_ge : M.numStates ≤ a2.val := by
    by_contra hlt
    apply hko_refute rd extra2 (by simp [extra2]) (by simp [extra2]) hpc2
    rw [DataWord.models_iff, poJustifiedKoE_eq, realizeOpt_disj]
    rcases r with _ | r'
    · left; rw [realizeOpt_conj, realizeOpt_neg]; refine ⟨hnoOk2 rfl, ?_⟩
      simp only [poJustKoEInit_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨_, Or.inl rfl, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl ⟨0, by simp [extra2, rd.hlen]⟩, ?_⟩
      rw [realizeOpt_conj,
        po_isState_at (.fin L2) 0 _ (x := .inl ⟨0, by simp [L2, extra2, rd.hlen]⟩) (by simp)]
      refine ⟨⟨_, a1.val, by rw [ha1_eq]; exact rd.hqlt _, p1, rfl,
        by rw [DataWord.eventAt_fin]; simpa using hL2_s1⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl ⟨1, by simp [extra2, rd.hlen]⟩, ?_⟩
      rw [realizeOpt_conj,
        realize_fLt_at_gen (.fin L2) _
          (x := .inl ⟨0, by simp [L2, extra2, rd.hlen]⟩)
          (y := .inl ⟨1, by simp [L2, extra2, rd.hlen]⟩) (by simp) (by simp),
        po_isState_at (.fin L2) 1 _ (x := .inl ⟨1, by simp [L2, extra2, rd.hlen]⟩) (by simp)]
      exact ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]⟩,
        ⟨_, a2.val, by omega, p2, rfl, by rw [DataWord.eventAt_fin]; simpa using hL2_s2⟩⟩
    · right; rw [realizeOpt_ex]
      refine ⟨.inl ⟨3 * r' + 2, by simp [extra2, rd.hlen]; omega⟩, ?_⟩
      rw [realizeOpt_conj]; refine ⟨hlastOk_in (by omega) extra2 (by simp [extra2]), ?_⟩
      simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨_, Or.inl rfl, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl ⟨3 * (r' + 1), by simp [extra2, rd.hlen]⟩, ?_⟩
      rw [realizeOpt_conj, realizeOpt_conj,
        realize_fLt_at_gen (.fin L2) _
          (x := .inl ⟨3 * r' + 2, by simp [L2, extra2, rd.hlen]; omega⟩)
          (y := .inl ⟨3 * (r' + 1), by simp [L2, extra2, rd.hlen]⟩) (by simp) (by simp),
        po_isState_at (.fin L2) 1 _
          (x := .inl ⟨3 * (r' + 1), by simp [L2, extra2, rd.hlen]⟩) (by simp)]
      refine ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩,
        ⟨_, a1.val, by rw [ha1_eq]; exact rd.hqlt _, p1, rfl,
          by rw [DataWord.eventAt_fin]; exact hL2_s1⟩, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl ⟨3 * (r' + 1) + 1, by simp [extra2, rd.hlen]⟩, ?_⟩
      rw [realizeOpt_conj,
        realize_fLt_at_gen (.fin L2) _
          (x := .inl ⟨3 * (r' + 1), by simp [L2, extra2, rd.hlen]⟩)
          (y := .inl ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩) (by simp) (by simp),
        po_isState_at (.fin L2) 0 _
          (x := .inl ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩) (by simp)]
      exact ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]⟩,
        ⟨_, a2.val, by omega, p2, rfl, by rw [DataWord.eventAt_fin]; exact hL2_s2⟩⟩
  let k_new : Fin M.trans.length := ⟨a2.val - M.numStates, by omega⟩
  have ha2_eq : a2 = ⟨M.numStates + k_new.val, by omega⟩ := Fin.ext (by dsimp [k_new]; omega)
  -- 5. Prove `M.trans[k_new.val].src = rd.qs ⟨r, _⟩`!
  have hsrc_new : M.trans[k_new.val].src = rd.qs ⟨r, by omega⟩ := by
    by_contra hne
    apply hko_refute rd extra2 (by simp [extra2]) (by simp [extra2]) hpc2
    rw [DataWord.models_iff, poJustifiedKoE_eq, realizeOpt_disj]
    rcases r with _ | r'
    · left; rw [realizeOpt_conj, realizeOpt_neg]; refine ⟨hnoOk2 rfl, ?_⟩
      simp only [poJustKoEInit_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rw [realizeOpt_bigDisj]
      refine ⟨_, List.mem_map.mpr ⟨rd.qs ⟨0, by omega⟩, List.mem_range.mpr (rd.hqlt _), rfl⟩, ?_⟩
      rw [realizeOpt_conj, realizeOpt_ex, realizeOpt_ex]
      refine ⟨⟨.inl ⟨0, by simp [extra2, rd.hlen]⟩,
          (po_fActS_at (.fin L2) _ 0 _ (x := .inl ⟨0, by simp [L2, extra2, rd.hlen]⟩)
            (by simp)).mpr ⟨_, a1, p1, rfl, by rw [DataWord.eventAt_fin]; simpa using hL2_s1,
              ha1_eq⟩⟩,
        ⟨.inl ⟨1, by simp [extra2, rd.hlen]⟩,
          (po_isTransNotFrom_at (.fin L2) _ 0 _ (x := .inl ⟨1, by simp [L2, extra2, rd.hlen]⟩)
            (by simp)).mpr
            ⟨_, k_new, p2, rfl, hne,
              by rw [DataWord.eventAt_fin]; simpa [ha2_eq] using hL2_s2⟩⟩⟩
    · right; rw [realizeOpt_ex]
      refine ⟨.inl ⟨3 * r' + 2, by simp [extra2, rd.hlen]; omega⟩, ?_⟩
      rw [realizeOpt_conj]; refine ⟨hlastOk_in (by omega) extra2 (by simp [extra2]), ?_⟩
      simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rw [realizeOpt_bigDisj]
      refine ⟨_, List.mem_map.mpr ⟨rd.qs ⟨r' + 1, by omega⟩, List.mem_range.mpr (rd.hqlt _), rfl⟩,
        ?_⟩
      rw [realizeOpt_conj, realizeOpt_ex, realizeOpt_ex]
      refine ⟨⟨.inl ⟨3 * (r' + 1), by simp [extra2, rd.hlen]⟩, ?_⟩,
        ⟨.inl ⟨3 * (r' + 1) + 1, by simp [extra2, rd.hlen]⟩, ?_⟩⟩
      · rw [realizeOpt_conj,
          realize_fLt_at_gen (.fin L2) _
            (x := .inl ⟨3 * r' + 2, by simp [L2, extra2, rd.hlen]; omega⟩)
            (y := .inl ⟨3 * (r' + 1), by simp [L2, extra2, rd.hlen]⟩) (by simp) (by simp),
          po_fActS_at (.fin L2) _ 1 _
            (x := .inl ⟨3 * (r' + 1), by simp [L2, extra2, rd.hlen]⟩) (by simp)]
        exact ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩,
          ⟨_, a1, p1, rfl, by rw [DataWord.eventAt_fin]; exact hL2_s1, ha1_eq⟩⟩
      · rw [realizeOpt_conj,
          realize_fLt_at_gen (.fin L2) _
            (x := .inl ⟨3 * r' + 2, by simp [L2, extra2, rd.hlen]; omega⟩)
            (y := .inl ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩) (by simp) (by simp),
          po_isTransNotFrom_at (.fin L2) _ 1 _
            (x := .inl ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩) (by simp)]
        exact ⟨⟨_, _, rfl, rfl, by simp [DataWord.posIdx_fin]; omega⟩,
          ⟨_, k_new, p2, rfl, hne, by rw [DataWord.eventAt_fin, hL2_s2, ha2_eq]⟩⟩
  -- 6. Verify counter validity for `(k_new, p2)` against `rd.tidx`/`rd.assign` via `hko_refute`!
  have hno_dbl : ∀ (op : MinskyOp),
      (op = .inc false ∨ op = .inc true ∨ op = .dec false ∨ op = .dec true) →
      M.trans[k_new.val].op = op →
      ∀ j : Fin r, M.trans[(rd.tidx j).val].op = op → rd.assign j ≠ p2 := by
    intro op hop_kind hkop j hjop hp_eq
    rcases r with _ | r'
    · exact Fin.elim0 j
    · apply hko_refute rd extra2 (by simp [extra2]) (by simp [extra2]) hpc2
      rw [DataWord.models_iff, poJustifiedKoE_eq, realizeOpt_disj]; right
      rw [realizeOpt_ex]; refine ⟨.inl ⟨3 * r' + 2, by simp [extra2, rd.hlen]; omega⟩, ?_⟩
      rw [realizeOpt_conj]; refine ⟨hlastOk_in (by omega) extra2 (by simp [extra2]), ?_⟩
      simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨poDoubleOpAfter M op, ?_, ?_⟩
      · rcases hop_kind with rfl | rfl | rfl | rfl <;> simp
      · let pcur : (DataWord.fin L2).Pos := ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩
        let pj : (DataWord.fin L2).Pos := ⟨3 * j.val + 1, by simp [L2, extra2, rd.hlen]; omega⟩
        rw [poDoubleOpAfter_eq, realizeOpt_ex]
        refine ⟨.inl pcur, ?_⟩
        rw [realizeOpt_conj, realizeOpt_conj,
          realize_fLt_at_gen (.fin L2) _
            (x := .inl ⟨3 * r' + 2, by simp [L2, extra2, rd.hlen]; omega⟩)
            (y := .inl pcur) (by simp) (by simp),
          po_isOp_at (.fin L2) op 1 _ (x := .inl pcur) (by simp)]
        refine ⟨⟨_, pcur, rfl, rfl, by simp [DataWord.posIdx_fin, pcur]; omega⟩,
          ⟨pcur, k_new, p2, rfl, hkop,
            by rw [DataWord.eventAt_fin]; dsimp [pcur]; rw [hL2_s2, ha2_eq]⟩,
          ?_⟩
        rw [realizeOpt_ex]; refine ⟨.inl pj, ?_⟩
        rw [realizeOpt_conj, realizeOpt_conj,
          realize_fLt_at_gen (.fin L2) _ (x := .inl pj) (y := .inl pcur) (by simp) (by simp),
          realize_fSim_at_gen (.fin L2) _ (x := .inl pj) (y := .inl pcur) (by simp) (by simp),
          po_isOp_at (.fin L2) op 0 _ (x := .inl pj) (by simp)]
        refine ⟨⟨pj, pcur, rfl, rfl, by simp [DataWord.posIdx_fin, pj, pcur]⟩, ?_,
          ⟨pj, rd.tidx j, rd.assign j, rfl, hjop,
            by rw [DataWord.eventAt_fin]; exact hL2_hist j⟩⟩
        rw [DataWord.domProc_inl, DataWord.domProc_inl,
          DataWord.eventAt_fin, DataWord.eventAt_fin]
        dsimp only [pj, pcur]; rw [hL2_hist j, hL2_s2]
        simp only [Event.proc_inl_inl, hp_eq]
  have hdec_has_inc : ∀ (c : Bool), M.trans[k_new.val].op = .dec c →
      ∃ j : Fin r, M.trans[(rd.tidx j).val].op = .inc c ∧ rd.assign j = p2 := by
    intro c hkop; by_contra hno
    apply hko_refute rd extra2 (by simp [extra2]) (by simp [extra2]) hpc2
    rw [DataWord.models_iff, poJustifiedKoE_eq, realizeOpt_disj]
    rcases r with _ | r'
    · left; rw [realizeOpt_conj, realizeOpt_neg]; refine ⟨hnoOk2 rfl, ?_⟩
      simp only [poJustKoEInit_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨RawFormula.ex 0 (poIsOp M (.dec c) 0), by cases c <;> simp, ?_⟩
      rw [realizeOpt_ex]; refine ⟨.inl ⟨1, by simp [extra2, rd.hlen]⟩, ?_⟩
      exact (po_isOp_at (.fin L2) _ 0 _ (x := .inl ⟨1, by simp [L2, extra2, rd.hlen]⟩)
          (by simp)).mpr
        ⟨_, k_new, p2, rfl, hkop, by rw [DataWord.eventAt_fin]; simpa [ha2_eq] using hL2_s2⟩
    · right; rw [realizeOpt_ex]
      refine ⟨.inl ⟨3 * r' + 2, by simp [extra2, rd.hlen]; omega⟩, ?_⟩
      rw [realizeOpt_conj]; refine ⟨hlastOk_in (by omega) extra2 (by simp [extra2]), ?_⟩
      simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨poDecNoIncAfter M c, by cases c <;> simp, ?_⟩
      let pcur : (DataWord.fin L2).Pos := ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩
      rw [poDecNoIncAfter_eq, realizeOpt_ex]
      refine ⟨.inl pcur, ?_⟩
      rw [realizeOpt_conj, realizeOpt_conj, realizeOpt_neg,
        realize_fLt_at_gen (.fin L2) _
          (x := .inl ⟨3 * r' + 2, by simp [L2, extra2, rd.hlen]; omega⟩)
          (y := .inl pcur) (by simp) (by simp),
        po_isOp_at (.fin L2) (.dec c) 1 _ (x := .inl pcur) (by simp)]
      refine ⟨⟨_, pcur, rfl, rfl, by simp [DataWord.posIdx_fin, pcur]; omega⟩,
        ⟨pcur, k_new, p2, rfl, hkop,
          by rw [DataWord.eventAt_fin]; dsimp [pcur]; rw [hL2_s2, ha2_eq]⟩, ?_⟩
      rw [realizeOpt_ex]; rintro ⟨m0, hm0⟩
      rw [realizeOpt_conj, realizeOpt_conj] at hm0
      obtain ⟨u, i1', rfl, hi1', hlt⟩ :=
        (realize_fLt_at_gen (.fin L2) _ (x := m0) (y := .inl pcur) (by simp) (by simp)).mp hm0.1
      cases hi1'
      have hsim := (realize_fSim_at_gen (.fin L2) _ (x := .inl u) (y := .inl pcur)
        (by simp) (by simp)).mp hm0.2.1
      obtain ⟨u', ku, pu, hu', hkuop, hu_ev⟩ :=
        (po_isOp_at (.fin L2) (.inc c) 0 _ (x := .inl u) (by simp)).mp hm0.2.2
      cases hu'
      rw [DataWord.domProc_inl, DataWord.domProc_inl, hu_ev, DataWord.eventAt_fin] at hsim
      dsimp only [pcur] at hsim; rw [hL2_s2] at hsim
      simp only [Event.proc_inl_inl, Sum.inl.injEq] at hsim
      dsimp only [DataWord.pos_fin] at u
      simp only [DataWord.posIdx_fin, pcur] at hlt
      rw [DataWord.eventAt_fin] at hu_ev
      have hu_lt : u.val < 3 * (r' + 1) := by
        by_contra hge
        have hueq : u.val = 3 * (r' + 1) := by omega
        simp only [hueq, hL2_s1, Sum.inl.injEq, Prod.mk.injEq] at hu_ev
        have h1' := congrArg Fin.val hu_ev.1; have h2' := rd.hqlt ⟨r' + 1, by omega⟩
        dsimp only at h1'; omega
      have hu_hist : L2[u.val] = rd.hist[u.val]'(by rw [rd.hlen]; exact hu_lt) := by
        dsimp only [L2, extra2]; rw [List.getElem_append_left (by simp [rd.hlen]; omega),
          List.getElem_append_left (by rw [rd.hlen]; exact hu_lt)]
      rw [hu_hist] at hu_ev
      obtain ⟨h1', h2', h3'⟩ := rd.hevs ⟨u.val / 3, by omega⟩
      have hm : u.val % 3 = 0 ∨ u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · obtain ⟨_, hp⟩ := h1'; have : 3 * (u.val / 3) = u.val := by omega
        simp only [this] at hp; rw [hp] at hu_ev
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_ev
        have h1'' := congrArg Fin.val hu_ev.1; have h2'' := rd.hqlt ⟨u.val / 3, by omega⟩
        dsimp only at h1''; omega
      · have : 3 * (u.val / 3) + 1 = u.val := by omega
        simp only [this] at h2'; rw [h2'] at hu_ev
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_ev
        have hkeq : (rd.tidx ⟨u.val / 3, by omega⟩).val = ku.val := by
          have := congrArg Fin.val hu_ev.1; dsimp only at this; omega
        have hpeq : rd.assign ⟨u.val / 3, by omega⟩ = pu := hu_ev.2
        exact hno ⟨⟨u.val / 3, by omega⟩,
          (congrArg MinskyTrans.op (by congr 1)).trans hkuop, hpeq.trans hsim⟩
      · obtain ⟨_, hp⟩ := h3'; have : 3 * (u.val / 3) + 2 = u.val := by omega
        simp only [this] at hp; rw [hp] at hu_ev; cases hu_ev
  have hzero_ok : ∀ (c : Bool), M.trans[k_new.val].op = .zero c →
      ∀ j : Fin r, M.trans[(rd.tidx j).val].op = .inc c →
        ∃ m : Fin r, M.trans[(rd.tidx m).val].op = .dec c ∧ rd.assign m = rd.assign j := by
    intro c hkop j hjop; by_contra hno
    rcases r with _ | r'
    · exact Fin.elim0 j
    · apply hko_refute rd extra2 (by simp [extra2]) (by simp [extra2]) hpc2
      rw [DataWord.models_iff, poJustifiedKoE_eq, realizeOpt_disj]; right
      rw [realizeOpt_ex]; refine ⟨.inl ⟨3 * r' + 2, by simp [extra2, rd.hlen]; omega⟩, ?_⟩
      rw [realizeOpt_conj]; refine ⟨hlastOk_in (by omega) extra2 (by simp [extra2]), ?_⟩
      simp only [poJustKoEStep_eq, realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨poBadZeroAfter M c, by cases c <;> simp, ?_⟩
      rw [poBadZeroAfter_eq, realizeOpt_conj]
      constructor
      · let pcur : (DataWord.fin L2).Pos := ⟨3 * (r' + 1) + 1, by simp [L2, extra2, rd.hlen]⟩
        rw [realizeOpt_ex]; refine ⟨.inl pcur, ?_⟩
        rw [realizeOpt_conj,
          realize_fLt_at_gen (.fin L2) _
            (x := .inl ⟨3 * r' + 2, by simp [L2, extra2, rd.hlen]; omega⟩)
            (y := .inl pcur) (by simp) (by simp),
          po_isOp_at (.fin L2) (.zero c) 1 _ (x := .inl pcur) (by simp)]
        exact ⟨⟨_, pcur, rfl, rfl, by simp [DataWord.posIdx_fin, pcur]; omega⟩,
          ⟨pcur, k_new, p2, rfl, hkop,
            by rw [DataWord.eventAt_fin]; dsimp [pcur]; rw [hL2_s2, ha2_eq]⟩⟩
      · let pj : (DataWord.fin L2).Pos := ⟨3 * j.val + 1, by simp [L2, extra2, rd.hlen]; omega⟩
        rw [realizeOpt_ex]; refine ⟨.inl pj, ?_⟩
        rw [realizeOpt_conj, realizeOpt_neg, po_isOp_at (.fin L2) (.inc c) 0 _ (x := .inl pj)
          (by simp)]
        refine ⟨⟨pj, rd.tidx j, rd.assign j, rfl, hjop,
          by rw [DataWord.eventAt_fin]; exact hL2_hist j⟩, ?_⟩
        rw [realizeOpt_ex]; rintro ⟨m1, hm1⟩
        rw [realizeOpt_conj] at hm1
        obtain ⟨u, ku, pu, rfl, hkuop, hu_ev⟩ :=
          (po_isOp_at (.fin L2) (.dec c) 1 _ (x := m1) (by simp)).mp hm1.2
        have hsim := (realize_fSim_at_gen (.fin L2) _ (x := .inl pj) (y := .inl u)
          (by simp) (by simp)).mp hm1.1
        rw [DataWord.domProc_inl, DataWord.domProc_inl, DataWord.eventAt_fin, hu_ev] at hsim
        dsimp only [pj] at hsim; rw [hL2_hist j] at hsim
        simp only [Event.proc_inl_inl, Sum.inl.injEq] at hsim
        dsimp only [DataWord.pos_fin] at u
        rw [DataWord.eventAt_fin] at hu_ev
        have hu_lt : u.val < 3 * (r' + 1) := by
          by_contra hge
          have huc : u.val = 3 * (r' + 1) ∨ u.val = 3 * (r' + 1) + 1 ∨
              u.val = 3 * (r' + 1) + 2 := by
            have := u.isLt; simp [L2, extra2, rd.hlen] at this; omega
          rcases huc with h0 | h1 | h2
          · simp only [h0, hL2_s1, Sum.inl.injEq, Prod.mk.injEq] at hu_ev
            have h1' := congrArg Fin.val hu_ev.1; have h2' := rd.hqlt ⟨r' + 1, by omega⟩
            dsimp only at h1'; omega
          · simp only [h1, hL2_s2, ha2_eq, Sum.inl.injEq, Prod.mk.injEq] at hu_ev
            have hkeq : k_new.val = ku.val := by
              have := congrArg Fin.val hu_ev.1; dsimp only at this; omega
            have htr_eq : M.trans[k_new.val] = M.trans[ku.val] := by congr 1
            rw [htr_eq, hkuop] at hkop; cases hkop
          · have : L2[u.val] = .inr koEv := by simp [L2, extra2, h2, rd.hlen]
            rw [this] at hu_ev; cases hu_ev
        have hu_hist : L2[u.val] = rd.hist[u.val]'(by rw [rd.hlen]; exact hu_lt) := by
          dsimp only [L2, extra2]; rw [List.getElem_append_left (by simp [rd.hlen]; omega),
            List.getElem_append_left (by rw [rd.hlen]; exact hu_lt)]
        rw [hu_hist] at hu_ev
        obtain ⟨h1', h2', h3'⟩ := rd.hevs ⟨u.val / 3, by omega⟩
        have hm : u.val % 3 = 0 ∨ u.val % 3 = 1 ∨ u.val % 3 = 2 := by omega
        rcases hm with hm | hm | hm
        · obtain ⟨_, hp⟩ := h1'; have : 3 * (u.val / 3) = u.val := by omega
          simp only [this] at hp; rw [hp] at hu_ev
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_ev
          have h1'' := congrArg Fin.val hu_ev.1; have h2'' := rd.hqlt ⟨u.val / 3, by omega⟩
          dsimp only at h1''; omega
        · have : 3 * (u.val / 3) + 1 = u.val := by omega
          simp only [this] at h2'; rw [h2'] at hu_ev
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hu_ev
          have hkeq : (rd.tidx ⟨u.val / 3, by omega⟩).val = ku.val := by
            have := congrArg Fin.val hu_ev.1; dsimp only at this; omega
          have hpeq : rd.assign ⟨u.val / 3, by omega⟩ = pu := hu_ev.2
          exact hno ⟨⟨u.val / 3, by omega⟩,
            (congrArg MinskyTrans.op (by congr 1)).trans hkuop, hpeq.trans hsim.symm⟩
        · obtain ⟨_, hp⟩ := h3'; have : 3 * (u.val / 3) + 2 = u.val := by omega
          simp only [this] at hp; rw [hp] at hu_ev; cases hu_ev
  -- 7. Package `RoundData (r + 1)` by appending `[s1, s2, okEv]`!
  let hist' := rd.hist ++ [.inl (a1, .inl p1), .inl (a2, .inl p2), .inr okEv]
  have hpc' : PrefixCompatible σ hist' := by
    have : hist' = (rd.hist ++ extra2) ++ [.inr okEv] := by simp [hist', extra2]
    rw [this]; exact prefixCompatible_append_inr hpc2 okEv
  let qs' : Fin (r + 2) → ℕ := fun i =>
    if h : i.val < r + 1 then rd.qs ⟨i.val, h⟩ else M.trans[k_new.val].dst
  let tidx' : Fin (r + 1) → Fin M.trans.length := fun i =>
    if h : i.val < r then rd.tidx ⟨i.val, h⟩ else k_new
  let assign' : Fin (r + 1) → Fin nS := fun i =>
    if h : i.val < r then rd.assign ⟨i.val, h⟩ else p2
  refine ⟨⟨hist', qs', tidx', assign', by simp [hist', rd.hlen]; omega,
    hpc', ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by dsimp [hist']; rw [List.take_append_of_le_length (by rw [rd.hlen]), ← rd.hlen,
      List.take_length]⟩
  · simp only [qs', Nat.zero_lt_succ, ↓reduceDIte, rd.hq0]
  · intro i; dsimp only [qs']; split_ifs with h
    · exact rd.hqlt ⟨i.val, h⟩
    · exact (hM.2.2.2 M.trans[k_new.val] (List.getElem_mem _)).2.1
  · intro i; dsimp only [tidx', qs']
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceDIte, show i.val < r + 1 by omega]; exact rd.hsrc ⟨i.val, hi⟩
    · have hieq : i.val = r := by omega
      simp only [hi, ↓reduceDIte, show i.val < r + 1 by omega]
      convert hsrc_new using 2; exact Fin.ext hieq
  · intro i; dsimp only [tidx', qs']
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceDIte, show i.val + 1 < r + 1 by omega]; exact rd.hdst ⟨i.val, hi⟩
    · have hieq : i.val = r := by omega
      simp only [hi, ↓reduceDIte, show ¬ i.val + 1 < r + 1 by omega]
  · -- `ValidProcessSchedule` for `r + 1`!
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c i j hi hj heq
      simp only [List.getElem_map, List.getElem_finRange] at hi hj
      dsimp only [tidx', assign', Fin.cast] at hi hj heq
      by_cases hilt : i.val < r <;> by_cases hjlt : j.val < r
      · simp only [hilt, hjlt, ↓reduceDIte] at hi hj heq
        have hfe := rd.hsched.1 c ⟨i.val, by simp; omega⟩ ⟨j.val, by simp; omega⟩
          (by simpa using hi) (by simpa using hj) heq
        exact Fin.ext (by simpa using congrArg Fin.val hfe)
      · simp only [hilt, hjlt, ↓reduceDIte] at hi hj heq
        exact False.elim (hno_dbl (.inc c) (by cases c <;> simp) hj ⟨i.val, hilt⟩ hi heq)
      · simp only [hilt, hjlt, ↓reduceDIte] at hi hj heq
        exact False.elim (hno_dbl (.inc c) (by cases c <;> simp) hi ⟨j.val, hjlt⟩ hj heq.symm)
      · have : i.val < r + 1 := by simpa using i.isLt
        have : j.val < r + 1 := by simpa using j.isLt
        exact Fin.ext (by omega)
    · intro c i j hi hj heq
      simp only [List.getElem_map, List.getElem_finRange] at hi hj
      dsimp only [tidx', assign', Fin.cast] at hi hj heq
      by_cases hilt : i.val < r <;> by_cases hjlt : j.val < r
      · simp only [hilt, hjlt, ↓reduceDIte] at hi hj heq
        have hfe := rd.hsched.2.1 c ⟨i.val, by simp; omega⟩ ⟨j.val, by simp; omega⟩
          (by simpa using hi) (by simpa using hj) heq
        exact Fin.ext (by simpa using congrArg Fin.val hfe)
      · simp only [hilt, hjlt, ↓reduceDIte] at hi hj heq
        exact False.elim (hno_dbl (.dec c) (by cases c <;> simp) hj ⟨i.val, hilt⟩ hi heq)
      · simp only [hilt, hjlt, ↓reduceDIte] at hi hj heq
        exact False.elim (hno_dbl (.dec c) (by cases c <;> simp) hi ⟨j.val, hjlt⟩ hj heq.symm)
      · have : i.val < r + 1 := by simpa using i.isLt
        have : j.val < r + 1 := by simpa using j.isLt
        exact Fin.ext (by omega)
    · intro c i hi
      simp only [List.getElem_map, List.getElem_finRange] at hi
      dsimp only [tidx', Fin.cast] at hi
      by_cases hilt : i.val < r
      · simp only [hilt, ↓reduceDIte] at hi
        obtain ⟨j, hjlt, hjop, hja⟩ :=
          rd.hsched.2.2.1 c ⟨i.val, by simp; omega⟩ (by simpa using hi)
        have hjr : j.val < r := by simpa using j.isLt
        refine ⟨⟨j.val, by simp; omega⟩, hjlt, ?_, ?_⟩
        · simp only [List.getElem_map, List.getElem_finRange]; dsimp only [tidx', Fin.cast]
          simp only [hjr, ↓reduceDIte]; simpa using hjop
        · dsimp only [assign']; simp only [hjr, hilt, ↓reduceDIte]; exact hja
      · simp only [hilt, ↓reduceDIte] at hi
        obtain ⟨j, hjop, hja⟩ := hdec_has_inc c hi
        have hir : i.val = r := by have := i.isLt; simp at this; omega
        refine ⟨⟨j.val, by simp; omega⟩, by dsimp only; omega, ?_, ?_⟩
        · simp only [List.getElem_map, List.getElem_finRange]; dsimp only [tidx', Fin.cast]
          simp only [j.isLt, ↓reduceDIte]; exact hjop
        · dsimp only [assign']; simp only [j.isLt, hilt, ↓reduceDIte]; exact hja
    · intro c i hi j hji hjop
      simp only [List.getElem_map, List.getElem_finRange] at hi hjop
      dsimp only [tidx', Fin.cast] at hi hjop
      by_cases hilt : i.val < r
      · have hjr : j.val < r := by omega
        simp only [hilt, hjr, ↓reduceDIte] at hi hjop
        obtain ⟨m, hmi, hmop, hma⟩ :=
          rd.hsched.2.2.2 c ⟨i.val, by simp; omega⟩ (by simpa using hi)
            ⟨j.val, by simp; omega⟩ hji (by simpa using hjop)
        have hmr : m.val < r := by simpa using m.isLt
        refine ⟨⟨m.val, by simp; omega⟩, hmi, ?_, ?_⟩
        · simp only [List.getElem_map, List.getElem_finRange]; dsimp only [tidx', Fin.cast]
          simp only [hmr, ↓reduceDIte]; simpa using hmop
        · dsimp only [assign']; simp only [hmr, hjr, ↓reduceDIte]; exact hma
      · have hir : i.val = r := by have := i.isLt; simp at this; omega
        have hjr : j.val < r := by omega
        simp only [hilt, hjr, ↓reduceDIte] at hi hjop
        obtain ⟨m, hmop, hma⟩ := hzero_ok c hi ⟨j.val, hjr⟩ hjop
        refine ⟨⟨m.val, by simp; omega⟩, by dsimp only; omega, ?_, ?_⟩
        · simp only [List.getElem_map, List.getElem_finRange]; dsimp only [tidx', Fin.cast]
          simp only [m.isLt, ↓reduceDIte]; exact hmop
        · dsimp only [assign']; simp only [m.isLt, hjr, ↓reduceDIte]; exact hma
  · -- `hevs` for `r + 1`!
    intro i
    by_cases hi : i.val < r
    · obtain ⟨⟨p0, h0⟩, h1', ⟨pE', h2'⟩⟩ := rd.hevs ⟨i.val, hi⟩
      have hget : ∀ j (hj : j < 3 * r), hist'[j]'(by simp [hist', rd.hlen]; omega) =
          rd.hist[j]'(by rw [rd.hlen]; exact hj) := fun j hj =>
        List.getElem_append_left (by rw [rd.hlen]; exact hj)
      refine ⟨⟨p0, ?_⟩, ?_, ⟨pE', ?_⟩⟩
      · rw [hget _ (by omega)]
        simp only [qs', show i.val < r + 1 by omega, ↓reduceDIte]; exact h0
      · rw [hget _ (by omega)]; simp only [tidx', assign', hi, ↓reduceDIte]; exact h1'
      · rw [hget _ (by omega)]; exact h2'
    · have hieq : i.val = r := by omega
      refine ⟨⟨p1, ?_⟩, ?_, ⟨pE, ?_⟩⟩
      · simp only [hist', hieq, List.getElem_append_right (by rw [rd.hlen]), rd.hlen,
          Nat.sub_self, List.getElem_cons_zero, qs', show r < r + 1 by omega, ↓reduceDIte]
        congr 2; exact Fin.ext ha1_eq
      · dsimp only [hist', tidx', assign']
        simp only [hieq, show ¬ r < r by omega, ↓reduceDIte]
        rw [List.getElem_append_right (by rw [rd.hlen]; omega)]
        simp only [rd.hlen, Nat.add_sub_cancel_left, List.getElem_cons_succ,
          List.getElem_cons_zero]
        congr 2
      · simp [hist', hieq, rd.hlen, okEv]

private lemma partOrd_reverse (M : MinskyMachine) (hM : M.Valid) {nS nE : ℕ}
    (hwin : HasPartWin (M.numStates + M.trans.length) 2 nS nE (phiPartOrd M)) :
    M.Halts := by
  classical
  rw [MinskyMachine.valid_iff] at hM
  rw [hasPartWin_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  rw [isWinning_iff] at hσ
  obtain ⟨w0, hcomp0, hfair0, _⟩ := extendPureSys σ [] (prefixCompatible_nil σ)
  have hsat0 := hσ w0 hcomp0 hfair0
  rw [DataWord.models_iff, phiPartOrd_eq, realizeOpt_conj] at hsat0
  have hnE : 0 < nE := (realize_hasEnvProc_gen w0).mp ((DataWord.models_iff _ _).mpr hsat0.1)
  let pE : Fin nE := ⟨0, hnE⟩
  by_contra hNoHalt
  have hstep_round := @partOrd_step_round M hM hNoHalt nS nE σ hσ pE
  let rd0 : RoundData M nS nE σ 0 :=
    ⟨[], fun _ => M.initState, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl,
     prefixCompatible_nil σ, rfl, fun _ => hM.1, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
     ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,
      fun _ i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  let R : ∀ r, RoundData M nS nE σ r :=
    Nat.rec rd0 (fun r rd => Classical.choose (hstep_round r rd))
  have hR_take : ∀ r, (R (r + 1)).hist.take (3 * r) = (R r).hist := fun r =>
    Classical.choose_spec (hstep_round r (R r))
  have hR_sub : ∀ r₁ r₂ (hle : r₁ ≤ r₂) i (hi : i < 3 * r₁),
      (R r₂).hist[i]'(by rw [(R r₂).hlen]; omega) =
        (R r₁).hist[i]'(by rw [(R r₁).hlen]; omega) := by
    intro r₁ r₂ hle
    induction r₂, hle using Nat.le_induction with
    | base => intro _ _; rfl
    | succ r₂ hle ih =>
      intro i hi
      have h1 : ((R (r₂ + 1)).hist.take (3 * r₂))[i]'(by rw [hR_take, (R r₂).hlen]; omega) =
          (R r₂).hist[i]'(by rw [(R r₂).hlen]; omega) := by simp [hR_take]
      rw [List.getElem_take] at h1
      exact h1.trans (ih i hi)
  let f : ℕ → Event (M.numStates + M.trans.length) 2 nS nE 0 := fun i =>
    (R (i + 1)).hist[i]'(by rw [(R (i + 1)).hlen]; omega)
  have hf_eq : ∀ r i (hi : i < 3 * r), f i = (R r).hist[i]'(by rw [(R r).hlen]; omega) := by
    intro r i hi
    by_cases hle : i + 1 ≤ r
    · exact (hR_sub (i + 1) r hle i (by omega)).symm
    · exact hR_sub r (i + 1) (by omega) i hi
  have hcomp_inf : Compatible σ (.inf f) := by
    rw [compatible_inf_iff]; intro i s hfi
    have htake : (List.range i).map f = (R (i + 1)).hist.take i := by
      refine List.ext_getElem (by simp [(R (i + 1)).hlen]; omega) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      exact hf_eq (i + 1) j (by simp at hj1; omega)
    rw [htake]; exact (R (i + 1)).hpc ⟨i, by rw [(R (i + 1)).hlen]; omega⟩ s hfi
  have hsys_3r : ∀ r, (f (3 * r)).isLeft := fun r => by
    rw [hf_eq (r + 1) (3 * r) (by omega)]
    obtain ⟨p0, hp0⟩ := ((R (r + 1)).hevs ⟨r, by omega⟩).1; simp [hp0]
  have hfair_inf : Fair σ (.inf f) :=
    fair_inf_iff.mpr fun _ N => ⟨3 * N, by omega, hsys_3r N⟩
  -- `.inf f` must satisfy `phiPartOrd M`, yet all 6 disjuncts fail!
  have hsat_inf := hσ (.inf f) hcomp_inf hfair_inf
  rw [DataWord.models_iff, phiPartOrd_eq, realizeOpt_conj] at hsat_inf
  simp only [realizeOpt_bigDisj, List.mem_cons, List.not_mem_nil, or_false] at hsat_inf
  obtain ⟨φ, hφ, hsat⟩ := hsat_inf.2
  have hnoKo_inf : ¬ realizeOpt (DataWord.inf f).interp poHasKoE (fun _ => none) := by
    rw [poHasKoE_eq, realizeOpt_ex]; rintro ⟨m0, hm0⟩
    obtain ⟨j, aj, pj, rfl, hj_ev, ha1⟩ :=
      (po_fActE_at (.inf f) 1 0 _ (x := m0) (by simp)).mp hm0
    dsimp only [DataWord.pos_inf] at j
    rw [DataWord.eventAt_inf, hf_eq (j + 1) j (by omega)] at hj_ev
    obtain ⟨h1, h2, h3⟩ := (R (j + 1)).hevs ⟨j / 3, by omega⟩
    have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · obtain ⟨_, hp⟩ := h1; have : 3 * (j / 3) = j := by omega
      simp only [this] at hp; rw [hp] at hj_ev; cases hj_ev
    · have : 3 * (j / 3) + 1 = j := by omega
      simp only [this] at h2; rw [h2] at hj_ev; cases hj_ev
    · obtain ⟨_, hp⟩ := h3; have : 3 * (j / 3) + 2 = j := by omega
      simp only [this] at hp; rw [hp] at hj_ev; simp only [Sum.inr.injEq, Prod.mk.injEq] at hj_ev
      have := congrArg Fin.val hj_ev.1; dsimp only at this; omega
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [poEnvFirst_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, po_isFirst_0 (.inf f) _ (x := m0) (by simp),
      po_isEnv_at (.inf f) 0 _ (x := m0) (by simp)] at hm0
    obtain ⟨⟨i0, rfl, hi0⟩, ⟨i0', hi0', hR⟩⟩ := hm0; cases hi0'
    dsimp only [DataWord.pos_inf] at i0
    simp only [DataWord.posIdx_inf] at hi0; subst hi0
    have hL := hsys_3r 0; rw [DataWord.eventAt_inf] at hR
    cases h : f 0 <;> simp [h] at hL hR
  · rw [poEnvEarlyOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all] at hm0
    obtain ⟨i0, rfl, _⟩ := (po_isSys_at (.inf f) 0 _ (x := m0) (by simp)).mp hm0.1.1
    dsimp only [DataWord.pos_inf] at i0
    let jnx : ℕ := 3 * (i0 + 1)
    have hnot := hm0.1.2 (.inl jnx)
    rw [realizeOpt_imp, realizeOpt_neg] at hnot
    exact hnot ((realize_fLt_at_gen (.inf f) _ (x := .inl i0) (y := .inl jnx)
        (by simp) (by simp)).mpr
        ⟨i0, jnx, rfl, rfl, by rw [DataWord.posIdx_inf, DataWord.posIdx_inf]; omega⟩)
      ((po_isSys_at (.inf f) 1 _ (x := .inl jnx) (by simp)).mpr
        ⟨jnx, rfl, by rw [DataWord.eventAt_inf]; exact hsys_3r (i0 + 1)⟩)
  · rw [poEnvDoubleOk_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj, poLastSys_eq, realizeOpt_conj, realizeOpt_all] at hm0
    obtain ⟨i0, rfl, _⟩ := (po_isSys_at (.inf f) 0 _ (x := m0) (by simp)).mp hm0.1.1
    dsimp only [DataWord.pos_inf] at i0
    let jnx : ℕ := 3 * (i0 + 1)
    have hnot := hm0.1.2 (.inl jnx)
    rw [realizeOpt_imp, realizeOpt_neg] at hnot
    exact hnot ((realize_fLt_at_gen (.inf f) _ (x := .inl i0) (y := .inl jnx)
        (by simp) (by simp)).mpr
        ⟨i0, jnx, rfl, rfl, by rw [DataWord.posIdx_inf, DataWord.posIdx_inf]; omega⟩)
      ((po_isSys_at (.inf f) 1 _ (x := .inl jnx) (by simp)).mpr
        ⟨jnx, rfl, by rw [DataWord.eventAt_inf]; exact hsys_3r (i0 + 1)⟩)
  · rw [poEnvAfterKo_eq, realizeOpt_ex] at hsat; obtain ⟨m0, hm0⟩ := hsat
    rw [realizeOpt_conj] at hm0
    exact hnoKo_inf (by rw [poHasKoE_eq, realizeOpt_ex]; exact ⟨m0, hm0.1⟩)
  · rw [realizeOpt_conj, realizeOpt_disj] at hsat
    rcases hsat.2 with hblk | hhlt
    · rw [poEnvBlocked_eq, realizeOpt_ex] at hblk; obtain ⟨m0, hm0⟩ := hblk
      rw [realizeOpt_conj, po_isLast_0 (.inf f) _ (x := m0) (by simp)] at hm0
      obtain ⟨⟨_, h, _⟩, _⟩ := hm0; cases h
    · rw [poEndsInHalt_eq, realizeOpt_ex] at hhlt; obtain ⟨m0, hm0⟩ := hhlt
      rw [realizeOpt_conj, po_isLast_0 (.inf f) _ (x := m0) (by simp)] at hm0
      obtain ⟨⟨_, h, _⟩, _⟩ := hm0; cases h
  · rw [realizeOpt_conj] at hsat; exact hnoKo_inf hsat.1

/-! ### Main theorem -/

public section

/-- **Theorem 3** (`th:twoeqord`, `main.tex:668-671`): `PartSynth(FO^2[~, <])` is undecidable. -/
theorem theorem_partSynth_FOtwoeqord_undecidable :
    ¬ ComputablePred (PartSynth IsFOtwoeqord) := by
  refine not_computablePred_of_valid_minsky_reduction primrec_redPartOrd fun M hM => ?_
  rw [partSynth_iff]
  constructor
  · intro hH
    exact ⟨redPartOrd_isFOtwoeqord M hM, partOrd_forward M hM hH⟩
  · rintro ⟨_, nS, nE, hwin⟩
    exact partOrd_reverse M hM hwin

end

end Papers.arxiv_2307_04499
