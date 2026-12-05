module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.PathSurgery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Claims and Lemmas (Claims 1, 2, 5 and Lemmas 3.1, 3.2)

This module proves the foundational claims and lemmas from Sections 2 and 4 of
Geva–Katz–Mitchell–Packer (`arXiv:2302.06776`, `main.tex`).

## Main results

* `ProblemInstance.exists_minLinkTour`: Every instance admits a minimum-link $C$-oriented tour.
* `ProblemInstance.claim1_exists_minLinkTour_prefix_le` and
  `ProblemInstance.exists_minLinkTour_all_prefixes_le`: Claim 1 (`main.tex:147-150`,
  ).
* `ProblemInstance.claim2_minLinkDist_bounds`: Claim 2 (`main.tex:153-156`, ).
* `ProblemInstance.lemma3_1_reachable_turn`: Lemma 3.1 (`main.tex:207-210`,
  ).
* `lemma3_2_pt_disjoint` and `ProblemInstance.lemma3_2`: Lemma 3.2 (`main.tex:218-221`,
  ).
* `ProblemInstance.claim5_exists_path_len_add_three`: Claim 5 (`main.tex:555-558`,
  ).
-/

public section

namespace Papers.arxiv_2302_06776

namespace ProblemInstance

variable {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)

/-- Every `ProblemInstance` admits a minimum-link `C`-oriented tour of `E` from `s` to `t`. -/
public theorem exists_minLinkTour :
    ∃ π : COrientedPath C, π.IsMinLinkTour inst.s inst.t inst.segs := by
  obtain ⟨p, hp, π, hstart, hend, hlen, hvis⟩ := inst.exists_minLinkDist_path (i := n + 1) le_rfl
  rw [extSeg_last_toSet, Set.mem_singleton_iff] at hp
  rw [COrientedPath.visitsInOrder_iff] at hvis
  have hvis_n : π.VisitsInOrder inst.segs := by
    rw [COrientedPath.visitsInOrder_iff]
    obtain ⟨pos, hm, hmem⟩ := hvis
    refine ⟨fun j ↦ pos ⟨j.1, by omega⟩, fun i j hij ↦ hm ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij,
      fun j ↦ ?_⟩
    have hj := hmem ⟨j.1, by omega⟩
    have hseg : inst.prefixSegs (n + 1) le_rfl ⟨j.1, by omega⟩ = inst.segs j := by
      rw [prefixSegs_apply, extSeg_succ_cast]
    rwa [hseg] at hj
  refine ⟨π, (COrientedPath.isMinLinkTour_iff _ _ _ _).2
    ⟨(COrientedPath.isTour_iff _ _ _ _).2 ⟨hstart, hend.trans hp, hvis_n⟩, fun π' hπ' ↦ ?_⟩⟩
  rw [COrientedPath.isTour_iff] at hπ'
  rw [hlen]
  apply inst.minLinkDist_le_of_path le_rfl π' hπ'.1 (by rw [extSeg_last_toSet, hπ'.2.1]; rfl)
  rw [COrientedPath.visitsInOrder_iff]
  obtain ⟨pos', hm', hmem'⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hπ'.2.2
  refine ⟨fun j ↦ if hj : j.1 < n then pos' ⟨j.1, hj⟩ else π'.endPos, ?_, ?_⟩
  · intro i j hij
    dsimp only; split_ifs with hi hj hj
    · exact hm' ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · exact COrientedPath.PathPos.le_endPos _
    · exfalso; have : i.1 ≤ j.1 := hij; omega
    · exact COrientedPath.PathPos.le_refl _
  · intro j
    dsimp only; split_ifs with hj
    · have hseg : inst.prefixSegs (n + 1) le_rfl j = inst.segs ⟨j.1, hj⟩ := by
        rw [prefixSegs_apply]
        exact inst.extSeg_succ_cast ⟨j.1, hj⟩
      rw [hseg]; exact hmem' ⟨j.1, hj⟩
    · have hj_eq : j.1 = n := by omega
      have hseg : inst.prefixSegs (n + 1) le_rfl j = inst.extSeg ⟨n + 1, by omega⟩ := by
        rw [prefixSegs_apply]; congr 1; ext; dsimp; omega
      rw [hseg, extSeg_last_toSet, COrientedPath.evalPos_endPos, hπ'.2.1]
      exact Set.mem_singleton _

/-- **Claim 2** (`main.tex:153-156`, ):
For `1 ≤ i ≤ n + 1` (in particular `1 ≤ i ≤ n`), `l(e_{i-1}) ≤ l(e_i) ≤ l(e_{i-1}) + 2`,
where `l(e_0) = 0`. -/
public theorem claim2_minLinkDist_bounds {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) :
    inst.minLinkDist (i - 1) (by omega) ≤ inst.minLinkDist i hi2 ∧
    inst.minLinkDist i hi2 ≤ inst.minLinkDist (i - 1) (by omega) + 2 := by
  constructor
  · by_cases hi_eq : i = 1
    · subst hi_eq; simp [minLinkDist_zero]
    · obtain ⟨_, _, π, hstart, _, hlen, hvis⟩ := inst.exists_minLinkDist_path hi2
      obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis
      let p_prev := pos ⟨i - 2, by omega⟩
      let π_pref := π.takePos p_prev
      have hlen_le : π_pref.length ≤ π.length := by
        by_cases hlt : p_prev.idx < π.links.length
        · rw [π.takePos_length_of_lt p_prev hlt]; change p_prev.idx + 1 ≤ π.links.length; omega
        · dsimp only [π_pref]; rw [π.takePos_eq_self_of_not_lt p_prev hlt]
      have hend_prev : π_pref.endpoint ∈ (inst.extSeg ⟨i - 1, by omega⟩).toSet := by
        rw [π.takePos_endpoint]
        have hm' := hmem ⟨i - 2, by omega⟩
        have hseg : inst.prefixSegs i hi2 ⟨i - 2, by omega⟩ = inst.extSeg ⟨i - 1, by omega⟩ := by
          rw [prefixSegs_apply]; congr 1; ext; dsimp; omega
        rwa [hseg] at hm'
      have hvis_prev : π_pref.VisitsInOrder (inst.prefixSegs (i - 1) (by omega)) := by
        rw [COrientedPath.visitsInOrder_iff]
        have hlift : ∀ j : Fin (i - 1), ∃ q : COrientedPath.PathPos π_pref,
            q.idx = (pos ⟨j.1, by omega⟩).idx ∧ q.param = (pos ⟨j.1, by omega⟩).param ∧
            π_pref.evalPos q = π.evalPos (pos ⟨j.1, by omega⟩) := fun j ↦
          π.exists_liftPos_takePos p_prev (pos ⟨j.1, by omega⟩)
            (hm ⟨j.1, by omega⟩ ⟨i - 2, by omega⟩ (Fin.mk_le_mk.2 (by omega)))
        choose q hqi hqp hqe using hlift
        refine ⟨q, fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_⟩
        · have h12 := (COrientedPath.PathPos.le_iff _ _).1 (hm ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ hj)
          rw [COrientedPath.PathPos.le_iff, hqi j₁, hqi j₂, hqp j₁, hqp j₂]
          exact h12
        · rw [hqe j]
          have hseg : inst.prefixSegs (i - 1) (by omega) j =
              inst.prefixSegs i hi2 ⟨j.1, by omega⟩ := by
            rw [prefixSegs_apply, prefixSegs_apply]
          rw [hseg]; exact hmem ⟨j.1, by omega⟩
      exact _root_.le_trans (inst.minLinkDist_le_of_path (by omega) π_pref
        ((π.takePos_start p_prev).trans hstart) hend_prev hvis_prev) (by omega)
  · obtain ⟨p, _, π, hstart, hend, hlen, hvis⟩ :=
      inst.exists_minLinkDist_path (i := i - 1) (by omega)
    let q := (inst.extSeg ⟨i, by omega⟩).base
    obtain ⟨c₁, c₂, t₁, t₂, hc₁, hc₂, ht₁, ht₂, hq⟩ := C.spans p q
    let l₁ : Link C := ⟨c₁, t₁, hc₁, ht₁⟩
    let l₂ : Link C := ⟨c₂, t₂, hc₂, ht₂⟩
    let π₂ := (π.pushLink l₁).pushLink l₂
    have hlen₂ : π₂.length ≤ π.length + 2 := by
      have h1 := π.pushLink_length_le l₁
      have h2 := (π.pushLink l₁).pushLink_length_le l₂
      exact _root_.le_trans h2 (Nat.add_le_add_right h1 1)
    have hvis₂ : π₂.VisitsInOrder (inst.prefixSegs i hi2) := by
      rw [COrientedPath.visitsInOrder_iff]
      obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1
        ((π.pushLink l₁).pushLink_visitsInOrder l₂ _ (π.pushLink_visitsInOrder l₁ _ hvis))
      refine ⟨fun j ↦ if hj : j.1 < i - 1 then pos ⟨j.1, hj⟩ else π₂.endPos, ?_, ?_⟩
      · intro j₁ j₂ hj
        dsimp only; split_ifs with h1 h2 h2
        · exact hm ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ hj
        · exact COrientedPath.PathPos.le_endPos _
        · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
        · exact COrientedPath.PathPos.le_refl _
      · intro j
        dsimp only; split_ifs with hj
        · have hseg : inst.prefixSegs i hi2 j = inst.prefixSegs (i - 1) (by omega) ⟨j.1, hj⟩ := by
            rw [prefixSegs_apply, prefixSegs_apply]
          rw [hseg]; exact hmem ⟨j.1, hj⟩
        · have hj_eq : j.1 + 1 = i := by omega
          rw [COrientedPath.evalPos_endPos, COrientedPath.pushLink_endpoint,
            COrientedPath.pushLink_endpoint, hend, ← hq]
          have hseg : inst.prefixSegs i hi2 j = inst.extSeg ⟨i, by omega⟩ := by
            rw [prefixSegs_apply]; congr 1; ext; dsimp; omega
          rw [hseg]
          exact (inst.extSeg ⟨i, by omega⟩).base_mem_toSet
    have hle := inst.minLinkDist_le_of_path hi2 π₂
      (by rw [COrientedPath.pushLink_start, COrientedPath.pushLink_start, hstart])
      (by rw [COrientedPath.pushLink_endpoint, COrientedPath.pushLink_endpoint, hend, ← hq]
          exact (inst.extSeg ⟨i, by omega⟩).base_mem_toSet)
      hvis₂
    omega

/-- **Claim 1 (simultaneous strengthened version)** (`main.tex:147-150`, ):
There exists a single minimum-link tour `π` of `E` with visit positions `pos : Fin n → PathPos π`
such that for EVERY `i : Fin n`, the prefix `π.takePos (pos i)` from `s` to `e_{i+1}` has length
at most `l(e_{i+1}) + 1` (i.e., corresponds to an interval in `I(e_{i+1}) ∪ I^+(e_{i+1})`). -/
public theorem exists_minLinkTour_all_prefixes_le :
    ∃ (π : COrientedPath C) (pos : Fin n → COrientedPath.PathPos π),
      π.IsMinLinkTour inst.s inst.t inst.segs ∧
      (∀ i j : Fin n, i ≤ j → COrientedPath.PathPos.le (pos i) (pos j)) ∧
      (∀ i : Fin n, π.evalPos (pos i) ∈ (inst.segs i).toSet) ∧
      ∀ i : Fin n, (π.takePos (pos i)).length ≤ inst.minLinkDist (i.1 + 1) (by omega) + 1 := by
  suffices h : ∀ k : ℕ, k ≤ n →
      ∃ (π : COrientedPath C) (pos : Fin n → COrientedPath.PathPos π),
        π.IsMinLinkTour inst.s inst.t inst.segs ∧
        (∀ i j : Fin n, i ≤ j → COrientedPath.PathPos.le (pos i) (pos j)) ∧
        (∀ i : Fin n, π.evalPos (pos i) ∈ (inst.segs i).toSet) ∧
        ∀ i : Fin n, k ≤ i.1 →
          (π.takePos (pos i)).length ≤ inst.minLinkDist (i.1 + 1) (by omega) + 1 by
    obtain ⟨π, pos, hmin, hmono, hmem, hbd⟩ := h 0 (Nat.zero_le n)
    exact ⟨π, pos, hmin, hmono, hmem, fun i ↦ hbd i (Nat.zero_le _)⟩
  intro k hk
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n - k = d := ⟨n - k, rfl⟩
  induction d generalizing k with
  | zero =>
    obtain ⟨π, hmin⟩ := inst.exists_minLinkTour
    have htour := ((COrientedPath.isMinLinkTour_iff _ _ _ _).1 hmin).1
    obtain ⟨pos, hmono, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1
      ((COrientedPath.isTour_iff _ _ _ _).1 htour).2.2
    exact ⟨π, pos, hmin, hmono, hmem, fun i hi ↦ by omega⟩
  | succ d ih =>
    obtain ⟨π, pos, hmin, hmono, hmem, hbd⟩ := ih (k + 1) (by omega) (by omega)
    have hmin_un := (COrientedPath.isMinLinkTour_iff _ _ _ _).1 hmin
    have htour_un := (COrientedPath.isTour_iff _ _ _ _).1 hmin_un.1
    let ik : Fin n := ⟨k, by omega⟩
    by_cases hok : (π.takePos (pos ik)).length ≤ inst.minLinkDist (k + 1) (by omega) + 1
    · refine ⟨π, pos, hmin, hmono, hmem, fun i hi ↦ ?_⟩
      rcases eq_or_lt_of_le hi with heq | hlt
      · have : i = ik := Fin.ext heq.symm
        subst this; exact hok
      · exact hbd i (by omega)
    · have hge2 : inst.minLinkDist (k + 1) (by omega) + 2 ≤ (π.takePos (pos ik)).length := by omega
      have hpos_lt : (pos ik).idx < π.links.length := by
        rcases (pos ik).idx_bound with hlt | ⟨h0, _⟩
        · exact hlt
        · have hnot : ¬ (pos ik).idx < π.links.length := by
            change π.links.length = 0 at h0; omega
          have htp := π.takePos_eq_self_of_not_lt (pos ik) hnot
          rw [htp] at hge2; omega
      have htake_len : (π.takePos (pos ik)).length = (pos ik).idx + 1 :=
        π.takePos_length_of_lt (pos ik) hpos_lt
      obtain ⟨p', hp', πk, hk_start, hk_end, hk_len, hk_vis⟩ :=
        inst.exists_minLinkDist_path (i := k + 1) (by omega)
      have hp'_seg : p' ∈ (inst.segs ik).toSet := by
        rwa [inst.extSeg_succ_cast ik] at hp'
      have hp_seg : π.evalPos (pos ik) ∈ (inst.segs ik).toSet := hmem ik
      let step := segStepPath (inst.segs ik) hp'_seg hp_seg
      have ⟨hstep_s, hstep_e, hstep_l⟩ := segStepPath_spec (inst.segs ik) hp'_seg hp_seg
      let π_pref := πk.concat step
      have hpref_start : π_pref.start = inst.s := (πk.concat_start step).trans hk_start
      have hpref_end : π_pref.endpoint = π.evalPos (pos ik) :=
        (πk.concat_endpoint step (hstep_s.trans hk_end.symm)).trans hstep_e
      have hpref_len : π_pref.length ≤ inst.minLinkDist (k + 1) (by omega) + 1 := by
        have h1 := πk.concat_length_le step
        change π_pref.length ≤ πk.length + step.length at h1
        change step.length = 1 at hstep_l
        omega
      let π_suf := π.dropPos (pos ik)
      have hsuf_start : π_suf.start = π_pref.endpoint :=
        (π.dropPos_start (pos ik)).trans hpref_end.symm
      have hsuf_end : π_suf.endpoint = inst.t :=
        (π.dropPos_endpoint (pos ik)).trans htour_un.2.1
      have hsuf_len : π_suf.length = π.length - (pos ik).idx :=
        π.dropPos_length_of_lt (pos ik) hpos_lt
      let π' := π_pref.concat π_suf
      have hπ'_start : π'.start = inst.s := (π_pref.concat_start π_suf).trans hpref_start
      have hπ'_end : π'.endpoint = inst.t :=
        (π_pref.concat_endpoint π_suf hsuf_start).trans hsuf_end
      have hπ'_len : π'.length ≤ π.length := by
        have h1 := π_pref.concat_length_le π_suf
        change π'.length ≤ π_pref.length + π_suf.length at h1
        change (pos ik).idx < π.length at hpos_lt
        omega
      obtain ⟨pos_k, hm_k, hmem_k⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hk_vis
      have hlift_k : ∀ j : Fin (k + 1), ∃ q : COrientedPath.PathPos π_pref,
          q.idx = (pos_k j).idx ∧ q.param = (pos_k j).param ∧
          π_pref.evalPos q = πk.evalPos (pos_k j) := fun j ↦
        πk.exists_liftPos_concat_left step (pos_k j)
      choose qk hqk_i hqk_p hqk_e using hlift_k
      have hlift_pref : ∀ q : COrientedPath.PathPos π_pref, ∃ q' : COrientedPath.PathPos π',
          q'.idx = q.idx ∧ q'.param = q.param ∧ π'.evalPos q' = π_pref.evalPos q := fun q ↦
        π_pref.exists_liftPos_concat_left π_suf q
      choose lpref hlpref_i hlpref_p hlpref_e using hlift_pref
      obtain ⟨lift_drop, hld_mono, hld_idx, hld_eval⟩ := π.exists_liftPos_dropPos (pos ik)
      obtain ⟨lift_suf, hls_mono, hls_dom, hls_idx, hls_eval⟩ :=
        π_pref.exists_liftPos_concat_right π_suf hsuf_start
      let pos' : Fin n → COrientedPath.PathPos π' := fun i ↦
        if hi : i.1 ≤ k then
          lpref (qk ⟨i.1, by omega⟩)
        else
          lift_suf (lift_drop ⟨pos i, hmono ik i (Fin.mk_le_mk.2 (by omega))⟩)
      have hpos'_mono : ∀ i j : Fin n, i ≤ j → COrientedPath.PathPos.le (pos' i) (pos' j) := by
        intro i j hij
        dsimp only [pos']
        split_ifs with hi hj hj
        · have hm := (COrientedPath.PathPos.le_iff _ _).1
            (hm_k ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)
          rw [COrientedPath.PathPos.le_iff, hlpref_i, hlpref_i, hlpref_p, hlpref_p,
            hqk_i, hqk_i, hqk_p, hqk_p]
          exact hm
        · exact hls_dom (qk ⟨i.1, by omega⟩) (lpref (qk ⟨i.1, by omega⟩))
            (hlpref_i _) (hlpref_p _) _
        · exfalso; have : i.1 ≤ j.1 := hij; omega
        · exact hls_mono _ _ (hld_mono _ _ (hmono i j hij))
      have hpos'_mem : ∀ i : Fin n, π'.evalPos (pos' i) ∈ (inst.segs i).toSet := by
        intro i
        dsimp only [pos']
        split_ifs with hi
        · rw [hlpref_e, hqk_e]
          have hm := hmem_k ⟨i.1, by omega⟩
          have hseg : inst.prefixSegs (k + 1) (by omega) ⟨i.1, by omega⟩ = inst.segs i := by
            rw [prefixSegs_apply, inst.extSeg_succ_cast i]
          rwa [hseg] at hm
        · rw [hls_eval, hld_eval]
          exact hmem i
      have hmin' : π'.IsMinLinkTour inst.s inst.t inst.segs :=
        (COrientedPath.isMinLinkTour_iff _ _ _ _).2
          ⟨(COrientedPath.isTour_iff _ _ _ _).2 ⟨hπ'_start, hπ'_end,
              (COrientedPath.visitsInOrder_iff _ _).2 ⟨pos', hpos'_mono, hpos'_mem⟩⟩,
            fun σ hσ ↦ _root_.le_trans hπ'_len (hmin_un.2 σ hσ)⟩
      refine ⟨π', pos', hmin', hpos'_mono, hpos'_mem, fun i hi ↦ ?_⟩
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hpi : pos' i = lpref (qk ⟨i.1, by omega⟩) := by
          dsimp only [pos']; simp [show i.1 ≤ k by omega]
        rw [hpi]
        by_cases hlt' : (lpref (qk ⟨i.1, by omega⟩)).idx < π'.links.length
        · rw [π'.takePos_length_of_lt _ hlt', hlpref_i]
          rcases (qk ⟨i.1, by omega⟩).idx_bound with hp | ⟨hp0, hpi0⟩
          · change (qk ⟨i.1, by omega⟩).idx < π_pref.length at hp
            have : i.1 = k := heq.symm
            subst this; omega
          · rw [hpi0]; omega
        · have hnil : π'.links.length = 0 := by
            rcases (lpref (qk ⟨i.1, by omega⟩)).idx_bound with h1 | ⟨h0, _⟩
            · exact absurd h1 hlt'
            · exact h0
          rw [π'.takePos_eq_self_of_not_lt _ hlt']
          change π'.links.length ≤ _; omega
      · have hnotle : ¬ (i.1 ≤ k) := by omega
        have hik_le : ik ≤ i := Fin.mk_le_mk.2 (by omega)
        have hpi : pos' i = lift_suf (lift_drop ⟨pos i, hmono ik i hik_le⟩) := by
          dsimp only [pos']; simp [hnotle]
        have hpos_i_ge : (pos ik).idx ≤ (pos i).idx := by
          have h12 := (COrientedPath.PathPos.le_iff _ _).1 (hmono ik i hik_le)
          rcases h12 with h1 | ⟨h1, _⟩ <;> omega
        have hpos_i_lt : (pos i).idx < π.links.length := by
          rcases (pos i).idx_bound with h1 | ⟨h0, _⟩
          · exact h1
          · change π.links.length = 0 at h0; omega
        have hidx_le : (pos' i).idx ≤ (pos i).idx := by
          rw [hpi]
          have h1 := hls_idx (lift_drop ⟨pos i, hmono ik i hik_le⟩)
          have h2 := hld_idx ⟨pos i, hmono ik i hik_le⟩
          dsimp only at h2
          rw [h2] at h1
          change π_pref.links.length ≤ _ at hpref_len
          omega
        have hbd_i := hbd i (by omega)
        rw [π.takePos_length_of_lt (pos i) hpos_i_lt] at hbd_i
        by_cases hlt' : (pos' i).idx < π'.links.length
        · rw [π'.takePos_length_of_lt (pos' i) hlt']; omega
        · have hnil : π'.links.length = 0 := by
            rcases (pos' i).idx_bound with h1 | ⟨h0, _⟩
            · exact absurd h1 hlt'
            · exact h0
          rw [π'.takePos_eq_self_of_not_lt (pos' i) hlt']
          change π'.links.length ≤ _; omega

/-- **Claim 1** (`main.tex:147-150`, ):
For each `1 ≤ i ≤ n`, there exists a minimum-link tour `π` of `E` whose prefix from `s` to its
visit point on `e_i` has length `l(e_i)` or `l(e_i) + 1` (corresponding to `I(e_i) ∪ I^+(e_i)`). -/
public theorem claim1_exists_minLinkTour_prefix_le (i : Fin n) :
    ∃ (π : COrientedPath C) (pos : Fin n → COrientedPath.PathPos π),
      π.IsMinLinkTour inst.s inst.t inst.segs ∧
      (∀ a b : Fin n, a ≤ b → COrientedPath.PathPos.le (pos a) (pos b)) ∧
      (∀ a : Fin n, π.evalPos (pos a) ∈ (inst.segs a).toSet) ∧
      (π.takePos (pos i)).length ≤ inst.minLinkDist (i.1 + 1) (by omega) + 1 := by
  obtain ⟨π, pos, hmin, hmono, hmem, hbd⟩ := inst.exists_minLinkTour_all_prefixes_le
  exact ⟨π, pos, hmin, hmono, hmem, hbd i⟩

/-- **Lemma 3.1** (`main.tex:207-210`, ):
Any point `p ∈ e_i` reachable in `l(e_i)` links ending in orientation `c_a` is also reachable in
`l(e_i) + 1` links ending in any orientation `c_j ∈ C \ {c_a}` (making a zero-length turn). -/
public theorem lemma3_1_reachable_turn {i : ℕ} (hi : i ≤ n + 1)
    {c_a c_j : Plane} (hc_j : c_j ∈ C.dirs) (hne : c_j ≠ c_a) :
    inst.reachableSet i hi (inst.minLinkDist i hi) c_a ⊆
      inst.reachableSet i hi (inst.minLinkDist i hi + 1) c_j := by
  intro p hp_mem
  rw [mem_reachableSet_iff] at hp_mem ⊢
  obtain ⟨hp, hreach⟩ := hp_mem
  rw [reachableIn_iff] at hreach ⊢
  obtain ⟨π, hstart, hend, hlen, hvis, hne_π, hlast⟩ := hreach
  refine ⟨hp, ?_⟩
  let turnLink : Link C := ⟨c_j, 0, hc_j, le_rfl⟩
  let π' := π.pushLink turnLink
  refine ⟨π', (π.pushLink_start turnLink).trans hstart,
    by rw [π.pushLink_endpoint, hend]; simp [turnLink], ?_,
    π.pushLink_visitsInOrder turnLink _ hvis, π.pushLink_links_ne_nil turnLink,
    π.pushLink_lastDir turnLink⟩
  rw [π.pushLink_length_of_ne turnLink hne_π (by rw [hlast]; exact hne.symm), hlen]

/-- **Claim 5** (`main.tex:555-558`, ):
For any `1 ≤ i ≤ n`, any point `q ∈ e_{i+1}`, and any orientation `c_j ∈ C`, there exists a
`C`-oriented path of length `l(e_i) + 3` from `s` to `q` visiting `e_1, ..., e_{i+1}` whose last
link has orientation `c_j`. -/
public theorem claim5_exists_path_len_add_three {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n)
    {q : Plane} (hq : q ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet)
    {c_j : Plane} (hc_j : c_j ∈ C.dirs) :
    inst.ReachableIn (i + 1) (by omega) (inst.minLinkDist i (by omega) + 3) q c_j := by
  obtain ⟨p, _, π, hstart, hend, hlen, hvis⟩ := inst.exists_minLinkDist_path (i := i) (by omega)
  have h1le : 1 ≤ inst.minLinkDist i (by omega) :=
    inst.one_le_minLinkDist (fun hn0 ↦ by omega) hi1 (by omega)
  have hne_π : π.links ≠ [] := by
    intro hnil; change π.links.length = _ at hlen; simp [hnil] at hlen; omega
  let c_a := π.lastDir hne_π
  have hc_a : c_a ∈ C.dirs := π.lastDir_mem hne_π
  let v := C.cwNext c_a
  have hv : v ∈ C.dirs := C.cwNext_mem c_a
  have hdet : det2 c_a v ≠ 0 := ne_of_lt (C.det2_cwNext_neg hc_a)
  have hcr := cramer_plane hdet (q - p)
  let α := det2 (q - p) v / det2 c_a v
  let β := det2 c_a (q - p) / det2 c_a v
  have hqp : q = p + α • c_a + β • v := by
    have : q - p = α • c_a + β • v := hcr
    calc q = p + (q - p) := by abel
      _ = p + (α • c_a + β • v) := by rw [this]
      _ = p + α • c_a + β • v := by abel
  let v' : Plane := if 0 ≤ β then v else -v
  let b : ℝ := if 0 ≤ β then β else -β
  have hv'_mem : v' ∈ C.dirs := by
    dsimp only [v']; split_ifs
    · exact hv
    · exact C.neg_mem v hv
  have hb_nonneg : 0 ≤ b := by dsimp only [b]; split_ifs <;> linarith
  have hbv' : b • v' = β • v := by
    dsimp only [v', b]; split_ifs
    · rfl
    · simp
  have hv'_ne_ca : v' ≠ c_a := by
    intro heq
    have h0 : det2 c_a v' = 0 := by rw [heq, det2_self]
    dsimp only [v'] at h0; split_ifs at h0
    · exact hdet h0
    · rw [det2_neg_right, neg_eq_zero] at h0; exact hdet h0
  have hv'_ne_neg_ca : v' ≠ -c_a := by
    intro heq
    have h0 : det2 c_a v' = 0 := by rw [heq, det2_neg_right, det2_self, neg_zero]
    dsimp only [v'] at h0; split_ifs at h0
    · exact hdet h0
    · rw [det2_neg_right, neg_eq_zero] at h0; exact hdet h0
  have finish : ∀ (σ : COrientedPath C),
      σ.start = inst.s → σ.endpoint = q → σ.length = inst.minLinkDist i (by omega) + 3 →
      σ.VisitsInOrder (inst.prefixSegs i (by omega)) →
      (∃ hne : σ.links ≠ [], σ.lastDir hne = c_j) →
      inst.ReachableIn (i + 1) (by omega) (inst.minLinkDist i (by omega) + 3) q c_j := by
    intro σ hs he hl hv ⟨hne_σ, hld_σ⟩
    rw [reachableIn_iff]
    obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hv
    refine ⟨σ, hs, he, hl, (COrientedPath.visitsInOrder_iff _ _).2 ?_, hne_σ, hld_σ⟩
    refine ⟨fun j ↦ if hj : j.1 < i then pos ⟨j.1, hj⟩ else σ.endPos, ?_, ?_⟩
    · intro j₁ j₂ hj
      dsimp only; split_ifs with h1 h2 h2
      · exact hm ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ hj
      · exact COrientedPath.PathPos.le_endPos _
      · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
      · exact COrientedPath.PathPos.le_refl _
    · intro j
      dsimp only; split_ifs with hj
      · have hseg : inst.prefixSegs (i + 1) (by omega) j =
            inst.prefixSegs i (by omega) ⟨j.1, hj⟩ := by
          rw [prefixSegs_apply, prefixSegs_apply]
        rw [hseg]; exact hmem ⟨j.1, hj⟩
      · have hj_eq : j.1 = i := by omega
        rw [COrientedPath.evalPos_endPos, he]
        have hseg : inst.prefixSegs (i + 1) (by omega) j = inst.extSeg ⟨i + 1, by omega⟩ := by
          rw [prefixSegs_apply]; congr 1; ext; dsimp; omega
        rw [hseg]; exact hq
  by_cases hα : 0 ≤ α
  · have hex_w : ∃ w ∈ C.dirs, w ≠ v' ∧ w ≠ c_j := by
      classical
      have hcard : 2 < C.dirs.card := by
        have := C.four_le_card; change 4 ≤ C.dirs.card at this; omega
      have hcard_erase : 0 < ((C.dirs.erase v').erase c_j).card := by
        have h1 : C.dirs.card - 1 ≤ (C.dirs.erase v').card := Finset.pred_card_le_card_erase
        have h2 : (C.dirs.erase v').card - 1 ≤ ((C.dirs.erase v').erase c_j).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hcard_erase
      exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
    obtain ⟨w, hw_mem, hw_ne_v', hw_ne_cj⟩ := hex_w
    let l0 : Link C := ⟨c_a, α, hc_a, hα⟩
    let l1 : Link C := ⟨v', b, hv'_mem, hb_nonneg⟩
    let l2 : Link C := ⟨w, 0, hw_mem, le_rfl⟩
    let l3 : Link C := ⟨c_j, 0, hc_j, le_rfl⟩
    let π0 := π.pushLink l0
    let π1 := π0.pushLink l1
    let π2 := π1.pushLink l2
    let π3 := π2.pushLink l3
    apply finish π3
    · simp only [π3, π2, π1, π0, COrientedPath.pushLink_start, hstart]
    · simp only [π3, π2, π1, π0, COrientedPath.pushLink_endpoint, hend, l0, l1, l2, l3,
        zero_smul, add_zero, hbv', hqp]
    · have hl0 : π0.length = π.length := π.pushLink_length_of_eq l0 hne_π rfl
      have hl1 : π1.length = π0.length + 1 :=
        π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
          (by rw [π.pushLink_lastDir l0]; exact hv'_ne_ca.symm)
      have hl2 : π2.length = π1.length + 1 :=
        π1.pushLink_length_of_ne l2 (π0.pushLink_links_ne_nil l1)
          (by rw [π0.pushLink_lastDir l1]; exact hw_ne_v'.symm)
      have hl3 : π3.length = π2.length + 1 :=
        π2.pushLink_length_of_ne l3 (π1.pushLink_links_ne_nil l2)
          (by rw [π1.pushLink_lastDir l2]; exact hw_ne_cj)
      omega
    · exact π2.pushLink_visitsInOrder l3 _ (π1.pushLink_visitsInOrder l2 _
        (π0.pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis)))
    · exact ⟨π2.pushLink_links_ne_nil l3, π2.pushLink_lastDir l3⟩
  · have hna : 0 ≤ -α := by linarith
    have hnca_ne : -c_a ≠ c_a := C.neg_ne_self_of_mem hc_a
    by_cases hvj : v' ≠ c_j
    · let l1 : Link C := ⟨-c_a, -α, C.neg_mem c_a hc_a, hna⟩
      let l2 : Link C := ⟨v', b, hv'_mem, hb_nonneg⟩
      let l3 : Link C := ⟨c_j, 0, hc_j, le_rfl⟩
      let π1 := π.pushLink l1
      let π2 := π1.pushLink l2
      let π3 := π2.pushLink l3
      apply finish π3
      · simp only [π3, π2, π1, COrientedPath.pushLink_start, hstart]
      · simp only [π3, π2, π1, COrientedPath.pushLink_endpoint, hend, l1, l2, l3,
          zero_smul, add_zero, neg_smul, smul_neg, neg_neg, hbv', hqp]
      · have hl1 : π1.length = π.length + 1 := π.pushLink_length_of_ne l1 hne_π hnca_ne.symm
        have hl2 : π2.length = π1.length + 1 :=
          π1.pushLink_length_of_ne l2 (π.pushLink_links_ne_nil l1)
            (by rw [π.pushLink_lastDir l1]; exact hv'_ne_neg_ca.symm)
        have hl3 : π3.length = π2.length + 1 :=
          π2.pushLink_length_of_ne l3 (π1.pushLink_links_ne_nil l2)
            (by rw [π1.pushLink_lastDir l2]; exact hvj)
        omega
      · exact π2.pushLink_visitsInOrder l3 _ (π1.pushLink_visitsInOrder l2 _
          (π.pushLink_visitsInOrder l1 _ hvis))
      · exact ⟨π2.pushLink_links_ne_nil l3, π2.pushLink_lastDir l3⟩
    · push Not at hvj
      let l1 : Link C := ⟨v', 0, hv'_mem, le_rfl⟩
      let l2 : Link C := ⟨-c_a, -α, C.neg_mem c_a hc_a, hna⟩
      let l3 : Link C := ⟨c_j, b, hc_j, hb_nonneg⟩
      let π1 := π.pushLink l1
      let π2 := π1.pushLink l2
      let π3 := π2.pushLink l3
      apply finish π3
      · simp only [π3, π2, π1, COrientedPath.pushLink_start, hstart]
      · simp only [π3, π2, π1, COrientedPath.pushLink_endpoint, hend, l1, l2, l3,
          zero_smul, add_zero, neg_smul, smul_neg, neg_neg, ← hvj, hbv', hqp]
      · have hl1 : π1.length = π.length + 1 := π.pushLink_length_of_ne l1 hne_π hv'_ne_ca.symm
        have hl2 : π2.length = π1.length + 1 :=
          π1.pushLink_length_of_ne l2 (π.pushLink_links_ne_nil l1)
            (by rw [π.pushLink_lastDir l1]; exact hv'_ne_neg_ca)
        have hl3 : π3.length = π2.length + 1 :=
          π2.pushLink_length_of_ne l3 (π1.pushLink_links_ne_nil l2)
            (by rw [π1.pushLink_lastDir l2]; dsimp only [l2, l3]
                rw [← hvj]; exact hv'_ne_neg_ca.symm)
        omega
      · exact π2.pushLink_visitsInOrder l3 _ (π1.pushLink_visitsInOrder l2 _
          (π.pushLink_visitsInOrder l1 _ hvis))
      · exact ⟨π2.pushLink_links_ne_nil l3, π2.pushLink_lastDir l3⟩

end ProblemInstance

/-- **Lemma 3.2 (general segment form)** (`main.tex:218-221`, ):
If `e` and `e'` are disjoint segments and `a, b ⊆ e.toSet`, then `PT(a, -c_j) ∩ e' ≠ ∅` implies
`PT(b, c_j) ∩ e' = ∅`. -/
public theorem lemma3_2_pt_disjoint {C : OrientationSet} {e e' : OrientedSegment C}
    (hdisj : Disjoint e.toSet e'.toSet) {a b : Set Plane} (ha : a ⊆ e.toSet) (hb : b ⊆ e.toSet)
    {c_j : Plane} (hne : (PT a (-c_j) ∩ e'.toSet).Nonempty) :
    PT b c_j ∩ e'.toSet = ∅ := by
  ext r
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hr_pt hr_e'
  obtain ⟨q, hq_pt, hq_e'⟩ := hne
  obtain ⟨p₁, hp₁_a, t₁, ht₁, hq_eq⟩ := mem_PT_iff.1 hq_pt
  obtain ⟨p₂, hp₂_b, t₂, ht₂, hr_eq⟩ := mem_PT_iff.1 hr_pt
  have hp₁ : p₁ ∈ e.toSet := ha hp₁_a
  have hp₂ : p₂ ∈ e.toSet := hb hp₂_b
  by_cases hT : t₁ + t₂ = 0
  · have ht10 : t₁ = 0 := by linarith
    rw [ht10, zero_smul, add_zero] at hq_eq
    rw [hq_eq] at hq_e'
    exact Set.disjoint_left.1 hdisj hp₁ hq_e'
  · have hTpos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm hT)
    let lam := t₂ / (t₁ + t₂)
    let mu := t₁ / (t₁ + t₂)
    have hlam : 0 ≤ lam := div_nonneg ht₂ (le_of_lt hTpos)
    have hmu : 0 ≤ mu := div_nonneg ht₁ (le_of_lt hTpos)
    have hsum : lam + mu = 1 := by
      dsimp only [lam, mu]
      rw [← add_div, add_comm, div_self (ne_of_gt hTpos)]
    have hconv_eq : lam • q + mu • r = lam • p₁ + mu • p₂ := by
      rw [hq_eq, hr_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, lam, mu]
      field_simp [ne_of_gt hTpos]
      ring
    have he_conv : Convex ℝ e.toSet := e.convex_toSet
    have he'_conv : Convex ℝ e'.toSet := e'.convex_toSet
    have hmem_e : lam • p₁ + mu • p₂ ∈ e.toSet := he_conv hp₁ hp₂ hlam hmu hsum
    have hmem_e' : lam • q + mu • r ∈ e'.toSet := he'_conv hq_e' hr_e' hlam hmu hsum
    rw [hconv_eq] at hmem_e'
    exact Set.disjoint_left.1 hdisj hmem_e hmem_e'

/-- **Lemma 3.2** (`main.tex:218-221`, ):
For `0 ≤ i ≤ n` (in particular `1 ≤ i ≤ n - 1`) and `c_j ∈ C`, if some sub-interval `a` on `e_i`
(in particular `a ∈ I(e_i, -c_j) ∪ I^+(e_i, -c_j)`) satisfies `PT(a, -c_j) ∩ e_{i+1} ≠ ∅`, then
every sub-interval `b` on `e_i` (in particular `b ∈ I(e_i, c_j) ∪ I^+(e_i, c_j)`) satisfies
`PT(b, c_j) ∩ e_{i+1} = ∅`. -/
public theorem ProblemInstance.lemma3_2 {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) (hne_st : n = 0 → inst.s ≠ inst.t)
    {i : ℕ} (hi : i ≤ n) {c_j : Plane}
    {a b : SubInterval (inst.extSeg ⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hi)⟩).len}
    (hpt : (PT (a.toSet (inst.extSeg ⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hi)⟩)) (-c_j) ∩
      (inst.extSeg ⟨i + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hi)⟩).toSet).Nonempty) :
    PT (b.toSet (inst.extSeg ⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hi)⟩)) c_j ∩
      (inst.extSeg ⟨i + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hi)⟩).toSet = ∅ :=
  lemma3_2_pt_disjoint (inst.consecutive_disjoint hne_st i hi) a.toSet_subset b.toSet_subset hpt

end Papers.arxiv_2302_06776
